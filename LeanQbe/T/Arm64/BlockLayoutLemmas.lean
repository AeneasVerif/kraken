/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BlockLayout
public import LeanQbe.T.Arm64.IselPairLemmas5
public import LeanQbe.T.BlockLayoutTarget
import LeanQbe.T.CodeLayout
import LeanQbe.T.OpsLemmas

/-!
# AAPCS64 Arm64 Block-Placement Layout Soundness (`Arm64/BlockLayoutLemmas`)

Instantiates `BlockLayout.LayoutHostSpec pairTarget armLayoutOps` via PC/label-independence of
relocatable AArch64 directives and dual-start (`0x10000000` / `0x90000000`) `armBranchHost`
simulation, yielding `arm_lowerFn_layout_pair_correct` with zero per-ISel-snippet `PureB`
obligations and full composition over `pairDirs (armLayoutDirs ds)`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std
open Kraken (Labels unresolvedLabel)
open LeanQbe.T
open LeanQbe.T.BlockLayout

/-! ## 1. `LayoutOpsLaw armLayoutOps` & Label-Hygiene Exports -/

theorem armLayoutOps_law : LayoutOpsLaw armLayoutOps where
  labelOf_mkLabel _ := rfl
  eq_mkLabel_of_labelOf d l h := by
    cases d <;> dsimp only [armLayoutOps] at h <;> try (cases h; done)
    cases h; rfl
  jmpOf_mkJmp _ := rfl
  eq_mkJmp_of_jmpOf d l h := by
    cases d with
    | instr i =>
      rcases i with ⟨w, op⟩
      cases w with
      | W32 => cases h
      | W64 =>
        cases op with
        | B tgt =>
          cases tgt with
          | label sym => cases h; rfl
          | _ => cases h
        | _ => cases h
    | _ => cases h
  condOf_mkCond bc l := by
    cases bc with
    | cond ac => cases ac <;> rfl
    | cbz w _ | cbnz w _ | tbz w _ _ | tbnz w _ _ => cases w <;> rfl
  eq_mkCond_of_condOf d bc l h := by
    cases d with
    | instr i =>
      rcases i with ⟨w, op⟩
      cases w with
      | W32 =>
        cases op with
        | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
          cases tgt <;> first | (cases h; done) | (cases h; rfl)
        | _ => cases h
      | W64 =>
        cases op with
        | B_cond c tgt =>
          cases tgt with
          | label _ =>
            cases c <;> first | (cases h; done) | (cases h; rfl)
          | _ => cases h
        | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
          cases tgt <;> first | (cases h; done) | (cases h; rfl)
        | _ => cases h
    | _ => cases h
  labelOf_mkJmp _ := rfl
  labelOf_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  jmpOf_mkLabel _ := rfl
  condOf_mkLabel _ := rfl
  jmpOf_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  condOf_mkJmp _ := rfl
  isNoFall_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  isCall_mkJmp _ := rfl
  isCall_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  isNoFall_mkLabel _ := rfl
  isCall_mkLabel _ := rfl
  isNoFall_of_isCall d h := by
    cases d with
    | instr i =>
      rcases i with ⟨w, op⟩
      cases w with
      | W32 => cases h
      | W64 =>
        cases op with
        | BL _ | BLR _ => rfl
        | _ => cases h
    | _ => cases h

theorem armLayoutDirs_label_mem_of_mem (ds : List Directive) (l : Sym)
    (h : Kraken.Directive.label l ∈ ds) : Kraken.Directive.label l ∈ armLayoutDirs ds :=
  layoutDirs_label_mem_of_mem armLayoutOps_law ds l h

theorem armLayoutDirs_label_mem_or_syn (ds : List Directive) (fn l : Sym)
    (h0 : ds.head? = some (Kraken.Directive.label fn))
    (h : Kraken.Directive.label l ∈ armLayoutDirs ds) :
    Kraken.Directive.label l ∈ ds ∨ ∃ a : Nat, l = Rega.lname fn a :=
  layoutDirs_label_mem_or_syn armLayoutOps_law ds fn l h0 h

theorem armLayoutDirs_labelsUnique (ds : List Directive)
    (hu : ∀ (i j : Nat) (l : Sym), ds[i]? = some (Kraken.Directive.label l) →
      ds[j]? = some (Kraken.Directive.label l) → i = j) :
    ∀ (i j : Nat) (l : Sym), (armLayoutDirs ds)[i]? = some (Kraken.Directive.label l) →
      (armLayoutDirs ds)[j]? = some (Kraken.Directive.label l) → i = j :=
  layoutDirs_labelsUnique armLayoutOps_law ds hu

/-! ## 2. Trap Padding Directive (`armPadDir`) & Purity / Zip Helpers -/

/-- Non-executable 1-byte trap directive separating `origCode` from external labels in `origProg`
and terminating `armBranchHost`. -/
@[expose] def armPadDir : Directive := .byteArray (ByteArray.mk #[0])

private theorem armPadDir_size (L : Kraken.LayoutSpec _root_.Instr ConstExpr) (i : Nat) :
    L.size armPadDir i = 1 := by
  simp [armPadDir, Kraken.LayoutSpec.size, ByteArray.size]

private theorem armPadDir_interp_all [Labels] (s : MachineData) (p : Std.Rco Int64)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (P : MachineState → Prop) :
    (armPadDir.interp s p next jmp).All P → False := by
  simp [armPadDir, Directive.interp, ByteArray.isEmpty, ByteArray.size, Kraken.Effects.All]

private theorem armConstPure_isPureCE {e : ConstExpr} (h : armConstPure e = true) :
    isPureCE e = true := by
  induction e with
  | int64 _ => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [armConstPure, Bool.and_eq_true] at h
    simp only [isPureCE, Bool.and_eq_true]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | sub e1 e2 ih1 ih2 =>
    simp only [armConstPure, Bool.and_eq_true] at h
    simp only [isPureCE, Bool.and_eq_true]
    exact ⟨ih1 h.1, ih2 h.2⟩
  | label _ | lo12 _ | pg_hi21 _ | before_current_instruction | after_current_instruction =>
    simp [armConstPure] at h

private theorem armAddrPure_isPureAddrExpr {a : AddrExpr} (h : armAddrPure a = true) :
    isPureAddrExpr a = true := by
  rcases a with ⟨base, off⟩
  cases off with
  | reg _ => rfl
  | imm ia =>
    simp only [armAddrPure] at h
    simp only [isPureAddrExpr]
    exact armConstPure_isPureCE h

private theorem armAddrOrLitPure_isPure {a : AddrOrLit} (h : armAddrOrLitPure a = true) :
    isPureAddrOrLit a = true := by
  cases a with
  | addr a => exact armAddrPure_isPureAddrExpr h
  | lit _ => simp [armAddrOrLitPure] at h

private theorem armExtOrImmPure_isPure {e : ExtOrImmReg} (h : armExtOrImmPure e = true) :
    isPureExtOrImm e = true := by
  cases e with
  | ext _ => rfl
  | imm im => exact armConstPure_isPureCE h

private theorem isPureOp_of_armOpStraightPure {w : RegWidth} {op : Operation w}
    (h : armOpStraightPure op = true) : isPureOp op = true := by
  cases op with
  | LDR _ s | LDRSW _ s => exact armAddrOrLitPure_isPure h
  | STR _ a | LDP _ _ a | STP _ _ a | LDRB _ a | STRB _ a
  | LDRSB _ a | LDRH _ a | STRH _ a | LDRSH _ a | LDPSW _ _ a =>
    exact armAddrPure_isPureAddrExpr h
  | PRFM _ _ => rfl
  | LDUR _ u | STUR _ u | LDURB _ u | STURB _ u | LDURSB _ u
  | LDURH _ u | STURH _ u | LDURSH _ u | LDURSW _ u =>
    exact armConstPure_isPureCE h
  | ADD_e _ _ s2 | ADDS_e _ _ s2 | SUB_e _ _ s2 | SUBS_e _ _ s2 =>
    exact armExtOrImmPure_isPure h
  | AND_i _ _ imm | ANDS_i _ _ imm | ORR_i _ _ imm | EOR_i _ _ imm
  | MOVZ _ imm _ | MOVK _ imm _ | MOVN _ imm _ =>
    exact armConstPure_isPureCE h
  | ADR _ _ | ADRP _ _ | B _ | B_cond _ _ | BL _ | BLR _ | BR _ | RET _
  | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
    cases h
  | _ => rfl

private theorem armConstPure_interp_eq {L1 L2 : Labels} {e : ConstExpr}
    (hp : armConstPure e = true) (p1 p2 : Std.Rco Int64) :
    @ConstExpr.interp! L1 e p1 = @ConstExpr.interp! L2 e p2 :=
  isPureCE_interp_labels L1 L2 (armConstPure_isPureCE hp) p1 p2

private theorem checkSP_zip (m : AddrExpr) (s : MachineData) {k1 k2 k3 : Unit → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (m.checkSPAlignment s k1).All P1) (h2 : (m.checkSPAlignment s k2).All P2)
    (hk : (k1 ()).All P1 → (k2 ()).All P2 → (k3 ()).All P3) :
    (m.checkSPAlignment s k3).All P3 := by
  rcases m with ⟨b, off⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [AddrExpr.checkSPAlignment] at h1 h2 ⊢
    split at h1
    · simp [Kraken.Effects.All] at h1
    · rename_i hsp
      simp only [hsp] at h2 ⊢
      exact hk h1 h2
  | reg _ => exact hk h1 h2

private theorem unscaled_checkSP_zip (m : UnscaledAddrExpr) (s : MachineData)
    {k1 k2 k3 : Unit → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (m.checkSPAlignment s k1).All P1) (h2 : (m.checkSPAlignment s k2).All P2)
    (hk : (k1 ()).All P1 → (k2 ()).All P2 → (k3 ()).All P3) :
    (m.checkSPAlignment s k3).All P3 := by
  rcases m with ⟨b, imm⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [UnscaledAddrExpr.checkSPAlignment] at h1 h2 ⊢
    split at h1
    · simp [Kraken.Effects.All] at h1
    · rename_i hsp
      simp only [hsp] at h2 ⊢
      exact hk h1 h2
  | reg _ => exact hk h1 h2

private theorem load_zip {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.load addr w r1).All P1) (h2 : (s.load addr w r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.load addr w r3).All P3 := by
  simp only [MachineData.load, Kraken.Effects.All_require_read_access] at h1 h2 ⊢
  cases hld : Mem.loadInt s.dmem addr w.bytes with
  | none => rw [hld] at h1; exact False.elim h1
  | some i => rw [hld] at h1 h2; exact hr (.ofInt _ i) s h1 h2

private theorem store_zip {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.store addr v r1).All P1) (h2 : (s.store addr v r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (s.store addr v r3).All P3 := by
  simp only [MachineData.store, Kraken.Effects.All_require_write_access] at h1 h2 ⊢
  cases hld : Mem.loadInt s.dmem addr w.bytes with
  | none => rw [hld] at h1; exact False.elim h1
  | some _ => rw [hld] at h1 h2; exact hr _ h1 h2

private theorem addrExpr_interpLoad_zip {L1 L2 L3 : Labels} {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; m.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; m.interpLoad (w := w) s p3 r3).All P3 := by
  simp only [AddrExpr.interpLoad] at h1 h2 ⊢
  refine checkSP_zip m s h1 h2 fun ha hb => ?_
  have hev1 : (letI := L1; m.eval s p1) = (letI := L3; m.eval s p3) := by
    rcases m with ⟨b, off⟩; cases off with
    | reg _ => rfl
    | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L1 L3 hm p1 p3]
  have hev2 : (letI := L2; m.eval s p2) = (letI := L3; m.eval s p3) := by
    rcases m with ⟨b, off⟩; cases off with
    | reg _ => rfl
    | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L2 L3 hm p2 p3]
  rw [hev1] at ha; rw [hev2] at hb
  exact load_zip ha hb hr

private theorem addrExpr_interpStore_zip {L1 L2 L3 : Labels} {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 r3 : MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpStore s p1 val r1).All P1)
    (h2 : (letI := L2; m.interpStore s p2 val r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (letI := L3; m.interpStore s p3 val r3).All P3 := by
  simp only [AddrExpr.interpStore] at h1 h2 ⊢
  refine checkSP_zip m s h1 h2 fun ha hb => ?_
  have hev1 : (letI := L1; m.eval s p1) = (letI := L3; m.eval s p3) := by
    rcases m with ⟨b, off⟩; cases off with
    | reg _ => rfl
    | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L1 L3 hm p1 p3]
  have hev2 : (letI := L2; m.eval s p2) = (letI := L3; m.eval s p3) := by
    rcases m with ⟨b, off⟩; cases off with
    | reg _ => rfl
    | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L2 L3 hm p2 p3]
  rw [hev1] at ha; rw [hev2] at hb
  exact store_zip ha hb hr

private theorem unscaled_interpLoad_zip {L1 L2 L3 : Labels} {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; m.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; m.interpLoad (w := w) s p3 r3).All P3 := by
  simp only [UnscaledAddrExpr.interpLoad] at h1 h2 ⊢
  refine unscaled_checkSP_zip m s h1 h2 fun ha hb => ?_
  have hev1 : (letI := L1; m.eval s p1) = (letI := L3; m.eval s p3) := by
    simp only [UnscaledAddrExpr.eval, isPureCE_interp_labels L1 L3 hm p1 p3]
  have hev2 : (letI := L2; m.eval s p2) = (letI := L3; m.eval s p3) := by
    simp only [UnscaledAddrExpr.eval, isPureCE_interp_labels L2 L3 hm p2 p3]
  rw [hev1] at ha; rw [hev2] at hb
  exact load_zip ha hb hr

private theorem unscaled_interpStore_zip {L1 L2 L3 : Labels} {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 r3 : MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpStore s p1 val r1).All P1)
    (h2 : (letI := L2; m.interpStore s p2 val r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (letI := L3; m.interpStore s p3 val r3).All P3 := by
  simp only [UnscaledAddrExpr.interpStore] at h1 h2 ⊢
  refine unscaled_checkSP_zip m s h1 h2 fun ha hb => ?_
  have hev1 : (letI := L1; m.eval s p1) = (letI := L3; m.eval s p3) := by
    simp only [UnscaledAddrExpr.eval, isPureCE_interp_labels L1 L3 hm p1 p3]
  have hev2 : (letI := L2; m.eval s p2) = (letI := L3; m.eval s p3) := by
    simp only [UnscaledAddrExpr.eval, isPureCE_interp_labels L2 L3 hm p2 p3]
  rw [hev1] at ha; rw [hev2] at hb
  exact store_zip ha hb hr

private theorem literal_interpLoad_zip {L1 L2 L3 : Labels} {l : Literal}
    (hl : isPureLit l = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; l.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; l.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; l.interpLoad (w := w) s p3 r3).All P3 := by
  cases l with
  | addr _ => simp [isPureLit] at hl
  | pool lp =>
    simp only [isPureLit] at hl
    simp only [Literal.interpLoad] at h1 h2 ⊢
    rw [isPureCE_interp_labels L1 L3 hl p1 p3] at h1
    rw [isPureCE_interp_labels L2 L3 hl p2 p3] at h2
    exact hr _ s h1 h2

private theorem addrOrLit_interpLoad_zip {L1 L2 L3 : Labels} {e : AddrOrLit}
    (he : isPureAddrOrLit e = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; e.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; e.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; e.interpLoad (w := w) s p3 r3).All P3 := by
  cases e with
  | addr a => exact addrExpr_interpLoad_zip he s p1 p2 p3 h1 h2 hr
  | lit l => exact literal_interpLoad_zip he s p1 p2 p3 h1 h2 hr

private theorem armOpStraightPure_zip {w : RegWidth} {L1 L2 L3 : Labels}
    {op : Operation w} (hp : armOpStraightPure op = true)
    (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {n1 n2 n3 : MachineData → Effects}
    {j1 j2 j3 : Int64 → MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (@Operation.interp L1 w op p1 s n1 j1).All P1)
    (h2 : (@Operation.interp L2 w op p2 s n2 j2).All P2)
    (hn : ∀ s', (n1 s').All P1 → (n2 s').All P2 → (n3 s').All P3) :
    (@Operation.interp L3 w op p3 s n3 j3).All P3 := by
  have hpure := isPureOp_of_armOpStraightPure hp
  cases op with
  | LDR dst src | LDRSW dst src =>
    exact addrOrLit_interpLoad_zip hpure s p1 p2 p3 h1 h2 fun _ s' ha hb => by
      dsimp only [MachineData.setRegOrZr] at ha hb ⊢
      exact hn _ ha hb
  | STR src dst | STRB src dst | STRH src dst =>
    exact addrExpr_interpStore_zip hpure s p1 p2 p3 _ h1 h2 hn
  | LDUR dst src | LDURB dst src | LDURSB dst src | LDURH dst src
  | LDURSH dst src | LDURSW dst src =>
    exact unscaled_interpLoad_zip hpure s p1 p2 p3 h1 h2 fun _ s' ha hb => by
      dsimp only [MachineData.setRegOrZr] at ha hb ⊢
      exact hn _ ha hb
  | STUR src dst | STURB src dst | STURH src dst =>
    exact unscaled_interpStore_zip hpure s p1 p2 p3 _ h1 h2 hn
  | LDRB dst src | LDRSB dst src | LDRH dst src | LDRSH dst src =>
    exact addrExpr_interpLoad_zip hpure s p1 p2 p3 h1 h2 fun _ s' ha hb => by
      dsimp only [MachineData.setRegOrZr] at ha hb ⊢
      exact hn _ ha hb
  | LDP dst1 dst2 src | LDPSW dst1 dst2 src =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    refine checkSP_zip src s h1 h2 fun ha hb => ?_
    have hev1 : (letI := L1; src.eval s p1) = (letI := L3; src.eval s p3) := by
      rcases src with ⟨b, off⟩; cases off with
      | reg _ => rfl
      | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L1 L3 hpure p1 p3]
    have hev2 : (letI := L2; src.eval s p2) = (letI := L3; src.eval s p3) := by
      rcases src with ⟨b, off⟩; cases off with
      | reg _ => rfl
      | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L2 L3 hpure p2 p3]
    rw [hev1] at ha; rw [hev2] at hb
    exact load_zip ha hb fun _ _ ha hb => load_zip ha hb fun _ _ ha hb => by
      dsimp only [MachineData.setRegOrZr] at ha hb ⊢
      exact hn _ ha hb
  | STP src1 src2 dst =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    refine checkSP_zip dst s h1 h2 fun ha hb => ?_
    have hev1 : (letI := L1; dst.eval s p1) = (letI := L3; dst.eval s p3) := by
      rcases dst with ⟨b, off⟩; cases off with
      | reg _ => rfl
      | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L1 L3 hpure p1 p3]
    have hev2 : (letI := L2; dst.eval s p2) = (letI := L3; dst.eval s p3) := by
      rcases dst with ⟨b, off⟩; cases off with
      | reg _ => rfl
      | imm i => simp only [AddrExpr.eval, isPureCE_interp_labels L2 L3 hpure p2 p3]
    rw [hev1] at ha; rw [hev2] at hb
    exact store_zip ha hb fun _ ha hb => store_zip ha hb hn
  | ADD_e dst src1 src2 | ADDS_e dst src1 src2 | SUB_e dst src1 src2 | SUBS_e dst src1 src2 =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    have he1 : (letI := L1; src2.interp (w := w) s.regs p1) =
        (letI := L3; src2.interp (w := w) s.regs p3) := by
      cases src2 with
      | ext _ => rfl
      | imm i => simp only [ExtOrImmReg.interp, isPureCE_interp_labels L1 L3 hpure p1 p3]
    have he2 : (letI := L2; src2.interp (w := w) s.regs p2) =
        (letI := L3; src2.interp (w := w) s.regs p3) := by
      cases src2 with
      | ext _ => rfl
      | imm i => simp only [ExtOrImmReg.interp, isPureCE_interp_labels L2 L3 hpure p2 p3]
    rw [he1] at h1; rw [he2] at h2
    exact hn _ h1 h2
  | AND_i dst src1 imm | ANDS_i dst src1 imm | ORR_i dst src1 imm | EOR_i dst src1 imm
  | MOVZ dst imm shift | MOVK dst imm shift | MOVN dst imm shift =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    rw [isPureCE_interp_labels L1 L3 hpure p1 p3] at h1
    rw [isPureCE_interp_labels L2 L3 hpure p2 p3] at h2
    exact hn _ h1 h2
  | ADR _ _ | ADRP _ _ | B _ | B_cond _ _ | BL _ | BLR _ | BR _ | RET _
  | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
    cases hp
  | _ => exact hn _ h1 h2

/-! ## 3. Synthetic `armBranchHost` and Dual-Start Simulation -/

private def branchProg (c : List Directive) (l? : Option Sym) : Program :=
  c ++ match l? with
    | none => [armPadDir]
    | some l => [armPadDir, .label l, armPadDir]

@[instance_reducible] private def branchLayout (start : Int64) :
    Kraken.LayoutSpec _root_.Instr ConstExpr where
  start := start
  instrSize _ := 1
  instrSize_pos _ := Nat.zero_lt_one

private theorem dir_size_one_of_reloc_or_pad (L : Kraken.LayoutSpec _root_.Instr ConstExpr)
    (hsz : ∀ i, L.instrSize i = 1)
    {d : Directive} (hnl : ∀ l, d ≠ .label l)
    (hrel : armDirRelocatable d = true ∨ d = armPadDir) (i : Nat) :
    L.size d i = 1 := by
  rcases hrel with hr | rfl
  · cases d with
    | instr _ => exact hsz i
    | label l => exact absurd rfl (hnl l)
    | byteArray _ | word _ _ => cases hr
  · exact armPadDir_size L i

private theorem sizeBefore_branchProg (c : List Directive) (l? : Option Sym) (start : Int64)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1) :
    let exe := (branchLayout start).apply (branchProg c l?)
    (∀ i ≤ c.length + 1, exe.sizeBefore i = i) ∧
    (∀ i, exe.sizeBefore i ≤ c.length + 2) := by
  have hall1 : ∀ i (hi : i < c.length),
      (branchLayout start).size c[i] i = 1 := fun i hi => by
    have h0 := hsz1 c[i] (List.getElem_mem hi)
    cases hc : c[i] with
    | instr _ => rfl
    | label _ => rw [hc] at h0; simp [Kraken.LayoutSpec.size] at h0
    | byteArray bs => rw [hc] at h0; simpa [Kraken.LayoutSpec.size] using h0
    | word n _ => rw [hc] at h0; simpa [Kraken.LayoutSpec.size] using h0
  have hsb_le : ∀ i ≤ c.length + 1,
      ((branchLayout start).apply (branchProg c l?)).sizeBefore i = i := by
    intro i hi
    induction i with
    | zero => simp [Kraken.Executable.sizeBefore]
    | succ i' ih =>
      have hget : (branchProg c l?)[i']? = some (if h : i' < c.length then c[i'] else armPadDir) :=
        by
        unfold branchProg
        by_cases hlt : i' < c.length
        · simp only [hlt, ↓reduceDIte]
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
        · have heq : i' = c.length := by omega
          subst heq
          simp only [hlt, ↓reduceDIte, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          cases l? <;> rfl
      have hsz_i' : (branchLayout start).size (if h : i' < c.length then c[i'] else armPadDir) i' =
          1 := by
        split
        · exact hall1 i' ‹_›
        · exact armPadDir_size _ _
      have hex_get : ((branchLayout start).apply (branchProg c l?)).program[i']? =
          some { directive := (if h : i' < c.length then c[i'] else armPadDir), size := 1 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; simp [hsz_i']
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, ih (by omega)]
  refine ⟨hsb_le, fun i => ?_⟩
  have hle_tot :=
    Kraken.Executable.sizeBefore_le_total ((branchLayout start).apply (branchProg c l?)) i
  cases l? with
  | none =>
    have hlen : ((branchLayout start).apply (branchProg c none)).program.length = c.length + 1 := by
      simp [Kraken.LayoutSpec.apply_eq, branchProg]
    rw [hlen, hsb_le _ (Nat.le_refl _)] at hle_tot
    omega
  | some l =>
    have hsb2 : ((branchLayout start).apply (branchProg c (some l))).sizeBefore (c.length + 2) =
        c.length + 1 := by
      have hget : (branchProg c (some l))[c.length + 1]? = some (.label l) := by
        simp [branchProg]
      have hex_get : ((branchLayout start).apply (branchProg c (some l))).program[c.length + 1]? =
          some { directive := .label l, size := 0 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; rfl
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, hsb_le _ (Nat.le_refl _)]
      rfl
    have hsb3 : ((branchLayout start).apply (branchProg c (some l))).sizeBefore (c.length + 3) =
        c.length + 2 := by
      have hget : (branchProg c (some l))[c.length + 2]? = some armPadDir := by
        simp [branchProg]
      have hex_get : ((branchLayout start).apply (branchProg c (some l))).program[c.length + 2]? =
          some { directive := armPadDir, size := 1 } := by
        rw [Kraken.LayoutSpec.apply_getElem?, hget]; simp [armPadDir_size]
      rw [Kraken.Executable.sizeBefore_succ _ hex_get, hsb2]
      rfl
    have hlen : ((branchLayout start).apply (branchProg c (some l))).program.length =
        c.length + 3 := by
      simp [Kraken.LayoutSpec.apply_eq, branchProg]
    rw [hlen, hsb3] at hle_tot
    exact hle_tot

private theorem int64_ofNat_toNat {m : Nat} (hm : m < 2 ^ 64) :
    (Int64.ofNat m).toBitVec.toNat = m := by
  change (BitVec.ofNat 64 m).toNat = m
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]

private theorem int64_add_ofNat_inj {start : Int64} {a b : Nat}
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (heq : start + Int64.ofNat a = start + Int64.ofNat b) : a = b := by
  have h1 : start.toBitVec + (Int64.ofNat a).toBitVec = start.toBitVec + (Int64.ofNat b).toBitVec :=
    by
    have := congrArg Int64.toBitVec heq
    simpa [Int64.toBitVec_add] using this
  have h2 : (Int64.ofNat a).toBitVec = (Int64.ofNat b).toBitVec := by
    have := congrArg (fun x => x - start.toBitVec) h1
    simpa [BitVec.add_comm start.toBitVec, BitVec.add_sub_cancel] using this
  have h3 := congrArg BitVec.toNat h2
  rw [int64_ofNat_toNat (by omega), int64_ofNat_toNat (by omega)] at h3
  exact h3

@[instance_reducible] private def mkBranchHost (c : List Directive) (l? : Option Sym)
    (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1) : Host where
  prog := branchProg c l?
  layout := (branchLayout start).toLayout _
  addr_determines_offset j k heq := by
    have hbd := (sizeBefore_branchProg c l? start hsz1).2
    dsimp only [Kraken.LayoutSpec.apply] at hbd
    exact int64_add_ofNat_inj (by have := hbd j; omega) (by have := hbd k; omega) heq

private theorem branchHost_addrOf_le (c : List Directive) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {i : Nat} (hi : i ≤ c.length + 1) :
    @Host.addrOf (mkBranchHost c l? start hlen hsz1) i = start + Int64.ofNat i := by
  show start + Int64.ofNat (((branchLayout start).apply (branchProg c l?)).sizeBefore i) =
    start + Int64.ofNat i
  rw [(sizeBefore_branchProg c l? start hsz1).1 i hi]

private theorem branchHost_machAddrOf_le (c : List Directive) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {i : Nat} (hi : i ≤ c.length + 1) :
    armMach.addrOf (mkBranchHost c l? start hlen hsz1) i = start + Int64.ofNat i :=
  branchHost_addrOf_le c l? start hlen hsz1 hi

private theorem withAddresses_mem_prog [Host] {a : Kraken.Addressable Directive}
    (ha : a ∈ Host.exe.withAddresses) : a.directive ∈ Host.prog := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
  have hg := Kraken.Executable.getElem?_withAddresses_eq Host.exe idx
  rw [List.getElem?_eq_getElem hidx] at hg
  cases hpe : Host.exe.program[idx]? with
  | none => rw [hpe] at hg; simp at hg
  | some sd =>
    rw [hpe] at hg; simp only [Option.map_some, Option.some.injEq] at hg
    have hda : (Host.exe.withAddresses[idx]).directive = sd.directive :=
      congrArg (fun y => y.directive) hg
    rw [Host.exe_getElem?] at hpe
    obtain ⟨d, hd, hdeq⟩ := Option.map_eq_some_iff.mp hpe
    have hsd : sd.directive = d := congrArg Kraken.Sized.directive hdeq.symm
    rw [hda, hsd]
    exact List.mem_of_getElem? hd

private theorem branchHost_labelAddr_none (c : List Directive) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab armTarget.toIsa c) (s : Sym) :
    armMach.labelAddr (mkBranchHost c none start hlen hsz1) s =
      Kraken.unresolvedLabel s := by
  letI : Host := mkBranchHost c none start hlen hsz1
  change (Kraken.Executable.labels Host.exe).label! s = Kraken.unresolvedLabel s
  unfold Kraken.Labels.label! Kraken.Executable.labels
  suffices hfind : Host.exe.withAddresses.findSome?
      (fun a => if a.directive.isLabel s then some a.addr else none) = none by
    dsimp only; rw [hfind]
  rw [List.findSome?_eq_none_iff]
  intro a ha
  have hdmem : a.directive ∈ branchProg c none := withAddresses_mem_prog ha
  have hnotl : a.directive ≠ .label s := by
    simp only [branchProg, List.mem_append, List.mem_singleton] at hdmem
    rcases hdmem with hc | heq
    · exact fun h => hnl s (by change Kraken.Directive.label s ∈ c; rw [← h]; exact hc)
    · rw [heq]; intro h; cases h
  simp [Kraken.Directive.isLabel_iff, hnotl]

private theorem branchHost_labelAddr_some (c : List Directive) (l : Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab armTarget.toIsa c) (s : Sym) :
    armMach.labelAddr (mkBranchHost c (some l) start hlen hsz1) s =
      if s = l then start + Int64.ofNat (c.length + 1) else Kraken.unresolvedLabel s := by
  letI : Host := mkBranchHost c (some l) start hlen hsz1
  by_cases hsl : s = l
  · subst hsl
    simp only [↓reduceIte]
    rw [← branchHost_addrOf_le c (some s) start hlen hsz1 (Nat.le_refl _)]
    have hget : (branchProg c (some s))[c.length + 1]? = some (.label s) := by
      simp [branchProg]
    refine armTarget.frameSpec.spec.labelAddr_eq (h := mkBranchHost c (some s) start hlen hsz1)
      hget fun j hj hjl => ?_
    change (branchProg c (some s))[j]? = some (.label s) at hjl
    have hmem : (Kraken.Directive.label s) ∈ c ∨ Kraken.Directive.label s = armPadDir := by
      unfold branchProg at hjl
      by_cases hjc : j < c.length
      · rw [List.getElem?_append_left hjc] at hjl
        exact Or.inl (List.mem_of_getElem? hjl)
      · have hjEq : j = c.length := by omega
        subst hjEq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hjl
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hjl
        exact Or.inr hjl.symm
    rcases hmem with hc | hp
    · exact hnl s hc
    · cases hp
  · simp only [hsl, ↓reduceIte]
    change (Kraken.Executable.labels Host.exe).label! s = Kraken.unresolvedLabel s
    unfold Kraken.Labels.label! Kraken.Executable.labels
    suffices hfind : Host.exe.withAddresses.findSome?
        (fun a => if a.directive.isLabel s then some a.addr else none) = none by
      dsimp only; rw [hfind]
    rw [List.findSome?_eq_none_iff]
    intro a ha
    have hdmem : a.directive ∈ branchProg c (some l) := withAddresses_mem_prog ha
    have hnotl : a.directive ≠ .label s := by
      simp only [branchProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hdmem
      rcases hdmem with hc | heq | heq | heq
      · exact fun h => hnl s (by change Kraken.Directive.label s ∈ c; rw [← h]; exact hc)
      · rw [heq]; intro h; cases h
      · rw [heq]; exact fun h => hsl (Kraken.Directive.label.inj h).symm
      · rw [heq]; intro h; cases h
    simp [Kraken.Directive.isLabel_iff, hnotl]

private theorem branchHost_step1_pad_false (c : List Directive) (l? : Option Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {k : Nat} (hk : (branchProg c l?)[k]? = some armPadDir)
    (s : MachineData) (P : MachineState → Prop) :
    ¬armMach.step (mkBranchHost c l? start hlen hsz1)
      ⟨s, armMach.addrOf (mkBranchHost c l? start hlen hsz1) k⟩ P := by
  letI : Host := mkBranchHost c l? start hlen hsz1
  intro hst
  have hpos : 0 < Host.layout.size k := by
    rw [Kraken.LayoutSpec.toLayout_size (branchLayout start) hk, armPadDir_size]; decide
  have hi := (Host.step1_iff_interp (k := k) (d := armPadDir) hk hpos).mp hst
  exact armPadDir_interp_all s _ _ _ P hi

private theorem branchHost_step1_label_end_false (c : List Directive) (l : Sym) (start : Int64)
    (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    (s : MachineData) (P : MachineState → Prop) :
    ¬armMach.step (mkBranchHost c (some l) start hlen hsz1)
      ⟨s, armMach.addrOf (mkBranchHost c (some l) start hlen hsz1) (c.length + 1)⟩ P := by
  letI : Host := mkBranchHost c (some l) start hlen hsz1
  have hget2 : (branchProg c (some l))[c.length + 2]? = some armPadDir := by
    simp [branchProg]
  have haeq : armMach.addrOf (mkBranchHost c (some l) start hlen hsz1) (c.length + 1) =
      armMach.addrOf (mkBranchHost c (some l) start hlen hsz1) (c.length + 2) := by
    have hget1 : (branchProg c (some l))[c.length + 1]? = some (.label l) := by
      simp [branchProg]
    have hsucc := Host.addrOf_succ (k := c.length + 1) hget1
    have hsz0 : Host.layout.size (c.length + 1) = 0 := by
      rw [Kraken.LayoutSpec.toLayout_size (branchLayout start) hget1]; rfl
    rw [hsz0] at hsucc
    simpa using hsucc.symm
  rw [haeq]
  exact branchHost_step1_pad_false c (some l) start hlen hsz1 hget2 s P

private theorem eventually_of_directivesAtAddress_nil (h : Host) {a : Int64}
    (hnil : (@Host.exe h).directivesAtAddress a = []) {s : MachineData} {P : MachineState → Prop}
    (hev : Eventually (armMach.step h) P ⟨s, a⟩) : P ⟨s, a⟩ := by
  letI := h
  suffices H : ∀ st, Eventually (armMach.step h) P st → st.pc = a → P st from H ⟨s, a⟩ hev rfl
  intro st h1 hpc
  induction h1 with
  | done st hp => exact hp
  | step st mid htr _ ih =>
    have hst : mid st := by
      change (Directives.interp (Host.exe.directivesAtAddress st.pc) st.data st.pc
        (fun pc s => .done ⟨s, pc⟩)).All mid at htr
      rw [hpc, hnil] at htr
      dsimp only [Directives.interp, Kraken.Effects.All] at htr
      cases st; simp only at hpc; subst hpc; exact htr
    exact ih st hst hpc

private theorem dropWhile_eq_nil_of_all {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true) : xs.dropWhile p = [] := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.dropWhile_cons, h x List.mem_cons_self, ↓reduceIte]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem branchHost_directivesAtAddress_nil (c : List Directive) (l? : Option Sym)
    (start : Int64) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ d ∈ c, (branchLayout start).size d 0 = 1)
    {a : Int64} (hout : ∀ m ≤ c.length + 2, a ≠ start + Int64.ofNat m) :
    (@Host.exe (mkBranchHost c l? start hlen hsz1)).directivesAtAddress a = [] := by
  letI : Host := mkBranchHost c l? start hlen hsz1
  have hnone : ∀ x ∈ Host.exe.withAddresses, x.addr ≠ a := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    have haddr : (Host.exe.withAddresses[idx]).addr = Host.exe.addrOf idx := by
      have hg := Kraken.Executable.getElem?_withAddresses_eq Host.exe idx
      rw [List.getElem?_eq_getElem hidx] at hg
      cases hpe : Host.exe.program[idx]? with
      | none => rw [hpe] at hg; simp at hg
      | some sd =>
        rw [hpe] at hg; simp only [Option.map_some, Option.some.injEq] at hg
        exact congrArg (fun y => y.addr) hg
    rw [haddr]
    have hbd := (sizeBefore_branchProg c l? start hsz1).2 idx
    exact (hout _ hbd).symm
  unfold Kraken.Executable.directivesAtAddress
  have hdw : Host.exe.withAddresses.dropWhile (fun x => !decide (x.addr = a)) = [] :=
    dropWhile_eq_nil_of_all _ _ fun x hx => by simp [hnone x hx]
  simp only [ne_eq]
  rw [show (fun x : Kraken.Addressable Directive => decide (¬x.addr = a)) =
      (fun x : Kraken.Addressable Directive => !decide (x.addr = a)) from by funext x; simp]
  rw [hdw]; rfl

private theorem int64_disjoint_ranges {a : Int64} {n : Nat} (hn : n < 2 ^ 30 + 4) :
    (∀ m ≤ n, a ≠ (0x10000000 : Int64) + Int64.ofNat m) ∨
    (∀ m ≤ n, a ≠ (0x90000000 : Int64) + Int64.ofNat m) := by
  by_cases h1 : ∃ m ≤ n, a = (0x10000000 : Int64) + Int64.ofNat m
  · right
    obtain ⟨m1, hm1, rfl⟩ := h1
    intro m2 hm2 heq
    have hbv := congrArg Int64.toBitVec heq
    simp only [Int64.toBitVec_add] at hbv
    have hnat := congrArg BitVec.toNat hbv
    simp only [BitVec.toNat_add] at hnat
    have h10 : (0x10000000 : Int64).toBitVec.toNat = 0x10000000 := rfl
    have h90 : (0x90000000 : Int64).toBitVec.toNat = 0x90000000 := rfl
    rw [h10, h90, int64_ofNat_toNat (by omega), int64_ofNat_toNat (by omega)] at hnat
    omega
  · left; intro m hm heq; exact h1 ⟨m, hm, heq⟩

private theorem dual_start_addr_ne {i : Nat} (hi : i < 2 ^ 30 + 2) :
    ((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec ≠
    ((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec := by
  intro heq
  have hmi : (Int64.ofNat (i + 1)).toBitVec.toNat = i + 1 := int64_ofNat_toNat (by omega)
  have hbv1 :
      ((0x10000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toNat = 0x10000000 + (i + 1) := by
    rw [Int64.toBitVec_add, BitVec.toNat_add, hmi]
    have h10 : (0x10000000 : Int64).toBitVec.toNat = 0x10000000 := rfl
    rw [h10, Nat.mod_eq_of_lt (by omega)]
  have hbv2 :
      ((0x90000000 : Int64) + Int64.ofNat (i + 1)).toBitVec.toNat = 0x90000000 + (i + 1) := by
    rw [Int64.toBitVec_add, BitVec.toNat_add, hmi]
    have h90 : (0x90000000 : Int64).toBitVec.toNat = 0x90000000 := rfl
    rw [h90, Nat.mod_eq_of_lt (by omega)]
  have hnat := congrArg BitVec.toNat heq
  rw [hbv1, hbv2] at hnat
  omega

/-! ## 4. Helper Steps in `hl.base : PairHost` -/

private theorem eventually_bind {State : Type} {trans : State → _root_.Post → Prop}
    {P Q : State → Prop} {s : State}
    (h1 : Eventually trans P s) (h2 : ∀ st, P st → Eventually trans Q st) :
    Eventually trans Q s :=
  Eventually.rec h2 (fun initial mid_p htr _ ih => Eventually.step initial mid_p htr ih) h1

private theorem pair_label_addr_succ (hp : PairHost) (j : Nat) (l : Sym)
    (hj : (pairMach.prog hp)[j]? = some (.label l)) :
    pairMach.addrOf hp (j + 1) = pairMach.addrOf hp j := by
  obtain ⟨hbase, hstep, ha0, ha1⟩ := origProg_single_step hj rfl (Or.inl rfl)
  letI := hp.base
  have had : Host.addrOf (baseIdxOf hp j + 1) = Host.addrOf (baseIdxOf hp j) := by
    rw [Host.addrOf_succ hbase]; simp [Kraken.Layout.size, hbase]
  dsimp only [pairMach]
  rw [ha0, ha1, hstep, had]

private theorem pair_base_get_of_new (hl : LayoutHost pairTarget armLayoutOps) {idx : Nat}
    {d : Directive} (hget : (layoutDirs armLayoutOps hl.origCode)[idx]? = some d) :
    (pairMach.prog hl.base)[hl.k0 + idx]? = some d := by
  have hlt : idx < (layoutDirs armLayoutOps hl.origCode).length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have h1 := List.isInfixAt_iff_getElem?.mp hl.hInfix idx hlt
  rw [List.getElem?_eq_getElem hlt] at hget
  rw [h1, hget]

private theorem pair_addrOf_allLabelsBetween (hl : LayoutHost pairTarget armLayoutOps)
    {a b : Nat} (h : AllLabelsBetween armLayoutOps (layoutDirs armLayoutOps hl.origCode) a b) :
    pairMach.addrOf hl.base (hl.k0 + a) = pairMach.addrOf hl.base (hl.k0 + b) := by
  obtain ⟨hab, hall⟩ := h
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; rfl
    · have hprev := ih (by omega) (fun j hj1 hj2 => hall j hj1 (by omega))
      obtain ⟨l, hl_get⟩ := hall b' (by omega) (Nat.lt_succ_self b')
      have hbase_get : (pairMach.prog hl.base)[hl.k0 + b']? = some (.label l) :=
        pair_base_get_of_new hl hl_get
      rw [hprev, show hl.k0 + (b' + 1) = (hl.k0 + b') + 1 from by omega,
          pair_label_addr_succ hl.base (hl.k0 + b') l hbase_get]

private theorem pair_addrOf_sameAddr (hl : LayoutHost pairTarget armLayoutOps) {a b : Nat}
    (h : SameAddrByLabels armLayoutOps (layoutDirs armLayoutOps hl.origCode) a b) :
    pairMach.addrOf hl.base (hl.k0 + a) = pairMach.addrOf hl.base (hl.k0 + b) := by
  rcases h with h1 | h2
  · exact pair_addrOf_allLabelsBetween hl h1
  · exact (pair_addrOf_allLabelsBetween hl h2).symm

private theorem pair_labelAddr_of_newCode (hl : LayoutHost pairTarget armLayoutOps) {jl : Nat}
    {l : Sym} (hjl : (layoutDirs armLayoutOps hl.origCode)[jl]? = some (.label l)) :
    pairMach.labelAddr hl.base l = pairMach.addrOf hl.base (hl.k0 + jl) := by
  have hbase_get : (pairMach.prog hl.base)[hl.k0 + jl]? = some (.label l) :=
    pair_base_get_of_new hl hjl
  exact pairTarget.frameSpec.spec.labelAddr_eq hbase_get fun j hj hjl' =>
    Nat.ne_of_lt hj (hl.hu j (hl.k0 + jl) l hjl' hbase_get)

private theorem pair_jmp_step_eventually (hp : PairHost) {idx : Nat} {l : Sym}
    (hget : (pairMach.prog hp)[idx]? = some (armMkJmp l))
    {s : MachineData} {post : PairState → Prop}
    (hcont : Eventually (pairMach.step hp) post ⟨s, pairMach.labelAddr hp l⟩) :
    Eventually (pairMach.step hp) post ⟨s, pairMach.addrOf hp idx⟩ := by
  obtain ⟨hbase, _, ha0, _⟩ := origProg_single_step hget rfl (Or.inl rfl)
  letI := hp.base
  have hinf : [armMkJmp l].IsInfixAt Host.prog (baseIdxOf hp idx) :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hbase | succ _ => simp at hi
  have harm : Eventually (armMach.step hp.base)
      (fun ms => Eventually (pairMach.step hp) post ⟨ms.data, .real ms.pc⟩)
      ⟨s, Host.addrOf (baseIdxOf hp idx)⟩ := by
    refine Host.eventually_of_interp (d := armMkJmp l) (p := []) hinf ?_
    simp only [armMkJmp, t_step_simp]
    simpa [pairMach, hostLabel] using hcont
  have hev : Eventually (pairMach.step hp)
      (PairPost (fun ms => Eventually (pairMach.step hp) post ⟨ms.data, .real ms.pc⟩))
      ⟨s, .real (Host.addrOf (baseIdxOf hp idx))⟩ :=
    eventually_pair_of_arm hp harm
  dsimp only [pairMach]
  rw [ha0]
  refine eventually_bind hev fun st hst => by
    rcases st with ⟨sd, pc⟩
    cases pc with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
    | real pc' => exact hst

private theorem pair_reaches_base (hl : LayoutHost pairTarget armLayoutOps) {j1 j2 : Nat}
    (hr : ReachesByLabelsOrJmp armLayoutOps (layoutDirs armLayoutOps hl.origCode) j1 j2)
    {s : MachineData} {post : PairState → Prop}
    (hcont : Eventually (pairMach.step hl.base) post ⟨s, pairMach.addrOf hl.base (hl.k0 + j2)⟩) :
    Eventually (pairMach.step hl.base) post ⟨s, pairMach.addrOf hl.base (hl.k0 + j1)⟩ := by
  rcases hr with hsame | ⟨a', l, hsame1, hgetJmp, jl, hgetLbl, hsame2⟩
  · rw [pair_addrOf_sameAddr hl hsame]; exact hcont
  · rw [pair_addrOf_sameAddr hl hsame1]
    have hbase_jmp : (pairMach.prog hl.base)[hl.k0 + a']? = some (armMkJmp l) :=
      pair_base_get_of_new hl hgetJmp
    refine pair_jmp_step_eventually hl.base hbase_jmp ?_
    rw [pair_labelAddr_of_newCode hl hgetLbl, pair_addrOf_sameAddr hl hsame2]
    exact hcont

/-- Uniform semantic evaluation of any `ArmBrCond` predicate on `MachineData`. -/
@[expose] def armBrCondEval (s : MachineData) : ArmBrCond → Bool
  | .cond c => c.interp s.status
  | .cbz w r => s.regs.getRegOrZr r == 0#w.bits
  | .cbnz w r => s.regs.getRegOrZr r != 0#w.bits
  | .tbz _ r bit => !(s.regs.getRegOrZr r).getLsbD bit
  | .tbnz _ r bit => (s.regs.getRegOrZr r).getLsbD bit

private theorem armBrCondEval_neg (s : MachineData) (bc : ArmBrCond) :
    armBrCondEval s bc.neg = !armBrCondEval s bc := by
  cases bc with
  | cond c => simp [armBrCondEval, ArmBrCond.neg, armNegCond_interp]
  | cbz w r | cbnz w r | tbz w r _ | tbnz w r _ =>
    cases w <;> simp [armBrCondEval, ArmBrCond.neg, bne]

private theorem armMkCond_not_pairMem (bc : ArmBrCond) (l : Sym) :
    isPairMemDir (armMkCond bc l) = false := by
  cases bc with
  | cond _ => rfl
  | cbz w _ | cbnz w _ | tbz w _ _ | tbnz w _ _ => cases w <;> rfl

private theorem armMkCond_not_pairMid (bc : ArmBrCond) (l : Sym) :
    isPairMidDir (armMkCond bc l) = false := by
  cases bc with
  | cond _ => rfl
  | cbz w _ | cbnz w _ | tbz w _ _ | tbnz w _ _ => cases w <;> rfl

private theorem armMkCond_interp_all [Labels] (bc : ArmBrCond) (l : Sym) (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects)
    (P : MachineState → Prop) :
    ((armMkCond bc l).interp s p next jmp).All P ↔
      (if armBrCondEval s bc then (jmp (Labels.label! l) s).All P else (next s).All P) := by
  cases bc with
  | cond c =>
    dsimp only [armMkCond, armBrCondEval, Directive.interp, Instr.interp, Operation.interp]
    simp only [t_step_simp]
    cases hc : c.toKraken.interp s.status <;>
      cases c <;> simp_all [ArmCond.interp, ArmCond.toKraken]
  | cbz w r =>
    cases w <;>
      (dsimp only [armMkCond, armBrCondEval, Directive.interp, Instr.interp, Operation.interp]
       simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
       by_cases hz : s.regs.getRegOrZr r = 0#_
       · simp [hz]
       · simp [hz])
  | cbnz w r =>
    cases w <;>
      (dsimp only [armMkCond, armBrCondEval, Directive.interp, Instr.interp, Operation.interp]
       simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
       by_cases hz : s.regs.getRegOrZr r = 0#_
       · simp [hz]
       · simp [hz])
  | tbz w r bit =>
    cases w <;>
      (dsimp only [armMkCond, armBrCondEval, Directive.interp, Instr.interp, Operation.interp]
       simp only [t_step_simp, MemWidth.bits]
       by_cases hbt : (s.regs.getRegOrZr r).getLsbD bit = true
       · simp [hbt]
       · simp [hbt])
  | tbnz w r bit =>
    cases w <;>
      (dsimp only [armMkCond, armBrCondEval, Directive.interp, Instr.interp, Operation.interp]
       simp only [t_step_simp, MemWidth.bits]
       by_cases hbt : (s.regs.getRegOrZr r).getLsbD bit = true
       · simp [hbt]
       · simp [hbt])

private theorem pair_brCond_step_eventually (hp : PairHost) {idx : Nat} {bc : ArmBrCond} {l : Sym}
    (hget : (pairMach.prog hp)[idx]? = some (armMkCond bc l))
    {s : MachineData} {post : PairState → Prop}
    (ht : armBrCondEval s bc = true →
      Eventually (pairMach.step hp) post ⟨s, pairMach.labelAddr hp l⟩)
    (hf : armBrCondEval s bc = false →
      Eventually (pairMach.step hp) post ⟨s, pairMach.addrOf hp (idx + 1)⟩) :
    Eventually (pairMach.step hp) post ⟨s, pairMach.addrOf hp idx⟩ := by
  obtain ⟨hbase, hstep, ha0, ha1⟩ :=
    origProg_single_step hget (armMkCond_not_pairMem bc l) (Or.inl (armMkCond_not_pairMid bc l))
  letI := hp.base
  have hinf : [armMkCond bc l].IsInfixAt Host.prog (baseIdxOf hp idx) :=
    List.isInfixAt_iff_getElem?.mpr fun i hi => by
      cases i with | zero => simpa using hbase | succ _ => simp at hi
  have harm : Eventually (armMach.step hp.base)
      (fun ms => Eventually (pairMach.step hp) post ⟨ms.data, .real ms.pc⟩)
      ⟨s, Host.addrOf (baseIdxOf hp idx)⟩ := by
    refine Host.eventually_of_interp (d := armMkCond bc l) (p := []) hinf ?_
    rw [armMkCond_interp_all]
    cases hb : armBrCondEval s bc
    · simpa [Kraken.Effects.All] using by
        have := hf hb
        dsimp only [pairMach] at this ⊢
        rw [ha1, hstep] at this
        exact this
    · simpa [Kraken.Effects.All, pairMach, hostLabel] using ht hb
  have hev := eventually_pair_of_arm hp harm
  dsimp only [pairMach]
  rw [ha0]
  refine eventually_bind hev fun st hst => by
    rcases st with ⟨sd, pc⟩
    cases pc with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
    | real pc' => exact hst

/-! ## 5. Dual-Start Contradictions (`RET`, `BL`) & Main Simulation (`arm_sim_branchHost`) -/

private theorem arm_sim_branchHost_ret_false
    {c : List Directive} (l? : Option Sym) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (Qfall Qjmp : MachineData → Prop) (s' : MachineData) (ra : Int64)
    (hev1 :
      let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = armMach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = armMach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      Eventually (armMach.step h1) (mkPost h1) ⟨s', ra⟩)
    (hev2 :
      let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = armMach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = armMach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      Eventually (armMach.step h2) (mkPost h2) ⟨s', ra⟩) : False := by
  let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
  let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
  rcases int64_disjoint_ranges (a := ra) (n := c.length + 2) (by omega) with hout1 | hout2
  · have hnil := branchHost_directivesAtAddress_nil c l? 0x10000000 hlen (hsz1 0x10000000) hout1
    rcases eventually_of_directivesAtAddress_nil h1 hnil hev1 with ⟨heq, _⟩ | ⟨_, heq, _⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      exact hout1 c.length (by omega) heq
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      exact hout1 (c.length + 1) (by omega) heq
  · have hnil := branchHost_directivesAtAddress_nil c l? 0x90000000 hlen (hsz1 0x90000000) hout2
    rcases eventually_of_directivesAtAddress_nil h2 hnil hev2 with ⟨heq, _⟩ | ⟨_, heq, _⟩
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
      exact hout2 c.length (by omega) heq
    · dsimp only at heq
      rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
      exact hout2 (c.length + 1) (by omega) heq

private theorem arm_sim_branchHost_call_false
    {c : List Directive} (l? : Option Sym) (hlen : c.length < 2 ^ 30 + 2)
    (hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1)
    (hnl : Rega.NoLab armTarget.toIsa c)
    (Qfall Qjmp : MachineData → Prop)
    (hQjmp_x30 : ∀ s1 s2, Qjmp s1 → Qjmp s2 →
      armMach.getGpr s1 (.reg .X30) = armMach.getGpr s2 (.reg .X30))
    (s : MachineData) (i : Nat) (hlt : i < c.length) (calSym : Sym)
    (hev1 :
      let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = armMach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = armMach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      Eventually (armMach.step h1) (mkPost h1)
        ⟨wr s .X30 (@Host.addrOf h1 (i + 1)).toBitVec, armMach.labelAddr h1 calSym⟩)
    (hev2 :
      let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
      let mkPost (h : Host) : MachineState → Prop := fun st =>
        (st.pc = armMach.addrOf h c.length ∧ Qfall st.data) ∨
        (l?.isSome = true ∧ st.pc = armMach.addrOf h (c.length + 1) ∧ Qjmp st.data)
      Eventually (armMach.step h2) (mkPost h2)
        ⟨wr s .X30 (@Host.addrOf h2 (i + 1)).toBitVec, armMach.labelAddr h2 calSym⟩) : False := by
  let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
  let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
  have hunres_out : ∀ (a : Int64) (d1 d2 : MachineData),
      Eventually (armMach.step h1)
        (fun st => (st.pc = armMach.addrOf h1 c.length ∧ Qfall st.data) ∨
          (l?.isSome = true ∧ st.pc = armMach.addrOf h1 (c.length + 1) ∧ Qjmp st.data))
        ⟨d1, a⟩ →
      Eventually (armMach.step h2)
        (fun st => (st.pc = armMach.addrOf h2 c.length ∧ Qfall st.data) ∨
          (l?.isSome = true ∧ st.pc = armMach.addrOf h2 (c.length + 1) ∧ Qjmp st.data))
        ⟨d2, a⟩ → False := fun a d1 d2 he1 he2 => by
    rcases int64_disjoint_ranges (a := a) (n := c.length + 2) (by omega) with hout1 | hout2
    · have hnil := branchHost_directivesAtAddress_nil c l? 0x10000000 hlen (hsz1 0x10000000) hout1
      rcases eventually_of_directivesAtAddress_nil h1 hnil he1 with ⟨heq, _⟩ | ⟨_, heq, _⟩
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at heq
        exact hout1 c.length (by omega) heq
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at heq
        exact hout1 (c.length + 1) (by omega) heq
    · have hnil := branchHost_directivesAtAddress_nil c l? 0x90000000 hlen (hsz1 0x90000000) hout2
      rcases eventually_of_directivesAtAddress_nil h2 hnil he2 with ⟨heq, _⟩ | ⟨_, heq, _⟩
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at heq
        exact hout2 c.length (by omega) heq
      · dsimp only at heq
        rw [branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at heq
        exact hout2 (c.length + 1) (by omega) heq
  dsimp only at hev1 hev2
  cases hlq : l? with
  | none =>
    have hz1 : armMach.labelAddr h1 calSym = unresolvedLabel calSym := by
      simp only [h1, hlq]; exact branchHost_labelAddr_none c 0x10000000 hlen _ hnl calSym
    have hz2 : armMach.labelAddr h2 calSym = unresolvedLabel calSym := by
      simp only [h2, hlq]; exact branchHost_labelAddr_none c 0x90000000 hlen _ hnl calSym
    change Eventually (armMach.step h1) _ ⟨_, armMach.labelAddr h1 calSym⟩ at hev1
    change Eventually (armMach.step h2) _ ⟨_, armMach.labelAddr h2 calSym⟩ at hev2
    rw [hz1] at hev1; rw [hz2] at hev2; exact hunres_out _ _ _ hev1 hev2
  | some l =>
    have hlab1 : armMach.labelAddr h1 calSym =
        if calSym = l then (0x10000000 : Int64) + Int64.ofNat (c.length + 1)
        else unresolvedLabel calSym := by
      simp only [h1, hlq]; exact branchHost_labelAddr_some c l 0x10000000 hlen _ hnl calSym
    have hlab2 : armMach.labelAddr h2 calSym =
        if calSym = l then (0x90000000 : Int64) + Int64.ofNat (c.length + 1)
        else unresolvedLabel calSym := by
      simp only [h2, hlq]; exact branchHost_labelAddr_some c l 0x90000000 hlen _ hnl calSym
    change Eventually (armMach.step h1) _ ⟨_, armMach.labelAddr h1 calSym⟩ at hev1
    change Eventually (armMach.step h2) _ ⟨_, armMach.labelAddr h2 calSym⟩ at hev2
    rw [hlab1] at hev1; rw [hlab2] at hev2
    by_cases hcl : calSym = l
    · subst hcl
      simp only [↓reduceIte] at hev1 hev2
      rw [← branchHost_machAddrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at hev1
      rw [← branchHost_machAddrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at hev2
      have hqj1 : Qjmp (wr s .X30 (@Host.addrOf h1 (i + 1)).toBitVec) := by
        cases hev1 with
        | done _ hp =>
          rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega),
                branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
          · exact hqj
        | step _ mid_t htr_t _ =>
          subst hlq
          exact False.elim
            (branchHost_step1_label_end_false c calSym 0x10000000 hlen _ _ mid_t htr_t)
      have hqj2 : Qjmp (wr s .X30 (@Host.addrOf h2 (i + 1)).toBitVec) := by
        cases hev2 with
        | done _ hp =>
          rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega),
                branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
          · exact hqj
        | step _ mid_t htr_t _ =>
          subst hlq
          exact False.elim
            (branchHost_step1_label_end_false c calSym 0x90000000 hlen _ _ mid_t htr_t)
      have hx_eq := hQjmp_x30 _ _ hqj1 hqj2
      dsimp only [armMach] at hx_eq
      rw [get_wr_same, get_wr_same] at hx_eq
      rw [branchHost_addrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega),
          branchHost_addrOf_le c l? 0x90000000 hlen (hsz1 0x90000000) (by omega)] at hx_eq
      exact dual_start_addr_ne (by omega) hx_eq
    · simp only [hcl, ↓reduceIte] at hev1 hev2; exact hunres_out _ _ _ hev1 hev2

private theorem arm_sim_branchHost (hl : LayoutHost pairTarget armLayoutOps)
    {k : Nat} {c : List Directive} (l? : Option Sym)
    (_hk : k < hl.origCode.length) (hkle : k + c.length ≤ hl.origCode.length + 1)
    (hc : c.IsInfixAt (BlockLayout.origProg armPadDir hl) k)
    (hnl : Rega.NoLab pairTarget.toIsa c)
    (Qfall : MachineData → Prop) (Qjmp : MachineData → Prop)
    (post : PairState → Prop)
    (hQfall : ∀ s', Qfall s' → k + c.length ≤ hl.origCode.length →
      Eventually (pairMach.step hl.base) post ⟨s', layoutAddrOf hl (k + c.length)⟩)
    (hQjmp : ∀ l s', l? = some l → Qjmp s' →
      Eventually (pairMach.step hl.base) post ⟨s', pairMach.labelAddr hl.base l⟩)
    (hQjmp_x30 : ∀ s1 s2, Qjmp s1 → Qjmp s2 →
      armMach.getGpr s1 (.reg .X30) = armMach.getGpr s2 (.reg .X30)) :
    let hlen : c.length < 2 ^ 30 + 2 := by have := hl.hlen; omega
    let hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
      have hget := List.isInfixAt_iff_getElem?.mp hc idx hidx
      rw [origProg_getElem? armPadDir hl (k + idx)] at hget
      refine dir_size_one_of_reloc_or_pad (branchLayout start) (fun _ => rfl)
        (fun l heq => hnl l (by
          change Kraken.Directive.label l ∈ c; rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
      by_cases hlt : k + idx < hl.origCode.length
      · simp only [hlt, ↓reduceIte] at hget
        exact Or.inl (hl.hrel _ (List.mem_of_getElem? hget))
      · have heq : k + idx = hl.origCode.length := by omega
        simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hget
        have hd_pad : c[idx] = armPadDir := (Option.some.inj hget).symm
        exact Or.inr hd_pad
    let h1 := mkBranchHost c l? 0x10000000 hlen (hsz1 0x10000000)
    let h2 := mkBranchHost c l? 0x90000000 hlen (hsz1 0x90000000)
    let mkPost (h : Host) : MachineState → Prop := fun st =>
      (st.pc = armMach.addrOf h c.length ∧ Qfall st.data) ∨
      (l?.isSome = true ∧ st.pc = armMach.addrOf h (c.length + 1) ∧ Qjmp st.data)
    ∀ (i : Nat) (s : MachineData), i ≤ c.length →
      Eventually (armMach.step h1) (mkPost h1) ⟨s, armMach.addrOf h1 i⟩ →
      Eventually (armMach.step h2) (mkPost h2) ⟨s, armMach.addrOf h2 i⟩ →
      (i = c.length → k + c.length ≤ hl.origCode.length) →
      Eventually (pairMach.step hl.base) post ⟨s, layoutAddrOf hl (k + i)⟩ := by
  intro hlen hsz1 h1 h2 mkPost i s hi hev1 hev2 hlast_ok
  suffices H : ∀ (st1 : MachineState), Eventually (armMach.step h1) (mkPost h1) st1 →
      ∀ (i : Nat), i ≤ c.length → st1.pc = armMach.addrOf h1 i →
      Eventually (armMach.step h2) (mkPost h2) ⟨st1.data, armMach.addrOf h2 i⟩ →
      (i = c.length → k + c.length ≤ hl.origCode.length) →
      Eventually (pairMach.step hl.base) post ⟨st1.data, layoutAddrOf hl (k + i)⟩ by
    exact H ⟨s, armMach.addrOf h1 i⟩ hev1 i hi rfl hev2 hlast_ok
  intro st1 hev1
  induction hev1 with
  | done st1 hp1 =>
    intro i hi hpc1 _ hlast_ok
    rcases hp1 with ⟨heq, hqf⟩ | ⟨_, heq, _⟩
    · rw [hpc1, branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega),
          branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
      have hiEq : i = c.length := int64_add_ofNat_inj (by omega) (by omega) heq
      subst hiEq
      exact hQfall st1.data hqf (hlast_ok rfl)
    · rw [hpc1, branchHost_machAddrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega),
          branchHost_machAddrOf_le c l? 0x10000000 hlen (hsz1 0x10000000) (by omega)] at heq
      have hiEq : i = c.length + 1 := int64_add_ofNat_inj (by omega) (by omega) heq
      omega
  | step st1 mid1 htr1 hnext1 ih =>
    intro i hi hpc1 hev2 hlast_ok
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hpad : (branchProg c l?)[c.length]? = some armPadDir := by
        unfold branchProg
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        cases l? <;> rfl
      rw [show st1 = ⟨st1.data, armMach.addrOf h1 c.length⟩ from by cases st1; simp_all] at htr1
      exact False.elim (branchHost_step1_pad_false c l? 0x10000000 hlen _ hpad st1.data mid1 htr1)
    · have hstep2 : ∃ mid2, armMach.step h2 ⟨st1.data, armMach.addrOf h2 i⟩ mid2 ∧
          (∀ st2, mid2 st2 → Eventually (armMach.step h2) (mkPost h2) st2) := by
        cases hev2 with
        | done _ hp2 =>
          exfalso
          rcases hp2 with ⟨heq, _⟩ | ⟨_, heq, _⟩
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega),
                branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
          · dsimp only at heq
            rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega),
                branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
            have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
        | step _ mid2 htr2 hnext2 => exact ⟨mid2, htr2, hnext2⟩
      obtain ⟨mid2, htr2, hnext2⟩ := hstep2
      have hget_c : (branchProg c l?)[i]? = some c[i] := by
        simp [branchProg, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
      have hget_orig := List.isInfixAt_iff_getElem?.mp hc i hlt
      rw [origProg_getElem? armPadDir hl (k + i)] at hget_orig
      by_cases hki : k + i < hl.origCode.length
      · simp only [hki, ↓reduceIte] at hget_orig
        have hrel_ci : armDirRelocatable c[i] = true :=
          hl.hrel c[i] (List.mem_of_getElem? hget_orig)
        have hpos1 : 0 < h1.layout.size i := by
          rw [Kraken.LayoutSpec.toLayout_size (branchLayout 0x10000000) hget_c]
          cases hc_i : c[i] with
          | instr _ => exact Nat.zero_lt_one
          | label l =>
            exact absurd (by
              change Kraken.Directive.label l ∈ c; rw [← hc_i]; exact List.getElem_mem hlt) (hnl l)
          | byteArray _ | word _ _ => rw [hc_i] at hrel_ci; cases hrel_ci
        have hpos2 : 0 < h2.layout.size i := by
          rw [Kraken.LayoutSpec.toLayout_size (branchLayout 0x90000000) hget_c]
          cases hc_i : c[i] with
          | instr _ => exact Nat.zero_lt_one
          | label l =>
            exact absurd (by
              change Kraken.Directive.label l ∈ c; rw [← hc_i]; exact List.getElem_mem hlt) (hnl l)
          | byteArray _ | word _ _ => rw [hc_i] at hrel_ci; cases hrel_ci
        rw [show st1 = ⟨st1.data, armMach.addrOf h1 i⟩ from by cases st1; simp_all] at htr1
        have hi1 := (@Host.step1_iff_interp h1 i c[i] hget_c hpos1 mid1 st1.data).mp htr1
        have hi2 := (@Host.step1_iff_interp h2 i c[i] hget_c hpos2 mid2 st1.data).mp htr2
        have haddr_ki : layoutAddrOf hl (k + i) =
            pairMach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i)) := by
          simp [layoutAddrOf, Nat.le_of_lt hki]
        have haddr_ki1 : layoutAddrOf hl (k + (i + 1)) =
            pairMach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i + 1)) := by
          have hle1 : k + (i + 1) ≤ hl.origCode.length := by omega
          simp [layoutAddrOf, hle1]
          rw [show k + (i + 1) = k + i + 1 from by omega]
        have hlast_next : i + 1 = c.length → k + c.length ≤ hl.origCode.length :=
          fun heq => by omega
        have hreach_lbl : ∀ (l : Sym) (s' : MachineData), l? = some l →
            mid1 ⟨s', armMach.addrOf h1 (c.length + 1)⟩ →
            Eventually (pairMach.step hl.base) post ⟨s', pairMach.labelAddr hl.base l⟩ := by
          intro l s' hlq hm1
          have hev_t := hnext1 ⟨s', armMach.addrOf h1 (c.length + 1)⟩ hm1
          cases hev_t with
          | done _ hp =>
            rcases hp with ⟨heq, _⟩ | ⟨_, _, hqj⟩
            · dsimp only at heq
              rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega),
                  branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
              have := int64_add_ofNat_inj (by omega) (by omega) heq; omega
            · exact hQjmp l s' hlq hqj
          | step _ mid_t htr_t _ =>
            subst hlq
            exact False.elim (branchHost_step1_label_end_false c l 0x10000000 hlen _ s' mid_t htr_t)
        have hreach_unres : ∀ (a : Int64) (s' : MachineData),
            mid1 ⟨s', a⟩ → mid2 ⟨s', a⟩ → False := by
          intro a s' hm1 hm2
          rcases int64_disjoint_ranges (a := a) (n := c.length + 2) (by omega) with hout1 | hout2
          · have hev_z := hnext1 ⟨s', a⟩ hm1
            have hnil := branchHost_directivesAtAddress_nil c l? 0x10000000 hlen (hsz1 0x10000000)
              hout1
            rcases eventually_of_directivesAtAddress_nil h1 hnil hev_z with ⟨heq, _⟩ | ⟨_, heq, _⟩
            · dsimp only at heq
              rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
              exact hout1 c.length (by omega) heq
            · dsimp only at heq
              rw [branchHost_addrOf_le c l? 0x10000000 hlen _ (by omega)] at heq
              exact hout1 (c.length + 1) (by omega) heq
          · have hev_z := hnext2 ⟨s', a⟩ hm2
            have hnil := branchHost_directivesAtAddress_nil c l? 0x90000000 hlen (hsz1 0x90000000)
              hout2
            rcases eventually_of_directivesAtAddress_nil h2 hnil hev_z with ⟨heq, _⟩ | ⟨_, heq, _⟩
            · dsimp only at heq
              rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
              exact hout2 c.length (by omega) heq
            · dsimp only at heq
              rw [branchHost_addrOf_le c l? 0x90000000 hlen _ (by omega)] at heq
              exact hout2 (c.length + 1) (by omega) heq
        cases hd_eq : c[i] with
        | label l =>
          exact absurd (by
            change Kraken.Directive.label l ∈ c; rw [← hd_eq]; exact List.getElem_mem hlt) (hnl l)
        | byteArray _ | word _ _ => rw [hd_eq] at hrel_ci; cases hrel_ci
        | instr ins =>
          rw [hd_eq] at hrel_ci hi1 hi2
          rcases ins with ⟨w_ins, rop⟩
          by_cases hsp : armOpStraightPure rop = true
          · have hnot_jmp : armLayoutOps.jmpOf? (.instr ⟨w_ins, rop⟩) = none := by
              cases w_ins <;> cases rop <;> first | rfl | cases hsp
            have hnot_cond : armLayoutOps.condOf? (.instr ⟨w_ins, rop⟩) = none := by
              cases w_ins <;> cases rop <;> first | rfl | cases hsp
            have hnot_nf : armLayoutOps.isNoFall (.instr ⟨w_ins, rop⟩) = false := by
              cases w_ins <;> cases rop <;> first | rfl | cases hsp
            obtain ⟨hnew_d, hnf_or_reach, _⟩ := hl.hp2 (k + i) (.instr ⟨w_ins, rop⟩)
              (hd_eq ▸ hget_orig) rfl (fun _ hj' => by rw [hnot_jmp] at hj'; cases hj')
              (fun _ _ hc' => by rw [hnot_cond] at hc'; cases hc')
            have hreach : ReachesByLabelsOrJmp armLayoutOps (layoutDirs armLayoutOps hl.origCode)
                (hl.mapIdx (k + i) + 1) (hl.mapIdx (k + i + 1)) := by
              rcases hnf_or_reach with hnf | hr
              · rw [hnot_nf] at hnf; cases hnf
              · exact hr
            have hpair_d : (origProg hl.base)[hl.k0 + hl.mapIdx (k + i)]? =
                some (.instr ⟨w_ins, rop⟩) := pair_base_get_of_new hl hnew_d
            have hpure_d : isPureDir (.instr ⟨w_ins, rop⟩) = true :=
              isPureOp_of_armOpStraightPure hsp
            rw [haddr_ki]
            refine Eventually.step _ _
              (origProg_pure_step hpair_d hpure_d (Kraken.Executable.labels hl.base.base.exe)
                (armMach.addrOf h1 i) (armMach.addrOf h1 (i + 1)) st1.data
                (fun ms => Eventually (pairMach.step hl.base) post ms) ?_)
              (fun _ h => h)
            simp only [Directive.interp, Instr.interp, Kraken.Effects.All] at hi1 hi2 ⊢
            refine armOpStraightPure_zip hsp st1.data _ _ _ hi1 hi2 fun s' hm1 hm2 => ?_
            change Eventually (pairMach.step hl.base) post
              ⟨s', pairMach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i) + 1)⟩
            rw [show hl.k0 + hl.mapIdx (k + i) + 1 = hl.k0 + (hl.mapIdx (k + i) + 1) from by omega]
            refine pair_reaches_base hl hreach ?_
            rw [← haddr_ki1]
            exact ih ⟨s', armMach.addrOf h1 (i + 1)⟩ hm1 (i + 1) hlt rfl
              (hnext2 ⟨s', armMach.addrOf h2 (i + 1)⟩ hm2) hlast_next
          · cases hbc : armLayoutOps.condOf? (.instr ⟨w_ins, rop⟩) with
            | some pbc =>
              rcases pbc with ⟨bc, tgtSym⟩
              have hc_eq : Kraken.Directive.instr ⟨w_ins, rop⟩ = armMkCond bc tgtSym :=
                armLayoutOps_law.eq_mkCond_of_condOf _ bc tgtSym hbc
              rw [hc_eq] at hi1 hi2
              simp only [armMkCond_interp_all] at hi1 hi2
              rw [haddr_ki]
              rw [hd_eq, hc_eq] at hget_orig
              have htrue : armBrCondEval st1.data bc = true →
                  Eventually (pairMach.step hl.base) post
                    ⟨st1.data, pairMach.labelAddr hl.base tgtSym⟩ := fun hev => by
                simp only [hev, ↓reduceIte] at hi1 hi2
                cases hlq : l? with
                | none =>
                  have hz1 : armMach.labelAddr h1 tgtSym =
                      unresolvedLabel tgtSym := by
                    simp only [h1, hlq]
                    exact branchHost_labelAddr_none c 0x10000000 hlen _ hnl tgtSym
                  have hz2 : armMach.labelAddr h2 tgtSym =
                      unresolvedLabel tgtSym := by
                    simp only [h2, hlq]
                    exact branchHost_labelAddr_none c 0x90000000 hlen _ hnl tgtSym
                  change mid1 ⟨st1.data, armMach.labelAddr h1 tgtSym⟩ at hi1
                  change mid2 ⟨st1.data, armMach.labelAddr h2 tgtSym⟩ at hi2
                  rw [hz1] at hi1; rw [hz2] at hi2
                  exact False.elim (hreach_unres _ st1.data hi1 hi2)
                | some l =>
                  have hlab1 : armMach.labelAddr h1 tgtSym =
                      if tgtSym = l then (0x10000000 : Int64) + Int64.ofNat (c.length + 1)
                      else unresolvedLabel tgtSym := by
                    simp only [h1, hlq]
                    exact branchHost_labelAddr_some c l 0x10000000 hlen _ hnl tgtSym
                  have hlab2 : armMach.labelAddr h2 tgtSym =
                      if tgtSym = l then (0x90000000 : Int64) + Int64.ofNat (c.length + 1)
                      else unresolvedLabel tgtSym := by
                    simp only [h2, hlq]
                    exact branchHost_labelAddr_some c l 0x90000000 hlen _ hnl tgtSym
                  change mid1 ⟨st1.data, armMach.labelAddr h1 tgtSym⟩ at hi1
                  change mid2 ⟨st1.data, armMach.labelAddr h2 tgtSym⟩ at hi2
                  rw [hlab1] at hi1; rw [hlab2] at hi2
                  by_cases htl : tgtSym = l
                  · subst htl
                    simp only [↓reduceIte] at hi1
                    have hm1 : mid1 ⟨st1.data, armMach.addrOf h1 (c.length + 1)⟩ := by
                      rw [branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega)]; exact hi1
                    exact hreach_lbl tgtSym st1.data hlq hm1
                  · simp only [htl, ↓reduceIte] at hi1 hi2
                    exact False.elim (hreach_unres _ st1.data hi1 hi2)
              have hfalse : armBrCondEval st1.data bc = false →
                  Eventually (pairMach.step hl.base) post
                    ⟨st1.data, pairMach.addrOf hl.base (hl.k0 + hl.mapIdx (k + i + 1))⟩ :=
                fun hev => by
                simp only [hev, Bool.false_eq_true, ↓reduceIte] at hi1 hi2
                rw [← haddr_ki1]
                exact ih ⟨st1.data, armMach.addrOf h1 (i + 1)⟩ hi1 (i + 1) hlt rfl
                  (hnext2 ⟨st1.data, armMach.addrOf h2 (i + 1)⟩ hi2) hlast_next
              by_cases hmem : Kraken.Directive.label tgtSym ∈ hl.origCode
              · rcases hl.hp4 (k + i) bc tgtSym hget_orig hmem with
                  ⟨hnew_jcc, hreach⟩ | ⟨l2, jl2, hnew_neg, hjl2, hsame2, hfall1⟩
                · have hpair_jcc : (pairMach.prog hl.base)[hl.k0 + hl.mapIdx (k + i)]? =
                      some (armMkCond bc tgtSym) := pair_base_get_of_new hl hnew_jcc
                  exact pair_brCond_step_eventually hl.base hpair_jcc htrue fun hev => by
                    rw [show hl.k0 + hl.mapIdx (k + i) + 1 = hl.k0 + (hl.mapIdx (k + i) + 1)
                      from by omega]
                    exact pair_reaches_base hl hreach (hfalse hev)
                · have hpair_neg : (pairMach.prog hl.base)[hl.k0 + hl.mapIdx (k + i)]? =
                      some (armMkCond bc.neg l2) := pair_base_get_of_new hl hnew_neg
                  refine pair_brCond_step_eventually hl.base hpair_neg (fun hneg => ?_)
                    (fun hneg => ?_)
                  · rw [armBrCondEval_neg, Bool.not_eq_true'] at hneg
                    rw [pair_labelAddr_of_newCode hl hjl2, pair_addrOf_sameAddr hl hsame2]
                    exact hfalse hneg
                  · rw [armBrCondEval_neg, Bool.not_eq_false'] at hneg
                    rw [show hl.k0 + hl.mapIdx (k + i) + 1 = hl.k0 + (hl.mapIdx (k + i) + 1)
                      from by omega]
                    rcases hfall1 with ⟨jl1, hjl1, hsame1⟩ | hnew_jmp1
                    · rw [pair_addrOf_sameAddr hl hsame1, ← pair_labelAddr_of_newCode hl hjl1]
                      exact htrue hneg
                    · have hpair_jmp1 : (pairMach.prog hl.base)[hl.k0 + (hl.mapIdx (k + i) + 1)]? =
                          some (armMkJmp tgtSym) := pair_base_get_of_new hl hnew_jmp1
                      exact pair_jmp_step_eventually hl.base hpair_jmp1 (htrue hneg)
              · obtain ⟨hnew_jcc, hnf_or_reach, _⟩ :=
                  hl.hp2 (k + i) (armMkCond bc tgtSym) hget_orig
                    (by rw [show armMkCond bc tgtSym = armLayoutOps.mkCond bc tgtSym from rfl]
                        exact armLayoutOps_law.labelOf_mkCond bc tgtSym)
                    (fun _ hj' => by
                      rw [show armMkCond bc tgtSym = armLayoutOps.mkCond bc tgtSym from rfl,
                        armLayoutOps_law.jmpOf_mkCond] at hj'
                      cases hj')
                    (fun _ l' hc' => by
                      rw [show armMkCond bc tgtSym = armLayoutOps.mkCond bc tgtSym from rfl,
                        armLayoutOps_law.condOf_mkCond] at hc'
                      obtain ⟨_, rfl⟩ := Option.some.inj hc'
                      exact hmem)
                have hreach : ReachesByLabelsOrJmp armLayoutOps
                    (layoutDirs armLayoutOps hl.origCode)
                    (hl.mapIdx (k + i) + 1) (hl.mapIdx (k + i + 1)) := by
                  rcases hnf_or_reach with hnf | hr
                  · rw [show armMkCond bc tgtSym = armLayoutOps.mkCond bc tgtSym from rfl,
                      armLayoutOps_law.isNoFall_mkCond] at hnf
                    cases hnf
                  · exact hr
                have hpair_jcc : (pairMach.prog hl.base)[hl.k0 + hl.mapIdx (k + i)]? =
                    some (armMkCond bc tgtSym) := pair_base_get_of_new hl hnew_jcc
                exact pair_brCond_step_eventually hl.base hpair_jcc htrue fun hev => by
                  rw [show hl.k0 + hl.mapIdx (k + i) + 1 = hl.k0 + (hl.mapIdx (k + i) + 1)
                    from by omega]
                  exact pair_reaches_base hl hreach (hfalse hev)
            | none =>
              cases w_ins with
              | W32 =>
                cases rop with
                | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
                  cases tgt <;> first | (cases hrel_ci; done) | (cases hbc; done)
                | _ => exact absurd hrel_ci hsp
              | W64 =>
                cases rop with
                | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
                  cases tgt <;> first | (cases hrel_ci; done) | (cases hbc; done)
                | B_cond cc tgt =>
                  cases tgt with
                  | label _ =>
                    have hinv : armCondInvertible cc = true := hrel_ci
                    cases cc <;> first | (cases hinv; done) | (cases hbc; done)
                  | _ => cases hrel_ci
                | B tgt =>
                  cases tgt <;> try (cases hrel_ci; done)
                  rename_i tgtSym
                  dsimp only [Directive.interp, Instr.interp, Operation.interp,
                    ConstExpr.evalBranchTarget, Kraken.Effects.All] at hi1 hi2
                  cases hlq : l? with
                  | none =>
                    have hz1 : armMach.labelAddr h1 tgtSym =
                        unresolvedLabel tgtSym := by
                      simp only [h1, hlq]
                      exact branchHost_labelAddr_none c 0x10000000 hlen _ hnl tgtSym
                    have hz2 : armMach.labelAddr h2 tgtSym =
                        unresolvedLabel tgtSym := by
                      simp only [h2, hlq]
                      exact branchHost_labelAddr_none c 0x90000000 hlen _ hnl tgtSym
                    change mid1 ⟨st1.data, armMach.labelAddr h1 tgtSym⟩ at hi1
                    change mid2 ⟨st1.data, armMach.labelAddr h2 tgtSym⟩ at hi2
                    rw [hz1] at hi1; rw [hz2] at hi2
                    exact False.elim (hreach_unres _ st1.data hi1 hi2)
                  | some l =>
                    have hlab1 : armMach.labelAddr h1 tgtSym =
                        if tgtSym = l then (0x10000000 : Int64) + Int64.ofNat (c.length + 1)
                        else unresolvedLabel tgtSym := by
                      simp only [h1, hlq]
                      exact branchHost_labelAddr_some c l 0x10000000 hlen _ hnl tgtSym
                    have hlab2 : armMach.labelAddr h2 tgtSym =
                        if tgtSym = l then (0x90000000 : Int64) + Int64.ofNat (c.length + 1)
                        else unresolvedLabel tgtSym := by
                      simp only [h2, hlq]
                      exact branchHost_labelAddr_some c l 0x90000000 hlen _ hnl tgtSym
                    change mid1 ⟨st1.data, armMach.labelAddr h1 tgtSym⟩ at hi1
                    change mid2 ⟨st1.data, armMach.labelAddr h2 tgtSym⟩ at hi2
                    rw [hlab1] at hi1; rw [hlab2] at hi2
                    by_cases htl : tgtSym = l
                    · subst htl
                      simp only [↓reduceIte] at hi1
                      have hm1 : mid1 ⟨st1.data, armMach.addrOf h1 (c.length + 1)⟩ := by
                        rw [branchHost_machAddrOf_le c l? 0x10000000 hlen _ (by omega)]; exact hi1
                      have hcont_l := hreach_lbl tgtSym st1.data hlq hm1
                      rw [haddr_ki]
                      rw [hd_eq] at hget_orig
                      change hl.origCode[k + i]? = some (armMkJmp tgtSym) at hget_orig
                      by_cases hmem : Kraken.Directive.label tgtSym ∈ hl.origCode
                      · rcases hl.hp3 (k + i) tgtSym hget_orig hmem with
                          ⟨jl, hjl, hsame⟩ | hnew_jmp
                        · rw [pair_addrOf_sameAddr hl hsame, ← pair_labelAddr_of_newCode hl hjl]
                          exact hcont_l
                        · have hpair_jmp : (pairMach.prog hl.base)[hl.k0 + hl.mapIdx (k + i)]? =
                              some (armMkJmp tgtSym) := pair_base_get_of_new hl hnew_jmp
                          exact pair_jmp_step_eventually hl.base hpair_jmp hcont_l
                      · obtain ⟨hnew_jmp, _, _⟩ := hl.hp2 (k + i) (armMkJmp tgtSym) hget_orig rfl
                          (fun l' hl' => by
                            cases hl'; exact hmem)
                          (fun _ _ hc' => by cases hc')
                        have hpair_jmp : (pairMach.prog hl.base)[hl.k0 + hl.mapIdx (k + i)]? =
                            some (armMkJmp tgtSym) := pair_base_get_of_new hl hnew_jmp
                        exact pair_jmp_step_eventually hl.base hpair_jmp hcont_l
                    · simp only [htl, ↓reduceIte] at hi1 hi2
                      exact False.elim (hreach_unres _ st1.data hi1 hi2)
                | BL tgt =>
                  cases tgt <;> try (cases hrel_ci; done)
                  rename_i calSym
                  exfalso
                  simp only [t_step_simp, Reg64s.setRegOrZr_reg64] at hi1 hi2
                  rw [show BitVec.ofInt 64 (@Host.addrOf h1 (i + 1)).toInt =
                      (@Host.addrOf h1 (i + 1)).toBitVec by
                    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]] at hi1
                  rw [show BitVec.ofInt 64 (@Host.addrOf h2 (i + 1)).toInt =
                      (@Host.addrOf h2 (i + 1)).toBitVec by
                    rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]] at hi2
                  exact arm_sim_branchHost_call_false l? hlen hsz1 hnl Qfall Qjmp hQjmp_x30
                    st1.data i hlt calSym (hnext1 _ hi1) (hnext2 _ hi2)
                | RET _ =>
                  exfalso
                  simp only [t_step_simp] at hi1 hi2
                  exact arm_sim_branchHost_ret_false l? hlen hsz1 Qfall Qjmp _ _
                    (hnext1 _ hi1) (hnext2 _ hi2)
                | _ => exact absurd hrel_ci hsp
      · have heq_ki : k + i = hl.origCode.length := by omega
        simp only [heq_ki, Nat.lt_irrefl, ↓reduceIte] at hget_orig
        have hpad_i : (branchProg c l?)[i]? = some armPadDir :=
          by rw [hget_c, ← Option.some.inj hget_orig]
        rw [show st1 = ⟨st1.data, armMach.addrOf h1 i⟩ from by cases st1; simp_all] at htr1
        exact False.elim
          (branchHost_step1_pad_false c l? 0x10000000 hlen _ hpad_i st1.data mid1 htr1)

/-! ## 6. Instantiating `LayoutHostSpec pairTarget armLayoutOps` & Main Theorem -/

private theorem arm_noLab_infix_cases (hl : LayoutHost pairTarget armLayoutOps)
    {k : Nat} {c : List Directive}
    (hnl : Rega.NoLab pairTarget.toIsa c) (hc : c.IsInfixAt (BlockLayout.origProg armPadDir hl) k) :
    c = [] ∨ (k < hl.origCode.length ∧ k + c.length ≤ hl.origCode.length + 1) ∨
      c = [armPadDir] := by
  cases c with
  | nil => exact Or.inl rfl
  | cons d0 rest =>
    have hget0 : (BlockLayout.origProg armPadDir hl)[k]? = some d0 := by
      simpa using List.isInfixAt_iff_getElem?.mp hc 0 (Nat.zero_lt_succ _)
    have hnl_of : ∀ x ∈ d0 :: rest, armLayoutOps.labelOf? x = none := fun x hx => by
      cases h : armLayoutOps.labelOf? x with
      | none => rfl
      | some l =>
        have hx_eq : x = Kraken.Directive.label l := armLayoutOps_law.eq_mkLabel_of_labelOf x l h
        exact False.elim (hnl l (by
          change Kraken.Directive.label l ∈ d0 :: rest; rw [← hx_eq]; exact hx))
    by_cases hk : k < hl.origCode.length
    · right; left; refine ⟨hk, ?_⟩
      by_cases hle : k + (d0 :: rest).length ≤ hl.origCode.length + 1
      · exact hle
      · have hi : hl.origCode.length + 1 - k < (d0 :: rest).length := by omega
        have hget1 : (BlockLayout.origProg armPadDir hl)[hl.origCode.length + 1]? =
            some ((d0 :: rest)[hl.origCode.length + 1 - k]) := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc (hl.origCode.length + 1 - k) hi
          rwa [show k + (hl.origCode.length + 1 - k) = hl.origCode.length + 1 from by omega] at h1
        rw [origProg_getElem? armPadDir hl (hl.origCode.length + 1)] at hget1
        simp only [show ¬(hl.origCode.length + 1 < hl.origCode.length) by omega,
          show ¬(hl.origCode.length + 1 = hl.origCode.length) by omega,
          Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
        split at hget1
        · simp only [Option.some.injEq] at hget1
          have := hnl_of _ (List.getElem_mem hi)
          rw [← hget1] at this; cases this
        · cases hget1
    · right; right
      have hd0_pad : d0 = armPadDir := by
        rw [origProg_getElem? armPadDir hl k] at hget0
        simp only [hk, ↓reduceIte] at hget0
        by_cases h2 : k = hl.origCode.length
        · simp only [h2, ↓reduceIte] at hget0; exact (Option.some.inj hget0).symm
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · split at hget0
            · have heq0 := (Option.some.inj hget0).symm
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [heq0] at this; cases this
            · exact (Option.some.inj hget0).symm
          · cases hget0
      cases rest with
      | nil => simp [hd0_pad]
      | cons d1 rest' =>
        exfalso
        have hget1 : (BlockLayout.origProg armPadDir hl)[k + 1]? = some d1 := by
          have h1 := List.isInfixAt_iff_getElem?.mp hc 1 (by simp)
          simpa [List.getElem_cons_succ] using h1
        rw [origProg_getElem? armPadDir hl k] at hget0
        rw [origProg_getElem? armPadDir hl (k + 1)] at hget1
        simp only [hk, show ¬(k + 1 < hl.origCode.length) by omega,
          show ¬(k + 1 = hl.origCode.length) by omega, ↓reduceIte] at hget0 hget1
        by_cases h2 : k = hl.origCode.length
        · subst h2
          simp only [Nat.sub_self, Nat.zero_div, Nat.zero_mod, ↓reduceIte] at hget1
          split at hget1
          · simp only [Option.some.injEq] at hget1
            have := hnl_of d1 (by simp)
            rw [← hget1] at this; cases this
          · cases hget1
        · simp only [h2, ↓reduceIte] at hget0
          split at hget0
          · by_cases hmod : (k - (hl.origCode.length + 1)) % 2 = 0
            · simp only [hmod, ↓reduceIte, Option.some.injEq] at hget0
              have := hnl_of d0 (List.mem_cons_self ..)
              rw [← hget0] at this; cases this
            · have hmod1 : (k + 1 - (hl.origCode.length + 1)) % 2 = 0 := by omega
              simp only [hmod1, ↓reduceIte] at hget1
              split at hget1
              · simp only [Option.some.injEq] at hget1
                have := hnl_of d1 (by simp)
                rw [← hget1] at this; cases this
              · cases hget1
          · cases hget0

private theorem arm_lift_fallsTo (hl : LayoutHost pairTarget armLayoutOps)
    {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List Empty} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : PairState → Prop}
    (hnl : Rega.NoLab pairTarget.toIsa c)
    (hspec : ∀ (h : PairHost) (k' : Nat) (post' : PairState → Prop),
      pairMach.FallsTo armGpr.condReads h k' c gClob vClob fClob s Q post') :
    (layoutMach pairTarget armLayoutOps armPadDir).FallsTo armGpr.condReads hl k c gClob vClob fClob
      s Q post := by
  intro hc hcont
  let hspec_arm : ∀ (h : Host) (k' : Nat) (post' : MachineState → Prop),
      armMach.FallsTo armGpr.condReads h k' c gClob vClob fClob s Q post' :=
    fun h k' post' hci hci_cont => by
      let hp : PairHost := {
        base := h
        origCode := []
        k0 := 0
        hk0 := Nat.zero_le _
        hInfix := ⟨h.prog, by simp [pairDirs]⟩
      }
      have hci' : c.IsInfixAt (pairMach.prog hp) k' := by
        simpa [pairMach, LeanQbe.T.Arm64.origProg, hp, pairDirs] using hci
      have hrea : pairMach.addrOf hp k' = .real (@Host.addrOf h k') := by
        simp [pairMach, pairAddrOf, hp, pairChunks, mapChunksPos]
      have hreab : pairMach.addrOf hp (k' + c.length) = .real (@Host.addrOf h (k' + c.length)) := by
        simp [pairMach, pairAddrOf, hp, pairChunks, mapChunksPos]
      have hev := hspec hp k' (PairPost post') hci' fun s' hq hfr => by
        change Eventually (pairMach.step hp) (PairPost post')
          ⟨s', pairMach.addrOf hp (k' + c.length)⟩
        rw [hreab]
        exact eventually_pair_of_arm hp (hci_cont s' hq hfr)
      change Eventually (pairMach.step hp) (PairPost post') ⟨s, pairMach.addrOf hp k'⟩ at hev
      rw [hrea] at hev
      exact arm_of_eventually_pair hp hev
  rcases arm_noLab_infix_cases hl hnl hc with rfl | ⟨hk, hkle⟩ | rfl
  · let h0 := mkBranchHost [] none 0x10000000 (by decide) (fun _ h => by cases h)
    have hc0 : ([] : List Directive).IsInfixAt h0.prog 0 := ⟨h0.prog, by simp⟩
    have hev0 := hspec_arm h0 0 (fun st => st.pc = armMach.addrOf h0 0 ∧ Q st.data ∧
        armMach.Frame armGpr.condReads s st.data gClob vClob fClob) hc0
      (fun s' hq hfr => Eventually.done _ ⟨rfl, hq, hfr⟩)
    cases hev0 with
    | done _ hp => exact hcont s hp.2.1 hp.2.2
    | step _ mid htr _ =>
      exact False.elim
        (branchHost_step1_pad_false [] none 0x10000000 (by decide) _ (k := 0) rfl s mid htr)
  · have hlen : c.length < 2 ^ 30 + 2 := by have := hl.hlen; omega
    have hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
      have hget := List.isInfixAt_iff_getElem?.mp hc idx hidx
      rw [origProg_getElem? armPadDir hl (k + idx)] at hget
      refine dir_size_one_of_reloc_or_pad (branchLayout start) (fun _ => rfl)
        (fun l heq => hnl l (by
          change Kraken.Directive.label l ∈ c; rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
      by_cases hlt : k + idx < hl.origCode.length
      · simp only [hlt, ↓reduceIte] at hget
        exact Or.inl (hl.hrel _ (List.mem_of_getElem? hget))
      · have heq : k + idx = hl.origCode.length := by omega
        simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hget
        have hd_pad : c[idx] = armPadDir := (Option.some.inj hget).symm
        exact Or.inr hd_pad
    let h1 := mkBranchHost c none 0x10000000 hlen (hsz1 0x10000000)
    let h2 := mkBranchHost c none 0x90000000 hlen (hsz1 0x90000000)
    have hc1 : c.IsInfixAt h1.prog 0 := ⟨[armPadDir], rfl⟩
    have hc2 : c.IsInfixAt h2.prog 0 := ⟨[armPadDir], rfl⟩
    let Qfall : MachineData → Prop := fun s' =>
      Q s' ∧ armMach.Frame armGpr.condReads s s' gClob vClob fClob
    have hev1 := hspec_arm h1 0
      (fun st => (st.pc = armMach.addrOf h1 c.length ∧ Qfall st.data) ∨
        ((none : Option Sym).isSome = true ∧ st.pc = armMach.addrOf h1 (c.length + 1) ∧ False))
      hc1 (fun s' hq hfr => Eventually.done _ (Or.inl ⟨by simp, hq, hfr⟩))
    have hev2 := hspec_arm h2 0
      (fun st => (st.pc = armMach.addrOf h2 c.length ∧ Qfall st.data) ∨
        ((none : Option Sym).isSome = true ∧ st.pc = armMach.addrOf h2 (c.length + 1) ∧ False))
      hc2 (fun s' hq hfr => Eventually.done _ (Or.inl ⟨by simp, hq, hfr⟩))
    simpa [Machine.Run, layoutMach] using
      arm_sim_branchHost hl none hk hkle hc hnl Qfall (fun _ => False) post
        (fun s' hqf _ => hcont s' hqf.1 hqf.2)
        (fun _ _ h => by cases h)
        (fun _ _ h => False.elim h)
        0 s (Nat.zero_le _) hev1 hev2 (fun h0 => by rw [← h0]; omega)
  · exfalso
    let h0 := mkBranchHost [armPadDir] none 0x10000000 (by decide) (fun d hd => by
      simp at hd; subst hd; exact armPadDir_size _ 0)
    have hc0 : [armPadDir].IsInfixAt h0.prog 0 := ⟨[armPadDir], rfl⟩
    have hev0 := hspec_arm h0 0 (fun st => st.pc = armMach.addrOf h0 1) hc0
      (fun _ _ _ => Eventually.done _ rfl)
    cases hev0 with
    | done _ hp =>
      dsimp only at hp
      rw [branchHost_addrOf_le [armPadDir] none 0x10000000 (by decide) _ (by decide),
          branchHost_addrOf_le [armPadDir] none 0x10000000 (by decide) _ (by decide)] at hp
      have := int64_add_ofNat_inj (by decide) (by decide) hp; cases this
    | step _ mid htr _ =>
      exact branchHost_step1_pad_false [armPadDir] none 0x10000000 (by decide) _ (k := 0) rfl s mid
        htr

private theorem arm_lift_branch (hl : LayoutHost pairTarget armLayoutOps)
    {k j : Nat} {l : Sym} {c : List Directive} {fClob : FlagMask} (vb : Bool)
    {s : MachineData} {post : PairState → Prop}
    (hnl : Rega.NoLab pairTarget.toIsa c)
    (hc : c.IsInfixAt (BlockLayout.origProg armPadDir hl) k)
    (hlab : pairMach.labelAddr hl.base l = layoutAddrOf hl j)
    (hcont : ∀ s', pairMach.Frame armGpr.condReads s s' armScratch [] fClob →
      pairMach.mem s' = pairMach.mem s →
      (vb = true → (layoutMach pairTarget armLayoutOps armPadDir).Run hl j s' post) ∧
      (vb = false →
        (layoutMach pairTarget armLayoutOps armPadDir).Run hl (k + c.length) s' post))
    (hspec : ∀ (h : PairHost) (k' j' : Nat) (post' : PairState → Prop),
      c.IsInfixAt (pairMach.prog h) k' →
      pairMach.labelAddr h l = pairMach.addrOf h j' →
      (∀ s', pairMach.Frame armGpr.condReads s s' armScratch [] fClob →
        pairMach.mem s' = pairMach.mem s →
        (vb = true → pairMach.Run h j' s' post') ∧
        (vb = false → pairMach.Run h (k' + c.length) s' post')) →
      pairMach.Run h k' s post') :
    (layoutMach pairTarget armLayoutOps armPadDir).Run hl k s post := by
  let hspec_arm : ∀ (h : Host) (k' j' : Nat) (post' : MachineState → Prop),
      c.IsInfixAt (armMach.prog h) k' →
      armMach.labelAddr h l = armMach.addrOf h j' →
      (∀ s', armMach.Frame armGpr.condReads s s' armScratch [] fClob →
        armMach.mem s' = armMach.mem s →
        (vb = true → armMach.Run h j' s' post') ∧
        (vb = false → armMach.Run h (k' + c.length) s' post')) →
      armMach.Run h k' s post' :=
    fun h k' j' post' hci hlabi hcont_i => by
      let hp : PairHost := {
        base := h
        origCode := []
        k0 := 0
        hk0 := Nat.zero_le _
        hInfix := ⟨h.prog, by simp [pairDirs]⟩
      }
      have hci' : c.IsInfixAt (pairMach.prog hp) k' := by
        simpa [pairMach, LeanQbe.T.Arm64.origProg, hp, pairDirs] using hci
      have ha_fn : ∀ m : Nat, pairMach.addrOf hp m = .real (@Host.addrOf h m) := fun m => by
        simp [pairMach, pairAddrOf, hp, pairChunks, mapChunksPos]
      have hlab' : pairMach.labelAddr hp l = pairMach.addrOf hp j' := by
        rw [ha_fn j']; simpa [pairMach] using congrArg PairAddr.real hlabi
      have hev := hspec hp k' j' (PairPost post') hci' hlab' fun s' hfr hm =>
        ⟨fun ht => by
           change Eventually (pairMach.step hp) (PairPost post') ⟨s', pairMach.addrOf hp j'⟩
           rw [ha_fn j']
           exact eventually_pair_of_arm hp ((hcont_i s' hfr hm).1 ht),
         fun hf => by
           change Eventually (pairMach.step hp) (PairPost post')
             ⟨s', pairMach.addrOf hp (k' + c.length)⟩
           rw [ha_fn (k' + c.length)]
           exact eventually_pair_of_arm hp ((hcont_i s' hfr hm).2 hf)⟩
      change Eventually (pairMach.step hp) (PairPost post') ⟨s, pairMach.addrOf hp k'⟩ at hev
      rw [ha_fn k'] at hev
      exact arm_of_eventually_pair hp hev
  rcases arm_noLab_infix_cases hl hnl hc with rfl | ⟨hk, hkle⟩ | rfl
  · let h0 := mkBranchHost [] (some l) 0x10000000 (by decide) (fun _ h => by cases h)
    have hc0 : ([] : List Directive).IsInfixAt h0.prog 0 := ⟨h0.prog, by simp⟩
    have hlab0 : armMach.labelAddr h0 l = armMach.addrOf h0 1 := by
      rw [branchHost_labelAddr_some [] l 0x10000000 (by decide) _ hnl l,
          branchHost_machAddrOf_le [] (some l) 0x10000000 (by decide) _ (by decide)]
      simp
    have hev0 := hspec_arm h0 0 1
      (fun st => (st.pc = armMach.addrOf h0 1 ∧ vb = true ∧
          armMach.Frame armGpr.condReads s st.data armScratch [] fClob ∧ st.data.dmem = s.dmem) ∨
        (st.pc = armMach.addrOf h0 0 ∧ vb = false ∧
          armMach.Frame armGpr.condReads s st.data armScratch [] fClob ∧ st.data.dmem = s.dmem))
      hc0 hlab0 (fun s' hfr hm =>
        ⟨fun ht => Eventually.done _ (Or.inl ⟨rfl, ht, hfr, hm⟩),
         fun hf => Eventually.done _ (Or.inr ⟨rfl, hf, hfr, hm⟩)⟩)
    cases hev0 with
    | done _ hp =>
      rcases hp with ⟨heq, _, _, _⟩ | ⟨_, hf, hfr, hm⟩
      · dsimp only at heq
        rw [branchHost_addrOf_le [] (some l) 0x10000000 (by decide) _ (by decide),
            branchHost_addrOf_le [] (some l) 0x10000000 (by decide) _ (by decide)] at heq
        have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
      · simpa using (hcont s hfr hm).2 hf
    | step _ mid htr _ =>
      exact False.elim
        (branchHost_step1_pad_false [] (some l) 0x10000000 (by decide) _ (k := 0) rfl s mid htr)
  · have hlen : c.length < 2 ^ 30 + 2 := by have := hl.hlen; omega
    have hsz1 : ∀ start d, d ∈ c → (branchLayout start).size d 0 = 1 := fun start d hd => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hd
      have hget := List.isInfixAt_iff_getElem?.mp hc idx hidx
      rw [origProg_getElem? armPadDir hl (k + idx)] at hget
      refine dir_size_one_of_reloc_or_pad (branchLayout start) (fun _ => rfl)
        (fun l' heq => hnl l' (by
          change Kraken.Directive.label l' ∈ c; rw [← heq]; exact List.getElem_mem hidx)) ?_ 0
      by_cases hlt : k + idx < hl.origCode.length
      · simp only [hlt, ↓reduceIte] at hget
        exact Or.inl (hl.hrel _ (List.mem_of_getElem? hget))
      · have heq : k + idx = hl.origCode.length := by omega
        simp only [heq, Nat.lt_irrefl, ↓reduceIte] at hget
        have hd_pad : c[idx] = armPadDir := (Option.some.inj hget).symm
        exact Or.inr hd_pad
    let h1 := mkBranchHost c (some l) 0x10000000 hlen (hsz1 0x10000000)
    let h2 := mkBranchHost c (some l) 0x90000000 hlen (hsz1 0x90000000)
    have hc1 : c.IsInfixAt h1.prog 0 := ⟨[armPadDir, .label l, armPadDir], rfl⟩
    have hc2 : c.IsInfixAt h2.prog 0 := ⟨[armPadDir, .label l, armPadDir], rfl⟩
    have hlab1 : armMach.labelAddr h1 l = armMach.addrOf h1 (c.length + 1) := by
      rw [branchHost_labelAddr_some c l 0x10000000 hlen _ hnl l,
          branchHost_machAddrOf_le c (some l) 0x10000000 hlen _ (Nat.le_refl _)]
      simp
    have hlab2 : armMach.labelAddr h2 l = armMach.addrOf h2 (c.length + 1) := by
      rw [branchHost_labelAddr_some c l 0x90000000 hlen _ hnl l,
          branchHost_machAddrOf_le c (some l) 0x90000000 hlen _ (Nat.le_refl _)]
      simp
    let Qfall : MachineData → Prop := fun s' =>
      vb = false ∧ armMach.Frame armGpr.condReads s s' armScratch [] fClob ∧ s'.dmem = s.dmem
    let Qjmp : MachineData → Prop := fun s' =>
      vb = true ∧ armMach.Frame armGpr.condReads s s' armScratch [] fClob ∧ s'.dmem = s.dmem
    have hev1 := hspec_arm h1 0 (c.length + 1)
      (fun st => (st.pc = armMach.addrOf h1 c.length ∧ Qfall st.data) ∨
        ((some l).isSome = true ∧ st.pc = armMach.addrOf h1 (c.length + 1) ∧ Qjmp st.data))
      hc1 hlab1 (fun s' hfr hm =>
        ⟨fun ht => Eventually.done _ (Or.inr ⟨rfl, rfl, ht, hfr, hm⟩),
         fun hf => Eventually.done _ (Or.inl ⟨by simp, hf, hfr, hm⟩)⟩)
    have hev2 := hspec_arm h2 0 (c.length + 1)
      (fun st => (st.pc = armMach.addrOf h2 c.length ∧ Qfall st.data) ∨
        ((some l).isSome = true ∧ st.pc = armMach.addrOf h2 (c.length + 1) ∧ Qjmp st.data))
      hc2 hlab2 (fun s' hfr hm =>
        ⟨fun ht => Eventually.done _ (Or.inr ⟨rfl, rfl, ht, hfr, hm⟩),
         fun hf => Eventually.done _ (Or.inl ⟨by simp, hf, hfr, hm⟩)⟩)
    have hQjmp_x30 : ∀ s1 s2, Qjmp s1 → Qjmp s2 →
        armMach.getGpr s1 (.reg .X30) = armMach.getGpr s2 (.reg .X30) := fun s1 s2 hq1 hq2 => by
      have hx1 : armMach.getGpr s1 (.reg .X30) = armMach.getGpr s (.reg .X30) :=
        hq1.2.1.1 (.reg .X30) (by simp [armScratch])
      have hx2 : armMach.getGpr s2 (.reg .X30) = armMach.getGpr s (.reg .X30) :=
        hq2.2.1.1 (.reg .X30) (by simp [armScratch])
      exact hx1.trans hx2.symm
    simpa [Machine.Run, layoutMach] using
      arm_sim_branchHost hl (some l) hk hkle hc hnl Qfall Qjmp post
        (fun s' hqf _ => (hcont s' hqf.2.1 hqf.2.2).2 hqf.1)
        (fun l' s' hlq hqj => by
          injection hlq with heql; subst heql; rw [hlab]; exact (hcont s' hqj.2.1 hqj.2.2).1 hqj.1)
        hQjmp_x30
        0 s (Nat.zero_le _) hev1 hev2 (fun h0 => by rw [← h0]; omega)
  · exfalso
    let h0 := mkBranchHost [armPadDir] (some l) 0x10000000 (by decide) (fun d hd => by
      simp at hd; subst hd; exact armPadDir_size _ 0)
    have hc0 : [armPadDir].IsInfixAt h0.prog 0 := ⟨[armPadDir, .label l, armPadDir], rfl⟩
    have hlab0 : armMach.labelAddr h0 l = armMach.addrOf h0 2 := by
      rw [branchHost_labelAddr_some [armPadDir] l 0x10000000 (by decide) _ hnl l,
          branchHost_machAddrOf_le [armPadDir] (some l) 0x10000000 (by decide) _ (by decide)]
      simp
    have hev0 := hspec_arm h0 0 2
      (fun st => st.pc = armMach.addrOf h0 2 ∨ st.pc = armMach.addrOf h0 1) hc0 hlab0
      (fun _ _ _ => ⟨fun _ => Eventually.done _ (Or.inl rfl),
        fun _ => Eventually.done _ (Or.inr rfl)⟩)
    cases hev0 with
    | done _ hp =>
      rcases hp with heq | heq <;> dsimp only at heq
      · rw [branchHost_addrOf_le [armPadDir] (some l) 0x10000000 (by decide) _ (by decide),
            branchHost_addrOf_le [armPadDir] (some l) 0x10000000 (by decide) _ (by decide)] at heq
        have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
      · rw [branchHost_addrOf_le [armPadDir] (some l) 0x10000000 (by decide) _ (by decide),
            branchHost_addrOf_le [armPadDir] (some l) 0x10000000 (by decide) _ (by decide)] at heq
        have := int64_add_ofNat_inj (by decide) (by decide) heq; cases this
    | step _ mid htr _ =>
      exact branchHost_step1_pad_false [armPadDir] (some l) 0x10000000 (by decide) _ (k := 0) rfl s
        mid htr

/-- AAPCS64 `LayoutHostSpec` on top of `pairTarget` parameterized by
`Rega.LabelClean armTarget.toIsa`. -/
private def pairLayoutHostSpec (hcl : Rega.LabelClean armTarget.toIsa) :
    LayoutHostSpec pairTarget armLayoutOps where
  opsLaw := armLayoutOps_law
  labelClean := hcl
  opZ_none := rfl
  mkLabel_eq _ := rfl
  padDir := armPadDir
  padDir_noLab := rfl
  label_addr_succ := pair_label_addr_succ
  lift_fallsTo := fun {hl} => arm_lift_fallsTo hl
  lift_branch := fun {hl} => arm_lift_branch hl
  call_single sym :=
    ⟨.instr (armCallI sym), rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  ret_single :=
    ⟨.instr armRetI, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  exitJmp_single sym := ⟨rfl, fun h => by cases h⟩
  callTable_not_reloc hr tblName := by
    cases hr
    exact ⟨armAdr .X16 tblName, List.mem_cons_self, rfl, rfl, fun h => by cases h⟩
  roAddr_not_reloc hfn rd sym _ hnsp := by
    cases hfn
    cases rd with
    | SP => exact absurd rfl hnsp
    | reg x =>
      exact ⟨armDirAdrp x sym, List.mem_cons_self, rfl, rfl, fun h => by cases h⟩
  callInd_not_reloc hr hfn := by
    cases hr; cases hfn
    refine ⟨.instr (armInsI (.BLR (.low (.reg .X9) .W64))), ?_, rfl, rfl, fun h => by cases h⟩
    simp [armCallReg, armCallRegIns, emitClean]
  fnAddr_not_reloc hfn rd sym _ hnsp := by
    cases hfn
    cases rd with
    | SP => exact absurd rfl hnsp
    | reg x =>
      exact ⟨armDirAdrp x sym, List.mem_cons_self, rfl, rfl, fun h => by cases h⟩

/-- **Main Arm64 soundness theorem (with indirect call tables):** if `Rega.lowerFn` emits
`origCode` with `tables` and `pairDirs (armLayoutDirs origCode)` is placed at `k₀` in `host`,
then `host` satisfies `armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX`. -/
theorem arm_lowerFn_layout_pair_tables_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armTarget.toIsa hints E f tables = .ok origCode)
    (hc : (pairDirs (armLayoutDirs origCode)).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armTarget.toIsa hints E tables ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armTarget.toIsa hints E tables + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n)
    (htables : armTarget.TablesOk host tables) :
    armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX := by
  have hk0 : k₀ + (pairDirs (armLayoutDirs origCode)).length ≤ (armMach.prog host).length := by
    have hne : pairDirs (armLayoutDirs origCode) ≠ [] := by
      have hmem0 : Kraken.Directive.label f.name ∈ origCode := by
        dsimp only [Rega.lowerFn] at hl
        split at hl
        · cases hl
        · cases h1 : armTarget.toIsa.assignArgs f.as <;>
            cases h2 : armTarget.toIsa.assignRets f.rs <;>
            rw [h1, h2] at hl <;> dsimp only at hl
          all_goals try cases hl
          cases h3 : Rega.bindAbiParams _ _ _ _ <;> rw [h3] at hl <;> dsimp only at hl
          · cases hl
          · split at hl
            · simp only [Except.ok.injEq] at hl; subst hl; exact List.mem_cons_self
            · cases hl
      have hmem1 : Kraken.Directive.label f.name ∈ armLayoutDirs origCode :=
        armLayoutDirs_label_mem_of_mem origCode f.name hmem0
      exact pairDirs_ne_nil_of_ne_nil (fun hemp => by simp [hemp] at hmem1)
    have hpos : 0 < (pairDirs (armLayoutDirs origCode)).length :=
      Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hne)
    rcases hc with ⟨tl, htl⟩
    have hlen := congrArg List.length htl
    dsimp only [armMach] at hlen ⊢
    simp only [List.length_append, List.length_drop] at hlen
    omega
  let hp : PairHost := {
    base := host
    origCode := armLayoutDirs origCode
    k0 := k₀
    hk0 := hk0
    hInfix := hc
  }
  have hmid_inf : (armLayoutDirs origCode).IsInfixAt (pairTarget.mach.prog hp) k₀ :=
    origCode_infix_origProg hp
  have hpu : pairTarget.LabelsUnique hp := pair_labelsUnique hu
  have hcal' : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      pairTarget.FnSpec hp g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame pairTarget.toIsa hints E tables + armFrame.raBytes + bound g ≤ n :=
    fun g as bs hg => ⟨pair_fnSpec_of_arm (hcal g as bs hg).1, (hcal g as bs hg).2⟩
  have hex' : ∀ (g : Sym), g ∈ E.exits → pairTarget.Defined hp g ∧ nX ≤ n :=
    fun g hg => ⟨pair_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩
  exact arm_fnSpec_of_pair
    (layoutDirs_lowerFn_tables_correct (pairLayoutHostSpec hcl) hp hints E tables f Γ n nX bound
      hwf hl hmid_inf hpu hfr hn hcal' hex' (pair_tablesOk_of_arm htables))

private theorem arm_pair_layout_hk0
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable)
    (f : Fn) {origCode : List Directive} {k₀ : Nat}
    (hl : Rega.lowerFn armTarget.toIsa hints E f tables = .ok origCode)
    (hc : (pairDirs (armLayoutDirs origCode)).IsInfixAt (armMach.prog host) k₀) :
    k₀ + (pairDirs (armLayoutDirs origCode)).length ≤ (armMach.prog host).length := by
  have hne : pairDirs (armLayoutDirs origCode) ≠ [] := by
    have hmem0 : Kraken.Directive.label f.name ∈ origCode := by
      dsimp only [Rega.lowerFn] at hl
      split at hl
      · cases hl
      · cases h1 : armTarget.toIsa.assignArgs f.as <;>
          cases h2 : armTarget.toIsa.assignRets f.rs <;>
          rw [h1, h2] at hl <;> dsimp only at hl
        all_goals try cases hl
        cases h3 : Rega.bindAbiParams _ _ _ _ <;> rw [h3] at hl <;> dsimp only at hl
        · cases hl
        · split at hl
          · simp only [Except.ok.injEq] at hl; subst hl; exact List.mem_cons_self
          · cases hl
    have hmem1 : Kraken.Directive.label f.name ∈ armLayoutDirs origCode :=
      armLayoutDirs_label_mem_of_mem origCode f.name hmem0
    exact pairDirs_ne_nil_of_ne_nil (fun hemp => by simp [hemp] at hmem1)
  have hpos : 0 < (pairDirs (armLayoutDirs origCode)).length :=
    Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hne)
  rcases hc with ⟨tl, htl⟩
  have hlen := congrArg List.length htl
  dsimp only [armMach] at hlen ⊢
  simp only [List.length_append, List.length_drop] at hlen
  omega

/-- **Main Arm64 soundness theorem (with indirect call tables & SLRO `.rodata`):** if
`Rega.lowerFn` emits `origCode` with `tables` and `pairDirs (armLayoutDirs origCode)` is placed
at `k₀` in `host`, then `host` satisfies
`armTarget.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX`. -/
theorem arm_lowerFn_layout_pair_tables_ro_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable)
    (ro : RoState) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armTarget.toIsa hints E f tables = .ok origCode)
    (hc : (pairDirs (armLayoutDirs origCode)).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armTarget.toIsa hints E tables ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armTarget.toIsa hints E tables + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n)
    (htables : armTarget.TablesOk host tables) (hro : armTarget.RoAddrOk host ro) :
    armTarget.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX := by
  let hp : PairHost := {
    base := host
    origCode := armLayoutDirs origCode
    k0 := k₀
    hk0 := arm_pair_layout_hk0 host hints E tables f hl hc
    hInfix := hc
  }
  have hmid_inf : (armLayoutDirs origCode).IsInfixAt (pairTarget.mach.prog hp) k₀ :=
    origCode_infix_origProg hp
  have hpu : pairTarget.LabelsUnique hp := pair_labelsUnique hu
  have hcal' : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      pairTarget.FnSpecRo hp ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame pairTarget.toIsa hints E tables + armFrame.raBytes + bound g ≤ n :=
    fun g as bs hg => ⟨pair_fnSpecRo_of_arm (hcal g as bs hg).1, (hcal g as bs hg).2⟩
  have hex' : ∀ (g : Sym), g ∈ E.exits → pairTarget.Defined hp g ∧ nX ≤ n :=
    fun g hg => ⟨pair_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩
  exact arm_fnSpecRo_of_pair
    (layoutDirs_lowerFn_tables_ro_correct (pairLayoutHostSpec hcl) hp hints E tables ro f Γ n nX
      bound hwf hl hmid_inf hpu hfr hn hcal' hex' (pair_tablesOk_of_arm htables)
      (pair_roAddrOk_of_arm hro))

/-- **Master Arm64 generalized soundness theorem:** lifts `Rega.lowerFn_gen_correct`
(`.roAddr`, `.fnAddr`, `.callTable`, `.callInd`, `.stackalloc`) across
`pairDirs (armLayoutDirs origCode)`. -/
theorem arm_lowerFn_layout_pair_gen_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armTarget.toIsa hints E f tables = .ok origCode)
    (hc : (pairDirs (armLayoutDirs origCode)).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armTarget.toIsa hints E tables ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpecRo host ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armTarget.toIsa hints E tables + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n)
    (htables : armTarget.TablesOk host tables) (hro : armTarget.RoAddrOk host ro)
    (hca : armTarget.CodeAddrOk host ro)
    (hcs : E.hasCallInd = true →
      armTarget.CodeSpecOk host ro Ψ indBound nX ∧
        Rega.effFrame armTarget.toIsa hints E tables + armFrame.raBytes + indBound ≤ n) :
    armTarget.FnSpecGen host (some ro) (armMach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX := by
  let hp : PairHost := {
    base := host
    origCode := armLayoutDirs origCode
    k0 := k₀
    hk0 := arm_pair_layout_hk0 host hints E tables f hl hc
    hInfix := hc
  }
  have hmid_inf : (armLayoutDirs origCode).IsInfixAt (pairTarget.mach.prog hp) k₀ :=
    origCode_infix_origProg hp
  have hpu : pairTarget.LabelsUnique hp := pair_labelsUnique hu
  have hcal' : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      pairTarget.FnSpecRo hp ro g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame pairTarget.toIsa hints E tables + armFrame.raBytes + bound g ≤ n :=
    fun g as bs hg => ⟨pair_fnSpecRo_of_arm (hcal g as bs hg).1, (hcal g as bs hg).2⟩
  have hex' : ∀ (g : Sym), g ∈ E.exits → pairTarget.Defined hp g ∧ nX ≤ n :=
    fun g hg => ⟨pair_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩
  have hcs' : E.hasCallInd = true →
      pairTarget.CodeSpecOk hp ro Ψ indBound nX ∧
        Rega.effFrame pairTarget.toIsa hints E tables + armFrame.raBytes + indBound ≤ n :=
    fun hci => ⟨pair_codeSpecOk_of_arm (hcs hci).1, (hcs hci).2⟩
  exact arm_fnSpecGen_of_pair_real
    (layoutDirs_lowerFn_gen_correct (pairLayoutHostSpec hcl) hp hints E tables ro f Γ Ψ n nX
      indBound bound hwf hl hmid_inf hpu hfr hn hcal' hex' (pair_tablesOk_of_arm htables)
      (pair_roAddrOk_of_arm hro) (pair_codeAddrOk_of_arm hca) hcs')

/-- **Main Arm64 W2-A6-WIRE soundness theorem:** if `Rega.lowerFn` emits `origCode` and
`pairDirs (armLayoutDirs origCode)` is placed at `k₀` in `host`, then `host` satisfies
`armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX`. -/
theorem arm_lowerFn_layout_pair_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn armTarget.toIsa hints E f = .ok origCode)
    (hc : (pairDirs (armLayoutDirs origCode)).IsInfixAt (armMach.prog host) k₀)
    (hu : armTarget.LabelsUnique host) (hfr : Rega.effFrame armTarget.toIsa hints E ≤ n)
    (hn : n + armFrame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ (g : Sym) (as bs : List Ty), (g, as, bs) ∈ E.callees →
      armTarget.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame armTarget.toIsa hints E + armFrame.raBytes + bound g ≤ n)
    (hex : ∀ (g : Sym), g ∈ E.exits → armTarget.Defined host g ∧ nX ≤ n) :
    armTarget.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  arm_lowerFn_layout_pair_tables_correct hcl host hints E [] f Γ n nX bound
    hwf hl hc hu hfr hn hcal hex (armTarget.TablesOk_nil host)

end LeanQbe.T.Arm64
