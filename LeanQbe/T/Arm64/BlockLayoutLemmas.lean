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
import LeanQbe.T.RegaLemmas

/-! # AAPCS64 Arm64 Block-Placement Layout Soundness (`Arm64/BlockLayoutLemmas`) -/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open Std LeanQbe.T LeanQbe.T.BlockLayout Kraken.AArch64
open Kraken (Labels unresolvedLabel)

private theorem armLayoutOps_law : LayoutOpsLaw armLayoutOps where
  labelOf_mkLabel _ := rfl
  eq_mkLabel_of_labelOf d _ h := by
    cases d <;> dsimp only [armLayoutOps] at h <;> try (cases h; done)
    cases h; rfl
  jmpOf_mkJmp _ := rfl
  eq_mkJmp_of_jmpOf d _ h := by
    cases d with
    | instr i =>
      rcases i with ⟨w, op⟩; cases w
      · cases h
      · cases op with
        | B tgt => cases tgt <;> first | (cases h; done) | (cases h; rfl)
        | _ => cases h
    | _ => cases h
  condOf_mkCond bc _ := by
    cases bc with
    | cond ac => cases ac <;> rfl
    | cbz w _ | cbnz w _ | tbz w _ _ | tbnz w _ _ => cases w <;> rfl
  eq_mkCond_of_condOf d _ _ h := by
    cases d with
    | instr i =>
      rcases i with ⟨w, op⟩; cases w
      · cases op with
        | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
          cases tgt <;> first | (cases h; done) | (cases h; rfl)
        | _ => cases h
      · cases op with
        | B_cond c tgt =>
          cases tgt with
          | label _ => cases c <;> first | (cases h; done) | (cases h; rfl)
          | _ => cases h
        | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
          cases tgt <;> first | (cases h; done) | (cases h; rfl)
        | _ => cases h
    | _ => cases h
  labelOf_mkJmp _ := rfl; jmpOf_mkLabel _ := rfl; condOf_mkLabel _ := rfl; condOf_mkJmp _ := rfl
  isCall_mkJmp _ := rfl; isNoFall_mkLabel _ := rfl; isCall_mkLabel _ := rfl
  labelOf_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  jmpOf_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  isNoFall_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  isCall_mkCond bc _ := by cases bc <;> first | rfl | (cases ‹RegWidth› <;> rfl)
  isNoFall_of_isCall d h := by
    cases d with
    | instr i =>
      rcases i with ⟨w, op⟩; cases w
      · cases h
      · cases op with | BL _ | BLR _ => rfl | _ => cases h
    | _ => cases h

public theorem armLayoutDirs_label_mem_of_mem (ds : List Directive) (l : Sym)
    (h : Kraken.Directive.label l ∈ ds) : Kraken.Directive.label l ∈ armLayoutDirs ds :=
  layoutDirs_label_mem_of_mem armLayoutOps_law ds l h

public theorem armLayoutDirs_label_mem_or_syn (ds : List Directive) (fn l : Sym)
    (h0 : ds.head? = some (Kraken.Directive.label fn))
    (h : Kraken.Directive.label l ∈ armLayoutDirs ds) :
    Kraken.Directive.label l ∈ ds ∨ ∃ a : Nat, l = Rega.lname fn a :=
  layoutDirs_label_mem_or_syn armLayoutOps_law ds fn l h0 h

public theorem armLayoutDirs_labelsUnique (ds : List Directive)
    (hu : ∀ (i j : Nat) (l : Sym), ds[i]? = some (Kraken.Directive.label l) →
      ds[j]? = some (Kraken.Directive.label l) → i = j) :
    ∀ (i j : Nat) (l : Sym), (armLayoutDirs ds)[i]? = some (Kraken.Directive.label l) →
      (armLayoutDirs ds)[j]? = some (Kraken.Directive.label l) → i = j :=
  layoutDirs_labelsUnique armLayoutOps_law ds hu

/-! ## 2. Purity & `Effects.All` Zipping Helpers -/

private theorem band_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

private theorem armConstPure_isPureCE :
    ∀ {e : ConstExpr}, armConstPure e = true → isPureCE e = true
  | .int64 _, _ => rfl
  | .add _ _, h | .sub _ _, h => by
    obtain ⟨h1, h2⟩ := band_true h
    dsimp only [isPureCE]
    rw [armConstPure_isPureCE h1, armConstPure_isPureCE h2]; rfl
  | .label _, h | .lo12 _, h | .pg_hi21 _, h | .after_current_instruction, h => nomatch h

private theorem armAddrPure_isPureAddrExpr :
    ∀ {a : AddrExpr}, armAddrPure a = true → isPureAddrExpr a = true
  | ⟨_, .reg _⟩, _ => rfl
  | ⟨_, .imm _⟩, h => armConstPure_isPureCE h

private theorem armAddrOrLitPure_isPure :
    ∀ {a : AddrOrLit}, armAddrOrLitPure a = true → isPureAddrOrLit a = true
  | .addr _, h => armAddrPure_isPureAddrExpr h
  | .lit _, h => nomatch h

private theorem armExtOrImmPure_isPure :
    ∀ {e : ExtOrImmReg}, armExtOrImmPure e = true → isPureExtOrImm e = true
  | .ext _, _ => rfl
  | .imm _, h => armConstPure_isPureCE h

private theorem isPureOp_of_armOpStraightPure {w : RegWidth} {op : Operation w}
    (h : armOpStraightPure op = true) : isPureOp op = true := by
  cases op with
  | LDR _ _ | LDRSW _ _ => exact armAddrOrLitPure_isPure h
  | STR _ _ | LDP _ _ _ | STP _ _ _ | LDRB _ _ | STRB _ _
  | LDRSB _ _ | LDRH _ _ | STRH _ _ | LDRSH _ _ | LDPSW _ _ _ =>
    exact armAddrPure_isPureAddrExpr h
  | PRFM _ _ => rfl
  | LDUR _ _ | STUR _ _ | LDURB _ _ | STURB _ _ | LDURSB _ _
  | LDURH _ _ | STURH _ _ | LDURSH _ _ | LDURSW _ _ =>
    exact armConstPure_isPureCE h
  | ADD_e _ _ _ | ADDS_e _ _ _ | SUB_e _ _ _ | SUBS_e _ _ _ =>
    exact armExtOrImmPure_isPure h
  | AND_i _ _ _ | ANDS_i _ _ _ | ORR_i _ _ _ | EOR_i _ _ _
  | MOVZ _ _ _ | MOVK _ _ _ | MOVN _ _ _ =>
    exact armConstPure_isPureCE h
  | ADR _ _ | ADRP _ _ | B _ | B_cond _ _ | BL _ | BLR _ | BR _ | RET _
  | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
    cases h
  | _ => rfl

private theorem addrExpr_eval_labels (L1 L2 : Labels) {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 : Std.Rco Int64) :
    (letI := L1; m.eval s p1) = (letI := L2; m.eval s p2) := by
  rcases m with ⟨b, off⟩
  cases off with
  | reg _ => rfl
  | imm i =>
    dsimp only [AddrExpr.eval]
    rw [isPureCE_interp_labels L1 L2 hm p1 p2]

private theorem checkSP_zip (m : AddrExpr) (s : MachineData) {k1 k2 k3 : Unit → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (m.checkSPAlignment s k1).All P1) (h2 : (m.checkSPAlignment s k2).All P2)
    (hk : (k1 ()).All P1 → (k2 ()).All P2 → (k3 ()).All P3) :
    (m.checkSPAlignment s k3).All P3 := by
  rcases m with ⟨⟨x⟩, _⟩
  cases x with
  | SP =>
    dsimp only [AddrExpr.checkSPAlignment] at h1 h2 ⊢
    split at h1
    · simp [Kraken.Effects.All] at h1
    · rename_i hsp; simp only [hsp] at h2 ⊢; exact hk h1 h2
  | reg _ => exact hk h1 h2

private theorem unscaled_checkSP_zip (m : UnscaledAddrExpr) (s : MachineData)
    {k1 k2 k3 : Unit → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (m.checkSPAlignment s k1).All P1) (h2 : (m.checkSPAlignment s k2).All P2)
    (hk : (k1 ()).All P1 → (k2 ()).All P2 → (k3 ()).All P3) :
    (m.checkSPAlignment s k3).All P3 := by
  rcases m with ⟨⟨x⟩, _⟩
  cases x with
  | SP =>
    dsimp only [UnscaledAddrExpr.checkSPAlignment] at h1 h2 ⊢
    split at h1
    · simp [Kraken.Effects.All] at h1
    · rename_i hsp; simp only [hsp] at h2 ⊢; exact hk h1 h2
  | reg _ => exact hk h1 h2

private theorem load_zip {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.load addr w r1).All P1) (h2 : (s.load addr w r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (s.load addr w r3).All P3 := by
  simp only [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes,
    Kraken.Effects.All_require_read_access] at h1 h2 ⊢
  cases hld : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hld] at h1; exact False.elim h1
  | some bs => rw [hld] at h1 h2; exact hr (.ofBytes _ bs) s h1 h2

private theorem store_zip {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {r1 r2 r3 : MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (s.store addr v r1).All P1) (h2 : (s.store addr v r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (s.store addr v r3).All P3 := by
  simp only [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes,
    Kraken.Effects.All_require_write_access] at h1 h2 ⊢
  cases hld : Mem.loadBytes s.dmem addr (v.toBytes w.bytes).length with
  | none => rw [hld] at h1; exact False.elim h1
  | some _ => rw [hld] at h1 h2; exact hr _ h1 h2

private theorem addrExpr_interpLoad_zip {L1 L2 L3 : Labels} {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; m.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; m.interpLoad (w := w) s p3 r3).All P3 := by
  dsimp only [AddrExpr.interpLoad] at h1 h2 ⊢
  refine checkSP_zip m s h1 h2 fun ha hb => ?_
  rw [addrExpr_eval_labels L1 L3 hm s p1 p3] at ha
  rw [addrExpr_eval_labels L2 L3 hm s p2 p3] at hb
  exact load_zip ha hb hr

private theorem addrExpr_interpStore_zip {L1 L2 L3 : Labels} {m : AddrExpr}
    (hm : isPureAddrExpr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 r3 : MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpStore s p1 val r1).All P1)
    (h2 : (letI := L2; m.interpStore s p2 val r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (letI := L3; m.interpStore s p3 val r3).All P3 := by
  dsimp only [AddrExpr.interpStore] at h1 h2 ⊢
  refine checkSP_zip m s h1 h2 fun ha hb => ?_
  rw [addrExpr_eval_labels L1 L3 hm s p1 p3] at ha
  rw [addrExpr_eval_labels L2 L3 hm s p2 p3] at hb
  exact store_zip ha hb hr

private theorem unscaled_interpLoad_zip {L1 L2 L3 : Labels} {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; m.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; m.interpLoad (w := w) s p3 r3).All P3 := by
  dsimp only [UnscaledAddrExpr.interpLoad] at h1 h2 ⊢
  refine unscaled_checkSP_zip m s h1 h2 fun ha hb => ?_
  dsimp only [UnscaledAddrExpr.eval] at ha hb ⊢
  rw [isPureCE_interp_labels L1 L3 hm p1 p3] at ha
  rw [isPureCE_interp_labels L2 L3 hm p2 p3] at hb
  exact load_zip ha hb hr

private theorem unscaled_interpStore_zip {L1 L2 L3 : Labels} {m : UnscaledAddrExpr}
    (hm : isPureUnscaledAddr m = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} (val : w.type) {r1 r2 r3 : MachineData → Effects}
    {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; m.interpStore s p1 val r1).All P1)
    (h2 : (letI := L2; m.interpStore s p2 val r2).All P2)
    (hr : ∀ s', (r1 s').All P1 → (r2 s').All P2 → (r3 s').All P3) :
    (letI := L3; m.interpStore s p3 val r3).All P3 := by
  dsimp only [UnscaledAddrExpr.interpStore] at h1 h2 ⊢
  refine unscaled_checkSP_zip m s h1 h2 fun ha hb => ?_
  dsimp only [UnscaledAddrExpr.eval] at ha hb ⊢
  rw [isPureCE_interp_labels L1 L3 hm p1 p3] at ha
  rw [isPureCE_interp_labels L2 L3 hm p2 p3] at hb
  exact store_zip ha hb hr

private theorem addrOrLit_interpLoad_zip {L1 L2 L3 : Labels} {e : AddrOrLit}
    (he : isPureAddrOrLit e = true) (s : MachineData) (p1 p2 p3 : Std.Rco Int64)
    {w : MemWidth} {r1 r2 r3 : w.type → MachineData → Effects} {P1 P2 P3 : MachineState → Prop}
    (h1 : (letI := L1; e.interpLoad (w := w) s p1 r1).All P1)
    (h2 : (letI := L2; e.interpLoad (w := w) s p2 r2).All P2)
    (hr : ∀ v s', (r1 v s').All P1 → (r2 v s').All P2 → (r3 v s').All P3) :
    (letI := L3; e.interpLoad (w := w) s p3 r3).All P3 := by
  cases e with
  | addr a => exact addrExpr_interpLoad_zip he s p1 p2 p3 h1 h2 hr
  | lit l =>
    cases l with
    | addr _ => cases he
    | pool lp =>
      dsimp only [AddrOrLit.interpLoad, Literal.interpLoad] at h1 h2 ⊢
      rw [isPureCE_interp_labels L1 L3 he p1 p3] at h1
      rw [isPureCE_interp_labels L2 L3 he p2 p3] at h2
      exact hr _ s h1 h2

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
  | LDR _ src | LDRSW _ src =>
    exact addrOrLit_interpLoad_zip hpure s p1 p2 p3 h1 h2 fun _ _ ha hb => hn _ ha hb
  | STR _ dst | STRB _ dst | STRH _ dst =>
    exact addrExpr_interpStore_zip hpure s p1 p2 p3 _ h1 h2 hn
  | LDUR _ src | LDURB _ src | LDURSB _ src | LDURH _ src
  | LDURSH _ src | LDURSW _ src =>
    exact unscaled_interpLoad_zip hpure s p1 p2 p3 h1 h2 fun _ _ ha hb => hn _ ha hb
  | STUR _ dst | STURB _ dst | STURH _ dst =>
    exact unscaled_interpStore_zip hpure s p1 p2 p3 _ h1 h2 hn
  | LDRB _ src | LDRSB _ src | LDRH _ src | LDRSH _ src =>
    exact addrExpr_interpLoad_zip hpure s p1 p2 p3 h1 h2 fun _ _ ha hb => hn _ ha hb
  | LDP _ _ src | LDPSW _ _ src =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    refine checkSP_zip src s h1 h2 fun ha hb => ?_
    rw [addrExpr_eval_labels L1 L3 hpure s p1 p3] at ha
    rw [addrExpr_eval_labels L2 L3 hpure s p2 p3] at hb
    exact load_zip ha hb fun _ _ ha hb => load_zip ha hb fun _ _ ha hb => hn _ ha hb
  | STP _ _ dst =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    refine checkSP_zip dst s h1 h2 fun ha hb => ?_
    rw [addrExpr_eval_labels L1 L3 hpure s p1 p3] at ha
    rw [addrExpr_eval_labels L2 L3 hpure s p2 p3] at hb
    exact store_zip ha hb fun _ ha hb => store_zip ha hb hn
  | ADD_e _ _ src2 | ADDS_e _ _ src2 | SUB_e _ _ src2 | SUBS_e _ _ src2 =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    cases src2 with
    | ext _ => exact hn _ h1 h2
    | imm i =>
      dsimp only [ExtOrImmReg.interp] at h1 h2 ⊢
      rw [isPureCE_interp_labels L1 L3 hpure p1 p3] at h1
      rw [isPureCE_interp_labels L2 L3 hpure p2 p3] at h2
      exact hn _ h1 h2
  | AND_i _ _ imm | ANDS_i _ _ imm | ORR_i _ _ imm | EOR_i _ _ imm
  | MOVZ _ imm _ | MOVK _ imm _ | MOVN _ imm _ =>
    dsimp only [Operation.interp] at h1 h2 ⊢
    rw [isPureCE_interp_labels L1 L3 hpure p1 p3] at h1
    rw [isPureCE_interp_labels L2 L3 hpure p2 p3] at h2
    exact hn _ h1 h2
  | ADR _ _ | ADRP _ _ | B _ | B_cond _ _ | BL _ | BLR _ | BR _ | RET _
  | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
    cases hp
  | _ => exact hn _ h1 h2

/-! ## 3. `PairHost` Step Helpers & Shared `CodeHostSimEnv` Instantiation -/

private theorem pair_label_addr_succ (hp : PairHost) (j : Nat) (l : Sym)
    (hj : (pairMach.prog hp)[j]? = some (.label l)) :
    pairMach.addrOf hp (j + 1) = pairMach.addrOf hp j := by
  obtain ⟨hbase, hstep, ha0, ha1⟩ := origProg_single_step hj rfl (Or.inl rfl)
  letI := hp.base
  have had : Host.addrOf (baseIdxOf hp j + 1) = Host.addrOf (baseIdxOf hp j) := by
    rw [Host.addrOf_succ hbase]; simp [Kraken.Layout.size, hbase]
  dsimp only [pairMach]
  rw [ha0, ha1, hstep, had]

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
  dsimp only [pairMach]
  rw [ha0]
  refine eventually_bind (eventually_pair_of_arm hp harm) fun st hst => by
    rcases st with ⟨sd, pc⟩
    cases pc with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
    | real _ => exact hst

private def armBrCondEval (s : MachineData) : ArmBrCond → Bool
  | .cond c => c.interp s.status
  | .cbz w r => s.regs.getRegOrZr r == 0#w.bits
  | .cbnz w r => s.regs.getRegOrZr r != 0#w.bits
  | .tbz _ r bit => !(s.regs.getRegOrZr r).getLsbD bit
  | .tbnz _ r bit => (s.regs.getRegOrZr r).getLsbD bit

private theorem armBrCondEval_neg (s : MachineData) :
    ∀ bc : ArmBrCond, armBrCondEval s bc.neg = !armBrCondEval s bc
  | .cond c => armNegCond_interp c s.status
  | .cbz .W32 _ | .cbz .W64 _ => rfl
  | .cbnz .W32 _ | .cbnz .W64 _ => (Bool.not_not (_ == _)).symm
  | .tbz .W32 _ _ | .tbz .W64 _ _ => (Bool.not_not _).symm
  | .tbnz .W32 _ _ | .tbnz .W64 _ _ => rfl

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
  unfold armBrCondEval
  cases bc with
  | cond c =>
    unfold ArmCond.interp
    dsimp only [armMkCond, Directive.interp, Instr.interp, Operation.interp]
    simp only [t_step_simp]
    by_cases hck : c.toKraken.interp s.status = true
    · rw [ite_eq_left hck, ite_eq_left hck]
    · rw [ite_eq_right hck, ite_eq_right hck]
  | cbz w r | cbnz w r =>
    cases w <;>
      (dsimp only [armMkCond, Directive.interp, Instr.interp, Operation.interp]
       simp only [t_step_simp, RegWidth.bits, MemWidth.bits]
       by_cases hz : s.regs.getRegOrZr r = 0#_ <;> simp [hz])
  | tbz w r bit | tbnz w r bit =>
    cases w <;>
      (dsimp only [armMkCond, Directive.interp, Instr.interp, Operation.interp]
       simp only [t_step_simp, MemWidth.bits]
       by_cases hbt : (s.regs.getRegOrZr r).getLsbD bit = true <;> simp [hbt])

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
  dsimp only [pairMach]
  rw [ha0]
  refine eventually_bind (eventually_pair_of_arm hp harm) fun st hst => by
    rcases st with ⟨sd, pc⟩
    cases pc with
    | mid _ _ | mid3_1 _ _ | mid3_2 _ _ => exact False.elim hst
    | real _ => exact hst

private def armInsStraight : Instr → Bool
  | ⟨_, op⟩ => armOpStraightPure op

private def armCalInv (s1 s2 : MachineData) : Prop :=
  armMach.getGpr s1 (.reg .X30) = armMach.getGpr s2 (.reg .X30)

private theorem armSimEnv :
    CodeHostSimEnv armLayoutOps armCodeSem armInsStraight armBrCondEval armCalInv where
  reloc_is_instr d hr hnl := by
    cases d with
    | instr ins => exact ⟨ins, rfl⟩
    | label l => exact absurd rfl (hnl l)
    | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => cases hr
  mkState_eq _ _ := rfl
  pad_interp_false e _ _ _ _ _ h := by
    letI : Labels := Kraken.Executable.labels e
    simp [trapPadDir, Directive.interp, ByteArray.isEmpty, ByteArray.size,
      Kraken.Effects.All] at h
  step1_nil_directives e {a} hnil {s P} htr := by
    letI : Labels := Kraken.Executable.labels e
    change (Directives.interp (e.directivesAtAddress a) s a (fun pc s' => .done ⟨s', pc⟩)).All P
      at htr
    rw [hnil] at htr; exact htr
  evalBrCond_neg := armBrCondEval_neg
  step_dispatch := fun {_ _ _ _} B {_ i} hi_lt {ins} horig hrel {h1 h2} _ _
      {s _ _} hi1 hi2 hnext hresLbl hretFalse hcallFalse => by
    rcases ins with ⟨w_ins, rop⟩
    by_cases hsp : armOpStraightPure rop = true
    · have hnj : armLayoutOps.jmpOf? (.instr ⟨w_ins, rop⟩) = none := by
        cases w_ins <;> cases rop <;> first | rfl | cases hsp
      have hnc : armLayoutOps.condOf? (.instr ⟨w_ins, rop⟩) = none := by
        cases w_ins <;> cases rop <;> first | rfl | cases hsp
      have hnf : armLayoutOps.isNoFall (.instr ⟨w_ins, rop⟩) = false := by
        cases w_ins <;> cases rop <;> first | rfl | cases hsp
      exact sim_dispatch_straight B horig hsp rfl hnj hnc hnf hi1 hi2 hnext
    · cases hbc : armLayoutOps.condOf? (.instr ⟨w_ins, rop⟩) with
      | some pbc =>
        rcases pbc with ⟨bc, tgtSym⟩
        have hc_eq : Kraken.Directive.instr ⟨w_ins, rop⟩ = armMkCond bc tgtSym :=
          armLayoutOps_law.eq_mkCond_of_condOf _ bc tgtSym hbc
        dsimp only [armCodeSem] at hi1 hi2
        rw [hc_eq] at horig hi1 hi2
        rw [@armMkCond_interp_all (Kraken.Executable.labels h1.exe)] at hi1
        rw [@armMkCond_interp_all (Kraken.Executable.labels h2.exe)] at hi2
        refine sim_dispatch_cond armLayoutOps_law armBrCondEval armBrCondEval_neg B horig
          (fun ht => ?_) (fun hf => ?_)
        · simp only [ht, ↓reduceIte, Kraken.Effects.All] at hi1 hi2
          exact hresLbl tgtSym hi1 hi2
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at hi1 hi2
          exact hnext s hi1 hi2
      | none =>
        cases w_ins with
        | W32 =>
          cases rop with
          | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
            cases tgt <;> first | (cases hrel; done) | (cases hbc; done)
          | _ => exact absurd hrel hsp
        | W64 =>
          cases rop with
          | CBZ _ tgt | CBNZ _ tgt | TBZ _ _ tgt | TBNZ _ _ tgt =>
            cases tgt <;> first | (cases hrel; done) | (cases hbc; done)
          | B_cond cc tgt =>
            cases tgt with
            | label _ =>
              have hinv : armCondInvertible cc = true := hrel
              cases cc <;> first | (cases hinv; done) | (cases hbc; done)
            | _ => cases hrel
          | B tgt =>
            cases tgt <;> try (cases hrel; done)
            rename_i tgtSym
            dsimp only [armCodeSem, Directive.interp, Instr.interp, Operation.interp,
              ConstExpr.evalBranchTarget, Kraken.Effects.All] at hi1 hi2
            exact sim_dispatch_jmp armLayoutOps_law B horig (hresLbl tgtSym hi1 hi2)
          | BL tgt =>
            cases tgt <;> try (cases hrel; done)
            rename_i calSym
            exfalso
            dsimp only [armCodeSem] at hi1 hi2
            simp only [t_step_simp, Reg64s.setRegOrZr_reg64] at hi1 hi2
            rw [show BitVec.ofInt 64 (h1.addrOf (i + 1)).toInt = (h1.addrOf (i + 1)).toBitVec by
              rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]] at hi1
            rw [show BitVec.ofInt 64 (h2.addrOf (i + 1)).toInt = (h2.addrOf (i + 1)).toBitVec by
              rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]] at hi2
            refine hcallFalse calSym (fun a => wr s .X30 a.toBitVec) (fun hinv => ?_) hi1 hi2
            dsimp only [armCalInv, armMach] at hinv
            rw [get_wr_same, get_wr_same] at hinv
            exact dual_start_addr_ne hi_lt hinv
          | RET _ =>
            exfalso
            dsimp only [armCodeSem] at hi1 hi2
            simp only [t_step_simp] at hi1 hi2
            exact hretFalse _ _ hi1 hi2
          | _ => exact absurd hrel hsp

private theorem pairSimBaseOps (hl : LayoutHost pairTarget armLayoutOps) (post : PairState → Prop) :
    SimBaseOps armLayoutOps armCodeSem armInsStraight armBrCondEval
      (fun j s => Eventually (pairMach.step hl.base) post ⟨s, pairMach.addrOf hl.base (hl.k0 + j)⟩)
      (fun l s => Eventually (pairMach.step hl.base) post ⟨s, pairMach.labelAddr hl.base l⟩)
      hl.origCode hl.mapIdx where
  hp2 := hl.hp2
  hp3 := hl.hp3
  hp4 := hl.hp4
  reaches := fun {_ _} hr {_} hcont => reaches_base_of hl (fun _ => rfl) pair_label_addr_succ
    (fun {_ _} hget {_ _} hc => pair_jmp_step_eventually hl.base hget hc) hr hcont
  jmpBase := fun {_ _} hnew {_} hcont =>
    pair_jmp_step_eventually hl.base (base_getElem?_of_newCode hl hnew) hcont
  condBase := fun {j _ _} hnew {_} ht hf =>
    pair_brCond_step_eventually hl.base (base_getElem?_of_newCode hl hnew) ht fun hfb => by
      rw [show hl.k0 + j + 1 = hl.k0 + (j + 1) from by omega]
      exact hf hfb
  lblIff := fun {_ _} hjl {_} => by
    rw [labelAddr_of_newCode hl (fun _ => rfl) hjl]
  straightBase := fun {j ins} hnew hsp {h1 _ i s _ _} hi1 hi2 hnext => by
    rcases ins with ⟨w_ins, rop⟩
    have hpair_d : (LeanQbe.T.Arm64.origProg hl.base)[hl.k0 + j]? = some (.instr ⟨w_ins, rop⟩) :=
      base_getElem?_of_newCode hl hnew
    refine Eventually.step _ _
      (origProg_pure_step hpair_d (isPureOp_of_armOpStraightPure hsp)
        (Kraken.Executable.labels hl.base.base.exe)
        (h1.addrOf i) (h1.addrOf (i + 1)) s
        (fun ms => Eventually (pairMach.step hl.base) post ms) ?_)
      (fun _ h => h)
    dsimp only [armCodeSem, Directive.interp, Instr.interp, Kraken.Effects.All] at hi1 hi2 ⊢
    refine armOpStraightPure_zip hsp s _ _ _ hi1 hi2 fun s' hm1 hm2 => ?_
    change Eventually (pairMach.step hl.base) post
      ⟨s', pairMach.addrOf hl.base (hl.k0 + j + 1)⟩
    rw [show hl.k0 + j + 1 = hl.k0 + (j + 1) from by omega]
    exact hnext s' hm1 hm2

@[reducible] private def emptyPairHost (h : Host) : PairHost where
  base := h
  origCode := []
  k0 := 0
  hk0 := Nat.zero_le _
  hInfix := ⟨h.prog, by simp [pairDirs]⟩

private theorem emptyPairHost_addrOf (h : Host) (m : Nat) :
    pairMach.addrOf (emptyPairHost h) m = .real (@Host.addrOf h m) := by
  simp [pairMach, pairAddrOf, pairChunks, mapChunksPos]

private theorem arm_lift_fallsTo (hl : LayoutHost pairTarget armLayoutOps)
    {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List Empty} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : PairState → Prop}
    (hnl : Rega.NoLab pairTarget.toIsa c)
    (hspec : ∀ (h : PairHost) (k' : Nat) (post' : PairState → Prop),
      pairMach.FallsTo armGpr.condReads h k' c gClob vClob fClob s Q post') :
    (layoutMach pairTarget armLayoutOps trapPadDir).FallsTo armGpr.condReads hl k c gClob vClob
      fClob s Q post :=
  fun hc hcont =>
    sim_lift_fallsTo armSimEnv (pairSimBaseOps hl post) hl.hlen hl.hrel
      (LayoutRun := fun idx s' =>
        Eventually (pairMach.step hl.base) post ⟨s', layoutAddrOf hl idx⟩)
      (fun hlt _ hr => by rwa [layoutAddrOf_of_le hl (Nat.le_of_lt hlt)])
      (fun hle _ hr => by rwa [← layoutAddrOf_of_le hl hle])
      hnl (noLab_infix_origProg_of armLayoutOps_law (fun _ => rfl) trapPadDir hl hnl hc)
      (fun hkle => origProg_infix_at trapPadDir hl hkle hc)
      (P := fun s' => Q s' ∧ armMach.Frame armGpr.condReads s s' gClob vClob fClob)
      (fun s' hp => hcont s' hp.1 hp.2)
      fun h post' hc0 hci => by
        let hp := emptyPairHost h
        have hci' : c.IsInfixAt (pairMach.prog hp) 0 := by
          simpa [pairMach, LeanQbe.T.Arm64.origProg, hp, pairDirs] using hc0
        have hev := hspec hp 0 (PairPost post') hci' fun s' hq hfr => by
          change Eventually (pairMach.step hp) (PairPost post')
            ⟨s', pairMach.addrOf hp (0 + c.length)⟩
          rw [emptyPairHost_addrOf h (0 + c.length)]
          exact eventually_pair_of_arm hp (hci s' ⟨hq, hfr⟩)
        change Eventually (pairMach.step hp) (PairPost post') ⟨s, pairMach.addrOf hp 0⟩ at hev
        rw [emptyPairHost_addrOf h 0] at hev
        exact arm_of_eventually_pair hp hev

private theorem arm_lift_branch (hl : LayoutHost pairTarget armLayoutOps)
    {k j : Nat} {l : Sym} {c : List Directive} {fClob : FlagMask} (vb : Bool)
    {s : MachineData} {post : PairState → Prop}
    (hnl : Rega.NoLab pairTarget.toIsa c)
    (hc : c.IsInfixAt (BlockLayout.origProg trapPadDir hl) k)
    (hlab : pairMach.labelAddr hl.base l = layoutAddrOf hl j)
    (hcont : ∀ s', pairMach.Frame armGpr.condReads s s' armScratch [] fClob →
      pairMach.mem s' = pairMach.mem s →
      (vb = true → (layoutMach pairTarget armLayoutOps trapPadDir).Run hl j s' post) ∧
      (vb = false →
        (layoutMach pairTarget armLayoutOps trapPadDir).Run hl (k + c.length) s' post))
    (hspec : ∀ (h : PairHost) (k' j' : Nat) (post' : PairState → Prop),
      c.IsInfixAt (pairMach.prog h) k' →
      pairMach.labelAddr h l = pairMach.addrOf h j' →
      (∀ s', pairMach.Frame armGpr.condReads s s' armScratch [] fClob →
        pairMach.mem s' = pairMach.mem s →
        (vb = true → pairMach.Run h j' s' post') ∧
        (vb = false → pairMach.Run h (k' + c.length) s' post')) →
      pairMach.Run h k' s post') :
    (layoutMach pairTarget armLayoutOps trapPadDir).Run hl k s post :=
  sim_lift_branch armSimEnv (pairSimBaseOps hl post) hl.hlen hl.hrel
    (LayoutRun := fun idx s' =>
      Eventually (pairMach.step hl.base) post ⟨s', layoutAddrOf hl idx⟩)
    (fun hlt _ hr => by rwa [layoutAddrOf_of_le hl (Nat.le_of_lt hlt)])
    (fun hle _ hr => by rwa [← layoutAddrOf_of_le hl hle])
    vb hnl (noLab_infix_origProg_of armLayoutOps_law (fun _ => rfl) trapPadDir hl hnl hc)
    (fun hkle => origProg_infix_at trapPadDir hl hkle hc)
    (Fr := fun s' => armMach.Frame armGpr.condReads s s' armScratch [] fClob ∧ s'.dmem = s.dmem)
    (fun _ _ h1 h2 =>
      (h1.1.1 (.reg .X30) (by simp [armScratch])).trans
        (h2.1.1 (.reg .X30) (by simp [armScratch])).symm)
    (fun s' hfr ht => by rw [hlab]; exact (hcont s' hfr.1 hfr.2).1 ht)
    (fun s' hfr hf => (hcont s' hfr.1 hfr.2).2 hf)
    fun h j' post' hc0 hlab0 hci => by
      let hp := emptyPairHost h
      have hci' : c.IsInfixAt (pairMach.prog hp) 0 := by
        simpa [pairMach, LeanQbe.T.Arm64.origProg, hp, pairDirs] using hc0
      have hlab' : pairMach.labelAddr hp l = pairMach.addrOf hp j' := by
        rw [emptyPairHost_addrOf h j']
        exact congrArg PairAddr.real hlab0
      have hev := hspec hp 0 j' (PairPost post') hci' hlab' fun s' hfr hm =>
        ⟨fun ht => by
           change Eventually (pairMach.step hp) (PairPost post') ⟨s', pairMach.addrOf hp j'⟩
           rw [emptyPairHost_addrOf h j']
           exact eventually_pair_of_arm hp ((hci s' ⟨hfr, hm⟩).1 ht),
         fun hf => by
           change Eventually (pairMach.step hp) (PairPost post')
             ⟨s', pairMach.addrOf hp (0 + c.length)⟩
           rw [emptyPairHost_addrOf h (0 + c.length)]
           exact eventually_pair_of_arm hp ((hci s' ⟨hfr, hm⟩).2 hf)⟩
      change Eventually (pairMach.step hp) (PairPost post') ⟨s, pairMach.addrOf hp 0⟩ at hev
      rw [emptyPairHost_addrOf h 0] at hev
      exact arm_of_eventually_pair hp hev

private def pairLayoutHostSpec (hcl : Rega.LabelClean armTarget.toIsa) :
    LayoutHostSpec pairTarget armLayoutOps where
  opsLaw := armLayoutOps_law
  labelClean := hcl
  opZ_none := rfl
  mkLabel_eq _ := rfl
  padDir := trapPadDir
  padDir_noLab := rfl
  label_addr_succ := pair_label_addr_succ
  lift_fallsTo := fun {hl} => arm_lift_fallsTo hl
  lift_branch := fun {hl} => arm_lift_branch hl
  call_single sym := ⟨.instr (armCallI sym), rfl, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  ret_single := ⟨.instr armRetI, rfl, rfl, rfl, rfl, fun h => by cases h⟩
  exitJmp_single _ := ⟨rfl, fun h => by cases h⟩
  callTable_not_reloc hr tblName := by
    cases hr; exact ⟨armAdr .X16 tblName, List.mem_cons_self, rfl, rfl, fun h => by cases h⟩
  roAddr_not_reloc hfn rd sym _ hnsp := by
    cases hfn; cases rd with
    | SP => exact absurd rfl hnsp
    | reg x => exact ⟨armDirAdrp x sym, List.mem_cons_self, rfl, rfl, fun h => by cases h⟩
  callInd_not_reloc hr hfn := by
    cases hr; cases hfn
    refine ⟨.instr (armInsI (.BLR (.low (.reg .X9) .W64))), ?_, rfl, rfl, fun h => by cases h⟩
    simp [armCallReg, armCallRegIns, emitClean]
  fnAddr_not_reloc hfn rd sym _ hnsp := by
    cases hfn; cases rd with
    | SP => exact absurd rfl hnsp
    | reg x => exact ⟨armDirAdrp x sym, List.mem_cons_self, rfl, rfl, fun h => by cases h⟩

/-! ## 4. Main Arm64 Block-Placement + Pair-Fusion Soundness Theorems -/

private def mkLayoutPairHost (host : armMach.Host) (hints : armTarget.toIsa.Hints)
    (E : Rega.Ext) (tables : List CallTable) (f : Fn) {origCode : List Directive} {k₀ : Nat}
    (hl : Rega.lowerFn armTarget.toIsa hints E f tables = .ok origCode)
    (hc : (pairDirs (armLayoutDirs origCode)).IsInfixAt (armMach.prog host) k₀) : PairHost where
  base := host
  origCode := armLayoutDirs origCode
  k0 := k₀
  hInfix := hc
  hk0 := by
    have hmem1 := armLayoutDirs_label_mem_of_mem origCode f.name (lowerFn_entry_label_mem hl)
    have hne := @pairDirs_ne_nil_of_ne_nil (armLayoutDirs origCode)
      (fun hemp => by rw [hemp] at hmem1; cases hmem1)
    rcases hc with ⟨tl, htl⟩
    have hlen := congrArg List.length htl
    have hpos : 0 < (pairDirs (armLayoutDirs origCode)).length :=
      Nat.pos_of_ne_zero (mt List.length_eq_zero_iff.mp hne)
    dsimp only [armMach] at hlen ⊢
    simp only [List.length_append, List.length_drop] at hlen
    omega

/-- **Main Arm64 soundness theorem (with indirect call tables).** -/
public theorem arm_lowerFn_layout_pair_tables_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext) (tables : List CallTable)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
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
  let hp := mkLayoutPairHost host hints E tables f hl hc
  exact arm_fnSpec_of_pair <|
    layoutDirs_lowerFn_tables_correct (pairLayoutHostSpec hcl) hp hints E tables f Γ n nX bound
      hwf hl (origCode_infix_origProg hp) (pair_labelsUnique hu) hfr hn
      (fun g as bs hg => ⟨pair_fnSpec_of_arm (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
      (fun g hg => ⟨pair_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩) (pair_tablesOk_of_arm htables)

/-- **Main Arm64 soundness theorem (with indirect call tables & SLRO `.rodata`).** -/
public theorem arm_lowerFn_layout_pair_tables_ro_correct (hcl : Rega.LabelClean armTarget.toIsa)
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
  let hp := mkLayoutPairHost host hints E tables f hl hc
  exact arm_fnSpecRo_of_pair <|
    layoutDirs_lowerFn_tables_ro_correct (pairLayoutHostSpec hcl) hp hints E tables ro f Γ n nX
      bound hwf hl (origCode_infix_origProg hp) (pair_labelsUnique hu) hfr hn
      (fun g as bs hg => ⟨pair_fnSpecRo_of_arm (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
      (fun g hg => ⟨pair_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩)
      (pair_tablesOk_of_arm htables) (pair_roAddrOk_of_arm hro)

/-- **Master Arm64 generalized soundness theorem.** -/
public theorem arm_lowerFn_layout_pair_gen_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env) (Ψ : CodeSpecEnv)
    (n nX indBound : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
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
    (hcs : E.hasCallInd = true → armTarget.CodeSpecOk host ro Ψ indBound nX ∧
      Rega.effFrame armTarget.toIsa hints E tables + armFrame.raBytes + indBound ≤ n) :
    armTarget.FnSpecGen host (some ro) (armMach.labelAddr host f.name)
      (Func.specRoInd ro Γ Ψ f.body) n nX := by
  let hp := mkLayoutPairHost host hints E tables f hl hc
  exact arm_fnSpecGen_of_pair_real <|
    layoutDirs_lowerFn_gen_correct (pairLayoutHostSpec hcl) hp hints E tables ro f Γ Ψ n nX
      indBound bound hwf hl (origCode_infix_origProg hp) (pair_labelsUnique hu) hfr hn
      (fun g as bs hg => ⟨pair_fnSpecRo_of_arm (hcal g as bs hg).1, (hcal g as bs hg).2⟩)
      (fun g hg => ⟨pair_defined_iff.mpr (hex g hg).1, (hex g hg).2⟩)
      (pair_tablesOk_of_arm htables) (pair_roAddrOk_of_arm hro) (pair_codeAddrOk_of_arm hca)
      (fun hci => ⟨pair_codeSpecOk_of_arm (hcs hci).1, (hcs hci).2⟩)

/-- **Main Arm64 W2-A6-WIRE soundness theorem.** -/
public theorem arm_lowerFn_layout_pair_correct (hcl : Rega.LabelClean armTarget.toIsa)
    (host : armMach.Host) (hints : armTarget.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ : Env) (n nX : Nat) (bound : Sym → Nat) {origCode : List Directive} {k₀ : Nat}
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
