module

public import LeanQbe.T.Amd64.IselLemmas2
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# x64 Bitmask Select Proofs (`IselLemmasMask`)

Soundness of `fallsTo_sbb_self_z`, `wp_selectFlagMask_z`, and `wp_selectGprMask_z`
for `{-1, 0, 1}` flag- and GPR-boolean constant selects.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

abbrev SelectPost (z32 : Bool) (w : Width) (rd : Reg64) (want : BitVec w.bits)
    (clob : FlagMask) (s s' : MachineData) : Prop :=
  (s'.regs.get64 rd).setWidth w.bits = want ∧
  (z32 = true → w = .W32 → s'.regs.get64 rd = want.setWidth 64) ∧
  X64RegFrame s s' (rd :: x64Scratch) ∧
  s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ x64Mach.UpdFlags x64CondReads s s' clob

private theorem fallsTo_sbb_self_z (cw : Width) (hcw : cw = .W32 ∨ cw = .W64)
    (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW cw (.sbb (.reg (regW cw rd)) (.reg (regW cw rd)))) s (fun s' =>
      let want : BitVec cw.bits := if s.status.cf then ~~~0#cw.bits else 0#cw.bits
      ∃ rv status, rv.setWidth cw.bits = want ∧
        (cw = .W32 → rv = want.setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ _ _ _ _ hk
  rcases hcw with rfl | rfl
  · simp only [insW, regW, t_step_simp, Reg64s.set, Width.bits]
    refine hk _ ⟨_, _, ?_, ?_, rfl⟩
    · cases s.status.cf <;> simp <;> wnf_omega
    · intro _; cases s.status.cf <;> simp <;> wnf_omega
  · simp only [insW, regW, t_step_simp, Reg64s.set, Width.bits]
    refine hk _ ⟨_, _, ?_, (fun h => by cases h), rfl⟩
    cases s.status.cf <;> simp <;> wnf_omega

theorem wp_selectFlagMask_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) {ca cb : BitVec w.bits} {rd : Reg64} {c : List Instr}
    {clob : FlagMask} {s : MachineData}
    (hc : selectFlagMaskIns w cc ca cb rd = some (c, clob)) :
    let want := if cc.interp s.status then ca else cb
    _root_.Program.wp (emitClean c) (fun s' =>
      (s'.regs.get64 rd).setWidth w.bits = want ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = want.setWidth 64) ∧
      X64RegFrame s s' [rd] ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ clob = maskAll) E s := by
  let cw : Width := if w == .W64 then .W64 else .W32
  have hcw : cw = .W32 ∨ cw = .W64 := by cases w <;> simp [cw]
  have hwle : w.bits ≤ cw.bits := by cases w <;> simp [cw, Width.bits]
  have emit_wp (c0 : CondCode) (orOne : Bool)
      (hwant : (if c0.interp s.status then ~~~0#w.bits else if orOne then 1#w.bits else 0#w.bits) =
        if cc.interp s.status then ca else cb)
      (he : (let orIns : List Instr :=
          if orOne then [x64InsI cw (.or (.reg (regW cw rd)) (immBitsOp cw 1#cw.bits))] else []
        let orIns8 : List Instr :=
          if orOne then [x64InsI .W8 (.or (.reg (b8 rd)) (immBitsOp .W8 1#8))] else []
        if c0 == .c then
          some ([x64InsI cw (.sbb (.reg (regW cw rd)) (.reg (regW cw rd)))] ++ orIns, maskAll)
        else if w == .W8 then
          some ([x64InsI .W8 (.setcc c0 (.reg (b8 rd))),
                 x64InsI .W8 (.neg (.reg (b8 rd)))] ++ orIns8, maskAll)
        else if !orOne then
          some ([x64InsI .W8 (.setcc c0 (.reg (b8 rd))),
                 x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rd))),
                 x64InsI cw (.neg (.reg (regW cw rd)))], maskAll)
        else none) = some (c, clob)) :
      _root_.Program.wp (emitClean c) (fun s' =>
        (s'.regs.get64 rd).setWidth w.bits = (if cc.interp s.status then ca else cb) ∧
        (z32 = true → w = .W32 →
          s'.regs.get64 rd = (if cc.interp s.status then ca else cb).setWidth 64) ∧
        X64RegFrame s s' [rd] ∧
        s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ clob = maskAll) E s := by
    dsimp only at he
    rw [← hwant]
    by_cases hcf : (c0 == .c) = true
    · have hc0 : c0 = .c := (beq_cond_iff c0 .c).1 hcf; subst hc0
      simp only [hcf, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      cases orOne with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_sbb_self_z cw hcw s rd)) ?_
        rintro _ ⟨rv, st, hrv, hrv32, rfl⟩
        refine ⟨?_, fun _ hw => ?_, X64RegFrame.of_set64 s rd rv st, rfl, rfl, trivial⟩
        · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv hwle, hrv]
          dsimp only [cw, CondCode.interp]
          cases w <;> (by_cases hcfv : s.status.cf = true <;> simp only [hcfv] <;> decide)
        · subst hw
          have hcw32 : cw = .W32 := rfl
          rw [Reg64s.get64_set64_same, hrv32 hcw32]
          dsimp only [cw, CondCode.interp]
          by_cases hcfv : s.status.cf = true <;> simp only [hcfv] <;> decide
      | true =>
        simp only [↓reduceIte, List.cons_append, List.nil_append, emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sbb_self_z cw hcw s rd)) ?_
        rintro _ ⟨rv, st, hrv, hrv32, rfl⟩
        refine Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_aluBinIns_imm_z cw .or _ rd 1#cw.bits)) ?_
        rintro _ ⟨rv2, st2, hrv2, hrv2_32, _, rfl⟩
        refine ⟨?_, fun _ hw => ?_,
          (X64RegFrame.of_set64 s rd rv st).set64 List.mem_cons_self rv2 st2, rfl, rfl, trivial⟩
        · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv2 hwle, hrv2,
            Reg64s.get64_set64_same, hrv]
          dsimp only [cw, CondCode.interp, AluBinKind.eval]
          cases w <;> (by_cases hcfv : s.status.cf = true <;> simp only [hcfv] <;> decide)
        · subst hw
          have hcw32 : cw = .W32 := rfl
          rw [Reg64s.get64_set64_same, hrv2_32 hcw32, Reg64s.get64_set64_same, hrv]
          dsimp only [cw, CondCode.interp, AluBinKind.eval]
          by_cases hcfv : s.status.cf = true <;> simp only [hcfv] <;> decide
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at he
      by_cases hw8 : (w == .W8) = true
      · have hw8' : w = .W8 := by cases w <;> simp at hw8 <;> rfl
        subst hw8'
        simp only [hw8, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        cases orOne with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s c0 rd)) ?_
          rintro _ rfl
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z .W8 _ rd)) ?_
          rintro _ ⟨rv, st, hrv, _, _, rfl⟩
          refine ⟨?_, (fun _ hw => by cases hw),
            (X64RegFrame.of_set64 s rd _ s.status).set64 List.mem_cons_self rv st, rfl, rfl,
            trivial⟩
          rw [Reg64s.get64_set64_same, hrv, Reg64s.get64_set64_same,
            replaceLow_setWidth_le (by decide)]
          cases c0.interp s.status <;> decide
        | true =>
          simp only [↓reduceIte, List.cons_append, List.nil_append, emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s c0 rd)) ?_
          rintro _ rfl
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_negW_z .W8 _ rd)) ?_
          rintro _ ⟨rv, st, hrv, _, _, rfl⟩
          refine Program.wp.mono (Directive.FallsTo.wp
            (fallsTo_aluBinIns_imm_z .W8 .or _ rd 1#8)) ?_
          rintro _ ⟨rv2, st2, hrv2, _, _, rfl⟩
          refine ⟨?_, (fun _ hw => by cases hw),
            ((X64RegFrame.of_set64 s rd _ s.status).set64 List.mem_cons_self rv st).set64
              List.mem_cons_self rv2 st2, rfl, rfl, trivial⟩
          rw [Reg64s.get64_set64_same, hrv2, Reg64s.get64_set64_same, hrv,
            Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide)]
          dsimp only [AluBinKind.eval]; cases c0.interp s.status <;> decide
      · simp only [hw8, Bool.false_eq_true, ↓reduceIte] at he
        cases orOne with
        | true => simp at he
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s c0 rd)) ?_
          rintro _ rfl
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movzx8 _ rd rd)) ?_
          rintro _ rfl
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z cw _ rd)) ?_
          rintro _ ⟨rv, st, hrv, hrv32, _, rfl⟩
          refine ⟨?_, fun _ hw => ?_,
            ((X64RegFrame.of_set64 s rd _ s.status).set64 List.mem_cons_self _ s.status).set64
              List.mem_cons_self rv st, rfl, rfl, trivial⟩
          · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv hwle, hrv,
              Reg64s.get64_set64_same, Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide)]
            dsimp only [cw]; cases w <;> cases c0.interp s.status <;> decide
          · subst hw
            have hcw32 : cw = .W32 := rfl
            rw [Reg64s.get64_set64_same, hrv32 hcw32, Reg64s.get64_set64_same,
              Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide)]
            dsimp only [cw]; cases c0.interp s.status <;> decide
  unfold selectFlagMaskIns at hc; dsimp only at hc
  split at hc
  · rename_i h1; rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
    have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
    exact emit_wp cc false (by rw [ha', hb']; cases cc.interp s.status <;> rfl) hc
  · split at hc
    · rename_i h2; rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
      have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
      exact emit_wp (x64NegCond cc) false
        (by rw [ha', hb', x64NegCond_interp]; cases cc.interp s.status <;> rfl) hc
    · split at hc
      · rename_i h3; rcases Bool.and_eq_true_iff.mp h3 with ⟨ha, hb⟩
        have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
        exact emit_wp cc true (by rw [ha', hb']; cases cc.interp s.status <;> rfl) hc
      · split at hc
        · rename_i h4; rcases Bool.and_eq_true_iff.mp h4 with ⟨ha, hb⟩
          have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
          exact emit_wp (x64NegCond cc) true
            (by rw [ha', hb', x64NegCond_interp]; cases cc.interp s.status <;> rfl) hc
        · simp at hc

theorem wp_selectGprMask_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (rc : Reg64) {ca cb : BitVec w.bits} {rd : Reg64} {c : List Instr}
    {clob : FlagMask} {b : Bool} {s : MachineData}
    (hc : selectGprMaskIns w rc ca cb rd = some (c, clob))
    (hrc : GprHolds (s.regs.get64 rc) .bool b) :
    let want := if b then ca else cb
    _root_.Program.wp (emitClean c) (fun s' =>
      (s'.regs.get64 rd).setWidth w.bits = want ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = want.setWidth 64) ∧
      X64RegFrame s s' [rd] ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      x64Mach.UpdFlags x64CondReads s s' clob) E s := by
  let cw : Width := if w == .W64 then .W64 else .W32
  let ew : Width := if w == .W8 then .W8 else cw
  have hwle : w.bits ≤ ew.bits := by cases w <;> simp [ew, cw, Width.bits]
  have hrc8 : (s.regs.get64 rc).setWidth 8 = BitVec.ofNat 8 b.toNat := hrc
  have prep_wp : _root_.Program.wp (emitClean
      (if w == .W8 then (if rc == rd then [] else [movWI .W8 rd rc])
        else [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]))
      (fun s1 => (s1.regs.get64 rd).setWidth ew.bits = BitVec.ofNat ew.bits b.toNat ∧
        X64RegFrame s s1 [rd] ∧ s1.dmem = s.dmem ∧ s1.zmms = s.zmms) E s := by
    cases w with
    | W8 =>
      dsimp only [ew, cw]
      by_cases hrr : (rc == rd) = true
      · have hrr' := (beq_reg64_iff rc rd).1 hrr; subst hrr'
        have hif : (if (Width.W8 == .W8) = true then
            (if (rc == rc) = true then [] else [movWI .W8 rc rc])
            else [x64InsI .W32 (.movzx (.reg (d rc)) (.reg (b8 rc)))]) = [] := by
          simp
        rw [hif, emitClean_nil]
        exact _root_.Program.wp_nil ⟨by simpa using hrc8, X64RegFrame.refl _ _, rfl, rfl⟩
      · have hif : (if (Width.W8 == .W8) = true then
            (if (rc == rd) = true then [] else [movWI .W8 rd rc])
            else [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]) = [movWI .W8 rd rc] := by
          simp [hrr]
        rw [hif, emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW .W8 s rd rc)) ?_
        rintro _ rfl
        refine ⟨by simpa [Reg64s.get64_set64_same,
          setWidth_movWVal_of_le .W8 (Nat.le_refl _)] using hrc8,
          X64RegFrame.of_set64 s rd _ s.status, rfl, rfl⟩
    | W16 | W32 | W64 =>
      dsimp only [ew, cw]
      change _root_.Program.wp
        (emitClean [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]) _ E s
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movzx8 s rd rc)) ?_
      rintro _ rfl
      refine ⟨?_, X64RegFrame.of_set64 s rd _ s.status, rfl, rfl⟩
      rw [Reg64s.get64_set64_same, hrc8]
      cases b <;> decide
  unfold selectGprMaskIns at hc; dsimp only at hc
  split at hc
  · rename_i heq; have hcab := beq_iff_eq.mp heq; subst hcab
    simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
    rintro _ rfl
    have hw0 : (if b then ca else ca) = ca := by cases b <;> rfl
    exact ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hw0],
      fun _ hw => by subst hw; rw [Reg64s.get64_set64_same, hw0],
      X64RegFrame.of_set64 s rd _ s.status, rfl, rfl, updFlags_of_status_eq rfl _⟩
  · split at hc
    · rename_i h10; rcases Bool.and_eq_true_iff.mp h10 with ⟨h1, h0⟩
      have h1' := beq_iff_eq.mp h1; have h0' := beq_iff_eq.mp h0
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movzx8 s rd rc)) ?_
      rintro _ rfl
      refine ⟨?_, fun _ hw => ?_, X64RegFrame.of_set64 s rd _ s.status, rfl, rfl,
        updFlags_of_status_eq rfl _⟩
      · rw [Reg64s.get64_set64_same, hrc8, h1', h0']; cases w <;> cases b <;> rfl
      · subst hw; rw [Reg64s.get64_set64_same, hrc8, h1', h0']; cases b <;> rfl
    · split at hc
      · rename_i h01; rcases Bool.and_eq_true_iff.mp h01 with ⟨h0, h1⟩
        have h0' := beq_iff_eq.mp h0; have h1' := beq_iff_eq.mp h1
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movzx8 s rd rc)) ?_
        rintro _ rfl
        refine Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_aluBinIns_imm_z .W32 .xor _ rd 1#32)) ?_
        rintro _ ⟨rv, st, hrv, hrv32, _, rfl⟩
        refine ⟨?_, fun _ hw => ?_,
          (X64RegFrame.of_set64 s rd _ s.status).set64 List.mem_cons_self rv st, rfl, rfl,
          updFlags_maskAll _ _⟩
        · rw [Reg64s.get64_set64_same, h0', h1']
          have h32 : rv = (BitVec.ofNat 32 (!b).toNat).setWidth 64 := by
            rw [hrv32 rfl, Reg64s.get64_set64_same, hrc8]
            dsimp only [AluBinKind.eval]; cases b <;> decide
          rw [h32]; cases w <;> cases b <;> decide
        · subst hw; rw [Reg64s.get64_set64_same, hrv32 rfl, Reg64s.get64_set64_same, hrc8, h0', h1']
          dsimp only [AluBinKind.eval]; cases b <;> decide
      · split at hc
        · rename_i hneg; rcases Bool.and_eq_true_iff.mp hneg with ⟨ha, hb⟩
          have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
          rw [emitClean_append]; refine Program.wp.append prep_wp ?_
          rintro s1 ⟨hs1, hfr1, hm1, hz1⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z ew s1 rd)) ?_
          rintro _ ⟨rv, st, hrv, hrv32, _, rfl⟩
          refine ⟨?_, fun _ hw => ?_, hfr1.set64 List.mem_cons_self rv st, hm1, hz1,
            updFlags_maskAll _ _⟩
          · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv hwle, hrv, hs1,
              ha', hb']
            dsimp only [ew, cw]; cases w <;> cases b <;> decide
          · subst hw
            have hew32 : ew = .W32 := rfl
            rw [Reg64s.get64_set64_same, hrv32 hew32, hs1, ha', hb']
            dsimp only [ew, cw]; cases b <;> decide
        · split at hc
          · rename_i hsub; rcases Bool.and_eq_true_iff.mp hsub with ⟨ha, hb⟩
            have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
            rw [emitClean_append]; refine Program.wp.append prep_wp ?_
            rintro s1 ⟨hs1, hfr1, hm1, hz1⟩
            simp only [emitClean_cons, emitClean_nil]
            refine Program.wp.mono (Directive.FallsTo.wp
              (fallsTo_aluBinIns_imm_z ew .sub s1 rd 1#ew.bits)) ?_
            rintro _ ⟨rv, st, hrv, hrv32, _, rfl⟩
            refine ⟨?_, fun _ hw => ?_, hfr1.set64 List.mem_cons_self rv st, hm1, hz1,
              updFlags_maskAll _ _⟩
            · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv hwle, hrv, hs1,
                ha', hb']
              dsimp only [ew, cw, AluBinKind.eval]; cases w <;> cases b <;> decide
            · subst hw
              have hew32 : ew = .W32 := rfl
              rw [Reg64s.get64_set64_same, hrv32 hew32, hs1, ha', hb']
              dsimp only [ew, cw, AluBinKind.eval]; cases b <;> decide
          · split at hc
            · rename_i hno; rcases Bool.and_eq_true_iff.mp hno with ⟨ha, hb⟩
              have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
              simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
              rw [emitClean_append]; refine Program.wp.append prep_wp ?_
              rintro s1 ⟨hs1, hfr1, hm1, hz1⟩
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_negW_z ew s1 rd)) ?_
              rintro _ ⟨rv, st, hrv, _, _, rfl⟩
              refine Program.wp.mono (Directive.FallsTo.wp
                (fallsTo_aluBinIns_imm_z ew .or _ rd 1#ew.bits)) ?_
              rintro _ ⟨rv2, st2, hrv2, hrv2_32, _, rfl⟩
              refine ⟨?_, fun _ hw => ?_,
                (hfr1.set64 List.mem_cons_self rv st).set64 List.mem_cons_self rv2 st2, hm1, hz1,
                updFlags_maskAll _ _⟩
              · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv2 hwle, hrv2,
                  Reg64s.get64_set64_same, hrv, hs1, ha', hb']
                dsimp only [ew, cw, AluBinKind.eval]; cases w <;> cases b <;> decide
              · subst hw
                have hew32 : ew = .W32 := rfl
                rw [Reg64s.get64_set64_same, hrv2_32 hew32, Reg64s.get64_set64_same, hrv, hs1,
                  ha', hb']
                dsimp only [ew, cw, AluBinKind.eval]; cases b <;> decide
            · split at hc
              · rename_i hso; rcases Bool.and_eq_true_iff.mp hso with ⟨ha, hb⟩
                have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb
                simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
                rw [emitClean_append]; refine Program.wp.append prep_wp ?_
                rintro s1 ⟨hs1, hfr1, hm1, hz1⟩
                simp only [emitClean_cons, emitClean_nil]
                refine Program.wp.cons (Directive.FallsTo.wp
                  (fallsTo_aluBinIns_imm_z ew .sub s1 rd 1#ew.bits)) ?_
                rintro _ ⟨rv, st, hrv, _, _, rfl⟩
                refine Program.wp.mono (Directive.FallsTo.wp
                  (fallsTo_aluBinIns_imm_z ew .or _ rd 1#ew.bits)) ?_
                rintro _ ⟨rv2, st2, hrv2, hrv2_32, _, rfl⟩
                refine ⟨?_, fun _ hw => ?_,
                  (hfr1.set64 List.mem_cons_self rv st).set64 List.mem_cons_self rv2 st2, hm1, hz1,
                  updFlags_maskAll _ _⟩
                · rw [Reg64s.get64_set64_same, ← BitVec.setWidth_setWidth_of_le rv2 hwle, hrv2,
                    Reg64s.get64_set64_same, hrv, hs1, ha', hb']
                  dsimp only [ew, cw, AluBinKind.eval]; cases w <;> cases b <;> decide
                · subst hw
                  have hew32 : ew = .W32 := rfl
                  rw [Reg64s.get64_set64_same, hrv2_32 hew32, Reg64s.get64_set64_same, hrv, hs1,
                    ha', hb']
                  dsimp only [ew, cw, AluBinKind.eval]; cases b <;> decide
              · simp at hc


end LeanQbe.T.Amd64
