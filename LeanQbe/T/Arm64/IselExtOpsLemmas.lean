module

public import LeanQbe.T.Arm64.IselExtOps
public import LeanQbe.T.Arm64.IselShiftLemmas
public import LeanQbe.T.Arm64.IselLemmas31
public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.AsmV2.Sound
import Kraken.AArch64.Parser

/-!
# Arm64 Extended Ops Correctness, Purity & AsmV2 Round-Trip Proofs (`IselExtOpsLemmas`)

Verifies `LeanQbe.T.Arm64.IselExtOps`:
1. Dynamic `CINC`/`CINV`/`CSINC`/`CSINV` (`armSelectExt?`, `armSelectInc?`, `armSelectInv?`,
   `armCinc?`, `armCinv?`): `Program.wp` / `FallsTo` simulation, 32-bit upper-half zeroing,
   label-freedom, and `PureIns`/`PureB` purity.
2. Inverted-operand bitwise ops (`BIC_s`, `ORN_s`, `EON_s` via `armShiftedInvBitwise?` &
   `armInvBitwise?`): `Program.wp` / `FallsTo` simulation with `OpCode.wp` & `zero32`,
   label-freedom, and `PureIns`/`PureB` purity.
3. Shifted `TST` (`armShiftedTest?`) and shifted/negated/immediate `CMN` (`armShiftedCmnZero?`,
   `armShiftedCmnNeg?`, `armCmnNeg?`, `armCmnImmZero?`, `armCmnImmNeg?`): `Program.wp` /
   `FallsTo` simulation, `AbiGprHolds`, `FlagCmpOk`, label-freedom, and `PureIns`/`PureB` purity.
4. `AsmV2` `encodeInstr`/`decodeWord` round-trips via `encodeInstr_sound` for all `AsmV2`-encoded
   instructions (`CSINC`/`CINC`, `CSINV`/`CINV`, `ADD_e #1`, `ORN_s`, `ORR_s`, `ANDS_i #1`,
   `ANDS_s`, `ADDS_s`, `ADDS_e`). Note: `BIC_s` and `EON_s` have full Kraken `FallsTo`,
   `zero32`, `ParserChecks`, and `PureIns`/`PureB` proofs here;
   `Arm64/AsmV2/{ArmXmlSpec,Encode}.lean` (outside `A3-EXT` file ownership) currently lacks
   `bicSh`/`eonSh` rows.
5. Kernel `rfl` `ParserChecks` against `Kraken.AArch64.Parser`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T

/-! ## 1. Dynamic `CINC`/`CINV`/`CSINC`/`CSINV` Correctness -/

section SelectExt

private theorem armSelectExtConstTrue_wp [Host] (op : ArmCondSelExtOp) (rw : RegWidth)
    (d y : XReg) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr (armSelectExtConstTrueInstrI op rw d y)]
      (fun s' => s' = wr s d (match op with
        | .inc => (((s.regs.getXReg y).toBitVec.setWidth rw.bits) + 1#rw.bits).setWidth 64
        | .inv => (~~~((s.regs.getXReg y).toBitVec.setWidth rw.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases op
  · refine armDirFallsTo_wp fun {_} p next jmp Q hk => ?_
    have himm := armImm12_some (by decide : 64 ≤ 64)
      (by rfl : armImm12? (1#64) = some (.imm { imm := .int64 1, shift := .S0 })) rw p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    cases rw <;>
      (simp only [armSelectExtConstTrueInstrI, armIselInsI, t_step_simp] at himm ⊢
       rw [himm]
       simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
       exact hk _ rfl)
  · dsimp only [armSelectExtConstTrueInstrI, armIselInsI]
    exact armOrnNotDir_wp rw d y s

private theorem armSelectExtInstr_wp [Host] (op : ArmCondSelExtOp) (rw : RegWidth)
    (d x y : XReg) (cond : ArmCond) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr (armSelectExtInstrI op rw d x y cond)]
      (fun s' => s' = wr s d ((if cond.interp s.status
        then (s.regs.getXReg x).toBitVec.setWidth rw.bits
        else match op with
          | .inc => (s.regs.getXReg y).toBitVec.setWidth rw.bits + 1#rw.bits
          | .inv => ~~~((s.regs.getXReg y).toBitVec.setWidth rw.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases op
  · dsimp only [armSelectExtInstrI, armIselInsI]
    simpa [getRegOrZr_zr] using armSelectDir_wp 1 rw d (.reg x) (.reg y) cond s
  · dsimp only [armSelectExtInstrI, armIselInsI]
    simpa [getRegOrZr_zr] using armSelectDir_wp 2 rw d (.reg x) (.reg y) cond s

theorem armSelectExt_noLab {op : ArmCondSelExtOp} {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {opFirst : Bool} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armSelectExt? op n pc ra rb opFirst rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

theorem armSelectInc_noLab {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {incFirst : Bool} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armSelectInc? n pc ra rb incFirst rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  armSelectExt_noLab h l

theorem armSelectInv_noLab {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {invFirst : Bool} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armSelectInv? n pc ra rb invFirst rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  armSelectExt_noLab h l

theorem armCinc_noLab {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {rx : Reg} {incFirst : Bool} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armCinc? n pc rx incFirst rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  armSelectExt_noLab h l

theorem armCinv_noLab {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {rx : Reg} {invFirst : Bool} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armCinv? n pc rx invFirst rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  armSelectExt_noLab h l

private theorem armSelectExt_wp [Host] {op : ArmCondSelExtOp} {n : Nat}
    (pc : PArg Reg Empty ArmCond .bool) (ra rb : Reg) (opFirst : Bool) (rd : Reg)
    {vc : Bool} {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSelectExtIns op n pc ra rb opFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hra : GprHolds (armMach.getGpr s ra) (.bits n) va)
    (hrb : GprHolds (armMach.getGpr s rb) (.bits n) vb) :
    let res : BitVec n :=
      if vc then (if opFirst then op.eval vb else va)
      else (if opFirst then va else op.eval vb)
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' rd) n res ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (rd :: armScratch) [] clob) (fun _ _ => False) s := by
  dsimp only [armSelectExtIns] at hc
  split at hc
  · simp at hc
  · rename_i hn
    replace hn := not_not_eq_true hn
    simp only [armSelectExtWidthOk, List.contains_eq_mem, decide_eq_true_eq] at hn
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases ra with
    | SP => simp [armRegX?] at hc
    | reg x =>
      cases rb with
      | SP => simp [armRegX?] at hc
      | reg y =>
        cases rd with
        | SP => simp [armRegX?] at hc
        | reg d =>
          simp only [armRegX?] at hc
          have hx : (s.regs.getXReg x).toBitVec.setWidth n = va := by
            simpa [GprHolds, armMach, get_reg] using hra.2
          have hy : (s.regs.getXReg y).toBitVec.setWidth n = vb := by
            simpa [GprHolds, armMach, get_reg] using hrb.2
          have h1w : (1#(armWidthOf n).bits).setWidth n = 1#n := by
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide
          have hyEvalW : (match op with
              | .inc => (s.regs.getXReg y).toBitVec.setWidth (armWidthOf n).bits +
                  1#(armWidthOf n).bits
              | .inv => ~~~((s.regs.getXReg y).toBitVec.setWidth (armWidthOf n).bits)).setWidth n =
              op.eval vb := by
            cases op
            · rw [BitVec.setWidth_add _ _ hnw, BitVec.setWidth_setWidth_of_le _ hnw, hy, h1w]; rfl
            · rw [BitVec.setWidth_not hnw, BitVec.setWidth_setWidth_of_le _ hnw, hy]; rfl
          have hyEval32 : ∀ (hn32 : n = 32),
              (match op with
              | .inc => (s.regs.getXReg y).toBitVec.setWidth 32 + 1#32
              | .inv => ~~~((s.regs.getXReg y).toBitVec.setWidth 32)) =
              (hn32 ▸ op.eval vb) := by
            intro hn32; subst hn32; cases op <;> simp [ArmCondSelExtOp.eval, hy]
          cases pc with
          | vec v => exact v.elim
          | imm b =>
            simp only [Machine.PArgHolds] at hpc; subst hpc
            dsimp only at hc
            by_cases hct : (if b then opFirst else !opFirst) = true
            · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              have hres : (if b then (if opFirst then op.eval vb else va)
                  else (if opFirst then va else op.eval vb)) = op.eval vb := by
                cases b <;> cases opFirst <;> simp_all
              rw [hres]
              refine armWrDst_of_eq hn64 d (armSelectExtConstTrue_wp op (armWidthOf n) d y s) ?_ ?_
              · cases op <;> rw [BitVec.setWidth_setWidth_of_le _ hn64]
                · simpa using hyEvalW
                · simpa using hyEvalW
              · intro hn32; subst hn32
                cases op <;> simp [armWidthOf, ArmCondSelExtOp.eval, hy]
            · simp only [hct, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              have hres : (if b then (if opFirst then op.eval vb else va)
                  else (if opFirst then va else op.eval vb)) = va := by
                cases b <;> cases opFirst <;> simp_all
              rw [hres]
              exact armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d x s)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
                  hx])
                (fun hn32 => by subst hn32; simp [armWidthOf, hx])
          | flag cond =>
            dsimp only at hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            simp only [Machine.PArgHolds] at hpc
            have hcnd : (if opFirst then armNegCond cond else cond).interp s.status =
                if opFirst then !vc else vc := by
              cases opFirst <;> simp [armNegCond_interp, hpc]
            refine armWrDst_of_eq hn64 d
              (armSelectExtInstr_wp op (armWidthOf n) d x y
                (if opFirst then armNegCond cond else cond) s) ?_ ?_
            · rw [BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
              cases opFirst <;> cases vc <;>
                simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
              · exact hyEvalW
              · rw [BitVec.setWidth_setWidth_of_le _ hnw, hx]
              · rw [BitVec.setWidth_setWidth_of_le _ hnw, hx]
              · exact hyEvalW
            · intro hn32; subst hn32
              rw [show armWidthOf 32 = .W32 from rfl, hcnd]
              cases opFirst <;> cases vc <;>
                simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
              · exact congrArg (BitVec.setWidth 64) (hyEval32 rfl)
              · simp [RegWidth.bits, hx]
              · simp [RegWidth.bits, hx]
              · exact congrArg (BitVec.setWidth 64) (hyEval32 rfl)
          | gpr rc => cases rc with
            | SP => simp at hc
            | reg rc =>
              dsimp only at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl⟩
              have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vc.toNat := by
                simpa [Machine.PArgHolds, GprHolds, get_reg] using hpc
              let st1 := StatusFlags.from_result
                ((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32) { c := false, v := false }
              rw [emitClean_cons]
              refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = { s with status := st1 })
                fun {_} p next jmp Q hk => by
                  simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_one, RegWidth.bits,
                    MemWidth.bits]
                  exact hk _ rfl) ?_
              rintro s₁ rfl
              simp only [emitClean_cons, emitClean_nil]
              have hne1 : ArmCond.ne.interp st1 = vc := ne_of_tstBit0 hrc
              have hcnd : (if opFirst then armNegCond .ne else .ne).interp st1 =
                  if opFirst then !vc else vc := by
                cases opFirst <;> simp [armNegCond_interp, hne1]
              refine armWp_mono (armSelectExtInstr_wp op (armWidthOf n) d x y
                  (if opFirst then armNegCond .ne else .ne) { s with status := st1 }) ?_
              rintro s₂ rfl
              refine ⟨⟨⟨hn64, ?_⟩, ?_⟩, rfl, armFrame_nzcv fun r hr => ?_⟩
              · simp only [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
                cases opFirst <;> cases vc <;>
                  simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
                · exact hyEvalW
                · rw [BitVec.setWidth_setWidth_of_le _ hnw, hx]
                · rw [BitVec.setWidth_setWidth_of_le _ hnw, hx]
                · exact hyEvalW
              · intro hn32; subst hn32
                rw [show armWidthOf 32 = .W32 from rfl, get_wr_same, hcnd]
                cases opFirst <;> cases vc <;>
                  simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
                · exact congrArg (BitVec.setWidth 64) (hyEval32 rfl)
                · simp [RegWidth.bits, hx]
                · simp [RegWidth.bits, hx]
                · exact congrArg (BitVec.setWidth 64) (hyEval32 rfl)
              · have hne : r ≠ .reg d := fun e => hr (e ▸ List.mem_cons_self)
                exact get_wr_of_ne { s with status := st1 } d _ r hne

/-- Full `FallsTo` specification for `armSelectExt?` (`CINC`/`CINV`/`CSINC`/`CSINV`),
matching `GprTargetHooksExt.selectNeg_spec` in `Target.lean`. -/
theorem armSelectExt_spec {h : Host} {k : Nat} {op : ArmCondSelExtOp}
    {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {opFirst : Bool} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vc : Bool} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armSelectExt? op n pc ra rb opFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hra : GprHolds (armMach.getGpr s ra) (.bits n) va)
    (hrb : GprHolds (armMach.getGpr s rb) (.bits n) vb) :
    let res : BitVec n :=
      if vc then (if opFirst then op.eval vb else va)
      else (if opFirst then va else op.eval vb)
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits n) res ∧
        (n = 32 → armZeroUpper32SelectExt = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hc, rfl⟩ := emitCleanPair_eq_some.mp hc_in
  exact armFallsTo_of_wp (armWp_mono (armSelectExt_wp pc ra rb opFirst rd hc hpc hra hrb)
    fun _ ⟨⟨hg, hz⟩, hdm, hfr⟩ => ⟨⟨hg, fun hn32 _ => hz hn32, hdm⟩, hfr⟩)

/-- `FallsTo` specification for `armSelectInc?` (`CSINC`). -/
theorem armSelectInc_spec {h : Host} {k : Nat}
    {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {incFirst : Bool} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vc : Bool} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armSelectInc? n pc ra rb incFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hra : GprHolds (armMach.getGpr s ra) (.bits n) va)
    (hrb : GprHolds (armMach.getGpr s rb) (.bits n) vb) :
    let res : BitVec n :=
      if vc then (if incFirst then vb + 1#n else va)
      else (if incFirst then va else vb + 1#n)
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits n) res ∧
        (n = 32 → armZeroUpper32SelectExt = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armSelectExt_spec hc_in hpc hra hrb

/-- `FallsTo` specification for `armSelectInv?` (`CSINV`). -/
theorem armSelectInv_spec {h : Host} {k : Nat}
    {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {invFirst : Bool} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vc : Bool} {va vb : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armSelectInv? n pc ra rb invFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hra : GprHolds (armMach.getGpr s ra) (.bits n) va)
    (hrb : GprHolds (armMach.getGpr s rb) (.bits n) vb) :
    let res : BitVec n :=
      if vc then (if invFirst then ~~~vb else va)
      else (if invFirst then va else ~~~vb)
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits n) res ∧
        (n = 32 → armZeroUpper32SelectExt = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armSelectExt_spec hc_in hpc hra hrb

/-- `FallsTo` specification for `armCinc?` (`CINC`, `ra = rb = rx`). -/
theorem armCinc_spec {h : Host} {k : Nat}
    {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {rx : Reg} {incFirst : Bool} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vc : Bool} {vx : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armCinc? n pc rx incFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hrx : GprHolds (armMach.getGpr s rx) (.bits n) vx) :
    let res : BitVec n :=
      if vc then (if incFirst then vx + 1#n else vx)
      else (if incFirst then vx else vx + 1#n)
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits n) res ∧
        (n = 32 → armZeroUpper32SelectExt = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armSelectExt_spec hc_in hpc hrx hrx

/-- `FallsTo` specification for `armCinv?` (`CINV`, `ra = rb = rx`). -/
theorem armCinv_spec {h : Host} {k : Nat}
    {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {rx : Reg} {invFirst : Bool} {rd : Reg}
    {c : List Directive} {clob : FlagMask} {vc : Bool} {vx : BitVec n} {s : MachineData}
    {post : MachineState → Prop}
    (hc_in : armCinv? n pc rx invFirst rd = some (c, clob))
    (hpc : armMach.PArgHolds s .bool pc vc)
    (hrx : GprHolds (armMach.getGpr s rx) (.bits n) vx) :
    let res : BitVec n :=
      if vc then (if invFirst then ~~~vx else vx)
      else (if invFirst then vx else ~~~vx)
    armMach.FallsTo armCondReads h k c (rd :: armScratch) [] clob s
      (fun s' => GprHolds (armMach.getGpr s' rd) (.bits n) res ∧
        (n = 32 → armZeroUpper32SelectExt = true → armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s) post :=
  armSelectExt_spec hc_in hpc hrx hrx

end SelectExt

/-! ## 2. Inverted-Operand Bitwise Ops (`BIC`, `ORN`, `EON`) Correctness -/

section InvBitwise

theorem armShiftedInvBitwise?_clob_none {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, clob)) :
    clob = maskNone := by
  unfold armShiftedInvBitwise? at h
  rcases emitCleanPair_eq_some.mp h with ⟨_, _, _⟩
  rename_i raw hraw _
  simp only [Option.map_eq_some_iff] at hraw
  rcases hraw with ⟨_, _, hpair⟩
  cases hpair
  rfl

theorem armShiftedInvBitwise_noLab {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

theorem armInvBitwise_noLab {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb rd : Reg} {dirs : List Directive} {clob : FlagMask}
    (h : armInvBitwise? w c ra rb rd = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  armShiftedInvBitwise_noLab h l

theorem armShiftedInvBitwise?_eq_some {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, clob)) :
    ∃ rw op d a b,
      k < w ∧
      armShiftWidth? w = some rw ∧
      armInvBitwiseOfOpCode? c = some op ∧
      rd = .reg d ∧ ra = .reg a ∧ rb = .reg b ∧
      dirs = [armInvBitwiseDirI op rw d a b sh k] ∧
      clob = maskNone := by
  unfold armShiftedInvBitwise? armShiftedInvBitwiseIns at h
  rcases emitCleanPair_eq_some.mp h with ⟨raw, hraw, rfl⟩
  simp only [Option.map_eq_some_iff] at hraw
  rcases hraw with ⟨insList, hinsList, hpair⟩
  cases hpair
  split at hinsList
  · contradiction
  · rename_i hlt
    have hk : k < w := by simpa [Nat.blt_eq] using hlt
    cases hw : armShiftWidth? w with
    | none => simp [hw] at hinsList
    | some rw =>
      cases hop : armInvBitwiseOfOpCode? c with
      | none => simp [hw, hop] at hinsList
      | some op =>
        cases rd with
        | SP => simp [hw, hop, armRegX?] at hinsList
        | reg d =>
          cases ra with
          | SP => simp [hw, hop, armRegX?] at hinsList
          | reg a =>
            cases rb with
            | SP => simp [hw, hop, armRegX?] at hinsList
            | reg b =>
              simp [hw, hop, armRegX?] at hinsList
              subst hinsList
              exact ⟨rw, op, d, a, b, hk, rfl, rfl, rfl, rfl, rfl,
                by simp [emitClean_cons, emitClean_nil, armInvBitwiseDirI], rfl⟩

private theorem armInvBitwiseDir_wp [Host] (op : ArmInvBitwiseOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits) (s : MachineData) :
    _root_.Program.wp [armInvBitwiseDirI op rw rd ra rb sh k]
      (fun s' =>
        let va := (s.regs.getXReg ra).toBitVec.setWidth rw.bits
        let vb := sh.eval ((s.regs.getXReg rb).toBitVec.setWidth rw.bits) k
        s' = wr s rd ((op.eval va vb).setWidth 64))
      (fun _ _ => False) s := by
  have hk64 : k < 2 ^ 63 := Nat.lt_trans hk (by cases rw <;> decide)
  have hmod : ((k : Int).bmod Int64.size).toNat = k := by
    have hs : Int64.size = 2 ^ 64 := by decide
    unfold Int.bmod; rw [hs]; dsimp; split <;> omega
  cases rw <;> cases op <;> cases sh <;>
    (dsimp only [armInvBitwiseDirI, armInvBitwiseInstrI, ArmShiftOp.eval, ArmInvBitwiseOp.eval]
     apply armDirFallsTo_wp
     simp [armDirFallsTo, armShiftRegExpr, ArmShiftOp.toKraken, t_step_simp, hmod, wr])

theorem armInvBitwiseOfOpCode_wp_of {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmInvBitwiseOp}
    (hc : armInvBitwiseOfOpCode? c = some op)
    {va vb : BitVec w} {post : BitVec w → Prop}
    (hp : post (op.eval va vb)) :
    c.wp (va, ~~~vb, ()) (fun (res, ()) => post res) := by
  cases c with
  | and _ =>
    dsimp only [armInvBitwiseOfOpCode?] at hc; cases hc
    dsimp only [OpCode.wp, lift2, ArmInvBitwiseOp.eval]; exact hp
  | or  _ =>
    dsimp only [armInvBitwiseOfOpCode?] at hc; cases hc
    dsimp only [OpCode.wp, lift2, ArmInvBitwiseOp.eval]; exact hp
  | xor _ =>
    dsimp only [armInvBitwiseOfOpCode?] at hc; cases hc
    dsimp only [OpCode.wp, lift2, ArmInvBitwiseOp.eval]; exact hp
  | _ => dsimp only [armInvBitwiseOfOpCode?] at hc; cases hc

theorem armShiftedInvBitwise_wp [Host] {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmInvBitwiseOp}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, clob))
    (hop : armInvBitwiseOfOpCode? c = some op)
    {s : MachineData} {va vb : BitVec w}
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    _root_.Program.wp dirs
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' rd) w (op.eval va (sh.eval vb k)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      (fun _ _ => False) s := by
  rcases armShiftedInvBitwise?_eq_some hins with
    ⟨rw, op', d, a, b, hk, hw, hop', hrd, hra, hrb, hdirs, hclob⟩
  rw [hop] at hop'
  injection hop' with hopEq
  subst hopEq hrd hra hrb hdirs hclob
  have hbits : w = rw.bits := by
    rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hbits
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have hva : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := by
    simpa [armMach, get_reg, GprHolds] using ha.2
  have hvb : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := by
    simpa [armMach, get_reg, GprHolds] using hb.2
  have hdir := armInvBitwiseDir_wp op rw d a b sh k hk s
  simp only [hva, hvb] at hdir
  exact armWrDst_of_eq hw64 d hdir
    (setWidth_setWidth64_eq hw64 (op.eval va (sh.eval vb k)))
    (fun _ => rfl)

/-- Exact-register `FallsTo` specification for `armShiftedInvBitwise?` (`BIC_s`/`ORN_s`/`EON_s`)
with `OpCode.wp (va, ~~~(sh.eval vb k), ())`. -/
theorem armShiftedInvBitwise_spec (h : Host) {steps : Nat} {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, ~~~(sh.eval vb k), ()) (fun (res, ()) =>
          GprHolds (armMach.getGpr s' rd) (.bits w) res) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      post := by
  rcases armShiftedInvBitwise?_eq_some hins with
    ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  have hwp := @armShiftedInvBitwise_wp h w c op ra rb sh k rd dirs clob hins hop s va vb ha hb
  apply armFallsTo_of_wp
  refine armWp_mono hwp ?_
  intro s' ⟨hhold, hmem, hfr⟩
  exact ⟨⟨armInvBitwiseOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res) hhold.holds,
    hmem, hfr⟩, hfr⟩

/-- Zero-extending `FallsTo` specification for 32-bit `armShiftedInvBitwise?`. -/
theorem armShiftedInvBitwise_zero32 (h : Host) {steps : Nat}
    (c : OpCode [.bits 32, .bits 32] [.bits 32])
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (rd : Reg)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedInvBitwise? 32 c ra rb sh k rd = some (dirs, clob))
    (s : MachineData) (va vb : BitVec 32)
    (ha : GprHolds (armMach.getGpr s ra) (.bits 32) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits 32) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, ~~~(sh.eval vb k), ()) (fun (res, ()) =>
          armMach.getGpr s' rd = res.setWidth 64) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (rd :: armScratch) [] clob)
      post := by
  rcases armShiftedInvBitwise?_eq_some hins with
    ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  have hwp := @armShiftedInvBitwise_wp h 32 c op ra rb sh k rd dirs clob hins hop s va vb ha hb
  apply armFallsTo_of_wp
  refine armWp_mono hwp ?_
  intro s' ⟨hhold, hmem, hfr⟩
  exact ⟨⟨armInvBitwiseOfOpCode_wp_of hop
    (post := fun res => armMach.getGpr s' rd = res.setWidth 64) hhold.zero32,
    hmem, hfr⟩, hfr⟩

/-- Unshifted `FallsTo` specification for `armInvBitwise?` (`BIC`/`ORN`/`EON`). -/
theorem armInvBitwise_spec (h : Host) {steps : Nat} {w : Nat}
    (c : OpCode [.bits w, .bits w] [.bits w])
    (ra rb rd : Reg) (dirs : List Directive) (clob : FlagMask)
    (hins : armInvBitwise? w c ra rb rd = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    armMach.FallsTo armCondReads h steps dirs (rd :: armScratch) [] clob s
      (fun s' =>
        c.wp (va, ~~~vb, ()) (fun (res, ()) =>
          GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
          (w = 32 → armZeroUpper32InvBitwise = true → armMach.getGpr s' rd = res.setWidth 64)) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  rcases armShiftedInvBitwise?_eq_some hins with
    ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  have hwp := @armShiftedInvBitwise_wp h w c op ra rb .lsl 0 rd dirs clob hins hop s va vb ha hb
  apply armFallsTo_of_wp
  refine armWp_mono hwp ?_
  intro s' ⟨hhold, hmem, hfr⟩
  refine ⟨⟨armInvBitwiseOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
      (w = 32 → armZeroUpper32InvBitwise = true → armMach.getGpr s' rd = res.setWidth 64))
    ⟨by
      dsimp only [ArmShiftOp.eval] at hhold; rw [BitVec.shiftLeft_zero] at hhold; exact hhold.holds,
      fun h32 _ => by
        subst h32
        dsimp only [ArmShiftOp.eval] at hhold
        rw [BitVec.shiftLeft_zero] at hhold
        exact hhold.zero32⟩, hmem⟩, hfr⟩

end InvBitwise

/-! ## 3. Shifted `TST` (`ANDS_s`) & Shifted / Negated `CMN` (`ADDS_s` / `ADDS_e`) Correctness -/

section ShiftedTestCmn

private theorem flagCmpOk_from_result_zero {s : MachineData} {w : Nat}
    {x : BitVec w} (hzero : s.status.z = (x == 0#w)) :
    FlagCmpOk armMach armGpr s x 0#w true := by
  intro co cnd _ hco
  have hco_eq : cnd = armCmpCond co := Option.some.inj hco.symm
  subst hco_eq
  cases co <;> simp_all [armCmpCond, ArmCond.interp, ArmCond.toKraken,
    CondCode.interp, CmpOp.evalBits] <;>
    (by_cases hx : x = 0#w <;> simp [hx])

private theorem armShiftedTestInstr_wp [Host] (rw : RegWidth) (baseR shiftR : XReg)
    (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits) (s : MachineData) :
    _root_.Program.wp (emitClean [armShiftedTestInstrI rw baseR shiftR sh k])
      (fun sx =>
        let va := (s.regs.getXReg baseR).toBitVec.setWidth rw.bits
        let vb := sh.eval ((s.regs.getXReg shiftR).toBitVec.setWidth rw.bits) k
        sx.status = StatusFlags.from_result (va &&& vb) { c := false, v := false } ∧
        sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hk64 : k < 2 ^ 63 := Nat.lt_trans hk (by cases rw <;> decide)
  have hamt : (Int64.ofNat k).toInt.toNat = k := by
    rw [Int64.toInt_ofNat_of_lt hk64, Int.toNat_natCast]
  rw [emitClean_cons, emitClean_nil]
  cases rw <;> cases sh <;>
    exact armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      simp only [armShiftedTestInstrI, armIselInsI, t_step_simp, Reg64s.setRegOrZr_xzr,
        armShiftRegExpr, ArmShiftOp.toKraken, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq, hamt]
      exact hk' _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
      (fun _ ⟨_, hst, hdm, hfr⟩ => ⟨hst, hdm, hfr⟩)

theorem armShiftedTest_noLab {neg : Bool} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedTest? neg w ra rb sh k lhsShift dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

private theorem armShiftedTestFinish_wp [Host] {tstIns : Instr} {neg : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {c : List Instr} {clob : FlagMask}
    {w : Nat} (hw : w = 32 ∨ w = 64) {x : BitVec w} {s : MachineData}
    (htst : _root_.Program.wp (emitClean [tstIns]) (fun sx =>
      sx.status = StatusFlags.from_result x { c := false, v := false } ∧ sx.dmem = s.dmem ∧
      armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s)
    (hfin : armCmpFinish tstIns (if neg then .ne else .eq) dst = some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      let res : Bool := (if neg then CmpOp.ne else CmpOp.eq).evalBits x 0#w
      armMach.PDstHolds s' .bool dst res ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
      (∀ {cnd}, armShiftedTestCondOut neg w dst = some cnd → armMach.evalCond s' cnd = res) ∧
      FlagCmpOk armMach armGpr s' x 0#w true ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  have hcond_eq : ∀ {sx : MachineData},
      sx.status = StatusFlags.from_result x { c := false, v := false } →
      (if neg then ArmCond.ne else ArmCond.eq).interp sx.status =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits x 0#w := by
    intro sx hst
    rw [hst]
    cases neg <;> simp [ArmCond.interp, ArmCond.toKraken, CondCode.interp,
      StatusFlags.from_result, CmpOp.evalBits] <;>
      (by_cases hx : x = 0#w <;> simp [hx])
  have hfc : ∀ {sx : MachineData},
      sx.status = StatusFlags.from_result x { c := false, v := false } →
      FlagCmpOk armMach armGpr sx x 0#w true := by
    intro sx hst
    exact flagCmpOk_from_result_zero (by simp [hst, StatusFlags.from_result])
  have hw_bool : (w == 32 || w == 64) = true := by rcases hw with rfl | rfl <;> rfl
  have hnw : (!(w == 32 || w == 64)) = false := by simp [hw_bool]
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfin ⊢
    cases dst with
    | vec v => exact v.elim
    | flag cf =>
      dsimp only [armCmpFinish] at hfin; split at hfin
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        rcases Option.some.inj hfin with ⟨rfl, rfl⟩
        refine armWp_mono htst ?_; rintro sx ⟨hst, hdm, hfr⟩
        refine ⟨by simpa [Machine.PDstHolds, Machine.evalCond] using hcond_eq hst,
          (fun _ h => nomatch h), ?_, hfc hst, hdm, hfr⟩
        intro cnd hcnd
        dsimp only [armShiftedTestCondOut] at hcnd
        simp only [hnw, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hcnd
        cases hcnd; exact hcond_eq hst
      · cases hfin
    | gpr r => cases r with
      | SP => cases hfin
      | reg d =>
        rcases Option.some.inj hfin with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_cons, emitClean_nil]
        refine armWp_cons (by simpa [emitClean_cons, emitClean_nil] using htst) ?_
        rintro sx ⟨hst, hdm, hfr⟩
        refine armWp_mono (armCset64_wp d .eq sx) ?_; rintro sy rfl
        have hres_sx : ArmCond.eq.interp sx.status = CmpOp.eq.evalBits x 0#w := hcond_eq hst
        have habi : AbiGprHolds (armMach.getGpr (wr sx d
            (BitVec.ofNat 64 (ArmCond.eq.interp sx.status).toNat)) (.reg d)) .bool
            (CmpOp.eq.evalBits x 0#w) := by
          simp only [AbiGprHolds, get_wr_same, hres_sx]
        refine ⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), ?_,
          flagCmpOk_from_result_zero (by simp [hst]), hdm,
          armFrame_nzcv fun r hr => ?_⟩
        · intro cnd hcnd
          dsimp only [armShiftedTestCondOut] at hcnd
          simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hcnd
          cases hcnd; exact hres_sx
        · have hne : r ≠ .reg d ∧ r ∉ armScratch :=
            ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
          rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2
  · simp only [↓reduceIte] at hfin ⊢
    cases dst with
    | vec v => exact v.elim
    | flag cf =>
      dsimp only [armCmpFinish] at hfin; split at hfin
      · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
        rcases Option.some.inj hfin with ⟨rfl, rfl⟩
        refine armWp_mono htst ?_; rintro sx ⟨hst, hdm, hfr⟩
        refine ⟨by simpa [Machine.PDstHolds, Machine.evalCond] using hcond_eq hst,
          (fun _ h => nomatch h), ?_, hfc hst, hdm, hfr⟩
        intro cnd hcnd
        dsimp only [armShiftedTestCondOut] at hcnd
        simp only [hnw, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hcnd
        cases hcnd; exact hcond_eq hst
      · cases hfin
    | gpr r => cases r with
      | SP => cases hfin
      | reg d =>
        rcases Option.some.inj hfin with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_cons, emitClean_nil]
        refine armWp_cons (by simpa [emitClean_cons, emitClean_nil] using htst) ?_
        rintro sx ⟨hst, hdm, hfr⟩
        refine armWp_mono (armCset64_wp d .ne sx) ?_; rintro sy rfl
        have hres_sx : ArmCond.ne.interp sx.status = CmpOp.ne.evalBits x 0#w := hcond_eq hst
        have habi : AbiGprHolds (armMach.getGpr (wr sx d
            (BitVec.ofNat 64 (ArmCond.ne.interp sx.status).toNat)) (.reg d)) .bool
            (CmpOp.ne.evalBits x 0#w) := by
          simp only [AbiGprHolds, get_wr_same, hres_sx]
        refine ⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), ?_,
          flagCmpOk_from_result_zero (by simp [hst]), hdm,
          armFrame_nzcv fun r hr => ?_⟩
        · intro cnd hcnd
          dsimp only [armShiftedTestCondOut] at hcnd
          simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hcnd
          cases hcnd; exact hres_sx
        · have hne : r ≠ .reg d ∧ r ∉ armScratch :=
            ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
          rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2

theorem armShiftedTest_wp [Host] {neg : Bool} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (hins : armShiftedTest? neg w ra rb sh k lhsShift dst = some (dirs, clob))
    {s : MachineData} {va vb : BitVec w}
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb) :
    let lhs := if lhsShift then sh.eval va k else va
    let rhs := if lhsShift then vb else sh.eval vb k
    let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (lhs &&& rhs) 0#w
    _root_.Program.wp dirs
      (fun s' =>
        armMach.PDstHolds s' .bool dst res ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        (∀ {cnd}, armShiftedTestCondOut neg w dst = some cnd → armMach.evalCond s' cnd = res) ∧
        FlagCmpOk armMach armGpr s' (lhs &&& rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armShiftedTestIns] at hci
  split at hci
  · cases hci
  · rename_i hklt
    have hk : k < w := by simpa [Nat.blt_eq] using hklt
    cases hw : armShiftWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ra with
        | SP => simp [hw, armRegX?] at hci
        | reg a =>
          cases rb with
          | SP => simp [hw, armRegX?] at hci
          | reg b =>
            simp only [hw, armRegX?] at hci
            have ha' : (s.regs.getXReg a).toBitVec.setWidth 32 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth 32 = vb := by
              simpa [armMach, get_reg, GprHolds] using hb.2
            cases lhsShift
            · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
              have hwp := armShiftedTestFinish_wp (Or.inl rfl)
                (armShiftedTestInstr_wp .W32 a b sh k hk s) hci
              rw [ha', hb'] at hwp; exact hwp
            · dsimp only [↓reduceIte] at hci ⊢
              have hwp := armShiftedTestFinish_wp (Or.inl rfl)
                (armShiftedTestInstr_wp .W32 b a sh k hk s) hci
              rw [hb', ha', BitVec.and_comm] at hwp; exact hwp
      · cases ra with
        | SP => simp [hw, armRegX?] at hci
        | reg a =>
          cases rb with
          | SP => simp [hw, armRegX?] at hci
          | reg b =>
            simp only [hw, armRegX?] at hci
            have ha' : (s.regs.getXReg a).toBitVec.setWidth 64 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth 64 = vb := by
              simpa [armMach, get_reg, GprHolds] using hb.2
            cases lhsShift
            · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
              have hwp := armShiftedTestFinish_wp (Or.inr rfl)
                (armShiftedTestInstr_wp .W64 a b sh k hk s) hci
              rw [ha', hb'] at hwp; exact hwp
            · dsimp only [↓reduceIte] at hci ⊢
              have hwp := armShiftedTestFinish_wp (Or.inr rfl)
                (armShiftedTestInstr_wp .W64 b a sh k hk s) hci
              rw [hb', ha', BitVec.and_comm] at hwp; exact hwp

/-- `FallsTo` specification for shifted `TST` (`armShiftedTest?`). -/
theorem armShiftedTest_spec (h : Host) {steps : Nat} {neg : Bool} {w : Nat}
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (lhsShift : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedTest? neg w ra rb sh k lhsShift dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    let lhs := if lhsShift then sh.eval va k else va
    let rhs := if lhsShift then vb else sh.eval vb k
    let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (lhs &&& rhs) 0#w
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst res ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        (∀ {cnd}, armShiftedTestCondOut neg w dst = some cnd → armMach.evalCond s' cnd = res) ∧
        FlagCmpOk armMach armGpr s' (lhs &&& rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  refine armFallsTo_of_wp (armWp_mono (armShiftedTest_wp hins ha hb) ?_)
  rintro s' ⟨hpd, habi, hcc, hfc, hdm, hfr⟩
  exact ⟨⟨hpd, habi, hcc, hfc, hdm⟩, hfr⟩

/-! ### `CMN` (`ADDS_s` & `ADDS_e`) Lemmas & Specs -/

theorem armCmnZeroCond_adds {w : Nat} (hw : w = 32 ∨ w = 64) {o : CmpOp} {cond : ArmCond}
    (hc : armCmnZeroCond? o = some cond) (x y : BitVec w) :
    cond.interp (StatusFlags.adds (x + y) x y) = o.evalBits (x + y) 0#w := by
  have hpos : 0 < w := by rcases hw with rfl | rfl <;> decide
  have hmsb : ∀ z : BitVec w, z.msb = decide (z.toInt < 0) := fun z => by
    have hlt := z.isLt
    have hp : 2 ^ w = 2 * 2 ^ (w - 1) := by
      have : (w - 1) + 1 = w := by omega
      calc 2 ^ w = 2 ^ ((w - 1) + 1) := by rw [this]
        _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [BitVec.msb_eq_toNat, BitVec.toInt_eq_toNat_cond]
    split <;> rename_i h
    · rw [hp] at h; rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    · rw [hp] at h; rw [decide_eq_true (by omega), decide_eq_true (by omega)]
  have hzero_eq : ∀ z : BitVec w, (z == 0#w) = decide (z = 0#w) := fun z => by
    by_cases h : z = 0#w <;> simp [h]
  have hzero_ule : ∀ z : BitVec w, (z == 0#w) = z.ule 0#w := fun z => by
    simp only [BitVec.ule, BitVec.toNat_zero]
    by_cases h : z.toNat = 0
    · have hz : z = 0#w := BitVec.eq_of_toNat_eq (by simpa using h)
      simp [hz]
    · have hne : z ≠ 0#w := fun e => h (by simp [e])
      simp [beq_false_of_ne hne, show ¬(z.toNat ≤ 0) by omega]
  have hzero_ugt : ∀ z : BitVec w, (!(z == 0#w)) = (0#w).ult z := fun z => by
    simp only [BitVec.ult, BitVec.toNat_zero]
    by_cases h : z.toNat = 0
    · have hz : z = 0#w := BitVec.eq_of_toNat_eq (by simpa using h)
      simp [hz]
    · have hne : z ≠ 0#w := fun e => h (by simp [e])
      simp [beq_false_of_ne hne, show 0 < z.toNat by omega]
  cases o <;> dsimp only [armCmnZeroCond?] at hc <;> cases hc
  · simp [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits, hzero_eq]
  · simp [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits, hzero_eq]
  · simp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits]
    exact hzero_ule (x + y)
  · simp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits]
    exact hzero_ugt (x + y)
  · simp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits, BitVec.slt, BitVec.toInt_zero]
    exact hmsb (x + y)
  · simp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits, BitVec.sle, BitVec.toInt_zero]
    rw [hmsb (x + y)]
    by_cases h : (x + y).toInt < 0
    · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-- Exact equivalence between `StatusFlags.adds (x + k) x k` and
`StatusFlags.subs (x - (-k)) x (-k)` for all `k ≠ 0` and `k ≠ intMin w` (`w ≥ 32`). -/
theorem adds_eq_subs_neg_exact {w : Nat} (hw : 32 ≤ w) (x k : BitVec w)
    (hk0 : k ≠ 0#w) (hkmin : k ≠ BitVec.intMin w) :
    StatusFlags.adds (x + k) x k = StatusFlags.subs (x - (-k)) x (-k) := by
  have hxlt := x.isLt
  have hkpos : 0 < k.toNat := by
    rcases Nat.eq_zero_or_pos k.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hk0
    · exact h
  have hpoww : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have hw1 : (w - 1) + 1 = w := by omega
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by rw [hw1]
      _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hkneMin : k.toNat ≠ 2 ^ (w - 1) := by
    intro h
    apply hkmin
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_intMin]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hres : x + k = x - (-k) := by rw [BitVec.sub_neg]
  have hnknat : (-k).toNat = 2 ^ w - k.toNat := by
    rw [BitVec.toNat_neg]; exact Nat.mod_eq_of_lt (by omega)
  have hc : ((x + k).unsigned != x.unsigned + k.unsigned) =
      ((x - (-k)).unsigned == x.unsigned - (-k).unsigned) := by
    rw [← hres]; simp only [BitVec.unsigned, BitVec.toNat_add]
    by_cases hsum : x.toNat + k.toNat < 2 ^ w
    · have hm : (x.toNat + k.toNat) % 2 ^ w = x.toNat + k.toNat := Nat.mod_eq_of_lt hsum
      rw [hm, hnknat]
      have hb1 : (((x.toNat + k.toNat : Nat) : Int) != (x.toNat : Int) + (k.toNat : Int)) =
          false := by simp
      have hb2 : (((x.toNat + k.toNat : Nat) : Int) ==
          (x.toNat : Int) - ((2 ^ w - k.toNat : Nat) : Int)) = false :=
        beq_false_of_ne (by omega)
      exact hb1.trans hb2.symm
    · have hq : 2 ^ w ≤ x.toNat + k.toNat := by omega
      have hm : (x.toNat + k.toNat) % 2 ^ w = x.toNat + k.toNat - 2 ^ w := by
        rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega)]
      rw [hm, hnknat]
      have hb1 : (((x.toNat + k.toNat - 2 ^ w : Nat) : Int) !=
          (x.toNat : Int) + (k.toNat : Int)) = true := bne_iff_ne.mpr (by omega)
      have hb2 : (((x.toNat + k.toNat - 2 ^ w : Nat) : Int) ==
          (x.toNat : Int) - ((2 ^ w - k.toNat : Nat) : Int)) = true := beq_iff_eq.mpr (by omega)
      exact hb1.trans hb2.symm
  have hk_neg_signed : (-k).signed = -k.signed := by
    simp only [BitVec.signed, BitVec.toInt_eq_toNat_cond, hnknat]
    split <;> split <;> omega
  have hv : ((x + k).signed != x.signed + k.signed) =
      ((x - (-k)).signed != x.signed - (-k).signed) := by
    rw [← hres, hk_neg_signed, show x.signed - -k.signed = x.signed + k.signed by omega]
  simp only [StatusFlags.adds, StatusFlags.subs, StatusFlags.from_result]
  rw [hc, hv, hres]

private theorem armShiftedCmnInstr_wp [Host] (rw : RegWidth) (baseR shiftR : XReg)
    (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits) (s : MachineData) :
    _root_.Program.wp (emitClean [armShiftedCmnInstrI rw baseR shiftR sh k])
      (fun sx =>
        let va := (s.regs.getXReg baseR).toBitVec.setWidth rw.bits
        let vb := sh.eval ((s.regs.getXReg shiftR).toBitVec.setWidth rw.bits) k
        sx.status = StatusFlags.adds (va + vb) va vb ∧ sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hk64 : k < 2 ^ 63 := Nat.lt_trans hk (by cases rw <;> decide)
  have hamt : (Int64.ofNat k).toInt.toNat = k := by
    rw [Int64.toInt_ofNat_of_lt hk64, Int.toNat_natCast]
  rw [emitClean_cons, emitClean_nil]
  cases rw <;> cases sh <;>
    exact armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      simp only [armShiftedCmnInstrI, armIselInsI, t_step_simp, Reg64s.setRegOrZr_xzr,
        armShiftRegExpr, ArmShiftOp.toKraken, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq, hamt]
      exact hk' _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
      (fun _ ⟨_, hst, hdm, hfr⟩ => ⟨hst, hdm, hfr⟩)

private theorem armCmnFinishCond_wp [Host] {cmpIns : Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond .bool} {c : List Instr} {clob : FlagMask}
    {stExpect : StatusFlags} {res : Bool} {s : MachineData}
    (hcmp : _root_.Program.wp (emitClean [cmpIns]) (fun sx =>
      sx.status = stExpect ∧ sx.dmem = s.dmem ∧
      armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s)
    (hres : cond.interp stExpect = res)
    (hfin : armCmpFinish cmpIns cond dst = some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst res ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
      s'.status = stExpect ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (dst.gprs ++ armScratch) [] clob)
      (fun _ _ => False) s := by
  cases dst with
  | vec v => exact v.elim
  | flag cf =>
    dsimp only [armCmpFinish] at hfin; split at hfin
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      refine armWp_mono hcmp ?_; rintro sx ⟨hst, hdm, hfr⟩
      exact ⟨by simpa [Machine.PDstHolds, Machine.evalCond, hst] using hres,
        (fun _ h => nomatch h), hst, hdm, hfr⟩
    · cases hfin
  | gpr r => cases r with
    | SP => cases hfin
    | reg d =>
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_cons, emitClean_nil]
      refine armWp_cons (by simpa [emitClean_cons, emitClean_nil] using hcmp) ?_
      rintro sx ⟨hst, hdm, hfr⟩
      refine armWp_mono (armCset64_wp d cond sx) ?_; rintro sy rfl
      have hcc : cond.interp sx.status = res := by rw [hst]; exact hres
      have habi : AbiGprHolds (armMach.getGpr (wr sx d
          (BitVec.ofNat 64 (cond.interp sx.status).toNat)) (.reg d)) .bool res := by
        simp only [AbiGprHolds, get_wr_same, hcc]
      refine ⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), hst, hdm,
        armFrame_nzcv fun r hr => ?_⟩
      have hne : r ≠ .reg d ∧ r ∉ armScratch :=
        ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
      rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2

theorem armShiftedCmnZero_noLab {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedCmnZero? o w ra rb sh k lhsShift dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

/-- `FallsTo` specification for shifted `CMN` sum-against-zero `(lhs + rhs) <o> 0#w`. -/
theorem armShiftedCmnZero_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (lhsShift : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedCmnZero? o w ra rb sh k lhsShift dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    let lhs := if lhsShift then sh.eval va k else va
    let rhs := if lhsShift then vb else sh.eval vb k
    let res := o.evalBits (lhs + rhs) 0#w
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst res ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (lhs + rhs) 0#w true ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armShiftedCmnZeroIns] at hci
  split at hci
  · cases hci
  · rename_i hklt
    have hk : k < w := by simpa [Nat.blt_eq] using hklt
    cases hw : armShiftWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      cases hco : armCmnZeroCond? o with
      | none => simp [hw, hco] at hci
      | some cond =>
        rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases ra with
          | SP => simp [hw, hco, armRegX?] at hci
          | reg a =>
            cases rb with
            | SP => simp [hw, hco, armRegX?] at hci
            | reg b =>
              simp only [hw, hco, armRegX?] at hci
              have ha' : (s.regs.getXReg a).toBitVec.setWidth 32 = va := by
                simpa [armMach, get_reg, GprHolds] using ha.2
              have hb' : (s.regs.getXReg b).toBitVec.setWidth 32 = vb := by
                simpa [armMach, get_reg, GprHolds] using hb.2
              cases lhsShift
              · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
                have hcmp := armShiftedCmnInstr_wp .W32 a b sh k hk s
                rw [ha', hb'] at hcmp
                have hwp := armCmnFinishCond_wp hcmp
                  (armCmnZeroCond_adds (Or.inl rfl) hco va (sh.eval vb k)) hci
                refine armFallsTo_of_wp (armWp_mono hwp ?_)
                rintro s' ⟨hpd, habi, hst, hdm, hfr⟩
                refine ⟨⟨hpd, habi, flagCmpOk_from_result_zero ?_, hdm⟩, hfr⟩
                simp [hst, StatusFlags.adds, StatusFlags.from_result]
              · dsimp only [↓reduceIte] at hci ⊢
                have hcmp := armShiftedCmnInstr_wp .W32 b a sh k hk s
                rw [hb', ha'] at hcmp
                have hwp := armCmnFinishCond_wp hcmp
                  (armCmnZeroCond_adds (Or.inl rfl) hco vb (sh.eval va k)) hci
                rw [BitVec.add_comm vb (sh.eval va k)] at hwp
                refine armFallsTo_of_wp (armWp_mono hwp ?_)
                rintro s' ⟨hpd, habi, hst, hdm, hfr⟩
                refine ⟨⟨hpd, habi, flagCmpOk_from_result_zero ?_, hdm⟩, hfr⟩
                simp [hst, StatusFlags.adds, StatusFlags.from_result, BitVec.add_comm]
        · cases ra with
          | SP => simp [hw, hco, armRegX?] at hci
          | reg a =>
            cases rb with
            | SP => simp [hw, hco, armRegX?] at hci
            | reg b =>
              simp only [hw, hco, armRegX?] at hci
              have ha' : (s.regs.getXReg a).toBitVec.setWidth 64 = va := by
                simpa [armMach, get_reg, GprHolds] using ha.2
              have hb' : (s.regs.getXReg b).toBitVec.setWidth 64 = vb := by
                simpa [armMach, get_reg, GprHolds] using hb.2
              cases lhsShift
              · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
                have hcmp := armShiftedCmnInstr_wp .W64 a b sh k hk s
                rw [ha', hb'] at hcmp
                have hwp := armCmnFinishCond_wp hcmp
                  (armCmnZeroCond_adds (Or.inr rfl) hco va (sh.eval vb k)) hci
                refine armFallsTo_of_wp (armWp_mono hwp ?_)
                rintro s' ⟨hpd, habi, hst, hdm, hfr⟩
                refine ⟨⟨hpd, habi, flagCmpOk_from_result_zero ?_, hdm⟩, hfr⟩
                simp [hst, StatusFlags.adds, StatusFlags.from_result]
              · dsimp only [↓reduceIte] at hci ⊢
                have hcmp := armShiftedCmnInstr_wp .W64 b a sh k hk s
                rw [hb', ha'] at hcmp
                have hwp := armCmnFinishCond_wp hcmp
                  (armCmnZeroCond_adds (Or.inr rfl) hco vb (sh.eval va k)) hci
                rw [BitVec.add_comm vb (sh.eval va k)] at hwp
                refine armFallsTo_of_wp (armWp_mono hwp ?_)
                rintro s' ⟨hpd, habi, hst, hdm, hfr⟩
                refine ⟨⟨hpd, habi, flagCmpOk_from_result_zero ?_, hdm⟩, hfr⟩
                simp [hst, StatusFlags.adds, StatusFlags.from_result, BitVec.add_comm]

theorem armShiftedCmnNeg_noLab {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShiftNeg : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedCmnNeg? o w ra rb sh k lhsShiftNeg dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

private theorem eqNe_adds_eq_cmp {w : Nat} {o : CmpOp} (ho : o = .eq ∨ o = .ne) (x y : BitVec w) :
    (armCmpCond o).interp (StatusFlags.adds (x + y) x y) = o.evalBits x (-y) := by
  have hneg : (-y) + y = 0#w := by
    rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
  have heq : (x + y == 0#w) = (x == -y) := by
    by_cases h : x + y = 0#w
    · have h1 : x = -y := by
        calc x = x + y - y := by rw [BitVec.add_sub_cancel]
          _ = 0#w - y := by rw [h]
          _ = -y := by rw [← BitVec.zero_sub]
      simp [h1, hneg]
    · have h1 : x ≠ -y := fun e => h (by rw [e, hneg])
      simp [beq_false_of_ne h, beq_false_of_ne h1]
  rcases ho with rfl | rfl <;>
    (simp only [armCmpCond, ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits]
     rw [show (x + y == BitVec.zero w) = (x == -y) from heq]
     by_cases hx : x = -y <;> simp [hx])

/-- Unconditional `FallsTo` specification for `armShiftedCmnNeg?` on `.eq` / `.ne`
(`ra ==/!= -(rb <sh> #k)` or `-(ra <sh> #k) ==/!= rb`, valid for ALL operands including `0`
and `intMin`). -/
theorem armShiftedCmnNeg_eqNe_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ho : o = .eq ∨ o = .ne)
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (lhsShiftNeg : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedCmnNeg? o w ra rb sh k lhsShiftNeg dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    let lhs := if lhsShiftNeg then -(sh.eval va k) else va
    let rhs := if lhsShiftNeg then vb else -(sh.eval vb k)
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs)) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armShiftedCmnNegIns] at hci
  split at hci
  · cases hci
  · rename_i hklt
    have hk : k < w := by simpa [Nat.blt_eq] using hklt
    cases hw : armShiftWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      have hoSwap : o.swap = .eq ∨ o.swap = .ne := by
        rcases ho with rfl | rfl <;> simp [CmpOp.swap]
      rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ra with
        | SP => simp [hw, armRegX?] at hci
        | reg a =>
          cases rb with
          | SP => simp [hw, armRegX?] at hci
          | reg b =>
            simp only [hw, armRegX?] at hci
            have ha' : (s.regs.getXReg a).toBitVec.setWidth 32 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth 32 = vb := by
              simpa [armMach, get_reg, GprHolds] using hb.2
            cases lhsShiftNeg
            · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
              have hcmp := armShiftedCmnInstr_wp .W32 a b sh k hk s
              rw [ha', hb'] at hcmp
              have hwp := armCmnFinishCond_wp hcmp (eqNe_adds_eq_cmp ho va (sh.eval vb k)) hci
              exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
                ⟨⟨h1, h2, hdm⟩, hfr⟩)
            · simp only [↓reduceIte] at hci ⊢
              have hcmp := armShiftedCmnInstr_wp .W32 b a sh k hk s
              rw [hb', ha'] at hcmp
              have hwp := armCmnFinishCond_wp hcmp
                (by rw [eqNe_adds_eq_cmp hoSwap vb (sh.eval va k), CmpOp.swap_evalBits])
                hci
              exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
                ⟨⟨h1, h2, hdm⟩, hfr⟩)
      · cases ra with
        | SP => simp [hw, armRegX?] at hci
        | reg a =>
          cases rb with
          | SP => simp [hw, armRegX?] at hci
          | reg b =>
            simp only [hw, armRegX?] at hci
            have ha' : (s.regs.getXReg a).toBitVec.setWidth 64 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth 64 = vb := by
              simpa [armMach, get_reg, GprHolds] using hb.2
            cases lhsShiftNeg
            · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
              have hcmp := armShiftedCmnInstr_wp .W64 a b sh k hk s
              rw [ha', hb'] at hcmp
              have hwp := armCmnFinishCond_wp hcmp (eqNe_adds_eq_cmp ho va (sh.eval vb k)) hci
              exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
                ⟨⟨h1, h2, hdm⟩, hfr⟩)
            · simp only [↓reduceIte] at hci ⊢
              have hcmp := armShiftedCmnInstr_wp .W64 b a sh k hk s
              rw [hb', ha'] at hcmp
              have hwp := armCmnFinishCond_wp hcmp
                (by rw [eqNe_adds_eq_cmp hoSwap vb (sh.eval va k), CmpOp.swap_evalBits])
                hci
              exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
                ⟨⟨h1, h2, hdm⟩, hfr⟩)

/-- Full `FallsTo` specification (all `CmpOp`s + full `FlagCmpOk ... false`) for
`armShiftedCmnNeg?`, when the shifted negated operand is neither `0#w` nor `BitVec.intMin w`. -/
theorem armShiftedCmnNeg_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra rb : Reg) (sh : ArmShiftOp) (k : Nat) (lhsShiftNeg : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armShiftedCmnNeg? o w ra rb sh k lhsShiftNeg dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (hs0 : (if lhsShiftNeg then sh.eval va k else sh.eval vb k) ≠ 0#w)
    (hsMin : (if lhsShiftNeg then sh.eval va k else sh.eval vb k) ≠ BitVec.intMin w)
    (post : MachineState → Prop) :
    let lhs := if lhsShiftNeg then -(sh.eval va k) else va
    let rhs := if lhsShiftNeg then vb else -(sh.eval vb k)
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs)) ∧
        (∀ {lf}, armShiftedCmnNegFlagsOut o w lhsShiftNeg dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armShiftedCmnNegIns] at hci
  split at hci
  · cases hci
  · rename_i hklt
    have hk : k < w := by simpa [Nat.blt_eq] using hklt
    cases hw : armShiftWidth? w with
    | none => simp [hw] at hci
    | some rw =>
      rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ra with
        | SP => simp [hw, armRegX?] at hci
        | reg a =>
          cases rb with
          | SP => simp [hw, armRegX?] at hci
          | reg b =>
            simp only [hw, armRegX?] at hci
            have ha' : (s.regs.getXReg a).toBitVec.setWidth 32 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth 32 = vb := by
              simpa [armMach, get_reg, GprHolds] using hb.2
            cases lhsShiftNeg
            · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci hs0 hsMin ⊢
              have hcmp : _root_.Program.wp
                  (emitClean [armShiftedCmnInstrI .W32 a b sh k])
                  (fun sx =>
                    sx.status = StatusFlags.subs (va - -(sh.eval vb k)) va (-(sh.eval vb k)) ∧
                    sx.dmem = s.dmem ∧
                    armMach.Frame armCondReads s sx armScratch [] maskNZCV)
                  (fun _ _ => False) s := by
                refine armWp_mono (armShiftedCmnInstr_wp .W32 a b sh k hk s) ?_
                rintro sx ⟨hst, hdm, hfr⟩
                rw [ha', hb', adds_eq_subs_neg_exact (by decide) va (sh.eval vb k) hs0 hsMin] at hst
                exact ⟨hst, hdm, hfr⟩
              have hwp := armCmpFinish_wp (Or.inl rfl) hcmp
                (armCmpCond_subs (Or.inl rfl) o va (-(sh.eval vb k))) hci
              refine armFallsTo_of_wp (armWp_mono hwp ?_)
              rintro s' ⟨hpd, habi, hfc, hdm, hfr⟩
              refine ⟨⟨hpd, habi, fun {lf} hfl => ?_, hdm⟩, hfr⟩
              cases dst with
              | vec v => exact v.elim
              | gpr r =>
                cases r with
                | SP =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl
                | reg _ =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl; exact hfc
              | flag cf =>
                have hnw : (!(32 == 32 || 32 == 64)) = false := by decide
                by_cases hcf : (cf == armCmpCond o) = true
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcf] at hfl
                  cases hfl; exact hfc
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  have hcff : (cf == armCmpCond o) = false := Bool.eq_false_iff.mpr hcf
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcff] at hfl
                  cases hfl
            · simp only [↓reduceIte] at hci hs0 hsMin ⊢
              have hcmp : _root_.Program.wp
                  (emitClean [armShiftedCmnInstrI .W32 b a sh k])
                  (fun sx =>
                    sx.status = StatusFlags.subs (vb - -(sh.eval va k)) vb (-(sh.eval va k)) ∧
                    sx.dmem = s.dmem ∧
                    armMach.Frame armCondReads s sx armScratch [] maskNZCV)
                  (fun _ _ => False) s := by
                refine armWp_mono (armShiftedCmnInstr_wp .W32 b a sh k hk s) ?_
                rintro sx ⟨hst, hdm, hfr⟩
                rw [hb', ha', adds_eq_subs_neg_exact (by decide) vb (sh.eval va k) hs0 hsMin] at hst
                exact ⟨hst, hdm, hfr⟩
              have hwp := armCmpFinish_wp (Or.inl rfl) hcmp
                (by rw [armCmpCond_subs (Or.inl rfl), CmpOp.swap_evalBits]) hci
              refine armFallsTo_of_wp (armWp_mono hwp ?_)
              rintro s' ⟨hpd, habi, hfc, hdm, hfr⟩
              refine ⟨⟨hpd, habi, fun {lf} hfl => ?_, hdm⟩, hfr⟩
              cases dst with
              | vec v => exact v.elim
              | gpr r =>
                cases r with
                | SP =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl
                | reg _ =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl; exact hfc
              | flag cf =>
                have hnw : (!(32 == 32 || 32 == 64)) = false := by decide
                by_cases hcf : (cf == armCmpCond o.swap) = true
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcf] at hfl
                  cases hfl; exact hfc
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  have hcff : (cf == armCmpCond o.swap) = false := Bool.eq_false_iff.mpr hcf
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcff] at hfl
                  cases hfl
      · cases ra with
        | SP => simp [hw, armRegX?] at hci
        | reg a =>
          cases rb with
          | SP => simp [hw, armRegX?] at hci
          | reg b =>
            simp only [hw, armRegX?] at hci
            have ha' : (s.regs.getXReg a).toBitVec.setWidth 64 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth 64 = vb := by
              simpa [armMach, get_reg, GprHolds] using hb.2
            cases lhsShiftNeg
            · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci hs0 hsMin ⊢
              have hcmp : _root_.Program.wp
                  (emitClean [armShiftedCmnInstrI .W64 a b sh k])
                  (fun sx =>
                    sx.status = StatusFlags.subs (va - -(sh.eval vb k)) va (-(sh.eval vb k)) ∧
                    sx.dmem = s.dmem ∧
                    armMach.Frame armCondReads s sx armScratch [] maskNZCV)
                  (fun _ _ => False) s := by
                refine armWp_mono (armShiftedCmnInstr_wp .W64 a b sh k hk s) ?_
                rintro sx ⟨hst, hdm, hfr⟩
                rw [ha', hb', adds_eq_subs_neg_exact (by decide) va (sh.eval vb k) hs0 hsMin] at hst
                exact ⟨hst, hdm, hfr⟩
              have hwp := armCmpFinish_wp (Or.inr rfl) hcmp
                (armCmpCond_subs (Or.inr rfl) o va (-(sh.eval vb k))) hci
              refine armFallsTo_of_wp (armWp_mono hwp ?_)
              rintro s' ⟨hpd, habi, hfc, hdm, hfr⟩
              refine ⟨⟨hpd, habi, fun {lf} hfl => ?_, hdm⟩, hfr⟩
              cases dst with
              | vec v => exact v.elim
              | gpr r =>
                cases r with
                | SP =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl
                | reg _ =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl; exact hfc
              | flag cf =>
                have hnw : (!(64 == 32 || 64 == 64)) = false := by decide
                by_cases hcf : (cf == armCmpCond o) = true
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcf] at hfl
                  cases hfl; exact hfc
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  have hcff : (cf == armCmpCond o) = false := Bool.eq_false_iff.mpr hcf
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcff] at hfl
                  cases hfl
            · simp only [↓reduceIte] at hci hs0 hsMin ⊢
              have hcmp : _root_.Program.wp
                  (emitClean [armShiftedCmnInstrI .W64 b a sh k])
                  (fun sx =>
                    sx.status = StatusFlags.subs (vb - -(sh.eval va k)) vb (-(sh.eval va k)) ∧
                    sx.dmem = s.dmem ∧
                    armMach.Frame armCondReads s sx armScratch [] maskNZCV)
                  (fun _ _ => False) s := by
                refine armWp_mono (armShiftedCmnInstr_wp .W64 b a sh k hk s) ?_
                rintro sx ⟨hst, hdm, hfr⟩
                rw [hb', ha', adds_eq_subs_neg_exact (by decide) vb (sh.eval va k) hs0 hsMin] at hst
                exact ⟨hst, hdm, hfr⟩
              have hwp := armCmpFinish_wp (Or.inr rfl) hcmp
                (by rw [armCmpCond_subs (Or.inr rfl), CmpOp.swap_evalBits]) hci
              refine armFallsTo_of_wp (armWp_mono hwp ?_)
              rintro s' ⟨hpd, habi, hfc, hdm, hfr⟩
              refine ⟨⟨hpd, habi, fun {lf} hfl => ?_, hdm⟩, hfr⟩
              cases dst with
              | vec v => exact v.elim
              | gpr r =>
                cases r with
                | SP =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl
                | reg _ =>
                  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  cases hfl; exact hfc
              | flag cf =>
                have hnw : (!(64 == 32 || 64 == 64)) = false := by decide
                by_cases hcf : (cf == armCmpCond o.swap) = true
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcf] at hfl
                  cases hfl; exact hfc
                · dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at hfl
                  have hcff : (cf == armCmpCond o.swap) = false := Bool.eq_false_iff.mpr hcf
                  simp only [hnw, Bool.false_eq_true, ↓reduceIte, hcff] at hfl
                  cases hfl

/-- Unshifted `FallsTo` specification for `armCmnNeg?` on `.eq`/`.ne`. -/
theorem armCmnNeg_eqNe_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ho : o = .eq ∨ o = .ne) (ra rb : Reg) (lhsNeg : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armCmnNeg? o w ra rb lhsNeg dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (post : MachineState → Prop) :
    let lhs := if lhsNeg then -va else va
    let rhs := if lhsNeg then vb else -vb
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs)) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  dsimp only [armCmnNeg?] at hins
  have hr := armShiftedCmnNeg_eqNe_spec h (steps := steps) ho ra rb .lsl 0 lhsNeg dst dirs clob
    hins s va vb ha hb post
  dsimp only [ArmShiftOp.eval] at hr
  simp only [BitVec.shiftLeft_zero] at hr
  exact hr

/-- Unshifted `FallsTo` specification for `armCmnNeg?` on all `CmpOp`s. -/
theorem armCmnNeg_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra rb : Reg) (lhsNeg : Bool)
    (dst : PDst Reg Empty ArmCond .bool) (dirs : List Directive) (clob : FlagMask)
    (hins : armCmnNeg? o w ra rb lhsNeg dst = some (dirs, clob))
    (s : MachineData) (va vb : BitVec w)
    (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hb : GprHolds (armMach.getGpr s rb) (.bits w) vb)
    (hs0 : (if lhsNeg then va else vb) ≠ 0#w)
    (hsMin : (if lhsNeg then va else vb) ≠ BitVec.intMin w)
    (post : MachineState → Prop) :
    let lhs := if lhsNeg then -va else va
    let rhs := if lhsNeg then vb else -vb
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs)) ∧
        (∀ {lf}, armShiftedCmnNegFlagsOut o w lhsNeg dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then lhs else rhs) (if lf then rhs else lhs) false) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  dsimp only [armCmnNeg?] at hins
  have hr := armShiftedCmnNeg_spec h (steps := steps) ra rb .lsl 0 lhsNeg dst dirs clob
    hins s va vb ha hb
    (by dsimp only [ArmShiftOp.eval]; simp only [BitVec.shiftLeft_zero]; exact hs0)
    (by dsimp only [ArmShiftOp.eval]; simp only [BitVec.shiftLeft_zero]; exact hsMin) post
  dsimp only [ArmShiftOp.eval] at hr
  simp only [BitVec.shiftLeft_zero] at hr
  exact hr

private theorem armCmnImmInstr_wp [Host] {w : Nat} (hw : w = 32 ∨ w = 64) (rw : RegWidth)
    (hrw : rw.bits = w) (rx : XReg) (c : BitVec w) (ei : ExtOrImmReg)
    (hei : armImm12? c = some ei) (s : MachineData) :
    _root_.Program.wp (emitClean [armCmnImmInstrI rw rx ei])
      (fun sx =>
        let va := (s.regs.getXReg rx).toBitVec.setWidth w
        sx.status = StatusFlags.adds (va + c) va c ∧ sx.dmem = s.dmem ∧
        armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hw64 : w ≤ 64 := by rcases hw with rfl | rfl <;> decide
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk => by
    have himm := armImm12_some hw64 hei rw p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    subst hrw
    cases rw <;>
      (simp only [armCmnImmInstrI, armIselInsI, t_step_simp, Reg64s.setRegOrZr_xzr] at himm ⊢
       rw [himm]
       simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at hk ⊢
       exact hk _ rfl)) rfl
    (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
    (fun _ ⟨_, hst, hdm, hfr⟩ => ⟨hst, hdm, hfr⟩)

theorem armCmnImmZero_noLab {o : CmpOp} {w : Nat} {ra : Reg} {c : BitVec w}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {clob : FlagMask}
    (h : armCmnImmZero? o w ra c dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

/-- `FallsTo` specification for immediate `CMN` sum-against-zero `(va + c) <o> 0#w`. -/
theorem armCmnImmZero_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra : Reg) (c : BitVec w) (dst : PDst Reg Empty ArmCond .bool)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armCmnImmZero? o w ra c dst = some (dirs, clob))
    (s : MachineData) (va : BitVec w) (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (post : MachineState → Prop) :
    let res := o.evalBits (va + c) 0#w
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst res ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool res) ∧
        FlagCmpOk armMach armGpr s' (va + c) 0#w true ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armCmnImmZeroIns] at hci
  cases hw : armShiftWidth? w with
  | none => simp [hw] at hci
  | some rw =>
    cases hco : armCmnZeroCond? o with
    | none => simp [hw, hco] at hci
    | some cond =>
      cases ra with
      | SP => simp [hw, hco, armRegX?] at hci
      | reg a =>
        cases hei : armImm12? c with
        | none => simp [hw, hco, armRegX?, hei] at hci
        | some ei =>
          simp only [hw, hco, armRegX?, hei] at hci
          rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have ha' : (s.regs.getXReg a).toBitVec.setWidth 32 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hcmp := armCmnImmInstr_wp (Or.inl rfl) .W32 rfl a c ei hei s
            rw [ha'] at hcmp
            have hwp := armCmnFinishCond_wp hcmp (armCmnZeroCond_adds (Or.inl rfl) hco va c) hci
            refine armFallsTo_of_wp (armWp_mono hwp ?_)
            rintro s' ⟨hpd, habi, hst, hdm, hfr⟩
            refine ⟨⟨hpd, habi, flagCmpOk_from_result_zero ?_, hdm⟩, hfr⟩
            simp [hst, StatusFlags.adds, StatusFlags.from_result]
          · have ha' : (s.regs.getXReg a).toBitVec.setWidth 64 = va := by
              simpa [armMach, get_reg, GprHolds] using ha.2
            have hcmp := armCmnImmInstr_wp (Or.inr rfl) .W64 rfl a c ei hei s
            rw [ha'] at hcmp
            have hwp := armCmnFinishCond_wp hcmp (armCmnZeroCond_adds (Or.inr rfl) hco va c) hci
            refine armFallsTo_of_wp (armWp_mono hwp ?_)
            rintro s' ⟨hpd, habi, hst, hdm, hfr⟩
            refine ⟨⟨hpd, habi, flagCmpOk_from_result_zero ?_, hdm⟩, hfr⟩
            simp [hst, StatusFlags.adds, StatusFlags.from_result]

theorem armCmnImmNeg_noLab {o : CmpOp} {w : Nat} {ra : Reg} {c : BitVec w} {immFirst : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {clob : FlagMask}
    (h : armCmnImmNeg? o w ra c immFirst dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

/-- `FallsTo` specification for immediate `CMN` negated compare `va <o> (-c)` / `(-c) <o> va`
when `c ≠ 0#w` (non-`intMin` holds automatically because `armImm12? c` bounds `c.toNat < 2^24`). -/
theorem armCmnImmNeg_spec (h : Host) {steps : Nat} {o : CmpOp} {w : Nat}
    (ra : Reg) (c : BitVec w) (immFirst : Bool) (dst : PDst Reg Empty ArmCond .bool)
    (dirs : List Directive) (clob : FlagMask)
    (hins : armCmnImmNeg? o w ra c immFirst dst = some (dirs, clob))
    (s : MachineData) (va : BitVec w) (ha : GprHolds (armMach.getGpr s ra) (.bits w) va)
    (hc0 : c ≠ 0#w) (post : MachineState → Prop) :
    let lhs := if immFirst then -c else va
    let rhs := if immFirst then va else -c
    armMach.FallsTo armCondReads h steps dirs (dst.gprs ++ armScratch) [] clob s
      (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits lhs rhs) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits lhs rhs)) ∧
        armMach.mem s' = armMach.mem s)
      post := by
  letI := h
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [armCmnImmNegIns] at hci
  cases hw : armShiftWidth? w with
  | none => simp [hw] at hci
  | some rw =>
    cases ra with
    | SP => simp [hw, armRegX?] at hci
    | reg a =>
      cases hei : armImm12? c with
      | none => simp [hw, armRegX?, hei] at hci
      | some ei =>
        simp only [hw, armRegX?, hei] at hci
        have hcLt : c.toNat < 16777216 := by
          dsimp only [armImm12?] at hei
          split at hei
          · rename_i h1; have := Nat.blt_eq.mp h1; omega
          · split at hei
            · rename_i h2; simp only [Bool.and_eq_true, Nat.blt_eq] at h2; exact h2.1
            · cases hei
        rcases armShiftWidth?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ha' : (s.regs.getXReg a).toBitVec.setWidth 32 = va := by
            simpa [armMach, get_reg, GprHolds] using ha.2
          have hcmp : _root_.Program.wp (emitClean [armCmnImmInstrI .W32 a ei])
              (fun sx =>
                sx.status = StatusFlags.subs (va - -c) va (-c) ∧ sx.dmem = s.dmem ∧
                armMach.Frame armCondReads s sx armScratch [] maskNZCV)
              (fun _ _ => False) s := by
            refine armWp_mono (armCmnImmInstr_wp (Or.inl rfl) .W32 rfl a c ei hei s) ?_
            rintro sx ⟨hst, hdm, hfr⟩
            rw [ha', adds_eq_subs_neg (by decide) va c hc0 hcLt] at hst
            exact ⟨hst, hdm, hfr⟩
          cases immFirst
          · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
            have hwp :=
              armCmpFinish_wp (Or.inl rfl) hcmp (armCmpCond_subs (Or.inl rfl) o va (-c)) hci
            exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
              ⟨⟨h1, h2, hdm⟩, hfr⟩)
          · simp only [↓reduceIte] at hci ⊢
            have hwp := armCmpFinish_wp (Or.inl rfl) hcmp
              (by rw [armCmpCond_subs (Or.inl rfl), CmpOp.swap_evalBits]) hci
            exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
              ⟨⟨h1, h2, hdm⟩, hfr⟩)
        · have ha' : (s.regs.getXReg a).toBitVec.setWidth 64 = va := by
            simpa [armMach, get_reg, GprHolds] using ha.2
          have hcmp : _root_.Program.wp (emitClean [armCmnImmInstrI .W64 a ei])
              (fun sx =>
                sx.status = StatusFlags.subs (va - -c) va (-c) ∧ sx.dmem = s.dmem ∧
                armMach.Frame armCondReads s sx armScratch [] maskNZCV)
              (fun _ _ => False) s := by
            refine armWp_mono (armCmnImmInstr_wp (Or.inr rfl) .W64 rfl a c ei hei s) ?_
            rintro sx ⟨hst, hdm, hfr⟩
            rw [ha', adds_eq_subs_neg (by decide) va c hc0 hcLt] at hst
            exact ⟨hst, hdm, hfr⟩
          cases immFirst
          · dsimp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
            have hwp :=
              armCmpFinish_wp (Or.inr rfl) hcmp (armCmpCond_subs (Or.inr rfl) o va (-c)) hci
            exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
              ⟨⟨h1, h2, hdm⟩, hfr⟩)
          · simp only [↓reduceIte] at hci ⊢
            have hwp := armCmpFinish_wp (Or.inr rfl) hcmp
              (by rw [armCmpCond_subs (Or.inr rfl), CmpOp.swap_evalBits]) hci
            exact armFallsTo_of_wp (armWp_mono hwp fun _ ⟨h1, h2, _, hdm, hfr⟩ =>
              ⟨⟨h1, h2, hdm⟩, hfr⟩)

end ShiftedTestCmn

/-! ## 4. Purity Lemmas (`PureIns` / `PureB` matching `IselPairLemmas3`) -/

section Purity

theorem armSelectExtInstrI_pure (op : ArmCondSelExtOp) (rw : RegWidth) (d x y : XReg)
    (cond : ArmCond) : isPureInstr (armSelectExtInstrI op rw d x y cond) = true := by
  cases op <;> rfl

theorem armSelectExtConstTrueInstrI_pure (op : ArmCondSelExtOp) (rw : RegWidth) (d y : XReg) :
    isPureInstr (armSelectExtConstTrueInstrI op rw d y) = true := by
  cases op <;> rfl

theorem armSelectExtIns_pure {op : ArmCondSelExtOp} {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {opFirst : Bool} {rd : Reg}
    {ci : List Instr} {cl : FlagMask}
    (h : armSelectExtIns op n pc ra rb opFirst rd = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armSelectExtIns] at h
  split at h; · cases h
  cases ra with
  | SP => simp [armRegX?] at h
  | reg x =>
    cases rb with
    | SP => simp [armRegX?] at h
    | reg y =>
      cases rd with
      | SP => simp [armRegX?] at h
      | reg d =>
        simp only [armRegX?] at h
        cases pc with
        | vec v => exact v.elim
        | imm b =>
          dsimp only at h
          by_cases hct : (if b then opFirst else !opFirst) = true
          · simp only [hct, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact (PureIns.single (armSelectExtConstTrueInstrI_pure op (armWidthOf n) d y)).mono
              (by omega)
          · simp only [hct, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact (PureIns.single rfl).mono (by omega)
        | flag cond =>
          cases h
          exact (PureIns.single (armSelectExtInstrI_pure op (armWidthOf n) d x y _)).mono
            (by omega)
        | gpr rc => cases rc with
          | SP => cases h
          | reg rc =>
            cases h
            exact PureIns.two rfl (armSelectExtInstrI_pure op (armWidthOf n) d x y _)

theorem armSelectExt_pure {op : ArmCondSelExtOp} {n : Nat}
    {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg} {opFirst : Bool} {rd : Reg}
    {c : List Directive} {cl : FlagMask}
    (h : armSelectExt? op n pc ra rb opFirst rd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (fun _ _ hci => armSelectExtIns_pure hci)

theorem armSelectInc_pure {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg}
    {incFirst : Bool} {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armSelectInc? n pc ra rb incFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h

theorem armSelectInv_pure {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {ra rb : Reg}
    {invFirst : Bool} {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armSelectInv? n pc ra rb invFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h

theorem armCinc_pure {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {rx : Reg}
    {incFirst : Bool} {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armCinc? n pc rx incFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h

theorem armCinv_pure {n : Nat} {pc : PArg Reg Empty ArmCond .bool} {rx : Reg}
    {invFirst : Bool} {rd : Reg} {c : List Directive} {cl : FlagMask}
    (h : armCinv? n pc rx invFirst rd = some (c, cl)) : PureB c :=
  armSelectExt_pure h

theorem armInvBitwiseInstrI_pure (op : ArmInvBitwiseOp) (rw : RegWidth) (rd ra rb : XReg)
    (sh : ArmShiftOp) (k : Nat) :
    isPureInstr (armInvBitwiseInstrI op rw rd ra rb sh k) = true := by
  cases op <;> rfl

theorem armShiftedInvBitwiseIns_pure {w : Nat} {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg} {ci : List Instr}
    (h : armShiftedInvBitwiseIns w c ra rb sh k rd = some ci) : PureIns 1 ci := by
  dsimp only [armShiftedInvBitwiseIns] at h
  split at h; · cases h
  cases hw : armShiftWidth? w with
  | none => rw [hw] at h; cases h
  | some rw =>
    cases hop : armInvBitwiseOfOpCode? c with
    | none => rw [hw, hop] at h; cases h
    | some op =>
      cases rd with
      | SP => rw [hw, hop] at h; cases h
      | reg d =>
        cases ra with
        | SP => rw [hw, hop] at h; cases h
        | reg a =>
          cases rb with
          | SP => rw [hw, hop] at h; cases h
          | reg b =>
            rw [hw, hop] at h
            dsimp only [armRegX?] at h
            cases h
            exact PureIns.single (armInvBitwiseInstrI_pure _ _ d a b sh k)

theorem armShiftedInvBitwise_pure {w : Nat} {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg} {dirs : List Directive} {cl : FlagMask}
    (h : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun ci _ hci => by
    simp only [Option.map_eq_some_iff] at hci
    rcases hci with ⟨raw, hraw, hpair⟩
    cases hpair
    exact armShiftedInvBitwiseIns_pure hraw)

theorem armInvBitwise_pure {w : Nat} {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb rd : Reg} {dirs : List Directive} {cl : FlagMask}
    (h : armInvBitwise? w c ra rb rd = some (dirs, cl)) : PureB dirs :=
  armShiftedInvBitwise_pure h

private theorem armCmpFinish_pure_ext {cmpIns : Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond .bool} {ci : List Instr} {cl : FlagMask}
    (hc : isPureInstr cmpIns = true) (h : armCmpFinish cmpIns cond dst = some (ci, cl)) :
    PureIns 2 ci := by
  cases dst with
  | vec v => exact v.elim
  | flag c =>
    dsimp only [armCmpFinish] at h; split at h
    · cases h; exact (PureIns.single hc).mono (by omega)
    · cases h
  | gpr r => cases r with
    | SP => cases h
    | reg d => cases h; exact PureIns.two hc (armCset64I_pure d cond)

theorem armShiftedTest_pure {neg : Bool} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armShiftedTest? neg w ra rb sh k lhsShift dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun ci cl' hci => by
    dsimp only [armShiftedTestIns] at hci
    split at hci; · cases hci
    cases hw : armShiftWidth? w <;> simp [hw] at hci
    cases hra : armRegX? ra <;> simp [hra] at hci
    cases hrb : armRegX? rb <;> simp [hrb] at hci
    exact armCmpFinish_pure_ext rfl hci)

theorem armShiftedCmnZero_pure {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armShiftedCmnZero? o w ra rb sh k lhsShift dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun ci cl' hci => by
    dsimp only [armShiftedCmnZeroIns] at hci
    split at hci; · cases hci
    cases hw : armShiftWidth? w <;> simp [hw] at hci
    cases hco : armCmnZeroCond? o <;> simp [hco] at hci
    cases hra : armRegX? ra <;> simp [hra] at hci
    cases hrb : armRegX? rb <;> simp [hrb] at hci
    exact armCmpFinish_pure_ext rfl hci)

theorem armShiftedCmnNeg_pure {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShiftNeg : Bool} {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive}
    {cl : FlagMask}
    (h : armShiftedCmnNeg? o w ra rb sh k lhsShiftNeg dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun ci cl' hci => by
    dsimp only [armShiftedCmnNegIns] at hci
    split at hci; · cases hci
    cases hw : armShiftWidth? w <;> simp [hw] at hci
    cases hra : armRegX? ra <;> simp [hra] at hci
    cases hrb : armRegX? rb <;> simp [hrb] at hci
    exact armCmpFinish_pure_ext rfl hci)

theorem armCmnNeg_pure {o : CmpOp} {w : Nat} {ra rb : Reg} {lhsNeg : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armCmnNeg? o w ra rb lhsNeg dst = some (dirs, cl)) : PureB dirs :=
  armShiftedCmnNeg_pure h

theorem armCmnImmZero_pure {o : CmpOp} {w : Nat} {ra : Reg} {c : BitVec w}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armCmnImmZero? o w ra c dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun ci cl' hci => by
    dsimp only [armCmnImmZeroIns] at hci
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hci; cases hci
    | some rw =>
      cases hco : armCmnZeroCond? o with
      | none => rw [hw, hco] at hci; cases hci
      | some cond =>
        cases hra : armRegX? ra with
        | none => rw [hw, hco, hra] at hci; cases hci
        | some a =>
          cases hei : armImm12? c with
          | none => rw [hw, hco, hra, hei] at hci; cases hci
          | some ei =>
            rw [hw, hco, hra, hei] at hci
            dsimp only at hci
            have hp : isPureExtOrImm ei = true := armImm12?_pure hei
            exact armCmpFinish_pure_ext
              (by dsimp only [armCmnImmInstrI, armIselInsI, isPureInstr, isPureOp]; exact hp) hci)

theorem armCmnImmNeg_pure {o : CmpOp} {w : Nat} {ra : Reg} {c : BitVec w} {immFirst : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armCmnImmNeg? o w ra c immFirst dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun ci cl' hci => by
    dsimp only [armCmnImmNegIns] at hci
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hci; cases hci
    | some rw =>
      cases hra : armRegX? ra with
      | none => rw [hw, hra] at hci; cases hci
      | some a =>
        cases hei : armImm12? c with
        | none => rw [hw, hra, hei] at hci; cases hci
        | some ei =>
          rw [hw, hra, hei] at hci
          dsimp only at hci
          have hp : isPureExtOrImm ei = true := armImm12?_pure hei
          exact armCmpFinish_pure_ext
            (by dsimp only [armCmnImmInstrI, armIselInsI, isPureInstr, isPureOp]; exact hp) hci)

end Purity

/-! ## 5. `AsmV2` `encodeInstr` / `decodeWord` Round-Trip Theorems -/

section AsmV2RoundTrips

open LeanQbe.T.Arm64.AsmV2

@[expose] def rNoneLbl : String → Except String Int := fun _ => .error "none"
@[expose] def rNonePool : ConstExpr → Except String Int := fun _ => .error "none"

/-- Sound `encodeInstr` -> `decodeWord` round-trip witness for any pure instruction accepted by
`AsmV2.encodeInstr`. -/
theorem armExtOps_asmV2_roundtrip (ins : Instr) {w32 : BitVec 32}
    (henc : encodeInstr rNoneLbl rNonePool ins = .ok w32) :
    ∃ dec, decodeWord w32 = some dec ∧
      ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) :=
  encodeInstr_sound rNoneLbl rNonePool 0 (fun _ => none) (fun _ => none)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) ins w32 henc

/-- Every `armSelectExtInstrI` (`CSINC`/`CINC`/`CSINV`/`CINV`, 32/64-bit) encodes and decodes
soundly via `AsmV2`. -/
theorem armSelectExtInstr_asmV2_roundtrip (op : ArmCondSelExtOp) (rw : RegWidth)
    (d x y : XReg) (cond : ArmCond) :
    let ins := armSelectExtInstrI op rw d x y cond
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  cases op <;> cases rw <;>
    exact ⟨_, rfl, armExtOps_asmV2_roundtrip _ rfl⟩

/-- Every `armSelectExtConstTrueInstrI` (`ADD_e #1`, `ORN_s` `MVN`) encodes and decodes
soundly via `AsmV2`. -/
theorem armSelectExtConstTrueInstr_asmV2_roundtrip (op : ArmCondSelExtOp) (rw : RegWidth)
    (d y : XReg) :
    let ins := armSelectExtConstTrueInstrI op rw d y
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  cases op <;> cases rw <;>
    exact ⟨_, rfl, armExtOps_asmV2_roundtrip _ rfl⟩

private theorem selectShiftReg_ok_exists (op : ArmXmlOp) (allowRor : Bool)
    (rw : RegWidth) (rd rn : RegOrZr rw) (rb : XReg) (sh : ArmShiftOp) (k : Nat)
    (hk : k < rw.bits) (row : ArmXmlRow) (hrow : findRow op rw = some row) :
    ∃ w32, (do
      let (r, env) ← selectShiftReg op allowRor rd rn (armShiftRegExpr rw rb sh k)
      .ok (packWord r env)) = .ok w32 := by
  have hk64 : k < 2 ^ 63 := Nat.lt_trans hk (by cases rw <;> decide)
  have hint : (armShiftRegExpr rw rb sh k).amount.toInt = (k : Int) := by
    simp [armShiftRegExpr, Int64.toInt_ofNat_of_lt hk64]
  have hror : (!allowRor && (armShiftRegExpr rw rb sh k).shift == .ROR) = false := by
    cases sh <;> cases allowRor <;> rfl
  have h1 : ¬((k : Int) < 0) := by omega
  have h2 : ¬((k : Int) ≥ (rw.bits : Int)) := by omega
  simp [selectShiftReg, hror, hint, Int.ofNat_eq_natCast, h1, h2, emitRow, hrow, bind, Except.bind]

/-- Every shifted `ORN_s` (`armInvBitwiseInstrI .orn`) with `k < rw.bits` encodes and decodes
soundly via `AsmV2`. (Note: `BIC_s` and `EON_s` are verified in Kraken semantics & purity above;
`Arm64/AsmV2` does not yet define `bicSh`/`eonSh` rows.) -/
theorem armOrnInstr_asmV2_roundtrip (rw : RegWidth) (d a b : XReg) (sh : ArmShiftOp) (k : Nat)
    (hk : k < rw.bits) :
    let ins := armInvBitwiseInstrI .orn rw d a b sh k
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  have hrow : ∃ r, findRow .ornSh rw = some r := by
    cases rw <;> exact ⟨_, rfl⟩
  rcases hrow with ⟨row, hf⟩
  obtain ⟨w32, hw⟩ := selectShiftReg_ok_exists .ornSh true rw (zr d rw) (zr a rw) b sh k hk row hf
  have henc :
      encodeInstr rNoneLbl rNonePool (armInvBitwiseInstrI .orn rw d a b sh k) = .ok w32 := by
    dsimp only [encodeInstr, selectEncoding, armInvBitwiseInstrI, armShiftRegExpr]
    exact hw
  exact ⟨w32, henc, armExtOps_asmV2_roundtrip _ henc⟩

/-- Every shifted `TST` (`armShiftedTestInstrI`, `ANDS_s`) with `k < rw.bits` encodes and decodes
soundly via `AsmV2`. -/
theorem armShiftedTestInstr_asmV2_roundtrip (rw : RegWidth) (a b : XReg) (sh : ArmShiftOp)
    (k : Nat) (hk : k < rw.bits) :
    let ins := armShiftedTestInstrI rw a b sh k
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  have hrow : ∃ r, findRow .andsSh rw = some r := by
    cases rw <;> exact ⟨_, rfl⟩
  rcases hrow with ⟨row, hf⟩
  obtain ⟨w32, hw⟩ := selectShiftReg_ok_exists .andsSh true rw (xzr rw) (zr a rw) b sh k hk row hf
  have henc : encodeInstr rNoneLbl rNonePool (armShiftedTestInstrI rw a b sh k) = .ok w32 := by
    dsimp only [encodeInstr, selectEncoding, armShiftedTestInstrI, armIselInsI, armShiftRegExpr]
    exact hw
  exact ⟨w32, henc, armExtOps_asmV2_roundtrip _ henc⟩

/-- Every shifted `CMN` (`armShiftedCmnInstrI`, `ADDS_s`) with `k < rw.bits` encodes and decodes
soundly via `AsmV2`. -/
theorem armShiftedCmnInstr_asmV2_roundtrip (rw : RegWidth) (a b : XReg) (sh : ArmShiftOp)
    (k : Nat) (hk : k < rw.bits) :
    let ins := armShiftedCmnInstrI rw a b sh k
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  have hrow : ∃ r, findRow .addsSh rw = some r := by
    cases rw <;> exact ⟨_, rfl⟩
  rcases hrow with ⟨row, hf⟩
  obtain ⟨w32, hw⟩ := selectShiftReg_ok_exists .addsSh false rw (xzr rw) (zr a rw) b sh k hk row hf
  have henc : encodeInstr rNoneLbl rNonePool (armShiftedCmnInstrI rw a b sh k) = .ok w32 := by
    dsimp only [encodeInstr, selectEncoding, armShiftedCmnInstrI, armIselInsI, armShiftRegExpr]
    exact hw
  exact ⟨w32, henc, armExtOps_asmV2_roundtrip _ henc⟩

/-- Every immediate `CMN` (`armCmnImmInstrI`, `ADDS_e`) from `armImm12?` encodes and decodes
soundly via `AsmV2`. -/
theorem armCmnImmInstr_asmV2_roundtrip {w : Nat} (rw : RegWidth) (a : XReg) (c : BitVec w)
    (ei : ExtOrImmReg) (hei : armImm12? c = some ei) :
    let ins := armCmnImmInstrI rw a ei
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  have hrow : ∃ r, findRow .addsImm rw = some r := by
    cases rw <;> exact ⟨_, rfl⟩
  rcases hrow with ⟨row, hf⟩
  have himm : ∃ w32, encodeInstr rNoneLbl rNonePool (armCmnImmInstrI rw a ei) = .ok w32 := by
    dsimp only [armImm12?] at hei
    split at hei
    · rename_i hlt
      have hlt' : c.toNat < 4096 := Nat.blt_eq.mp hlt
      have hlt64 : c.toNat < 2 ^ 63 := by omega
      rcases Option.some.inj hei with rfl
      refine ⟨packWord row [(.sh, immShiftCode .S0), (.imm12, c.toNat),
          (.rn, regSpCode (.low (.reg a) rw)), (.rd, regZrCode (xzr rw))], ?_⟩
      have hif : (decide ((c.toNat : Int) < 0) ||
          decide ((c.toNat : Int) ≥ Int.ofNat 4096)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        have h4096 : Int.ofNat 4096 = (4096 : Int) := rfl
        rw [h4096]; exact ⟨by omega, by omega⟩
      dsimp only [encodeInstr, selectEncoding, armCmnImmInstrI, armIselInsI, selectAddSubE,
        resolveUImm, evalConstInt, emitRow]
      simp only [Int64.toInt_ofNat_of_lt hlt64, hif, Bool.false_eq_true, ↓reduceIte, hf,
        bind, Except.bind, Int.toNat_natCast]
    · split at hei
      · rename_i hand
        simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hand
        have hdiv : c.toNat / 4096 < 4096 := by omega
        have hdiv64 : c.toNat / 4096 < 2 ^ 63 := by omega
        rcases Option.some.inj hei with rfl
        refine ⟨packWord row [(.sh, immShiftCode .S12), (.imm12, c.toNat / 4096),
            (.rn, regSpCode (.low (.reg a) rw)), (.rd, regZrCode (xzr rw))], ?_⟩
        have hif : (decide (((c.toNat / 4096 : Nat) : Int) < 0) ||
            decide (((c.toNat / 4096 : Nat) : Int) ≥ Int.ofNat 4096)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          have h4096 : Int.ofNat 4096 = (4096 : Int) := rfl
          rw [h4096]; exact ⟨by omega, by omega⟩
        dsimp only [encodeInstr, selectEncoding, armCmnImmInstrI, armIselInsI, selectAddSubE,
          resolveUImm, evalConstInt, emitRow]
        simp only [Int64.toInt_ofNat_of_lt hdiv64, hif, Bool.false_eq_true, ↓reduceIte, hf,
          bind, Except.bind, Int.toNat_natCast]
      · cases hei
  rcases himm with ⟨w32, hw⟩
  exact ⟨w32, hw, armExtOps_asmV2_roundtrip _ hw⟩

end AsmV2RoundTrips

/-! ## 6. Kernel `rfl` `ParserChecks` against `Kraken.AArch64.Parser` -/

section ParserChecks

open Kraken.AArch64.Parser

theorem parser_ext_ops_rfl :
    ⸨prog|
      cinc x0, x1, eq
      cinc w2, w3, lt
      cinv x4, x5, ne
      cinv w6, w7, ge
      csinc x0, x1, x2, eq
      csinv w3, w4, w5, ne
      bic w0, w1, w2, lsl #3
      orn x3, x4, x5, lsr #7
      eon x6, x7, x8, asr #12
      tst w1, w2, lsl #4
      tst x3, x4, lsl #0
      cmn x1, x2, lsl #3
      cmn w3, w4, asr #5
      cmn x5, #42
    ⸩ =
      (armCinc? 64 (.flag .eq) (.reg .X1) true (.reg .X0)).elim [] Prod.fst ++
      (armCinc? 32 (.flag .ge) (.reg .X3) false (.reg .X2)).elim [] Prod.fst ++
      (armCinv? 64 (.flag .ne) (.reg .X5) true (.reg .X4)).elim [] Prod.fst ++
      (armCinv? 32 (.flag .lt) (.reg .X7) false (.reg .X6)).elim [] Prod.fst ++
      (armSelectInc? 64 (.flag .eq) (.reg .X1) (.reg .X2) false (.reg .X0)).elim [] Prod.fst ++
      (armSelectInv? 32 (.flag .ne) (.reg .X4) (.reg .X5) false (.reg .X3)).elim [] Prod.fst ++
      (armShiftedInvBitwise? 32 (.and _) (.reg .X1) (.reg .X2) .lsl 3
        (.reg .X0)).elim [] Prod.fst ++
      (armShiftedInvBitwise? 64 (.or  _) (.reg .X4) (.reg .X5) .lsr 7
        (.reg .X3)).elim [] Prod.fst ++
      (armShiftedInvBitwise? 64 (.xor _) (.reg .X7) (.reg .X8) .asr 12
        (.reg .X6)).elim [] Prod.fst ++
      (armShiftedTest? true 32 (.reg .X1) (.reg .X2) .lsl 4 false (.flag .ne)).elim [] Prod.fst ++
      (armShiftedTest? false 64 (.reg .X3) (.reg .X4) .lsl 0 false (.flag .eq)).elim [] Prod.fst ++
      (armShiftedCmnZero? .eq 64 (.reg .X1) (.reg .X2) .lsl 3 false (.flag .eq)).elim [] Prod.fst ++
      (armShiftedCmnZero? .ne 32 (.reg .X3) (.reg .X4) .asr 5 false (.flag .ne)).elim [] Prod.fst ++
      (armCmnImmZero? .eq 64 (.reg .X5) 42#64 (.flag .eq)).elim [] Prod.fst := rfl

end ParserChecks

end LeanQbe.T.Arm64
