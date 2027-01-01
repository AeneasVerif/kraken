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

open LeanQbe.T Kraken.AArch64

/-! ## 1. Dynamic `CINC`/`CINV`/`CSINC`/`CSINV` Correctness -/

section SelectExt

private theorem if_not_true_eq {α : Type} {a b : α} :
    (if (!true) = true then a else b) = b := rfl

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
        else op.eval ((s.regs.getXReg y).toBitVec.setWidth rw.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases op
  · dsimp only [armSelectExtInstrI, armIselInsI, ArmCondSelExtOp.eval]
    simpa [getRegOrZr_zr] using armSelectDir_wp 1 rw d (.reg x) (.reg y) cond s
  · dsimp only [armSelectExtInstrI, armIselInsI, ArmCondSelExtOp.eval]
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

private theorem armSelectExt_gprHoldsZ {op : ArmCondSelExtOp} {n : Nat}
    {vc opFirst : Bool} {va vb : BitVec n}
    {d x y : XReg} {cond : ArmCond} (s : MachineData)
    (hn : n ∈ [8, 16, 32, 64])
    (hx : (s.regs.getXReg x).toBitVec.setWidth n = va)
    (hy : (s.regs.getXReg y).toBitVec.setWidth n = vb)
    (hcnd : cond.interp s.status = if opFirst then !vc else vc) :
    let res : BitVec n :=
      if vc then (if opFirst then op.eval vb else va)
      else (if opFirst then va else op.eval vb)
    GprHoldsZ (armMach.getGpr (wr s d ((if cond.interp s.status
      then (s.regs.getXReg x).toBitVec.setWidth (armWidthOf n).bits
      else op.eval ((s.regs.getXReg y).toBitVec.setWidth (armWidthOf n).bits)).setWidth 64))
      (.reg d)) n res := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have h1w : (1#(armWidthOf n).bits).setWidth n = 1#n := by
    rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide
  have hyW : (op.eval ((s.regs.getXReg y).toBitVec.setWidth (armWidthOf n).bits)).setWidth n =
      op.eval vb := by
    cases op
    · rw [ArmCondSelExtOp.eval, ArmCondSelExtOp.eval, BitVec.setWidth_add _ _ hnw,
        BitVec.setWidth_setWidth_of_le _ hnw, hy, h1w]
    · rw [ArmCondSelExtOp.eval, ArmCondSelExtOp.eval, BitVec.setWidth_not hnw,
        BitVec.setWidth_setWidth_of_le _ hnw, hy]
  refine ⟨⟨hn64, ?_⟩, ?_⟩
  · simp only [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, hcnd]
    cases opFirst <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    · exact hyW
    · rw [BitVec.setWidth_setWidth_of_le _ hnw, hx]
    · rw [BitVec.setWidth_setWidth_of_le _ hnw, hx]
    · exact hyW
  · intro hn32; subst hn32
    dsimp only [armMach]
    rw [get_wr_same, show armWidthOf 32 = .W32 from rfl, hcnd]
    cases opFirst <;> cases vc <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    · cases op <;> simp [ArmCondSelExtOp.eval, RegWidth.bits, MemWidth.bits, hy]
    · simp [RegWidth.bits, MemWidth.bits, hx]
    · simp [RegWidth.bits, MemWidth.bits, hx]
    · cases op <;> simp [ArmCondSelExtOp.eval, RegWidth.bits, MemWidth.bits, hy]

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
  cases hwok : armSelectExtWidthOk n
  · rw [hwok] at hc; cases hc
  · rw [hwok, if_not_true_eq] at hc
    have hn : n ∈ [8, 16, 32, 64] := by
      simpa [armSelectExtWidthOk, List.contains_eq_mem] using hwok
    have hn64 := mem_armWidths_le_64 hn
    have hnw := mem_armWidths_le_armWidth hn
    cases ra with
    | SP => cases hc
    | reg x =>
      cases rb with
      | SP => cases hc
      | reg y =>
        cases rd with
        | SP => cases hc
        | reg d =>
          dsimp only [armRegX?] at hc
          have hx : (s.regs.getXReg x).toBitVec.setWidth n = va := hra.2
          have hy : (s.regs.getXReg y).toBitVec.setWidth n = vb := hrb.2
          cases pc with
          | vec v => exact v.elim
          | imm b =>
            have hb : b = vc := hpc; subst hb
            dsimp only at hc
            have h1w : (1#(armWidthOf n).bits).setWidth n = 1#n := by
              rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide
            by_cases hct : (if b then opFirst else !opFirst) = true
            · simp only [hct, ↓reduceIte] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              have hres : (if b then (if opFirst then op.eval vb else va)
                  else (if opFirst then va else op.eval vb)) = op.eval vb := by
                cases b <;> cases opFirst <;> first | rfl | cases hct
              rw [hres]
              refine armWrDst_of_eq hn64 d (armSelectExtConstTrue_wp op (armWidthOf n) d y s) ?_ ?_
              · cases op <;> rw [BitVec.setWidth_setWidth_of_le _ hn64]
                · rw [BitVec.setWidth_add _ _ hnw, BitVec.setWidth_setWidth_of_le _ hnw, hy, h1w]
                  rfl
                · rw [BitVec.setWidth_not hnw, BitVec.setWidth_setWidth_of_le _ hnw, hy]; rfl
              · intro hn32; subst hn32; cases op <;> simp [armWidthOf, ArmCondSelExtOp.eval, hy]
            · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hc
              rcases Option.some.inj hc with ⟨rfl, rfl⟩
              rw [emitClean_cons, emitClean_nil]
              have hres : (if b then (if opFirst then op.eval vb else va)
                  else (if opFirst then va else op.eval vb)) = va := by
                cases b <;> cases opFirst <;> first | rfl | exact absurd rfl hct
              rw [hres]
              exact armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d x s)
                (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
                  hx])
                (fun hn32 => by subst hn32; simp [armWidthOf, hx])
          | flag cond =>
            dsimp only at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
            rw [emitClean_cons, emitClean_nil]
            have hpc' : cond.interp s.status = vc := hpc
            have hcnd : (if opFirst then armNegCond cond else cond).interp s.status =
                if opFirst then !vc else vc := by cases opFirst <;> simp [armNegCond_interp, hpc']
            refine armWp_mono (armSelectExtInstr_wp op (armWidthOf n) d x y
              (if opFirst then armNegCond cond else cond) s) ?_
            rintro _ rfl
            exact ⟨armSelectExt_gprHoldsZ s hn hx hy hcnd, rfl,
              frame_wr d _ List.mem_cons_self maskNone⟩
          | gpr rc => cases rc with
            | SP => cases hc
            | reg rc =>
              dsimp only at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
              have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vc.toNat := hpc
              let st1 := StatusFlags.from_result
                ((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32) { c := false, v := false }
              rw [emitClean_cons]
              refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = { s with status := st1 })
                fun {_} p next jmp Q hk => by
                  simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_one, RegWidth.bits,
                    MemWidth.bits]
                  exact hk _ rfl) ?_
              rintro _ rfl; simp only [emitClean_cons, emitClean_nil]
              have hne1 : ArmCond.ne.interp st1 = vc := ne_of_tstBit0 hrc
              have hcnd : (if opFirst then armNegCond .ne else .ne).interp st1 =
                  if opFirst then !vc else vc := by cases opFirst <;> simp [armNegCond_interp, hne1]
              refine armWp_mono (armSelectExtInstr_wp op (armWidthOf n) d x y
                  (if opFirst then armNegCond .ne else .ne) { s with status := st1 }) ?_
              rintro _ rfl
              have hgz := armSelectExt_gprHoldsZ (op := op) (d := d) (x := x) (y := y)
                { s with status := st1 } hn hx hy hcnd
              exact ⟨hgz, rfl,
                armFrame_nzcv fun r hr =>
                  get_wr_of_ne { s with status := st1 } d _ r fun e => hr (e ▸ List.mem_cons_self)⟩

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
    fun _ hs => ⟨⟨hs.1.holds, fun hn32 _ => hs.1.2 hn32, hs.2.1⟩, hs.2.2⟩)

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

private theorem armRegX?_eq {r : Reg} {x : XReg} (h : armRegX? r = some x) : r = .reg x := by
  cases r with | reg _ => exact congrArg XRegOrSp.reg (Option.some.inj h) | SP => cases h

private theorem armShiftWidth?_bits {w : Nat} {rw : RegWidth} (h : armShiftWidth? w = some rw) :
    w = rw.bits := by
  rcases armShiftWidth?_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem armShiftedInvBitwise?_clob_none {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, clob)) :
    clob = maskNone := by
  rcases emitCleanPair_eq_some.mp h with ⟨_, hraw, _⟩
  rcases Option.map_eq_some_iff.mp hraw with ⟨_, _, hpair⟩
  cases hpair; rfl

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

private theorem armShiftedInvBitwiseIns_eq_some {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg} {insList : List Instr}
    (hinsList : armShiftedInvBitwiseIns w c ra rb sh k rd = some insList) :
    ∃ rw op d a b,
      k < w ∧ armShiftWidth? w = some rw ∧ armInvBitwiseOfOpCode? c = some op ∧
      rd = .reg d ∧ ra = .reg a ∧ rb = .reg b ∧
      insList = [armInvBitwiseInstrI op rw d a b sh k] := by
  dsimp only [armShiftedInvBitwiseIns] at hinsList
  cases hklt : Nat.blt k w
  · rw [hklt] at hinsList; cases hinsList
  · rw [hklt, if_not_true_eq] at hinsList
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hinsList; cases hinsList
    | some rw =>
      rw [hw] at hinsList
      cases hop : armInvBitwiseOfOpCode? c with
      | none => rw [hop] at hinsList; cases hinsList
      | some op =>
        rw [hop] at hinsList
        cases hrd : armRegX? rd with
        | none => rw [hrd] at hinsList; cases hinsList
        | some d =>
          rw [hrd] at hinsList
          cases hra : armRegX? ra with
          | none => rw [hra] at hinsList; cases hinsList
          | some a =>
            rw [hra] at hinsList
            cases hrb : armRegX? rb with
            | none => rw [hrb] at hinsList; cases hinsList
            | some b =>
              rw [hrb] at hinsList; cases Option.some.inj hinsList
              exact ⟨rw, op, d, a, b, Nat.blt_eq.mp hklt, rfl, rfl, armRegX?_eq hrd,
                armRegX?_eq hra, armRegX?_eq hrb, rfl⟩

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
  rcases emitCleanPair_eq_some.mp h with ⟨raw, hraw, rfl⟩
  rcases Option.map_eq_some_iff.mp hraw with ⟨insList, hinsList, hpair⟩
  cases hpair
  rcases armShiftedInvBitwiseIns_eq_some hinsList with
    ⟨rw, op, d, a, b, hk, hw, hop, hrd, hra, hrb, rfl⟩
  exact ⟨rw, op, d, a, b, hk, hw, hop, hrd, hra, hrb, rfl, rfl⟩

private theorem armInvBitwiseDir_wp [Host] (op : ArmInvBitwiseOp) (rw : RegWidth)
    (rd ra rb : XReg) (sh : ArmShiftOp) (k : Nat) (hk : k < rw.bits) (s : MachineData) :
    _root_.Program.wp [armInvBitwiseDirI op rw rd ra rb sh k]
      (fun s' =>
        let va := (s.regs.getXReg ra).toBitVec.setWidth rw.bits
        let vb := sh.eval ((s.regs.getXReg rb).toBitVec.setWidth rw.bits) k
        s' = wr s rd ((op.eval va vb).setWidth 64))
      (fun _ _ => False) s := by
  have hs := fun p => armShiftRegExpr_interp rw rb sh k hk s.regs p
  cases op <;> cases rw <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      have hsp := hs p
      dsimp only [armInvBitwiseDirI, armInvBitwiseInstrI, RegWidth.bits, MemWidth.bits] at hsp ⊢
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits] at hsp ⊢
      rw [hsp]; exact hk' _ (by simp [wr, ArmInvBitwiseOp.eval, RegWidth.bits, MemWidth.bits])

theorem armInvBitwiseOfOpCode_wp_of {w : Nat}
    {c : OpCode [.bits w, .bits w] [.bits w]} {op : ArmInvBitwiseOp}
    (hc : armInvBitwiseOfOpCode? c = some op)
    {va vb : BitVec w} {post : BitVec w → Prop}
    (hp : post (op.eval va vb)) :
    c.wp (va, ~~~vb, ()) (fun (res, ()) => post res) := by
  have heq : (c = .and (.bits w) ∧ op = .bic) ∨ (c = .or (.bits w) ∧ op = .orn) ∨
      (c = .xor (.bits w) ∧ op = .eon) := by
    apply Classical.byContradiction; intro h
    cases c with
    | and _ => cases hc; exact h (Or.inl ⟨rfl, rfl⟩)
    | or  _ => cases hc; exact h (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | xor _ => cases hc; exact h (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | _ => exact Option.some_ne_none _ hc.symm
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hp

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
    ⟨rw, op', d, a, b, hk, hw, hop', rfl, rfl, rfl, rfl, rfl⟩
  rw [hop] at hop'; injection hop' with hopEq; subst hopEq
  have hbits := armShiftWidth?_bits hw; subst hbits
  have hw64 : rw.bits ≤ 64 := by cases rw <;> decide
  have hva : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
  have hvb : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
  have hdir := armInvBitwiseDir_wp op rw d a b sh k hk s
  simp only [hva, hvb] at hdir
  exact armWrDst_of_eq hw64 d hdir
    (setWidth_setWidth64_eq hw64 (op.eval va (sh.eval vb k))) (fun _ => rfl)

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
  rcases armShiftedInvBitwise?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono
    (@armShiftedInvBitwise_wp h w c op ra rb sh k rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  exact ⟨⟨armInvBitwiseOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res) hs.1.holds,
    hs.2.1, hs.2.2⟩, hs.2.2⟩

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
  rcases armShiftedInvBitwise?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono
    (@armShiftedInvBitwise_wp h 32 c op ra rb sh k rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  exact ⟨⟨armInvBitwiseOfOpCode_wp_of hop
    (post := fun res => armMach.getGpr s' rd = res.setWidth 64) hs.1.zero32,
    hs.2.1, hs.2.2⟩, hs.2.2⟩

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
  rcases armShiftedInvBitwise?_eq_some hins with ⟨_, op, _, _, _, _, _, hop, _, _, _, _, _⟩
  apply armFallsTo_of_wp
  refine armWp_mono
    (@armShiftedInvBitwise_wp h w c op ra rb .lsl 0 rd dirs clob hins hop s va vb ha hb) ?_
  intro s' hs
  have hhold := hs.1
  dsimp only [ArmShiftOp.eval] at hhold; rw [BitVec.shiftLeft_zero] at hhold
  exact ⟨⟨armInvBitwiseOfOpCode_wp_of hop
    (post := fun res => GprHolds (armMach.getGpr s' rd) (.bits w) res ∧
      (w = 32 → armZeroUpper32InvBitwise = true → armMach.getGpr s' rd = res.setWidth 64))
    ⟨hhold.holds, fun h32 _ => by subst h32; exact hhold.zero32⟩, hs.2.1⟩, hs.2.2⟩

end InvBitwise

/-! ## 3. Shifted `TST` (`ANDS_s`) & Shifted / Negated `CMN` (`ADDS_s` / `ADDS_e`) Correctness -/

section ShiftedTestCmn

private theorem flagCmpOk_from_result_zero {s : MachineData} {w : Nat}
    {x : BitVec w} (hzero : s.status.z = (x == 0#w)) :
    FlagCmpOk armMach armGpr s x 0#w true := by
  intro co cnd ho hco
  obtain rfl := Option.some.inj hco
  cases co <;> first
    | exact absurd ho (by decide)
    | (dsimp only [armCmpCond, ArmCond.interp, ArmCond.toKraken, CondCode.interp, CmpOp.evalBits]
       rw [hzero]; by_cases hx : x = 0#w <;> simp [hx])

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
  rw [emitClean_cons, emitClean_nil]
  have hs := fun p => armShiftRegExpr_interp rw shiftR sh k hk s.regs p
  cases rw <;>
    exact armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      have hsp := hs p
      dsimp only [armShiftedTestInstrI, armIselInsI, RegWidth.bits, MemWidth.bits] at hsp ⊢
      simp only [t_step_simp, Reg64s.setRegOrZr_xzr, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq] at hsp ⊢
      rw [hsp]; exact hk' _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
      (fun _ hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)

theorem armShiftedTest_noLab {neg : Bool} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {dirs : List Directive} {clob : FlagMask}
    (h : armShiftedTest? neg w ra rb sh k lhsShift dst = some (dirs, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ dirs :=
  emitCleanPair_noLab h l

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
    dsimp only [armCmpFinish] at hfin
    by_cases hcf : (cf == cond) = true
    · simp only [hcf, ↓reduceIte] at hfin
      have heq : cf = cond := beq_iff_eq.mp hcf; subst heq
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      refine armWp_mono hcmp ?_; intro sx hsx
      exact ⟨by change cf.interp sx.status = res; rw [hsx.1]; exact hres,
        (fun _ h => nomatch h), hsx.1, hsx.2.1, hsx.2.2⟩
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hfin; cases hfin
  | gpr r => cases r with
    | SP => cases hfin
    | reg d =>
      rcases Option.some.inj hfin with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_cons, emitClean_nil]
      refine armWp_cons (by simpa [emitClean_cons, emitClean_nil] using hcmp) ?_
      intro sx hsx
      refine armWp_mono (armCset64_wp d cond sx) ?_; rintro _ rfl
      have hcc : cond.interp sx.status = res := by rw [hsx.1]; exact hres
      have habi : AbiGprHolds (armMach.getGpr (wr sx d
          (BitVec.ofNat 64 (cond.interp sx.status).toNat)) (.reg d)) .bool res := by
        simp only [AbiGprHolds, get_wr_same, hcc]
      refine ⟨habi.toGprHolds, (fun _ h => by cases h; exact habi), hsx.1, hsx.2.1,
        armFrame_nzcv fun r hr => ?_⟩
      rw [get_wr_of_ne sx d _ r (fun e => hr (e ▸ List.mem_cons_self))]
      exact hsx.2.2.1 r (fun hm => hr (List.mem_cons_of_mem _ hm))

private theorem armShiftedTestCondOut_eq {neg : Bool} {w : Nat}
    {dst : PDst Reg Empty ArmCond .bool} {cnd : ArmCond}
    (h : armShiftedTestCondOut neg w dst = some cnd) :
    cnd = if neg then .ne else .eq := by
  dsimp only [armShiftedTestCondOut] at h
  cases hbw : (w == 32 || w == 64)
  · rw [hbw] at h; cases h
  · rw [hbw, if_not_true_eq] at h
    cases dst with
    | vec v => exact v.elim
    | gpr r => cases r with | SP => cases h | reg _ => exact (Option.some.inj h).symm
    | flag cf =>
      by_cases hcf : (cf == if neg then ArmCond.ne else ArmCond.eq) = true
      · simp only [hcf, ↓reduceIte] at h; exact (Option.some.inj h).symm
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h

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
  let _ := hw
  have hres : (if neg then ArmCond.ne else ArmCond.eq).interp
      (StatusFlags.from_result x { c := false, v := false }) =
      (if neg then CmpOp.ne else CmpOp.eq).evalBits x 0#w := by
    cases neg <;>
      dsimp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp,
        StatusFlags.from_result, CmpOp.evalBits] <;>
      (by_cases hx : x = 0#w <;> simp [hx])
  refine armWp_mono (armCmnFinishCond_wp htst hres hfin) fun s' hs => ?_
  refine ⟨hs.1, hs.2.1, fun hcnd => ?_,
    flagCmpOk_from_result_zero (by simp [hs.2.2.1, StatusFlags.from_result]),
    hs.2.2.2.1, hs.2.2.2.2⟩
  rw [armShiftedTestCondOut_eq hcnd]; dsimp only [Machine.evalCond, armMach]
  rw [hs.2.2.1]; exact hres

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
  cases hklt : Nat.blt k w
  · rw [hklt] at hci; cases hci
  · rw [hklt, if_not_true_eq] at hci
    have hk : k < w := Nat.blt_eq.mp hklt
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hci; cases hci
    | some rw =>
      rw [hw] at hci
      cases hra : armRegX? ra with
      | none => rw [hra] at hci; cases hci
      | some a =>
        rw [hra] at hci
        cases hrb : armRegX? rb with
        | none => rw [hrb] at hci; cases hci
        | some b =>
          rw [hrb] at hci
          obtain rfl := armRegX?_eq hra; obtain rfl := armRegX?_eq hrb
          have hbits := armShiftWidth?_bits hw; subst hbits
          have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by
            cases rw <;> simp [RegWidth.bits, MemWidth.bits]
          have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
          have hb' : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
          cases lhsShift
          · simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
            have hwp := armShiftedTestFinish_wp hw3264 (armShiftedTestInstr_wp rw a b sh k hk s) hci
            rwa [ha', hb'] at hwp
          · simp only [↓reduceIte] at hci ⊢
            have hwp := armShiftedTestFinish_wp hw3264 (armShiftedTestInstr_wp rw b a sh k hk s) hci
            rwa [hb', ha', BitVec.and_comm] at hwp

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
  exact armFallsTo_of_wp (armWp_mono (armShiftedTest_wp hins ha hb) fun _ hs =>
    ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩, hs.2.2.2.2.2⟩)

/-! ### `CMN` (`ADDS_s` & `ADDS_e`) Lemmas & Specs -/

private theorem bv_msb_eq_decide_toInt_lt_zero {w : Nat} (z : BitVec w) :
    z.msb = decide (z.toInt < 0) := by
  cases hm : z.msb
  · have hge : ¬(z.toInt < 0) := by
      simp only [BitVec.toInt_eq_msb_cond, hm, Bool.false_eq_true, ↓reduceIte]
      exact Int.not_lt.mpr (Int.natCast_nonneg z.toNat)
    exact (decide_eq_false hge).symm
  · have hlt : z.toInt < 0 := by
      simp only [BitVec.toInt_eq_msb_cond, hm, ↓reduceIte]
      exact Int.sub_neg_of_lt (Int.ofNat_lt.mpr z.isLt)
    exact (decide_eq_true hlt).symm

theorem armCmnZeroCond_adds {w : Nat} (hw : w = 32 ∨ w = 64) {o : CmpOp} {cond : ArmCond}
    (hc : armCmnZeroCond? o = some cond) (x y : BitVec w) :
    cond.interp (StatusFlags.adds (x + y) x y) = o.evalBits (x + y) 0#w := by
  let _ := hw
  have hzero_eq : ∀ z : BitVec w, (z == 0#w) = decide (z = 0#w) := fun z => by
    by_cases h : z = 0#w <;> simp [h]
  have hzero_ule : ∀ z : BitVec w, (z == 0#w) = z.ule 0#w := fun z => by
    simp only [BitVec.ule]
    by_cases h : z.toNat = 0
    · have hz : z = 0#w := BitVec.eq_of_toNat_eq (by simpa using h); simp [hz]
    · have hne : z ≠ 0#w := fun e => h (by simp [e])
      have hgt : ¬(z.toNat ≤ (0#w).toNat) := fun hle => h (Nat.le_zero.mp (by simpa using hle))
      rw [beq_false_of_ne hne, decide_eq_false hgt]
  have hzero_ugt : ∀ z : BitVec w, (!(z == 0#w)) = (0#w).ult z := fun z => by
    simp only [BitVec.ult]
    by_cases h : z.toNat = 0
    · have hz : z = 0#w := BitVec.eq_of_toNat_eq (by simpa using h); simp [hz]
    · have hne : z ≠ 0#w := fun e => h (by simp [e])
      have hpos : (0#w).toNat < z.toNat := by simpa using Nat.pos_of_ne_zero h
      rw [beq_false_of_ne hne, Bool.not_false, decide_eq_true hpos]
  cases o <;> dsimp only [armCmnZeroCond?] at hc <;> cases hc <;>
    dsimp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
      StatusFlags.from_result, CmpOp.evalBits]
  · exact hzero_eq (x + y)
  · simp [hzero_eq]
  · exact hzero_ule (x + y)
  · exact hzero_ugt (x + y)
  · simp only [BitVec.slt, BitVec.toInt_zero]; exact bv_msb_eq_decide_toInt_lt_zero (x + y)
  · simp only [BitVec.sle, BitVec.toInt_zero]
    rw [bv_msb_eq_decide_toInt_lt_zero (x + y), ← decide_not]
    exact decide_eq_decide.mpr Int.not_lt

/-- Exact equivalence between `StatusFlags.adds (x + k) x k` and
`StatusFlags.subs (x - (-k)) x (-k)` for all `k ≠ 0` and `k ≠ intMin w` (`w ≥ 32`). -/
theorem adds_eq_subs_neg_exact {w : Nat} (hw : 32 ≤ w) (x k : BitVec w)
    (hk0 : k ≠ 0#w) (hkmin : k ≠ BitVec.intMin w) :
    StatusFlags.adds (x + k) x k = StatusFlags.subs (x - (-k)) x (-k) := by
  let _ := hw
  have hkpos : 0 < k.toNat := Nat.pos_of_ne_zero fun h =>
    hk0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hres : x + k = x - (-k) := by rw [BitVec.sub_neg]
  have hnknat : (-k).toNat = 2 ^ w - k.toNat := by
    rw [BitVec.toNat_neg]; exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pow_pos (by decide)) hkpos)
  have hpow_ne0 : ((2 ^ w : Nat) : Int) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have hsub_rhs : (x.toNat : Int) - ((2 ^ w - k.toNat : Nat) : Int) =
      (x.toNat : Int) + (k.toNat : Int) - ((2 ^ w : Nat) : Int) := by
    rw [Int.ofNat_sub (Nat.le_of_lt k.isLt), Int.sub_eq_add_neg, Int.neg_sub,
      Int.sub_eq_add_neg, Int.add_comm ((k.toNat : Int)), ← Int.add_assoc,
      Int.add_right_comm, ← Int.sub_eq_add_neg]
  have hc : ((x + k).unsigned != x.unsigned + k.unsigned) =
      ((x - (-k)).unsigned == x.unsigned - (-k).unsigned) := by
    rw [← hres]; simp only [BitVec.unsigned, BitVec.toNat_add, hnknat]
    by_cases hsum : x.toNat + k.toNat < 2 ^ w
    · rw [Nat.mod_eq_of_lt hsum, Int.natCast_add, bne_self_eq_false, hsub_rhs]
      symm; apply beq_false_of_ne; intro h
      have h0 : ((2 ^ w : Nat) : Int) = 0 := by
        have := Int.sub_eq_zero.mpr h; rwa [Int.sub_sub_self] at this
      exact hpow_ne0 h0
    · have hq : 2 ^ w ≤ x.toNat + k.toNat := Nat.le_of_not_lt hsum
      have hlt2 : x.toNat + k.toNat - 2 ^ w < 2 ^ w := by
        have := Nat.add_lt_add x.isLt k.isLt
        rw [← Nat.two_mul] at this
        exact Nat.sub_lt_left_of_lt_add hq (by rwa [Nat.two_mul] at this)
      have hm : (x.toNat + k.toNat) % 2 ^ w = x.toNat + k.toNat - 2 ^ w := by
        rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt hlt2]
      rw [hm, Int.ofNat_sub hq, Int.natCast_add, hsub_rhs, beq_self_eq_true]
      apply bne_iff_ne.mpr; intro h
      have h0 : ((2 ^ w : Nat) : Int) = 0 := by
        have := Int.sub_eq_zero.mpr h.symm; rwa [Int.sub_sub_self] at this
      exact hpow_ne0 h0
  have hk_neg_signed : (-k).signed = -k.signed := BitVec.toInt_neg_of_ne_intMin hkmin
  have hv : ((x + k).signed != x.signed + k.signed) =
      ((x - (-k)).signed != x.signed - (-k).signed) := by
    rw [← hres, hk_neg_signed, Int.sub_neg]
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
  rw [emitClean_cons, emitClean_nil]
  have hs := fun p => armShiftRegExpr_interp rw shiftR sh k hk s.regs p
  cases rw <;>
    exact armWp_mono (armStatusScratch_after (armDirFallsTo_wp fun {_} p next jmp Q hk' => by
      have hsp := hs p
      dsimp only [armShiftedCmnInstrI, armIselInsI, RegWidth.bits, MemWidth.bits] at hsp ⊢
      simp only [t_step_simp, Reg64s.setRegOrZr_xzr, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq] at hsp ⊢
      rw [hsp]; exact hk' _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone))
      (fun _ hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)

private theorem armShiftedCmnNegIns_eq_some {o : CmpOp} {w : Nat} {ra rb : Reg}
    {sh : ArmShiftOp} {k : Nat} {lhsShiftNeg : Bool} {dst : PDst Reg Empty ArmCond .bool}
    {ci : List Instr} {clob : FlagMask}
    (hci : armShiftedCmnNegIns o w ra rb sh k lhsShiftNeg dst = some (ci, clob)) :
    ∃ rw a b, k < w ∧ armShiftWidth? w = some rw ∧ ra = .reg a ∧ rb = .reg b ∧
      armCmpFinish
        (armShiftedCmnInstrI rw (if lhsShiftNeg then b else a) (if lhsShiftNeg then a else b) sh k)
        (armCmpCond (if lhsShiftNeg then o.swap else o)) dst = some (ci, clob) := by
  dsimp only [armShiftedCmnNegIns] at hci
  cases hklt : Nat.blt k w
  · rw [hklt] at hci; cases hci
  · rw [hklt, if_not_true_eq] at hci
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hci; cases hci
    | some rw =>
      rw [hw] at hci
      cases hra : armRegX? ra with
      | none => rw [hra] at hci; cases hci
      | some a =>
        rw [hra] at hci
        cases hrb : armRegX? rb with
        | none => rw [hrb] at hci; cases hci
        | some b =>
          rw [hrb] at hci
          refine ⟨rw, a, b, Nat.blt_eq.mp hklt, rfl, armRegX?_eq hra, armRegX?_eq hrb, ?_⟩
          cases lhsShiftNeg <;> exact hci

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
  cases hklt : Nat.blt k w
  · rw [hklt] at hci; cases hci
  · rw [hklt, if_not_true_eq] at hci
    have hk : k < w := Nat.blt_eq.mp hklt
    cases hw : armShiftWidth? w with
    | none => rw [hw] at hci; cases hci
    | some rw =>
      rw [hw] at hci
      cases hco : armCmnZeroCond? o with
      | none => rw [hco] at hci; cases hci
      | some cond =>
        rw [hco] at hci
        cases hra : armRegX? ra with
        | none => rw [hra] at hci; cases hci
        | some a =>
          rw [hra] at hci
          cases hrb : armRegX? rb with
          | none => rw [hrb] at hci; cases hci
          | some b =>
            rw [hrb] at hci
            obtain rfl := armRegX?_eq hra; obtain rfl := armRegX?_eq hrb
            have hbits := armShiftWidth?_bits hw; subst hbits
            have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by
              cases rw <;> simp [RegWidth.bits, MemWidth.bits]
            have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
            have hb' : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
            cases lhsShift
            · simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
              have hcmp := armShiftedCmnInstr_wp rw a b sh k hk s; rw [ha', hb'] at hcmp
              have hwp := armCmnFinishCond_wp hcmp
                (armCmnZeroCond_adds hw3264 hco va (sh.eval vb k)) hci
              exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
                ⟨⟨hs.1, hs.2.1, flagCmpOk_from_result_zero
                  (by simp [hs.2.2.1, StatusFlags.adds, StatusFlags.from_result]),
                  hs.2.2.2.1⟩, hs.2.2.2.2⟩)
            · simp only [↓reduceIte] at hci ⊢
              have hcmp := armShiftedCmnInstr_wp rw b a sh k hk s; rw [hb', ha'] at hcmp
              have hwp := armCmnFinishCond_wp hcmp
                (armCmnZeroCond_adds hw3264 hco vb (sh.eval va k)) hci
              rw [BitVec.add_comm vb (sh.eval va k)] at hwp
              exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
                ⟨⟨hs.1, hs.2.1, flagCmpOk_from_result_zero
                  (by simp [hs.2.2.1, StatusFlags.adds, StatusFlags.from_result, BitVec.add_comm]),
                  hs.2.2.2.1⟩, hs.2.2.2.2⟩)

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
    (dsimp only [armCmpCond, ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.adds,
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
  rcases armShiftedCmnNegIns_eq_some hci with ⟨rw, a, b, hk, hw, rfl, rfl, hfin⟩
  have hoSwap : o.swap = .eq ∨ o.swap = .ne := by rcases ho with rfl | rfl <;> decide
  have hbits := armShiftWidth?_bits hw; subst hbits
  have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
  have hb' : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
  cases lhsShiftNeg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfin ⊢
    have hcmp := armShiftedCmnInstr_wp rw a b sh k hk s; rw [ha', hb'] at hcmp
    have hwp := armCmnFinishCond_wp hcmp (eqNe_adds_eq_cmp ho va (sh.eval vb k)) hfin
    exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
      ⟨⟨hs.1, hs.2.1, hs.2.2.2.1⟩, hs.2.2.2.2⟩)
  · simp only [↓reduceIte] at hfin ⊢
    have hcmp := armShiftedCmnInstr_wp rw b a sh k hk s; rw [hb', ha'] at hcmp
    have hwp := armCmnFinishCond_wp hcmp
      (by rw [eqNe_adds_eq_cmp hoSwap vb (sh.eval va k), CmpOp.swap_evalBits]) hfin
    exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
      ⟨⟨hs.1, hs.2.1, hs.2.2.2.1⟩, hs.2.2.2.2⟩)

private theorem armShiftedCmnNegFlagsOut_eq {o : CmpOp} {w : Nat} {lhsShift : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (h : armShiftedCmnNegFlagsOut o w lhsShift dst = some lf) : lf = !lhsShift := by
  dsimp only [armShiftedCmnNegFlagsOut, armShiftedCmpFlagsOut] at h
  cases hbw : (w == 32 || w == 64)
  · rw [hbw] at h; cases h
  · rw [hbw, if_not_true_eq] at h
    cases dst with
    | vec v => exact v.elim
    | gpr r => cases r with | SP => cases h | reg _ => exact (Option.some.inj h).symm
    | flag cf =>
      by_cases hcf : (cf == armCmpCond (if lhsShift then o.swap else o)) = true
      · simp only [hcf] at h; exact (Option.some.inj h).symm
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h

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
  rcases armShiftedCmnNegIns_eq_some hci with ⟨rw, a, b, hk, hw, rfl, rfl, hfin⟩
  have hbits := armShiftWidth?_bits hw; subst hbits
  have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by cases rw <;> simp [RegWidth.bits, MemWidth.bits]
  have hle32 : 32 ≤ rw.bits := by cases rw <;> decide
  have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
  have hb' : (s.regs.getXReg b).toBitVec.setWidth rw.bits = vb := hb.2
  cases lhsShiftNeg
  · simp only [Bool.false_eq_true, ↓reduceIte] at hfin hs0 hsMin ⊢
    have hcmp : _root_.Program.wp (emitClean [armShiftedCmnInstrI rw a b sh k])
        (fun sx =>
          sx.status = StatusFlags.subs (va - -(sh.eval vb k)) va (-(sh.eval vb k)) ∧
          sx.dmem = s.dmem ∧
          armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s :=
      armWp_mono (armShiftedCmnInstr_wp rw a b sh k hk s) fun _ hsx => by
        have hst := hsx.1
        rw [ha', hb', adds_eq_subs_neg_exact hle32 va (sh.eval vb k) hs0 hsMin] at hst
        exact ⟨hst, hsx.2.1, hsx.2.2⟩
    have hwp := armCmpFinish_wp hw3264 hcmp (armCmpCond_subs hw3264 o va (-(sh.eval vb k))) hfin
    exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
      ⟨⟨hs.1, hs.2.1, fun hfl => by rw [armShiftedCmnNegFlagsOut_eq hfl]; exact hs.2.2.1,
        hs.2.2.2.1⟩, hs.2.2.2.2⟩)
  · simp only [↓reduceIte] at hfin hs0 hsMin ⊢
    have hcmp : _root_.Program.wp (emitClean [armShiftedCmnInstrI rw b a sh k])
        (fun sx =>
          sx.status = StatusFlags.subs (vb - -(sh.eval va k)) vb (-(sh.eval va k)) ∧
          sx.dmem = s.dmem ∧
          armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s :=
      armWp_mono (armShiftedCmnInstr_wp rw b a sh k hk s) fun _ hsx => by
        have hst := hsx.1
        rw [hb', ha', adds_eq_subs_neg_exact hle32 vb (sh.eval va k) hs0 hsMin] at hst
        exact ⟨hst, hsx.2.1, hsx.2.2⟩
    have hwp := armCmpFinish_wp hw3264 hcmp
      (by rw [armCmpCond_subs hw3264, CmpOp.swap_evalBits]) hfin
    exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
      ⟨⟨hs.1, hs.2.1, fun hfl => by rw [armShiftedCmnNegFlagsOut_eq hfl]; exact hs.2.2.1,
        hs.2.2.2.1⟩, hs.2.2.2.2⟩)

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
  dsimp only [ArmShiftOp.eval] at hr; simp only [BitVec.shiftLeft_zero] at hr; exact hr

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
  dsimp only [ArmShiftOp.eval] at hr; simp only [BitVec.shiftLeft_zero] at hr; exact hr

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
    (fun _ hs => ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩)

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
  | none => rw [hw] at hci; cases hci
  | some rw =>
    rw [hw] at hci
    cases hco : armCmnZeroCond? o with
    | none => rw [hco] at hci; cases hci
    | some cond =>
      rw [hco] at hci
      cases hra : armRegX? ra with
      | none => rw [hra] at hci; cases hci
      | some a =>
        rw [hra] at hci
        cases hei : armImm12? c with
        | none => rw [hei] at hci; cases hci
        | some ei =>
          rw [hei] at hci
          obtain rfl := armRegX?_eq hra
          have hbits := armShiftWidth?_bits hw; subst hbits
          have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by
            cases rw <;> simp [RegWidth.bits, MemWidth.bits]
          have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
          have hcmp := armCmnImmInstr_wp hw3264 rw rfl a c ei hei s; rw [ha'] at hcmp
          have hwp := armCmnFinishCond_wp hcmp (armCmnZeroCond_adds hw3264 hco va c) hci
          exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
            ⟨⟨hs.1, hs.2.1, flagCmpOk_from_result_zero
              (by simp [hs.2.2.1, StatusFlags.adds, StatusFlags.from_result]),
              hs.2.2.2.1⟩, hs.2.2.2.2⟩)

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
  | none => rw [hw] at hci; cases hci
  | some rw =>
    rw [hw] at hci
    cases hra : armRegX? ra with
    | none => rw [hra] at hci; cases hci
    | some a =>
      rw [hra] at hci
      cases hei : armImm12? c with
      | none => rw [hei] at hci; cases hci
      | some ei =>
        rw [hei] at hci
        obtain rfl := armRegX?_eq hra
        have hcLt : c.toNat < 16777216 := by
          dsimp only [armImm12?] at hei
          split at hei
          · rename_i h1; exact Nat.lt_trans (Nat.blt_eq.mp h1) (by decide)
          · split at hei
            · rename_i h2; simp only [Bool.and_eq_true, Nat.blt_eq] at h2; exact h2.1
            · cases hei
        have hbits := armShiftWidth?_bits hw; subst hbits
        have hw3264 : rw.bits = 32 ∨ rw.bits = 64 := by
          cases rw <;> simp [RegWidth.bits, MemWidth.bits]
        have hle32 : 32 ≤ rw.bits := by cases rw <;> decide
        have ha' : (s.regs.getXReg a).toBitVec.setWidth rw.bits = va := ha.2
        have hcmp : _root_.Program.wp (emitClean [armCmnImmInstrI rw a ei])
            (fun sx =>
              sx.status = StatusFlags.subs (va - -c) va (-c) ∧ sx.dmem = s.dmem ∧
              armMach.Frame armCondReads s sx armScratch [] maskNZCV) (fun _ _ => False) s :=
          armWp_mono (armCmnImmInstr_wp hw3264 rw rfl a c ei hei s) fun _ hsx => by
            have hst := hsx.1
            rw [ha', adds_eq_subs_neg hle32 va c hc0 hcLt] at hst
            exact ⟨hst, hsx.2.1, hsx.2.2⟩
        cases immFirst
        · simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
          have hwp := armCmpFinish_wp hw3264 hcmp (armCmpCond_subs hw3264 o va (-c)) hci
          exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
            ⟨⟨hs.1, hs.2.1, hs.2.2.2.1⟩, hs.2.2.2.2⟩)
        · simp only [↓reduceIte] at hci ⊢
          have hwp := armCmpFinish_wp hw3264 hcmp
            (by rw [armCmpCond_subs hw3264, CmpOp.swap_evalBits]) hci
          exact armFallsTo_of_wp (armWp_mono hwp fun _ hs =>
            ⟨⟨hs.1, hs.2.1, hs.2.2.2.1⟩, hs.2.2.2.2⟩)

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
  cases hwok : armSelectExtWidthOk n
  · rw [hwok] at h; cases h
  · rw [hwok, if_not_true_eq] at h
    cases hra : armRegX? ra with
    | none => rw [hra] at h; cases h
    | some x =>
      rw [hra] at h
      cases hrb : armRegX? rb with
      | none => rw [hrb] at h; cases h
      | some y =>
        rw [hrb] at h
        cases hrd : armRegX? rd with
        | none => rw [hrd] at h; cases h
        | some d =>
          rw [hrd] at h
          cases pc with
          | vec v => exact v.elim
          | imm b =>
            dsimp only at h
            by_cases hct : (if b then opFirst else !opFirst) = true
            · simp only [hct, ↓reduceIte] at h; rcases Option.some.inj h with ⟨rfl, rfl⟩
              exact (PureIns.single (armSelectExtConstTrueInstrI_pure op (armWidthOf n) d y)).mono
                (by decide)
            · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h
              rcases Option.some.inj h with ⟨rfl, rfl⟩
              exact (PureIns.single rfl).mono (by decide)
          | flag cond =>
            cases h
            exact (PureIns.single (armSelectExtInstrI_pure op (armWidthOf n) d x y _)).mono
              (by decide)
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
  rcases armShiftedInvBitwiseIns_eq_some h with ⟨rw, op, d, a, b, _, _, _, _, _, _, rfl⟩
  exact PureIns.single (armInvBitwiseInstrI_pure op rw d a b sh k)

theorem armShiftedInvBitwise_pure {w : Nat} {c : OpCode [.bits w, .bits w] [.bits w]}
    {ra rb : Reg} {sh : ArmShiftOp} {k : Nat} {rd : Reg} {dirs : List Directive} {cl : FlagMask}
    (h : armShiftedInvBitwise? w c ra rb sh k rd = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun _ _ hci => by
    rcases Option.map_eq_some_iff.mp hci with ⟨raw, hraw, hpair⟩
    cases hpair; exact armShiftedInvBitwiseIns_pure hraw)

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
    dsimp only [armCmpFinish] at h
    by_cases hcf : (c == cond) = true
    · simp only [hcf] at h; cases Option.some.inj h; exact (PureIns.single hc).mono (by decide)
    · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | gpr r => cases r with
    | SP => cases h
    | reg d => cases h; exact PureIns.two hc (armCset64I_pure d cond)

theorem armShiftedTest_pure {neg : Bool} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armShiftedTest? neg w ra rb sh k lhsShift dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun _ _ hci => by
    dsimp only [armShiftedTestIns] at hci
    cases hklt : Nat.blt k w
    · rw [hklt] at hci; cases hci
    · rw [hklt, if_not_true_eq] at hci
      cases hw : armShiftWidth? w <;> rw [hw] at hci; · cases hci
      cases hra : armRegX? ra <;> rw [hra] at hci; · cases hci
      cases hrb : armRegX? rb <;> rw [hrb] at hci; · cases hci
      exact armCmpFinish_pure_ext rfl hci)

theorem armShiftedCmnZero_pure {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShift : Bool} {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armShiftedCmnZero? o w ra rb sh k lhsShift dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun _ _ hci => by
    dsimp only [armShiftedCmnZeroIns] at hci
    cases hklt : Nat.blt k w
    · rw [hklt] at hci; cases hci
    · rw [hklt, if_not_true_eq] at hci
      cases hw : armShiftWidth? w <;> rw [hw] at hci; · cases hci
      cases hco : armCmnZeroCond? o <;> rw [hco] at hci; · cases hci
      cases hra : armRegX? ra <;> rw [hra] at hci; · cases hci
      cases hrb : armRegX? rb <;> rw [hrb] at hci; · cases hci
      exact armCmpFinish_pure_ext rfl hci)

theorem armShiftedCmnNeg_pure {o : CmpOp} {w : Nat} {ra rb : Reg} {sh : ArmShiftOp} {k : Nat}
    {lhsShiftNeg : Bool} {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive}
    {cl : FlagMask}
    (h : armShiftedCmnNeg? o w ra rb sh k lhsShiftNeg dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun _ _ hci => by
    rcases armShiftedCmnNegIns_eq_some hci with ⟨_, _, _, _, _, _, _, hfin⟩
    exact armCmpFinish_pure_ext rfl hfin)

theorem armCmnNeg_pure {o : CmpOp} {w : Nat} {ra rb : Reg} {lhsNeg : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armCmnNeg? o w ra rb lhsNeg dst = some (dirs, cl)) : PureB dirs :=
  armShiftedCmnNeg_pure h

theorem armCmnImmZero_pure {o : CmpOp} {w : Nat} {ra : Reg} {c : BitVec w}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armCmnImmZero? o w ra c dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun _ _ hci => by
    dsimp only [armCmnImmZeroIns] at hci
    cases hw : armShiftWidth? w <;> rw [hw] at hci; · cases hci
    cases hco : armCmnZeroCond? o <;> rw [hco] at hci; · cases hci
    cases hra : armRegX? ra <;> rw [hra] at hci; · cases hci
    cases hei : armImm12? c with
    | none => rw [hei] at hci; cases hci
    | some ei =>
      rw [hei] at hci
      exact armCmpFinish_pure_ext
        (by dsimp only [armCmnImmInstrI, armIselInsI, isPureInstr, isPureOp]
            exact armImm12?_pure hei) hci)

theorem armCmnImmNeg_pure {o : CmpOp} {w : Nat} {ra : Reg} {c : BitVec w} {immFirst : Bool}
    {dst : PDst Reg Empty ArmCond .bool} {dirs : List Directive} {cl : FlagMask}
    (h : armCmnImmNeg? o w ra c immFirst dst = some (dirs, cl)) : PureB dirs :=
  PureB.of_emitCleanPair h (fun _ _ hci => by
    dsimp only [armCmnImmNegIns] at hci
    cases hw : armShiftWidth? w <;> rw [hw] at hci; · cases hci
    cases hra : armRegX? ra <;> rw [hra] at hci; · cases hci
    cases hei : armImm12? c with
    | none => rw [hei] at hci; cases hci
    | some ei =>
      rw [hei] at hci
      exact armCmpFinish_pure_ext
        (by dsimp only [armCmnImmInstrI, armIselInsI, isPureInstr, isPureOp]
            exact armImm12?_pure hei) hci)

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
  cases op <;> cases rw <;> exact ⟨_, rfl, armExtOps_asmV2_roundtrip _ rfl⟩

/-- Every `armSelectExtConstTrueInstrI` (`ADD_e #1`, `ORN_s` `MVN`) encodes and decodes
soundly via `AsmV2`. -/
theorem armSelectExtConstTrueInstr_asmV2_roundtrip (op : ArmCondSelExtOp) (rw : RegWidth)
    (d y : XReg) :
    let ins := armSelectExtConstTrueInstrI op rw d y
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  cases op <;> cases rw <;> exact ⟨_, rfl, armExtOps_asmV2_roundtrip _ rfl⟩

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
  have h1 : ¬((k : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg k)
  have h2 : ¬((k : Int) ≥ (rw.bits : Int)) := Int.not_le.mpr (Int.ofNat_lt.mpr hk)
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
  rcases (by cases rw <;> exact ⟨_, rfl⟩ : ∃ r, findRow .ornSh rw = some r) with ⟨row, hf⟩
  obtain ⟨w32, hw⟩ := selectShiftReg_ok_exists .ornSh true rw (zr d rw) (zr a rw) b sh k hk row hf
  exact ⟨w32, hw, armExtOps_asmV2_roundtrip _ hw⟩

/-- Every shifted `TST` (`armShiftedTestInstrI`, `ANDS_s`) with `k < rw.bits` encodes and decodes
soundly via `AsmV2`. -/
theorem armShiftedTestInstr_asmV2_roundtrip (rw : RegWidth) (a b : XReg) (sh : ArmShiftOp)
    (k : Nat) (hk : k < rw.bits) :
    let ins := armShiftedTestInstrI rw a b sh k
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  rcases (by cases rw <;> exact ⟨_, rfl⟩ : ∃ r, findRow .andsSh rw = some r) with ⟨row, hf⟩
  obtain ⟨w32, hw⟩ := selectShiftReg_ok_exists .andsSh true rw (xzr rw) (zr a rw) b sh k hk row hf
  exact ⟨w32, hw, armExtOps_asmV2_roundtrip _ hw⟩

/-- Every shifted `CMN` (`armShiftedCmnInstrI`, `ADDS_s`) with `k < rw.bits` encodes and decodes
soundly via `AsmV2`. -/
theorem armShiftedCmnInstr_asmV2_roundtrip (rw : RegWidth) (a b : XReg) (sh : ArmShiftOp)
    (k : Nat) (hk : k < rw.bits) :
    let ins := armShiftedCmnInstrI rw a b sh k
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  rcases (by cases rw <;> exact ⟨_, rfl⟩ : ∃ r, findRow .addsSh rw = some r) with ⟨row, hf⟩
  obtain ⟨w32, hw⟩ := selectShiftReg_ok_exists .addsSh false rw (xzr rw) (zr a rw) b sh k hk row hf
  exact ⟨w32, hw, armExtOps_asmV2_roundtrip _ hw⟩

private theorem armCmnImm_encode_ok (rw : RegWidth) (a : XReg) (sh : ImmShift) (v : Nat)
    (hv : v < 4096) (row : ArmXmlRow) (hf : findRow .addsImm rw = some row) :
    ∃ w32, encodeInstr rNoneLbl rNonePool
      (armCmnImmInstrI rw a (.imm { imm := .int64 (Int64.ofNat v), shift := sh })) = .ok w32 := by
  have hv64 : v < 2 ^ 63 := Nat.lt_trans hv (by decide)
  have hif : (decide ((v : Int) < 0) || decide ((v : Int) ≥ Int.ofNat 4096)) = false := by
    have hge : ¬((v : Int) ≥ Int.ofNat 4096) := Int.not_le.mpr (Int.ofNat_lt.mpr hv)
    rw [Bool.or_eq_false_iff, decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg v)),
      decide_eq_false hge]
    exact ⟨rfl, rfl⟩
  refine ⟨packWord row [(.sh, immShiftCode sh), (.imm12, v),
    (.rn, regSpCode (.low (.reg a) rw)), (.rd, regZrCode (xzr rw))], ?_⟩
  dsimp only [encodeInstr, selectEncoding, armCmnImmInstrI, armIselInsI, selectAddSubE,
    resolveAddSubImm12, resolveUImm, evalConstInt, emitRow]
  simp only [Int64.toInt_ofNat_of_lt hv64, hif, Bool.false_eq_true, ↓reduceIte, hf,
    bind, Except.bind, Int.toNat_natCast]

/-- Every immediate `CMN` (`armCmnImmInstrI`, `ADDS_e`) from `armImm12?` encodes and decodes
soundly via `AsmV2`. -/
theorem armCmnImmInstr_asmV2_roundtrip {w : Nat} (rw : RegWidth) (a : XReg) (c : BitVec w)
    (ei : ExtOrImmReg) (hei : armImm12? c = some ei) :
    let ins := armCmnImmInstrI rw a ei
    ∃ w32, encodeInstr rNoneLbl rNonePool ins = .ok w32 ∧
      ∃ dec, decodeWord w32 = some dec ∧
        ArmMatchesKraken dec ins 0 (fun _ => none) (fun _ => none) := by
  rcases (by cases rw <;> exact ⟨_, rfl⟩ : ∃ r, findRow .addsImm rw = some r) with ⟨row, hf⟩
  have himm : ∃ w32, encodeInstr rNoneLbl rNonePool (armCmnImmInstrI rw a ei) = .ok w32 := by
    dsimp only [armImm12?] at hei
    split at hei
    · rename_i hlt; rcases Option.some.inj hei with rfl
      exact armCmnImm_encode_ok rw a .S0 c.toNat (Nat.blt_eq.mp hlt) row hf
    · split at hei
      · rename_i hand; rcases Option.some.inj hei with rfl
        simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hand
        exact armCmnImm_encode_ok rw a .S12 (c.toNat / 4096)
          (Nat.div_lt_of_lt_mul hand.1) row hf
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
