module

public import LeanQbe.T.IselStepAttr
public import LeanQbe.T.Arm64.Base

/-!
# AArch64 `@[scoped isel_step]` Rules, `Operation.interp` Projections, & `isel_arm_frame`

Centralizes AArch64 backend proof automation over `LeanQbe.T.Arm64.Base` (modeled on
`LeanQbe.T.Amd64.IselStepRules`):
1. Shared `armMach.Frame` combinators (`armFrame_maskAll`, `armFrame_upd_regs`, `armFrame_nzcv`,
   `armFrame_status_eq`, `armFrame_wr`, `arm_wp_step_last`).
2. Zero-`congr_eq` `Operation.interp` `rfl` projection pack (`op_interp_*`) and memory/SP-alignment
   `Effects.All` equivalences (`loadAll_iff`, `storeAll_iff`, `checkSP_any_eq`).
3. `armDirStepEq` straight-line omnisemantic step combinator + 20+ `@[scoped isel_step]` rules in
   `namespace LeanQbe.T.Arm64.IselStep` (moves, immediates, ALU, bitfields, shifts, CSEL).
4. Generalized `isel_arm_frame` & `isel_arm_frame_sp` frame dischargers.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

/-! ## 1. Shared AArch64 `Frame` & `Program.wp` Combinators -/

theorem armFrame_maskAll (s s' : MachineData) {gClob : List Reg}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r) :
    armMach.Frame armCondReads s s' gClob [] maskAll :=
  ⟨hkeep, fun v => v.elim, fun c hdisj => by cases c <;> exact absurd hdisj (by decide)⟩

theorem armFrame_status_eq {s s' : MachineData} {gClob : List Reg} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r) (hst : s'.status = s.status) :
    armMach.Frame armCondReads s s' gClob [] fClob :=
  ⟨hkeep, fun v => v.elim, fun _ _ => by dsimp only [armMach]; rw [hst]⟩

theorem armFrame_upd_regs {s s' : MachineData} {gClob : List Reg} {fClob : FlagMask}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r)
    (hflg : fClob = maskAll ∨ fClob = maskNZCV ∧
      (∀ c, FlagMask.disjoint (armCondReads c) maskNZCV = true →
        c.interp s'.status = c.interp s.status) ∨
      s'.status = s.status) :
    armMach.Frame armCondReads s s' gClob [] fClob := by
  rcases hflg with rfl | ⟨rfl, hnzcv⟩ | hst
  · exact armFrame_maskAll s s' hkeep
  · exact ⟨hkeep, fun v => v.elim, hnzcv⟩
  · exact armFrame_status_eq hkeep hst

theorem armFrame_nzcv {s s' : MachineData} {gClob : List Reg}
    (hkeep : ∀ r, r ∉ gClob → get s' r = get s r) :
    armMach.Frame armCondReads s s' gClob [] maskNZCV :=
  ⟨hkeep, fun v => v.elim, fun c hdisj => by cases c <;> exact absurd hdisj (by decide)⟩

theorem armFrame_wr (s : MachineData) (d : XReg) (v : BitVec 64) {gClob : List Reg}
    (hd : XRegOrSp.reg d ∈ gClob) (fClob : FlagMask) :
    armMach.Frame armCondReads s (wr s d v) gClob [] fClob :=
  armFrame_status_eq (fun r hr => get_wr_of_ne s d v r fun e => hr (e ▸ hd)) rfl

theorem arm_wp_step_last [Host] {E : Int64 → MachineData → Prop}
    {dir : Directive} {s : MachineData} {P Q : MachineData → Prop}
    (hd : armDirFallsTo dir s P) (hk : ∀ s', P s' → Q s') :
    _root_.Program.wp [dir] Q E s :=
  armWp_mono (armDirFallsTo_wp hd) hk

/-! ## 2. Memory `Effects.All` Equivalences -/

theorem loadAll_iff {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {ret : w.type → MachineData → Effects} {post : MachineState → Prop} :
    (s.load addr w ret).All post ↔
      ∃ i, Mem.loadInt s.dmem addr w.bytes = some i ∧ (ret (.ofInt w.bits i) s).All post := by
  dsimp only [MachineData.load]; rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt s.dmem addr w.bytes with
  | none =>
    dsimp only [Kraken.Effects.All]
    exact Iff.intro False.elim (fun ⟨_, h, _⟩ => (nomatch h))
  | some i =>
    dsimp only
    exact Iff.intro (fun h => ⟨i, rfl, h⟩) (fun ⟨_, h, hp⟩ => Option.some.inj h ▸ hp)

theorem storeAll_iff {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {v : w.type} {next : MachineData → Effects} {post : MachineState → Prop} :
    (s.store addr v next).All post ↔
      (∃ i, Mem.loadInt s.dmem addr w.bytes = some i) ∧
        (next { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  dsimp only [MachineData.store]; rw [Kraken.Effects.All_require_write_access]
  cases Mem.loadInt s.dmem addr w.bytes with
  | none =>
    dsimp only [Kraken.Effects.All]
    exact Iff.intro False.elim (fun ⟨⟨_, h⟩, _⟩ => (nomatch h))
  | some i =>
    dsimp only
    exact Iff.intro (fun h => ⟨⟨i, rfl⟩, h⟩) (fun ⟨_, hp⟩ => hp)

theorem checkSP_any_eq (a : AddrExpr) (s : MachineData) (k : Effects)
    (post : MachineState → Prop) :
    (a.checkSPAlignment s (fun _ => k)).All post ↔
      (a.base = .low .SP .W64 → (s.regs.SP.toBitVec % 16#64 != 0#64) = false) ∧ k.All post := by
  rcases a with ⟨⟨bsp⟩, _⟩
  dsimp only [AddrExpr.checkSPAlignment]
  cases bsp with
  | SP =>
    rw [Reg64s.getRegOrSp_sp64]
    cases (s.regs.SP.toBitVec % 16#64 != 0#64)
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      exact Iff.intro (fun h => ⟨fun _ => rfl, h⟩) (fun h => h.2)
    · dsimp only [↓reduceIte, Kraken.Effects.All]
      exact Iff.intro False.elim (fun h => (nomatch h.1 rfl))
  | reg _ =>
    dsimp only
    exact Iff.intro (fun h => ⟨fun he => (nomatch he), h⟩) (fun h => h.2)

/-! ## 3. Deterministic `armDirStepEq` & Scoped `@[isel_step]` Rules -/

/-- Exact straight-line omnisemantic step: `d` evaluates deterministically from `s` to `s'`. -/
@[expose] def armDirStepEq (d : Directive) (s s' : MachineData) : Prop :=
  ∀ [Kraken.Labels] (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop),
    (d.interp s p next jmp).All post ↔ (next s').All post

theorem armDirFallsTo_of_stepEq {d : Directive} {s s' : MachineData} (h : armDirStepEq d s s') :
    armDirFallsTo d s (· = s') :=
  fun {_} p next jmp P hk => (h p next jmp P).mpr (hk s' rfl)

namespace IselStep

theorem op_interp_str [Kraken.Labels] {w : RegWidth} {src a p next jmp} {s : MachineData} :
    Operation.interp (w := w) (.STR src a) p s next jmp =
      a.interpStore s p (s.regs.getRegOrZr src) next := rfl

theorem op_interp_ldr [Kraken.Labels] {w : RegWidth} {dst src p next jmp} {s : MachineData} :
    Operation.interp (w := w) (.LDR dst src) p s next jmp =
      src.interpLoad (w := (w : MemWidth)) s p (fun val s' => s'.setRegOrZr dst val next) := rfl

theorem op_interp_stp [Kraken.Labels] {w : RegWidth} {s1 s2 a p next jmp} {s : MachineData} :
    Operation.interp (w := w) (.STP s1 s2 a) p s next jmp =
      a.checkSPAlignment s (fun _ =>
        let (addr, s') := a.eval s p
        s'.store addr (s.regs.getRegOrZr s1) (fun s'' =>
          s''.store (addr + w.bytesv) (s.regs.getRegOrZr s2) next)) := rfl

theorem op_interp_ldp [Kraken.Labels] {w : RegWidth} {r1 r2 a p next jmp} {s : MachineData} :
    Operation.interp (w := w) (.LDP r1 r2 a) p s next jmp =
      a.checkSPAlignment s (fun _ =>
        let (addr, s') := a.eval s p
        s'.load addr (w : MemWidth) (fun v1 s'' =>
          s''.load (addr + w.bytesv) (w : MemWidth) (fun v2 s''' =>
            s'''.setRegOrZr r1 v1 (fun s'''' => s''''.setRegOrZr r2 v2 next)))) := rfl

theorem op_interp_add_e [Kraken.Labels] {w : RegWidth} {dst src1 src2 p next jmp}
    {s : MachineData} :
    Operation.interp (w := w) (.ADD_e dst src1 src2) p s next jmp =
      s.setRegOrSp dst (s.regs.getRegOrSp src1 + src2.interp s.regs p) next := rfl

theorem op_interp_sub_e [Kraken.Labels] {w : RegWidth} {dst src1 src2 p next jmp}
    {s : MachineData} :
    Operation.interp (w := w) (.SUB_e dst src1 src2) p s next jmp =
      s.setRegOrSp dst (s.regs.getRegOrSp src1 - src2.interp s.regs p) next := rfl

theorem op_interp_add_s [Kraken.Labels] {w : RegWidth} {dst src1 src2 p next jmp}
    {s : MachineData} :
    Operation.interp (w := w) (.ADD_s dst src1 src2) p s next jmp =
      s.setRegOrZr dst (s.regs.getRegOrZr src1 + src2.interp s.regs p) next := rfl

theorem op_interp_sub_s [Kraken.Labels] {w : RegWidth} {dst src1 src2 p next jmp}
    {s : MachineData} :
    Operation.interp (w := w) (.SUB_s dst src1 src2) p s next jmp =
      s.setRegOrZr dst (s.regs.getRegOrZr src1 - src2.interp s.regs p) next := rfl

theorem op_interp_orr_s [Kraken.Labels] {w : RegWidth} {dst src1 src2 p next jmp}
    {s : MachineData} :
    Operation.interp (w := w) (.ORR_s dst src1 src2) p s next jmp =
      s.setRegOrZr dst (s.regs.getRegOrZr src1 ||| src2.interp s.regs p) next := rfl

theorem op_interp_orr_i [Kraken.Labels] {w : RegWidth} {dst rn ce p next jmp}
    {s : MachineData} :
    Operation.interp (w := w) (.ORR_i dst rn ce) p s next jmp =
      s.setRegOrSp dst (s.regs.getRegOrZr rn ||| BitVec.ofInt w.bits (ce.interp! p).toInt) next :=
  rfl

@[scoped isel_step]
theorem eval_add_sp_imm64 (s : MachineData) (imm : ConstExpr) (c : Int64)
    (himm : ∀ [Kraken.Labels] (p : Std.Rco Int64), imm.interp! p = c) :
    armDirFallsTo
      (ins (w := .W64) (.ADD_e (.low (.reg .X16) .W64) (.low .SP .W64)
        (.imm { imm := imm, shift := .S0 })))
      s (· = wr s .X16 (get s .SP + c.toBitVec)) := by
  intro _ p _ _ _ hk
  dsimp only [ins, Directive.interp, Instr.interp, op_interp_add_e, ExtOrImmReg.interp,
    MachineData.setRegOrSp, RegWidth.bits, Kraken.Effects.All]
  rw [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_sp64, himm p, ← Int64.toInt_toBitVec,
    BitVec.ofInt_toInt]
  exact hk _ rfl

@[scoped isel_step]
theorem fallsTo_add_x16_sp_ext (s : MachineData) :
    armDirFallsTo
      (ins (w := .W64) (.ADD_e (.low (.reg .X16) .W64) (.low .SP .W64)
        (.ext { reg := ⟨.W64, zr .X16 .W64⟩, ext := { type := .UXTX, amount := .E0 } })))
      s (· = wr s .X16 (get s .SP + get s (.reg .X16))) := by
  intro _ _ _ _ _ hcont
  dsimp only [ins, Directive.interp, Instr.interp, op_interp_add_e, ExtOrImmReg.interp,
    ExtRegExpr.interp, BitVec.apply_extend, MachineData.setRegOrSp, RegWidth.bits,
    RegOrZr.base, Kraken.Effects.All]
  rw [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_sp64]
  dsimp only [Reg64s.getRegOrZr64, BitVec.unsigned, Int.shiftLeft]
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  exact hcont _ rfl

theorem stepEq_add_imm64 (rd rn : XReg) (imm : Int64) (s : MachineData) :
    armDirStepEq
      (ins (w := .W64) (.ADD_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
        (.imm { imm := .int64 imm, shift := .S0 })))
      s (wr s rd ((s.regs.getXReg rn).toBitVec + BitVec.ofInt 64 imm.toInt)) := by
  intro _ _ _ _ _
  dsimp only [ins, Directive.interp, Instr.interp, op_interp_add_e, ExtOrImmReg.interp,
    ConstExpr.interp!, MachineData.setRegOrSp, RegWidth.bits, Kraken.Effects.All, Int.shiftLeft, wr]
  rw [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_reg64]

@[scoped isel_step]
theorem fallsTo_add_imm64 (rd rn : XReg) (imm : Int64) (s : MachineData) :
    armDirFallsTo
      (ins (w := .W64) (.ADD_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
        (.imm { imm := .int64 imm, shift := .S0 })))
      s (· = wr s rd ((s.regs.getXReg rn).toBitVec + BitVec.ofInt 64 imm.toInt)) :=
  armDirFallsTo_of_stepEq (stepEq_add_imm64 rd rn imm s)

theorem stepEq_sub_imm64 (rd rn : XReg) (imm : Int64) (s : MachineData) :
    armDirStepEq
      (ins (w := .W64) (.SUB_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
        (.imm { imm := .int64 imm, shift := .S0 })))
      s (wr s rd ((s.regs.getXReg rn).toBitVec - BitVec.ofInt 64 imm.toInt)) := by
  intro _ _ _ _ _
  dsimp only [ins, Directive.interp, Instr.interp, op_interp_sub_e, ExtOrImmReg.interp,
    ConstExpr.interp!, MachineData.setRegOrSp, RegWidth.bits, Kraken.Effects.All, Int.shiftLeft, wr]
  rw [Reg64s.setRegOrSp_reg64, Reg64s.getRegOrSp_reg64]

@[scoped isel_step]
theorem fallsTo_sub_imm64 (rd rn : XReg) (imm : Int64) (s : MachineData) :
    armDirFallsTo
      (ins (w := .W64) (.SUB_e (.low (.reg rd) .W64) (.low (.reg rn) .W64)
        (.imm { imm := .int64 imm, shift := .S0 })))
      s (· = wr s rd ((s.regs.getXReg rn).toBitVec - BitVec.ofInt 64 imm.toInt)) :=
  armDirFallsTo_of_stepEq (stepEq_sub_imm64 rd rn imm s)

theorem stepEq_add_reg (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.ADD_s (zr d w) (zr ra w) (sh rb))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) +
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> (
    dsimp only [ins, Directive.interp, Instr.interp, op_interp_add_s, ShiftRegExpr.interp,
      MachineData.setRegOrZr, sh, RegWidth.bits, Kraken.Effects.All, wr]
    rw [setRegOrZr_zr, getRegOrZr_zr, getRegOrZr_zr, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero]
    try rw [BitVec.setWidth_eq])

@[scoped isel_step]
theorem fallsTo_add_reg (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.ADD_s (zr d w) (zr ra w) (sh rb))) s
      (· = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) +
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_add_reg w d ra rb s)

theorem stepEq_sub_reg (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.SUB_s (zr d w) (zr ra w) (sh rb))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) -
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> (
    dsimp only [ins, Directive.interp, Instr.interp, op_interp_sub_s, ShiftRegExpr.interp,
      MachineData.setRegOrZr, sh, RegWidth.bits, Kraken.Effects.All, wr]
    rw [setRegOrZr_zr, getRegOrZr_zr, getRegOrZr_zr, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero]
    try rw [BitVec.setWidth_eq])

@[scoped isel_step]
theorem fallsTo_sub_reg (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.SUB_s (zr d w) (zr ra w) (sh rb))) s
      (· = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) -
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_sub_reg w d ra rb s)

theorem stepEq_orr (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.ORR_s (zr d w) (zr ra w) (sh rb))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) |||
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> (
    dsimp only [ins, Directive.interp, Instr.interp, op_interp_orr_s, ShiftRegExpr.interp,
      MachineData.setRegOrZr, sh, RegWidth.bits, Kraken.Effects.All, wr]
    rw [setRegOrZr_zr, getRegOrZr_zr, getRegOrZr_zr, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero]
    try rw [BitVec.setWidth_eq])

@[scoped isel_step]
theorem fallsTo_orr (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.ORR_s (zr d w) (zr ra w) (sh rb))) s
      (· = wr s d
        ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) |||
          ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_orr w d ra rb s)

theorem stepEq_and (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.AND_s (zr d w) (zr ra w) (sh rb))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) &&&
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;>
    simp only [t_step_simp, sh, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_and (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.AND_s (zr d w) (zr ra w) (sh rb))) s
      (· = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) &&&
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_and w d ra rb s)

theorem stepEq_eor (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.EOR_s (zr d w) (zr ra w) (sh rb))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) ^^^
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;>
    simp only [t_step_simp, sh, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_eor (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.EOR_s (zr d w) (zr ra w) (sh rb))) s
      (· = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) ^^^
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_eor w d ra rb s)

theorem stepEq_mvn (w : RegWidth) (d rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.ORN_s (zr d w) (xzr w) (sh rb))) s
      (wr s d ((~~~((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;>
    simp only [t_step_simp, sh, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_mvn (w : RegWidth) (d rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.ORN_s (zr d w) (xzr w) (sh rb))) s
      (· = wr s d ((~~~((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_mvn w d rb s)

theorem stepEq_neg (w : RegWidth) (d rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.SUB_s (zr d w) (xzr w) (sh rb))) s
      (wr s d ((-((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;>
    simp only [t_step_simp, sh, Int64.toInt_zero, Int.toNat_zero,
      BitVec.shiftLeft_zero, BitVec.zero_sub, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_neg (w : RegWidth) (d rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.SUB_s (zr d w) (xzr w) (sh rb))) s
      (· = wr s d ((-((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_neg w d rb s)

theorem stepEq_movz64_int64 (d : XReg) (imm : Int64) (sh : MovShift .W64) (s : MachineData) :
    armDirStepEq (ins (w := .W64) (.MOVZ (zr d .W64) (.int64 imm) sh)) s
      (wr s d (((BitVec.ofInt 64 imm.toInt) &&& 0xFFFF#64) <<< sh.toNat)) :=
  fun _ _ _ _ => Iff.rfl

@[scoped isel_step]
theorem fallsTo_movz64_int64 (d : XReg) (imm : Int64) (sh : MovShift .W64) (s : MachineData) :
    armDirFallsTo (ins (w := .W64) (.MOVZ (zr d .W64) (.int64 imm) sh)) s
      (· = wr s d (((BitVec.ofInt 64 imm.toInt) &&& 0xFFFF#64) <<< sh.toNat)) :=
  armDirFallsTo_of_stepEq (stepEq_movz64_int64 d imm sh s)

theorem stepEq_movn64_int64 (d : XReg) (imm : Int64) (sh : MovShift .W64) (s : MachineData) :
    armDirStepEq (ins (w := .W64) (.MOVN (zr d .W64) (.int64 imm) sh)) s
      (wr s d (~~~(((BitVec.ofInt 64 imm.toInt) &&& 0xFFFF#64) <<< sh.toNat))) :=
  fun _ _ _ _ => Iff.rfl

@[scoped isel_step]
theorem fallsTo_movn64_int64 (d : XReg) (imm : Int64) (sh : MovShift .W64) (s : MachineData) :
    armDirFallsTo (ins (w := .W64) (.MOVN (zr d .W64) (.int64 imm) sh)) s
      (· = wr s d (~~~(((BitVec.ofInt 64 imm.toInt) &&& 0xFFFF#64) <<< sh.toNat))) :=
  armDirFallsTo_of_stepEq (stepEq_movn64_int64 d imm sh s)

theorem stepEq_orr_imm64_int64 (d : XReg) (imm : Int64) (s : MachineData) :
    armDirStepEq (ins (w := .W64) (.ORR_i (.low (.reg d) .W64) (xzr .W64) (.int64 imm))) s
      (wr s d (BitVec.ofInt 64 imm.toInt)) := by
  intro _ _ _ _ _
  dsimp only [ins, Directive.interp, Instr.interp, op_interp_orr_i, ConstExpr.interp!,
    MachineData.setRegOrSp, RegWidth.bits, Kraken.Effects.All, wr]
  rw [Reg64s.setRegOrSp_reg64, getRegOrZr_xzr]; dsimp only [RegWidth.bits]; rw [BitVec.zero_or]

@[scoped isel_step]
theorem fallsTo_orr_imm64_int64 (d : XReg) (imm : Int64) (s : MachineData) :
    armDirFallsTo (ins (w := .W64) (.ORR_i (.low (.reg d) .W64) (xzr .W64) (.int64 imm))) s
      (· = wr s d (BitVec.ofInt 64 imm.toInt)) :=
  armDirFallsTo_of_stepEq (stepEq_orr_imm64_int64 d imm s)

theorem stepEq_ubfm (w : RegWidth) (d src : XReg) (immr imms : Nat) (s : MachineData) :
    armDirStepEq (ins (.UBFM (zr d w) (zr src w) immr imms)) s
      (wr s d ((evalUBFM (w := w) ((s.regs.getXReg src).toBitVec.setWidth w.bits) immr imms
        ).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> simp only [t_step_simp, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_ubfm (w : RegWidth) (d src : XReg) (immr imms : Nat) (s : MachineData) :
    armDirFallsTo (ins (.UBFM (zr d w) (zr src w) immr imms)) s
      (· = wr s d ((evalUBFM (w := w) ((s.regs.getXReg src).toBitVec.setWidth w.bits) immr imms
        ).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_ubfm w d src immr imms s)

theorem stepEq_sbfm (w : RegWidth) (d src : XReg) (immr imms : Nat) (s : MachineData) :
    armDirStepEq (ins (.SBFM (zr d w) (zr src w) immr imms)) s
      (wr s d ((evalSBFM (w := w) ((s.regs.getXReg src).toBitVec.setWidth w.bits) immr imms
        ).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> simp only [t_step_simp, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_sbfm (w : RegWidth) (d src : XReg) (immr imms : Nat) (s : MachineData) :
    armDirFallsTo (ins (.SBFM (zr d w) (zr src w) immr imms)) s
      (· = wr s d ((evalSBFM (w := w) ((s.regs.getXReg src).toBitVec.setWidth w.bits) immr imms
        ).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_sbfm w d src immr imms s)

theorem stepEq_lslv (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.LSLV (zr d w) (zr ra w) (zr rb w))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) <<<
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> simp only [t_step_simp, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_lslv (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.LSLV (zr d w) (zr ra w) (zr rb w))) s
      (· = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) <<<
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_lslv w d ra rb s)

theorem stepEq_lsrv (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.LSRV (zr d w) (zr ra w) (zr rb w))) s
      (wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) >>>
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> (simp only [t_step_simp, BitVec.setWidth_eq]; exact Iff.rfl)

@[scoped isel_step]
theorem fallsTo_lsrv (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.LSRV (zr d w) (zr ra w) (zr rb w))) s
      (· = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) >>>
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_lsrv w d ra rb s)

theorem stepEq_asrv (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirStepEq (ins (.ASRV (zr d w) (zr ra w) (zr rb w))) s
      (wr s d (((((s.regs.getXReg ra).toBitVec.setWidth w.bits).sshiftRight
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits))).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> simp only [t_step_simp, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_asrv (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    armDirFallsTo (ins (.ASRV (zr d w) (zr ra w) (zr rb w))) s
      (· = wr s d (((((s.regs.getXReg ra).toBitVec.setWidth w.bits).sshiftRight
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits))).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_asrv w d ra rb s)

theorem stepEq_csel (w : RegWidth) (d : XReg) (ra rb : RegOrZr w) (cc : CondCode)
    (s : MachineData) :
    armDirStepEq (ins (.CSEL (zr d w) ra rb cc)) s
      (wr s d ((if cc.interp s.status then s.regs.getRegOrZr ra
        else s.regs.getRegOrZr rb).setWidth 64)) := by
  intro _ _ _ _ _
  cases w <;> simp only [t_step_simp, BitVec.setWidth_eq]

@[scoped isel_step]
theorem fallsTo_csel (w : RegWidth) (d : XReg) (ra rb : RegOrZr w) (cc : CondCode)
    (s : MachineData) :
    armDirFallsTo (ins (.CSEL (zr d w) ra rb cc)) s
      (· = wr s d ((if cc.interp s.status then s.regs.getRegOrZr ra
        else s.regs.getRegOrZr rb).setWidth 64)) :=
  armDirFallsTo_of_stepEq (stepEq_csel w d ra rb cc s)

@[scoped isel_step]
theorem arm_step_ldrPool_cons [Host] {d : XReg} {c : BitVec 64} {rest : List Directive}
    {s : MachineData} {Q : MachineData → Prop}
    (hk : _root_.Program.wp rest Q (fun _ _ => False) (wr s d c)) :
    _root_.Program.wp (armLdrPoolBv d c :: rest) Q (fun _ _ => False) s :=
  armWp_cons (armLdrPoolBv_wp d c s) (fun _ h => h ▸ hk)

theorem arm_step_ldrPool_last [Host] {d : XReg} {c : BitVec 64}
    {s : MachineData} {Q : MachineData → Prop}
    (hk : Q (wr s d c)) :
    _root_.Program.wp [armLdrPoolBv d c] Q (fun _ _ => False) s :=
  armWp_mono (armLdrPoolBv_wp d c s) (fun _ h => h ▸ hk)

@[scoped isel_step]
theorem arm_step_movToX_cons [Host] {d : XReg} {rs : Reg} {rest : List Directive}
    {s : MachineData} {Q : MachineData → Prop}
    (hk : _root_.Program.wp rest Q (fun _ _ => False) (wr s d (get s rs))) :
    _root_.Program.wp (armMovToX d rs :: rest) Q (fun _ _ => False) s :=
  armWp_cons (armMovToX_wp d rs s) (fun _ h => h ▸ hk)

theorem arm_step_movToX_last [Host] {d : XReg} {rs : Reg}
    {s : MachineData} {Q : MachineData → Prop}
    (hk : Q (wr s d (get s rs))) :
    _root_.Program.wp [armMovToX d rs] Q (fun _ _ => False) s :=
  armWp_mono (armMovToX_wp d rs s) (fun _ h => h ▸ hk)

@[scoped isel_step]
theorem arm_step_movToSp_cons [Host] {src : XReg} {rest : List Directive}
    {s : MachineData} {Q : MachineData → Prop}
    (hk : _root_.Program.wp rest Q (fun _ _ => False)
      { s with regs := { s.regs with SP := UInt64.ofBitVec (get s (.reg src)) } }) :
    _root_.Program.wp (armMovToSp src :: rest) Q (fun _ _ => False) s :=
  armWp_cons (armMovToSp_wp src s) (fun _ h => h ▸ hk)

theorem arm_step_movToSp_last [Host] {src : XReg}
    {s : MachineData} {Q : MachineData → Prop}
    (hk : Q { s with regs := { s.regs with SP := UInt64.ofBitVec (get s (.reg src)) } }) :
    _root_.Program.wp [armMovToSp src] Q (fun _ _ => False) s :=
  armWp_mono (armMovToSp_wp src s) (fun _ h => h ▸ hk)

/-- Discharge `armMach.Frame armCondReads s s' (.SP :: armScratch) [] FlagMask.none`. -/
macro "isel_arm_frame_sp" : tactic =>
  `(tactic| (
    refine LeanQbe.T.Arm64.armFrame_status_eq (fun r hr => ?_) rfl
    simp only [List.mem_cons, LeanQbe.T.Arm64.armScratch, List.not_mem_nil, or_false, not_or]
      at hr
    cases r with
    | SP => exact absurd rfl hr.1
    | reg xr =>
      have hx : XReg.X16 ≠ xr := fun e => hr.2.1 (congrArg XRegOrSp.reg e.symm)
      simp only [LeanQbe.T.Arm64.get_reg, LeanQbe.T.Arm64.wr, LeanQbe.T.Arm64.getXReg_with_SP]
      exact congrArg UInt64.toBitVec (Reg64s.getXReg_setXReg_of_ne _ .X16 xr _ hx)))

/-- Generalized AArch64 `Frame` discharger handling GPR/SP clobber lists and `maskAll` / `maskNZCV`
/ status-preserving flag masks via `grind` (counterpart of `isel_x64_frame`). -/
macro "isel_arm_frame" : tactic =>
  `(tactic| (
    first
      | refine LeanQbe.T.Arm64.armFrame_maskAll _ _ (fun r hr => ?_)
      | refine LeanQbe.T.Arm64.armFrame_nzcv (fun r hr => ?_)
      | refine LeanQbe.T.Arm64.armFrame_status_eq (fun r hr => ?_) (by first | rfl | assumption)
    simp only [LeanQbe.T.Arm64.armScratch, LeanQbe.T.tupDstGprs, LeanQbe.T.tupFlatMap,
      LeanQbe.T.PDst.gprs, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      at hr
    first | done | rfl | grind))

end IselStep

end LeanQbe.T.Arm64
