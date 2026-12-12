module

public import LeanQbe.T.Amd64.IselLemmas6
public import LeanQbe.T.LegalOpWpLemmas1
import Kraken.X64.Parser

/-!
# x64 Scalar Bit-Counting Proofs (`lzcnt`/`tzcnt`/`popcnt`/`cls`) & BMI2 Parser Checks

Proves `opBitcnt_spec` across all four bit-counting opcodes (`.clz`, `.cls`, `.ctz`, `.popcnt`)
and all four supported scalar widths (`8`, `16`, `32`, `64`), including `.imm` constant folding
(`maskNone`) and `.gpr` sequences (`maskAll`, `8`/`16`-bit widening to `.W32` and `.cls`
sign-mask lowering). Also verifies AT&T parser round-trips for BMI2 and bit-counting instructions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T
open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

/-! ## 1. Kraken AT&T Parser Checks for BMI2 & Bit-Counting Instructions -/

section ParserChecks
open Kraken.X64.Parser

example : ⸨prog| shlxl %ecx, %esi, %eax ⸩ =
    [ins32 (.shlx (d .rax) (.reg (d .rsi)) (d .rcx))] := rfl
example : ⸨prog| shrxl %ecx, %esi, %eax ⸩ =
    [ins32 (.shrx (d .rax) (.reg (d .rsi)) (d .rcx))] := rfl
example : ⸨prog| sarxl %ecx, %esi, %eax ⸩ =
    [ins32 (.sarx (d .rax) (.reg (d .rsi)) (d .rcx))] := rfl
example : ⸨prog| shlxq %rcx, %rsi, %rax ⸩ =
    [ins (.shlx (q .rax) (.reg (q .rsi)) (q .rcx))] := rfl
example : ⸨prog| shrxq %rcx, %rsi, %rax ⸩ =
    [ins (.shrx (q .rax) (.reg (q .rsi)) (q .rcx))] := rfl
example : ⸨prog| sarxq %rcx, %rsi, %rax ⸩ =
    [ins (.sarx (q .rax) (.reg (q .rsi)) (q .rcx))] := rfl
example : ⸨prog| rorxl $5, %esi, %eax ⸩ =
    [ins32 (.rorx (d .rax) (.reg (d .rsi)) (.int64 5))] := rfl
example : ⸨prog| rorxq $59, %rsi, %rax ⸩ =
    [ins (.rorx (q .rax) (.reg (q .rsi)) (.int64 59))] := rfl
example : ⸨prog| lzcntl %esi, %eax ⸩ = [ins32 (.lzcnt (d .rax) (.reg (d .rsi)))] := rfl
example : ⸨prog| lzcntq %rsi, %rax ⸩ = [ins (.lzcnt (q .rax) (.reg (q .rsi)))] := rfl
example : ⸨prog| tzcntl %esi, %eax ⸩ = [ins32 (.tzcnt (d .rax) (.reg (d .rsi)))] := rfl
example : ⸨prog| tzcntq %rsi, %rax ⸩ = [ins (.tzcnt (q .rax) (.reg (q .rsi)))] := rfl
example : ⸨prog| popcntl %esi, %eax ⸩ = [ins32 (.popcnt (d .rax) (.reg (d .rsi)))] := rfl
example : ⸨prog| popcntq %rsi, %rax ⸩ = [ins (.popcnt (q .rax) (.reg (q .rsi)))] := rfl
example : ⸨prog| sarl $31, %r11d ⸩ =
    [ins32 (.sar (.reg (d .r11)) (.imm8 (.int64 31)))] := rfl
example : ⸨prog| sarq $63, %r11 ⸩ =
    [ins (.sar (.reg (q .r11)) (.imm8 (.int64 63)))] := rfl

end ParserChecks

private theorem ite_else_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then x else none) = some y) : b = true ∧ x = some y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem ite_pos_b {α : Type} {b : Bool} (hb : b = true) (t e : α) :
    (if b then t else e) = t := by
  subst hb; rfl

private theorem ite_neg_b {α : Type} {b : Bool} (hb : ¬b = true) (t e : α) :
    (if b then t else e) = e := by
  cases b with
  | false => rfl
  | true => exact absurd rfl hb

/-! ## 2. Pure `BitVec` Helpers & Single-Directive `FallsTo` Lemmas -/

private theorem ctz_eq_reverse_clz {w : Nat} (x : BitVec w) : x.ctz = x.reverse.clz := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ctz, BitVec.toNat_clz]
  have hrev0 : x.reverse = 0 ↔ x = 0 := by
    constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · have h1 := congrArg (fun b => b.getLsbD (w - 1 - i)) h
      rw [BitVec.getLsbD_reverse, BitVec.getMsbD, decide_eq_true (by omega), Bool.true_and,
        show w - 1 - (w - 1 - i) = i by omega] at h1
      simpa using h1
    · subst h; simp [BitVec.getLsbD_reverse, BitVec.getMsbD]
  by_cases hx : x = 0
  · simp [hx]
  · have hr : x.reverse ≠ 0 := fun h => hx (hrev0.mp h)
    have hrn : x.reverse.toNat ≠ 0 := fun h => hr (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [hx, hr, ↓reduceIte]
    have hrev_bit : ∀ j < w, x.reverse.toNat.testBit j = x.toNat.testBit (w - 1 - j) := fun j hj =>
      by
      rw [← BitVec.getLsbD, ← BitVec.getLsbD, BitVec.getLsbD_reverse, BitVec.getMsbD,
        decide_eq_true hj, Bool.true_and]
    have hlt_w : x.reverse.toNat.log2 < w := (Nat.log2_lt hrn).mpr x.reverse.isLt
    have hbit : x.toNat.testBit (w - 1 - x.reverse.toNat.log2) = true := by
      rw [← hrev_bit _ hlt_w]; exact Nat.testBit_log2 hrn
    have hzero : ∀ i < w - 1 - x.reverse.toNat.log2, x.toNat.testBit i = false := fun i hi => by
      have hiw : w - 1 - i < w := by omega
      rw [show i = w - 1 - (w - 1 - i) by omega, ← hrev_bit _ hiw]
      exact Nat.testBit_lt_two_pow ((Nat.log2_lt hrn).mp (by omega))
    rw [Nat.trailingZeros_eq_of_testBit hbit hzero]
    omega

private theorem sshiftRight_sub_one_xor {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.sshiftRight (w - 1) ^^^ x = if x.msb = true then ~~~x else x := by
  cases h : x.msb <;> bv_bit_grind

private theorem cls_sub_33_eq {n : Nat} (hn : 0 < n) (hn32 : n < 32) (a : BitVec n) :
    (if (a.signExtend 32).msb = true then (~~~a.signExtend 32).clz else (a.signExtend 32).clz) -
        BitVec.ofNat 32 (33 - n) =
      BitVec.setWidth 32 ((if a.msb = true then (~~~a).clz else a.clz) - 1#n) := by
  have hsplit : BitVec.ofNat 32 (33 - n) = 1#32 + BitVec.ofNat 32 (32 - n) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show 33 - n < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show 32 - n < 2 ^ 32 by omega)]
    omega
  rw [hsplit, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-1#32),
    ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, ← BitVec.sub_eq_add_neg]
  exact opWp_cls_widened hn hn32 a

private theorem setWidth_32_cancel {n : Nat} (hn : n ≤ 32) {rv : BitVec 64} {y : BitVec n}
    (h : rv.setWidth 32 = y.setWidth 32) : rv.setWidth n = y := by
  rw [← BitVec.setWidth_setWidth_of_le rv hn, h, BitVec.setWidth_setWidth_of_le y hn,
    BitVec.setWidth_eq]

private theorem fallsTo_lzcntW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.lzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).clz ∧
        (w = .W32 → rv = ((s.regs.get64 rs).setWidth w.bits).clz.setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl <;> (
    dsimp +zeta only [insW, x64InsI, regW, Directive.interp, Instr.interp, Operation.interp]
    simp only [t_step_simp, Reg64s.set, Kraken.Effects.All]
    intro _
    refine hk _ ⟨_, _, ?_, ?_, rfl⟩)
  · simp [Width.bits]
  · intro _; simp [Width.bits]
  · simp [Width.bits, BitVec.setWidth_eq]
  · intro h; cases h

private theorem fallsTo_lzcntW (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.lzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).clz ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  exact fallsTo_lzcntW_z w hw s rd rs _ _ _ _ fun s' ⟨rv, st, h1, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

private theorem fallsTo_tzcntW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.tzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).reverse.clz ∧
        (w = .W32 → rv = ((s.regs.get64 rs).setWidth w.bits).reverse.clz.setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl <;> (
    dsimp +zeta only [insW, x64InsI, regW, Directive.interp, Instr.interp, Operation.interp]
    simp only [t_step_simp, Reg64s.set, Kraken.Effects.All, ctz_eq_reverse_clz]
    intro _
    refine hk _ ⟨_, _, ?_, ?_, rfl⟩)
  · simp [Width.bits]
  · intro _; simp [Width.bits]
  · simp [Width.bits, BitVec.setWidth_eq]
  · intro h; cases h

private theorem fallsTo_tzcntW (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.tzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).reverse.clz ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  exact fallsTo_tzcntW_z w hw s rd rs _ _ _ _ fun s' ⟨rv, st, h1, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

private theorem fallsTo_popcntW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.popcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).cpop ∧
        (w = .W32 → rv = ((s.regs.get64 rs).setWidth w.bits).cpop.setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl <;> (
    dsimp +zeta only [insW, x64InsI, regW, Directive.interp, Instr.interp, Operation.interp]
    simp only [t_step_simp, Reg64s.set]
    refine hk _ ⟨_, _, ?_, ?_, rfl⟩)
  · simp [Width.bits]
  · intro _; simp [Width.bits]
  · simp [Width.bits, BitVec.setWidth_eq]
  · intro h; cases h

private theorem fallsTo_popcntW (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.popcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).cpop ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  exact fallsTo_popcntW_z w hw s rd rs _ _ _ _ fun s' ⟨rv, st, h1, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

private theorem fallsTo_sarMaskW (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.sar (.reg (regW w rd))
        (.imm8 (.int64 (Int64.ofNat (w.bits - 1)))))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rd).setWidth w.bits).sshiftRight (w.bits - 1) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  have htk31 : ((Int64.ofNat 31).toBitVec.take 8).toNat = 31 := by decide
  have htk63 : ((Int64.ofNat 63).toBitVec.take 8).toNat = 63 := by decide
  rcases hw with rfl | rfl <;>
    simp only [insW, regW, Width.bits, show (32 - 1 : Nat) = 31 from rfl,
      show (64 - 1 : Nat) = 63 from rfl, t_step_simp, ShiftCountExpr.interpMasked,
      ShiftCountExpr.interp, ConstExpr.interp!, htk31, htk63, Reg64s.set, Kraken.Effects.All]
  · rw [show (31 &&& 31 : Nat) = 31 from rfl]
    simp only [show (31 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show (31 == 1) = false from rfl]
    intro _ _; refine hk _ ⟨_, _, ?_, rfl⟩
    simp [Width.bits]
  · rw [show (63 &&& 63 : Nat) = 63 from rfl]
    simp only [show (63 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      show (63 == 1) = false from rfl]
    intro _ _; refine hk _ ⟨_, _, ?_, rfl⟩
    simp [Width.bits]

/-! ## 3. `opBitcnt_spec` across `.clz`, `.cls`, `.ctz`, `.popcnt` × `[8, 16, 32, 64]` -/

private theorem opBitcnt_narrow_zx_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (rd ra : Reg64) {va : BitVec w.bits}
    (s : MachineData) (hpa : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp [movzxW w rd ra] (fun s1 =>
      ∃ st, (s1.regs.get64 rd).setWidth 32 = va.setWidth 32 ∧
        (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
        s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ st = s1.status) E s := by
  isel_steps
  exact ⟨s.status, by rcases hw with rfl | rfl <;> (dsimp only; rw [Reg64s.get64_set64_same,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), hpa]),
    fun _ _ => by dsimp only; grind, rfl, rfl, rfl⟩

private theorem opBitcnt_narrow_sx_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (rd ra : Reg64) {va : BitVec w.bits}
    (s : MachineData) (hpa : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp [match w with
      | .W8 => ins32 (.movsx (.reg (d rd)) (.reg (b8 ra)))
      | _   => ins32 (.movsx (.reg (d rd)) (.reg (h16 ra)))] (fun s1 =>
      (s1.regs.get64 rd).setWidth 32 = va.signExtend 32 ∧
      (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms) E s := by
  rcases hw with rfl | rfl <;>
    (first
      | refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movsx8 .W32 (.inl rfl) s rd ra)) ?_
      | refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_movsx16 .W32 (.inl rfl) s rd ra)) ?_) <;>
    (rintro _ rfl; exact ⟨by rw [Reg64s.get64_set64_same,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, hpa],
      fun _ _ => by grind, rfl, rfl⟩)

public abbrev OpBitcntZ (gClob : List Reg64) (z32 : Bool) (w : Width) (rd : Reg64)
    (v : BitVec w.bits) (clob : FlagMask) (s s' : MachineData) : Prop :=
  GprHolds (s'.regs.get64 rd) (.bits w.bits) v ∧ s'.dmem = s.dmem ∧
    x64Mach.Frame x64CondReads s s' gClob [] clob ∧
    (z32 = true → w = .W32 → s'.regs.get64 rd = v.setWidth 64)

private theorem bitcntClob_subset_scratch (bk : BitcntKind) {rd r : Reg64}
    (hr : r ∈ (if bk == .cls then [rd, .r11] else [rd])) :
    r ∈ rd :: x64Scratch := by
  cases bk with
  | cls =>
    change r ∈ [rd, .r11] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [x64Scratch]
  | _ =>
    change r ∈ [rd] at hr
    simp only [List.mem_singleton] at hr
    exact List.mem_cons.mpr (Or.inl hr)

private theorem bitcntClob_ne_rd (bk : BitcntKind) {rd r : Reg64}
    (hr : r ∉ (if bk == .cls then [rd, .r11] else [rd])) : r ≠ rd := by
  cases bk with
  | cls =>
    change r ∉ [rd, .r11] at hr
    simp only [List.mem_cons, not_or] at hr
    exact hr.1
  | _ =>
    change r ∉ [rd] at hr
    simp only [List.mem_singleton] at hr
    exact hr

private theorem bitcnt_wide_step_wp_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (bk : BitcntKind) (ra rd : Reg64)
    {va : BitVec w.bits} {c : List Directive} (s : MachineData) (ha : ra ∉ x64Scratch)
    (hpa : (s.regs.get64 ra).setWidth w.bits = va)
    (hc : (match bk with
      | .popcnt => [insW w (.popcnt (regW w rd) (.reg (regW w ra)))]
      | .clz    => [insW w (.lzcnt (regW w rd) (.reg (regW w ra)))]
      | .ctz    => [insW w (.tzcnt (regW w rd) (.reg (regW w ra)))]
      | .cls    => [movW w .r11 ra,
                    insW w (.sar (.reg (regW w .r11)) (.imm8 (.int64 (Int64.ofNat (w.bits - 1))))),
                    aluBinIns w .xor .r11 (.reg (regW w ra)),
                    insW w (.lzcnt (regW w rd) (.reg (regW w .r11))),
                    insW w (.dec (.reg (regW w rd)))]) = c) :
    _root_.Program.wp c
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) z32 w rd (bk.eval w va) maskAll s)
      E s := by
  subst hc
  cases bk with
  | popcnt =>
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_popcntW_z w hw s rd ra)) ?_
    rintro s' ⟨rv, st, hrv, hrvz, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hpa]; rfl), rfl,
      x64_frame_of_eq (fun r hr => ?_) rfl (updFlags_maskAll _ _), fun _ hw32 => by
      rw [Reg64s.get64_set64_same, hrvz hw32, hpa]; rfl⟩
    change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
    exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)
  | clz =>
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_lzcntW_z w hw s rd ra)) ?_
    rintro s' ⟨rv, st, hrv, hrvz, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hpa]; rfl), rfl,
      x64_frame_of_eq (fun r hr => ?_) rfl (updFlags_maskAll _ _), fun _ hw32 => by
      rw [Reg64s.get64_set64_same, hrvz hw32, hpa]; rfl⟩
    change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
    exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)
  | ctz =>
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_tzcntW_z w hw s rd ra)) ?_
    rintro s' ⟨rv, st, hrv, hrvz, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hpa]; rfl), rfl,
      x64_frame_of_eq (fun r hr => ?_) rfl (updFlags_maskAll _ _), fun _ hw32 => by
      rw [Reg64s.get64_set64_same, hrvz hw32, hpa]; rfl⟩
    change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
    exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)
  | cls =>
    have hra11 : ra ≠ .r11 := (ne_of_not_mem_x64Scratch ha).2
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s .r11 ra)) ?_
    rintro s1 rfl
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sarMaskW w hw _ .r11)) ?_
    rintro s2 ⟨rv11', st2, hrv11', rfl⟩
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_aluBinIns_reg w .xor _ .r11 ra)) ?_
    rintro s3 ⟨rv11'', st3, hrv11'', rfl⟩
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_lzcntW w hw _ rd .r11)) ?_
    rintro s4 ⟨rvd, st4, hrvd, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_decW_z w _ rd)) ?_
    rintro s5 ⟨rvd', st5, hrvd', hrvd'z, _, _, rfl⟩
    let rv11 := movWVal w (s.regs.get64 ra)
    have hrv11 : rv11.setWidth w.bits = va := by
      dsimp only [rv11]
      rw [setWidth_movWVal, hpa]
    have ha1 : (((s.regs.set64 .r11 rv11).set64 .r11 rv11').get64 ra).setWidth w.bits = va := by
      rw [Reg64s.get64_set64_of_ne _ .r11 ra _ hra11.symm,
        Reg64s.get64_set64_of_ne _ .r11 ra _ hra11.symm, hpa]
    have h11_1 : (s.regs.set64 .r11 rv11).get64 .r11 = rv11 := Reg64s.get64_set64_same ..
    have h11_2 : ((s.regs.set64 .r11 rv11).set64 .r11 rv11').get64 .r11 = rv11' :=
      Reg64s.get64_set64_same ..
    have h11_3 : (((((s.regs.set64 .r11 rv11).set64 .r11 rv11')).set64 .r11 rv11'').get64
        .r11).setWidth w.bits = if va.msb = true then ~~~va else va := by
      rw [Reg64s.get64_set64_same, hrv11'']
      dsimp only [AluBinKind.eval]
      rw [h11_2, hrv11', h11_1, hrv11, ha1]
      exact sshiftRight_sub_one_xor (width_bits_pos w) va
    have hmsb_if : (if va.msb = true then ~~~va else va).clz =
        if va.msb = true then (~~~va).clz else va.clz := by cases va.msb <;> rfl
    refine ⟨(GprHolds.bits_iff w _ _).2 ?_, rfl, x64_frame_of_eq (fun r hr => ?_) rfl
        (updFlags_maskAll _ _), fun _ hw32 => by
      rw [Reg64s.get64_set64_same, hrvd'z hw32, Reg64s.get64_set64_same, hrvd, h11_3, hmsb_if]; rfl⟩
    · rw [Reg64s.get64_set64_same, hrvd', Reg64s.get64_set64_same, hrvd, h11_3, hmsb_if]; rfl
    · change r ∉ [rd, .r11] at hr
      simp only [List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        Reg64s.get64_set64_of_ne _ .r11 r _ (Ne.symm hr.2.1),
        Reg64s.get64_set64_of_ne _ .r11 r _ (Ne.symm hr.2.1),
        Reg64s.get64_set64_of_ne _ .r11 r _ (Ne.symm hr.2.1)]

private theorem bitcnt_wide_step_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W32 ∨ w = .W64) (bk : BitcntKind) (ra rd : Reg64)
    {va : BitVec w.bits} {c : List Directive} (s : MachineData) (ha : ra ∉ x64Scratch)
    (hpa : (s.regs.get64 ra).setWidth w.bits = va)
    (hc : (match bk with
      | .popcnt => [insW w (.popcnt (regW w rd) (.reg (regW w ra)))]
      | .clz    => [insW w (.lzcnt (regW w rd) (.reg (regW w ra)))]
      | .ctz    => [insW w (.tzcnt (regW w rd) (.reg (regW w ra)))]
      | .cls    => [movW w .r11 ra,
                    insW w (.sar (.reg (regW w .r11)) (.imm8 (.int64 (Int64.ofNat (w.bits - 1))))),
                    aluBinIns w .xor .r11 (.reg (regW w ra)),
                    insW w (.lzcnt (regW w rd) (.reg (regW w .r11))),
                    insW w (.dec (.reg (regW w rd)))]) = c) :
    _root_.Program.wp c
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) false w rd (bk.eval w va) maskAll s)
      E s :=
  bitcnt_wide_step_wp_z false w hw bk ra rd s ha hpa hc

private theorem bitcnt_narrow_step_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (bk : BitcntKind) (ra rd : Reg64)
    {va : BitVec w.bits} {c : List Directive} (s : MachineData) (hrd : rd ∉ x64Scratch)
    (hpa : (s.regs.get64 ra).setWidth w.bits = va)
    (hc : (match bk with
      | .popcnt => [movzxW w rd ra, ins32 (.popcnt (d rd) (.reg (d rd)))]
      | .clz    => [movzxW w rd ra, ins32 (.lzcnt (d rd) (.reg (d rd))),
                    aluBinIns .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (32 - w.bits)))]
      | .ctz    => [movzxW w rd ra,
                    aluBinIns .W32 .or rd (immBitsOp .W32 (BitVec.ofNat 32 (1 <<< w.bits))),
                    ins32 (.tzcnt (d rd) (.reg (d rd)))]
      | .cls    =>
        let movsx := match w with
          | .W8 => ins32 (.movsx (.reg (d rd)) (.reg (b8 ra)))
          | _   => ins32 (.movsx (.reg (d rd)) (.reg (h16 ra)))
        [movsx, movlD .r11 rd,
         ins32 (.sar (.reg (d .r11)) (.imm8 (.int64 31))),
         aluBinIns .W32 .xor rd (.reg (d .r11)),
         ins32 (.lzcnt (d rd) (.reg (d rd))),
         aluBinIns .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (33 - w.bits)))]) = c) :
    _root_.Program.wp c
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) false w rd (bk.eval w va) maskAll s)
      E s := by
  subst hc
  have hw_pos : 0 < w.bits := width_bits_pos w
  have hw_lt32 : w.bits < 32 := by rcases hw with rfl | rfl <;> decide
  have hw_le32 : w.bits ≤ 32 := Nat.le_of_lt hw_lt32
  have hrd11 : rd ≠ .r11 := (ne_of_not_mem_x64Scratch hrd).2
  cases bk with
  | popcnt =>
    refine Program.wp.append (opBitcnt_narrow_zx_wp w hw rd ra s hpa) ?_
    rintro s1 ⟨_, hrd1, hfr1, hm1, hz1, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_popcntW .W32 (.inl rfl) s1 rd rd)) ?_
    rintro s2 ⟨rv, st, hrv, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 ?_, hm1, x64_frame_of_eq (fun r hr => ?_) hz1
        (updFlags_maskAll _ _), fun h => by cases h⟩
    · apply setWidth_32_cancel hw_le32
      simp only [Width.bits] at hrv
      dsimp only
      rw [Reg64s.get64_set64_same, hrv, hrd1]
      exact opWp_popcnt_widened hw_le32 va
    · change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hfr1 r hr]
  | clz =>
    refine Program.wp.append (opBitcnt_narrow_zx_wp w hw rd ra s hpa) ?_
    rintro s1 ⟨_, hrd1, hfr1, hm1, hz1, rfl⟩
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_lzcntW .W32 (.inl rfl) s1 rd rd)) ?_
    rintro s2 ⟨rv1, st1, hrv1, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp
      (fallsTo_aluBinIns_imm .W32 .sub _ rd (BitVec.ofNat 32 (32 - w.bits)))) ?_
    rintro s3 ⟨rv2, st2, hrv2, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 ?_, hm1, x64_frame_of_eq (fun r hr => ?_) hz1
        (updFlags_maskAll _ _), fun h => by cases h⟩
    · apply setWidth_32_cancel hw_le32
      simp only [Width.bits] at hrv1 hrv2
      dsimp only at hrv2 ⊢
      rw [Reg64s.get64_set64_same, hrv2, AluBinKind.eval, Reg64s.get64_set64_same, hrv1, hrd1]
      exact opWp_clz_widened hw_pos hw_lt32 va
    · change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hfr1 r hr]
  | ctz =>
    have hpow_sh : 1 <<< w.bits = 2 ^ w.bits := by rcases hw with rfl | rfl <;> decide
    refine Program.wp.append (opBitcnt_narrow_zx_wp w hw rd ra s hpa) ?_
    rintro s1 ⟨_, hrd1, hfr1, hm1, hz1, rfl⟩
    refine Program.wp.cons (Directive.FallsTo.wp
      (fallsTo_aluBinIns_imm .W32 .or s1 rd (BitVec.ofNat 32 (1 <<< w.bits)))) ?_
    rintro s2 ⟨rv1, st1, hrv1, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_tzcntW .W32 (.inl rfl) _ rd rd)) ?_
    rintro s3 ⟨rv2, st2, hrv2, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 ?_, hm1, x64_frame_of_eq (fun r hr => ?_) hz1
        (updFlags_maskAll _ _), fun h => by cases h⟩
    · apply setWidth_32_cancel hw_le32
      simp only [Width.bits] at hrv1 hrv2
      dsimp only at hrv2 ⊢
      rw [Reg64s.get64_set64_same, hrv2, Reg64s.get64_set64_same, hrv1, AluBinKind.eval, hrd1,
        hpow_sh]
      exact opWp_ctz_widened hw_pos hw_lt32 va
    · change r ∉ [rd] at hr; simp only [List.mem_singleton] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hfr1 r hr]
  | cls =>
    refine Program.wp.append (opBitcnt_narrow_sx_wp w hw rd ra s hpa) ?_
    rintro s1 ⟨hrd1, hfr1, hm1, hz1⟩
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movlD s1 .r11 rd)) ?_
    rintro s2 rfl
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sarMaskW .W32 (.inl rfl) _ .r11)) ?_
    rintro s3 ⟨rv11, st3, hrv11, rfl⟩
    refine Program.wp.cons (Directive.FallsTo.wp
      (fallsTo_aluBinIns_reg .W32 .xor _ rd .r11)) ?_
    rintro s4 ⟨rvd1, st4, hrvd1, rfl⟩
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_lzcntW .W32 (.inl rfl) _ rd rd)) ?_
    rintro s5 ⟨rvd2, st5, hrvd2, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp
      (fallsTo_aluBinIns_imm .W32 .sub _ rd (BitVec.ofNat 32 (33 - w.bits)))) ?_
    rintro s6 ⟨rvd3, st6, hrvd3, rfl⟩
    simp only [Width.bits] at hrv11 hrvd1 hrvd2 hrvd3
    dsimp only at hrv11 hrvd1 hrvd2 hrvd3 ⊢
    have h11_2 : (s1.regs.set64 .r11 (((s1.regs.get64 rd).setWidth 32).zeroExtend 64)).get64
        .r11 = ((s1.regs.get64 rd).setWidth 32).zeroExtend 64 := Reg64s.get64_set64_same ..
    have hrd_2 : ((s1.regs.set64 .r11 (((s1.regs.get64 rd).setWidth 32).zeroExtend 64)).get64
        rd).setWidth 32 = va.signExtend 32 := by
      rw [Reg64s.get64_set64_of_ne _ .r11 rd _ hrd11.symm, hrd1]
    have hrd_3 : (((s1.regs.set64 .r11 (((s1.regs.get64 rd).setWidth 32).zeroExtend 64)).set64
        .r11 rv11).get64 rd).setWidth 32 = va.signExtend 32 := by
      rw [Reg64s.get64_set64_of_ne _ .r11 rd _ hrd11.symm, hrd_2]
    have h11_3 : (((s1.regs.set64 .r11 (((s1.regs.get64 rd).setWidth 32).zeroExtend 64)).set64
        .r11 rv11).get64 .r11).setWidth 32 = (va.signExtend 32).sshiftRight 31 := by
      rw [Reg64s.get64_set64_same, hrv11, h11_2, BitVec.zeroExtend_eq_setWidth,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, hrd1]
    have hrd_4 : rvd1.setWidth 32 =
        if (va.signExtend 32).msb = true then ~~~va.signExtend 32 else va.signExtend 32 := by
      rw [hrvd1, AluBinKind.eval, hrd_3, h11_3, BitVec.xor_comm]
      exact sshiftRight_sub_one_xor (by decide : 0 < 32) (va.signExtend 32)
    have hmsb_if : (if (va.signExtend 32).msb = true then ~~~va.signExtend 32
          else va.signExtend 32).clz =
        if (va.signExtend 32).msb = true then (~~~va.signExtend 32).clz
        else (va.signExtend 32).clz := by
      cases (va.signExtend 32).msb <;> rfl
    refine ⟨(GprHolds.bits_iff w _ _).2 ?_, hm1, x64_frame_of_eq (fun r hr => ?_) hz1
        (updFlags_maskAll _ _), fun h => by cases h⟩
    · apply setWidth_32_cancel hw_le32
      rw [Reg64s.get64_set64_same, hrvd3, AluBinKind.eval, Reg64s.get64_set64_same, hrvd2,
        Reg64s.get64_set64_same, hrd_4, hmsb_if]
      exact cls_sub_33_eq hw_pos hw_lt32 va
    · change r ∉ [rd, .r11] at hr
      simp only [List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        Reg64s.get64_set64_of_ne _ .r11 r _ (Ne.symm hr.2.1),
        Reg64s.get64_set64_of_ne _ .r11 r _ (Ne.symm hr.2.1),
        hfr1 r hr.1]

public theorem opBitcnt_scr_spec [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (bk : BitcntKind) {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hc : opBitcntIns w bk pa rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c)
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) false w rd (bk.eval w va) clob s)
      E s := by
  cases pa with
  | vec _ => cases hc
  | imm ca =>
    rcases hpa with rfl; cases hc
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
    rintro s' rfl
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      rfl, x64_frame_of_eq (fun r hr =>
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm (bitcntClob_ne_rd bk hr)))
        rfl (updFlags_of_status_eq rfl _), fun h => by cases h⟩
  | gpr ra =>
    have ha := hargs ra List.mem_cons_self
    have hpa' := (GprHolds.bits_iff w _ _).1 hpa
    cases w <;> cases bk <;> rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    · exact bitcnt_narrow_step_wp .W8 (.inl rfl) .clz ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W8 (.inl rfl) .cls ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W8 (.inl rfl) .ctz ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W8 (.inl rfl) .popcnt ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W16 (.inr rfl) .clz ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W16 (.inr rfl) .cls ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W16 (.inr rfl) .ctz ra rd s hrd hpa' rfl
    · exact bitcnt_narrow_step_wp .W16 (.inr rfl) .popcnt ra rd s hrd hpa' rfl
    · exact bitcnt_wide_step_wp .W32 (.inl rfl) .clz ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W32 (.inl rfl) .cls ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W32 (.inl rfl) .ctz ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W32 (.inl rfl) .popcnt ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W64 (.inr rfl) .clz ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W64 (.inr rfl) .cls ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W64 (.inr rfl) .ctz ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp .W64 (.inr rfl) .popcnt ra rd s ha hpa' rfl

public theorem opBitcnt_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (bk : BitcntKind)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hc : opBitcntIns w bk pa rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd (bk.eval w va) clob s) E s :=
  Program.wp.mono (opBitcnt_scr_spec w bk hc hrd hargs hpa) fun _ ⟨h1, hm, hfr, _⟩ =>
    ⟨h1, hm, hfr.weaken (fun _ hr => bitcntClob_subset_scratch bk hr)
      (fun _ h => h) (by simp)⟩

public theorem opBitcnt_scr_zero32_spec [Host] {E : Int64 → MachineData → Prop} (bk : BitcntKind)
    {pa : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec 32} {s : MachineData}
    (hc : opBitcntIns .W32 bk pa rd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) :
    _root_.Program.wp (emitClean c)
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) true .W32 rd (bk.eval .W32 va) clob s)
      E s := by
  cases pa with
  | vec _ => cases hc
  | imm ca =>
    rcases hpa with rfl; cases hc
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
    rintro s' rfl
    refine ⟨(GprHolds.bits_iff .W32 _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      rfl, x64_frame_of_eq (fun r hr =>
        Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm (bitcntClob_ne_rd bk hr)))
        rfl (updFlags_of_status_eq rfl _), fun _ _ => by rw [Reg64s.get64_set64_same]⟩
  | gpr ra =>
    have ha := hargs ra List.mem_cons_self
    have hpa' := (GprHolds.bits_iff .W32 _ _).1 hpa
    cases bk <;> rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    · exact bitcnt_wide_step_wp_z true .W32 (.inl rfl) .clz ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp_z true .W32 (.inl rfl) .cls ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp_z true .W32 (.inl rfl) .ctz ra rd s ha hpa' rfl
    · exact bitcnt_wide_step_wp_z true .W32 (.inl rfl) .popcnt ra rd s ha hpa' rfl

public theorem opBitcnt_zero32_spec [Host] {E : Int64 → MachineData → Prop} (bk : BitcntKind)
    {pa : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec 32} {s : MachineData}
    (hc : opBitcntIns .W32 bk pa rd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd (bk.eval .W32 va) clob s) E s :=
  Program.wp.mono (opBitcnt_scr_zero32_spec bk hc hargs hpa) fun _ ⟨h1, hm, hfr, hz⟩ =>
    ⟨⟨h1, hm, hfr.weaken (fun _ hr => bitcntClob_subset_scratch bk hr) (fun _ h => h) (by simp)⟩,
      fun h1' _ => hz h1' rfl⟩

/-! ## 3. Core `Scr` Instruction Helpers -/


private theorem opBinScr_wp_fb [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hz32 : z32 = true → w = .W32)
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (ht : ¬(opBinDispHit w k pa pb vh = false ∧ opBinDecIncHit w k pa pb vh = false ∧
      opBinScrFbCond w k pa pb rd))
    {c0 : List Instr} {cl0 : FlagMask} (hins : opBinIns w k pa pb rd vh = some (c0, cl0))
    (heq : (c0, cl0, opBinScrNext scr w k pa pb rd) = (c, clob, scrOut)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpBinPostAluZ (rd :: x64Scratch) z32 w k rd (k.eval va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
    simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, hscr_eq⟩
    rw [← hscr_eq]
    refine Program.wp.mono (opBin_scr_z z32 w k hz32 hins hrd hargs hpa hpb) ?_
    rintro s' hpost
    refine ⟨⟨⟨hpost.1.1, hpost.1.2.1, hpost.1.2.2.1.weaken
        (opBinClobRegs_subset_scratch w k pa pb rd vh) (fun _ hf => hf) (by simp),
        hpost.1.2.2.2⟩, hpost.2⟩, ?_⟩
    have hr10_not : .r10 ∉ opBinClobRegs w k pa pb rd vh := by
      intro hm
      dsimp only [opBinClobRegs] at hm
      by_cases hhit : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) = true
      · rw [ite_pos_b hhit] at hm
        simp only [List.mem_singleton] at hm; exact hrd (hm ▸ by simp [x64Scratch])
      · rw [ite_neg_b hhit] at hm
        simp only [Bool.or_eq_true, not_or] at hhit
        have hr11F {l : List Reg64} (hl : l = []) {b : Bool}
            (h : Reg64.r10 ∈ l ++ if b then [Reg64.r11] else []) : False := by
          subst hl; cases b <;> simp at h
        have hrd10 : Reg64.r10 ≠ rd := fun e => hrd (e ▸ by simp [x64Scratch])
        cases pa with
        | vec _ =>
          cases pb <;> exact (List.mem_cons.mp hm).elim (absurd · hrd10) (hr11F rfl)
        | gpr ra =>
          cases pb with
          | gpr _ | vec _ =>
            exact (List.mem_cons.mp hm).elim (absurd · hrd10) (hr11F rfl)
          | imm cb =>
            rcases List.mem_cons.mp hm with rfl | hrest
            · exact hrd (by simp [x64Scratch])
            · rcases List.mem_append.mp hrest with hr10 | hr11
              · replace hr10 :
                    Reg64.r10 ∈ (if regImmUsesR10 w k ra cb rd then [Reg64.r10] else []) := hr10
                by_cases hru : regImmUsesR10 w k ra cb rd = true
                · simp only [regImmUsesR10, Bool.and_eq_true, Bool.not_eq_true',
                    Bool.or_eq_false_iff, Option.isNone_iff_eq_none] at hru
                  have hw64 : w = .W64 := by
                    cases w <;> first | rfl | exact absurd hru.1.1 (by decide)
                  exact ht ⟨Bool.eq_false_iff.mpr hhit.1, Bool.eq_false_iff.mpr hhit.2, hw64,
                    by rw [hru.2]; rfl, by rw [hru.1.2]; rfl⟩
                · rw [ite_neg_b hru] at hr10; cases hr10
              · split at hr11 <;> simp at hr11
        | imm ca =>
          cases pb with
          | imm _ | vec _ =>
            exact (List.mem_cons.mp hm).elim (absurd · hrd10) (hr11F rfl)
          | gpr rb =>
            rcases List.mem_cons.mp hm with rfl | hrest
            · exact hrd (by simp [x64Scratch])
            · rcases List.mem_append.mp hrest with hr10 | hr11
              · replace hr10 : Reg64.r10 ∈
                    (if k.isComm && regImmUsesR10 w k rb ca rd then [Reg64.r10] else []) := hr10
                by_cases hru : (k.isComm && regImmUsesR10 w k rb ca rd) = true
                · simp only [Bool.and_eq_true, regImmUsesR10, Bool.not_eq_true',
                    Bool.or_eq_false_iff, Option.isNone_iff_eq_none] at hru
                  have hw64 : w = .W64 := by
                    cases w <;> first | rfl | exact absurd hru.2.1.1 (by decide)
                  exact ht ⟨Bool.eq_false_iff.mpr hhit.1, Bool.eq_false_iff.mpr hhit.2, hw64,
                    hru.1, by rw [hru.2.2]; rfl, by rw [hru.2.1.2]; rfl⟩
                · rw [ite_neg_b hru] at hr10; cases hr10
              · split at hr11 <;> simp at hr11
    have hr11_not : ¬ opBinUsesR11 w k pa pb rd = true →
        .r11 ∉ opBinClobRegs w k pa pb rd vh := fun hu hm => by
      dsimp only [opBinClobRegs] at hm
      by_cases hhit : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) = true
      · rw [ite_pos_b hhit] at hm
        simp only [List.mem_singleton] at hm; exact hrd (hm ▸ by simp [x64Scratch])
      · rw [ite_neg_b hhit] at hm
        have hr10F : ∀ b : Bool, .r11 ∉ (if b then [Reg64.r10] else []) := by
          intro b; cases b <;> intro h <;> simp at h
        have hcheck {b : Bool}
            (h : .r11 ∈ rd :: ((if b then [.r10] else []) ++
              (if opBinUsesR11 w k pa pb rd then [.r11] else []))) : False := by
          rw [ite_neg_b hu, List.append_nil] at h
          exact (List.mem_cons.mp h).elim (fun e => hrd (e ▸ by simp [x64Scratch])) (hr10F b)
        cases pa with
        | vec _ => cases pb <;> exact hcheck (b := false) hm
        | gpr ra =>
          cases pb with
          | gpr _ | vec _ => exact hcheck (b := false) hm
          | imm cb => exact hcheck (b := regImmUsesR10 w k ra cb rd) hm
        | imm ca =>
          cases pb with
          | imm _ | vec _ => exact hcheck (b := false) hm
          | gpr rb => exact hcheck (b := k.isComm && regImmUsesR10 w k rb ca rd) hm
    have hr10_eq : s'.regs.get64 .r10 = s.regs.get64 .r10 :=
      hpost.1.2.2.1.1 .r10 hr10_not
    have hscr_r11 : ∀ scr',
        scr' = (if opBinUsesR11 w k pa pb rd then x64ScrKill [.r11] scr else scr) →
        ScrOk x64Mach x64Scratch scr' s' := by
      intro scr' hscr'; subst hscr'
      by_cases h11 : opBinUsesR11 w k pa pb rd = true
      · simp only [h11, ↓reduceIte]
        refine scrOk_kill hscr fun r hr hnot => ?_
        simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hr10_eq
        · exact absurd List.mem_cons_self hnot
      · simp only [h11, Bool.false_eq_true, ↓reduceIte]
        refine scrOk_mono hscr fun r hr => ?_
        simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hr10_eq
        · exact hpost.1.2.2.1.1 .r11 (hr11_not h11)
    exact hscr_r11 _ (by cases pa <;> cases pb <;> first | rfl | (cases k <;> rfl))

private theorem opBinScr_wp_regImm [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (k : AluBinKind) (scr : List (Reg64 × BitVec 64)) (rd ra : Reg64)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va' cb : BitVec 64} {s : MachineData}
    (hz32 : z32 = true → Width.W64 = .W32) (hrd : rd ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hra_sc : ra ∉ x64Scratch) (hra : (s.regs.get64 ra).setWidth 64 = va')
    (hmv_eq : (let (mv, rx, scr') := x64MovImmScr scr (cb.setWidth 64)
      let pre := if ra == rd then [] else [movWI .W64 rd ra]
      some (mv ++ pre ++ [aluBinI .W64 k rd (.reg (regW .W64 rx))], maskAll, scr')) =
        some (c, clob, scrOut)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpBinPostAluZ (rd :: x64Scratch) z32 .W64 k rd (k.eval va' cb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  cases hmv : x64MovImmScr scr (cb.setWidth 64) with | mk mv pair => cases pair with | mk rx scr' =>
  rw [hmv] at hmv_eq; simp only [Option.some.injEq, Prod.mk.injEq] at hmv_eq
  rcases hmv_eq with ⟨rfl, rfl, rfl⟩
  obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
  have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
  have hra_ne_rx : ra ≠ rx := fun he => hra_sc (he ▸ hrx_sc)
  simp only [List.append_assoc, emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
  refine Program.wp.append hmv_wp ?_
  rintro s1 ⟨hrx_c, hscr1, hfr1, hm1, hz1, _⟩
  have hra1 : (s1.regs.get64 ra).setWidth 64 = va' := by
    rw [hfr1 ra (by simp [hra_ne_rx]), hra]
  refine Program.wp.append (wp_optMovW .W64 s1 rd ra hra1) ?_
  rintro s2 ⟨hrd2, hr2, hm2, hz2, _⟩
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z .W64 k s2 rd rx)) ?_
  rintro s3 ⟨rv, st, hrv, _, halu, rfl⟩
  have hrx2 : (s2.regs.get64 rx).setWidth 64 = cb := by
    rw [hr2 rx hrx_ne_rd, hrx_c]; simp
  have hres : rv.setWidth 64 = k.eval va' cb := by rw [hrv, hrd2, hrx2]
  have halu' : AluFlagOk k .W64 (k.eval va' cb) st := by
    rw [← hrd2, ← (show (s2.regs.get64 rx).setWidth Width.W64.bits = cb from hrx2)]
    exact halu
  refine ⟨⟨⟨(GprHolds.bits_iff .W64 _ _).2 (by rw [Reg64s.get64_set64_same, hres]),
    hm2.trans hm1, x64_frame_of_eq ?_ (hz2.trans hz1) (updFlags_maskAll _ _),
    fun hz => absurd (hz32 hz) (by decide)⟩, fun _ => halu'⟩,
    scrOk_mono hscr1 fun r hr => by
      have hr_ne_rd : r ≠ rd := fun he => hrd (he ▸ hr)
      rw [Reg64s.get64_set64_of_ne _ rd r _ hr_ne_rd.symm, hr2 r hr_ne_rd]⟩
  intro r hr
  have hr_ne_rd : r ≠ rd := fun he => hr (List.mem_cons.mpr (.inl he))
  have hr_not_rx : r ∉ [rx] := fun hm =>
    hr (List.mem_cons_of_mem rd ((List.mem_singleton.mp hm) ▸ hrx_sc))
  rw [Reg64s.get64_set64_of_ne _ rd r _ hr_ne_rd.symm, hr2 r hr_ne_rd, hfr1 r hr_not_rx]

private def opBinScrFallback (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  (opBinIns w k pa pb rd vh).map fun (ci, cl) => (ci, cl, opBinScrNext scr w k pa pb rd)

private def opBinScrElse (scr : List (Reg64 × BitVec 64)) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits Width.W64.bits)) (rd : Reg64) (vh : VariantHint) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  let fb := opBinScrFallback scr .W64 k pa pb rd vh
  match pa with
  | .gpr ra => match pb with
    | .imm cb =>
      match opBinLeaImm? .W64 k ra cb rd <|> opBinLeaMul? .W64 k ra cb rd <|>
            opBinAndMask? .W64 k ra cb rd with
      | some _ => fb
      | none =>
        if fitsImm32 (cb.setWidth 64) then fb else
        let m := x64MovImmScr scr (cb.setWidth 64)
        let pre := if ra == rd then [] else [movWI .W64 rd ra]
        some (m.1 ++ pre ++ [aluBinI .W64 k rd (.reg (regW .W64 m.2.1))], maskAll, m.2.2)
    | _ => fb
  | .imm ca => match pb with
    | .gpr rb =>
      if k.isComm then
        match opBinLeaImm? .W64 k rb ca rd <|> opBinLeaMul? .W64 k rb ca rd <|>
              opBinAndMask? .W64 k rb ca rd with
        | some _ => fb
        | none =>
          if fitsImm32 (ca.setWidth 64) then fb else
          let m := x64MovImmScr scr (ca.setWidth 64)
          let pre := if rb == rd then [] else [movWI .W64 rd rb]
          some (m.1 ++ pre ++ [aluBinI .W64 k rd (.reg (regW .W64 m.2.1))], maskAll, m.2.2)
      else fb
    | _ => fb
  | .vec _ => fb

private theorem opBinScrIns_tryDispNone_eq (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (vh : VariantHint) :
    (match vh with
    | .disp off =>
      (w == .W32 || w == .W64) && fitsImm32 off.toBitVec && match pa with
        | .gpr _ => match pb with
          | .imm cb =>
            if k == .add then off.toBitVec.setWidth w.bits == cb
            else if k == .sub then (-off.toBitVec).setWidth w.bits == cb else false
          | _ => false
        | .imm ca => match pb with | .gpr _ => k == .add && off.toBitVec.setWidth w.bits == ca
                                   | _ => false
        | .vec _ => false
    | .decInc => match pa with
      | .gpr _ => match pb with
        | .imm cb => (k == .add || k == .sub) && (cb == 1#w.bits || cb == -1#w.bits)
        | _ => false
      | .imm ca => match pb with | .gpr _ => k == .add && ca == 1#w.bits | _ => false
      | .vec _ => false
    | _ => false) = (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) := by
  cases vh with
  | disp off =>
    dsimp only [opBinDispHit, opBinDecIncHit]; rw [Bool.or_false]
    cases pa <;> cases pb <;> first | rfl | (cases k <;> rfl)
  | decInc =>
    dsimp only [opBinDispHit, opBinDecIncHit]
    cases pa <;> cases pb <;> first | rfl | (cases k <;> rfl)
  | _ => rfl

private theorem opBinScrNext_eq (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    (match pa with
      | .gpr ra => match pb with
        | .gpr rb =>
          if !(ra == rd || (k.isComm && rb == rd) || (k == .sub && rb == rd)) &&
             (opBinLeaReg? w k ra rb rd).isNone && rb == rd then x64ScrKill [.r11] scr else scr
        | _ => scr
      | .imm ca => match pb with
        | .gpr rb =>
          if k == .sub && ca != 0#w.bits && ca != ~~~0#w.bits && rb == rd then
            x64ScrKill [.r11] scr else scr
        | _ => scr
      | .vec _ => scr) = opBinScrNext scr w k pa pb rd := by
  cases pa <;> cases pb <;> first | rfl | (cases k <;> rfl)

private theorem opBinScrIns_fb_eq (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint)
    (htd : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh || w != .W64) = true) :
    opBinScrIns scr w k pa pb rd vh = opBinScrFallback scr w k pa pb rd vh := by
  unfold opBinScrIns; extract_lets _scr fb td
  have hpos : (td || w != .W64) = true := by
    rw [show td = _ from opBinScrIns_tryDispNone_eq w k pa pb vh]; exact htd
  rw [ite_pos_b hpos]
  dsimp only [fb, opBinScrFallback]
  rw [show _scr = opBinScrNext scr w k pa pb rd from opBinScrNext_eq scr w k pa pb rd]

private theorem opBinScrIns_else_eq (scr : List (Reg64 × BitVec 64)) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits Width.W64.bits)) (rd : Reg64) (vh : VariantHint)
    (hdi : (opBinDispHit .W64 k pa pb vh || opBinDecIncHit .W64 k pa pb vh) = false) :
    opBinScrIns scr .W64 k pa pb rd vh = opBinScrElse scr k pa pb rd vh := by
  unfold opBinScrIns; extract_lets _scr fb td
  have hneg : ¬(td || Width.W64 != .W64) = true := by
    rw [show td = _ from opBinScrIns_tryDispNone_eq .W64 k pa pb vh, hdi]; decide
  rw [ite_neg_b hneg]
  have hfb : fb = opBinScrFallback scr .W64 k pa pb rd vh := by
    dsimp only [fb, opBinScrFallback]
    rw [show _scr = opBinScrNext scr .W64 k pa pb rd from opBinScrNext_eq scr .W64 k pa pb rd]
  rw [hfb]; cases pa <;> first | rfl | (cases pb <;> rfl)

public theorem opBinScr_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hz32 : z32 = true → w = .W32)
    (hc : opBinScrIns scr w k pa pb rd vh = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpBinPostAluZ (rd :: x64Scratch) z32 w k rd (k.eval va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  have wk_fb :=
    @opBinScr_wp_fb _ E z32 w k scr pa pb rd vh c clob scrOut va vb s hz32 hrd hargs hscr hpa hpb
  by_cases hw64 : w = .W64
  · subst hw64
    by_cases hdi : (opBinDispHit .W64 k pa pb vh || opBinDecIncHit .W64 k pa pb vh) = true
    · rw [opBinScrIns_fb_eq scr .W64 k pa pb rd vh (by simp [hdi])] at hc
      rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
      exact wk_fb (fun ⟨hd, hdec, _⟩ => by rw [hd, hdec] at hdi; cases hdi) hins heq
    · have hdi_f : (opBinDispHit .W64 k pa pb vh || opBinDecIncHit .W64 k pa pb vh) = false :=
        Bool.eq_false_iff.mpr hdi
      rw [opBinScrIns_else_eq scr k pa pb rd vh hdi_f] at hc
      cases pa with
      | vec _ =>
        dsimp only [opBinScrElse, opBinScrFallback] at hc
        rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
        exact wk_fb (fun ⟨_, _, hf⟩ => hf) hins heq
      | gpr ra =>
        cases pb with
        | gpr _ | vec _ =>
          dsimp only [opBinScrElse, opBinScrFallback] at hc
          rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
          exact wk_fb (fun ⟨_, _, hf⟩ => hf) hins heq
        | imm cb =>
          dsimp only [opBinScrElse] at hc
          cases hopt : (opBinLeaImm? .W64 k ra cb rd <|> opBinLeaMul? .W64 k ra cb rd <|>
              opBinAndMask? .W64 k ra cb rd) with
          | some res =>
            rw [hopt] at hc
            rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
            exact wk_fb (fun ⟨_, _, hcond⟩ => by
              dsimp only [opBinScrFbCond] at hcond
              rw [hopt] at hcond; cases hcond.2.1) hins heq
          | none =>
            rw [hopt] at hc
            by_cases hfit : fitsImm32 (cb.setWidth 64) = true
            · simp only [hfit, ↓reduceIte] at hc
              rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
              exact wk_fb (fun ⟨_, _, hcond⟩ => by
                dsimp only [opBinScrFbCond] at hcond
                rw [hfit] at hcond; cases hcond.2.2) hins heq
            · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hc
              rcases hpb with rfl
              exact opBinScr_wp_regImm z32 k scr rd ra hz32 hrd hscr
                (hargs ra (List.mem_append_left _ List.mem_cons_self)) hpa.2 hc
      | imm ca =>
        cases pb with
        | imm _ | vec _ =>
          dsimp only [opBinScrElse, opBinScrFallback] at hc
          rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
          exact wk_fb (fun ⟨_, _, hf⟩ => hf) hins heq
        | gpr rb =>
          dsimp only [opBinScrElse] at hc
          by_cases hcm : k.isComm = true
          · simp only [hcm, ↓reduceIte] at hc
            cases hopt : (opBinLeaImm? .W64 k rb ca rd <|> opBinLeaMul? .W64 k rb ca rd <|>
                opBinAndMask? .W64 k rb ca rd) with
            | some res =>
              rw [hopt] at hc
              rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
              exact wk_fb (fun ⟨_, _, hcond⟩ => by
                dsimp only [opBinScrFbCond] at hcond
                rw [hopt] at hcond; cases hcond.2.2.1) hins heq
            | none =>
              rw [hopt] at hc
              by_cases hfit : fitsImm32 (ca.setWidth 64) = true
              · simp only [hfit, ↓reduceIte] at hc
                rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
                exact wk_fb (fun ⟨_, _, hcond⟩ => by
                  dsimp only [opBinScrFbCond] at hcond
                  rw [hfit] at hcond; cases hcond.2.2.2) hins heq
              · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at hc
                rcases hpa with rfl; rw [AluBinKind.comm_eq hcm]
                exact opBinScr_wp_regImm z32 k scr rd rb hz32 hrd hscr
                  (hargs rb (List.mem_append_right [] List.mem_cons_self)) hpb.2 hc
          · simp only [hcm, Bool.false_eq_true, ↓reduceIte] at hc
            rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
            exact wk_fb (fun ⟨_, _, hcond⟩ => hcm hcond.2.1) hins heq
  · rw [opBinScrIns_fb_eq scr w k pa pb rd vh (by
      cases w <;>
        first | exact absurd rfl hw64 | exact Bool.or_eq_true _ _ |>.mpr (.inr (by decide)))] at hc
    rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hins, heq⟩
    refine wk_fb (fun ⟨_, _, hcond⟩ => ?_) hins heq
    cases pa <;> cases pb <;> first | exact hcond | exact hw64 hcond.1

private theorem cmpRegImm_scr_wp [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (rx : Reg64) (cy va : BitVec w.bits) (s : MachineData)
    (hrx_sc : rx ∉ x64Scratch) (hrx : (s.regs.get64 rx).setWidth w.bits = va) :
    _root_.Program.wp (emitClean (cmpRegImmIns w rx cy)) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.regs.get64 .r11 = s.regs.get64 .r11 ∧
      ((w != .W64 || fitsImm32 (cy.setWidth 64)) = true → s'.regs.get64 .r10 = s.regs.get64 .r10) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ∀ cc : CondCode, cc.interp s'.status = cc.interp (subFlags va cy)) E s := by
  unfold cmpRegImmIns
  by_cases h0 : (cy == 0#w.bits) = true
  · rw [ite_pos_b h0]; have hcy := beq_iff_eq.mp h0; subst hcy
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx rx)) ?_
    rintro s' ⟨af, rfl⟩
    exact ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl, fun cc => by
      rw [hrx]; exact cond_testFlags_self va af cc⟩
  · rw [ite_neg_b h0]
    by_cases hfit : (w != .W64 || fitsImm32 (cy.setWidth 64)) = true
    · rw [ite_pos_b hfit]
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_imm w s rx cy)) ?_
      rintro s' rfl
      exact ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl, fun _ => by rw [hrx]⟩
    · rw [ite_neg_b hfit]
      simp only [emitClean_cons, emitClean_nil]
      have hrx10 := (ne_of_not_mem_x64Scratch hrx_sc).1
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cy.setWidth 64))) ?_
      rintro s1 rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w _ rx .r10)) ?_
      rintro s2 rfl
      refine ⟨fun r hr => Reg64s.get64_set64_of_ne _ .r10 r _
          (ne_of_not_mem_x64Scratch hr).1.symm,
        Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide),
        fun hf => absurd hf hfit, rfl, rfl, fun _ => ?_⟩
      rw [Reg64s.get64_set64_of_ne _ .r10 rx _ hrx10.symm, hrx,
        Reg64s.get64_set64_same, setWidth_64_setWidth]

private theorem cmpDirectScr_wp [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {c : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hc : cmpDirectScrIns scr w pa pb = some (c, scrOut))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ cc : CondCode, cc.interp s'.status = cc.interp (subFlags va vb)) E s := by
  cases pa <;> cases pb <;>
    dsimp only [cmpDirectScrIns, cmpDirectGprScrIns, cmpDirectImmScrIns] at hc <;>
    try contradiction
  · rename_i rx ry; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s rx ry)) ?_
    rintro s' rfl
    exact ⟨fun _ _ => rfl, rfl, rfl, hscr, fun _ => by rw [hpa.2, hpb.2]⟩
  · rename_i rx cy; rcases hpb with rfl
    have hrx_sc := hargs rx (List.mem_append_left _ List.mem_cons_self)
    by_cases h0 : (cy == 0#w.bits) = true
    · rw [ite_pos_b h0] at hc; have hcy := beq_iff_eq.mp h0; subst hcy
      simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx rx)) ?_
      rintro s' ⟨af, rfl⟩
      exact ⟨fun _ _ => rfl, rfl, rfl, hscr, fun cc => by
        rw [hpa.2]; exact cond_testFlags_self va af cc⟩
    · rw [ite_neg_b h0] at hc
      by_cases hfit : (w != .W64 || fitsImm32 (cy.setWidth 64)) = true
      · rw [ite_pos_b hfit] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_imm w s rx cy)) ?_
        rintro s' rfl
        exact ⟨fun _ _ => rfl, rfl, rfl, hscr, fun _ => by rw [hpa.2]⟩
      · rw [ite_neg_b hfit] at hc
        cases hmv : x64MovImmScr scr (cy.setWidth 64) with | mk mv pair => cases pair with
        | mk r1 scr1 =>
        rw [hmv] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
        have hrx_ne_r1 : rx ≠ r1 := fun he => hrx_sc (he ▸ hr1_sc)
        rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
        rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 rx r1)) ?_
        rintro s2 rfl
        exact ⟨fun r hr => hfr1 r (fun hm => by
          simp only [List.mem_singleton] at hm
          exact hr (hm ▸ hr1_sc)),
          hm1, hz1, hscr1, fun _ => by
          rw [hfr1 rx (by simp [hrx_ne_r1]), hpa.2, hr1_c, setWidth_64_setWidth]⟩
  · rename_i cx ry; rcases hpa with rfl
    have hry_sc := hargs ry (List.mem_append_right [] List.mem_cons_self)
    cases hmv : x64MovImmScr scr (cx.setWidth 64) with | mk mv pair => cases pair with
      | mk r1 scr1 =>
    rw [hmv] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
    have hry_ne_r1 : ry ≠ r1 := fun he => hry_sc (he ▸ hr1_sc)
    rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
    rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 r1 ry)) ?_
    rintro s2 rfl
    exact ⟨fun r hr => hfr1 r (fun hm => by
      simp only [List.mem_singleton] at hm
      exact hr (hm ▸ hr1_sc)),
      hm1, hz1, hscr1, fun _ => by
      rw [hfr1 ry (by simp [hry_ne_r1]), hpb.2, hr1_c, setWidth_64_setWidth]⟩
  · rename_i cx cy; rcases hpa with rfl; rcases hpb with rfl
    cases hmv1 : x64MovImmScr scr (cx.setWidth 64) with | mk mv1 pair1 => cases pair1 with
      | mk r1 scr1 =>
    cases hmv2 : x64MovImmScr scr1 (cy.setWidth 64) with | mk mv2 pair2 => cases pair2 with
      | mk r2 scr2 =>
    rw [hmv1, hmv2] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    obtain ⟨hr1_sc, hmv1_wp⟩ := wp_x64MovImmScr hmv1 hscr
    rw [emitClean_append, emitClean_append, List.append_assoc]
    refine Program.wp.append hmv1_wp ?_
    rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
    obtain ⟨hr2_sc, hmv2_wp⟩ := wp_x64MovImmScr hmv2 hscr1
    refine Program.wp.append hmv2_wp ?_
    rintro s2 ⟨hr2_c, hscr2, hfr2, hm2, hz2, _⟩
    have hr1_s2 : s2.regs.get64 r1 = cx.setWidth 64 := by
      cases hf2 : x64ScrFind? (cy.setWidth 64) scr1 with
      | some r =>
        unfold x64MovImmScr at hmv2; rw [hf2] at hmv2
        simp only [Prod.mk.injEq] at hmv2; rcases hmv2 with ⟨rfl, rfl, _⟩
        by_cases hrr : r = r1
        · rw [hrr] at hf2 hr2_c
          have hcs := (hscr1 _ (x64ScrFind?_spec hf2)).2
          dsimp only [x64Mach, Machine.getGpr] at hcs
          rw [hr1_c] at hcs
          exact hr2_c.trans hcs.symm
        · exact (hfr2 r1 fun hm => by
          simp only [List.mem_singleton] at hm
          exact hrr hm.symm).trans hr1_c
      | none =>
        have hr2_ne : r1 ≠ r2 := by
          unfold x64MovImmScr at hmv1 hmv2; rw [hf2] at hmv2
          cases hf1 : x64ScrFind? (cx.setWidth 64) scr <;> rw [hf1] at hmv1 <;>
            simp only [Prod.mk.injEq] at hmv1 hmv2 <;>
            rcases hmv1 with ⟨_, h_r1, rfl⟩ <;> rcases hmv2 with ⟨_, rfl, _⟩ <;>
            (rw [h_r1]; dsimp only [x64ScrPut, x64ScrPick]; cases r1 <;> decide)
        rw [hfr2 r1 (by simp [hr2_ne]), hr1_c]
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s2 r1 r2)) ?_
    rintro s3 rfl
    exact ⟨fun r hr => by
      rw [hfr2 r (fun hm => by simp only [List.mem_singleton] at hm; exact hr (hm ▸ hr2_sc)),
        hfr1 r (fun hm => by simp only [List.mem_singleton] at hm; exact hr (hm ▸ hr1_sc))],
      hm2.trans hm1, hz2.trans hz1, hscr2, fun _ => by
      rw [hr1_s2, hr2_c, setWidth_64_setWidth, setWidth_64_setWidth]⟩

private theorem opCmpScr_useSetcc [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hrd_sc : rd ∉ x64Scratch)
    (pre : List Instr) (x y : BitVec w.bits) (cond : CondCode) (lhsFirst : Bool)
    (hxy : x = (if lhsFirst then va else vb) ∧ y = (if lhsFirst then vb else va))
    (hfl : ∀ lf, x64CmpFlagsOut co w.bits pa pb (.gpr rd) = some lf → lf = lhsFirst)
    (hcond : cond.interp (subFlags x y) = co.evalBits va vb)
    (hc_eq : c = pre ++ setccOnlyIns rd cond) (hcl_eq : clob = maskAll)
    (hpre : _root_.Program.wp (emitClean pre) (fun s1 =>
      X64RegFrame s s1 x64Scratch ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ ScrOk x64Mach x64Scratch scrOut s1 ∧
      ∀ cc : CondCode, cc.interp s1.status = cc.interp (subFlags x y)) E s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.gpr rd) (co.evalBits va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lf, x64CmpFlagsOut co w.bits pa pb (.gpr rd) = some lf →
        FlagCmpOk x64Mach x64Gpr s'
          (if lf then va else vb) (if lf then vb else va) false) E s := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> simp [Width.bits]
  subst hc_eq hcl_eq; rw [emitClean_append]
  refine Program.wp.append hpre ?_
  rintro s1 ⟨hr1, hm1, hz1, hscr1, hst1⟩
  refine Program.wp.mono (wp_setccOnly s1 rd cond) ?_
  rintro s2 rfl
  refine ⟨⟨?_, hm1, x64_frame_of_eq ((hr1.mono (by simp)).set64 List.mem_cons_self _ _) hz1
      (updFlags_maskAll _ _)⟩,
    scrOk_mono hscr1 (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd_sc (h ▸ hr)),
    fun lf hlf => ?_⟩
  · dsimp only [Machine.PDstHolds, GprHolds]
    rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1 cond, hcond]
  · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn hst1

private theorem opCmpScr_finish [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cc : CondCode}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (pre : List Instr) (x y : BitVec w.bits) (lhsFirst : Bool)
    (hxy : x = (if lhsFirst then va else vb) ∧ y = (if lhsFirst then vb else va))
    (hfl : ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf → lf = lhsFirst)
    (hcc : cc.interp (subFlags x y) = co.evalBits va vb)
    (hc_eq : c = pre) (hcl_eq : clob = maskAll)
    (hpre : _root_.Program.wp (emitClean pre) (fun s1 =>
      X64RegFrame s s1 x64Scratch ∧ s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
      ScrOk x64Mach x64Scratch scrOut s1 ∧
      ∀ c0 : CondCode, c0.interp s1.status = c0.interp (subFlags x y)) E s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.flag cc) (co.evalBits va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf →
        FlagCmpOk x64Mach x64Gpr s'
          (if lf then va else vb) (if lf then vb else va) false) E s := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> simp [Width.bits]
  subst hc_eq hcl_eq
  refine Program.wp.mono hpre ?_
  rintro s1 ⟨hr1, hm1, hz1, hscr1, hst1⟩
  refine ⟨⟨?_, hm1, x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩, hscr1, fun lf hlf => ?_⟩
  · dsimp only [Machine.PDstHolds]; rw [hst1 cc, hcc]
  · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn hst1

private theorem opCmpScr_runDirectFlagScr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cc : CondCode}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hd : (if cc == condOf co then
        Option.bind (cmpDirectScrIns scr w pa pb) fun p => some (p.1, maskAll, p.2)
      else if cc == condOf co.swap then
        Option.bind (cmpDirectScrIns scr w pb pa) fun p => some (p.1, maskAll, p.2)
      else none) = some (c, clob, scrOut))
    (hflEq : x64CmpFlagsOut co w.bits pa pb (.flag cc) =
      (if cc == condOf co then some true
       else if cc == condOf co.swap then some false else none)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.flag cc) (co.evalBits va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf →
        FlagCmpOk x64Mach x64Gpr s'
          (if lf then va else vb) (if lf then vb else va) false) E s := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> simp [Width.bits]
  by_cases hcc : (cc == condOf co) = true
  · rw [ite_pos_b hcc] at hd
    have hcc' := (beq_cond_iff cc (condOf co)).1 hcc
    rcases Option.bind_eq_some_iff.mp hd with ⟨⟨seq, scr1⟩, hseq, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
    exact opCmpScr_finish w co _ va vb true ⟨rfl, rfl⟩
      (fun _ hlf => by rw [hflEq, hcc] at hlf; exact (Option.some.inj hlf).symm)
      (hcc'.symm ▸ cond_subFlags hwn co va vb) rfl rfl
      (cmpDirectScr_wp w scr hseq hargs hscr hpa hpb)
  · rw [ite_neg_b hcc] at hd
    obtain ⟨hcc2, hc1⟩ := ite_else_none_eq hd
    have hcc' := (beq_cond_iff cc (condOf co.swap)).1 hcc2
    rcases Option.bind_eq_some_iff.mp hc1 with ⟨⟨seq, scr1⟩, hseq, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
    exact opCmpScr_finish w co _ vb va false ⟨rfl, rfl⟩
      (fun _ hlf => by
        rw [hflEq, Bool.eq_false_iff.mpr hcc, hcc2] at hlf
        exact (Option.some.inj hlf).symm)
      (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
      (cmpDirectScr_wp w scr hseq (fun r hr => hargs r
        (by simp only [List.mem_append] at hr ⊢; exact hr.symm))
        hscr hpb hpa)

public theorem opCmpScr_wp [Host] {E : Int64 → MachineData → Prop} (w : Width) (co : CmpOp)
    (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pd : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hc : opCmpScrIns scr w co pa pb pd = some (c, clob, scrOut))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool pd (co.evalBits va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lhsFirst, x64CmpFlagsOut co w.bits pa pb pd = some lhsFirst →
        FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then va else vb)
          (if lhsFirst then vb else va) false) E s := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by cases w <;>
    simp [Width.bits]
  cases pd with
  | vec _ => cases hc
  | gpr rd =>
    have hrd_sc : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    cases pa with
    | imm cx =>
      cases pb with
      | imm cy =>
        cases hc; rcases hpa with rfl; rcases hpb with rfl
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
        rintro s' rfl
        exact ⟨opPostDst_gpr_bool (by cases co.evalBits cx cy <;>
          rfl) (updFlags_of_status_eq rfl _),
          scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd_sc (h ▸ hr)),
          fun _ hfl => by
            rw [show x64CmpFlagsOut co w.bits (.imm cx) (.imm cy) (.gpr rd) = none by
              cases w <;> rfl] at hfl
            cases hfl⟩
      | gpr ry =>
        rcases hpa with rfl
        replace hc : (if w != .W64 || fitsImm32 (cx.setWidth 64) then
            some (cmpRegImmIns w ry cx ++ setccOnlyIns rd (condOf co.swap), maskAll, scr)
          else
            let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
            some (mv ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w ry)))] ++
                  setccOnlyIns rd (condOf co), maskAll, scr1)) = some (c, clob, scrOut) := hc
        have hry_sc := hargs ry (List.mem_append_right [] List.mem_cons_self)
        have hfl_eq : x64CmpFlagsOut co w.bits (.imm cx) (.gpr ry) (.gpr rd) =
            some (!(w != .W64 || fitsImm32 (cx.setWidth 64))) := by cases w <;> rfl
        by_cases hcond : (w != .W64 || fitsImm32 (cx.setWidth 64)) = true
        · rw [ite_pos_b hcond] at hc
          cases hc
          exact opCmpScr_useSetcc w co hrd_sc _ vb cx (condOf co.swap) false ⟨rfl, rfl⟩
            (fun lf hlf => by
              rw [hfl_eq, hcond] at hlf; exact (Option.some.inj hlf).symm)
            (by rw [cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (Program.wp.mono (cmpRegImm_scr_wp w ry cx vb s hry_sc hpb.2) fun s1 ⟨hr1, h11, h10,
              hm1, hz1, hst1⟩ =>
              ⟨hr1, hm1, hz1, scrOk_mono hscr (fun r hr => by
                simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact h10 hcond
                · exact h11), hst1⟩)
        · rw [ite_neg_b hcond] at hc
          cases hmv : x64MovImmScr scr (cx.setWidth 64) with | mk mv pair => cases pair with
            | mk r1 scr1 =>
          rw [hmv] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
          have hry_ne_r1 : ry ≠ r1 := fun he => hry_sc (he ▸ hr1_sc)
          exact opCmpScr_useSetcc w co hrd_sc _ cx vb (condOf co) true ⟨rfl, rfl⟩
            (fun lf hlf => by
              rw [hfl_eq, Bool.eq_false_iff.mpr hcond] at hlf
              exact (Option.some.inj hlf).symm)
            (cond_subFlags hwn _ _ _) rfl rfl
            (by
              rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
              rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 r1 ry)) ?_
              rintro s2 rfl
              exact ⟨fun r hr => hfr1 r (fun hm => by
                simp only [List.mem_singleton] at hm
                exact hr (hm ▸ hr1_sc)),
                hm1, hz1, hscr1,
                fun _ => by rw [hfr1 ry (by simp [hry_ne_r1]), hpb.2, hr1_c, setWidth_64_setWidth]⟩)
      | vec _ => cases hc
    | gpr rx =>
      cases pb with
      | vec _ => cases hc
      | gpr ry =>
        rcases Option.bind_eq_some_iff.mp
          (show Option.bind (cmpDirectScrIns scr w (.gpr rx) (.gpr ry))
            (fun p => some (p.1 ++ setccOnlyIns rd (condOf co), maskAll, p.2)) =
            some (c, clob, scrOut) from hc) with ⟨⟨seq, scr1⟩, hseq, hm⟩
        rcases Prod.mk.inj (Option.some.inj hm) with ⟨rfl, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact opCmpScr_useSetcc w co hrd_sc _ va vb (condOf co) true ⟨rfl, rfl⟩
          (fun _ hlf => by
            rw [show x64CmpFlagsOut co w.bits (.gpr rx) _ (.gpr rd) = some true by
              cases w <;> rfl] at hlf
            exact (Option.some.inj hlf).symm)
          (cond_subFlags hwn _ _ _) rfl rfl (cmpDirectScr_wp w scr hseq hargs hscr hpa hpb)
      | imm cy =>
        rcases Option.bind_eq_some_iff.mp
          (show Option.bind (cmpDirectScrIns scr w (.gpr rx) (.imm cy))
            (fun p => some (p.1 ++ setccOnlyIns rd (condOf co), maskAll, p.2)) =
            some (c, clob, scrOut) from hc) with ⟨⟨seq, scr1⟩, hseq, hm⟩
        rcases Prod.mk.inj (Option.some.inj hm) with ⟨rfl, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact opCmpScr_useSetcc w co hrd_sc _ va vb (condOf co) true ⟨rfl, rfl⟩
          (fun _ hlf => by
            rw [show x64CmpFlagsOut co w.bits (.gpr rx) _ (.gpr rd) = some true by
              cases w <;> rfl] at hlf
            exact (Option.some.inj hlf).symm)
          (cond_subFlags hwn _ _ _) rfl rfl (cmpDirectScr_wp w scr hseq hargs hscr hpa hpb)
    | vec _ => cases pb <;> cases hc
  | flag cc =>
    have hnone
        (hx : (if cc == condOf co then none
          else if cc == condOf co.swap then none else none) = some (c, clob, scrOut)) : False := by
      split at hx <;> (try split at hx) <;> cases hx
    cases pa with
    | vec _ => cases pb <;> exact (hnone hc).elim
    | imm cx =>
      cases pb with
      | vec _ => exact (hnone hc).elim
      | imm cy =>
        exact opCmpScr_runDirectFlagScr w co scr hargs hscr hpa hpb hc (by cases w <;> rfl)
      | gpr ry =>
        rcases hpa with rfl
        replace hc : (if cc == condOf co.swap && (w != .W64 || fitsImm32 (cx.setWidth 64)) then
            some (cmpRegImmIns w ry cx, maskAll, scr)
          else if cc == condOf co then
            let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
            some (mv ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w ry)))], maskAll, scr1)
          else if cc == condOf co.swap then
            let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
            some (mv ++ [x64InsI w (.cmp (.reg (regW w ry)) (.reg (regW w r1)))], maskAll, scr1)
          else none) = some (c, clob, scrOut) := hc
        have hflEq : x64CmpFlagsOut co w.bits (.imm cx) (.gpr ry) (.flag cc) =
            (if cc == condOf co.swap && (w != .W64 || fitsImm32 (cx.setWidth 64)) then some false
             else if cc == condOf co then some true
             else if cc == condOf co.swap then some false
             else none) := by cases w <;> rfl
        have hry_sc := hargs ry (List.mem_append_right [] List.mem_cons_self)
        by_cases hcond : (cc == condOf co.swap && (w != .W64 || fitsImm32 (cx.setWidth 64))) = true
        · rw [ite_pos_b hcond] at hc
          have hcond1 := (Bool.and_eq_true ..).mp hcond
          have hcc := (beq_cond_iff cc _).1 hcond1.1
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl, rfl⟩
          exact opCmpScr_finish w co _ vb cx false ⟨rfl, rfl⟩
            (fun lf hlf => by rw [hflEq, hcond] at hlf; exact (Option.some.inj hlf).symm)
            (by rw [hcc, cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
            (Program.wp.mono (cmpRegImm_scr_wp w ry cx vb s hry_sc hpb.2) fun s1 ⟨hr1, h11, h10,
              hm1, hz1, hst1⟩ =>
              ⟨hr1, hm1, hz1, scrOk_mono hscr (fun r hr => by
                simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact h10 hcond1.2
                · exact h11), hst1⟩)
        · rw [ite_neg_b hcond] at hc
          by_cases hcc : (cc == condOf co) = true
          · rw [ite_pos_b hcc] at hc
            have hcc' := (beq_cond_iff cc _).1 hcc
            cases hmv : x64MovImmScr scr (cx.setWidth 64) with | mk mv pair => cases pair with
              | mk r1 scr1 =>
            rw [hmv] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl, rfl⟩
            obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
            have hry_ne_r1 : ry ≠ r1 := fun he => hry_sc (he ▸ hr1_sc)
            exact opCmpScr_finish w co _ cx vb true ⟨rfl, rfl⟩
              (fun lf hlf => by
                rw [hflEq, Bool.eq_false_iff.mpr hcond, hcc] at hlf
                exact (Option.some.inj hlf).symm)
              (hcc'.symm ▸ cond_subFlags hwn co cx vb) rfl rfl
              (by
                rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
                rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
                simp only [emitClean_cons, emitClean_nil]
                refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 r1 ry)) ?_
                rintro s2 rfl
                exact ⟨fun r hr => hfr1 r (fun hm => by
                  simp only [List.mem_singleton] at hm
                  exact hr (hm ▸ hr1_sc)),
                  hm1, hz1, hscr1,
                  fun _ => by rw [hfr1 ry (by simp [hry_ne_r1]), hpb.2, hr1_c,
                    setWidth_64_setWidth]⟩)
          · rw [ite_neg_b hcc] at hc
            obtain ⟨hccs, hc1⟩ := ite_else_none_eq hc; clear hc
            have hcc' := (beq_cond_iff cc _).1 hccs
            cases hmv : x64MovImmScr scr (cx.setWidth 64) with | mk mv pair => cases pair with
              | mk r1 scr1 =>
            rw [hmv] at hc1; simp only [Option.some.injEq, Prod.mk.injEq] at hc1
            rcases hc1 with ⟨rfl, rfl, rfl⟩
            obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
            have hry_ne_r1 : ry ≠ r1 := fun he => hry_sc (he ▸ hr1_sc)
            exact opCmpScr_finish w co _ vb cx false ⟨rfl, rfl⟩
              (fun lf hlf => by
                rw [hflEq, Bool.eq_false_iff.mpr hcond, Bool.eq_false_iff.mpr hcc, hccs] at hlf
                exact (Option.some.inj hlf).symm)
              (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
              (by
                rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
                rintro s1 ⟨hr1_c, hscr1, hfr1, hm1, hz1, _⟩
                simp only [emitClean_cons, emitClean_nil]
                refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 ry r1)) ?_
                rintro s2 rfl
                exact ⟨fun r hr => hfr1 r (fun hm => by
                  simp only [List.mem_singleton] at hm
                  exact hr (hm ▸ hr1_sc)),
                  hm1, hz1, hscr1,
                  fun _ => by rw [hfr1 ry (by simp [hry_ne_r1]), hpb.2, hr1_c,
                    setWidth_64_setWidth]⟩)
    | gpr rx =>
      cases pb with
      | vec _ => exact (hnone hc).elim
      | gpr _ => exact opCmpScr_runDirectFlagScr w co scr hargs hscr hpa hpb hc (by cases w <;> rfl)
      | imm _ => exact opCmpScr_runDirectFlagScr w co scr hargs hscr hpa hpb hc (by cases w <;> rfl)

private theorem selectFlagSeq_cmov_step [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) {rd : Reg64} {va vb : BitVec w.bits} {s : MachineData}
    (hrd : rd ∉ x64Scratch)
    (s1 : MachineData) (scr1 : List (Reg64 × BitVec 64))
    (cc' : CondCode) (src : Reg64) (tVal fVal : BitVec w.bits)
    (hwant : (if cc'.interp s.status then tVal else fVal) = if cc.interp s.status then va else vb)
    (hrd1 : (s1.regs.get64 rd).setWidth w.bits = fVal)
    (hsrc1 : (s1.regs.get64 src).setWidth w.bits = tVal)
    (hfr1 : X64RegFrame s s1 (rd :: x64Scratch)) (hm1 : s1.dmem = s.dmem)
    (hz1 : s1.zmms = s.zmms) (hst1 : s1.status = s.status)
    (hscr1 : ScrOk x64Mach x64Scratch scr1 s1) :
    let cw : Width := if w == .W64 then .W64 else .W32
    _root_.Program.wp [insW cw (.cmovcc cc' (regW cw rd) (.reg (regW cw src)))] (fun s' =>
      (s'.regs.get64 rd).setWidth w.bits = (if cc.interp s.status then va else vb) ∧
      (z32 = true → w = .W32 →
        s'.regs.get64 rd = (if cc.interp s.status then va else vb).setWidth 64) ∧
      X64RegFrame s s' (rd :: x64Scratch) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      x64Mach.UpdFlags x64CondReads s s' maskNone ∧
      ScrOk x64Mach x64Scratch scr1 s') E s1 := by
  intro cw
  have hcw : cw = .W32 ∨ cw = .W64 := by cases w <;> simp [cw]
  have hwle : w.bits ≤ cw.bits := by cases w <;> simp [cw, Width.bits]
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmovcc cw hcw cc' s1 rd src)) ?_
  rintro _ rfl
  refine ⟨?_, fun _ hw => ?_, hfr1.set64 List.mem_cons_self _ s1.status, hm1, hz1,
    updFlags_of_status_eq hst1 _,
    scrOk_mono hscr1 (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
  · rw [Reg64s.get64_set64_same, BitVec.setWidth_setWidth_of_le _ (width_bits_le_64 w), hst1,
    ← hwant]
    cases cc'.interp s.status <;>
      simp [BitVec.setWidth_setWidth_of_le _ hwle, hrd1, hsrc1]
  · subst hw; change _ = _ at hrd1 hsrc1 ⊢
    rw [show cw = .W32 from rfl, Reg64s.get64_set64_same, hst1, ← hwant]
    cases cc'.interp s.status <;> simp [Width.bits, hrd1, hsrc1]

private theorem selectFlagSeq_runRegImm [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) (scr : List (Reg64 × BitVec 64))
    {rd : Reg64} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hrd : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (rg : Reg64) (im vr : BitVec w.bits) (ccSame ccDiff : CondCode)
    (hrg : (s.regs.get64 rg).setWidth w.bits = vr)
    (hwSame : (if ccSame.interp s.status then im else vr) =
      if cc.interp s.status then va else vb)
    (hwDiff : (if ccDiff.interp s.status then vr else im) =
      if cc.interp s.status then va else vb)
    (hseq : (let cw : Width := if w == .W64 then .W64 else .W32
      if rd == rg then
        let p := x64MovImmScr scr (im.setWidth 64)
        some (p.1 ++ [x64InsI cw (.cmovcc ccSame (regW cw rd) (.reg (regW cw p.2.1)))],
          maskNone, p.2.2)
      else
        some ([moviI rd (im.setWidth 64),
          x64InsI cw (.cmovcc ccDiff (regW cw rd) (.reg (regW cw rg)))],
          maskNone, scr)) = some (c, clob, scrOut)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (s'.regs.get64 rd).setWidth w.bits = (if cc.interp s.status then va else vb) ∧
      (z32 = true → w = .W32 →
        s'.regs.get64 rd = (if cc.interp s.status then va else vb).setWidth 64) ∧
      X64RegFrame s s' (rd :: x64Scratch) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      x64Mach.UpdFlags x64CondReads s s' clob ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  dsimp only at hseq
  by_cases hrgd : rd == rg
  · have heq := (beq_reg64_iff rd rg).1 hrgd; subst rg
    simp only [hrgd, ↓reduceIte] at hseq
    cases hmv : x64MovImmScr scr (im.setWidth 64) with
    | mk mv pair => cases pair with | mk rx scr1 =>
    rw [hmv] at hseq; simp only [Option.some.injEq, Prod.mk.injEq] at hseq
    rcases hseq with ⟨rfl, rfl, rfl⟩
    obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
    have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
    rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
    rintro s1 ⟨hrx_c, hscr1, hfr1, hm1, hz1, hst1⟩
    simp only [emitClean_cons, emitClean_nil]
    exact selectFlagSeq_cmov_step z32 w cc hrd s1 scr1 ccSame rx im vr hwSame
      (by rw [hfr1 rd (by simp [hrx_ne_rd.symm]), hrg])
      (by rw [hrx_c, setWidth_64_setWidth])
      (hfr1.mono (fun _ hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact List.mem_cons_of_mem _ hrx_sc))
      hm1 hz1 hst1 hscr1
  · simp only [hrgd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hseq
    rcases hseq with ⟨rfl, rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    have hrgd_ne : rg ≠ rd := fun h => hrgd ((beq_reg64_iff rd rg).2 h.symm)
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (im.setWidth 64))) ?_
    rintro _ rfl
    exact selectFlagSeq_cmov_step z32 w cc hrd _ scr ccDiff rg vr im hwDiff
      (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
      (by rw [Reg64s.get64_set64_of_ne _ rd rg _ hrgd_ne.symm, hrg])
      ((X64RegFrame.of_set64 s rd _ s.status).mono (by simp)) rfl rfl rfl
      (scrOk_mono hscr (fun r hr =>
        Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr)))

public theorem selectFlagSeqScr_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {c : List Instr}
    {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧ ∀ ra, ¬(pa = .gpr ra ∧ pb = .gpr ra ∧ ra = rd))
    (hc : selectFlagSeqScrIns scr w cc pa pb rd = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch)
    (_hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    let want := if cc.interp s.status then va else vb
    _root_.Program.wp (emitClean c) (fun s' =>
      (s'.regs.get64 rd).setWidth w.bits = want ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = want.setWidth 64) ∧
      X64RegFrame s s' (rd :: x64Scratch) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      x64Mach.UpdFlags x64CondReads s s' clob ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  let cw : Width := if w == .W64 then .W64 else .W32
  have hwle : w.bits ≤ cw.bits := by cases w <;> simp [cw, Width.bits]
  cases pa with
  | vec _ => cases pb <;> cases hc
  | gpr ra =>
    have hra := hpa.2
    cases pb with
    | vec _ => cases hc
    | gpr rb =>
      rcases Option.map_eq_some_iff.mp
        (hc : (selectFlagSeqIns w cc (.gpr ra) (.gpr rb) rd).map
          (fun (c0, cl0) => (c0, cl0, scr)) = some (c, clob, scrOut)) with ⟨⟨seq, cl0⟩, hseq, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      replace hseq : (if ra == rb then some (if ra == rd then [] else [movWI cw rd ra], maskNone)
        else if rd == rb then
          some ([x64InsI cw (.cmovcc cc (regW cw rd) (.reg (regW cw ra)))], maskNone)
        else if rd == ra then
          some ([x64InsI cw (.cmovcc (x64NegCond cc) (regW cw rd) (.reg (regW cw rb)))], maskNone)
        else some ([movWI cw rd rb,
          x64InsI cw (.cmovcc cc (regW cw rd) (.reg (regW cw ra)))], maskNone)) =
          some (seq, cl0) := hseq
      by_cases hab : ra == rb
      · have heq := (beq_reg64_iff ra rb).1 hab; subst rb
        simp only [hab, ↓reduceIte] at hseq
        have hwant : (if cc.interp s.status then va else vb) = va := by
          have hv : va = vb := hra.symm.trans hpb.2; subst hv; cases cc.interp s.status <;> rfl
        by_cases har : ra == rd
        · have heq := (beq_reg64_iff ra rd).1 har; subst ra
          simp only [har, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hseq
          rcases hseq with ⟨rfl, rfl⟩
          exact _root_.Program.wp_nil ⟨by rw [hwant, hra],
            fun hz1 _ => absurd ⟨rfl, rfl, rfl⟩ ((hz hz1).2 rd),
            X64RegFrame.refl _ _, rfl, rfl, updFlags_of_status_eq rfl _, hscr⟩
        · simp only [har, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hseq
          rcases hseq with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW cw s rd ra)) ?_
          rintro _ rfl
          refine ⟨by rw [hwant, Reg64s.get64_set64_same, setWidth_movWVal_of_le cw hwle, hra],
            fun _ hw => by subst hw; simp [show cw = .W32 from rfl, movWVal, hwant, hra],
            (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
            updFlags_of_status_eq rfl _,
            scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hseq
        have hrb := hpb.2
        by_cases hrbd : rd == rb
        · have heq := (beq_reg64_iff rd rb).1 hrbd; subst rb
          simp only [hrbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hseq
          rcases hseq with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          exact selectFlagSeq_cmov_step z32 w cc hrd s scr cc ra va vb rfl hrb hra
            (X64RegFrame.refl _ _) rfl rfl rfl hscr
        · simp only [hrbd, Bool.false_eq_true, ↓reduceIte] at hseq
          by_cases hrad : rd == ra
          · have heq := (beq_reg64_iff rd ra).1 hrad; subst ra
            simp only [hrad, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hseq
            rcases hseq with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            exact selectFlagSeq_cmov_step z32 w cc hrd s scr (x64NegCond cc) rb vb va
              (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl)
              hra hrb (X64RegFrame.refl _ _) rfl rfl rfl hscr
          · simp only [hrad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hseq
            rcases hseq with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            have hrad_ne : ra ≠ rd := fun h => hrad ((beq_reg64_iff rd ra).2 h.symm)
            refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW cw s rd rb)) ?_; rintro _ rfl
            exact selectFlagSeq_cmov_step z32 w cc hrd _ scr cc ra va vb rfl
              (by rw [Reg64s.get64_set64_same, setWidth_movWVal_of_le cw hwle, hrb])
              (by rw [Reg64s.get64_set64_of_ne _ rd ra _ hrad_ne.symm, hra])
              ((X64RegFrame.of_set64 s rd _ s.status).mono (by simp)) rfl rfl rfl
              (scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
                fun h => hrd (h ▸ hr)))
    | imm cb =>
      rcases hpb with rfl
      exact selectFlagSeq_runRegImm z32 w cc scr hrd hscr ra cb va (x64NegCond cc) cc hra
        (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl) rfl hc
  | imm ca =>
    rcases hpa with rfl
    cases pb with
    | vec _ => cases hc
    | gpr rb =>
      exact selectFlagSeq_runRegImm z32 w cc scr hrd hscr rb ca vb cc (x64NegCond cc) hpb.2 rfl
        (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl) hc
    | imm cb =>
      rcases hpb with rfl
      replace hc : (if ca == cb then some ([moviI rd (ca.setWidth 64)], maskNone, scr)
        else if ca == 1#w.bits && cb == 0#w.bits then some (setccMoveIns rd cc, maskNone, scr)
        else if ca == 0#w.bits && cb == 1#w.bits then
          some (setccMoveIns rd (x64NegCond cc), maskNone, scr)
        else match selectFlagMaskIns w cc ca cb rd with
          | some p => some (p.1, p.2, scr)
          | none =>
            let m := x64MovImmScr scr (ca.setWidth 64)
            some ([moviI rd (cb.setWidth 64)] ++ m.1 ++
              [x64InsI cw (.cmovcc cc (regW cw rd) (.reg (regW cw m.2.1)))], maskNone, m.2.2)) =
        some (c, clob, scrOut) := hc
      by_cases heq : (ca == cb) = true
      · have hcab := beq_iff_eq.mp heq; subst hcab
        simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
        rintro _ rfl
        have hw0 : (if cc.interp s.status then ca else ca) = ca := by cases cc.interp s.status <;>
          rfl
        exact ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hw0],
          fun _ hw => by subst hw; rw [Reg64s.get64_set64_same, hw0],
          (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
          updFlags_of_status_eq rfl _,
          scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases h10 : (ca == 1#w.bits && cb == 0#w.bits) = true
        · rcases Bool.and_eq_true_iff.mp h10 with ⟨h1, h0⟩
          have h1' := beq_iff_eq.mp h1; have h0' := beq_iff_eq.mp h0
          simp only [h10, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          refine Program.wp.mono (wp_setccMove s rd cc) ?_
          rintro _ rfl
          have hw0 : (if cc.interp s.status then ca else cb) = BitVec.ofNat w.bits
            (cc.interp s.status).toNat := by
            rw [h1', h0']; cases cc.interp s.status <;> rfl
          exact ⟨by rw [Reg64s.get64_set64_same, hw0]; cases w <;> cases cc.interp s.status <;> rfl,
            fun _ hw => by subst hw; rw [Reg64s.get64_set64_same, hw0]; cases cc.interp s.status <;>
              rfl,
            (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
            updFlags_of_status_eq rfl _,
            scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
        · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h01 : (ca == 0#w.bits && cb == 1#w.bits) = true
          · rcases Bool.and_eq_true_iff.mp h01 with ⟨h0, h1⟩
            have h0' := beq_iff_eq.mp h0; have h1' := beq_iff_eq.mp h1
            simp only [h01, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl, rfl⟩
            refine Program.wp.mono (wp_setccMove s rd (x64NegCond cc)) ?_
            rintro _ rfl
            have hbool (b : Bool) : (if b then ca else cb) = BitVec.ofNat w.bits (!b).toNat := by
              rw [h0', h1']; cases b <;> rfl
            exact ⟨by
                rw [Reg64s.get64_set64_same, hbool, x64NegCond_interp]
                generalize cc.interp s.status = b
                cases w <;> cases b <;> rfl,
              fun _ hw => by
                subst hw; rw [Reg64s.get64_set64_same, hbool, x64NegCond_interp]
                generalize cc.interp s.status = b; cases b <;> rfl,
              (X64RegFrame.of_set64 s rd _ s.status).mono (by simp), rfl, rfl,
              updFlags_of_status_eq rfl _,
              scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
          · simp only [h01, Bool.false_eq_true, ↓reduceIte] at hc
            cases hfm : selectFlagMaskIns w cc ca cb rd with
            | some p =>
              rcases p with ⟨c0, cl0⟩
              rw [hfm] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩
              refine Program.wp.mono (wp_selectFlagMask_z z32 w cc hfm) ?_
              rintro s' ⟨h1, h2, hfr, hdm, hzm, hcl⟩
              exact ⟨h1, h2, hfr.mono (by simp), hdm, hzm, hcl ▸ updFlags_maskAll _ _,
                scrOk_mono hscr fun r hr => hfr r fun hm' => hrd (List.mem_singleton.mp hm' ▸ hr)⟩
            | none =>
              rw [hfm] at hc
              cases hmv : x64MovImmScr scr (ca.setWidth 64) with | mk mv pair => cases pair with
                | mk rx scr1 =>
              rw [hmv] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
              rcases hc with ⟨rfl, rfl, rfl⟩
              obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr (E := E) hmv hscr
              have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
              simp only [emitClean_append, emitClean_cons, emitClean_nil]
              refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (cb.setWidth 64))) ?_
              rintro _ rfl
              have hscr0' : ScrOk x64Mach x64Scratch scr
                  { s with regs := s.regs.set64 rd (cb.setWidth 64) } :=
                scrOk_mono hscr
                  (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))
              obtain ⟨_, hmv_wp'⟩ := wp_x64MovImmScr (E := E) hmv hscr0'
              refine Program.wp.append hmv_wp' ?_
              rintro s2 ⟨hrx_c, hscr2, hfr2, hm2, hz2, hst2⟩
              exact selectFlagSeq_cmov_step z32 w cc hrd s2 scr1 cc rx ca cb rfl
                (by
                  rw [hfr2 rd (by simp [hrx_ne_rd.symm]), Reg64s.get64_set64_same,
                    setWidth_64_setWidth])
                (by rw [hrx_c, setWidth_64_setWidth])
                ((X64RegFrame.of_set64 s rd _ s.status).trans hfr2 |>.mono fun _ hr => by
                  simp only [List.mem_append, List.mem_singleton] at hr
                  rcases hr with rfl | rfl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ hrx_sc)
                hm2 hz2 hst2 hscr2

private theorem fallsTo_bmi2Shift_scr (w : Width) (hw : w = .W32 ∨ w = .W64) (sk : ShiftKind)
    {bmiOp : Reg w → RegOrMem w → Reg w → Operation w} (hbmi : sk.toBmi2Op? = some bmiOp)
    (s : MachineData) (rd ra rb : Reg64) :
    Directive.FallsTo (insW w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits) ∧
        (w = .W32 → rv = (sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits)).setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  have hm32 : ∀ n : Nat, n &&& 31 = n % 32 := fun n => by rw [h5, Nat.and_two_pow_sub_one_eq_mod]
  have hm64 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => by rw [h6, Nat.and_two_pow_sub_one_eq_mod]
  cases sk <;> cases hbmi
  all_goals
    rcases hw with rfl | rfl
    · simp only [insW, regW, t_step_simp, MachineData.setReg, Reg64s.set]
      refine hcont _ ⟨_, ?_, ?_, rfl⟩
      · delta ShiftKind.eval Width.bits; dsimp only
        simp only [BitVec.zeroExtend_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, hm32]
        try rfl
      · intro _; delta ShiftKind.eval Width.bits; dsimp only
        simp only [BitVec.zeroExtend_eq_setWidth, hm32]
        try rfl
    · simp only [insW, regW, t_step_simp, MachineData.setReg, Reg64s.set]
      refine hcont _ ⟨_, ?_, (fun h => by cases h), rfl⟩
      delta ShiftKind.eval Width.bits; dsimp only
      simp only [BitVec.setWidth_eq, hm64]
      try rfl

private theorem fallsTo_rorx_scr (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd ra : Reg64) (cnt : Nat) (hcnt : cnt < w.bits) :
    Directive.FallsTo (insW w (.rorx (regW w rd) (.reg (regW w ra)) (.int64 (Int64.ofNat cnt)))) s
      (fun s' =>
        ∃ rv, rv.setWidth w.bits = ((s.regs.get64 ra).setWidth w.bits).rotateRight cnt ∧
          (w = .W32 → rv = (((s.regs.get64 ra).setWidth w.bits).rotateRight cnt).setWidth 64) ∧
          s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  have h256 : cnt < 256 := by rcases hw with rfl | rfl <;> simp only [Width.bits] at hcnt <;> omega
  have htk : ((Int64.ofNat cnt).toBitVec.take 8).toNat = cnt := by
    simp only [BitVec.take, BitVec.extractLsb'_toNat, Int64.ofNat, Int64.toBitVec,
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h256 (by decide)), Nat.mod_eq_of_lt h256]
  rcases hw with rfl | rfl <;>
    simp only [insW, regW, t_step_simp, MachineData.setReg, Reg64s.set,
      Width.bits, ConstExpr.interp!, htk] at hcnt ⊢
  · rw [h5, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 5 : Nat) = 32 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, by simp, (fun _ => by simp), rfl⟩
  · rw [h6, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 6 : Nat) = 64 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, by simp, (fun h => by cases h), rfl⟩

private theorem fallsTo_shift_imm_scr (w : Width) (sk : ShiftKind) (s : MachineData) (rd : Reg64)
    (k : Nat) (hk_lt : k < w.bits) (hk0 : k ≠ 0) :
    Directive.FallsTo (insW w (sk.toOp (.reg (regW w rd)) (.imm8 (.int64 (Int64.ofNat k))))) s
      (fun s' => ∃ rv status, rv.setWidth w.bits = sk.eval ((s.regs.get64 rd).setWidth w.bits) k ∧
        (w = .W32 → rv = (sk.eval ((s.regs.get64 rd).setWidth w.bits) k).setWidth 64) ∧
        (sk.isRot = true →
          status.pf = s.status.pf ∧ status.zf = s.status.zf ∧ status.sf = s.status.sf) ∧
        s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ p next _ P hcont
  let a : BitVec w.bits := (s.regs.get64 rd).setWidth w.bits
  have hk_lt256 : k < 256 := Nat.lt_of_lt_of_le hk_lt (by cases w <;> decide)
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  have htk : ((Int64.ofNat k).toBitVec.take 8).toNat = k := by
    simp only [BitVec.take, BitVec.extractLsb'_toNat, Int64.ofNat, Int64.toBitVec,
      BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hk_lt256 (by decide)), Nat.mod_eq_of_lt hk_lt256]
  have htk_31 (hw : w ≠ .W64) : ((Int64.ofNat k).toBitVec.take 8).toNat &&& 31 = k := by
    rw [htk, h5, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    cases w <;> simp only [Width.bits] at hk_lt <;> first | omega | exact absurd rfl hw
  have htk_63 : ((Int64.ofNat k).toBitVec.take 8).toNat &&& 63 = k := by
    rw [htk, h6, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    cases w <;> simp only [Width.bits] at hk_lt <;> omega
  have finish : ∀ (st : StatusFlags) (v : BitVec w.bits), v = sk.eval a k →
      (sk.isRot = true → st.pf = s.status.pf ∧ st.zf = s.status.zf ∧ st.sf = s.status.sf) →
      (next { s with regs := s.regs.set (regW w rd) v, status := st }).All P := by
    intro st v hv hrot
    dsimp only [a] at hv
    rcases w with _ | _ | _ | _ <;> simp only [regW, Reg64s.set]
    · exact hcont _ ⟨_, st, by rw [replaceLow_setWidth_le (by decide), hv], (fun h => by cases h),
      hrot, rfl⟩
    · exact hcont _ ⟨_, st, by rw [replaceLow_setWidth_le (by decide), hv], (fun h => by cases h),
      hrot, rfl⟩
    · exact hcont _ ⟨_, st, by simp [Width.bits, hv], (fun _ => by simp [hv]), hrot, rfl⟩
    · exact hcont _ ⟨_, st, by simp [Width.bits, hv], (fun h => by cases h), hrot, rfl⟩
  have hk0' : (k == 0) = false := beq_false_of_ne hk0
  have heff : ∀ (c : Bool) (v : Bool) (k0 : Bool → Effects),
      (∀ x, (k0 x).All P) → (if c = true then k0 v else undefined k0).All P := fun c v k0 h => by
    cases c
    · exact h
    · exact h v
  have hrotTac : sk.isRot = true →
    s.status.pf = s.status.pf ∧ s.status.zf = s.status.zf ∧ s.status.sf = s.status.sf :=
    fun _ => ⟨rfl, rfl, rfl⟩
  cases w with
  | W8 | W16 | W32 =>
    have htk31 := htk_31 (by decide)
    cases sk <;> (
      delta ShiftKind.toOp; dsimp +zeta only [insW, x64InsI, regW, Directive.interp,
        Instr.interp, Operation.interp]
      simp only [t_step_simp, MachineData.set, MachineData.setReg,
        htk31, hk0', Bool.false_eq_true, ↓reduceIte, hk_lt, Kraken.Effects.All]
      (try intro _af); (try refine heff _ _ _ fun _of => ?_)
      exact finish _ _ rfl (by
        first
        | exact fun h => False.elim (Bool.false_ne_true h)
        | exact hrotTac))
  | W64 =>
    cases sk <;> (
      delta ShiftKind.toOp; dsimp +zeta only [insW, x64InsI, regW, Directive.interp,
        Instr.interp, Operation.interp]
      simp only [t_step_simp, MachineData.set, MachineData.setReg,
        htk_63, hk0', Bool.false_eq_true, ↓reduceIte, hk_lt, Kraken.Effects.All]
      (try intro _af); (try refine heff _ _ _ fun _of => ?_)
      exact finish _ _ rfl (by
        first
        | exact fun h => False.elim (Bool.false_ne_true h)
        | exact hrotTac))

public theorem opCopyBits_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧ pa ≠ .gpr rd)
    (hc : opCopyBitsIns w pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) va ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = va.setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases pa with
  | vec _ => cases hc
  | imm ca =>
    dsimp only [opCopyBitsIns] at hc
    cases hc; rcases hpa with rfl
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
    rintro s' rfl
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => by rw [Reg64s.get64_set64_same], rfl,
      x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
        fun h => hr (List.mem_singleton.mpr h.symm))
        rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opCopyBitsIns] at hc
    by_cases hrs : (rs == rd) = true
    · rw [ite_pos_b hrs] at hc
      have heq := (beq_reg64_iff rs rd).1 hrs; subst heq
      have hnz : z32 = false := by
        cases hb : z32 with
        | false => rfl
        | true => exact absurd rfl (hz hb).2
      subst hnz; cases hc
      exact _root_.Program.wp_nil ⟨hpa, (fun h => by cases h), rfl, Machine.Frame.refl _ _ _ _ _⟩
    · rw [ite_neg_b hrs] at hc; cases hc
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s rd rs)) ?_
      rintro s' rfl
      refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_movWVal,
        hpa.2]),
        fun _ hw => by subst hw; rw [Reg64s.get64_set64_same]; dsimp only [movWVal]; rw [hpa.2],
        rfl, x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
          fun h => hr (List.mem_singleton.mpr h.symm))
          rfl (updFlags_of_status_eq rfl _)⟩

private theorem ofShift?_eq_shift : ∀ {k : Nat} {sc : AddrScale},
    AddrScale.ofShift? k = some sc → k = sc.shift
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h => by cases h; rfl
  | _ + 4, _, h => by cases h

private theorem opShift_imm_fb_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (sk : ShiftKind) {pa : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {cb : BitVec w.bits} {rd : Reg64} {c : List Instr} {clob : FlagMask}
    {va : BitVec w.bits} {s : MachineData}
    (hcnt_lt : cb.toNat % w.bits < w.bits) (hcnt_ne : cb.toNat % w.bits ≠ 0)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (h : (do
        let setup ← match pa with
          | .gpr ra => some (if ra == rd then [] else [movWI w rd ra])
          | .imm ca => some [moviI rd (ca.setWidth 64)]
          | .vec _ => none
        let clob := if sk.isRot then maskCF ||| maskOF else maskAll
        some (setup ++ [x64InsI w (sk.toOp (.reg (regW w rd))
          (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))], clob)) = some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) (sk.eval va (cb.toNat % w.bits)) ∧
      (z32 = true → w = .W32 →
        s'.regs.get64 rd = (sk.eval va (cb.toNat % w.bits)).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  have hsetup : ∃ seq : List Instr, c = seq ++ [x64InsI w (sk.toOp (.reg (regW w rd))
      (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))] ∧
      clob = (if sk.isRot then maskCF ||| maskOF else maskAll) ∧
      _root_.Program.wp (emitClean seq) (fun s1 => (s1.regs.get64 rd).setWidth w.bits = va ∧
        (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
        s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
    cases pa with
    | vec _ => cases h
    | gpr ra =>
      rcases h with ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, by
        simpa [emitClean_ite, emitClean_cons, emitClean_nil,
          movW] using wp_optMovW w s rd ra hpa.2⟩
    | imm ca =>
      rcases hpa with rfl; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, rfl, rfl, by
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
        rintro s1 rfl
        exact ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth],
          fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl, rfl⟩⟩
  obtain ⟨seq, rfl, rfl, hpre⟩ := hsetup
  rw [emitClean_append]; refine Program.wp.append hpre ?_
  rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp
    (fallsTo_shift_imm_scr w sk s1 rd _ hcnt_lt hcnt_ne)) ?_
  rintro s2 ⟨rv, st, hrv, hrvz, hrot, rfl⟩
  refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
    fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, hrd1],
    hm1, x64_frame_of_eq ?_ hz1 ?_⟩
  · intro r hr; simp only [List.mem_singleton] at hr
    rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr]
  · cases hrt : sk.isRot
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact updFlags_maskAll _ _
    · simp only [↓reduceIte]
      obtain ⟨hpf, hzf, hsf⟩ := hrot hrt
      exact updFlags_maskCF_OF (by rw [hpf, hst1]) (by rw [hzf, hst1]) (by rw [hsf, hst1])

private theorem opShiftIns_imm_eq (w : Width) (sk : ShiftKind)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (cb : BitVec w.bits) (rd : Reg64) :
    opShiftIns w sk pa (.imm cb) rd =
      (let cnt := cb.toNat % w.bits
       let fb := do
         let setup ← match pa with
           | .gpr ra => some (if ra == rd then [] else [movWI w rd ra])
           | .imm ca => some [moviI rd (ca.setWidth 64)]
           | .vec _ => none
         let clob := if sk.isRot then maskCF ||| maskOF else maskAll
         some (setup ++ [x64InsI w (sk.toOp (.reg (regW w rd))
           (.imm8 (.int64 (Int64.ofNat cnt))))], clob)
       if cnt == 0 then opCopyBitsIns w pa rd
       else if (w == .W32 || w == .W64) && sk.isRot then
         let rorCnt := if sk == .rotl then w.bits - cnt else cnt
         match pa with
         | .gpr ra => some ([x64InsI w (.rorx (regW w rd) (.reg (regW w ra))
             (.int64 (Int64.ofNat rorCnt)))], maskNone)
         | .imm ca => some ([moviI rd ((sk.eval ca cnt).setWidth 64)], maskNone)
         | .vec _ => none
       else if (w == .W32 || w == .W64) && sk == .shl then match pa with
         | .gpr ra => match AddrScale.ofShift? cnt with
           | some sc =>
             if ra != rd && ra != .rsp then
               some ([x64InsI w (.lea (regW w rd) (atIdx ra sc 0))], maskNone)
             else fb
           | none => fb
         | _ => fb
       else fb) := by
  cases pa with
  | gpr ra =>
    delta opShiftIns; dsimp +zetaHave only; cases AddrScale.ofShift? (cb.toNat % w.bits) <;> rfl
  | imm _ | vec _ => rfl

public theorem opShift_imm_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (sk : ShiftKind) {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits}
    {rd : Reg64} {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧ cb.toNat % 32 ≠ 0)
    (hc : opShiftIns w sk pa (.imm cb) rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) (sk.eval va (cb.toNat % w.bits)) ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = (sk.eval va (cb.toNat % w.bits)).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  rw [opShiftIns_imm_eq] at hc
  dsimp only at hc
  by_cases hcnt : (cb.toNat % w.bits == 0) = true
  · simp only [hcnt, ↓reduceIte] at hc
    have hnz : z32 = false := by
      cases hb : z32; rfl; exact absurd (beq_iff_eq.mp hcnt) (by
        have ⟨hw, hne⟩ := hz hb; subst hw; exact hne)
    subst hnz; rw [beq_iff_eq.mp hcnt, sk.eval_zero]
    exact opCopyBits_rd_wp false w (fun h => by cases h) hc hpa
  · have hcnt_ne : cb.toNat % w.bits ≠ 0 := fun h => hcnt ((beq_iff_eq).2 h)
    have hcnt_lt : cb.toNat % w.bits < w.bits := Nat.mod_lt _ (width_bits_pos w)
    simp only [hcnt, Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hbmi : ((w == .W32 || w == .W64) && sk.isRot) = true
    · simp only [hbmi, ↓reduceIte] at hc
      have hw : w = .W32 ∨ w = .W64 := by cases w <;> simp at hbmi ⊢
      have hrot : sk.isRot = true := (Bool.and_eq_true .. |>.mp hbmi).2
      have hrot_eq : va.rotateRight
        (if sk == .rotl then w.bits - cb.toNat % w.bits else cb.toNat % w.bits) =
          sk.eval va (cb.toNat % w.bits) := by
        cases sk <;> first | cases hrot | skip
        · change va.rotateRight (w.bits - cb.toNat % w.bits) = va.rotateLeft (cb.toNat % w.bits)
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_rotateRight,
            BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and,
            Nat.mod_eq_of_lt (show w.bits - cb.toNat % w.bits < w.bits by omega),
            Nat.mod_eq_of_lt hcnt_lt,
              show w.bits - (w.bits - cb.toNat % w.bits) = cb.toNat % w.bits from by omega]
        · rfl
      have hrot_lt :
        (if sk == .rotl then w.bits - cb.toNat % w.bits else cb.toNat % w.bits) < w.bits := by
        by_cases h : (sk == .rotl) = true
        · rw [ite_pos_b h]; omega
        · rw [ite_neg_b h]; omega
      cases pa with
      | vec _ => cases hc
      | gpr ra =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_rorx_scr w hw s rd ra _ hrot_lt)) ?_
        rintro s' ⟨rv, hrv, hrvz, rfl⟩
        refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hpa.2, hrot_eq]),
          fun _ hw' => by rw [Reg64s.get64_set64_same, hrvz hw', hpa.2, hrot_eq],
          rfl, x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
            fun h => hr (List.mem_singleton.mpr h.symm))
            rfl (updFlags_of_status_eq rfl _)⟩
      | imm ca =>
        rcases hpa with rfl; simp only [Option.some.injEq, Prod.mk.injEq] at hc;
          rcases hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
        rintro s' rfl
        refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
          fun _ _ => by rw [Reg64s.get64_set64_same],
          rfl, x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
            fun h => hr (List.mem_singleton.mpr h.symm))
            rfl (updFlags_of_status_eq rfl _)⟩
    · simp only [hbmi, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hlea : ((w == .W32 || w == .W64) && sk == .shl) = true
      · rw [ite_pos_b hlea] at hc
        obtain ⟨hw_b, hsh_b⟩ := Bool.and_eq_true_iff.mp hlea
        cases pa with
        | gpr ra =>
          cases hsc : AddrScale.ofShift? (cb.toNat % w.bits) with
          | none => rw [hsc] at hc; exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc
          | some sc =>
            rw [hsc] at hc; dsimp only at hc
            by_cases hr : (ra != rd && ra != .rsp) = true
            · rw [ite_pos_b hr] at hc; cases hc
              have hw : w = .W32 ∨ w = .W64 := by
                cases w <;> first | exact .inl rfl | exact .inr rfl | cases hw_b
              have hk_eq : cb.toNat % w.bits = sc.shift := ofShift?_eq_shift hsc
              have hsh : sk = .shl := beq_iff_eq.mp hsh_b
              subst hsh
              have hval : (va <<< sc.shift) = ShiftKind.shl.eval va (cb.toNat % w.bits) :=
                by rw [hk_eq]; rfl
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaIdx_z w hw s rd ra sc 0)) ?_
              rintro s' ⟨rv, hrv, hrvz, rfl⟩
              refine ⟨(GprHolds.bits_iff w _ _).2 (by
                  rw [Reg64s.get64_set64_same, hrv, hpa.2, Int64.toBitVec_zero,
                    BitVec.setWidth_zero, BitVec.add_zero, hval]),
                fun _ hw' => by
                  rw [Reg64s.get64_set64_same, hrvz hw', hpa.2, Int64.toBitVec_zero,
                    BitVec.setWidth_zero, BitVec.add_zero, hval],
                rfl, x64_frame_of_eq (fun r hr' => Reg64s.get64_set64_of_ne _ rd r _
                  fun h => hr' (List.mem_singleton.mpr h.symm))
                  rfl (updFlags_of_status_eq rfl _)⟩
            · rw [ite_neg_b hr] at hc; exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc
        | _ => exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc
      · rw [ite_neg_b hlea] at hc; exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc

public theorem opShiftScr_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (sk : ShiftKind) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {c : List Instr}
    {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (hz : z32 = true → w = .W32 ∧ match pb with
      | .imm cb => cb.toNat % 32 ≠ 0 | .gpr _ => true | _ => False)
    (hc : opShiftScrIns scr w sk pa pb rd = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostZ z32 w rd (sk.eval va (vb.toNat % w.bits)) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  have hbmi : ∃ bmiOp : Reg w → RegOrMem w → Reg w → Operation w, sk.toBmi2Op? = some bmiOp := by
    rcases hsk with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  obtain ⟨bmiOp, hbmi_eq⟩ := hbmi
  unfold opShiftScrIns at hc
  dsimp +zetaHave only at hc
  rw [hbmi_eq] at hc
  cases pb with
  | vec _ =>
    by_cases hw_b : (w == .W32 || w == .W64) = true
    · rw [ite_pos_b hw_b] at hc; cases pa <;> cases hc
    · rw [ite_neg_b hw_b] at hc; cases hc
  | imm cb =>
    rcases hpb with rfl
    have hfb : (opShiftIns w sk pa (.imm cb) rd).map (fun p => (p.1, p.2, scr)) =
        some (c, clob, scrOut) := by
      by_cases hw_b : (w == .W32 || w == .W64) = true
      · rw [ite_pos_b hw_b] at hc; cases pa <;> exact hc
      · rw [ite_neg_b hw_b] at hc; exact hc
    rcases Option.map_eq_some_iff.mp hfb with ⟨⟨c0, cl0⟩, hc0, hmk⟩
    simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
    refine Program.wp.mono (opShift_imm_rd_wp z32 w sk (fun h => let ⟨hw, hm⟩ := hz h;
        ⟨hw, by cases hw; exact hm⟩) hc0 hpa) ?_
    rintro s' ⟨hg, hzv, hm, hfr⟩
    exact ⟨⟨⟨hg, hm, hfr.weaken (fun _ hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self)
        (fun _ hf => hf) (by simp)⟩, hzv⟩,
      scrOk_mono hscr (fun r hr => hfr.1 r fun hm' => hrd (by
        simp only [List.mem_singleton] at hm'; exact hm' ▸ hr))⟩
  | gpr rb =>
    have hrb_sc := hargs rb (List.mem_append_right _ List.mem_cons_self)
    by_cases hw3264 : (w == .W32 || w == .W64) = true
    · have hw : w = .W32 ∨ w = .W64 := by cases w <;> simp at hw3264 ⊢
      rw [ite_pos_b hw3264] at hc
      cases pa with
      | vec vm =>
        dsimp only at hc
        rcases Option.map_eq_some_iff.mp hc with ⟨_, hc0, _⟩
        have hnone : opShiftIns w sk (.vec vm) (.gpr rb) rd = none := by
          rcases hw with rfl | rfl <;> rcases hsk with rfl | rfl | rfl <;> rfl
        rw [hnone] at hc0; cases hc0
      | imm ca =>
        rcases hpa with rfl; dsimp only at hc
        cases hmv : x64MovImmScr scr (ca.setWidth 64) with | mk mv pair => cases pair with
          | mk rx scr1 =>
        rw [hmv] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl, rfl⟩
        obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
        have hrb_ne_rx : rb ≠ rx := fun he => hrb_sc (he ▸ hrx_sc)
        have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
        rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
        rintro s1 ⟨hrx_c, hscr1, hfr1, hm1, hz1, hst1⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_bmi2Shift_scr w hw sk hbmi_eq s1 rd rx rb)) ?_
        rintro s2 ⟨rv, hrv, hrvz, rfl⟩
        have hrx1 : (s1.regs.get64 rx).setWidth w.bits = ca := by rw [hrx_c, setWidth_64_setWidth]
        have hrb1 : (s1.regs.get64 rb).setWidth w.bits = vb := by
          rw [hfr1 rb (by simp [hrb_ne_rx]), hpb.2]
        have hres : rv.setWidth w.bits = sk.eval ca (vb.toNat % w.bits) := by rw [hrv, hrx1, hrb1]
        refine ⟨OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, hres])
            (fun _ hw' => by rw [Reg64s.get64_set64_same, hrvz hw', hrx1, hrb1])
            hm1 ((hfr1.mono (fun _ hm => by
              simp only [List.mem_singleton] at hm; exact hm ▸ hrx_sc)).cons_set64 rd _ s1.status)
            hz1 (updFlags_of_status_eq hst1 _),
          scrOk_mono hscr1 (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
      | gpr ra =>
        dsimp only at hc
        rcases Option.map_eq_some_iff.mp hc with ⟨⟨c0, cl0⟩, hc0, hmk⟩
        rw [ite_pos_b hw3264] at hmk
        simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
        have hgpr : opShiftIns w sk (.gpr ra) (.gpr rb) rd =
            some ([x64InsI w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))], maskNone) := by
          rcases hw with rfl | rfl <;> rcases hsk with rfl | rfl | rfl <;>
            (cases hbmi_eq; rfl)
        rw [hgpr] at hc0; cases hc0
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_bmi2Shift_scr w hw sk hbmi_eq s rd ra rb)) ?_
        rintro s' ⟨rv, hrv, hrvz, rfl⟩
        have hres : rv.setWidth w.bits = sk.eval va (vb.toNat % w.bits) := by rw [hrv, hpa.2, hpb.2]
        exact ⟨OpPostZ.of_set64 hres (fun _ hw' => by rw [hrvz hw', hpa.2, hpb.2])
            (updFlags_of_status_eq rfl _),
          scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
    · rw [ite_neg_b hw3264] at hc
      have hc' : (opShiftIns w sk pa (.gpr rb) rd).map (fun p => (p.1, p.2, [])) =
          some (c, clob, scrOut) := by
        cases pa with
        | gpr _ => rw [ite_neg_b hw3264] at hc; exact hc
        | imm _ | vec _ => exact hc
      rcases Option.map_eq_some_iff.mp hc' with ⟨⟨c0, cl0⟩, hc0, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      refine Program.wp.mono (opShift_spec w sk hc0 hrd hargs hpa hpb) ?_
      rintro s' hpost
      refine ⟨⟨hpost, fun hz1 => absurd (hz hz1).1 (by cases w <;> simp at hw3264 ⊢)⟩,
        fun _ hp => by cases hp⟩

public theorem opNeg_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hc : opNegIns w pa rd = some (c, clob)) (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) (-va) ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = (-va).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases pa with
  | vec _ => cases hc
  | imm ca =>
    dsimp only [opNegIns] at hc
    cases hc; rcases hpa with rfl; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd ((-ca).setWidth 64))) ?_
    rintro s' rfl
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => by rw [Reg64s.get64_set64_same], rfl,
      x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
        fun h => hr (List.mem_singleton.mpr h.symm))
        rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opNegIns] at hc; cases hc
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w s rd rs hpa.2) ?_
    rintro s1 ⟨hrd1, hr1, hm1, hz1, _⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z w s1 rd)) ?_
    rintro s2 ⟨rv, st, hrv, hrvz, _, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, hrd1],
      hm1, x64_frame_of_eq (fun r hr => by
        simp only [List.mem_singleton] at hr
        rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr]) hz1 (updFlags_maskAll _ _)⟩

public theorem opNot_rd_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hc : opNotIns w pa rd = some (c, clob)) (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) (~~~va) ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = (~~~va).setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' [rd] [] clob) E s := by
  cases pa with
  | vec _ => cases hc
  | imm ca =>
    dsimp only [opNotIns] at hc
    cases hc; rcases hpa with rfl; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd ((~~~ca).setWidth 64))) ?_
    rintro s' rfl
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => by rw [Reg64s.get64_set64_same], rfl,
      x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
        fun h => hr (List.mem_singleton.mpr h.symm))
        rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opNotIns] at hc; cases hc
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w s rd rs hpa.2) ?_
    rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_notW_z w s1 rd)) ?_
    rintro s2 ⟨rv, hrv, hrvz, rfl⟩
    refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, hrd1],
      hm1, x64_frame_of_eq (fun r hr => by
        simp only [List.mem_singleton] at hr
        rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
          hr1 r hr]) hz1 (updFlags_of_status_eq hst1 _)⟩

end LeanQbe.T.Amd64
