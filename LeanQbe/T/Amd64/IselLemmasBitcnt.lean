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

open LeanQbe.T Kraken.X64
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
  cases b with | false => cases h | true => exact ⟨rfl, h⟩

private theorem ite_none2_absurd {α : Type} {b1 b2 : Bool} {y : α}
    (h : (if b1 then none else if b2 then none else none) = some y) : False := by
  cases b1 <;> cases b2 <;> cases h

private theorem mem_x64Scratch_r10 : (Reg64.r10 : Reg64) ∈ x64Scratch := List.mem_cons_self
private theorem mem_x64Scratch_r11 : (Reg64.r11 : Reg64) ∈ x64Scratch :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem width_bits_cases (w : Width) :
    w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
  cases w with
  | W8 => exact Or.inl rfl
  | W16 => exact Or.inr (Or.inl rfl)
  | W32 => exact Or.inr (Or.inr (Or.inl rfl))
  | W64 => exact Or.inr (Or.inr (Or.inr rfl))

private theorem width_32_or_64 {w : Width} (h : (w == .W32 || w == .W64) = true) :
    w = .W32 ∨ w = .W64 := by
  cases w with
  | W32 => exact Or.inl rfl
  | W64 => exact Or.inr rfl
  | W8 | W16 => cases h

private theorem not_mem_pair_iff {α : Type} {a b x : α} (h : x ∉ [a, b]) : x ≠ a ∧ x ≠ b :=
  ⟨fun e => h (e ▸ List.mem_cons_self),
   fun e => h (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))⟩

private theorem mem_sub_rd_scratch {rd r : Reg64} (hr : r ∈ [rd]) : r ∈ rd :: x64Scratch :=
  (List.mem_singleton.mp hr) ▸ List.mem_cons_self

private theorem x64RegFrame_mono_rd_scratch {s s' : MachineData} {rd : Reg64}
    (h : X64RegFrame s s' [rd]) : X64RegFrame s s' (rd :: x64Scratch) :=
  h.mono fun _ hr => mem_sub_rd_scratch hr

private theorem x64RegFrame_mono_sc_rd {s s' : MachineData} {rd rx : Reg64} (hrx : rx ∈ x64Scratch)
    (h : X64RegFrame s s' [rx]) : X64RegFrame s s' (rd :: x64Scratch) :=
  h.mono fun _ hr => List.mem_cons_of_mem _ ((List.mem_singleton.mp hr) ▸ hrx)

private theorem x64RegFrame_mono_x64Scratch {s s' : MachineData} {rd : Reg64}
    (h : X64RegFrame s s' x64Scratch) : X64RegFrame s s' (rd :: x64Scratch) :=
  h.mono fun _ hr => List.mem_cons_of_mem _ hr

/-! ## 2. Pure `BitVec` Helpers & Single-Directive `FallsTo` Lemmas -/

private theorem nat_sub_sub_cancel_lt {w i : Nat} (hi : i < w) : w - 1 - (w - 1 - i) = i :=
  Nat.sub_sub_self (Nat.le_sub_one_of_lt hi)

private theorem nat_sub_one_sub_lt {w i : Nat} (hi : i < w) : w - 1 - i < w :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    (by decide))

private theorem ctz_eq_reverse_clz {w : Nat} (x : BitVec w) : x.ctz = x.reverse.clz := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ctz, BitVec.toNat_clz]
  have hrev0 : x.reverse = 0 ↔ x = 0 := by
    have hz : (0 : BitVec w) = 0#w := rfl
    constructor <;> intro h <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · have h1 := congrArg (fun b => b.getLsbD (w - 1 - i)) h
      rw [BitVec.getLsbD_reverse, BitVec.getMsbD, decide_eq_true (nat_sub_one_sub_lt hi),
        Bool.true_and, nat_sub_sub_cancel_lt hi, hz, BitVec.getLsbD_zero] at h1
      rw [hz, BitVec.getLsbD_zero]; exact h1
    · subst h; rw [BitVec.getLsbD_reverse, BitVec.getMsbD, hz, BitVec.getLsbD_zero,
        BitVec.getLsbD_zero, Bool.and_false]
  by_cases hx : x = 0
  · have hrx : x.reverse = 0 := hrev0.mpr hx
    rw [hrx, hx]; simp only [↓reduceIte]
  · have hr : x.reverse ≠ 0 := fun h => hx (hrev0.mp h)
    have hrn : x.reverse.toNat ≠ 0 := fun h => hr (BitVec.eq_of_toNat_eq (by
      rw [show (0 : BitVec w) = 0#w from rfl, BitVec.toNat_zero]; exact h))
    simp only [hx, hr, ↓reduceIte]
    have hrev_bit : ∀ j < w, x.reverse.toNat.testBit j = x.toNat.testBit (w - 1 - j) :=
      fun j hj => by
        rw [← BitVec.getLsbD, ← BitVec.getLsbD, BitVec.getLsbD_reverse, BitVec.getMsbD,
          decide_eq_true hj, Bool.true_and]
    have hlt_w : x.reverse.toNat.log2 < w := (Nat.log2_lt hrn).mpr x.reverse.isLt
    have hbit : x.toNat.testBit (w - 1 - x.reverse.toNat.log2) = true := by
      rw [← hrev_bit _ hlt_w]; exact Nat.testBit_log2 hrn
    have hzero : ∀ i < w - 1 - x.reverse.toNat.log2, x.toNat.testBit i = false := fun i hi => by
      have hiw0 : i < w := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))
      have hiw : w - 1 - i < w := nat_sub_one_sub_lt hiw0
      have hlog : x.reverse.toNat.log2 < w - 1 - i := by
        have h1 : i + x.reverse.toNat.log2 < w - 1 := Nat.lt_sub_iff_add_lt.mp hi
        rw [Nat.add_comm] at h1
        exact Nat.lt_sub_iff_add_lt.mpr h1
      rw [← nat_sub_sub_cancel_lt hiw0, ← hrev_bit _ hiw]
      exact Nat.testBit_lt_two_pow ((Nat.log2_lt hrn).mp hlog)
    rw [Nat.trailingZeros_eq_of_testBit hbit hzero, Nat.sub_right_comm, Nat.sub_sub]

private theorem sshiftRight_sub_one_xor {w : Nat} (_hw : 0 < w) (x : BitVec w) :
    x.sshiftRight (w - 1) ^^^ x = if x.msb = true then ~~~x else x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_sshiftRight]
  have hget : (if w - 1 + i < w then x.getLsbD (w - 1 + i) else x.msb) = x.msb := by
    by_cases hlt : w - 1 + i < w
    · have hi0 : i = 0 := by
        have hle : w - 1 + i ≤ w - 1 := Nat.le_sub_one_of_lt hlt
        exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (a := w - 1) hle)
      subst hi0; rw [ite_eq_left hlt, Nat.add_zero, BitVec.msb_eq_getLsbD_last]
    · rw [ite_eq_right hlt]
  have hnotle : ¬(w ≤ i) := Nat.not_le_of_lt hi
  rw [hget]
  cases hm : x.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, hnotle, decide_false, Bool.not_false, Bool.true_and,
      Bool.false_xor]
  · simp only [↓reduceIte, hnotle, decide_false, Bool.not_false, Bool.true_and, BitVec.getLsbD_not,
      hi, decide_true, Bool.true_xor]

private theorem cls_sub_33_eq {n : Nat} (hn : 0 < n) (hn32 : n < 32) (a : BitVec n) :
    (if (a.signExtend 32).msb = true then (~~~a.signExtend 32).clz else (a.signExtend 32).clz) -
        BitVec.ofNat 32 (33 - n) =
      BitVec.setWidth 32 ((if a.msb = true then (~~~a).clz else a.clz) - 1#n) := by
  have hsplit : BitVec.ofNat 32 (33 - n) = 1#32 + BitVec.ofNat 32 (32 - n) := by
    have hlt33 : 33 - n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le 33 n) (by decide)
    have hlt32 : 32 - n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.sub_le 32 n) (by decide)
    have hsum : 33 - n = 1 + (32 - n) := by rw [Nat.add_sub_assoc (Nat.le_of_lt hn32)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt33, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.mod_eq_of_lt hlt32,
      ← hsum, Nat.mod_eq_of_lt hlt33]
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
  rcases hw with rfl | rfl
  · simp only [insW, regW, t_step_simp]; intro _
    exact hk _ ⟨_, _, (by rw [BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]),
      fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  · simp only [insW, regW, t_step_simp]; intro _
    refine hk _ ⟨_, _, ?_, (fun h => by cases h), rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem fallsTo_lzcntW (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.lzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).clz ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_lzcntW_z w hw s rd rs _ _ _ _ fun s' ⟨rv, st, h1, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

private theorem fallsTo_tzcntW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.tzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).reverse.clz ∧
        (w = .W32 → rv = ((s.regs.get64 rs).setWidth w.bits).reverse.clz.setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl
  · simp only [insW, regW, t_step_simp, ctz_eq_reverse_clz]; intro _
    exact hk _ ⟨_, _, (by rw [BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]),
      fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  · simp only [insW, regW, t_step_simp, ctz_eq_reverse_clz]; intro _
    refine hk _ ⟨_, _, ?_, (fun h => by cases h), rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem fallsTo_tzcntW (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.tzcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).reverse.clz ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_tzcntW_z w hw s rd rs _ _ _ _ fun s' ⟨rv, st, h1, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

private theorem fallsTo_popcntW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.popcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).cpop ∧
        (w = .W32 → rv = ((s.regs.get64 rs).setWidth w.bits).cpop.setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl
  · simp only [insW, regW, t_step_simp]
    exact hk _ ⟨_, _, (by rw [BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]),
      fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  · simp only [insW, regW, t_step_simp]
    refine hk _ ⟨_, _, ?_, (fun h => by cases h), rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem fallsTo_popcntW (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd rs : Reg64) :
    Directive.FallsTo (insW w (.popcnt (regW w rd) (.reg (regW w rs)))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rs).setWidth w.bits).cpop ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) :=
  fun {_} _ _ _ _ hk =>
    fallsTo_popcntW_z w hw s rd rs _ _ _ _ fun s' ⟨rv, st, h1, _, h2⟩ => hk s' ⟨rv, st, h1, h2⟩

private theorem fallsTo_sarMaskW (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd : Reg64) :
    Directive.FallsTo (insW w (.sar (.reg (regW w rd))
        (.imm8 (.int64 (Int64.ofNat (w.bits - 1)))))) s (fun s' =>
      ∃ rv st, rv.setWidth w.bits = ((s.regs.get64 rd).setWidth w.bits).sshiftRight (w.bits - 1) ∧
        s' = { s with regs := s.regs.set64 rd rv, status := st }) := by
  intro _ _ _ _ _ hk
  have htk31 : ((Int64.ofNat 31).toBitVec.take 8).toNat = 31 := by decide
  have htk63 : ((Int64.ofNat 63).toBitVec.take 8).toNat = 63 := by decide
  rcases hw with rfl | rfl
  · simp only [insW, regW, Width.bits, show (32 - 1 : Nat) = 31 from rfl, t_step_simp,
      ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, htk31,
      show (31 &&& 31 : Nat) = 31 from rfl, show (31 == 0) = false from rfl,
      show (31 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    intro _ _
    refine hk _ ⟨_, _, ?_, rfl⟩
    dsimp only [Width.bits]
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]
  · simp only [insW, regW, Width.bits, show (64 - 1 : Nat) = 63 from rfl, t_step_simp,
      ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, htk63,
      show (63 &&& 63 : Nat) = 63 from rfl, show (63 == 0) = false from rfl,
      show (63 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    intro _ _
    refine hk _ ⟨_, _, ?_, rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

/-! ## 3. `opBitcnt_spec` across `.clz`, `.cls`, `.ctz`, `.popcnt` × `[8, 16, 32, 64]` -/

private theorem opBitcnt_narrow_zx_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (rd ra : Reg64) {va : BitVec w.bits}
    (s : MachineData) (hpa : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp [movzxW w rd ra] (fun s1 =>
      (s1.regs.get64 rd).setWidth 32 = va.setWidth 32 ∧
      (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms) E s := by
  rcases hw with rfl | rfl
  · refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movzx8 s rd ra)) fun _ h => ?_; subst h
    exact ⟨by rw [Reg64s.get64_set64_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), hpa],
      fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl⟩
  · refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movzx16 s rd ra)) fun _ h => ?_; subst h
    exact ⟨by rw [Reg64s.get64_set64_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), hpa],
      fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl⟩

private def movsxNarrow (w : Width) (rd ra : Reg64) : Directive :=
  match w with
  | .W8 => ins32 (.movsx (.reg (d rd)) (.reg (b8 ra)))
  | _   => ins32 (.movsx (.reg (d rd)) (.reg (h16 ra)))

private theorem opBitcnt_narrow_sx_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (rd ra : Reg64) {va : BitVec w.bits}
    (s : MachineData) (hpa : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp [movsxNarrow w rd ra] (fun s1 =>
      (s1.regs.get64 rd).setWidth 32 = va.signExtend 32 ∧
      (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
      s1.dmem = s.dmem ∧ s1.zmms = s.zmms) E s := by
  rcases hw with rfl | rfl
  · refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movsx8 .W32 (.inl rfl) s rd ra))
      fun _ h => ?_; subst h
    exact ⟨by rw [Reg64s.get64_set64_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, hpa],
      fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl⟩
  · refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movsx16 .W32 (.inl rfl) s rd ra))
      fun _ h => ?_; subst h
    exact ⟨by rw [Reg64s.get64_set64_same,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, hpa],
      fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl⟩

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
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact List.mem_cons_self
    · rcases List.mem_singleton.mp hr' with rfl
      exact List.mem_cons_of_mem _ mem_x64Scratch_r11
  | _ => exact mem_sub_rd_scratch hr

private theorem bitcntClob_ne_rd (bk : BitcntKind) {rd r : Reg64}
    (hr : r ∉ (if bk == .cls then [rd, .r11] else [rd])) : r ≠ rd := by
  cases bk with
  | cls => exact (not_mem_pair_iff hr).1
  | _ => exact fun h => hr (List.mem_singleton.mpr h)

private theorem opBitcntZ_of_single {z32 : Bool} {w : Width} {rd : Reg64} {v : BitVec w.bits}
    {rv : BitVec 64} {st : StatusFlags} {s : MachineData}
    (hrv : rv.setWidth w.bits = v) (hrvz : w = .W32 → rv = v.setWidth 64) :
    OpBitcntZ [rd] z32 w rd v maskAll s { s with regs := s.regs.set64 rd rv, status := st } :=
  ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv]), rfl,
   x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
     (fun h => hr (List.mem_singleton.mpr h.symm))) rfl (updFlags_maskAll _ _),
   fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw]⟩

private theorem bitcnt_wide_step_wp_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (bk : BitcntKind) (ra rd : Reg64)
    {va : BitVec w.bits} {c : List Instr} {clob : FlagMask} (s : MachineData)
    (ha : ra ∉ x64Scratch) (hpa : (s.regs.get64 ra).setWidth w.bits = va)
    (hc : opBitcntIns w bk (.gpr ra) rd = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) z32 w rd (bk.eval w va) clob s)
      E s := by
  have hcls : ∀ (c' : List Instr),
      (c' = [movWI w .r11 ra,
        x64InsI w (.sar (.reg (regW w .r11)) (.imm8 (.int64 (Int64.ofNat (w.bits - 1))))),
        aluBinI w .xor .r11 (.reg (regW w ra)),
        x64InsI w (.lzcnt (regW w rd) (.reg (regW w .r11))),
        x64InsI w (.dec (.reg (regW w rd)))]) →
      _root_.Program.wp (emitClean c')
        (OpBitcntZ [rd, .r11] z32 w rd (BitcntKind.cls.eval w va) maskAll s) E s := by
    intro c' hc'; subst hc'; simp only [emitClean_cons, emitClean_nil]
    have hra11 : ra ≠ .r11 := (ne_of_not_mem_x64Scratch ha).2
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s .r11 ra)) fun s1 hs1 => ?_
    have h1_r : ∀ r, r ≠ .r11 → s1.regs.get64 r = s.regs.get64 r := fun r hr => by
      rw [hs1]; exact Reg64s.get64_set64_of_ne _ .r11 r _ hr.symm
    have h1_11 : (s1.regs.get64 .r11).setWidth w.bits = va := by
      rw [hs1, Reg64s.get64_set64_same, setWidth_movWVal, hpa]
    have h1_m : s1.dmem = s.dmem := by rw [hs1]
    have h1_z : s1.zmms = s.zmms := by rw [hs1]
    clear hs1
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sarMaskW w hw s1 .r11)) fun s2 h2 => ?_
    rcases h2 with ⟨rv2, st2, hrv2, hs2⟩
    have h2_r : ∀ r, r ≠ .r11 → s2.regs.get64 r = s.regs.get64 r := fun r hr => by
      rw [hs2, Reg64s.get64_set64_of_ne _ .r11 r _ hr.symm, h1_r r hr]
    have h2_11 : (s2.regs.get64 .r11).setWidth w.bits = va.sshiftRight (w.bits - 1) := by
      rw [hs2, Reg64s.get64_set64_same, hrv2, h1_11]
    have h2_m : s2.dmem = s.dmem := by rw [hs2, h1_m]
    have h2_z : s2.zmms = s.zmms := by rw [hs2, h1_z]
    clear hs2 hrv2 h1_r h1_11 h1_m h1_z
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_aluBinIns_reg w .xor s2 .r11 ra))
      fun s3 h3 => ?_
    rcases h3 with ⟨rv3, st3, hrv3, hs3⟩
    have h3_r : ∀ r, r ≠ .r11 → s3.regs.get64 r = s.regs.get64 r := fun r hr => by
      rw [hs3, Reg64s.get64_set64_of_ne _ .r11 r _ hr.symm, h2_r r hr]
    have h3_11 : (s3.regs.get64 .r11).setWidth w.bits =
        if va.msb = true then ~~~va else va := by
      rw [hs3, Reg64s.get64_set64_same, hrv3]; dsimp only [AluBinKind.eval]
      rw [h2_11, h2_r ra hra11, hpa]; exact sshiftRight_sub_one_xor (width_bits_pos w) va
    have h3_m : s3.dmem = s.dmem := by rw [hs3, h2_m]
    have h3_z : s3.zmms = s.zmms := by rw [hs3, h2_z]
    clear hs3 hrv3 h2_r h2_11 h2_m h2_z
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_lzcntW w hw s3 rd .r11))
      fun s4 h4 => ?_
    rcases h4 with ⟨rv4, st4, hrv4, hs4⟩
    have h4_r : ∀ r, r ∉ [rd, .r11] → s4.regs.get64 r = s.regs.get64 r := fun r hr => by
      have hne := not_mem_pair_iff hr
      rw [hs4, Reg64s.get64_set64_of_ne _ rd r _ hne.1.symm, h3_r r hne.2]
    have h4_rd : (s4.regs.get64 rd).setWidth w.bits =
        if va.msb = true then (~~~va).clz else va.clz := by
      rw [hs4, Reg64s.get64_set64_same, hrv4, h3_11]; cases va.msb <;> rfl
    have h4_m : s4.dmem = s.dmem := by rw [hs4, h3_m]
    have h4_z : s4.zmms = s.zmms := by rw [hs4, h3_z]
    clear hs4 hrv4 h3_r h3_11 h3_m h3_z
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_decW_z w s4 rd)) fun _ h5 => ?_
    rcases h5 with ⟨rv5, st5, hrv5, hrv5z, _, _, rfl⟩
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv5, h4_rd]; rfl),
      h4_m, x64_frame_of_eq (fun r hr => by
        rw [Reg64s.get64_set64_of_ne _ rd r _ (not_mem_pair_iff hr).1.symm, h4_r r hr])
      h4_z (updFlags_maskAll _ _),
      fun _ hw32 => by rw [Reg64s.get64_set64_same, hrv5z hw32, h4_rd]; rfl⟩
  cases bk with
  | popcnt =>
    have hce : c = [x64InsI w (.popcnt (regW w rd) (.reg (regW w ra)))] ∧ clob = maskAll := by
      rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_popcntW_z w hw s rd ra)) fun _ h => ?_
    rcases h with ⟨rv, st, hrv, hrvz, rfl⟩
    exact opBitcntZ_of_single (by rw [hrv, hpa]; rfl) (fun hw' => by rw [hrvz hw', hpa]; rfl)
  | clz =>
    have hce : c = [x64InsI w (.lzcnt (regW w rd) (.reg (regW w ra)))] ∧ clob = maskAll := by
      rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_lzcntW_z w hw s rd ra)) fun _ h => ?_
    rcases h with ⟨rv, st, hrv, hrvz, rfl⟩
    exact opBitcntZ_of_single (by rw [hrv, hpa]; rfl) (fun hw' => by rw [hrvz hw', hpa]; rfl)
  | ctz =>
    have hce : c = [x64InsI w (.tzcnt (regW w rd) (.reg (regW w ra)))] ∧ clob = maskAll := by
      rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_tzcntW_z w hw s rd ra)) fun _ h => ?_
    rcases h with ⟨rv, st, hrv, hrvz, rfl⟩
    exact opBitcntZ_of_single (by rw [hrv, hpa]; rfl) (fun hw' => by rw [hrvz hw', hpa]; rfl)
  | cls =>
    have hce : c = [movWI w .r11 ra,
        x64InsI w (.sar (.reg (regW w .r11)) (.imm8 (.int64 (Int64.ofNat (w.bits - 1))))),
        aluBinI w .xor .r11 (.reg (regW w ra)),
        x64InsI w (.lzcnt (regW w rd) (.reg (regW w .r11))),
        x64InsI w (.dec (.reg (regW w rd)))] ∧ clob = maskAll := by
      rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨hc', rfl⟩; exact hcls c hc'

private theorem bitcnt_narrow_cls_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (ra rd : Reg64) {va : BitVec w.bits}
    (s : MachineData) (hrd : rd ∉ x64Scratch)
    (hpa : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp [movsxNarrow w rd ra, movlD .r11 rd,
        ins32 (.sar (.reg (d .r11)) (.imm8 (.int64 31))),
        aluBinIns .W32 .xor rd (.reg (d .r11)),
        ins32 (.lzcnt (d rd) (.reg (d rd))),
        aluBinIns .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (33 - w.bits)))]
      (OpBitcntZ [rd, .r11] false w rd (BitcntKind.cls.eval w va) maskAll s) E s := by
  have hw_pos : 0 < w.bits := width_bits_pos w
  have hw_lt32 : w.bits < 32 := by rcases hw with rfl | rfl <;> decide
  have hw_le32 : w.bits ≤ 32 := Nat.le_of_lt hw_lt32
  have hrd11 : rd ≠ .r11 := (ne_of_not_mem_x64Scratch hrd).2
  refine Program.wp.append (opBitcnt_narrow_sx_wp w hw rd ra s hpa) fun s1 h1 => ?_
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movlD s1 .r11 rd)) fun s2 hs2 => ?_
  have h2_r : ∀ r, r ∉ [rd, .r11] → s2.regs.get64 r = s.regs.get64 r := fun r hr => by
    have hne := not_mem_pair_iff hr
    rw [hs2, Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm, h1.2.1 r hne.1]
  have h2_rd : (s2.regs.get64 rd).setWidth 32 = va.signExtend 32 := by
    rw [hs2, Reg64s.get64_set64_of_ne _ .r11 rd _ hrd11.symm, h1.1]
  have h2_11 : (s2.regs.get64 .r11).setWidth 32 = va.signExtend 32 := by
    rw [hs2, Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, h1.1]
  have h2_m : s2.dmem = s.dmem := by rw [hs2, h1.2.2.1]
  have h2_z : s2.zmms = s.zmms := by rw [hs2, h1.2.2.2]
  clear hs2 h1
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sarMaskW .W32 (.inl rfl) s2 .r11))
    fun s3 h3 => ?_
  rcases h3 with ⟨rv3, st3, hrv3, hs3⟩
  have h3_r : ∀ r, r ∉ [rd, .r11] → s3.regs.get64 r = s.regs.get64 r := fun r hr => by
    rw [hs3, Reg64s.get64_set64_of_ne _ .r11 r _ (not_mem_pair_iff hr).2.symm, h2_r r hr]
  have h3_rd : (s3.regs.get64 rd).setWidth 32 = va.signExtend 32 := by
    rw [hs3, Reg64s.get64_set64_of_ne _ .r11 rd _ hrd11.symm, h2_rd]
  have h3_11 : (s3.regs.get64 .r11).setWidth 32 = (va.signExtend 32).sshiftRight 31 := by
    dsimp only [Width.bits] at hrv3; rw [hs3, Reg64s.get64_set64_same, hrv3, h2_11]
  have h3_m : s3.dmem = s.dmem := by rw [hs3, h2_m]
  have h3_z : s3.zmms = s.zmms := by rw [hs3, h2_z]
  clear hs3 hrv3 h2_r h2_rd h2_11 h2_m h2_z
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_aluBinIns_reg .W32 .xor s3 rd .r11))
    fun s4 h4 => ?_
  rcases h4 with ⟨rv4, st4, hrv4, hs4⟩
  have h4_r : ∀ r, r ∉ [rd, .r11] → s4.regs.get64 r = s.regs.get64 r := fun r hr => by
    rw [hs4, Reg64s.get64_set64_of_ne _ rd r _ (not_mem_pair_iff hr).1.symm, h3_r r hr]
  have h4_rd : (s4.regs.get64 rd).setWidth 32 =
      if (va.signExtend 32).msb = true then ~~~va.signExtend 32 else va.signExtend 32 := by
    dsimp only [Width.bits] at hrv4
    rw [hs4, Reg64s.get64_set64_same, hrv4, AluBinKind.eval, h3_rd, h3_11, BitVec.xor_comm]
    exact sshiftRight_sub_one_xor (by decide : 0 < 32) (va.signExtend 32)
  have h4_m : s4.dmem = s.dmem := by rw [hs4, h3_m]
  have h4_z : s4.zmms = s.zmms := by rw [hs4, h3_z]
  clear hs4 hrv4 h3_r h3_rd h3_11 h3_m h3_z
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_lzcntW .W32 (.inl rfl) s4 rd rd))
    fun s5 h5 => ?_
  rcases h5 with ⟨rv5, st5, hrv5, hs5⟩
  have h5_r : ∀ r, r ∉ [rd, .r11] → s5.regs.get64 r = s.regs.get64 r := fun r hr => by
    rw [hs5, Reg64s.get64_set64_of_ne _ rd r _ (not_mem_pair_iff hr).1.symm, h4_r r hr]
  have h5_rd : (s5.regs.get64 rd).setWidth 32 =
      if (va.signExtend 32).msb = true then (~~~va.signExtend 32).clz
      else (va.signExtend 32).clz := by
    dsimp only [Width.bits] at hrv5
    rw [hs5, Reg64s.get64_set64_same, hrv5, h4_rd]; cases (va.signExtend 32).msb <;> rfl
  have h5_m : s5.dmem = s.dmem := by rw [hs5, h4_m]
  have h5_z : s5.zmms = s.zmms := by rw [hs5, h4_z]
  clear hs5 hrv5 h4_r h4_rd h4_m h4_z
  refine Program.wp.mono (Directive.FallsTo.wp
    (fallsTo_aluBinIns_imm .W32 .sub s5 rd (BitVec.ofNat 32 (33 - w.bits)))) fun _ h6 => ?_
  rcases h6 with ⟨rv6, st6, hrv6, rfl⟩
  dsimp only [Width.bits] at hrv6
  exact ⟨(GprHolds.bits_iff w _ _).2 (setWidth_32_cancel hw_le32 (by
      rw [Reg64s.get64_set64_same, hrv6, AluBinKind.eval, h5_rd]
      exact cls_sub_33_eq hw_pos hw_lt32 va)),
    h5_m, x64_frame_of_eq (fun r hr => by
      rw [Reg64s.get64_set64_of_ne _ rd r _ (not_mem_pair_iff hr).1.symm, h5_r r hr])
    h5_z (updFlags_maskAll _ _), fun h => by cases h⟩

private theorem bitcnt_narrow_step_wp [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (hw : w = .W8 ∨ w = .W16) (bk : BitcntKind) (ra rd : Reg64)
    {va : BitVec w.bits} {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hrd : rd ∉ x64Scratch) (hpa : (s.regs.get64 ra).setWidth w.bits = va)
    (hc : opBitcntIns w bk (.gpr ra) rd = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBitcntZ (if bk == .cls then [rd, .r11] else [rd]) false w rd (bk.eval w va) clob s)
      E s := by
  have hw_pos : 0 < w.bits := width_bits_pos w
  have hw_lt32 : w.bits < 32 := by rcases hw with rfl | rfl <;> decide
  have hw_le32 : w.bits ≤ 32 := Nat.le_of_lt hw_lt32
  cases bk with
  | popcnt =>
    have hce : emitClean c = [movzxW w rd ra, ins32 (.popcnt (d rd) (.reg (d rd)))] ∧
        clob = maskAll := by rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨hc', rfl⟩; rw [hc']
    refine Program.wp.append (opBitcnt_narrow_zx_wp w hw rd ra s hpa) fun s1 h1 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_popcntW .W32 (.inl rfl) s1 rd rd))
      fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, rfl⟩
    exact ⟨(GprHolds.bits_iff w _ _).2 (setWidth_32_cancel hw_le32 (by
        rw [Reg64s.get64_set64_same, hrv, h1.1]; exact opWp_popcnt_widened hw_le32 va)),
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2 (updFlags_maskAll _ _), fun h => by cases h⟩
  | clz =>
    have hce : emitClean c = [movzxW w rd ra, ins32 (.lzcnt (d rd) (.reg (d rd))),
        aluBinIns .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (32 - w.bits)))] ∧
        clob = maskAll := by rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨hc', rfl⟩; rw [hc']
    refine Program.wp.append (opBitcnt_narrow_zx_wp w hw rd ra s hpa) fun s1 h1 => ?_
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_lzcntW .W32 (.inl rfl) s1 rd rd))
      fun _ h2 => ?_
    rcases h2 with ⟨rv1, st1, hrv1, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp
      (fallsTo_aluBinIns_imm .W32 .sub _ rd (BitVec.ofNat 32 (32 - w.bits)))) fun _ h3 => ?_
    rcases h3 with ⟨rv2, st2, hrv2, rfl⟩
    exact ⟨(GprHolds.bits_iff w _ _).2 (setWidth_32_cancel hw_le32 (by
        dsimp only [Width.bits] at hrv1 hrv2
        rw [Reg64s.get64_set64_same, hrv2, AluBinKind.eval, Reg64s.get64_set64_same, hrv1, h1.1]
        exact opWp_clz_widened hw_pos hw_lt32 va)),
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm,
          Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2 (updFlags_maskAll _ _), fun h => by cases h⟩
  | ctz =>
    have hpow_sh : 1 <<< w.bits = 2 ^ w.bits := by rcases hw with rfl | rfl <;> decide
    have hce : emitClean c = [movzxW w rd ra,
        aluBinIns .W32 .or rd (immBitsOp .W32 (BitVec.ofNat 32 (1 <<< w.bits))),
        ins32 (.tzcnt (d rd) (.reg (d rd)))] ∧ clob = maskAll := by
      rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨hc', rfl⟩; rw [hc']
    refine Program.wp.append (opBitcnt_narrow_zx_wp w hw rd ra s hpa) fun s1 h1 => ?_
    refine Program.wp.cons (Directive.FallsTo.wp
      (fallsTo_aluBinIns_imm .W32 .or s1 rd (BitVec.ofNat 32 (1 <<< w.bits)))) fun _ h2 => ?_
    rcases h2 with ⟨rv1, st1, hrv1, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_tzcntW .W32 (.inl rfl) _ rd rd))
      fun _ h3 => ?_
    rcases h3 with ⟨rv2, st2, hrv2, rfl⟩
    exact ⟨(GprHolds.bits_iff w _ _).2 (setWidth_32_cancel hw_le32 (by
        dsimp only [Width.bits] at hrv1 hrv2
        rw [Reg64s.get64_set64_same, hrv2, Reg64s.get64_set64_same, hrv1, AluBinKind.eval, h1.1,
          hpow_sh]
        exact opWp_ctz_widened hw_pos hw_lt32 va)),
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm,
          Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2 (updFlags_maskAll _ _), fun h => by cases h⟩
  | cls =>
    have hce : emitClean c = [movsxNarrow w rd ra,
        movlD .r11 rd, ins32 (.sar (.reg (d .r11)) (.imm8 (.int64 31))),
        aluBinIns .W32 .xor rd (.reg (d .r11)), ins32 (.lzcnt (d rd) (.reg (d rd))),
        aluBinIns .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (33 - w.bits)))] ∧
        clob = maskAll := by rcases hw with rfl | rfl <;> (cases hc; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨hc', rfl⟩; rw [hc']
    exact bitcnt_narrow_cls_wp w hw ra rd s hrd hpa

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
    rcases hpa with rfl; cases hc; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) fun _ h => ?_; subst h
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      rfl, x64_frame_of_eq (fun r hr =>
        Reg64s.get64_set64_of_ne _ rd r _ (bitcntClob_ne_rd bk hr).symm)
        rfl (updFlags_of_status_eq rfl _), fun h => by cases h⟩
  | gpr ra =>
    have ha := hargs ra List.mem_cons_self
    have hpa' := (GprHolds.bits_iff w _ _).1 hpa
    cases w with
    | W8 => exact bitcnt_narrow_step_wp .W8 (.inl rfl) bk ra rd s hrd hpa' hc
    | W16 => exact bitcnt_narrow_step_wp .W16 (.inr rfl) bk ra rd s hrd hpa' hc
    | W32 => exact bitcnt_wide_step_wp_z false .W32 (.inl rfl) bk ra rd s ha hpa' hc
    | W64 => exact bitcnt_wide_step_wp_z false .W64 (.inr rfl) bk ra rd s ha hpa' hc

public theorem opBitcnt_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (bk : BitcntKind)
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hc : opBitcntIns w bk pa rd = some (c, clob))
    (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd (bk.eval w va) clob s) E s :=
  Program.wp.mono (opBitcnt_scr_spec w bk hc hrd hargs hpa) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1.weaken (fun _ hr => bitcntClob_subset_scratch bk hr)
      (fun _ hf => hf) (BitVec.and_not_self clob)⟩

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
    rcases hpa with rfl; cases hc; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) fun _ h => ?_; subst h
    exact ⟨(GprHolds.bits_iff .W32 _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      rfl, x64_frame_of_eq (fun r hr =>
        Reg64s.get64_set64_of_ne _ rd r _ (bitcntClob_ne_rd bk hr).symm)
        rfl (updFlags_of_status_eq rfl _), fun _ _ => Reg64s.get64_set64_same ..⟩
  | gpr ra =>
    exact bitcnt_wide_step_wp_z true .W32 (.inl rfl) bk ra rd s
      (hargs ra List.mem_cons_self) ((GprHolds.bits_iff .W32 _ _).1 hpa) hc

public theorem opBitcnt_zero32_spec [Host] {E : Int64 → MachineData → Prop} (bk : BitcntKind)
    {pa : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec 32} {s : MachineData}
    (hc : opBitcntIns .W32 bk pa rd = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd (bk.eval .W32 va) clob s) E s :=
  Program.wp.mono (opBitcnt_scr_zero32_spec bk hc hargs hpa) fun _ h =>
    ⟨⟨h.1, h.2.1, h.2.2.1.weaken (fun _ hr => bitcntClob_subset_scratch bk hr)
      (fun _ hf => hf) (BitVec.and_not_self clob)⟩, fun h1' _ => h.2.2.2 h1' rfl⟩

/-! ## 4. Core `Scr` Instruction Helpers -/

private theorem r10_not_mem_ite_r11 (b : Bool) : Reg64.r10 ∉ (if b then [Reg64.r11] else []) := by
  cases b
  · intro h; cases h
  · intro h; cases List.mem_singleton.mp h

private theorem r11_not_mem_ite_r10 (b : Bool) : Reg64.r11 ∉ (if b then [Reg64.r10] else []) := by
  cases b
  · intro h; cases h
  · intro h; cases List.mem_singleton.mp h

private theorem r10_mem_ite_elim {b : Bool} (h : Reg64.r10 ∈ if b then [Reg64.r10] else []) :
    b = true := by cases b with | false => cases h | true => rfl

private theorem regImmUsesR10_elim {w : Width} {k : AluBinKind} {ra rd : Reg64} {c : BitVec w.bits}
    (h : regImmUsesR10 w k ra c rd = true) :
    w = .W64 ∧ (opBinLeaImm? w k ra c rd <|> opBinLeaMul? w k ra c rd <|>
      opBinAndMask? w k ra c rd).isNone = true ∧ !fitsImm32 (c.setWidth 64) = true := by
  dsimp only [regImmUsesR10] at h
  obtain ⟨hfit, hnone⟩ := Bool.and_eq_true_iff.mp h
  have hwf : (w != .W64) = false ∧ fitsImm32 (c.setWidth 64) = false :=
    Bool.or_eq_false_iff.mp (by cases hb : (w != .W64 || fitsImm32 (c.setWidth 64)) <;>
      first | rfl | (rw [hb] at hfit; cases hfit))
  exact ⟨(by cases w <;> first | rfl | cases hwf.1), hnone, by rw [hwf.2]; rfl⟩

private theorem opBinClobRegs_not_r10 (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint)
    (hrd : rd ∉ x64Scratch)
    (ht : ¬(opBinDispHit w k pa pb vh = false ∧ opBinDecIncHit w k pa pb vh = false ∧
      opBinScrFbCond w k pa pb rd)) :
    .r10 ∉ opBinClobRegs w k pa pb rd vh := by
  have hrd10 : Reg64.r10 ≠ rd := (ne_of_not_mem_x64Scratch hrd).1.symm
  intro hm; delta opBinClobRegs at hm
  by_cases hhit : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) = true
  · rw [ite_eq_left hhit] at hm; exact hrd10 (List.mem_singleton.mp hm)
  rw [ite_eq_right hhit] at hm
  obtain ⟨hd, hi⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hhit)
  clear hhit
  delta opBinCoreClobRegs at hm; dsimp only at hm
  rcases List.mem_cons.mp hm with heq | hrest
  · exact hrd10 heq
  rcases List.mem_append.mp hrest with hr10 | hr11
  · cases pa with
    | vec _ => cases hr10
    | gpr ra =>
      cases pb with
      | gpr _ | vec _ => cases hr10
      | imm cb => exact ht ⟨hd, hi, regImmUsesR10_elim (r10_mem_ite_elim hr10)⟩
    | imm ca =>
      cases pb with
      | imm _ | vec _ => cases hr10
      | gpr rb =>
        obtain ⟨hcomm, hru⟩ := Bool.and_eq_true_iff.mp (r10_mem_ite_elim hr10)
        obtain ⟨hw64, hnone, hnf⟩ := regImmUsesR10_elim hru
        exact ht ⟨hd, hi, hw64, hcomm, hnone, hnf⟩
  · exact r10_not_mem_ite_r11 _ hr11

private theorem opBinClobRegs_not_r11 (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint)
    (hrd : rd ∉ x64Scratch) (hu : ¬ opBinUsesR11 w k pa pb rd = true) :
    .r11 ∉ opBinClobRegs w k pa pb rd vh := by
  have hrd11 : Reg64.r11 ≠ rd := (ne_of_not_mem_x64Scratch hrd).2.symm
  intro hm; delta opBinClobRegs at hm
  by_cases hhit : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) = true
  · rw [ite_eq_left hhit] at hm; exact hrd11 (List.mem_singleton.mp hm)
  rw [ite_eq_right hhit] at hm; clear hhit
  delta opBinCoreClobRegs at hm; dsimp only at hm
  rw [ite_eq_right hu, List.append_nil] at hm
  rcases List.mem_cons.mp hm with heq | hr10
  · exact hrd11 heq
  cases pa with
  | vec _ => cases hr10
  | gpr _ => cases pb with | imm _ => exact r11_not_mem_ite_r10 _ hr10 | gpr _ | vec _ => cases hr10
  | imm _ => cases pb with | gpr _ => exact r11_not_mem_ite_r10 _ hr10 | imm _ | vec _ => cases hr10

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
  cases heq
  have hr10_not := opBinClobRegs_not_r10 w k pa pb rd vh hrd ht
  refine Program.wp.mono (opBin_scr_z z32 w k hz32 hins hrd hargs hpa hpb) fun s' hpost => ?_
  refine ⟨⟨⟨hpost.1.1, hpost.1.2.1, hpost.1.2.2.1.weaken
      (opBinClobRegs_subset_scratch w k pa pb rd vh) (fun _ hf => hf) (BitVec.and_not_self _),
      hpost.1.2.2.2⟩, hpost.2⟩, ?_⟩
  have hr10_eq : s'.regs.get64 .r10 = s.regs.get64 .r10 := hpost.1.2.2.1.1 .r10 hr10_not
  delta opBinScrNext
  by_cases h11 : opBinUsesR11 w k pa pb rd = true
  · rw [ite_eq_left h11]
    refine scrOk_kill hscr fun r hr hnot => ?_
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hr10_eq
    · rcases List.mem_singleton.mp hr' with rfl; exact absurd List.mem_cons_self hnot
  · rw [ite_eq_right h11]
    refine scrOk_mono hscr fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hr10_eq
    · rcases List.mem_singleton.mp hr' with rfl
      exact hpost.1.2.2.1.1 .r11 (opBinClobRegs_not_r11 w k pa pb rd vh hrd h11)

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
  cases hmv : x64MovImmScr scr (cb.setWidth 64) with
  | mk mv pair => cases pair with | mk rx scr' =>
  rw [hmv] at hmv_eq; cases hmv_eq
  obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
  have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
  have hra_ne_rx : ra ≠ rx := fun he => hra_sc (he ▸ hrx_sc)
  simp only [List.append_assoc, emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
  refine Program.wp.append hmv_wp fun s1 h1 => ?_
  have hra1 : (s1.regs.get64 ra).setWidth 64 = va' := by
    rw [h1.2.2.1 ra (fun hm => hra_ne_rx (List.mem_singleton.mp hm)), hra]
  refine Program.wp.append (wp_optMovW .W64 s1 rd ra hra1) fun s2 h2 => ?_
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z .W64 k s2 rd rx))
    fun _ h3 => ?_
  rcases h3 with ⟨rv, st, hrv, _, halu, rfl⟩
  have hrx2 : (s2.regs.get64 rx).setWidth 64 = cb := by
    rw [h2.2.1 rx hrx_ne_rd, h1.1, BitVec.setWidth_eq, BitVec.setWidth_eq]
  have hrd2 : (s2.regs.get64 rd).setWidth 64 = va' := h2.1
  dsimp only [Width.bits] at hrv halu; rw [hrd2, hrx2] at hrv halu
  exact ⟨⟨⟨(GprHolds.bits_iff .W64 _ _).2 (by rw [Reg64s.get64_set64_same, hrv]),
      h2.2.2.1.trans h1.2.2.2.1, x64_frame_of_eq (fun r hr => by
        have hr_ne_rd : r ≠ rd := fun he => hr (he ▸ List.mem_cons_self)
        have hr_not_rx : r ∉ [rx] := fun hm =>
          hr (List.mem_cons_of_mem rd ((List.mem_singleton.mp hm) ▸ hrx_sc))
        rw [Reg64s.get64_set64_of_ne _ rd r _ hr_ne_rd.symm,
          h2.2.1 r hr_ne_rd, h1.2.2.1 r hr_not_rx])
      (h2.2.2.2.1.trans h1.2.2.2.2.1) (updFlags_maskAll _ _),
      fun hz => absurd (hz32 hz) (by decide)⟩, fun _ => halu⟩,
    scrOk_mono h1.2.1 fun r hr => by
      have hr_ne_rd : r ≠ rd := fun he => hrd (he ▸ hr)
      rw [Reg64s.get64_set64_of_ne _ rd r _ hr_ne_rd.symm, h2.2.1 r hr_ne_rd]⟩

private def opBinScrFallback (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    Option (List Instr × FlagMask × List (Reg64 × BitVec 64)) :=
  (opBinIns w k pa pb rd vh).map fun (ci, cl) => (ci, cl, opBinScrNext scr w k pa pb rd)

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
  | disp _ =>
    dsimp only [opBinDispHit, opBinDecIncHit]; rw [Bool.or_false]
    cases pa <;> (first | rfl | cases pb <;> rfl)
  | decInc =>
    dsimp only [opBinDispHit, opBinDecIncHit]
    cases pa <;> (first | rfl | cases pb <;> rfl)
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
  delta opBinScrNext opBinUsesR11; cases pa <;> (first | rfl | cases pb <;> rfl)

private theorem opBinScrIns_fb_eq (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint)
    (htd : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh || w != .W64) = true) :
    opBinScrIns scr w k pa pb rd vh = opBinScrFallback scr w k pa pb rd vh := by
  unfold opBinScrIns; extract_lets _scr fb td
  have hpos : (td || w != .W64) = true := by
    rw [show td = _ from opBinScrIns_tryDispNone_eq w k pa pb vh]; exact htd
  rw [ite_eq_left hpos]; dsimp only [fb, opBinScrFallback]
  rw [show _scr = opBinScrNext scr w k pa pb rd from opBinScrNext_eq scr w k pa pb rd]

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

private theorem opBinScrIns_else_eq (scr : List (Reg64 × BitVec 64)) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits Width.W64.bits)) (rd : Reg64) (vh : VariantHint)
    (hdi : (opBinDispHit .W64 k pa pb vh || opBinDecIncHit .W64 k pa pb vh) = false) :
    opBinScrIns scr .W64 k pa pb rd vh = opBinScrElse scr k pa pb rd vh := by
  unfold opBinScrIns; extract_lets _scr fb td
  have hneg : ¬(td || Width.W64 != .W64) = true := by
    rw [show td = _ from opBinScrIns_tryDispNone_eq .W64 k pa pb vh, hdi]; decide
  rw [ite_eq_right hneg]
  have hfb_eq : fb () = opBinScrFallback scr .W64 k pa pb rd vh := by
    dsimp only [fb, opBinScrFallback]
    rw [show _scr = opBinScrNext scr .W64 k pa pb rd from opBinScrNext_eq scr .W64 k pa pb rd]
  rw [hfb_eq]; delta opBinScrElse; cases pa <;> first | rfl | (cases pb <;> rfl)

private theorem opBinScr_fb_opt [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hz32 : z32 = true → w = .W32) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (ht : ¬(opBinDispHit w k pa pb vh = false ∧ opBinDecIncHit w k pa pb vh = false ∧
      opBinScrFbCond w k pa pb rd))
    (hfb : opBinScrFallback scr w k pa pb rd vh = some (c, clob, scrOut)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpBinPostAluZ (rd :: x64Scratch) z32 w k rd (k.eval va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  obtain ⟨⟨c0, cl0⟩, hins, heq⟩ := Option.map_eq_some_iff.mp hfb
  exact opBinScr_wp_fb z32 w k scr hz32 hrd hargs hscr hpa hpb ht hins heq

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
  by_cases hw64 : w = .W64
  · subst hw64
    by_cases hdi : (opBinDispHit .W64 k pa pb vh || opBinDecIncHit .W64 k pa pb vh) = true
    · rw [opBinScrIns_fb_eq scr .W64 k pa pb rd vh (Bool.or_eq_true _ _ |>.mpr (.inl hdi))] at hc
      exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb
        (fun h => by rw [h.1, h.2.1] at hdi; cases hdi) hc
    · rw [opBinScrIns_else_eq scr k pa pb rd vh (Bool.eq_false_iff.mpr hdi)] at hc; clear hdi
      cases pa with
      | vec _ =>
        exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb (fun h => h.2.2) hc
      | gpr ra =>
        cases pb with
        | gpr _ | vec _ =>
          exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb (fun h => h.2.2) hc
        | imm cb =>
          dsimp only [opBinScrElse] at hc
          cases hopt : (opBinLeaImm? .W64 k ra cb rd <|> opBinLeaMul? .W64 k ra cb rd <|>
              opBinAndMask? .W64 k ra cb rd) with
          | some _ =>
            rw [hopt] at hc
            exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb
              (fun h => by have hc' := h.2.2; dsimp only [opBinScrFbCond] at hc'
                           rw [hopt] at hc'; cases hc'.2.1) hc
          | none =>
            rw [hopt] at hc
            by_cases hfit : fitsImm32 (cb.setWidth 64) = true
            · rw [ite_eq_left hfit] at hc
              exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb
                (fun h => by have hc' := h.2.2; dsimp only [opBinScrFbCond] at hc'
                             rw [hfit] at hc'; cases hc'.2.2) hc
            · rw [ite_eq_right hfit] at hc; rcases hpb with rfl
              exact opBinScr_wp_regImm z32 k scr rd ra hz32 hrd hscr
                (hargs ra (List.mem_append_left _ List.mem_cons_self)) hpa.2 hc
      | imm ca =>
        cases pb with
        | imm _ | vec _ =>
          exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb (fun h => h.2.2) hc
        | gpr rb =>
          dsimp only [opBinScrElse] at hc
          by_cases hcm : k.isComm = true
          · rw [ite_eq_left hcm] at hc
            cases hopt : (opBinLeaImm? .W64 k rb ca rd <|> opBinLeaMul? .W64 k rb ca rd <|>
                opBinAndMask? .W64 k rb ca rd) with
            | some _ =>
              rw [hopt] at hc
              exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb
                (fun h => by have hc' := h.2.2; dsimp only [opBinScrFbCond] at hc'
                             rw [hopt] at hc'; cases hc'.2.2.1) hc
            | none =>
              rw [hopt] at hc
              by_cases hfit : fitsImm32 (ca.setWidth 64) = true
              · rw [ite_eq_left hfit] at hc
                exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb
                  (fun h => by have hc' := h.2.2; dsimp only [opBinScrFbCond] at hc'
                               rw [hfit] at hc'; cases hc'.2.2.2) hc
              · rw [ite_eq_right hfit] at hc; rcases hpa with rfl; rw [AluBinKind.comm_eq hcm]
                exact opBinScr_wp_regImm z32 k scr rd rb hz32 hrd hscr
                  (hargs rb (List.mem_append_right [] List.mem_cons_self)) hpb.2 hc
          · rw [ite_eq_right hcm] at hc
            exact opBinScr_fb_opt z32 .W64 k scr hz32 hrd hargs hscr hpa hpb
              (fun h => hcm h.2.2.2.1) hc
  · rw [opBinScrIns_fb_eq scr w k pa pb rd vh (by
      cases w <;>
        first | exact absurd rfl hw64 | exact Bool.or_eq_true _ _ |>.mpr (.inr (by decide)))] at hc
    exact opBinScr_fb_opt z32 w k scr hz32 hrd hargs hscr hpa hpb
      (fun h => by have hc' := h.2.2; cases pa <;> (first | exact hc' | cases pb <;>
        first | exact hc' | exact hw64 hc'.1)) hc

private def CmpPrePost (w : Width) (x y : BitVec w.bits) (scrOut : List (Reg64 × BitVec 64))
    (s s' : MachineData) : Prop :=
  X64RegFrame s s' x64Scratch ∧ s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
    ScrOk x64Mach x64Scratch scrOut s' ∧
    ∀ cc : CondCode, cc.interp s'.status = cc.interp (subFlags x y)

private theorem wp_movImmScr_cmp_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (swapped : Bool) (rg : Reg64) (im vr : BitVec w.bits)
    {mv : List Instr} {r1 : Reg64} {scr1 : List (Reg64 × BitVec 64)} {s : MachineData}
    (hmv : x64MovImmScr scr (im.setWidth 64) = (mv, r1, scr1))
    (hrg_sc : rg ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hrg : (s.regs.get64 rg).setWidth w.bits = vr) :
    _root_.Program.wp (emitClean (mv ++ [if swapped then
        x64InsI w (.cmp (.reg (regW w rg)) (.reg (regW w r1)))
      else x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w rg)))]))
      (CmpPrePost w (if swapped then vr else im) (if swapped then im else vr) scr1 s) E s := by
  obtain ⟨hr1_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
  have hrg_ne_r1 : rg ≠ r1 := fun he => hrg_sc (he ▸ hr1_sc)
  rw [emitClean_append]
  refine Program.wp.append hmv_wp fun s1 h1 => ?_
  have hrg1 : (s1.regs.get64 rg).setWidth w.bits = vr := by
    rw [h1.2.2.1 rg (fun hm => hrg_ne_r1 (List.mem_singleton.mp hm)), hrg]
  have hr1w : (s1.regs.get64 r1).setWidth w.bits = im := by rw [h1.1, setWidth_64_setWidth]
  have hfr : X64RegFrame s s1 x64Scratch :=
    h1.2.2.1.mono fun _ hm => (List.mem_singleton.mp hm) ▸ hr1_sc
  cases swapped
  · simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 r1 rg)) fun _ h2 => ?_
    subst h2; exact ⟨hfr, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.1, fun _ => by rw [hr1w, hrg1]⟩
  · simp only [↓reduceIte, emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s1 rg r1)) fun _ h2 => ?_
    subst h2; exact ⟨hfr, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.1, fun _ => by rw [hrg1, hr1w]⟩

private theorem cmpRegImm_scr_wp [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (rx : Reg64) (cy va : BitVec w.bits) (s : MachineData)
    (hfit_ok : (w != .W64 || fitsImm32 (cy.setWidth 64)) = true)
    (hscr : ScrOk x64Mach x64Scratch scr s) (hrx : (s.regs.get64 rx).setWidth w.bits = va) :
    _root_.Program.wp (emitClean (cmpRegImmIns w rx cy))
      (CmpPrePost w va cy scr s) E s := by
  unfold cmpRegImmIns
  by_cases h0 : (cy == 0#w.bits) = true
  · rw [ite_eq_left h0]; have hcy := beq_iff_eq.mp h0; subst hcy
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx rx)) fun _ h => ?_
    rcases h with ⟨af, rfl⟩
    exact ⟨X64RegFrame.refl _ _, rfl, rfl, hscr, fun cc => by
      rw [hrx]; exact cond_testFlags_self va af cc⟩
  · rw [ite_eq_right h0, ite_eq_left hfit_ok]; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_imm w s rx cy)) fun _ h => ?_
    subst h; exact ⟨X64RegFrame.refl _ _, rfl, rfl, hscr, fun _ => by rw [hrx]⟩

private theorem ne_x64ScrPick_put (r : Reg64) (v : BitVec 64) (l : List (Reg64 × BitVec 64)) :
    r ≠ x64ScrPick (x64ScrPut r v l) := by
  dsimp only [x64ScrPut, x64ScrPick]; cases r <;> decide

private theorem cmpDirectScr_imm_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (cx cy : BitVec w.bits) {c : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {s : MachineData}
    (hc : cmpDirectScrIns scr w (.imm cx) (.imm cy) = some (c, scrOut))
    (hscr : ScrOk x64Mach x64Scratch scr s) :
    _root_.Program.wp (emitClean c) (CmpPrePost w cx cy scrOut s) E s := by
  delta cmpDirectScrIns cmpDirectImmScrIns at hc; dsimp only at hc
  cases hmv1 : x64MovImmScr scr (cx.setWidth 64) with
  | mk mv1 pair1 => cases pair1 with | mk r1 scr1 =>
  cases hmv2 : x64MovImmScr scr1 (cy.setWidth 64) with
  | mk mv2 pair2 => cases pair2 with | mk r2 scr2 =>
  rw [hmv1, hmv2] at hc; cases hc
  obtain ⟨hr1_sc, hmv1_wp⟩ := wp_x64MovImmScr hmv1 hscr
  rw [emitClean_append, emitClean_append, List.append_assoc]
  refine Program.wp.append hmv1_wp fun s1 h1 => ?_
  obtain ⟨hr2_sc, hmv2_wp⟩ := wp_x64MovImmScr hmv2 h1.2.1
  refine Program.wp.append hmv2_wp fun s2 h2 => ?_
  have hr1_s2 : s2.regs.get64 r1 = cx.setWidth 64 := by
    cases hf2 : x64ScrFind? (cy.setWidth 64) scr1 with
    | some r =>
      unfold x64MovImmScr at hmv2; rw [hf2] at hmv2; cases hmv2
      by_cases hrr : r2 = r1
      · subst hrr
        have hcs := (h1.2.1 _ (x64ScrFind?_spec hf2)).2
        dsimp only [x64Mach, Machine.getGpr] at hcs
        rw [h1.1] at hcs; exact h2.1.trans hcs.symm
      · exact (h2.2.2.1 r1 fun hm => hrr (List.mem_singleton.mp hm).symm).trans h1.1
    | none =>
      have hr2_ne : r1 ≠ r2 := by
        unfold x64MovImmScr at hmv1 hmv2; rw [hf2] at hmv2; cases hmv2
        cases hf1 : x64ScrFind? (cx.setWidth 64) scr with
        | some _ => rw [hf1] at hmv1; cases hmv1; exact ne_x64ScrPick_put r1 _ _
        | none => rw [hf1] at hmv1; cases hmv1; exact ne_x64ScrPick_put _ _ _
      rw [h2.2.2.1 r1 (fun hm => hr2_ne (List.mem_singleton.mp hm)), h1.1]
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s2 r1 r2)) fun _ h3 => ?_
  subst h3
  exact ⟨fun r hr => by
      rw [h2.2.2.1 r (fun hm => hr ((List.mem_singleton.mp hm) ▸ hr2_sc)),
        h1.2.2.1 r (fun hm => hr ((List.mem_singleton.mp hm) ▸ hr1_sc))],
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.1,
    fun _ => by rw [hr1_s2, h2.1, setWidth_64_setWidth, setWidth_64_setWidth]⟩

private theorem cmpDirectScr_wp [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {c : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hc : cmpDirectScrIns scr w pa pb = some (c, scrOut))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (CmpPrePost w va vb scrOut s) E s := by
  cases pa with
  | vec _ => cases hc
  | gpr rx =>
    cases pb with
    | vec _ => cases hc
    | gpr ry =>
      cases hc; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_reg w s rx ry)) fun _ h => ?_
      subst h; exact ⟨X64RegFrame.refl _ _, rfl, rfl, hscr, fun _ => by rw [hpa.2, hpb.2]⟩
    | imm cy =>
      rcases hpb with rfl; delta cmpDirectScrIns cmpDirectGprScrIns at hc; dsimp only at hc
      have hrx_sc := hargs rx (List.mem_append_left _ List.mem_cons_self)
      by_cases h0 : (cy == 0#w.bits) = true
      · rw [ite_eq_left h0] at hc; cases hc; have hcy := beq_iff_eq.mp h0; subst hcy
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_test_reg w s rx rx)) fun _ h => ?_
        rcases h with ⟨af, rfl⟩
        exact ⟨X64RegFrame.refl _ _, rfl, rfl, hscr, fun cc => by
          rw [hpa.2]; exact cond_testFlags_self va af cc⟩
      · rw [ite_eq_right h0] at hc
        by_cases hfit : (w != .W64 || fitsImm32 (cy.setWidth 64)) = true
        · rw [ite_eq_left hfit] at hc; cases hc; simp only [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmp_imm w s rx cy)) fun _ h => ?_
          subst h; exact ⟨X64RegFrame.refl _ _, rfl, rfl, hscr, fun _ => by rw [hpa.2]⟩
        · rw [ite_eq_right hfit] at hc
          cases hmv : x64MovImmScr scr (cy.setWidth 64) with
          | mk mv pair => cases pair with | mk r1 scr1 =>
          rw [hmv] at hc; cases hc
          exact wp_movImmScr_cmp_reg w scr true rx cy va hmv hrx_sc hscr hpa.2
  | imm cx =>
    rcases hpa with rfl
    cases pb with
    | vec _ => cases hc
    | gpr ry =>
      delta cmpDirectScrIns cmpDirectImmScrIns at hc; dsimp only at hc
      have hry_sc := hargs ry (List.mem_append_right [] List.mem_cons_self)
      cases hmv : x64MovImmScr scr (cx.setWidth 64) with
      | mk mv pair => cases pair with | mk r1 scr1 =>
      rw [hmv] at hc; cases hc
      exact wp_movImmScr_cmp_reg w scr false ry cx vb hmv hry_sc hscr hpb.2
    | imm cy => rcases hpb with rfl; exact cmpDirectScr_imm_imm w scr cx cy hc hscr

private theorem opCmpScr_useSetcc [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData} (hrd_sc : rd ∉ x64Scratch)
    (pre : List Instr) (x y : BitVec w.bits) (cond : CondCode) (lhsFirst : Bool)
    (hxy : x = (if lhsFirst then va else vb) ∧ y = (if lhsFirst then vb else va))
    (hfl : ∀ lf, x64CmpFlagsOut co w.bits pa pb (.gpr rd) = some lf → lf = lhsFirst)
    (hcond : cond.interp (subFlags x y) = co.evalBits va vb)
    (hc_eq : c = pre ++ setccOnlyIns rd cond) (hcl_eq : clob = maskAll)
    (hpre : _root_.Program.wp (emitClean pre) (CmpPrePost w x y scrOut s) E s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.gpr rd) (co.evalBits va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lf, x64CmpFlagsOut co w.bits pa pb (.gpr rd) = some lf →
        FlagCmpOk x64Mach x64Gpr s' (if lf then va else vb) (if lf then vb else va) false) E s := by
  have hwn := width_bits_cases w
  subst hc_eq hcl_eq; rw [emitClean_append]
  refine Program.wp.append hpre fun s1 h1 => ?_
  refine Program.wp.mono (wp_setccOnly s1 rd cond) fun _ h2 => ?_; subst h2
  refine ⟨⟨?_, h1.2.1, x64_frame_of_eq ((x64RegFrame_mono_x64Scratch h1.1).set64 List.mem_cons_self
      _ _) h1.2.2.1 (updFlags_maskAll _ _)⟩,
    scrOk_mono h1.2.2.2.1 (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd_sc (h ▸ hr)),
    fun lf hlf => ?_⟩
  · dsimp only [Machine.PDstHolds, GprHolds]
    rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), h1.2.2.2.2 cond, hcond]
  · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn h1.2.2.2.2

private theorem opCmpScr_finish [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cc : CondCode}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (pre : List Instr) (x y : BitVec w.bits) (lhsFirst : Bool)
    (hxy : x = (if lhsFirst then va else vb) ∧ y = (if lhsFirst then vb else va))
    (hfl : ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf → lf = lhsFirst)
    (hcc : cc.interp (subFlags x y) = co.evalBits va vb)
    (hc_eq : c = pre) (hcl_eq : clob = maskAll)
    (hpre : _root_.Program.wp (emitClean pre) (CmpPrePost w x y scrOut s) E s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.flag cc) (co.evalBits va vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lf, x64CmpFlagsOut co w.bits pa pb (.flag cc) = some lf →
        FlagCmpOk x64Mach x64Gpr s' (if lf then va else vb) (if lf then vb else va) false) E s := by
  have hwn := width_bits_cases w
  subst hc_eq hcl_eq
  refine Program.wp.mono hpre fun s1 h1 => ?_
  refine ⟨⟨?_, h1.2.1, x64_frame_of_eq h1.1 h1.2.2.1 (updFlags_maskAll _ _)⟩, h1.2.2.2.1,
    fun lf hlf => ?_⟩
  · dsimp only [Machine.PDstHolds]; rw [h1.2.2.2.2 cc, hcc]
  · cases hfl lf hlf; rw [← hxy.1, ← hxy.2]; exact x64FlagCmpOk_of_subFlags hwn h1.2.2.2.2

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
        FlagCmpOk x64Mach x64Gpr s' (if lf then va else vb) (if lf then vb else va) false) E s := by
  have hwn := width_bits_cases w
  by_cases hcc : (cc == condOf co) = true
  · rw [ite_eq_left hcc] at hd
    have hcc' := (beq_cond_iff cc (condOf co)).1 hcc
    obtain ⟨⟨seq, scr1⟩, hseq, hm⟩ := Option.bind_eq_some_iff.mp hd; cases hm
    exact opCmpScr_finish w co _ va vb true ⟨rfl, rfl⟩
      (fun _ hlf => by rw [hflEq, ite_eq_left hcc] at hlf; exact (Option.some.inj hlf).symm)
      (hcc'.symm ▸ cond_subFlags hwn co va vb) rfl rfl
      (cmpDirectScr_wp w scr hseq hargs hscr hpa hpb)
  · rw [ite_eq_right hcc] at hd
    obtain ⟨hcc2, hc1⟩ := ite_else_none_eq hd
    have hcc' := (beq_cond_iff cc (condOf co.swap)).1 hcc2
    obtain ⟨⟨seq, scr1⟩, hseq, hm⟩ := Option.bind_eq_some_iff.mp hc1; cases hm
    exact opCmpScr_finish w co _ vb va false ⟨rfl, rfl⟩
      (fun _ hlf => by rw [hflEq, ite_eq_right hcc, ite_eq_left hcc2] at hlf
                       exact (Option.some.inj hlf).symm)
      (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
      (cmpDirectScr_wp w scr hseq (fun r hr => hargs r (List.mem_append.mpr
        (List.mem_append.mp hr).symm)) hscr hpb hpa)

private theorem opCmpScr_gpr_imm_gpr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) (scr : List (Reg64 × BitVec 64)) (cx vb : BitVec w.bits) (ry rd : Reg64)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)} {s : MachineData}
    (hc : opCmpScrIns scr w co (.imm cx) (.gpr ry) (.gpr rd) = some (c, clob, scrOut))
    (hrd_sc : rd ∉ x64Scratch) (hry_sc : ry ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s) (hry : (s.regs.get64 ry).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.gpr rd) (co.evalBits cx vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lhsFirst, x64CmpFlagsOut co w.bits (.imm cx) (.gpr ry) (.gpr rd) = some lhsFirst →
        FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then cx else vb)
          (if lhsFirst then vb else cx) false) E s := by
  have hwn := width_bits_cases w
  replace hc : (if w != .W64 || fitsImm32 (cx.setWidth 64) then
      some (cmpRegImmIns w ry cx ++ setccOnlyIns rd (condOf co.swap), maskAll, scr)
    else
      let (mv, r1, scr1) := x64MovImmScr scr (cx.setWidth 64)
      some (mv ++ [x64InsI w (.cmp (.reg (regW w r1)) (.reg (regW w ry)))] ++
            setccOnlyIns rd (condOf co), maskAll, scr1)) = some (c, clob, scrOut) := hc
  have hfl_eq : x64CmpFlagsOut co w.bits (.imm cx) (.gpr ry) (.gpr rd) =
      some (!(w != .W64 || fitsImm32 (cx.setWidth 64))) := by cases w <;> rfl
  by_cases hcond : (w != .W64 || fitsImm32 (cx.setWidth 64)) = true
  · rw [ite_eq_left hcond] at hc; cases hc
    exact opCmpScr_useSetcc w co hrd_sc _ vb cx (condOf co.swap) false ⟨rfl, rfl⟩
      (fun lf hlf => by rw [hfl_eq, hcond] at hlf; exact (Option.some.inj hlf).symm)
      (by rw [cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
      (cmpRegImm_scr_wp w scr ry cx vb s hcond hscr hry)
  · rw [ite_eq_right hcond] at hc
    cases hmv : x64MovImmScr scr (cx.setWidth 64) with
    | mk mv pair => cases pair with | mk r1 scr1 =>
    rw [hmv] at hc; cases hc
    exact opCmpScr_useSetcc w co hrd_sc _ cx vb (condOf co) true ⟨rfl, rfl⟩
      (fun lf hlf => by
        rw [hfl_eq, Bool.eq_false_iff.mpr hcond] at hlf; exact (Option.some.inj hlf).symm)
      (cond_subFlags hwn _ _ _) rfl rfl
      (wp_movImmScr_cmp_reg w scr false ry cx vb hmv hry_sc hscr hry)

private theorem opCmpScr_flag_imm_gpr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (co : CmpOp) (scr : List (Reg64 × BitVec 64)) (cx vb : BitVec w.bits) (ry : Reg64)
    (cc : CondCode) {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {s : MachineData}
    (hc : opCmpScrIns scr w co (.imm cx) (.gpr ry) (.flag cc) = some (c, clob, scrOut))
    (hry_sc : ry ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hry : (s.regs.get64 ry).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostDst1 .bool (.flag cc) (co.evalBits cx vb) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s' ∧
      ∀ lhsFirst, x64CmpFlagsOut co w.bits (.imm cx) (.gpr ry) (.flag cc) = some lhsFirst →
        FlagCmpOk x64Mach x64Gpr s' (if lhsFirst then cx else vb)
          (if lhsFirst then vb else cx) false) E s := by
  have hwn := width_bits_cases w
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
       else if cc == condOf co.swap then some false else none) := by cases w <;> rfl
  by_cases hcond : (cc == condOf co.swap && (w != .W64 || fitsImm32 (cx.setWidth 64))) = true
  · rw [ite_eq_left hcond] at hc; cases hc
    obtain ⟨hcc_b, hfit⟩ := Bool.and_eq_true_iff.mp hcond
    have hcc := (beq_cond_iff cc _).1 hcc_b
    exact opCmpScr_finish w co _ vb cx false ⟨rfl, rfl⟩
      (fun lf hlf => by rw [hflEq, ite_eq_left hcond] at hlf; exact (Option.some.inj hlf).symm)
      (by rw [hcc, cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
      (cmpRegImm_scr_wp w scr ry cx vb s hfit hscr hry)
  · rw [ite_eq_right hcond] at hc
    by_cases hcc : (cc == condOf co) = true
    · rw [ite_eq_left hcc] at hc
      have hcc' := (beq_cond_iff cc _).1 hcc
      cases hmv : x64MovImmScr scr (cx.setWidth 64) with
      | mk mv pair => cases pair with | mk r1 scr1 =>
      rw [hmv] at hc; cases hc
      exact opCmpScr_finish w co _ cx vb true ⟨rfl, rfl⟩
        (fun lf hlf => by
          rw [hflEq, ite_eq_right hcond, ite_eq_left hcc] at hlf
          exact (Option.some.inj hlf).symm)
        (hcc'.symm ▸ cond_subFlags hwn co cx vb) rfl rfl
        (wp_movImmScr_cmp_reg w scr false ry cx vb hmv hry_sc hscr hry)
    · rw [ite_eq_right hcc] at hc
      obtain ⟨hccs, hc1⟩ := ite_else_none_eq hc; clear hc
      have hcc' := (beq_cond_iff cc _).1 hccs
      cases hmv : x64MovImmScr scr (cx.setWidth 64) with
      | mk mv pair => cases pair with | mk r1 scr1 =>
      rw [hmv] at hc1; cases hc1
      exact opCmpScr_finish w co _ vb cx false ⟨rfl, rfl⟩
        (fun lf hlf => by
          rw [hflEq, ite_eq_right hcond, ite_eq_right hcc, ite_eq_left hccs] at hlf
          exact (Option.some.inj hlf).symm)
        (by rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits]) rfl rfl
        (wp_movImmScr_cmp_reg w scr true ry cx vb hmv hry_sc hscr hry)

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
  have hwn := width_bits_cases w
  cases pd with
  | vec _ => cases hc
  | gpr rd =>
    have hrd_sc : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    cases pa with
    | vec _ => cases pb <;> cases hc
    | imm cx =>
      rcases hpa with rfl
      cases pb with
      | vec _ => cases hc
      | imm cy =>
        cases hc; rcases hpb with rfl; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) fun _ h => ?_; subst h
        exact ⟨opPostDst_gpr_bool (by cases co.evalBits cx cy <;> rfl)
            (updFlags_of_status_eq rfl _),
          scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd_sc (h ▸ hr)),
          fun _ hfl => by
            rw [show x64CmpFlagsOut co w.bits (.imm cx) (.imm cy) (.gpr rd) = none by
              cases w <;> rfl] at hfl; cases hfl⟩
      | gpr ry =>
        exact opCmpScr_gpr_imm_gpr w co scr cx vb ry rd hc hrd_sc
          (hargs ry (List.mem_append_right [] List.mem_cons_self)) hscr hpb.2
    | gpr rx =>
      cases pb with
      | vec _ => cases hc
      | gpr ry =>
        obtain ⟨⟨seq, scr1⟩, hseq, hm⟩ := Option.bind_eq_some_iff.mp
          (show Option.bind (cmpDirectScrIns scr w (.gpr rx) (.gpr ry))
            (fun p => some (p.1 ++ setccOnlyIns rd (condOf co), maskAll, p.2)) =
            some (c, clob, scrOut) from hc)
        cases hm; clear hc
        exact opCmpScr_useSetcc w co hrd_sc _ va vb (condOf co) true ⟨rfl, rfl⟩
          (fun _ hlf => by
            rw [show x64CmpFlagsOut co w.bits (.gpr rx) _ (.gpr rd) = some true by
              cases w <;> rfl] at hlf; exact (Option.some.inj hlf).symm)
          (cond_subFlags hwn _ _ _) rfl rfl (cmpDirectScr_wp w scr hseq hargs hscr hpa hpb)
      | imm cy =>
        obtain ⟨⟨seq, scr1⟩, hseq, hm⟩ := Option.bind_eq_some_iff.mp
          (show Option.bind (cmpDirectScrIns scr w (.gpr rx) (.imm cy))
            (fun p => some (p.1 ++ setccOnlyIns rd (condOf co), maskAll, p.2)) =
            some (c, clob, scrOut) from hc)
        cases hm; clear hc
        exact opCmpScr_useSetcc w co hrd_sc _ va vb (condOf co) true ⟨rfl, rfl⟩
          (fun _ hlf => by
            rw [show x64CmpFlagsOut co w.bits (.gpr rx) _ (.gpr rd) = some true by
              cases w <;> rfl] at hlf; exact (Option.some.inj hlf).symm)
          (cond_subFlags hwn _ _ _) rfl rfl (cmpDirectScr_wp w scr hseq hargs hscr hpa hpb)
  | flag cc =>
    cases pa with
    | vec _ => cases pb <;> exact (ite_none2_absurd hc).elim
    | imm cx =>
      rcases hpa with rfl
      cases pb with
      | vec _ => exact (ite_none2_absurd hc).elim
      | imm _ =>
        exact opCmpScr_runDirectFlagScr w co scr hargs hscr rfl hpb hc (by cases w <;> rfl)
      | gpr ry =>
        exact opCmpScr_flag_imm_gpr w co scr cx vb ry cc hc
          (hargs ry (List.mem_append_right [] List.mem_cons_self)) hscr hpb.2
    | gpr _ =>
      cases pb with
      | vec _ => exact (ite_none2_absurd hc).elim
      | gpr _ => exact opCmpScr_runDirectFlagScr w co scr hargs hscr hpa hpb hc (by cases w <;> rfl)
      | imm _ => exact opCmpScr_runDirectFlagScr w co scr hargs hscr hpa hpb hc (by cases w <;> rfl)

private def SelectFlagPost (z32 : Bool) (w : Width) (cc : CondCode) (rd : Reg64)
    (va vb : BitVec w.bits) (clob : FlagMask) (scrOut : List (Reg64 × BitVec 64))
    (s s' : MachineData) : Prop :=
  (s'.regs.get64 rd).setWidth w.bits = (if cc.interp s.status then va else vb) ∧
  (z32 = true → w = .W32 → s'.regs.get64 rd = (if cc.interp s.status then va else vb).setWidth 64) ∧
  X64RegFrame s s' (rd :: x64Scratch) ∧
  s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
  x64Mach.UpdFlags x64CondReads s s' clob ∧
  ScrOk x64Mach x64Scratch scrOut s'

private theorem selectFlagSeq_cmov_step [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) {rd : Reg64} {va vb : BitVec w.bits} {s : MachineData}
    (hrd : rd ∉ x64Scratch) (s1 : MachineData) (scr1 : List (Reg64 × BitVec 64))
    (cc' : CondCode) (src : Reg64) (tVal fVal : BitVec w.bits)
    (hwant : (if cc'.interp s.status then tVal else fVal) = if cc.interp s.status then va else vb)
    (hrd1 : (s1.regs.get64 rd).setWidth w.bits = fVal)
    (hsrc1 : (s1.regs.get64 src).setWidth w.bits = tVal)
    (hfr1 : X64RegFrame s s1 (rd :: x64Scratch)) (hm1 : s1.dmem = s.dmem)
    (hz1 : s1.zmms = s.zmms) (hst1 : s1.status = s.status)
    (hscr1 : ScrOk x64Mach x64Scratch scr1 s1) :
    let cw : Width := if w == .W64 then .W64 else .W32
    _root_.Program.wp [insW cw (.cmovcc cc' (regW cw rd) (.reg (regW cw src)))]
      (SelectFlagPost z32 w cc rd va vb maskNone scr1 s) E s1 := by
  intro cw
  have hcw : cw = .W32 ∨ cw = .W64 := by cases w <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hwle : w.bits ≤ cw.bits := by cases w <;> decide
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_cmovcc cw hcw cc' s1 rd src)) fun _ h => ?_
  subst h
  refine ⟨?_, fun _ hw => ?_, hfr1.set64 List.mem_cons_self _ s1.status, hm1, hz1,
    updFlags_of_status_eq hst1 _,
    scrOk_mono hscr1 (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
  · rw [Reg64s.get64_set64_same, BitVec.setWidth_setWidth_of_le _ (width_bits_le_64 w), hst1,
      ← hwant]
    cases cc'.interp s.status
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_setWidth_of_le _ hwle, hrd1]
    · simp only [↓reduceIte, BitVec.setWidth_setWidth_of_le _ hwle, hsrc1]
  · subst hw; change _ = _ at hrd1 hsrc1 ⊢
    rw [show cw = .W32 from rfl, Reg64s.get64_set64_same, hst1, ← hwant]
    cases cc'.interp s.status
    · simp only [Bool.false_eq_true, ↓reduceIte, hrd1]
    · simp only [↓reduceIte, hsrc1]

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
    _root_.Program.wp (emitClean c) (SelectFlagPost z32 w cc rd va vb clob scrOut s) E s := by
  dsimp only at hseq
  by_cases hrgd : (rd == rg) = true
  · have heq := (beq_reg64_iff rd rg).1 hrgd; subst rg
    rw [ite_eq_left hrgd] at hseq
    cases hmv : x64MovImmScr scr (im.setWidth 64) with
    | mk mv pair => cases pair with | mk rx scr1 =>
    rw [hmv] at hseq; cases hseq
    obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
    have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
    rw [emitClean_append]
    refine Program.wp.append hmv_wp fun s1 h1 => ?_
    simp only [emitClean_cons, emitClean_nil]
    exact selectFlagSeq_cmov_step z32 w cc hrd s1 scr1 ccSame rx im vr hwSame
      (by rw [h1.2.2.1 rd (fun hm => hrx_ne_rd.symm (List.mem_singleton.mp hm)), hrg])
      (by rw [h1.1, setWidth_64_setWidth]) (x64RegFrame_mono_sc_rd hrx_sc h1.2.2.1)
      h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2 h1.2.1
  · rw [ite_eq_right hrgd] at hseq; cases hseq; simp only [emitClean_cons, emitClean_nil]
    have hrgd_ne : rg ≠ rd := fun h => hrgd ((beq_reg64_iff rd rg).2 h.symm)
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (im.setWidth 64)))
      fun _ h => ?_
    subst h
    exact selectFlagSeq_cmov_step z32 w cc hrd _ scr ccDiff rg vr im hwDiff
      (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
      (by rw [Reg64s.get64_set64_of_ne _ rd rg _ hrgd_ne.symm, hrg])
      (x64RegFrame_mono_rd_scratch (X64RegFrame.of_set64 s rd _ s.status)) rfl rfl rfl
      (scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr)))

private theorem selectFlagSeqScr_gpr_gpr [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) (scr : List (Reg64 × BitVec 64))
    {ra rb rd : Reg64} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧ ∀ r, ¬(ra = r ∧ rb = r ∧ r = rd))
    (hc : selectFlagSeqScrIns scr w cc (.gpr ra) (.gpr rb) rd = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hrb : (s.regs.get64 rb).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean c) (SelectFlagPost z32 w cc rd va vb clob scrOut s) E s := by
  let cw : Width := if w == .W64 then .W64 else .W32
  have hwle : w.bits ≤ cw.bits := by cases w <;> decide
  obtain ⟨⟨seq, cl0⟩, hseq, hmk⟩ := Option.map_eq_some_iff.mp
    (hc : (selectFlagSeqIns w cc (.gpr ra) (.gpr rb) rd).map
      (fun (c0, cl0) => (c0, cl0, scr)) = some (c, clob, scrOut))
  cases hmk; clear hc
  replace hseq : (if ra == rb then some (if ra == rd then [] else [movWI cw rd ra], maskNone)
    else if rd == rb then
      some ([x64InsI cw (.cmovcc cc (regW cw rd) (.reg (regW cw ra)))], maskNone)
    else if rd == ra then
      some ([x64InsI cw (.cmovcc (x64NegCond cc) (regW cw rd) (.reg (regW cw rb)))], maskNone)
    else some ([movWI cw rd rb,
      x64InsI cw (.cmovcc cc (regW cw rd) (.reg (regW cw ra)))], maskNone)) =
      some (seq, cl0) := hseq
  by_cases hab : (ra == rb) = true
  · have heq := (beq_reg64_iff ra rb).1 hab; subst rb; rw [ite_eq_left hab] at hseq
    have hwant : (if cc.interp s.status then va else vb) = va := by
      have hv : va = vb := hra.symm.trans hrb; subst hv; cases cc.interp s.status <;> rfl
    by_cases har : (ra == rd) = true
    · have heq := (beq_reg64_iff ra rd).1 har; subst ra
      rw [ite_eq_left har] at hseq; cases hseq
      exact _root_.Program.wp_nil ⟨by rw [hwant, hra],
        fun hz1 _ => absurd ⟨rfl, rfl, rfl⟩ ((hz hz1).2 rd),
        X64RegFrame.refl _ _, rfl, rfl, updFlags_of_status_eq rfl _, hscr⟩
    · rw [ite_eq_right har] at hseq; cases hseq; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW cw s rd ra)) fun _ h => ?_; subst h
      exact ⟨by rw [hwant, Reg64s.get64_set64_same, setWidth_movWVal_of_le cw hwle, hra],
        fun _ hw => by subst hw; rw [show cw = .W32 from rfl, Reg64s.get64_set64_same, hwant]
                       dsimp only [movWVal]; rw [hra],
        x64RegFrame_mono_rd_scratch (X64RegFrame.of_set64 s rd _ s.status), rfl, rfl,
        updFlags_of_status_eq rfl _,
        scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
  · rw [ite_eq_right hab] at hseq
    by_cases hrbd : (rd == rb) = true
    · have heq := (beq_reg64_iff rd rb).1 hrbd; subst rb
      rw [ite_eq_left hrbd] at hseq; cases hseq; simp only [emitClean_cons, emitClean_nil]
      exact selectFlagSeq_cmov_step z32 w cc hrd s scr cc ra va vb rfl hrb hra
        (X64RegFrame.refl _ _) rfl rfl rfl hscr
    · rw [ite_eq_right hrbd] at hseq
      by_cases hrad : (rd == ra) = true
      · have heq := (beq_reg64_iff rd ra).1 hrad; subst ra
        rw [ite_eq_left hrad] at hseq; cases hseq; simp only [emitClean_cons, emitClean_nil]
        exact selectFlagSeq_cmov_step z32 w cc hrd s scr (x64NegCond cc) rb vb va
          (by rw [x64NegCond_interp]; cases cc.interp s.status <;> rfl)
          hra hrb (X64RegFrame.refl _ _) rfl rfl rfl hscr
      · rw [ite_eq_right hrad] at hseq; cases hseq; simp only [emitClean_cons, emitClean_nil]
        have hrad_ne : ra ≠ rd := fun h => hrad ((beq_reg64_iff rd ra).2 h.symm)
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW cw s rd rb)) fun _ h => ?_
        subst h
        exact selectFlagSeq_cmov_step z32 w cc hrd _ scr cc ra va vb rfl
          (by rw [Reg64s.get64_set64_same, setWidth_movWVal_of_le cw hwle, hrb])
          (by rw [Reg64s.get64_set64_of_ne _ rd ra _ hrad_ne.symm, hra])
          (x64RegFrame_mono_rd_scratch (X64RegFrame.of_set64 s rd _ s.status)) rfl rfl rfl
          (scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr)))

private theorem selectFlagSeqScr_imm_imm [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (cc : CondCode) (scr : List (Reg64 × BitVec 64))
    {ca cb : BitVec w.bits} {rd : Reg64} {c : List Instr} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {s : MachineData}
    (hc : selectFlagSeqScrIns scr w cc (.imm ca) (.imm cb) rd = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s) :
    _root_.Program.wp (emitClean c) (SelectFlagPost z32 w cc rd ca cb clob scrOut s) E s := by
  let cw : Width := if w == .W64 then .W64 else .W32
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
    rw [ite_eq_left heq] at hc; cases hc; simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64)))
      fun _ h => ?_
    subst h
    have hw0 : (if cc.interp s.status then ca else ca) = ca := by cases cc.interp s.status <;> rfl
    exact ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hw0],
      fun _ hw => by subst hw; rw [Reg64s.get64_set64_same, hw0],
      x64RegFrame_mono_rd_scratch (X64RegFrame.of_set64 s rd _ s.status), rfl, rfl,
      updFlags_of_status_eq rfl _,
      scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
  · rw [ite_eq_right heq] at hc
    by_cases h10 : (ca == 1#w.bits && cb == 0#w.bits) = true
    · obtain ⟨h1, h0⟩ := Bool.and_eq_true_iff.mp h10
      have h1' := beq_iff_eq.mp h1; have h0' := beq_iff_eq.mp h0
      rw [ite_eq_left h10] at hc; cases hc
      refine Program.wp.mono (wp_setccMove s rd cc) fun _ h => ?_; subst h
      have hw0 : (if cc.interp s.status then ca else cb) =
          BitVec.ofNat w.bits (cc.interp s.status).toNat := by
        rw [h1', h0']; cases cc.interp s.status <;> rfl
      exact ⟨by rw [Reg64s.get64_set64_same, hw0]; cases w <;> cases cc.interp s.status <;> rfl,
        fun _ hw => by
          subst hw; rw [Reg64s.get64_set64_same, hw0]; cases cc.interp s.status <;> rfl,
        x64RegFrame_mono_rd_scratch (X64RegFrame.of_set64 s rd _ s.status), rfl, rfl,
        updFlags_of_status_eq rfl _,
        scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
    · rw [ite_eq_right h10] at hc
      by_cases h01 : (ca == 0#w.bits && cb == 1#w.bits) = true
      · obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
        have h0' := beq_iff_eq.mp h0; have h1' := beq_iff_eq.mp h1
        rw [ite_eq_left h01] at hc; cases hc
        refine Program.wp.mono (wp_setccMove s rd (x64NegCond cc)) fun _ h => ?_; subst h
        have hbool (b : Bool) : (if b then ca else cb) = BitVec.ofNat w.bits (!b).toNat := by
          rw [h0', h1']; cases b <;> rfl
        exact ⟨by rw [Reg64s.get64_set64_same, hbool, x64NegCond_interp]
                  generalize cc.interp s.status = b; cases w <;> cases b <;> rfl,
          fun _ hw => by subst hw; rw [Reg64s.get64_set64_same, hbool, x64NegCond_interp]
                         generalize cc.interp s.status = b; cases b <;> rfl,
          x64RegFrame_mono_rd_scratch (X64RegFrame.of_set64 s rd _ s.status), rfl, rfl,
          updFlags_of_status_eq rfl _,
          scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
      · rw [ite_eq_right h01] at hc
        cases hfm : selectFlagMaskIns w cc ca cb rd with
        | some p =>
          rcases p with ⟨c0, cl0⟩; rw [hfm] at hc; cases hc
          refine Program.wp.mono (wp_selectFlagMask_z z32 w cc hfm) fun s' h => ?_
          exact ⟨h.1, h.2.1, x64RegFrame_mono_rd_scratch h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
            h.2.2.2.2.2 ▸ updFlags_maskAll _ _,
            scrOk_mono hscr fun r hr => h.2.2.1 r fun hm' => hrd (List.mem_singleton.mp hm' ▸ hr)⟩
        | none =>
          rw [hfm] at hc
          cases hmv : x64MovImmScr scr (ca.setWidth 64) with
          | mk mv pair => cases pair with | mk rx scr1 =>
          rw [hmv] at hc; cases hc
          obtain ⟨hrx_sc, _⟩ := wp_x64MovImmScr (E := E) hmv hscr
          have hrx_ne_rd : rx ≠ rd := fun he => hrd (he ▸ hrx_sc)
          simp only [emitClean_append, emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (cb.setWidth 64)))
            fun _ h1 => ?_; subst h1
          have hscr0' : ScrOk x64Mach x64Scratch scr
              { s with regs := s.regs.set64 rd (cb.setWidth 64) } :=
            scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))
          obtain ⟨_, hmv_wp'⟩ := wp_x64MovImmScr (E := E) hmv hscr0'
          refine Program.wp.append hmv_wp' fun s2 h2 => ?_
          exact selectFlagSeq_cmov_step z32 w cc hrd s2 scr1 cc rx ca cb rfl
            (by rw [h2.2.2.1 rd (fun hm => hrx_ne_rd.symm (List.mem_singleton.mp hm)),
                  Reg64s.get64_set64_same, setWidth_64_setWidth])
            (by rw [h2.1, setWidth_64_setWidth])
            ((X64RegFrame.of_set64 s rd _ s.status).trans h2.2.2.1 |>.mono fun _ hr =>
              (List.mem_append.mp hr).elim mem_sub_rd_scratch
                (fun hm => List.mem_cons_of_mem _ ((List.mem_singleton.mp hm) ▸ hrx_sc)))
            h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2 h2.2.1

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
  cases pa with
  | vec _ => cases pb <;> cases hc
  | gpr ra =>
    cases pb with
    | vec _ => cases hc
    | gpr rb =>
      exact selectFlagSeqScr_gpr_gpr z32 w cc scr
        (fun h => let ⟨hw, hne⟩ := hz h; ⟨hw, fun r ⟨h1, h2, h3⟩ =>
          hne r ⟨congrArg PArg.gpr h1, congrArg PArg.gpr h2, h3⟩⟩)
        hc hrd hscr hpa.2 hpb.2
    | imm cb =>
      rcases hpb with rfl
      exact selectFlagSeq_runRegImm z32 w cc scr hrd hscr ra cb va (x64NegCond cc) cc hpa.2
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
      exact selectFlagSeqScr_imm_imm z32 w cc scr hc hrd hscr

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
  have hm32 : ∀ n : Nat, n &&& 31 = n % 32 := fun n =>
    Nat.and_two_pow_sub_one_eq_mod n 5
  have hm64 : ∀ n : Nat, n &&& 63 = n % 64 := fun n =>
    Nat.and_two_pow_sub_one_eq_mod n 6
  cases sk <;> cases hbmi
  all_goals
    rcases hw with rfl | rfl
    · simp only [insW, regW, t_step_simp, MachineData.setReg]
      refine hcont _ ⟨_, ?_, ?_, rfl⟩
      · delta ShiftKind.eval Width.bits; dsimp only
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq, hm32]; try rfl
      · intro _; delta ShiftKind.eval Width.bits; dsimp only
        rw [BitVec.zeroExtend_eq_setWidth, hm32]; try rfl
    · simp only [insW, regW, t_step_simp, MachineData.setReg]
      refine hcont _ ⟨_, ?_, (fun h => by cases h), rfl⟩
      delta ShiftKind.eval Width.bits; dsimp only
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, hm64]; try rfl

private theorem take8_ofNat_toNat {cnt : Nat} (h : cnt < 256) :
    ((Int64.ofNat cnt).toBitVec.take 8).toNat = cnt := by
  simp only [BitVec.take, BitVec.extractLsb'_toNat, Int64.ofNat, Int64.toBitVec,
    BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide)), Nat.mod_eq_of_lt h]

private theorem fallsTo_rorx_scr (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd ra : Reg64) (cnt : Nat) (hcnt : cnt < w.bits) :
    Directive.FallsTo (insW w (.rorx (regW w rd) (.reg (regW w ra)) (.int64 (Int64.ofNat cnt)))) s
      (fun s' =>
        ∃ rv, rv.setWidth w.bits = ((s.regs.get64 ra).setWidth w.bits).rotateRight cnt ∧
          (w = .W32 → rv = (((s.regs.get64 ra).setWidth w.bits).rotateRight cnt).setWidth 64) ∧
          s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have h256 : cnt < 256 := Nat.lt_of_lt_of_le hcnt (by rcases hw with rfl | rfl <;> decide)
  have htk := take8_ofNat_toNat h256
  rcases hw with rfl | rfl
  · simp only [insW, regW, t_step_simp, MachineData.setReg, Width.bits, ConstExpr.interp!, htk]
      at hcnt ⊢
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 5 : Nat) = 32 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, (by rw [BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]),
      fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  · simp only [insW, regW, t_step_simp, MachineData.setReg, Width.bits, ConstExpr.interp!, htk]
      at hcnt ⊢
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 6 : Nat) = 64 from rfl, Nat.mod_eq_of_lt hcnt]
    refine hcont _ ⟨_, ?_, (fun h => by cases h), rfl⟩
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem shift_eff_all {P : MachineState → Prop} (c v : Bool) (k0 : Bool → Effects)
    (h : ∀ x, (k0 x).All P) : (if c = true then k0 v else undefined k0).All P := by
  cases c
  · exact h
  · exact h v

private def ShiftImmPost (w : Width) (sk : ShiftKind) (rd : Reg64) (k : Nat)
    (s s' : MachineData) : Prop :=
  ∃ rv status, rv.setWidth w.bits = sk.eval ((s.regs.get64 rd).setWidth w.bits) k ∧
    (w = .W32 → rv = (sk.eval ((s.regs.get64 rd).setWidth w.bits) k).setWidth 64) ∧
    (sk.isRot = true →
      status.pf = s.status.pf ∧ status.zf = s.status.zf ∧ status.sf = s.status.sf) ∧
    s' = { s with regs := s.regs.set64 rd rv, status }

private theorem shift_imm_finish {w : Width} {sk : ShiftKind} {s : MachineData} {rd : Reg64}
    {k : Nat} {next : MachineData → Effects} {P : MachineState → Prop}
    (hcont : ∀ s', ShiftImmPost w sk rd k s s' → (next s').All P)
    (st : StatusFlags) (v : BitVec w.bits) (hv : v = sk.eval ((s.regs.get64 rd).setWidth w.bits) k)
    (hrot : sk.isRot = true →
      st.pf = s.status.pf ∧ st.zf = s.status.zf ∧ st.sf = s.status.sf) :
    (next { s with regs := s.regs.set (regW w rd) v, status := st }).All P := by
  cases w with
  | W8 =>
    exact hcont _ ⟨_, st, by rw [replaceLow_setWidth_le (by decide), hv], (fun h => by cases h),
      hrot, rfl⟩
  | W16 =>
    exact hcont _ ⟨_, st, by rw [replaceLow_setWidth_le (by decide), hv], (fun h => by cases h),
      hrot, rfl⟩
  | W32 =>
    exact hcont _ ⟨_, st, by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        BitVec.setWidth_eq, hv],
      (fun _ => by rw [BitVec.zeroExtend_eq_setWidth, hv]), hrot, rfl⟩
  | W64 =>
    exact hcont _ ⟨_, st, by dsimp only [Width.bits]; rw [BitVec.setWidth_eq, hv],
      (fun h => by cases h), hrot, rfl⟩

private theorem fallsTo_shift_imm_scr (w : Width) (sk : ShiftKind) (s : MachineData) (rd : Reg64)
    (k : Nat) (hk_lt : k < w.bits) (hk0 : k ≠ 0) :
    Directive.FallsTo (insW w (sk.toOp (.reg (regW w rd)) (.imm8 (.int64 (Int64.ofNat k))))) s
      (ShiftImmPost w sk rd k s) := by
  intro _ _ _ _ _ hcont
  have hk_lt256 : k < 256 := Nat.lt_of_lt_of_le hk_lt (by cases w <;> decide)
  have htk := take8_ofNat_toNat hk_lt256
  have hk0' : (k == 0) = false := beq_false_of_ne hk0
  cases w with
  | W8 | W16 | W32 =>
    have htk31 : ((Int64.ofNat k).toBitVec.take 8).toNat &&& 31 = k := by
      rw [htk, show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hk_lt (by decide))]
    cases sk <;> (
      delta ShiftKind.toOp
      simp only [insW, x64InsI, regW, t_step_simp, MachineData.set, MachineData.setReg,
        htk31, hk0', Bool.false_eq_true, ↓reduceIte, hk_lt]
      (try intro _af); (try refine shift_eff_all _ _ _ fun _of => ?_)
      exact shift_imm_finish hcont _ _ rfl (by
        first | exact fun h => False.elim (Bool.false_ne_true h) | exact fun _ => ⟨rfl, rfl, rfl⟩))
  | W64 =>
    have htk63 : ((Int64.ofNat k).toBitVec.take 8).toNat &&& 63 = k := by
      rw [htk, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hk_lt]
    cases sk <;> (
      delta ShiftKind.toOp
      simp only [insW, x64InsI, regW, t_step_simp, MachineData.set, MachineData.setReg,
        htk63, hk0', Bool.false_eq_true, ↓reduceIte, hk_lt]
      (try intro _af); (try refine shift_eff_all _ _ _ fun _of => ?_)
      exact shift_imm_finish hcont _ _ rfl (by
        first | exact fun h => False.elim (Bool.false_ne_true h) | exact fun _ => ⟨rfl, rfl, rfl⟩))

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
    dsimp only [opCopyBitsIns] at hc; cases hc; rcases hpa with rfl
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64)))
      fun _ h => ?_
    subst h
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => Reg64s.get64_set64_same .., rfl,
      x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
        fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opCopyBitsIns] at hc
    by_cases hrs : (rs == rd) = true
    · rw [ite_eq_left hrs] at hc; have heq := (beq_reg64_iff rs rd).1 hrs; subst heq
      have hnz : z32 = false := by
        cases hb : z32 with | false => rfl | true => exact absurd rfl (hz hb).2
      subst hnz; cases hc
      exact _root_.Program.wp_nil ⟨hpa, (fun h => by cases h), rfl, Machine.Frame.refl _ _ _ _ _⟩
    · rw [ite_eq_right hrs] at hc; cases hc; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s rd rs)) fun _ h => ?_; subst h
      exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_movWVal, hpa.2]),
        fun _ hw => by subst hw; rw [Reg64s.get64_set64_same]; dsimp only [movWVal]; rw [hpa.2],
        rfl, x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
          fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩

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
      cases h
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [emitClean_ite, emitClean_cons, emitClean_nil]
      exact wp_optMovW w s rd ra hpa.2
    | imm ca =>
      rcases hpa with rfl; cases h
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64)))
        fun _ h1 => ?_; subst h1
      exact ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth],
        fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl, rfl⟩
  obtain ⟨seq, rfl, rfl, hpre⟩ := hsetup
  rw [emitClean_append]
  refine Program.wp.append hpre fun s1 h1 => ?_
  simp only [emitClean_cons, emitClean_nil]
  refine Program.wp.mono (Directive.FallsTo.wp
    (fallsTo_shift_imm_scr w sk s1 rd _ hcnt_lt hcnt_ne)) fun _ h2 => ?_
  rcases h2 with ⟨rv, st, hrv, hrvz, hrot, rfl⟩
  refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h1.1]),
    fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h1.1],
    h1.2.2.1, x64_frame_of_eq (fun r hr => by
      have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
      rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne]) h1.2.2.2.1 ?_⟩
  cases hrt : sk.isRot
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact updFlags_maskAll _ _
  · simp only [↓reduceIte]
    obtain ⟨hpf, hzf, hsf⟩ := hrot hrt
    exact updFlags_maskCF_OF (hpf.trans (congrArg StatusFlags.pf h1.2.2.2.2))
      (hzf.trans (congrArg StatusFlags.zf h1.2.2.2.2))
      (hsf.trans (congrArg StatusFlags.sf h1.2.2.2.2))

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

private theorem rotateRight_sub_eq_rotateLeft {n k : Nat} (hk : k < n) (hk0 : k ≠ 0)
    (v : BitVec n) : v.rotateRight (n - k) = v.rotateLeft k := by
  have hsub_lt : n - k < n := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hk)
    (Nat.pos_of_ne_zero hk0)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hsub_lt, Nat.mod_eq_of_lt hk, Nat.sub_sub_self (Nat.le_of_lt hk)]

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
  rw [opShiftIns_imm_eq] at hc; dsimp only at hc
  by_cases hcnt : (cb.toNat % w.bits == 0) = true
  · rw [ite_eq_left hcnt] at hc
    have hnz : z32 = false := by
      cases hb : z32 with
      | false => rfl
      | true => obtain ⟨hw, hne⟩ := hz hb; subst hw; exact absurd (beq_iff_eq.mp hcnt) hne
    subst hnz; rw [beq_iff_eq.mp hcnt, sk.eval_zero]
    exact opCopyBits_rd_wp false w (fun h => by cases h) hc hpa
  · have hcnt_ne : cb.toNat % w.bits ≠ 0 := fun h => hcnt (beq_iff_eq.2 h)
    have hcnt_lt : cb.toNat % w.bits < w.bits := Nat.mod_lt _ (width_bits_pos w)
    rw [ite_eq_right hcnt] at hc
    by_cases hbmi : ((w == .W32 || w == .W64) && sk.isRot) = true
    · rw [ite_eq_left hbmi] at hc
      obtain ⟨hw_b, hrot⟩ := Bool.and_eq_true_iff.mp hbmi
      have hw := width_32_or_64 hw_b
      have hrot_eq : va.rotateRight
          (if sk == .rotl then w.bits - cb.toNat % w.bits else cb.toNat % w.bits) =
          sk.eval va (cb.toNat % w.bits) := by
        cases sk with
        | rotl => exact rotateRight_sub_eq_rotateLeft hcnt_lt hcnt_ne va
        | rotr => rfl
        | shl | lshr | ashr => cases hrot
      have hrot_lt :
          (if sk == .rotl then w.bits - cb.toNat % w.bits else cb.toNat % w.bits) < w.bits := by
        cases sk with
        | rotl => exact Nat.sub_lt (width_bits_pos w) (Nat.pos_of_ne_zero hcnt_ne)
        | rotr => exact hcnt_lt
        | shl | lshr | ashr => cases hrot
      cases pa with
      | vec _ => cases hc
      | gpr ra =>
        cases hc; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_rorx_scr w hw s rd ra _ hrot_lt))
          fun _ h => ?_
        rcases h with ⟨rv, hrv, hrvz, rfl⟩
        exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hpa.2, hrot_eq]),
          fun _ hw' => by rw [Reg64s.get64_set64_same, hrvz hw', hpa.2, hrot_eq],
          rfl, x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
            fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩
      | imm ca =>
        rcases hpa with rfl; cases hc; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) fun _ h => ?_; subst h
        exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
          fun _ _ => Reg64s.get64_set64_same .., rfl,
          x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
            fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩
    · rw [ite_eq_right hbmi] at hc
      by_cases hlea : ((w == .W32 || w == .W64) && sk == .shl) = true
      · rw [ite_eq_left hlea] at hc
        obtain ⟨hw_b, hsh_b⟩ := Bool.and_eq_true_iff.mp hlea
        cases pa with
        | gpr ra =>
          cases hsc : AddrScale.ofShift? (cb.toNat % w.bits) with
          | none => rw [hsc] at hc; exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc
          | some sc =>
            rw [hsc] at hc; dsimp only at hc
            by_cases hr : (ra != rd && ra != .rsp) = true
            · rw [ite_eq_left hr] at hc; cases hc
              have hw := width_32_or_64 hw_b
              have hk_eq : cb.toNat % w.bits = sc.shift := ofShift?_eq_shift hsc
              have hsh : sk = .shl := beq_iff_eq.mp hsh_b; subst hsh
              have hval : (va <<< sc.shift) = ShiftKind.shl.eval va (cb.toNat % w.bits) := by
                rw [hk_eq]; rfl
              simp only [emitClean_cons, emitClean_nil]
              refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaIdx_z w hw s rd ra sc 0))
                fun _ h => ?_
              rcases h with ⟨rv, hrv, hrvz, rfl⟩
              exact ⟨(GprHolds.bits_iff w _ _).2 (by
                  rw [Reg64s.get64_set64_same, hrv, hpa.2, Int64.toBitVec_zero,
                    BitVec.setWidth_zero, BitVec.add_zero, hval]),
                fun _ hw' => by
                  rw [Reg64s.get64_set64_same, hrvz hw', hpa.2, Int64.toBitVec_zero,
                    BitVec.setWidth_zero, BitVec.add_zero, hval],
                rfl, x64_frame_of_eq (fun r hr' => Reg64s.get64_set64_of_ne _ rd r _
                  fun h => hr' (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩
            · rw [ite_eq_right hr] at hc; exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc
        | _ => exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc
      · rw [ite_eq_right hlea] at hc; exact opShift_imm_fb_wp z32 w sk hcnt_lt hcnt_ne hpa hc

private theorem opShiftScrIns_vec_none (scr : List (Reg64 × BitVec 64)) (w : Width) (sk : ShiftKind)
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (vm : RegMm) (rd : Reg64) :
    opShiftScrIns scr w sk pa (.vec vm) rd = none := by
  rcases hsk with rfl | rfl | rfl <;> (cases w <;> cases pa <;> rfl)

private theorem opShiftScrIns_imm_eq (scr : List (Reg64 × BitVec 64)) (w : Width) (sk : ShiftKind)
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (cb : BitVec w.bits) (rd : Reg64) :
    opShiftScrIns scr w sk pa (.imm cb) rd =
      (opShiftIns w sk pa (.imm cb) rd).map (fun p => (p.1, p.2, scr)) := by
  rcases hsk with rfl | rfl | rfl <;> (cases w <;> cases pa <;> rfl)

private theorem opShiftScrIns_gpr_slow_eq (scr : List (Reg64 × BitVec 64)) (w : Width)
    (hw : w = .W8 ∨ w = .W16) (sk : ShiftKind) (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rb rd : Reg64) :
    opShiftScrIns scr w sk pa (.gpr rb) rd =
      (opShiftIns w sk pa (.gpr rb) rd).map (fun p => (p.1, p.2, [])) := by
  rcases hw with rfl | rfl <;> rcases hsk with rfl | rfl | rfl <;> (cases pa <;> rfl)

private theorem opShiftScrIns_gpr_bmi2_eq (scr : List (Reg64 × BitVec 64)) (w : Width)
    (hw : w = .W32 ∨ w = .W64) (sk : ShiftKind)
    {bmiOp : Reg w → RegOrMem w → Reg w → Operation w} (hbmi : sk.toBmi2Op? = some bmiOp)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rb rd : Reg64) :
    opShiftScrIns scr w sk pa (.gpr rb) rd =
      match pa with
      | .imm ca =>
        let m := x64MovImmScr scr (ca.setWidth 64)
        some (m.1 ++ [x64InsI w (bmiOp (regW w rd) (.reg (regW w m.2.1)) (regW w rb))],
          maskNone, m.2.2)
      | .gpr ra => some ([x64InsI w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))],
          maskNone, scr)
      | .vec _ => none := by
  rcases hw with rfl | rfl <;> cases sk <;> cases hbmi <;> cases pa <;> rfl

public theorem opShiftScr_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (sk : ShiftKind) (scr : List (Reg64 × BitVec 64))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {c : List Instr}
    {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hsk : sk = .shl ∨ sk = .lshr ∨ sk = .ashr)
    (hz : z32 = true → w = .W32 ∧ (∀ cb, pb = .imm cb → cb.toNat % 32 ≠ 0) ∧ ∀ v, pb ≠ .vec v)
    (hc : opShiftScrIns scr w sk pa pb rd = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      OpPostZ z32 w rd (sk.eval va (vb.toNat % w.bits)) clob s s' ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  cases pb with
  | vec vm => rw [opShiftScrIns_vec_none scr w sk hsk pa vm rd] at hc; cases hc
  | imm cb =>
    rcases hpb with rfl; rw [opShiftScrIns_imm_eq scr w sk hsk pa cb rd] at hc
    obtain ⟨⟨c0, cl0⟩, hc0, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk; clear hc
    refine Program.wp.mono (opShift_imm_rd_wp z32 w sk
      (fun h => let ⟨hw, hm, _⟩ := hz h; ⟨hw, by subst hw; exact hm cb rfl⟩) hc0 hpa)
      fun s' h => ?_
    exact ⟨⟨⟨h.1, h.2.2.1, h.2.2.2.weaken (fun _ hr => mem_sub_rd_scratch hr)
        (fun _ hf => hf) (BitVec.and_not_self _)⟩, h.2.1⟩,
      scrOk_mono hscr (fun r hr => h.2.2.2.1 r fun hm' => hrd (List.mem_singleton.mp hm' ▸ hr))⟩
  | gpr rb =>
    have hrb_sc := hargs rb (List.mem_append_right _ List.mem_cons_self)
    have hcases : (w = .W32 ∨ w = .W64) ∨ (w = .W8 ∨ w = .W16) := by
      cases w with
      | W8 => exact Or.inr (Or.inl rfl)
      | W16 => exact Or.inr (Or.inr rfl)
      | W32 => exact Or.inl (Or.inl rfl)
      | W64 => exact Or.inl (Or.inr rfl)
    rcases hcases with hw | hw
    · have hbmi : ∃ bmiOp : Reg w → RegOrMem w → Reg w → Operation w, sk.toBmi2Op? = some bmiOp :=
        by rcases hsk with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨bmiOp, hbmi_eq⟩ := hbmi
      rw [opShiftScrIns_gpr_bmi2_eq scr w hw sk hbmi_eq pa rb rd] at hc
      cases pa with
      | vec _ => cases hc
      | imm ca =>
        rcases hpa with rfl; dsimp only at hc
        cases hmv : x64MovImmScr scr (ca.setWidth 64) with
        | mk mv pair => cases pair with | mk rx scr1 =>
        rw [hmv] at hc; cases hc
        obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr
        have hrb_ne_rx : rb ≠ rx := fun he => hrb_sc (he ▸ hrx_sc)
        rw [emitClean_append]
        refine Program.wp.append hmv_wp fun s1 h1 => ?_
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_bmi2Shift_scr w hw sk hbmi_eq s1 rd rx rb)) fun _ h2 => ?_
        rcases h2 with ⟨rv, hrv, hrvz, rfl⟩
        have hrx1 : (s1.regs.get64 rx).setWidth w.bits = ca := by rw [h1.1, setWidth_64_setWidth]
        have hrb1 : (s1.regs.get64 rb).setWidth w.bits = vb := by
          rw [h1.2.2.1 rb (fun hm => hrb_ne_rx (List.mem_singleton.mp hm)), hpb.2]
        have hres : rv.setWidth w.bits = sk.eval ca (vb.toNat % w.bits) := by rw [hrv, hrx1, hrb1]
        exact ⟨OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, hres])
            (fun _ hw' => by rw [Reg64s.get64_set64_same, hrvz hw', hrx1, hrb1])
            h1.2.2.2.1 ((h1.2.2.1.mono fun _ hm =>
              (List.mem_singleton.mp hm) ▸ hrx_sc).cons_set64 rd _ s1.status)
            h1.2.2.2.2.1 (updFlags_of_status_eq h1.2.2.2.2.2 _),
          scrOk_mono h1.2.1 (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
      | gpr ra =>
        cases hc; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_bmi2Shift_scr w hw sk hbmi_eq s rd ra rb)) fun _ h => ?_
        rcases h with ⟨rv, hrv, hrvz, rfl⟩
        exact ⟨OpPostZ.of_set64 (by rw [hrv, hpa.2, hpb.2])
            (fun _ hw' => by rw [hrvz hw', hpa.2, hpb.2]) (updFlags_of_status_eq rfl _),
          scrOk_mono hscr (fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h => hrd (h ▸ hr))⟩
    · rw [opShiftScrIns_gpr_slow_eq scr w hw sk hsk pa rb rd] at hc
      obtain ⟨⟨c0, cl0⟩, hc0, hmk⟩ := Option.map_eq_some_iff.mp hc; cases hmk; clear hc
      refine Program.wp.mono (opShift_spec w sk hc0 hrd hargs hpa hpb) fun _ hpost => ?_
      refine ⟨⟨hpost, fun hz1 => by
        have hw32 := (hz hz1).1; rcases hw with rfl | rfl <;> cases hw32⟩, fun _ hp => by cases hp⟩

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
    dsimp only [opNegIns] at hc; cases hc; rcases hpa with rfl
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd ((-ca).setWidth 64)))
      fun _ h => ?_; subst h
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => Reg64s.get64_set64_same .., rfl,
      x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
        fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opNegIns] at hc; cases hc
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w s rd rs hpa.2) fun s1 h1 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z w s1 rd)) fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, hrvz, _, rfl⟩
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h1.1]),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h1.1],
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_maskAll _ _)⟩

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
    dsimp only [opNotIns] at hc; cases hc; rcases hpa with rfl
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd ((~~~ca).setWidth 64)))
      fun _ h => ?_; subst h
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => Reg64s.get64_set64_same .., rfl,
      x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
        fun h => hr (List.mem_singleton.mpr h.symm)) rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opNotIns] at hc; cases hc
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w s rd rs hpa.2) fun s1 h1 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_notW_z w s1 rd)) fun _ h2 => ?_
    rcases h2 with ⟨rv, hrv, hrvz, rfl⟩
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h1.1]),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h1.1],
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_of_status_eq h1.2.2.2.2 _)⟩

end LeanQbe.T.Amd64
