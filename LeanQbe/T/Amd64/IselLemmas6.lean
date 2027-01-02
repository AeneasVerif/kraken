module

public import LeanQbe.T.Amd64.IselLemmas4

/-!
# x64 Scalar `GprTarget` Proofs — Part 6 (`opBinLeaMul?` & `x64Gpr.testJcc`)

Verifies:
* `opBin_leaMul_z`: 1-cycle `lea` (+ optional `add`/`shl`) constant multiplication by
  `{3, 5, 6, 9, 10, 12}` at `32`-bit and `64`-bit widths, including `W32` upper-32 zeroing.
* `x64Gpr_testJcc_spec`: macro-fusable `test %r, %r; js/jns` sign-bit branches across
  `{8, 16, 32, 64}` widths and 32-bit sign checks in 64-bit registers (`0x80000000#64`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64
open scoped LeanQbe.T.Amd64.IselStep LeanQbe.T.BvHom

private theorem ite_else_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then x else none) = some y) : b = true ∧ x = some y := by
  cases b with | false => cases h | true => exact ⟨rfl, h⟩
private theorem mem_x64Scratch_r10 : (Reg64.r10 : Reg64) ∈ x64Scratch := List.mem_cons_self
private theorem mem_x64Scratch_r11 : (Reg64.r11 : Reg64) ∈ x64Scratch :=
  List.mem_cons_of_mem _ List.mem_cons_self
private theorem not_mem_pair_iff {α : Type} {a b x : α} (h : x ∉ [a, b]) : x ≠ a ∧ x ≠ b :=
  ⟨fun e => h (e ▸ List.mem_cons_self),
   fun e => h (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self))⟩
private theorem not_mem_rd_x64Scratch {rd r : Reg64} (hr : r ∉ rd :: x64Scratch) :
    r ≠ rd ∧ r ≠ .r10 ∧ r ≠ .r11 :=
  ⟨fun e => hr (e ▸ List.mem_cons_self),
   fun e => hr (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self)),
   fun e => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ List.mem_cons_self)))⟩

/-! ## 1. `opBinLeaMul?` Soundness & `W32` Upper-32 Zeroing -/

private theorem setWidth_shl_32 (v : BitVec 64) (sc : AddrScale) :
    (v <<< sc.shift).setWidth 32 = (v.setWidth 32) <<< sc.shift := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := Nat.lt_trans hi (by decide)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, hi64, decide_true,
    Bool.true_and]
  by_cases hlt : i < sc.shift
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_and]
  · have hsub : i - sc.shift < 32 := Nat.lt_of_le_of_lt (Nat.sub_le i sc.shift) hi
    simp only [hlt, hsub, decide_false, decide_true, Bool.not_false, Bool.true_and]

private theorem fallsTo_leaSIB_scale_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd ra : Reg64) (sc : AddrScale) :
    Directive.FallsTo (.instr (x64InsI w (.lea (regW w rd) (atSIB ra ra sc 0)))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits =
          (s.regs.get64 ra).setWidth w.bits + ((s.regs.get64 ra).setWidth w.bits <<< sc.shift) ∧
        (w = .W32 → rv = ((s.regs.get64 ra).setWidth w.bits +
          ((s.regs.get64 ra).setWidth w.bits <<< sc.shift)).setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ p _ _ _ hk
  rcases hw with rfl | rfl
  · simp only [regW, t_step_simp]
    have hsib := atSIB_interp s.regs ra ra sc 0 p
    rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero] at hsib
    have h32 : (@AddrExpr.interp _ ⟨.W64⟩ (atSIB ra ra sc 0) s.regs p).zeroExtend 32 =
        (s.regs.get64 ra).setWidth 32 + ((s.regs.get64 ra).setWidth 32 <<< sc.shift) := by
      rw [BitVec.zeroExtend_eq_setWidth,
        ← BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        show (@AddrExpr.interp _ ⟨.W64⟩ (atSIB ra ra sc 0) s.regs p).setWidth 64 = _ from hsib,
        setWidth_add_le (by decide), setWidth_shl_32]
    rw [h32]
    exact hk _ ⟨_, by
      rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
        BitVec.setWidth_eq], fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  · simp only [regW, t_step_simp, atSIB_interp]
    rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero]
    refine hk _ ⟨_, ?_, (fun h => nomatch h), rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem fallsTo_addSelf_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd : Reg64) :
    Directive.FallsTo (.instr (x64InsI w (.add (.reg (regW w rd)) (.reg (regW w rd))))) s
      (fun s' =>
        ∃ rv status, rv.setWidth w.bits =
            (s.regs.get64 rd).setWidth w.bits + (s.regs.get64 rd).setWidth w.bits ∧
          (w = .W32 → rv = ((s.regs.get64 rd).setWidth w.bits +
            (s.regs.get64 rd).setWidth w.bits).setWidth 64) ∧
          s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl
  · simp only [regW, t_step_simp, BitVec.zeroExtend_eq_setWidth]
    exact hk _ ⟨_, _, (by rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]), fun _ => rfl, rfl⟩
  · simp only [regW, t_step_simp]
    refine hk _ ⟨_, _, ?_, (fun h => nomatch h), rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem fallsTo_shl2_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd : Reg64) :
    Directive.FallsTo (.instr (x64InsI w (.shl (.reg (regW w rd)) (.imm8 (.int64 2))))) s
      (fun s' =>
        ∃ rv status, rv.setWidth w.bits = ((s.regs.get64 rd).setWidth w.bits <<< 2) ∧
          (w = .W32 → rv = (((s.regs.get64 rd).setWidth w.bits <<< 2).setWidth 64)) ∧
          s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl
  · simp only [regW, t_step_simp, BitVec.zeroExtend_eq_setWidth]
    simp only [show ((Int64.toBitVec 2).take 8).toNat &&& 31 = 2 by decide,
      show (2 == 0) = false by decide, show (2 : Nat) < 32 by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    intro _ _
    exact hk _ ⟨_, _, (by rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq]), fun _ => rfl, rfl⟩
  · simp only [regW, t_step_simp]
    simp only [show ((Int64.toBitVec 2).take 8).toNat &&& 63 = 2 by decide,
      show (2 == 0) = false by decide, show (2 : Nat) < 64 by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    intro _ _
    refine hk _ ⟨_, _, ?_, (fun h => nomatch h), rfl⟩
    dsimp only [Width.bits]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
private theorem bv_add_shl_eq {n : Nat} (v : BitVec n) (k : Nat) :
    v + (v <<< k) = v * (1#n + BitVec.twoPow n k) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_add, BitVec.mul_one]

private theorem bv_mul3 {w : Width} (v : BitVec w.bits) : v + (v <<< 1) = v * 3#w.bits := by
  rw [bv_add_shl_eq]; congr 1; cases w <;> decide
private theorem bv_mul5 {w : Width} (v : BitVec w.bits) : v + (v <<< 2) = v * 5#w.bits := by
  rw [bv_add_shl_eq]; congr 1; cases w <;> decide
private theorem bv_mul9 {w : Width} (v : BitVec w.bits) : v + (v <<< 3) = v * 9#w.bits := by
  rw [bv_add_shl_eq]; congr 1; cases w <;> decide
private theorem bv_mul6 {w : Width} (v : BitVec w.bits) :
    (v + (v <<< 1)) + (v + (v <<< 1)) = v * 6#w.bits := by
  rw [bv_mul3, ← BitVec.mul_add]; congr 1; cases w <;> decide
private theorem bv_mul10 {w : Width} (v : BitVec w.bits) :
    (v + (v <<< 2)) + (v + (v <<< 2)) = v * 10#w.bits := by
  rw [bv_mul5, ← BitVec.mul_add]; congr 1; cases w <;> decide
private theorem bv_mul12 {w : Width} (v : BitVec w.bits) :
    (v + (v <<< 1)) <<< 2 = v * 12#w.bits := by
  rw [bv_mul3, BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]; congr 1; cases w <;> decide
private theorem opBinLeaMul_isMul {w : Width} {k : AluBinKind} {ra : Reg64} {cb : BitVec w.bits}
    {rd : Reg64} {res : List Instr × FlagMask} (h : opBinLeaMul? w k ra cb rd = some res) :
    k = .mul := by
  delta opBinLeaMul? at h
  obtain ⟨hc, _⟩ := ite_else_none_eq h
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1

public abbrev OpBinPostZ (gClob : List Reg64) (z32 : Bool) (w : Width) (rd : Reg64)
    (v : BitVec w.bits) (clob : FlagMask) (s s' : MachineData) : Prop :=
  GprHolds (s'.regs.get64 rd) (.bits w.bits) v ∧ s'.dmem = s.dmem ∧
    x64Mach.Frame x64CondReads s s' gClob [] clob ∧
    (z32 = true → w = .W32 → s'.regs.get64 rd = v.setWidth 64)
private theorem opBinPostZ_of_set64 {w : Width} {rd : Reg64} {rv : BitVec w.bits}
    {z32 : Bool} {st : StatusFlags} {clob : FlagMask} {s : MachineData} {rv64 : BitVec 64}
    (h1 : rv64.setWidth w.bits = rv) (hz : z32 = true → w = .W32 → rv64 = rv.setWidth 64)
    (hup : x64Mach.UpdFlags x64CondReads s { s with regs := s.regs.set64 rd rv64, status := st }
      clob) :
    OpBinPostZ [rd] z32 w rd rv clob s { s with regs := s.regs.set64 rd rv64, status := st } :=
  ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, h1]), rfl,
   x64_frame_of_eq (fun r hr => Reg64s.get64_set64_of_ne _ rd r _
     (fun h => hr (List.mem_singleton.mpr h.symm))) rfl hup,
   fun hz' hw => by rw [Reg64s.get64_set64_same, hz hz' hw]⟩

private theorem opBin_leaMul_one_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (ra rd : Reg64) (sc : AddrScale)
    (cb va : BitVec w.bits) (s : MachineData) (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hmul : va + (va <<< sc.shift) = va * cb) :
    _root_.Program.wp (emitClean [x64InsI w (.lea (regW w rd) (atSIB ra ra sc 0))])
      (OpBinPostZ [rd] z32 w rd (AluBinKind.mul.eval va cb) maskNone s) E s := by
  simp only [emitClean_cons, emitClean_nil, AluBinKind.eval]
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaSIB_scale_z w hw s rd ra sc))
    fun _ h => ?_
  rcases h with ⟨rv, hrv, hrvz, rfl⟩
  exact opBinPostZ_of_set64 (by rw [hrv, hra, hmul]) (fun _ hw' => by rw [hrvz hw', hra, hmul])
    (updFlags_of_status_eq rfl _)

private theorem opBin_leaMul_two_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (ra rd : Reg64) (sc : AddrScale)
    (ins2 : Instr) (f2 : BitVec w.bits → BitVec w.bits) (cb va : BitVec w.bits) (s : MachineData)
    (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hstep2 : ∀ st, Directive.FallsTo (.instr ins2) st (fun st' =>
      ∃ rv status, rv.setWidth w.bits = f2 ((st.regs.get64 rd).setWidth w.bits) ∧
        (w = .W32 → rv = (f2 ((st.regs.get64 rd).setWidth w.bits)).setWidth 64) ∧
        st' = { st with regs := st.regs.set64 rd rv, status }))
    (hmul : f2 (va + (va <<< sc.shift)) = va * cb) :
    _root_.Program.wp (emitClean [x64InsI w (.lea (regW w rd) (atSIB ra ra sc 0)), ins2])
      (OpBinPostZ [rd] z32 w rd (AluBinKind.mul.eval va cb) maskAll s) E s := by
  simp only [emitClean_cons, emitClean_nil, AluBinKind.eval]
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_leaSIB_scale_z w hw s rd ra sc))
    fun _ h1 => ?_
  rcases h1 with ⟨rv1, hrv1, _, rfl⟩
  refine Program.wp.mono (Directive.FallsTo.wp (hstep2 _)) fun _ h2 => ?_
  rcases h2 with ⟨rv2, st2, hrv2, hrvz2, rfl⟩
  have hr1 : ((s.regs.set64 rd rv1).get64 rd).setWidth w.bits = va + (va <<< sc.shift) := by
    rw [Reg64s.get64_set64_same, hrv1, hra]
  exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv2, hr1, hmul]), rfl,
    x64_frame_of_eq (fun r hr => by
      have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
      rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm,
        Reg64s.get64_set64_of_ne _ rd r _ hne.symm]) rfl (updFlags_maskAll _ _),
    fun _ hw' => by rw [Reg64s.get64_set64_same, hrvz2 hw', hr1, hmul]⟩

public theorem opBin_leaMul_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask} (hlea : opBinLeaMul? w k ra cb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (OpBinPostZ [rd] z32 w rd (k.eval va cb) clob s) E s := by
  delta opBinLeaMul? at hlea
  obtain ⟨hcond, hlea1⟩ := ite_else_none_eq hlea; clear hlea
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff, beq_iff_eq] at hcond
  rcases hcond.1.1 with rfl
  have hw3264 : w = .W32 ∨ w = .W64 := hcond.1.2
  by_cases h3 : (cb == 3#w.bits) = true
  · rw [ite_eq_left h3] at hlea1; cases hlea1; rw [beq_iff_eq.mp h3]
    exact opBin_leaMul_one_z z32 w hw3264 ra rd .s2 3#w.bits va s hra (bv_mul3 va)
  rw [ite_eq_right h3] at hlea1; by_cases h5 : (cb == 5#w.bits) = true
  · rw [ite_eq_left h5] at hlea1; cases hlea1; rw [beq_iff_eq.mp h5]
    exact opBin_leaMul_one_z z32 w hw3264 ra rd .s4 5#w.bits va s hra (bv_mul5 va)
  rw [ite_eq_right h5] at hlea1; by_cases h9 : (cb == 9#w.bits) = true
  · rw [ite_eq_left h9] at hlea1; cases hlea1; rw [beq_iff_eq.mp h9]
    exact opBin_leaMul_one_z z32 w hw3264 ra rd .s8 9#w.bits va s hra (bv_mul9 va)
  rw [ite_eq_right h9] at hlea1; by_cases h6 : (cb == 6#w.bits) = true
  · rw [ite_eq_left h6] at hlea1; cases hlea1; rw [beq_iff_eq.mp h6]
    exact opBin_leaMul_two_z z32 w hw3264 ra rd .s2 (aluBinI w .add rd (.reg (regW w rd)))
      (fun x => x + x) 6#w.bits va s hra (fun st => fallsTo_addSelf_z w hw3264 st rd) (bv_mul6 va)
  rw [ite_eq_right h6] at hlea1; by_cases h10 : (cb == 10#w.bits) = true
  · rw [ite_eq_left h10] at hlea1; cases hlea1; rw [beq_iff_eq.mp h10]
    exact opBin_leaMul_two_z z32 w hw3264 ra rd .s4 (aluBinI w .add rd (.reg (regW w rd)))
      (fun x => x + x) 10#w.bits va s hra (fun st => fallsTo_addSelf_z w hw3264 st rd) (bv_mul10 va)
  rw [ite_eq_right h10] at hlea1; obtain ⟨h12, hlea2⟩ := ite_else_none_eq hlea1
  cases hlea2; rw [beq_iff_eq.mp h12]
  exact opBin_leaMul_two_z z32 w hw3264 ra rd .s2
    (x64InsI w (.shl (.reg (regW w rd)) (.imm8 (.int64 2)))) (· <<< 2) 12#w.bits va s hra
    (fun st => fallsTo_shl2_z w hw3264 st rd) (bv_mul12 va)

/-! ## 2. `x64Gpr.testJcc` (`test %r, %r; js/jns`) Soundness -/

private theorem bv_and_singleBit_eq_zero {n k : Nat} (hk : k < n) (v : BitVec n) :
    decide (v &&& (1#n <<< k) = 0#n) = !v.getLsbD k := by
  cases hbit : v.getLsbD k
  · have hzero : v &&& (1#n <<< k) = 0#n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp only [hbit, Bool.false_and]
      · rcases Nat.lt_or_gt_of_ne hik with h | h
        · simp only [h, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
        · have hne0 : ¬(i - k = 0) := Nat.ne_of_gt (Nat.sub_pos_of_lt h)
          simp only [BitVec.getLsbD_one, hne0, decide_false, Bool.and_false]
    rw [hzero, decide_eq_true rfl]; rfl
  · have hne : v &&& (1#n <<< k) ≠ 0#n := fun heq => by
      have hg := congrArg (fun z => z.getLsbD k) heq
      have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
        Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self,
        BitVec.getLsbD_one, hpos, BitVec.getLsbD_zero, hbit] at hg
      cases hg
    rw [decide_eq_false hne]; rfl

private theorem signTestWidth_elim {n : Nat} {mask : BitVec n} {tw : Width}
    (h : signTestWidth? n mask = some tw) :
    tw.bits ≤ n ∧ 0 < tw.bits ∧ mask = 1#n <<< (tw.bits - 1) := by
  delta signTestWidth? at h
  refine withWidth_elim h fun w hn hw => ?_
  subst hn; dsimp only at hw
  by_cases hs : (mask == (1#w.bits <<< (w.bits - 1))) = true
  · rw [ite_eq_left hs] at hw; cases hw
    exact ⟨Nat.le_refl _, by cases tw <;> decide, beq_iff_eq.mp hs⟩
  rw [ite_eq_right hs] at hw
  cases w with
  | W64 =>
    dsimp only at hw
    by_cases hm32 : (mask == 0x80000000#64) = true
    · rw [ite_eq_left hm32] at hw; cases hw
      exact ⟨by decide, by decide, (beq_iff_eq.mp hm32).trans (by decide)⟩
    · rw [ite_eq_right hm32] at hw; cases hw
  | W8 | W16 | W32 => cases hw
private theorem fallsTo_test_reg_self (w : Width) (s : MachineData) (r : Reg64) :
    Directive.FallsTo (.instr (x64InsI w (.test (.reg (regW w r)) (.reg (regW w r))))) s
      (fun s' => ∃ af, s' = { s with
        status := testFlags ((s.regs.get64 r).setWidth w.bits)
          ((s.regs.get64 r).setWidth w.bits) af }) := by
  intro _ _ _ _ _ hk
  cases w <;> (simp only [regW, t_step_simp]; intro af; exact hk _ ⟨af, rfl⟩)

public theorem x64Gpr_testJcc_spec {h : x64Mach.Host} {k j : Nat} {neg : Bool} {n : Nat}
    {r : Reg64} {mask : BitVec n} {l : Sym} {c : List Directive} {clob : FlagMask} {v : BitVec n}
    {s : MachineData} {post : MachineState → Prop}
    (hins : x64Gpr.testJcc neg n r mask l = some (c, clob))
    (hc : c.IsInfixAt (x64Mach.prog h) k) (hl : x64Mach.labelAddr h l = x64Mach.addrOf h j)
    (_hr : r ∉ x64Scratch) (hv : GprHolds (x64Mach.getGpr s r) (.bits n) v)
    (hk : ∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch [] clob →
      x64Mach.mem s' = x64Mach.mem s →
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n = true →
        x64Mach.Run h j s' post) ∧
      ((if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n = false →
        x64Mach.Run h (k + c.length) s' post)) :
    x64Mach.Run h k s post := by
  letI := h
  obtain ⟨cins, hcins, rfl⟩ := emitCleanPair_eq_some.mp hins
  delta x64TestJccIns at hcins
  cases hsw : signTestWidth? n mask with
  | none => rw [hsw] at hcins; cases hcins
  | some tw =>
    obtain ⟨hle, hpos, hmask⟩ := signTestWidth_elim hsw
    rw [hsw] at hcins; cases hcins
    simp only [emitClean_cons, emitClean_nil] at hc hk
    have htw : (s.regs.get64 r).setWidth tw.bits = v.setWidth tw.bits := by
      rw [← hv.2, BitVec.setWidth_setWidth_of_le _ hle]
    have hw0 : _root_.Program.wp
        [.instr (x64InsI tw (.test (.reg (regW tw r)) (.reg (regW tw r))))]
        (fun s' => ∃ af, s' = { s with
          status := testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af })
        (fun _ _ => False) s := by
      have hf := Directive.FallsTo.wp (E := fun _ _ => False) (fallsTo_test_reg_self tw s r)
      rw [htw] at hf; exact hf
    refine Program.wp.eventually hw0 (List.isInfixAt_singleton.mpr hc.cons.1) ?_
      (fun _ _ hf => hf.elim)
    rintro s1 ⟨af, rfl⟩
    refine Host.eventually_of_interp_cps hc.cons.2.cons.1 ?_
    simp only [t_step_simp, x64InsI]
    have hrun := hk { s with status := testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af }
      (x64_frame_of_eq (fun _ _ => rfl) rfl (updFlags_maskAll s _)) rfl
    have hlab : Kraken.Labels.label! l = Host.addrOf j := hl
    have hlt_tw : tw.bits - 1 < tw.bits := Nat.sub_lt hpos (by decide)
    have hbit_lt : tw.bits - 1 < n := Nat.lt_of_lt_of_le hlt_tw hle
    have hsf : (v.setWidth tw.bits).msb = v.getLsbD (tw.bits - 1) := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      simp only [hlt_tw, decide_true, Bool.true_and]
    have hcond : (if neg then CondCode.s else CondCode.ns).interp
          (testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af) =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n := by
      rw [hmask]
      have h0 := bv_and_singleBit_eq_zero hbit_lt v
      cases neg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [CondCode.interp, testFlags, StatusFlags.from_result, CmpOp.evalBits]
        rw [BitVec.and_self, hsf, h0]
      · simp only [↓reduceIte]
        dsimp only [CondCode.interp, testFlags, StatusFlags.from_result, CmpOp.evalBits]
        rw [BitVec.and_self, hsf, decide_not, h0, Bool.not_not]
    cases hres : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n with
    | true =>
      rw [hcond.trans hres]; simp only [↓reduceIte]; rw [hlab]; exact hrun.1 hres
    | false =>
      rw [hcond.trans hres]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hrun.2 hres

/-! ## 3. `op_spec` Lemma: `opBin` -/

public theorem AluBinKind.comm_eq {k : AluBinKind} (hk : k.isComm = true) {n : Nat}
    (a b : BitVec n) : k.eval a b = k.eval b a := by
  cases k <;> first | cases hk | dsimp only [AluBinKind.eval]
  · exact BitVec.add_comm a b
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b
  · exact BitVec.mul_comm a b

public abbrev OpBinPostAluZ (gClob : List Reg64) (z32 : Bool) (w : Width) (k : AluBinKind)
    (rd : Reg64) (v : BitVec w.bits) (clob : FlagMask) (s s' : MachineData) : Prop :=
  OpBinPostZ gClob z32 w rd v clob s s' ∧ (clob ≠ maskNone → AluFlagOk k w v s'.status)
private theorem opBinPostAluZ_weaken {g1 g2 : List Reg64} {z32 : Bool} {w : Width}
    {k : AluBinKind} {rd : Reg64} {v : BitVec w.bits} {clob : FlagMask} {s s' : MachineData}
    (hsub : ∀ r ∈ g1, r ∈ g2) (h : OpBinPostAluZ g1 z32 w k rd v clob s s') :
    OpBinPostAluZ g2 z32 w k rd v clob s s' :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1.weaken hsub (fun _ hf => hf) (BitVec.and_not_self clob),
    h.1.2.2.2⟩, h.2⟩

@[expose] public def opBinUsesR11 (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Bool :=
  match pa with
  | .gpr ra =>
    match pb with
    | .gpr rb =>
      !(ra == rd || (k.isComm && rb == rd) || (k == .sub && rb == rd)) &&
        (opBinLeaReg? w k ra rb rd).isNone && rb == rd
    | _ => false
  | .imm ca =>
    match pb with
    | .gpr rb => k == .sub && ca != 0#w.bits && ca != ~~~0#w.bits && rb == rd
    | _ => false
  | _ => false

@[expose] public def regImmUsesR10 (w : Width) (k : AluBinKind) (ra : Reg64)
    (cb : BitVec w.bits) (rd : Reg64) : Bool :=
  !(w != .W64 || fitsImm32 (cb.setWidth 64)) &&
    (opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
      opBinAndMask? w k ra cb rd).isNone

@[expose] public def opBinCoreClobRegs (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : List Reg64 :=
  let r10 : List Reg64 :=
    match pa with
    | .gpr ra => match pb with
      | .imm cb => if regImmUsesR10 w k ra cb rd then [.r10] else []
      | _ => []
    | .imm ca => match pb with
      | .gpr rb => if k.isComm && regImmUsesR10 w k rb ca rd then [.r10] else []
      | _ => []
    | _ => []
  let r11 : List Reg64 := if opBinUsesR11 w k pa pb rd then [.r11] else []
  rd :: (r10 ++ r11)

@[expose] public def opBinDispHit (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (vh : VariantHint) : Bool :=
  match vh with
  | .disp off =>
    (w == .W32 || w == .W64) && fitsImm32 off.toBitVec && match pa with
      | .gpr _ => match pb with
        | .imm cb =>
          if k == .add then off.toBitVec.setWidth w.bits == cb
          else if k == .sub then (-off.toBitVec).setWidth w.bits == cb else false
        | .gpr _ | .vec _ => false
      | .imm ca => match pb with
        | .gpr _ => k == .add && off.toBitVec.setWidth w.bits == ca
        | .imm _ | .vec _ => false
      | .vec _ => false
  | _ => false

@[expose] public def opBinDecIncHit (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (vh : VariantHint) : Bool :=
  match vh with
  | .decInc => match pa with
    | .gpr _ => match pb with
      | .imm cb => (k == .add || k == .sub) && (cb == 1#w.bits || cb == -1#w.bits)
      | .gpr _ | .vec _ => false
    | .imm ca => match pb with | .gpr _ => k == .add && ca == 1#w.bits | .imm _ | .vec _ => false
    | .vec _ => false
  | _ => false

@[expose] public def opBinClobRegs (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    List Reg64 :=
  if opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh then [rd]
  else opBinCoreClobRegs w k pa pb rd
private theorem mem_ite_reg_scratch {rd r sreg : Reg64} (hs : sreg ∈ x64Scratch) {b : Bool}
    (hb : r ∈ (if b then [sreg] else [])) : r ∈ rd :: x64Scratch := by
  cases b with
  | false => cases hb
  | true => rcases List.mem_singleton.mp hb with rfl; exact List.mem_cons_of_mem _ hs

public theorem opBinClobRegs_subset_scratch (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    ∀ r ∈ opBinClobRegs w k pa pb rd vh, r ∈ rd :: x64Scratch := by
  intro r hr
  delta opBinClobRegs at hr
  by_cases hhit : (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) = true
  · rw [ite_eq_left hhit] at hr; rcases List.mem_singleton.mp hr with rfl; exact List.mem_cons_self
  rw [ite_eq_right hhit] at hr; clear hhit
  delta opBinCoreClobRegs at hr; dsimp only at hr
  rcases List.mem_cons.mp hr with rfl | hrest
  · exact List.mem_cons_self
  rcases List.mem_append.mp hrest with hr10 | hr11
  · cases pa with
    | vec _ => cases hr10
    | gpr _ =>
      cases pb with
      | imm _ => exact mem_ite_reg_scratch mem_x64Scratch_r10 hr10
      | gpr _ | vec _ => cases hr10
    | imm _ =>
      cases pb with
      | gpr _ => exact mem_ite_reg_scratch mem_x64Scratch_r10 hr10
      | imm _ | vec _ => cases hr10
  · exact mem_ite_reg_scratch mem_x64Scratch_r11 hr11

private theorem opBin_regImm_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    (hrd : rd ∉ x64Scratch) (hra_g : ra ∉ x64Scratch)
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    let pre : List Instr := if ra == rd then [] else [movWI w rd ra]
    let pair : List Instr × FlagMask :=
      if w != .W64 || fitsImm32 (cb.setWidth 64) then
        (pre ++ [aluBinI w k rd (immBitsOp w cb)], maskAll)
      else
        ([moviI .r10 (cb.setWidth 64)] ++ pre ++ [aluBinI w k rd (.reg (regW w .r10))], maskAll)
    let gClob := if w != .W64 || fitsImm32 (cb.setWidth 64) then [rd] else [rd, .r10]
    _root_.Program.wp (emitClean pair.1)
      (OpBinPostAluZ gClob z32 w k rd (k.eval va cb) pair.2 s) E s := by
  intro pre pair gClob
  have hrd10 := (ne_of_not_mem_x64Scratch hrd).1
  have hra10 := (ne_of_not_mem_x64Scratch hra_g).1
  dsimp only [pair, pre, gClob]
  by_cases hfit : (w != .W64 || fitsImm32 (cb.setWidth 64)) = true
  · simp only [hfit, ↓reduceIte, emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w s rd ra hra) fun s1 h1 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_imm_z w k s1 rd cb))
      fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, hrvz, halu, rfl⟩
    rw [h1.1] at halu
    exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h1.1]),
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_maskAll _ _),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h1.1]⟩, fun _ => halu⟩
  · simp only [hfit, Bool.false_eq_true, ↓reduceIte,
      emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cb.setWidth 64)))
      fun _ h0 => ?_
    subst h0
    have hra1 : ((s.regs.set64 .r10 (cb.setWidth 64)).get64 ra).setWidth w.bits = va := by
      rw [Reg64s.get64_set64_of_ne _ .r10 ra _ hra10.symm, hra]
    refine Program.wp.append
      (wp_optMovW w { s with regs := s.regs.set64 .r10 (cb.setWidth 64) } rd ra hra1)
      fun s2 h2 => ?_
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k s2 rd .r10))
      fun _ h3 => ?_
    rcases h3 with ⟨rv, st, hrv, hrvz, halu, rfl⟩
    have h10 : (s2.regs.get64 .r10).setWidth w.bits = cb := by
      rw [h2.2.1 .r10 hrd10.symm, Reg64s.get64_set64_same, setWidth_64_setWidth]
    rw [h2.1, h10] at halu
    exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h2.1, h10]),
      h2.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne := not_mem_pair_iff hr
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.1.symm, h2.2.1 r hne.1,
          Reg64s.get64_set64_of_ne _ .r10 r _ hne.2.symm])
      h2.2.2.2.1 (updFlags_maskAll _ _),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h2.1, h10]⟩, fun _ => halu⟩

private theorem opBin_incDec_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (hk : k = .add ∨ k = .sub)
    (isInc : Bool) (ra rd : Reg64) (va : BitVec w.bits) (s : MachineData)
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    let pre : List Instr := if ra == rd then [] else [movWI w rd ra]
    let d : Instr := x64InsI w (if isInc then .inc (.reg (regW w rd)) else .dec (.reg (regW w rd)))
    let res := if isInc then va + 1#w.bits else va - 1#w.bits
    _root_.Program.wp (emitClean (pre ++ [d]))
      (OpBinPostAluZ [rd] z32 w k rd res maskDecInc s) E s := by
  intro pre d res; dsimp only [pre, d, res]
  simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
  refine Program.wp.append (wp_optMovW w s rd ra hra) fun s1 h1 => ?_
  have fin {res' : BitVec w.bits} {dir : Directive}
      (hf : Directive.FallsTo dir s1 (fun s2 =>
        ∃ rv st, rv.setWidth w.bits = res' ∧ (w = .W32 → rv = res'.setWidth 64) ∧
          st.zf = decide (res' = 0#w.bits) ∧ st.cf = s1.status.cf ∧
          s2 = { s1 with regs := s1.regs.set64 rd rv, status := st })) :
      _root_.Program.wp [dir] (OpBinPostAluZ [rd] z32 w k rd res' maskDecInc s) E s1 := by
    refine Program.wp.mono (Directive.FallsTo.wp hf) fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, hrvz, hzf, hcf, rfl⟩
    exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv]),
      h1.2.2.1, x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_maskDecInc (hcf.trans (congrArg StatusFlags.cf h1.2.2.2.2))),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw]⟩,
      fun _ => by rcases hk with rfl | rfl <;> exact hzf⟩
  cases isInc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fin (by rw [← h1.1]; exact fallsTo_decW_z w s1 rd)
  · simp only [↓reduceIte]
    exact fin (by rw [← h1.1]; exact fallsTo_incW_z w s1 rd)

private theorem opBin_leaImm_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask} (hlea : opBinLeaImm? w k ra cb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va cb) clob s) E s := by
  delta opBinLeaImm? at hlea
  obtain ⟨hcond, hlea⟩ := ite_else_none_eq hlea
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  let lw : Width := if w == .W64 then .W64 else .W32
  have hlw : lw = .W32 ∨ lw = .W64 := by cases w <;> first | exact Or.inl rfl | exact Or.inr rfl
  have hle : w.bits ≤ lw.bits := by cases w <;> decide
  have run (off : Int64) (heq : va + off.toBitVec.setWidth w.bits = k.eval va cb) :
      _root_.Program.wp (emitClean [x64InsI lw (.lea (regW lw rd) (atDisp ra off))])
        (OpBinPostAluZ [rd] z32 w k rd (k.eval va cb) maskNone s) E s := by
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaDisp_z lw hlw s rd ra off))
      fun _ h => ?_
    rcases h with ⟨rv, hrv, hrvz, rfl⟩
    have hlow : rv.setWidth w.bits = k.eval va cb := by
      rw [← BitVec.setWidth_setWidth_of_le rv hle, hrv, setWidth_add_le hle,
        BitVec.setWidth_setWidth_of_le _ hle, BitVec.setWidth_setWidth_of_le _ hle, hra, heq]
    exact ⟨opBinPostZ_of_set64 hlow (fun _ hw => by
      subst hw; have h32 : lw = .W32 := rfl; rw [hrvz h32, h32, hra, heq])
      (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩
  rcases hcond.2 with rfl | rfl
  · by_cases hfits : fitsImm32 (cb.signExtend 64) = true
    · simp only [beq_self_eq_true, ↓reduceIte, hfits] at hlea; cases hlea
      have hoff : (Int64.ofBitVec (cb.signExtend 64)).toBitVec.setWidth w.bits = cb := by
        rw [Int64.toBitVec_ofBitVec, ← BitVec.truncate_eq_setWidth]
        exact truncate_signExtend_64 (width_bits_le_64 w) cb
      exact run _ (by rw [hoff]; rfl)
    · simp only [beq_self_eq_true, ↓reduceIte, hfits, Bool.false_eq_true] at hlea; cases hlea
  · by_cases hfits : fitsImm32 ((-cb).signExtend 64) = true
    · have hne : (AluBinKind.sub == AluBinKind.add) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hfits] at hlea; cases hlea
      have hoff : (Int64.ofBitVec ((-cb).signExtend 64)).toBitVec.setWidth w.bits = -cb := by
        rw [Int64.toBitVec_ofBitVec, ← BitVec.truncate_eq_setWidth]
        exact truncate_signExtend_64 (width_bits_le_64 w) (-cb)
      exact run _ (by rw [hoff, AluBinKind.eval, BitVec.sub_eq_add_neg])
    · have hne : (AluBinKind.sub == AluBinKind.add) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hfits] at hlea; cases hlea

private theorem opBin_leaReg_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rb rd : Reg64) (va vb : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask} (hlea : opBinLeaReg? w k ra rb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) (hrb : (s.regs.get64 rb).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) clob s) E s := by
  delta opBinLeaReg? at hlea
  obtain ⟨hcond, hlea1⟩ := ite_else_none_eq hlea; clear hlea
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff, beq_iff_eq] at hcond
  rcases hcond.1.1.1 with rfl
  have hw3264 : w = .W32 ∨ w = .W64 := hcond.1.1.2
  by_cases h1 : (rb != .rsp) = true
  · rw [ite_eq_left h1] at hlea1; cases hlea1
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaSIB_z w hw3264 s rd ra rb))
      fun _ h => ?_
    rcases h with ⟨rv, hrv, hrvz, rfl⟩
    exact ⟨opBinPostZ_of_set64 (by rw [hrv, hra, hrb]; rfl)
      (fun _ hw => by rw [hrvz hw, hra, hrb]; rfl) (updFlags_of_status_eq rfl _),
      fun h => absurd rfl h⟩
  · rw [ite_eq_right h1] at hlea1
    obtain ⟨_, hlea2⟩ := ite_else_none_eq hlea1; cases hlea2
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaSIB_z w hw3264 s rd rb ra))
      fun _ h => ?_
    rcases h with ⟨rv, hrv, hrvz, rfl⟩
    exact ⟨opBinPostZ_of_set64 (by rw [hrv, hra, hrb, BitVec.add_comm]; rfl)
      (fun _ hw => by rw [hrvz hw, hra, hrb, BitVec.add_comm]; rfl)
      (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩

private theorem opBin_disp_spec [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (rd rb : Reg64) (off : Int64) (va vb : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hwf : ((w == .W32 || w == .W64) && fitsImm32 off.toBitVec) = true)
    (heqv : (s.regs.get64 rb).setWidth w.bits + off.toBitVec.setWidth w.bits = k.eval va vb)
    (hc_eq : c = [x64InsI w (.lea (regW w rd) (atDisp rb off))]) (hcl : clob = maskNone) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) clob s) E s := by
  subst hc_eq; subst hcl; simp only [emitClean_cons, emitClean_nil]
  have hw3264 : w = .W32 ∨ w = .W64 := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff] at hwf; exact hwf.1
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaDisp_z w hw3264 s rd rb off))
    fun _ h => ?_
  rcases h with ⟨rv, hrv, hrvz, rfl⟩
  exact ⟨opBinPostZ_of_set64 (by rw [hrv, heqv]) (fun _ hw => by rw [hrvz hw, heqv])
    (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩
private theorem getLsbD_lowMask {m k : Nat} (i : Nat) (hi : i < m) :
    ((BitVec.allOnes k).setWidth m).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_setWidth]; simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < k
  · exact BitVec.getLsbD_allOnes
  · rw [BitVec.getLsbD_of_ge _ i (Nat.le_of_not_lt h)]; simp only [h, decide_false]

private theorem setWidth_lowMask_and {k : Nat} (hk32 : k ≤ 32)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (va : BitVec w.bits) :
    ((va.setWidth k).setWidth 64).setWidth w.bits = va &&& ((BitVec.allOnes k).setWidth w.bits) ∧
      (w = .W32 → (va.setWidth k).setWidth 64 =
        (va &&& ((BitVec.allOnes k).setWidth w.bits)).setWidth 64) := by
  have hle64 : w.bits ≤ 64 := width_bits_le_64 w
  have h1 : ((va.setWidth k).setWidth 64).setWidth w.bits =
      va &&& ((BitVec.allOnes k).setWidth w.bits) := by
    rw [BitVec.setWidth_setWidth_of_le _ hle64]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      getLsbD_lowMask i hi]
    simp only [hi, decide_true, Bool.true_and, Bool.and_comm]
  refine ⟨h1, fun hw32 => ?_⟩
  subst hw32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and]
  by_cases h32 : i < 32
  · rw [getLsbD_lowMask i h32]
    simp only [hi, decide_true, Bool.true_and, Bool.and_comm]
  · have hge : ¬(i < k) := fun h => h32 (Nat.lt_of_lt_of_le h hk32)
    rw [BitVec.getLsbD_of_ge va i (Nat.le_of_not_lt h32)]
    simp only [hi, hge, decide_true, decide_false, Bool.true_and, Bool.false_and]

private theorem allOnes_sub_eq_not (n : Nat) (x : BitVec n) : ~~~0#n - x = ~~~x := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ n := x.isLt
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_zero, BitVec.toNat_not, Nat.sub_zero]
  have heq : 2 ^ n - x.toNat + (2 ^ n - 1) = 2 ^ n + (2 ^ n - 1 - x.toNat) := by
    rw [← Nat.add_sub_assoc h1, Nat.add_comm (2 ^ n - x.toNat),
      Nat.add_sub_assoc (Nat.sub_pos_of_lt hlt), Nat.sub_right_comm]
  rw [heq, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h1) (by decide)))

private theorem opBin_andMask_movzx_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw3264 : w = .W32 ∨ w = .W64) (m : Nat) (hm : m ≤ 32) (ra rd : Reg64)
    (cb va : BitVec w.bits) (s : MachineData) (d : Directive)
    (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hmask : (BitVec.allOnes m).setWidth w.bits = cb)
    (hstep : Directive.FallsTo d s (fun s' =>
      s' = { s with regs := s.regs.set64 rd (((s.regs.get64 ra).setWidth m).setWidth 64) })) :
    _root_.Program.wp [d] (OpBinPostAluZ [rd] z32 w .and rd (AluBinKind.and.eval va cb) maskNone s)
      E s := by
  refine Program.wp.mono (Directive.FallsTo.wp hstep) fun _ h => ?_; subst h
  have hva : (s.regs.get64 ra).setWidth m = va.setWidth m := by
    rw [← hra, BitVec.setWidth_setWidth_of_le _ (by rcases hw3264 with rfl | rfl
                                                    · exact hm
                                                    · exact Nat.le_trans hm (by decide))]
  have ⟨h1, h2⟩ := setWidth_lowMask_and hm w hw3264 va
  rw [hmask] at h1 h2
  exact ⟨opBinPostZ_of_set64 (by rw [hva, h1]; rfl)
    (fun _ hw => by rw [hva, h2 hw]; rfl) (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩

private theorem opBin_andMask_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask} (hm : opBinAndMask? w k ra cb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va cb) clob s) E s := by
  delta opBinAndMask? at hm; obtain ⟨hcond, hm1⟩ := ite_else_none_eq hm; clear hm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff, beq_iff_eq] at hcond
  rcases hcond with ⟨rfl, hw3264⟩
  by_cases hff : (cb == 0xff#w.bits) = true
  · rw [ite_eq_left hff] at hm1; cases hm1; have hff' := beq_iff_eq.mp hff; subst hff'
    simp only [emitClean_cons, emitClean_nil]
    exact opBin_andMask_movzx_z z32 w hw3264 8 (by decide) ra rd (0xff#w.bits) va s _ hra
      (by rcases hw3264 with rfl | rfl <;> decide) (fallsTo_movzx8 s rd ra)
  rw [ite_eq_right hff] at hm1; by_cases hffff : (cb == 0xffff#w.bits) = true
  · rw [ite_eq_left hffff] at hm1; cases hm1; have hffff' := beq_iff_eq.mp hffff; subst hffff'
    simp only [emitClean_cons, emitClean_nil]
    exact opBin_andMask_movzx_z z32 w hw3264 16 (by decide) ra rd (0xffff#w.bits) va s _ hra
      (by rcases hw3264 with rfl | rfl <;> decide) (fallsTo_movzx16 s rd ra)
  rw [ite_eq_right hffff] at hm1; obtain ⟨h32m, hm2⟩ := ite_else_none_eq hm1; clear hm1
  obtain ⟨hw64, hcb⟩ := Bool.and_eq_true_iff.mp h32m
  have hw64' := (beq_width_iff w .W64).mp hw64; subst hw64'; cases hm2
  simp only [emitClean_cons, emitClean_nil]
  have hcb64 : cb = 0xffffffff#64 := by
    have h := beq_iff_eq.mp hcb; rw [BitVec.setWidth_eq] at h; exact h
  subst hcb64
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movlD s rd ra)) fun _ h => ?_; subst h
  have h64 : s.regs.get64 ra = va := by rw [BitVec.setWidth_eq] at hra; exact hra
  have ⟨h1, _⟩ := setWidth_lowMask_and (k := 32) (by decide) .W64 (Or.inr rfl) va
  rw [show (BitVec.allOnes 32).setWidth 64 = 0xffffffff#64 by decide, BitVec.setWidth_eq] at h1
  exact ⟨opBinPostZ_of_set64 (by
    rw [h64, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, h1]; rfl)
    (fun _ hw => nomatch hw) (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩

private theorem opBin_immFb_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va' : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hrd : rd ∉ x64Scratch) (hra_sc : ra ∉ x64Scratch)
    (hra : (s.regs.get64 ra).setWidth w.bits = va')
    (hm : some ((opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
        opBinAndMask? w k ra cb rd).getD
      (if w != .W64 || fitsImm32 (cb.setWidth 64) then
        ((if ra == rd then [] else [movWI w rd ra]) ++ [aluBinI w k rd (immBitsOp w cb)], maskAll)
      else
        ([moviI .r10 (cb.setWidth 64)] ++ (if ra == rd then [] else [movWI w rd ra]) ++
          [aluBinI w k rd (.reg (regW w .r10))], maskAll))) = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (if regImmUsesR10 w k ra cb rd then [rd, .r10] else [rd])
        z32 w k rd (k.eval va' cb) clob s) E s := by
  have hm := Option.some.inj hm
  cases hlea : opBinLeaImm? w k ra cb rd with
  | some res =>
    rw [hlea] at hm; change res = (c, clob) at hm; subst res
    have hnone : regImmUsesR10 w k ra cb rd = false := by
      delta regImmUsesR10; rw [hlea]; exact Bool.and_false _
    rw [hnone, ite_eq_right Bool.false_ne_true]
    exact opBin_leaImm_z z32 w k ra rd cb va' s hlea hra
  | none =>
    rw [hlea] at hm
    cases hmul : opBinLeaMul? w k ra cb rd with
    | some res =>
      rw [hmul] at hm; change res = (c, clob) at hm; subst res
      have hkmul := opBinLeaMul_isMul hmul
      have hnone : regImmUsesR10 w k ra cb rd = false := by
        delta regImmUsesR10; rw [hlea, hmul]; exact Bool.and_false _
      rw [hnone, ite_eq_right Bool.false_ne_true]
      refine Program.wp.mono (opBin_leaMul_z z32 w k ra rd cb va' s hmul hra)
        fun _ hp => ⟨hp, fun _ => by subst hkmul; trivial⟩
    | none =>
      rw [hmul] at hm
      cases hand : opBinAndMask? w k ra cb rd with
      | some res =>
        rw [hand] at hm
        have h1 : (none <|> (none : Option (List Instr × FlagMask)) <|> some res) = some res := rfl
        rw [h1] at hm; change res = (c, clob) at hm; subst res
        have hnone : regImmUsesR10 w k ra cb rd = false := by
          delta regImmUsesR10; rw [hlea, hmul, hand]; exact Bool.and_false _
        rw [hnone, ite_eq_right Bool.false_ne_true]
        exact opBin_andMask_z z32 w k ra rd cb va' s hand hra
      | none =>
        rw [hand] at hm
        have h1 : (none <|> (none : Option (List Instr × FlagMask)) <|> none) = none := rfl
        rw [h1, Option.getD_none] at hm
        have hru : regImmUsesR10 w k ra cb rd = !(w != .W64 || fitsImm32 (cb.setWidth 64)) := by
          delta regImmUsesR10; rw [hlea, hmul, hand]; exact Bool.and_true _
        rw [hru]
        have hpair := @opBin_regImm_z _ E z32 w k ra rd cb va' s hrd hra_sc hra
        dsimp +zetaHave only at hpair; rw [hm] at hpair
        by_cases hcond : (w != .W64 || fitsImm32 (cb.setWidth 64)) = true
        · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair ⊢; exact hpair
        · simp only [hcond, Bool.not_false, ↓reduceIte] at hpair ⊢; exact hpair
private theorem wk_core_rd [Host] {E : Int64 → MachineData → Prop} {z32 : Bool} {w : Width}
    {k : AluBinKind} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {v : BitVec w.bits} {c' : List Directive} {cl' : FlagMask} {s : MachineData}
    (hw : _root_.Program.wp c' (OpBinPostAluZ [rd] z32 w k rd v cl' s) E s) :
    _root_.Program.wp c'
      (OpBinPostAluZ (opBinCoreClobRegs w k pa pb rd) z32 w k rd v cl' s) E s :=
  Program.wp.mono hw fun _ h =>
    opBinPostAluZ_weaken (fun _ hr => (List.mem_singleton.mp hr) ▸ List.mem_cons_self) h

private theorem wp_load_alu_rd_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (rd rb : Reg64) (va vb : BitVec w.bits) (s : MachineData) (d1 : Directive)
    (rv1 : BitVec 64) (hrb_ne : rb ≠ rd) (hrb : (s.regs.get64 rb).setWidth w.bits = vb)
    (hrv1 : rv1.setWidth w.bits = va)
    (hstep1 : Directive.FallsTo d1 s (· = { s with regs := s.regs.set64 rd rv1 })) :
    _root_.Program.wp [d1, aluBinIns w k rd (.reg (regW w rb))]
      (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) maskAll s) E s := by
  refine Program.wp.cons (Directive.FallsTo.wp hstep1) fun s1 h1 => ?_; subst h1
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k _ rd rb)) fun _ h2 => ?_
  rcases h2 with ⟨rv2, st2, hrv2, hrv2z, halu, rfl⟩
  have hmid : ((s.regs.set64 rd rv1).get64 rd).setWidth w.bits = va := by
    rw [Reg64s.get64_set64_same, hrv1]
  have hrb1 : ((s.regs.set64 rd rv1).get64 rb).setWidth w.bits = vb := by
    rw [Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm, hrb]
  dsimp only at hrv2 hrv2z halu; rw [hmid, hrb1] at hrv2 hrv2z halu
  exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv2]), rfl,
    x64_frame_of_eq (fun r hr => by
      have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
      rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm,
        Reg64s.get64_set64_of_ne _ rd r _ hne.symm]) rfl (updFlags_maskAll _ _),
    fun _ hw => by rw [Reg64s.get64_set64_same, hrv2z hw]⟩, fun _ => halu⟩

private theorem wp_load_r11_alu_mov_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (k : AluBinKind) (rd rb : Reg64) (va vb : BitVec w.bits) (s : MachineData)
    (d1 : Directive) (rv1 : BitVec 64) (hrb11 : rb ≠ .r11)
    (hrb : (s.regs.get64 rb).setWidth w.bits = vb) (hrv1 : rv1.setWidth w.bits = va)
    (hstep1 : Directive.FallsTo d1 s (· = { s with regs := s.regs.set64 .r11 rv1 })) :
    _root_.Program.wp [d1, aluBinIns w k .r11 (.reg (regW w rb)), movW w rd .r11]
      (OpBinPostAluZ [rd, .r11] z32 w k rd (k.eval va vb) maskAll s) E s := by
  refine Program.wp.cons (Directive.FallsTo.wp hstep1) fun _ h1 => ?_; subst h1
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k _ .r11 rb))
    fun _ h2 => ?_
  rcases h2 with ⟨rv2, st2, hrv2, _, halu, rfl⟩
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) fun _ h3 => ?_; subst h3
  have h11a : ((s.regs.set64 .r11 rv1).get64 .r11).setWidth w.bits = va := by
    rw [Reg64s.get64_set64_same, hrv1]
  have h11b : ((s.regs.set64 .r11 rv1).get64 rb).setWidth w.bits = vb := by
    rw [Reg64s.get64_set64_of_ne _ .r11 rb _ hrb11.symm, hrb]
  dsimp only at hrv2 halu; rw [h11a, h11b] at hrv2 halu
  exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by
      rw [Reg64s.get64_set64_same, setWidth_movWVal, Reg64s.get64_set64_same, hrv2]), rfl,
    x64_frame_of_eq (fun r hr => by
      have hne := not_mem_pair_iff hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ hne.1.symm,
        Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm,
        Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm]) rfl (updFlags_maskAll _ _),
    fun _ hw => by
      subst hw; dsimp only [movWVal]
      rw [Reg64s.get64_set64_same, Reg64s.get64_set64_same, hrv2]⟩, fun _ => halu⟩

private theorem opBin_core_gpr_gpr_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (k : AluBinKind) (ra rb rd : Reg64) (va vb : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hra : (s.regs.get64 ra).setWidth w.bits = va) (hrb : (s.regs.get64 rb).setWidth w.bits = vb)
    (hrb_sc : rb ∉ x64Scratch)
    (hm : opBinIns w k (.gpr ra) (.gpr rb) rd .default = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (opBinCoreClobRegs w k (.gpr ra) (.gpr rb) rd) z32 w k rd (k.eval va vb)
        clob s) E s := by
  delta opBinIns at hm; dsimp +zetaHave only at hm
  by_cases h1 : (ra == rd) = true
  · have h1eq := (beq_reg64_iff ra rd).1 h1; subst ra
    rw [ite_eq_left h1] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
    refine wk_core_rd (Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k s rd rb))
      fun _ h => ?_)
    rcases h with ⟨rv, st, hrv, hrvz, halu, rfl⟩
    rw [hra, hrb] at halu
    exact ⟨opBinPostZ_of_set64 (by rw [hrv, hra, hrb]) (fun _ hw => by rw [hrvz hw, hra, hrb])
      (updFlags_maskAll _ _), fun _ => halu⟩
  rw [ite_eq_right h1] at hm
  by_cases h2 : (k.isComm && (rb == rd)) = true
  · rw [ite_eq_left h2] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
    obtain ⟨hcomm, hrb_b⟩ := Bool.and_eq_true_iff.mp h2
    have hrb_eq := (beq_reg64_iff rb rd).1 hrb_b; subst rb
    refine wk_core_rd (Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k s rd ra))
      fun _ h => ?_)
    rcases h with ⟨rv, st, hrv, hrvz, halu, rfl⟩
    rw [hrb, hra, AluBinKind.comm_eq hcomm] at halu
    exact ⟨opBinPostZ_of_set64 (by rw [hrv, hrb, hra, AluBinKind.comm_eq hcomm])
      (fun _ hw => by rw [hrvz hw, hrb, hra, AluBinKind.comm_eq hcomm])
      (updFlags_maskAll _ _), fun _ => halu⟩
  rw [ite_eq_right h2] at hm
  by_cases h3 : ((k == .sub) && (rb == rd)) = true
  · rw [ite_eq_left h3] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
    obtain ⟨hk_b, hrb_b⟩ := Bool.and_eq_true_iff.mp h3
    have hk_eq : k = .sub := beq_iff_eq.mp hk_b
    have hrb_eq := (beq_reg64_iff rb rd).1 hrb_b
    subst hk_eq; subst hrb_eq
    have hra_ne : ra ≠ rb := fun h => h1 ((beq_reg64_iff ra rb).2 h)
    refine wk_core_rd (Program.wp.cons (Directive.FallsTo.wp (fallsTo_negW w s rb)) fun _ h => ?_)
    rcases h with ⟨rv1, st1, hrv1, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w .add _ rb ra))
      fun _ h' => ?_
    rcases h' with ⟨rv2, st2, hrv2, hrv2z, halu, rfl⟩
    have hadd : rv1.setWidth w.bits + ((s.regs.set64 rb rv1).get64 ra).setWidth w.bits =
        va - vb := by
      rw [hrv1, hrb, Reg64s.get64_set64_of_ne _ rb ra _ hra_ne.symm, hra,
        BitVec.add_comm, ← BitVec.sub_eq_add_neg]
    have hres : rv2.setWidth w.bits = va - vb := by
      rw [hrv2, Reg64s.get64_set64_same, AluBinKind.eval, hadd]
    rw [Reg64s.get64_set64_same, AluBinKind.eval, hadd] at halu
    exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same]; exact hres), rfl,
      x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rb := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rb r _ hne.symm,
          Reg64s.get64_set64_of_ne _ rb r _ hne.symm]) rfl (updFlags_maskAll _ _),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrv2z hw, ← hrv2, hres]; rfl⟩, fun _ => halu⟩
  rw [ite_eq_right h3] at hm
  cases hlea : opBinLeaReg? w k ra rb rd with
  | some res =>
    rw [hlea] at hm; cases hm
    exact wk_core_rd (opBin_leaReg_z z32 w k ra rb rd va vb s hlea hra hrb)
  | none =>
    rw [hlea] at hm; dsimp only at hm
    by_cases h4 : (rb != rd) = true
    · rw [ite_eq_left h4] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
      exact wk_core_rd (wp_load_alu_rd_z z32 w k rd rb va vb s (movW w rd ra) _
        ((bne_reg64_iff rb rd).1 h4) hrb (by rw [setWidth_movWVal, hra]) (fallsTo_movW w s rd ra))
    · rw [ite_eq_right h4] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
      have hrbeq : (rb == rd) = true := by
        dsimp only [bne] at h4
        cases hb : (rb == rd) <;> first | rfl | (rw [hb] at h4; exact absurd rfl h4)
      have hr11 : opBinUsesR11 w k (.gpr ra) (.gpr rb) rd = true := by
        delta opBinUsesR11; dsimp only
        rw [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.eq_false_iff.mpr h3,
          hlea, hrbeq]; rfl
      have hclob_eq : opBinCoreClobRegs w k (.gpr ra) (.gpr rb) rd = [rd, .r11] := by
        delta opBinCoreClobRegs; dsimp only; rw [hr11]; rfl
      rw [hclob_eq]
      exact wp_load_r11_alu_mov_z z32 w k rd rb va vb s (movW w .r11 ra) _
        (ne_of_not_mem_x64Scratch hrb_sc).2 hrb (by rw [setWidth_movWVal, hra])
        (fallsTo_movW w s .r11 ra)

private theorem opBin_core_imm_gpr_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (k : AluBinKind) (ca : BitVec w.bits) (rb rd : Reg64) (vb : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hrd : rd ∉ x64Scratch) (hrb_sc : rb ∉ x64Scratch)
    (hrb : (s.regs.get64 rb).setWidth w.bits = vb)
    (hm : opBinIns w k (.imm ca) (.gpr rb) rd .default = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (opBinCoreClobRegs w k (.imm ca) (.gpr rb) rd) z32 w k rd (k.eval ca vb)
        clob s) E s := by
  delta opBinIns at hm; dsimp +zetaHave only at hm
  by_cases hsub0 : (k == .sub && ca == 0) = true
  · rw [ite_eq_left hsub0] at hm
    obtain ⟨hk_b, hca_b⟩ := Bool.and_eq_true_iff.mp hsub0
    have hk_eq : k = .sub := beq_iff_eq.mp hk_b
    have hca_eq : ca = 0#w.bits := beq_iff_eq.mp hca_b
    subst hk_eq; subst hca_eq; cases hm
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    rw [AluBinKind.eval, BitVec.zero_sub]
    refine wk_core_rd (Program.wp.append (wp_optMovW w s rd rb hrb) fun s1 h1 => ?_)
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z w s1 rd)) fun _ h2 => ?_
    rcases h2 with ⟨rv, st, hrv, hrvz, hzf, rfl⟩
    rw [h1.1] at hzf
    exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h1.1]), h1.2.2.1,
      x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_maskAll _ _),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h1.1]⟩, fun _ => hzf⟩
  rw [ite_eq_right hsub0] at hm
  by_cases hsub1 : (k == .sub && ca == ~~~0#w.bits) = true
  · rw [ite_eq_left hsub1] at hm
    obtain ⟨hk_b, hca_b⟩ := Bool.and_eq_true_iff.mp hsub1
    have hk_eq : k = .sub := beq_iff_eq.mp hk_b
    have hca_eq : ca = ~~~0#w.bits := beq_iff_eq.mp hca_b
    subst hk_eq; subst hca_eq; cases hm
    simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    rw [AluBinKind.eval, allOnes_sub_eq_not]
    refine wk_core_rd (Program.wp.append (wp_optMovW w s rd rb hrb) fun s1 h1 => ?_)
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_notW_z w s1 rd)) fun _ h2 => ?_
    rcases h2 with ⟨rv, hrv, hrvz, rfl⟩
    exact ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, h1.1]), h1.2.2.1,
      x64_frame_of_eq (fun r hr => by
        have hne : r ≠ rd := fun e => hr (List.mem_singleton.mpr e)
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.symm, h1.2.1 r hne])
      h1.2.2.2.1 (updFlags_of_status_eq h1.2.2.2.2 _),
      fun _ hw => by rw [Reg64s.get64_set64_same, hrvz hw, h1.1]⟩, fun h => absurd rfl h⟩
  rw [ite_eq_right hsub1] at hm
  by_cases hcomm : k.isComm = true
  · rw [ite_eq_left hcomm] at hm; rw [AluBinKind.comm_eq hcomm]
    have hr11 : opBinUsesR11 w k (.imm ca) (.gpr rb) rd = false := by
      have hk_ne : (k == .sub) = false := beq_false_of_ne (fun h => by subst h; cases hcomm)
      delta opBinUsesR11; dsimp only; rw [hk_ne]; rfl
    have hclob_eq : opBinCoreClobRegs w k (.imm ca) (.gpr rb) rd =
        if regImmUsesR10 w k rb ca rd then [rd, .r10] else [rd] := by
      delta opBinCoreClobRegs; dsimp only; rw [hr11, hcomm]
      cases regImmUsesR10 w k rb ca rd <;> rfl
    rw [hclob_eq]
    exact opBin_immFb_z z32 w k rb rd ca vb s hrd hrb_sc hrb hm
  rw [ite_eq_right hcomm] at hm
  have hk : k = .sub := by cases k <;> first | rfl | exact absurd rfl hcomm
  subst hk
  by_cases hne : (rb != rd) = true
  · rw [ite_eq_left hne] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
    exact wk_core_rd (wp_load_alu_rd_z z32 w .sub rd rb ca vb s (moviD rd (ca.setWidth 64)) _
      ((bne_reg64_iff rb rd).1 hne) hrb (setWidth_64_setWidth w ca)
      (fallsTo_moviD s rd (ca.setWidth 64)))
  · rw [ite_eq_right hne] at hm; cases hm; simp only [emitClean_cons, emitClean_nil]
    have hr11 : opBinUsesR11 w .sub (.imm ca) (.gpr rb) rd = true := by
      delta opBinUsesR11; dsimp only
      have hc0 : (ca == 0#w.bits) = false := by
        have hsub0' : ¬(AluBinKind.sub == AluBinKind.sub && ca == 0#w.bits) = true := hsub0
        cases h' : (ca == 0#w.bits) <;> first | rfl | (rw [h'] at hsub0'; exact absurd rfl hsub0')
      have hc1 : (ca == ~~~0#w.bits) = false := by
        cases h' : (ca == ~~~0#w.bits) <;> first | rfl | (rw [h'] at hsub1; exact absurd rfl hsub1)
      have hrbeq : (rb == rd) = true := by
        dsimp only [bne] at hne
        cases h' : (rb == rd) <;> first | rfl | (rw [h'] at hne; exact absurd rfl hne)
      simp only [beq_self_eq_true, bne, hc0, hc1, hrbeq, Bool.not_false, Bool.and_self]
    have hclob_eq : opBinCoreClobRegs w .sub (.imm ca) (.gpr rb) rd = [rd, .r11] := by
      delta opBinCoreClobRegs; dsimp only; rw [hr11]; rfl
    rw [hclob_eq]
    exact wp_load_r11_alu_mov_z z32 w .sub rd rb ca vb s (moviD .r11 (ca.setWidth 64)) _
      (ne_of_not_mem_x64Scratch hrb_sc).2 hrb (setWidth_64_setWidth w ca)
      (fallsTo_moviD s .r11 (ca.setWidth 64))

private theorem opBin_core_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (rd : Reg64) (s : MachineData) (hrd : rd ∉ x64Scratch)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (va vb : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hm : opBinIns w k pa pb rd .default = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (opBinCoreClobRegs w k pa pb rd) z32 w k rd (k.eval va vb) clob s) E s := by
  cases pa with
  | vec _ => cases pb <;> cases hm
  | gpr ra =>
    cases pb with
    | vec _ => cases hm
    | gpr rb =>
      exact opBin_core_gpr_gpr_z z32 w k ra rb rd va vb s hpa.2 hpb.2
        (hargs rb (List.mem_append_right _ List.mem_cons_self)) hm
    | imm cb =>
      rcases hpb with rfl
      have hclob_eq : opBinCoreClobRegs w k (.gpr ra) (.imm cb) rd =
          if regImmUsesR10 w k ra cb rd then [rd, .r10] else [rd] := by
        delta opBinCoreClobRegs opBinUsesR11; dsimp only
        cases regImmUsesR10 w k ra cb rd <;> rfl
      rw [hclob_eq]
      exact opBin_immFb_z z32 w k ra rd cb va s hrd
        (hargs ra (List.mem_append_left _ List.mem_cons_self)) hpa.2 hm
  | imm ca =>
    rcases hpa with rfl
    cases pb with
    | vec _ => cases hm
    | gpr rb =>
      exact opBin_core_imm_gpr_z z32 w k ca rb rd vb s hrd
        (hargs rb (List.mem_append_right [] List.mem_cons_self)) hpb.2 hm
    | imm cb =>
      rcases hpb with rfl; cases hm
      simp only [emitClean_cons, emitClean_nil]
      refine wk_core_rd (Program.wp.mono
        (Directive.FallsTo.wp (fallsTo_moviD s rd ((k.eval ca cb).setWidth 64))) fun _ h => ?_)
      subst h
      exact ⟨opBinPostZ_of_set64 (setWidth_64_setWidth w _) (fun _ _ => rfl)
        (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩

private def opBinTryDisp (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (off : Int64) :
    Option (List Instr × FlagMask) :=
  if (w == .W32 || w == .W64) && fitsImm32 off.toBitVec then
    match k, pa, pb with
    | .add, .gpr rb, .imm cb =>
      if off.toBitVec.setWidth w.bits == cb then
        some ([x64InsI w (.lea (regW w rd) (atDisp rb off))], maskNone) else none
    | .add, .imm ca, .gpr rb =>
      if off.toBitVec.setWidth w.bits == ca then
        some ([x64InsI w (.lea (regW w rd) (atDisp rb off))], maskNone) else none
    | .sub, .gpr rb, .imm cb =>
      if (-off.toBitVec).setWidth w.bits == cb then
        some ([x64InsI w (.lea (regW w rd) (atDisp rb off))], maskNone) else none
    | _, _, _ => none
  else none

private def opBinTryDecInc (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  match k, pa, pb with
  | .sub, .gpr ra, .imm cb =>
    if cb == 1#w.bits then
      some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.dec (.reg (regW w rd)))],
        maskDecInc)
    else if cb == -1#w.bits then
      some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.inc (.reg (regW w rd)))],
        maskDecInc)
    else none
  | .add, .gpr ra, .imm cb =>
    if cb == 1#w.bits then
      some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.inc (.reg (regW w rd)))],
        maskDecInc)
    else if cb == -1#w.bits then
      some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.dec (.reg (regW w rd)))],
        maskDecInc)
    else none
  | .add, .imm ca, .gpr rb =>
    if ca == 1#w.bits then
      some ((if rb == rd then [] else [movWI w rd rb]) ++ [x64InsI w (.inc (.reg (regW w rd)))],
        maskDecInc)
    else none
  | _, _, _ => none

private theorem opBin_tryDisp_none (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (off : Int64)
    (hd : opBinDispHit w k pa pb (.disp off) = false) :
    opBinTryDisp w k pa pb rd off = none := by
  delta opBinTryDisp; delta opBinDispHit at hd; dsimp only at hd
  by_cases hwf : ((w == .W32 || w == .W64) && fitsImm32 off.toBitVec) = true
  · rw [ite_eq_left hwf]; rw [hwf, Bool.true_and] at hd
    cases pa with
    | vec _ => cases k <;> rfl
    | gpr _ => cases pb with
      | gpr _ | vec _ => cases k <;> rfl
      | imm cb => cases k <;> try rfl
                  · change (off.toBitVec.setWidth w.bits == cb) = false at hd
                    dsimp only; rw [hd]; rfl
                  · change ((-off.toBitVec).setWidth w.bits == cb) = false at hd
                    dsimp only; rw [hd]; rfl
    | imm ca => cases pb with
      | imm _ | vec _ => cases k <;> rfl
      | gpr _ => cases k <;> try rfl
                 change (off.toBitVec.setWidth w.bits == ca) = false at hd; dsimp only; rw [hd]; rfl
  · rw [ite_eq_right hwf]
private theorem opBin_tryDecInc_none (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64)
    (hi : opBinDecIncHit w k pa pb .decInc = false) :
    opBinTryDecInc w k pa pb rd = none := by
  delta opBinTryDecInc; delta opBinDecIncHit at hi; dsimp only at hi
  cases pa with
  | vec _ => cases k <;> rfl
  | gpr _ => cases pb with
    | gpr _ | vec _ => cases k <;> rfl
    | imm cb => cases k <;> try rfl
                · change (cb == 1#w.bits || cb == -1#w.bits) = false at hi
                  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hi
                  dsimp only; rw [h1, ite_eq_right Bool.false_ne_true, h2]; rfl
                · change (cb == 1#w.bits || cb == -1#w.bits) = false at hi
                  obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hi
                  dsimp only; rw [h1, ite_eq_right Bool.false_ne_true, h2]; rfl
  | imm ca => cases pb with
    | imm _ | vec _ => cases k <;> rfl
    | gpr _ => cases k <;> try rfl
               change (ca == 1#w.bits) = false at hi; dsimp only; rw [hi]; rfl

private theorem opBinIns_eq_default_of_miss (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint)
    (hd : opBinDispHit w k pa pb vh = false) (hi : opBinDecIncHit w k pa pb vh = false) :
    opBinIns w k pa pb rd vh = opBinIns w k pa pb rd .default := by
  cases vh with
  | default | adcx | adox | mulxFast | noFlags => rfl
  | disp off =>
    unfold opBinIns; extract_lets td1 tdi1 td2 tdi2
    have h0 : td1 = none := opBin_tryDisp_none w k pa pb rd off hd; rw [h0]
  | decInc =>
    unfold opBinIns; extract_lets td1 tdi1 td2 tdi2
    have h0 : tdi1 = none := opBin_tryDecInc_none w k pa pb rd hi; rw [h0]

private theorem wk_clob_rd [Host] {E : Int64 → MachineData → Prop} {z32 : Bool} {w : Width}
    {k : AluBinKind} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vh : VariantHint} {v : BitVec w.bits} {c' : List Directive} {cl' : FlagMask} {s : MachineData}
    (hw : _root_.Program.wp c' (OpBinPostAluZ [rd] z32 w k rd v cl' s) E s) :
    _root_.Program.wp c'
      (OpBinPostAluZ (opBinClobRegs w k pa pb rd vh) z32 w k rd v cl' s) E s :=
  Program.wp.mono hw fun _ h =>
    opBinPostAluZ_weaken (fun _ hr => by
      rcases List.mem_singleton.mp hr with rfl; dsimp only [opBinClobRegs]
      cases (opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh) <;>
        exact List.mem_cons_self) h
private theorem opBinIns_disp_of_eq (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (off : Int64)
    {res : List Instr × FlagMask} (htd : opBinTryDisp w k pa pb rd off = some res) :
    opBinIns w k pa pb rd (.disp off) = some res := by
  unfold opBinIns; extract_lets td _; change td = some res at htd; rw [htd]
private theorem opBinIns_decInc_of_eq (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64)
    {res : List Instr × FlagMask} (htdi : opBinTryDecInc w k pa pb rd = some res) :
    opBinIns w k pa pb rd .decInc = some res := by
  unfold opBinIns; extract_lets _ tdi; change tdi = some res at htdi; rw [htdi]

private theorem opBin_dispHit_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vh : VariantHint} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits}
    {s : MachineData} (hd : opBinDispHit w k pa pb vh = true)
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) clob s) E s := by
  cases vh with
  | default | adcx | adox | mulxFast | noFlags | decInc => cases hd
  | disp off =>
    delta opBinDispHit at hd; dsimp only at hd
    obtain ⟨hwf, hhit⟩ := Bool.and_eq_true_iff.mp hd
    cases pa with
    | vec _ => cases hhit
    | gpr rb =>
      cases pb with
      | gpr _ | vec _ => cases hhit
      | imm cb =>
        rcases hpb with rfl; cases k with
        | mul | and | or | xor => cases hhit
        | add =>
          change (off.toBitVec.setWidth w.bits == cb) = true at hhit
          rw [opBinIns_disp_of_eq w .add (.gpr rb) (.imm cb) rd off
            (by delta opBinTryDisp; dsimp only; rw [ite_eq_left hwf, ite_eq_left hhit])] at hc
          cases hc
          exact opBin_disp_spec z32 w .add rd rb off va cb s hwf
            (by rw [hpa.2, beq_iff_eq.mp hhit]; rfl) rfl rfl
        | sub =>
          change ((-off.toBitVec).setWidth w.bits == cb) = true at hhit
          rw [opBinIns_disp_of_eq w .sub (.gpr rb) (.imm cb) rd off
            (by delta opBinTryDisp; dsimp only; rw [ite_eq_left hwf, ite_eq_left hhit])] at hc
          cases hc
          have hn : off.toBitVec.setWidth w.bits = -cb := by
            rw [← beq_iff_eq.mp hhit, setWidth_neg_le (width_bits_le_64 w), BitVec.neg_neg]
          exact opBin_disp_spec z32 w .sub rd rb off va cb s hwf
            (by rw [hpa.2, hn, AluBinKind.eval, BitVec.sub_eq_add_neg]) rfl rfl
    | imm ca =>
      cases pb with
      | imm _ | vec _ => cases hhit
      | gpr rb =>
        rcases hpa with rfl; cases k with
        | sub | mul | and | or | xor => cases hhit
        | add =>
          change (off.toBitVec.setWidth w.bits == ca) = true at hhit
          rw [opBinIns_disp_of_eq w .add (.imm ca) (.gpr rb) rd off
            (by delta opBinTryDisp; dsimp only; rw [ite_eq_left hwf, ite_eq_left hhit])] at hc
          cases hc
          exact opBin_disp_spec z32 w .add rd rb off ca vb s hwf
            (by rw [hpb.2, beq_iff_eq.mp hhit, AluBinKind.eval, BitVec.add_comm]) rfl rfl

private theorem opBin_decIncHit_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vh : VariantHint} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits}
    {s : MachineData} (hi : opBinDecIncHit w k pa pb vh = true)
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) clob s) E s := by
  cases vh with
  | default | adcx | adox | mulxFast | noFlags | disp _ => cases hi
  | decInc =>
    delta opBinDecIncHit at hi; dsimp only at hi
    cases pa with
    | vec _ => cases hi
    | gpr ra =>
      cases pb with
      | gpr _ | vec _ => cases hi
      | imm cb =>
        rcases hpb with rfl; cases k with
        | mul | and | or | xor => cases hi
        | add =>
          change (cb == 1#w.bits || cb == -1#w.bits) = true at hi
          by_cases h1 : (cb == 1#w.bits) = true
          · rw [opBinIns_decInc_of_eq w .add (.gpr ra) (.imm cb) rd
              (by delta opBinTryDecInc; dsimp only; rw [ite_eq_left h1])] at hc; cases hc
            rcases beq_iff_eq.mp h1 with rfl
            exact opBin_incDec_z z32 w .add (Or.inl rfl) true ra rd va s hpa.2
          · have h2 : (cb == -1#w.bits) = true := ((Bool.or_eq_true _ _).mp hi).resolve_left h1
            rw [opBinIns_decInc_of_eq w .add (.gpr ra) (.imm cb) rd
              (by delta opBinTryDecInc; dsimp only; rw [ite_eq_right h1, ite_eq_left h2])] at hc
            cases hc; rcases beq_iff_eq.mp h2 with rfl
            have hz := opBin_incDec_z (E := E) z32 w .add (Or.inl rfl) false ra rd va s hpa.2
            dsimp only [Bool.false_eq_true, ↓reduceIte] at hz
            rw [AluBinKind.eval, ← BitVec.sub_eq_add_neg]; exact hz
        | sub =>
          change (cb == 1#w.bits || cb == -1#w.bits) = true at hi
          by_cases h1 : (cb == 1#w.bits) = true
          · rw [opBinIns_decInc_of_eq w .sub (.gpr ra) (.imm cb) rd
              (by delta opBinTryDecInc; dsimp only; rw [ite_eq_left h1])] at hc; cases hc
            rcases beq_iff_eq.mp h1 with rfl
            exact opBin_incDec_z z32 w .sub (Or.inr rfl) false ra rd va s hpa.2
          · have h2 : (cb == -1#w.bits) = true := ((Bool.or_eq_true _ _).mp hi).resolve_left h1
            rw [opBinIns_decInc_of_eq w .sub (.gpr ra) (.imm cb) rd
              (by delta opBinTryDecInc; dsimp only; rw [ite_eq_right h1, ite_eq_left h2])] at hc
            cases hc; rcases beq_iff_eq.mp h2 with rfl
            have hz := opBin_incDec_z (E := E) z32 w .sub (Or.inr rfl) true ra rd va s hpa.2
            dsimp only [↓reduceIte] at hz
            rw [AluBinKind.eval, BitVec.sub_eq_add_neg, BitVec.neg_neg]; exact hz
    | imm ca =>
      cases pb with
      | imm _ | vec _ => cases hi
      | gpr rb =>
        rcases hpa with rfl; cases k with
        | sub | mul | and | or | xor => cases hi
        | add =>
          change (ca == 1#w.bits) = true at hi
          rw [opBinIns_decInc_of_eq w .add (.imm ca) (.gpr rb) rd
            (by delta opBinTryDecInc; dsimp only; rw [ite_eq_left hi])] at hc; cases hc
          rcases beq_iff_eq.mp hi with rfl
          have hz := opBin_incDec_z (E := E) z32 w .add (Or.inl rfl) true rb rd vb s hpb.2
          dsimp only [↓reduceIte] at hz; rw [AluBinKind.eval, BitVec.add_comm]; exact hz

public theorem opBin_scr_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vh : VariantHint} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits}
    {s : MachineData} (_hz32 : z32 = true → w = .W32)
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (opBinClobRegs w k pa pb rd vh) z32 w k rd (k.eval va vb) clob s) E s := by
  by_cases hd : opBinDispHit w k pa pb vh = true
  · exact wk_clob_rd (opBin_dispHit_wp z32 w k hd hc hpa hpb)
  have hdf : opBinDispHit w k pa pb vh = false := Bool.eq_false_iff.mpr hd
  by_cases hi : opBinDecIncHit w k pa pb vh = true
  · exact wk_clob_rd (opBin_decIncHit_wp z32 w k hi hc hpa hpb)
  have hif : opBinDecIncHit w k pa pb vh = false := Bool.eq_false_iff.mpr hi
  rw [opBinIns_eq_default_of_miss w k pa pb rd vh hdf hif] at hc
  have hclob : opBinClobRegs w k pa pb rd vh = opBinCoreClobRegs w k pa pb rd := by
    dsimp only [opBinClobRegs]; rw [hdf, hif]; rfl
  rw [hclob]
  exact opBin_core_z z32 w k rd s hrd pa pb va vb hpa hpb hargs hc

private theorem opBin_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vh : VariantHint} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits}
    {s : MachineData} (hz32 : z32 = true → w = .W32)
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (rd :: x64Scratch) z32 w k rd (k.eval va vb) clob s) E s :=
  Program.wp.mono (opBin_scr_z z32 w k hz32 hc hrd hargs hpa hpb) fun _ h =>
    opBinPostAluZ_weaken (opBinClobRegs_subset_scratch w k pa pb rd vh) h

public theorem opBin_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (k : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd (k.eval va vb) clob s) E s :=
  Program.wp.mono (opBin_z false w k (fun h => nomatch h) hc hrd hargs hpa hpb) fun _ h =>
    ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

public theorem opBin_zero32_spec [Host] {E : Int64 → MachineData → Prop} (k : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 32} {s : MachineData}
    (hc : opBinIns .W32 k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) (hpb : x64Mach.PArgHolds s (.bits 32) pb vb) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd (k.eval va vb) clob s) E s :=
  Program.wp.mono (opBin_z true .W32 k (fun _ => rfl) hc hrd hargs hpa hpb) fun _ h =>
    ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, fun _ _ => h.1.2.2.2 rfl rfl⟩
private theorem width_bits_cases (w : Width) :
    w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
  cases w with
  | W8 => exact Or.inl rfl
  | W16 => exact Or.inr (Or.inl rfl)
  | W32 => exact Or.inr (Or.inr (Or.inl rfl))
  | W64 => exact Or.inr (Or.inr (Or.inr rfl))

public theorem opBin_aluZero_spec [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (k : AluBinKind) (hk : k ≠ .mul) (eqNe : Bool) (heq : eqNe = (k == .add || k == .sub))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hcl : clob ≠ maskNone) (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (fun s' => OpPost1 (.bits w.bits) rd (k.eval va vb) clob s s' ∧
        (w = .W32 → x64Mach.getGpr s' rd = (k.eval va vb).setWidth 64) ∧
        FlagCmpOk x64Mach x64Gpr s' (k.eval va vb) 0#w.bits eqNe) E s := by
  have hwn := width_bits_cases w
  refine Program.wp.mono
    (opBin_z (decide (w = .W32)) w k (fun h => of_decide_eq_true h) hc hrd hargs hpa hpb)
    fun _ h => ?_
  refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, fun hw => by subst hw; exact h.1.2.2.2 rfl rfl, ?_⟩
  have hf := h.2 hcl; subst heq
  cases k with
  | mul => exact absurd rfl hk
  | add | sub => exact x64FlagCmpOk_of_zf hf
  | and | or | xor => obtain ⟨_, hst⟩ := hf; exact x64FlagCmpOk_of_testFlags hwn hst

/-! ## 4. Scratch-Constant-Aware (`Scr`) Memory & Core `opScr` Proofs -/

public theorem scrOk_mono {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    (h : ScrOk x64Mach x64Scratch scr s)
    (heq : ∀ r ∈ x64Scratch, s'.regs.get64 r = s.regs.get64 r) :
    ScrOk x64Mach x64Scratch scr s' :=
  fun p hp => ⟨(h p hp).1, (heq p.1 (h p hp).1).trans (h p hp).2⟩
private theorem not_mem_of_contains_reg64_false {xs : List Reg64} {r : Reg64}
    (hc : xs.contains r = false) : r ∉ xs := by
  induction xs with
  | nil => intro hm; cases hm
  | cons x xs ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff] at hc
    intro hm; rcases List.mem_cons.mp hm with rfl | hxs
    · exact Bool.false_ne_true (((beq_reg64_iff r r).2 rfl).symm.trans hc.1).symm
    · exact ih hc.2 hxs

public theorem scrOk_kill {scr : List (Reg64 × BitVec 64)} {killed : List Reg64}
    {s s' : MachineData} (h : ScrOk x64Mach x64Scratch scr s)
    (heq : ∀ r ∈ x64Scratch, r ∉ killed → s'.regs.get64 r = s.regs.get64 r) :
    ScrOk x64Mach x64Scratch (x64ScrKill killed scr) s' := by
  rintro ⟨r, v⟩ hp
  delta x64ScrKill at hp; simp only [List.mem_filter, Bool.not_eq_true'] at hp
  have hnot := not_mem_of_contains_reg64_false hp.2
  exact ⟨(h (r, v) hp.1).1, (heq r (h (r, v) hp.1).1 hnot).trans (h (r, v) hp.1).2⟩

private theorem scrOk_put {scr : List (Reg64 × BitVec 64)} {rx : Reg64} {c : BitVec 64}
    {s s' : MachineData} (h : ScrOk x64Mach x64Scratch scr s) (hrx : rx ∈ x64Scratch)
    (hval : s'.regs.get64 rx = c)
    (hother : ∀ r ∈ x64Scratch, r ≠ rx → s'.regs.get64 r = s.regs.get64 r) :
    ScrOk x64Mach x64Scratch (x64ScrPut rx c scr) s' := by
  rintro ⟨r, v⟩ hp
  delta x64ScrPut at hp
  rcases List.mem_cons.mp hp with hp0 | hp
  · cases hp0; exact ⟨hrx, hval⟩
  · have hp' := List.mem_of_mem_take hp; simp only [List.mem_filter] at hp'
    have hne : r ≠ rx := fun he => by
      have hb : (r != rx) = false := by dsimp only [bne]; rw [(beq_reg64_iff r rx).2 he]; rfl
      exact Bool.false_ne_true (hb.symm.trans hp'.2)
    exact ⟨(h (r, v) hp'.1).1, (hother r (h (r, v) hp'.1).1 hne).trans (h (r, v) hp'.1).2⟩

public theorem x64ScrFind?_spec {c : BitVec 64} {scr : List (Reg64 × BitVec 64)} {r : Reg64}
    (h : x64ScrFind? c scr = some r) : (r, c) ∈ scr := by
  delta x64ScrFind? at h
  obtain ⟨⟨r', v'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := List.mem_of_find?_eq_some hfind
  have hs := List.find?_some hfind; dsimp only at hs
  have hv := beq_iff_eq.mp hs; subst hv; exact hmem

public theorem wp_x64MovImmScr [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {c : BitVec 64} {mv : List Instr} {rx : Reg64}
    {scr' : List (Reg64 × BitVec 64)} {s : MachineData}
    (h : x64MovImmScr scr c = (mv, rx, scr')) (hscr : ScrOk x64Mach x64Scratch scr s) :
    rx ∈ x64Scratch ∧
    _root_.Program.wp (emitClean mv) (fun s1 =>
      s1.regs.get64 rx = c ∧ ScrOk x64Mach x64Scratch scr' s1 ∧
      X64RegFrame s s1 [rx] ∧ s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
  unfold x64MovImmScr at h
  cases hf : x64ScrFind? c scr with
  | some r =>
    rw [hf] at h; cases h
    obtain ⟨hrsc, hrval⟩ := hscr _ (x64ScrFind?_spec hf)
    exact ⟨hrsc, _root_.Program.wp_nil ⟨hrval, scrOk_put hscr hrsc hrval fun _ _ _ => rfl,
      X64RegFrame.refl _ _, rfl, rfl, rfl⟩⟩
  | none =>
    rw [hf] at h; dsimp only at h; cases h
    have hpk : x64ScrPick scr ∈ x64Scratch := by
      cases scr with
      | nil => exact mem_x64Scratch_r10
      | cons hd _ =>
        rcases hd with ⟨r, _⟩; delta x64ScrPick; dsimp only
        cases (r == .r10)
        · exact mem_x64Scratch_r10
        · exact mem_x64Scratch_r11
    refine ⟨hpk, ?_⟩
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s _ c)) fun _ h1 => ?_
    subst h1
    exact ⟨Reg64s.get64_set64_same .., scrOk_put hscr hpk (Reg64s.get64_set64_same ..)
        (fun r _ hne => Reg64s.get64_set64_of_ne _ _ r _ hne.symm),
      X64RegFrame.of_set64 _ _ _ _, rfl, rfl, rfl⟩

public theorem wp_movR11Scr [Host] {E : Int64 → MachineData → Prop}
    {scr0 : List (Reg64 × BitVec 64)} {c : BitVec 64} {s : MachineData}
    (hscr : ScrOk x64Mach x64Scratch scr0 s) :
    let mv := if scr0.any (fun p => p.1 == .r11 && p.2 == c) then [] else [moviI .r11 c]
    let scr1 := if scr0.any (fun p => p.1 == .r11 && p.2 == c) then scr0 else x64ScrPut .r11 c scr0
    _root_.Program.wp (emitClean mv) (fun s1 =>
      s1.regs.get64 .r11 = c ∧ ScrOk x64Mach x64Scratch scr1 s1 ∧
      X64RegFrame s s1 [.r11] ∧ s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧
        s1.status = s.status) E s := by
  intro mv scr1
  by_cases hany : scr0.any (fun p => p.1 == .r11 && p.2 == c) = true
  · simp only [mv, scr1, hany, ↓reduceIte, emitClean_nil]
    obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp hany
    obtain ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hcond
    have hr11 : s.regs.get64 .r11 = c := by
      have hpv : x64Mach.getGpr s p.1 = p.2 := (hscr p hp).2
      dsimp only [x64Mach, Machine.getGpr] at hpv
      rw [← (beq_reg64_iff p.1 .r11).1 hp1, hpv, beq_iff_eq.mp hp2]
    exact _root_.Program.wp_nil ⟨hr11, hscr, X64RegFrame.refl _ _, rfl, rfl, rfl⟩
  · simp only [mv, scr1, hany, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s .r11 c)) fun _ h1 => ?_
    subst h1
    exact ⟨Reg64s.get64_set64_same s.regs .r11 c,
      scrOk_put hscr mem_x64Scratch_r11 (Reg64s.get64_set64_same s.regs .r11 c)
        (fun r _ hne => Reg64s.get64_set64_of_ne s.regs .r11 r c hne.symm),
      X64RegFrame.of_set64 _ .r11 _ _, rfl, rfl, rfl⟩

public theorem wp_addrToExpr_scr [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (a : AddrArg Reg64) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) :
    _root_.Program.wp (addrToExpr a).1 (fun s' =>
      ((addrToExprIns a).1.isEmpty = true → s'.regs.get64 .r10 = s.regs.get64 .r10) ∧
      s'.regs.get64 .r11 = s.regs.get64 .r11 ∧
      (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      (∀ (regs' : Reg64s),
        (∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
          regs'.get64 r = s'.regs.get64 r) →
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
            a.eval (s.regs.get64)) ∧
      x64Mach.UpdFlags x64CondReads s s' (addrToExpr a).2.2) E s := by
  have hbase := wp_addrToExpr (E := E) s s a ha fun _ _ => rfl
  cases hem : (addrToExprIns a).1.isEmpty with
  | false =>
    refine Program.wp.mono hbase fun s' h =>
      ⟨(fun hc => nomatch hc), h.1, h.2.1, h.2.2.1, h.2.2.2.1, (fun regs' hregs _ p => by
        rw [ite_eq_right Bool.false_ne_true] at hregs
        exact h.2.2.2.2.1 regs' hregs p), h.2.2.2.2.2⟩
  | true =>
    cases a with
    | imm _ => cases hem
    | baseDisp r off =>
      dsimp only [addrToExprIns] at hem
      by_cases h0 : (off == 0) = true
      · have hoff := beq_iff_eq.mp h0; subst hoff
        simp only [addrToExpr, addrToExprIns, h0, ↓reduceIte, emitClean_nil]
        refine _root_.Program.wp_nil ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl,
          fun regs' hregs _ p => by
            rw [atReg_interp, hregs r List.mem_cons_self]; dsimp only [AddrArg.eval]
            rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.add_zero],
          updFlags_of_status_eq rfl _⟩
      · rw [ite_eq_right h0] at hem
        by_cases hfit : fitsImm32 off.toBitVec = true
        · simp only [addrToExpr, addrToExprIns, h0, Bool.false_eq_true, ↓reduceIte, hfit,
            emitClean_nil]
          refine _root_.Program.wp_nil ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl,
            fun regs' hregs _ p => by
              rw [AddrExpr.interp_base_disp, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq,
                hregs r List.mem_cons_self]; rfl,
            updFlags_of_status_eq rfl _⟩
        · rw [ite_eq_right hfit] at hem; cases hem
    | baseIdxDisp rb ri sc off =>
      dsimp only [addrToExprIns] at hem
      by_cases hfit : fitsImm32 off.toBitVec = true
      · simp only [addrToExpr, addrToExprIns, hfit, ↓reduceIte, emitClean_nil]
        refine _root_.Program.wp_nil ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl,
          fun regs' hregs _ p => by
            rw [atSIB_interp, hregs rb List.mem_cons_self,
              hregs ri (List.mem_cons_of_mem _ List.mem_cons_self)]; rfl,
          updFlags_of_status_eq rfl _⟩
      · rw [ite_eq_right hfit] at hem; cases hem

private theorem setWidth_32_64_of_le {k : Nat} (hk : k ≤ 32) (x : BitVec k) :
    (x.zeroExtend 32).zeroExtend 64 = x.setWidth 64 := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
  by_cases hjk : j < k
  · simp only [Nat.lt_of_lt_of_le hjk hk, decide_true, Bool.true_and]
  · simp only [BitVec.getLsbD_of_ge x j (Nat.le_of_not_lt hjk), Bool.and_false]
private def loadBitsInstr (w : Width) (rd : Reg64) (addr : AddrExpr) : Instr :=
  match w with
  | .W8 => x64InsI .W32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W8))
  | .W16 => x64InsI .W32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W16))
  | .W32 => x64InsI .W32 (.mov (.reg (d rd)) (.mem addr))
  | .W64 => x64InsI .W64 (.mov (.reg (q rd)) (.mem addr))

private theorem load_All_of_loadInt_6 (s : MachineData) (addr : BitVec 64) (w : Width)
    {i : Int} (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (ret : w.type → MachineData → Effects) (post : MachineState → Prop) :
    (s.load addr w ret).All post ↔ (ret (.ofInt w.bits i) s).All post := by
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at h; cases h
  | some bs =>
    rw [hb, Option.map_some, Option.some.injEq] at h
    subst h
    simp [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes,
      Kraken.Effects.All_require_read_access, hb]

private theorem store_All_of_loadInt_6 (s : MachineData) (addr : BitVec 64) {w : Width}
    (v : w.type) {i : Int} (h : Mem.loadInt s.dmem addr w.bytes = some i)
    (ret : MachineData → Effects) (post : MachineState → Prop) :
    (s.store addr v ret).All post ↔
      (ret { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All post := by
  unfold Mem.loadInt at h
  cases hb : Mem.loadBytes s.dmem addr w.bytes with
  | none => rw [hb] at h; cases h
  | some bs =>
    simp [MachineData.store, MachineData.storeBytes, Kraken.Effects.storeBytes,
      Kraken.Effects.All_require_write_access, Int.toBytes_length, hb, Mem.storeInt]

private theorem wp_load_bits_tail [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (rd : Reg64) (addr : AddrExpr) (addrVal : BitVec 64) (v : BitVec w.bits)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some v) :
    _root_.Program.wp [.instr (loadBitsInstr w rd addr)] (fun s' =>
      AbiGprHolds (s'.regs.get64 rd) (.bits w.bits) v ∧
      (∀ r, r ≠ rd → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ s'.status = s.status) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  cases w <;> (
    refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [loadBitsInstr, t_step_simp, haddr]
    rw [load_All_of_loadInt_6 (h := hi)]
    simp only [t_step_simp]
    refine Or.inl ⟨trivial, ⟨⟨by decide, ?_⟩,
      fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, trivial, trivial, trivial⟩⟩)
  · rw [Reg64s.get64_set64_same]; exact setWidth_32_64_of_le (by decide) _
  · rw [Reg64s.get64_set64_same]; exact setWidth_32_64_of_le (by decide) _
  · rw [Reg64s.get64_set64_same]
  · rw [Reg64s.get64_set64_same, BitVec.setWidth_eq]

private theorem scrOk_addrToExpr {scr : List (Reg64 × BitVec 64)} {a : AddrArg Reg64}
    {s s1 : MachineData} (hscr : ScrOk x64Mach x64Scratch scr s)
    (hr10 : (addrToExprIns a).1.isEmpty = true → s1.regs.get64 .r10 = s.regs.get64 .r10)
    (hr11 : s1.regs.get64 .r11 = s.regs.get64 .r11) :
    ScrOk x64Mach x64Scratch
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s1 := by
  by_cases hem : (addrToExprIns a).1.isEmpty = true
  · rw [ite_eq_left hem]
    refine scrOk_mono hscr fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hr10 hem
    · rcases List.mem_singleton.mp hr' with rfl; exact hr11
  · rw [ite_eq_right hem]
    refine scrOk_kill hscr fun r hr hnot => ?_
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact absurd List.mem_cons_self hnot
    · rcases List.mem_singleton.mp hr' with rfl; exact hr11
private theorem r11_ite_triple (b : Bool) (scr0 : List (Reg64 × BitVec 64)) (c : BitVec 64) :
    (if b then ([], Reg64.r11, scr0) else ([moviI .r11 c], Reg64.r11, x64ScrPut .r11 c scr0)).1 =
      (if b then [] else [moviI .r11 c]) ∧
    (if b then ([], Reg64.r11, scr0) else ([moviI .r11 c], Reg64.r11, x64ScrPut .r11 c scr0)).2.1 =
      Reg64.r11 ∧
    (if b then ([], Reg64.r11, scr0) else ([moviI .r11 c], Reg64.r11, x64ScrPut .r11 c scr0)).2.2 =
      (if b then scr0 else x64ScrPut .r11 c scr0) := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

private theorem loadScr_finish [Host] {E : Int64 → MachineData → Prop}
    {scr : List (Reg64 × BitVec 64)} {t : Ty} {rd : Reg64} {a : AddrArg Reg64}
    {d_last : Directive} {v : Val t} {s : MachineData}
    (hrd : rd ∉ x64Scratch) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (htail : ∀ s1 : MachineData,
      (∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 s1.regs p).zeroExtend 64 =
          a.eval s.regs.get64) →
      s1.dmem = s.dmem →
      _root_.Program.wp [d_last] (fun s2 =>
        AbiGprHolds (s2.regs.get64 rd) t v ∧
        (∀ r, r ≠ rd → s2.regs.get64 r = s1.regs.get64 r) ∧
        s2.dmem = s1.dmem ∧ s2.zmms = s1.zmms ∧ s2.status = s1.status) E s1) :
    _root_.Program.wp ((addrToExpr a).1 ++ [d_last]) (fun s' =>
      ((if x64Gpr.zeroExtLoad then AbiGprHolds (x64Mach.getGpr s' rd) t v
        else GprHolds (x64Mach.getGpr s' rd) t v) ∧
       (x64Gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
         x64Mach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
       x64Mach.mem s' = x64Mach.mem s ∧
       ScrOk x64Mach x64Scratch
         (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s') ∧
      x64Mach.Frame x64Gpr.condReads s s' (rd :: x64Scratch) [] (addrToExpr a).2.2) E s := by
  have hrd_sc := ne_of_not_mem_x64Scratch hrd
  refine Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
  refine Program.wp.mono (htail s1 (fun {_} p => h1.2.2.2.2.2.1 s1.regs (fun _ _ => rfl) p)
    h1.2.2.2.1) fun s2 h2 => ?_
  have hscr2 := scrOk_addrToExpr (a := a) hscr
    (fun hem => (h2.2.1 .r10 hrd_sc.1.symm).trans (h1.1 hem))
    ((h2.2.1 .r11 hrd_sc.2.symm).trans h1.2.1)
  refine ⟨⟨h2.1, fun _ ht => by subst ht; exact h2.1.2, h2.2.2.1.trans h1.2.2.2.1, hscr2⟩,
    x64_frame_of_eq (fun r hr => by
      have hne := not_mem_rd_x64Scratch hr
      rw [h2.2.1 r hne.1, h1.2.2.1 r hne.2.1])
      (h2.2.2.2.1.trans h1.2.2.2.2.1) (fun cc hd => by
        dsimp only [x64Mach, Machine.evalCond]; rw [h2.2.2.2.2]; exact h1.2.2.2.2.2.2 cc hd)⟩
private theorem x64LoadIns_bits_eq (w : Width) (rd : Reg64) (a : AddrArg Reg64)
    (hva : x64AddrValid a = true) :
    x64LoadIns (.bits w.bits) rd a =
      some ((addrToExprIns a).1 ++ [loadBitsInstr w rd (addrToExprIns a).2.1],
        (addrToExprIns a).2.2) := by
  cases w <;> (delta x64LoadIns; rw [hva]; rfl)

public theorem x64Gpr_loadScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {t : Ty} {rd : Reg64} {a : AddrArg Reg64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg64 × BitVec 64)}
    {v : Val t} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64LoadScr scr t rd a = some (c, clob, scrOut))
    (hrd : rd ∉ x64Scratch) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal (x64Mach.mem s) t (a.eval (x64Mach.getGpr s)) = some v) :
    x64Mach.FallsTo x64Gpr.condReads h k c (rd :: x64Scratch) [] clob s
      (fun s' =>
        (if x64Gpr.zeroExtLoad then AbiGprHolds (x64Mach.getGpr s' rd) t v
         else GprHolds (x64Mach.getGpr s' rd) t v) ∧
        (x64Gpr.zeroUpper32Load = true → ∀ (ht : t = .bits 32),
          x64Mach.getGpr s' rd = (ht ▸ v).setWidth 64) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s') post := by
  delta x64LoadScr at hc0
  obtain ⟨⟨ci, clob'⟩, hl, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  cases hva : x64AddrValid a
  · delta x64LoadIns at hl; rw [hva] at hl; cases hl
  cases t with
  | float _ | pair _ _ => delta x64LoadIns at hl; rw [hva] at hl; cases hl
  | bool =>
    delta x64LoadIns at hl; rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hl
    cases hl; simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine x64_fallsTo_of_wp fun {_} _ => loadScr_finish hrd ha hscr fun s1 haddr hm1 => ?_
    have hlv1 : loadVal s1.dmem .bool (a.eval s.regs.get64) = some v := by rw [hm1]; exact hlv
    obtain ⟨i, hi, h01, rfl⟩ := loadVal_bool_spec hlv1
    dsimp only [addrToExpr] at haddr
    refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp, haddr]
    rw [load_All_of_loadInt_6 (w := .W8) (h := hi)]
    simp only [t_step_simp]
    refine Or.inl ⟨trivial, ⟨?_, fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm,
      trivial, trivial, trivial⟩⟩
    dsimp only [AbiGprHolds]
    rw [Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth]
    rcases h01 with rfl | rfl <;> rfl
  | bits n =>
    have hcases : (∃ w : Width, w.bits = n) ∨ (n ≠ 8 ∧ n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64) := by
      by_cases h8 : n = 8; · exact Or.inl ⟨.W8, h8.symm⟩
      by_cases h16 : n = 16; · exact Or.inl ⟨.W16, h16.symm⟩
      by_cases h32 : n = 32; · exact Or.inl ⟨.W32, h32.symm⟩
      by_cases h64 : n = 64; · exact Or.inl ⟨.W64, h64.symm⟩
      exact Or.inr ⟨h8, h16, h32, h64⟩
    rcases hcases with ⟨w, hw⟩ | ⟨h8, h16, h32, h64⟩
    · subst hw; rw [x64LoadIns_bits_eq w rd a hva] at hl; cases hl
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      exact x64_fallsTo_of_wp fun {_} _ => loadScr_finish hrd ha hscr fun s1 haddr hm1 =>
        wp_load_bits_tail w s1 rd _ (a.eval s.regs.get64) v haddr (hm1 ▸ hlv)
    · delta x64LoadIns at hl; rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hl
      delta x64LoadIns.match_1 x64LoadIns._sparseCasesOn_1 at hl; dsimp only at hl
      rw [dite_eq_right h8, dite_eq_right h16, dite_eq_right h32, dite_eq_right h64] at hl
      cases hl

private theorem wp_store_mem_reg [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (rx : Reg64) (v : BitVec w.bits)
    {iload : Int}
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hload : s.dmem.loadInt addrVal w.bytes = some iload)
    (hrx : (s.regs.get64 rx).setWidth w.bits = v) :
    _root_.Program.wp [.instr (x64InsI w (.mov (.mem addr) (.reg (regW w rx))))]
      (· = { s with dmem := Mem.storeInt s.dmem addrVal w.bytes v.toInt }) E s := by
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> (
    simp only [t_step_simp, haddr, hrx]
    rw [store_All_of_loadInt_6 (h := hload)]
    exact Or.inl ⟨rfl, rfl⟩)

private theorem wp_store_mem_imm [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (c0 : BitVec w.bits) {iload : Int}
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hload : s.dmem.loadInt addrVal w.bytes = some iload) :
    _root_.Program.wp [.instr (x64InsI w (.mov (.mem addr) (immBitsOp w c0)))]
      (· = { s with dmem := Mem.storeInt s.dmem addrVal w.bytes c0.toInt }) E s := by
  have htr : (c0.signExtend 64).truncate w.bits = c0 :=
    truncate_signExtend_64 (width_bits_le_64 w) c0
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> (
    simp only [immBitsOp, t_step_simp, Int64.toBitVec_ofBitVec, htr, haddr]
    rw [store_All_of_loadInt_6 (h := hload)]
    exact Or.inl ⟨rfl, rfl⟩)

private theorem wp_storeScr_bits_simple [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (a : AddrArg Reg64) (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (v : BitVec w.bits)
    (scr : List (Reg64 × BitVec 64)) (s : MachineData) (iload : Int)
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s) (hpa : x64Mach.PArgHolds s (.bits w.bits) pa v)
    (hload : s.dmem.loadInt (a.eval s.regs.get64) w.bytes = some iload)
    (hnot64imm : ∀ c0, w = .W64 → pa = .imm c0 → fitsImm32 (c0.setWidth 64) = true)
    (ci : List Instr) (clob : FlagMask)
    (hsi : (match pa with
      | .gpr r => some ((addrToExprIns a).1 ++ [x64InsI w (.mov (.mem (addrToExprIns a).2.1) (.reg
        (regW w r)))], (addrToExprIns a).2.2)
      | .imm c =>
        if w != .W64 || fitsImm32 (c.setWidth 64) then
          some ((addrToExprIns a).1 ++ [x64InsI w (.mov (.mem (addrToExprIns a).2.1)
            (immBitsOp w c))], (addrToExprIns a).2.2)
        else
          some ((addrToExprIns a).1 ++ [moviI .r11 (c.setWidth 64),
            x64InsI .W64 (.mov (.mem (addrToExprIns a).2.1) (.reg (q .r11)))],
            (addrToExprIns a).2.2)
      | .vec _ => none) = some (ci, clob)) :
    let scr1 := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
    _root_.Program.wp (emitClean ci) (fun s' =>
      s'.dmem = Mem.storeInt s.dmem (a.eval s.regs.get64) w.bytes v.toInt ∧
      ScrOk x64Mach x64Scratch scr1 s' ∧
      x64Mach.Frame x64CondReads s s' x64Scratch [] clob) E s := by
  intro scr1
  cases pa with
  | vec _ => cases hsi
  | gpr rx =>
    cases hsi; simp only [emitClean_append, emitClean_cons, emitClean_nil]
    have hrx := ne_of_not_mem_x64Scratch (hregs rx (List.mem_append_left _ List.mem_cons_self))
    refine Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
    have hs1x : (s1.regs.get64 rx).setWidth w.bits = v := by
      rw [h1.2.2.1 rx hrx.1]; exact (GprHolds.bits_iff w _ _).1 hpa
    refine Program.wp.mono (wp_store_mem_reg w s1 (addrToExprIns a).2.1 (a.eval s.regs.get64) rx v
      (fun {_} p => h1.2.2.2.2.2.1 s1.regs (fun _ _ => rfl) p) (h1.2.2.2.1.symm ▸ hload) hs1x)
      fun _ h2 => ?_; subst h2
    exact ⟨by rw [h1.2.2.2.1], scrOk_addrToExpr hscr h1.1 h1.2.1,
      x64_frame_of_eq (fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
        h1.2.2.2.2.1 h1.2.2.2.2.2.2⟩
  | imm c0 =>
    rcases hpa with rfl
    have hfit : (w != .W64 || fitsImm32 (c0.setWidth 64)) = true := by
      cases w with
      | W8 | W16 | W32 => rfl
      | W64 =>
        rw [Bool.or_eq_true]; exact Or.inr (by
          have h := hnot64imm c0 rfl rfl; rw [BitVec.setWidth_eq] at h; exact h)
    dsimp only at hsi; rw [ite_eq_left hfit] at hsi; cases hsi
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
    refine Program.wp.mono (wp_store_mem_imm w s1 (addrToExprIns a).2.1 (a.eval s.regs.get64) c0
      (fun {_} p => h1.2.2.2.2.2.1 s1.regs (fun _ _ => rfl) p) (h1.2.2.2.1.symm ▸ hload))
      fun _ h2 => ?_; subst h2
    exact ⟨by rw [h1.2.2.2.1], scrOk_addrToExpr hscr h1.1 h1.2.1,
      x64_frame_of_eq (fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
        h1.2.2.2.2.1 h1.2.2.2.2.2.2⟩
private theorem scrOk_kill_r11_r10_empty {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
    (h : ScrOk x64Mach x64Scratch scr s) :
    ScrOk x64Mach x64Scratch (x64ScrKill [.r11] (x64ScrKill [.r10] scr)) s' := by
  rintro ⟨r, v⟩ hp
  delta x64ScrKill at hp; simp only [List.mem_filter, Bool.not_eq_true'] at hp
  have h11 := not_mem_of_contains_reg64_false hp.2
  have h10 := not_mem_of_contains_reg64_false hp.1.2
  rcases List.mem_cons.mp (h (r, v) hp.1.1).1 with rfl | hr'
  · exact absurd List.mem_cons_self h10
  · rcases List.mem_singleton.mp hr' with rfl; exact absurd List.mem_cons_self h11

private theorem storeScr_bool_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {pa : PArg Reg64 RegMm CondCode .bool}
    {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {v : Bool} {s : MachineData} {post : MachineState → Prop}
    {iload : Int} (hva : x64AddrValid a = true)
    (hc0 : x64StoreScr scr .bool pa a = some (c, clob, scrOut))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ x64Scratch)
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s .bool pa v)
    (hload : s.dmem.loadInt (a.eval s.regs.get64) 1 = some iload) :
    x64Mach.FallsTo x64Gpr.condReads h k c x64Scratch [] clob s
      (fun s' => x64Mach.mem s' = storeMem (x64Mach.mem s) .bool (a.eval (x64Mach.getGpr s)) v ∧
        ScrOk x64Mach x64Scratch scrOut s') post := by
  rw [storeMem_bool_eq]
  delta x64StoreScr at hc0; rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc0
  cases pa with
  | vec _ =>
    obtain ⟨_, hsi, _⟩ := Option.map_eq_some_iff.mp hc0
    delta x64StoreIns at hsi; dsimp only at hsi; rw [hva] at hsi; cases hsi
  | gpr rx =>
    obtain ⟨⟨ci, cl'⟩, hsi, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
    delta x64StoreIns at hsi; dsimp only at hsi; rw [hva] at hsi; cases hsi
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    have hrx := ne_of_not_mem_x64Scratch (hregs rx (List.mem_append_left _ List.mem_cons_self))
    refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
    have hs1x : (s1.regs.get64 rx).setWidth 8 = BitVec.ofNat 8 v.toNat := by
      rw [h1.2.2.1 rx hrx.1]; exact hpa
    refine Program.wp.mono (wp_store_mem_reg .W8 s1 (addrToExprIns a).2.1 (a.eval s.regs.get64) rx
      (BitVec.ofNat 8 v.toNat) (fun {_} p => h1.2.2.2.2.2.1 s1.regs (fun _ _ => rfl) p)
      (h1.2.2.2.1.symm ▸ hload) hs1x) fun _ h2 => ?_; subst h2
    exact ⟨⟨by rw [h1.2.2.2.1], scrOk_addrToExpr hscr h1.1 h1.2.1⟩,
      x64_frame_of_eq (fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
        h1.2.2.2.2.1 h1.2.2.2.2.2.2⟩
  | imm b0 =>
    obtain ⟨⟨ci, cl'⟩, hsi, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
    rcases hpa with rfl
    delta x64StoreIns at hsi; dsimp only at hsi; rw [hva] at hsi; cases hsi
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
    have haddr1 := h1.2.2.2.2.2.1; dsimp only [addrToExpr] at haddr1
    refine _root_.Program.wp_singleton fun _ _ => ?_
    have htrunc : (Int64.ofNat b0.toNat).toBitVec.truncate 8 = BitVec.ofNat 8 b0.toNat := by
      cases b0 <;> rfl
    simp only [t_step_simp, ConstExpr.interp!, haddr1 s1.regs (fun _ _ => rfl), htrunc]
    rw [store_All_of_loadInt_6 (w := .W8) (h := h1.2.2.2.1.symm ▸ hload)]
    exact Or.inl ⟨rfl, ⟨by rw [h1.2.2.2.1], scrOk_addrToExpr hscr h1.1 h1.2.1⟩,
      x64_frame_of_eq (fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1)
        h1.2.2.2.2.1 h1.2.2.2.2.2.2⟩
  | flag cc =>
    cases hc0; simp only [emitClean_cons, emitClean_append, emitClean_nil]
    have hcc : cc.interp s.status = v := hpa
    refine x64_fallsTo_of_wp fun {_} _ =>
      Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s cc .r11)) fun _ h1 => ?_; subst h1
    let regs1 := s.regs.set64 .r11 ((s.regs.get64 .r11).replaceLow
      (BitVec.ofNat 8 (cc.interp s.status).toNat))
    have hr1a : ∀ r ∈ a.regs, regs1.get64 r = s.regs.get64 r := fun r hr =>
      Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch (ha r hr)).2.symm
    have ha_eval : a.eval regs1.get64 = a.eval s.regs.get64 := by
      cases a with
      | imm _ => rfl
      | baseDisp r _ => dsimp only [AddrArg.eval]; rw [hr1a r List.mem_cons_self]
      | baseIdxDisp b i _ _ =>
        dsimp only [AddrArg.eval]
        rw [hr1a b List.mem_cons_self, hr1a i (List.mem_cons_of_mem _ List.mem_cons_self)]
    have h10_1 : regs1.get64 .r10 = s.regs.get64 .r10 :=
      Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide)
    refine Program.wp.append (wp_addrToExpr_scr _ a ha) fun s2 h2 => ?_
    have hs2_11 : (s2.regs.get64 .r11).setWidth 8 = BitVec.ofNat 8 v.toNat := by
      rw [h2.2.1, Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hcc]
    refine Program.wp.mono (wp_store_mem_reg .W8 s2 (addrToExprIns a).2.1 (a.eval s.regs.get64) .r11
      (BitVec.ofNat 8 v.toNat) (fun {_} p => (h2.2.2.2.2.2.1 s2.regs (fun _ _ => rfl) p).trans
        ha_eval) (h2.2.2.2.1.symm ▸ hload) hs2_11) fun _ h3 => ?_; subst h3
    refine ⟨⟨by rw [h2.2.2.2.1], ?_⟩, x64_frame_of_eq (fun r hr => by
      have hne := ne_of_not_mem_x64Scratch hr
      rw [h2.2.2.1 r hne.1, Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm])
      h2.2.2.2.2.1 h2.2.2.2.2.2.2⟩
    by_cases hem : (addrToExprIns a).1.isEmpty = true
    · rw [ite_eq_left hem]
      refine scrOk_kill hscr fun r hr hne11 => ?_
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [h2.1 hem, h10_1]
      · rcases List.mem_singleton.mp hr' with rfl; exact absurd List.mem_cons_self hne11
    · rw [ite_eq_right hem]; exact scrOk_kill_r11_r10_empty hscr

private theorem wp_movImmAfterAddr [Host] {E : Int64 → MachineData → Prop}
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (c0 : BitVec 64) (s1 : MachineData)
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hscr1 : ScrOk x64Mach x64Scratch
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s1) :
    let scr1 := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
    let t := if (addrToExprIns a).1.isEmpty then x64MovImmScr scr1 c0
      else if scr1.any (fun p => p.1 == .r11 && p.2 == c0) then ([], .r11, scr1)
      else ([moviI .r11 c0], .r11, x64ScrPut .r11 c0 scr1)
    t.2.1 ∈ x64Scratch ∧
    _root_.Program.wp (emitClean t.1) (fun s2 =>
      s2.regs.get64 t.2.1 = c0 ∧ ScrOk x64Mach x64Scratch t.2.2 s2 ∧
      X64RegFrame s1 s2 [t.2.1] ∧ s2.dmem = s1.dmem ∧ s2.zmms = s1.zmms ∧ s2.status = s1.status ∧
      ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
        s2.regs.get64 r = s1.regs.get64 r) E s1 := by
  intro scr1 t; dsimp only [t, scr1] at hscr1 ⊢
  by_cases hem : (addrToExprIns a).1.isEmpty = true
  · simp only [hem, ↓reduceIte] at hscr1 ⊢
    cases hmv : x64MovImmScr scr c0 with
    | mk mv pair => cases pair with | mk rx scr2 =>
      obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr1
      refine ⟨hrx_sc, Program.wp.mono hmv_wp fun s2 h2 =>
        ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2, fun r hr =>
          h2.2.2.1 r (fun hm => ha r hr ((List.mem_singleton.mp hm) ▸ hrx_sc))⟩⟩
  · simp only [hem, Bool.false_eq_true, ↓reduceIte] at hscr1 ⊢
    have hmv11 := wp_movR11Scr (E := E) (c := c0) hscr1
    dsimp only at hmv11
    obtain ⟨ht1, ht2, ht3⟩ := r11_ite_triple
      ((x64ScrKill [.r10] scr).any (fun p => p.1 == .r11 && p.2 == c0))
      (x64ScrKill [.r10] scr) c0
    rw [ht1, ht2, ht3]
    refine ⟨mem_x64Scratch_r11, Program.wp.mono hmv11 fun s2 h2 =>
      ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2, fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact h2.2.2.1 .r10 (fun hm => by cases List.mem_singleton.mp hm)
        · exact h2.2.2.1 r (fun hm => ha r hr' ((List.mem_singleton.mp hm) ▸ mem_x64Scratch_r11))⟩⟩

private theorem storeScr_bits64_imm_slow {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {a : AddrArg Reg64} {c0 : BitVec 64}
    {s : MachineData} {post : MachineState → Prop} {iload : Int}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hload : s.dmem.loadInt (a.eval s.regs.get64) 8 = some iload) :
    let scr1 := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
    let t := if (addrToExprIns a).1.isEmpty then x64MovImmScr scr1 c0
      else if scr1.any (fun p => p.1 == .r11 && p.2 == c0) then ([], .r11, scr1)
      else ([moviI .r11 c0], .r11, x64ScrPut .r11 c0 scr1)
    x64Mach.FallsTo x64Gpr.condReads h k
      (emitClean ((addrToExprIns a).1 ++ t.1 ++ [x64InsI .W64 (.mov (.mem (addrToExprIns a).2.1)
        (.reg (q t.2.1)))]))
      x64Scratch [] (addrToExprIns a).2.2 s
      (fun s' => x64Mach.mem s' = Mem.storeInt s.dmem (a.eval s.regs.get64) 8 c0.toInt ∧
        ScrOk x64Mach x64Scratch t.2.2 s') post := by
  intro scr1 t
  simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
  rw [show emitClean (addrToExprIns a).1 = (addrToExpr a).1 from rfl]
  refine x64_fallsTo_of_wp fun {_} E' =>
    Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
  obtain ⟨hrx_sc, hmv_wp⟩ :=
    wp_movImmAfterAddr (E := E') scr a c0 s1 ha (scrOk_addrToExpr hscr h1.1 h1.2.1)
  refine Program.wp.append hmv_wp fun s2 h2 => ?_
  refine Program.wp.mono (wp_store_mem_reg .W64 s2 (addrToExprIns a).2.1 (a.eval s.regs.get64)
    t.2.1 c0 (fun {_} p => h1.2.2.2.2.2.1 s2.regs h2.2.2.2.2.2.2 p)
    (h2.2.2.2.1.symm ▸ h1.2.2.2.1.symm ▸ hload) (by rw [h2.1, BitVec.setWidth_eq]))
    fun _ h3 => ?_; subst h3
  exact ⟨⟨by rw [h2.2.2.2.1, h1.2.2.2.1], h2.2.1⟩, x64_frame_of_eq (fun r hr => by
    rw [h2.2.2.1 r (fun hm => hr ((List.mem_singleton.mp hm) ▸ hrx_sc)),
      h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1])
    (h2.2.2.2.2.1.trans h1.2.2.2.2.1)
    (fun cc hd => by
      dsimp only [x64Mach, Machine.evalCond]; rw [h2.2.2.2.2.2.1]; exact h1.2.2.2.2.2.2 cc hd)⟩
private theorem x64StoreScr_match3_bits_ne64 {α : Type}
    (h1 : CondCode → α) (h2 : BitVec 64 → α) (h3 : ∀ t, PArg Reg64 RegMm CondCode t → α)
    {n : Nat} (hn : n ≠ 64) (pa : PArg Reg64 RegMm CondCode (.bits n)) :
    x64StoreScr.match_3 (fun _ _ => α) (.bits n) pa h1 h2 h3 = h3 (.bits n) pa := by
  delta x64StoreScr.match_3 x64StoreScr._sparseCasesOn_3
  dsimp only; exact dite_eq_right hn

public theorem x64Gpr_storeScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {t : Ty} {pa : PArg Reg64 RegMm CondCode t}
    {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {v : Val t} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64StoreScr scr t pa a = some (c, clob, scrOut))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s t pa v) (hok : storeOk (x64Mach.mem s) t (a.eval
      (x64Mach.getGpr s))) :
    x64Mach.FallsTo x64Gpr.condReads h k c x64Scratch [] clob s
      (fun s' => x64Mach.mem s' = storeMem (x64Mach.mem s) t (a.eval (x64Mach.getGpr s)) v ∧
        ScrOk x64Mach x64Scratch scrOut s') post := by
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_right _ hr)
  obtain ⟨iload, hload⟩ := hok
  have hva : x64AddrValid a = true := by
    cases hv : x64AddrValid a
    · delta x64StoreScr at hc0; rw [hv] at hc0; cases hc0
    · rfl
  cases t with
  | float _ | pair _ _ =>
    delta x64StoreScr at hc0; rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc0
    obtain ⟨⟨_, _⟩, hsi, _⟩ := Option.map_eq_some_iff.mp hc0; cases hsi
  | bool => exact storeScr_bool_spec hva hc0 hregs ha hscr hpa hload
  | bits n =>
    by_cases h64 : n = 64
    · subst h64
      rw [storeMem_bits_eq s.dmem (Or.inr (Or.inr (Or.inr rfl)))]
      have hload8 : s.dmem.loadInt (a.eval s.regs.get64) 8 = some iload := hload
      delta x64StoreScr at hc0; rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc0
      cases pa with
      | vec _ =>
        obtain ⟨_, hsi, _⟩ := Option.map_eq_some_iff.mp hc0
        delta x64StoreIns at hsi; dsimp only at hsi; rw [hva] at hsi; cases hsi
      | gpr rx =>
        obtain ⟨⟨ci, cl'⟩, hsi, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
        dsimp only [x64StoreIns] at hsi
        rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hsi
        exact x64_fallsTo_of_wp fun {_} _ =>
          Program.wp.mono (wp_storeScr_bits_simple .W64 a (.gpr rx) v scr s iload ha hregs hscr
            hpa hload8 (fun _ _ h => nomatch h) ci clob hsi) fun _ hr => ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
      | imm c0 =>
        rcases hpa with rfl
        delta x64StoreScr.match_3 x64StoreScr._sparseCasesOn_3 at hc0
        dsimp only at hc0; rw [dite_eq_left rfl] at hc0
        delta x64StoreScr._sparseCasesOn_5 at hc0; dsimp only at hc0
        by_cases hfit : fitsImm32 c0 = true
        · rw [ite_eq_left hfit] at hc0; cases hc0
          exact x64_fallsTo_of_wp fun {_} _ =>
            Program.wp.mono (wp_storeScr_bits_simple .W64 a (.imm c0) c0 scr s iload ha hregs
              hscr rfl hload8 (fun _ _ h => by cases h; rw [BitVec.setWidth_eq]; exact hfit) _ _
              (by dsimp only; rw [show (Width.W64 != .W64) = false from rfl, Bool.false_or,
                BitVec.setWidth_eq, ite_eq_left hfit])) fun _ hr => ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
        · rw [ite_eq_right hfit] at hc0; cases hc0
          exact storeScr_bits64_imm_slow ha hscr hload8
    · have hfb : Option.map (fun x => (emitClean x.1, x.2,
          if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr))
          (x64StoreIns (.bits n) pa a) = some (c, clob, scrOut) := by
        delta x64StoreScr at hc0; rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc0
        rw [x64StoreScr_match3_bits_ne64 _ _ _ h64 pa] at hc0; exact hc0
      clear hc0
      obtain ⟨⟨ci, cl'⟩, hsi, hmk⟩ := Option.map_eq_some_iff.mp hfb; cases hmk; clear hfb
      dsimp only [x64StoreIns] at hsi
      rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hsi
      refine withWidth_elim hsi fun w hw hsi' => ?_; clear hsi
      subst hw
      have hne64 : w ≠ .W64 := fun e => h64 (e ▸ rfl)
      rw [storeMem_bits_eq s.dmem (width_bits_cases w)]
      have hdiv : w.bits / 8 = w.bytes := by cases w <;> rfl
      have hbytes : (Ty.bits w.bits).bytes = w.bytes := by cases w <;> rfl
      rw [hbytes] at hload; rw [hdiv]
      exact x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (wp_storeScr_bits_simple w a pa v scr s iload ha hregs hscr hpa hload
          (fun _ h _ => absurd h hne64) ci cl' (by cases pa <;> exact hsi'))
          fun _ hr => ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩

private theorem wp_cmp_mem_reg_dir [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (swapped : Bool) (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64)
    (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Kraken.Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [if swapped then insW w (.cmp (.reg (regW w ry)) (.regOrMem (.mem addr)))
        else insW w (.cmp (.mem addr) (.reg (regW w ry)))]
      (· = { s with status := if swapped then subFlags ((s.regs.get64 ry).setWidth w.bits) va
        else subFlags va ((s.regs.get64 ry).setWidth w.bits) }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  cases swapped <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine _root_.Program.wp_singleton fun _ _ => ?_
    cases w <;> (
      simp only [insW, regW, t_step_simp, haddr]
      rw [load_All_of_loadInt_6 (h := hi)]
      exact Or.inl ⟨rfl, rfl⟩))

private theorem cmpMemCoreScr_loadConst [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (sw : Bool) (cy va : BitVec w.bits)
    {core : List Instr} {scrOut : List (Reg64 × BitVec 64)} {s s1 : MachineData}
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) (hr1 : ∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r)
    (hm1 : s1.dmem = s.dmem) (hz1 : s1.zmms = s.zmms)
    (haddr1 : ∀ regs', (∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
        regs'.get64 r = s1.regs.get64 r) →
      ∀ [Kraken.Labels] (p : Std.Rco Int64),
        (@AddrExpr.interp _ ⟨.W64⟩ (addrToExprIns a).2.1 regs' p).zeroExtend 64 =
          a.eval s.regs.get64)
    (hscr0 : ScrOk x64Mach x64Scratch
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s1)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hres : (let scr0 := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
      let c64 := cy.setWidth 64
      let (mv, rx, scr1) :=
        if (addrToExprIns a).1.isEmpty then x64MovImmScr scr0 c64
        else if scr0.any (fun p => p.1 == .r11 && p.2 == c64) then ([], .r11, scr0)
        else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
      some (mv ++ [if sw then x64InsI w (.cmp (.reg (regW w rx)) (.regOrMem (.mem
        (addrToExprIns a).2.1)))
                   else x64InsI w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w rx)))],
                    scr1)) = some (core, scrOut)) :
    _root_.Program.wp (emitClean core) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      s'.status = (if sw then subFlags cy va else subFlags va cy) ∧
      ScrOk x64Mach x64Scratch scrOut s') E s1 := by
  dsimp only at hres; cases hres
  obtain ⟨hrx_sc, hmv_wp⟩ := wp_movImmAfterAddr (E := E) scr a (cy.setWidth 64) s1 ha hscr0
  rw [emitClean_append]
  refine Program.wp.append hmv_wp fun s2 h2 => ?_
  have hrx_w := congrArg (BitVec.setWidth w.bits) h2.1
  rw [setWidth_64_setWidth] at hrx_w
  have hdir : ∀ rx : Reg64, emitClean [if sw then
      x64InsI w (.cmp (.reg (regW w rx)) (.regOrMem (.mem (addrToExprIns a).2.1)))
    else x64InsI w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w rx)))] =
      [if sw then insW w (.cmp (.reg (regW w rx)) (.regOrMem (.mem (addrToExprIns a).2.1)))
       else insW w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w rx)))] := fun _ => by
    cases sw <;> rfl
  rw [hdir]
  refine Program.wp.mono (wp_cmp_mem_reg_dir w sw s2 _ (a.eval s.regs.get64) va _
    (fun {_} p => haddr1 s2.regs h2.2.2.2.2.2.2 p) (h2.2.2.2.1 ▸ hm1 ▸ hlv)) fun _ h3 => ?_
  subst h3
  exact ⟨fun r hr => by
      rw [h2.2.2.1 r (fun hm => hr ((List.mem_singleton.mp hm) ▸ hrx_sc)),
        hr1 r (ne_of_not_mem_x64Scratch hr).1],
    h2.2.2.2.1.trans hm1, h2.2.2.2.2.1.trans hz1, by rw [hrx_w], h2.2.1⟩

private theorem wp_cmpMemCoreScr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (swapped : Bool)
    {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {core : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hcore : cmpMemCoreScrIns
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr)
      (addrToExprIns a).1.isEmpty w (addrToExprIns a).2.1 swapped pb = some (core, scrOut))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean ((addrToExprIns a).1 ++ core)) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      s'.status = (if swapped then subFlags vb va else subFlags va vb) ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
  rw [emitClean_append]
  refine Program.wp.append (wp_addrToExpr_scr s a ha) fun s1 h1 => ?_
  have haddr1 := h1.2.2.2.2.2.1; dsimp only [addrToExpr] at haddr1
  have hscr0 := scrOk_addrToExpr hscr h1.1 h1.2.1
  cases pb with
  | vec _ => cases hcore
  | gpr ry =>
    have hry10 := (ne_of_not_mem_x64Scratch
      (hregs ry (List.mem_append_right _ List.mem_cons_self))).1
    have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by rw [h1.2.2.1 ry hry10, hpb.2]
    have hce : core = [if swapped then x64InsI w (.cmp (.reg (regW w ry)) (.regOrMem (.mem
        (addrToExprIns a).2.1)))
        else x64InsI w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))] ∧
        scrOut = (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) := by
      cases swapped <;>
        (delta cmpMemCoreScrIns at hcore; dsimp only at hcore; cases hcore; exact ⟨rfl, rfl⟩)
    rcases hce with ⟨rfl, rfl⟩
    have hdir : emitClean [if swapped then x64InsI w (.cmp (.reg (regW w ry)) (.regOrMem (.mem
        (addrToExprIns a).2.1)))
        else x64InsI w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))] =
        [if swapped then insW w (.cmp (.reg (regW w ry)) (.regOrMem (.mem (addrToExprIns a).2.1)))
         else insW w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))] := by
      cases swapped <;> rfl
    rw [hdir]
    refine Program.wp.mono (wp_cmp_mem_reg_dir w swapped s1 _ (a.eval s.regs.get64) va ry
      (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (h1.2.2.2.1 ▸ hlv)) fun _ h2 => ?_; subst h2
    exact ⟨fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1, h1.2.2.2.1, h1.2.2.2.2.1,
      by rw [hry], hscr0⟩
  | imm cy =>
    rcases hpb with rfl
    cases swapped
    · delta cmpMemCoreScrIns at hcore; dsimp only at hcore
      by_cases hfit : (w != .W64 || fitsImm32 (cy.setWidth 64)) = true
      · rw [ite_eq_left hfit] at hcore; cases hcore; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (wp_cmp_mem_imm w s1 _ (a.eval s.regs.get64) va cy
          (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (h1.2.2.2.1 ▸ hlv)) fun _ h2 => ?_
        subst h2
        exact ⟨fun r hr => h1.2.2.1 r (ne_of_not_mem_x64Scratch hr).1, h1.2.2.2.1,
          h1.2.2.2.2.1, rfl, hscr0⟩
      · rw [ite_eq_right hfit] at hcore
        exact cmpMemCoreScr_loadConst w scr a false cy va ha h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
          haddr1 hscr0 hlv hcore
    · exact cmpMemCoreScr_loadConst w scr a true cy va ha h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1
        haddr1 hscr0 hlv hcore

private theorem cmpMemAddrScr_flag_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {co : CmpOp} {w : Width} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cc : CondCode}
    {core : List Instr} {scrOut : List (Reg64 × BitVec 64)}
    {va vb : BitVec w.bits} {s : MachineData} {post : MachineState → Prop} (swapped : Bool)
    (hcore : cmpMemCoreScrIns
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr)
      (addrToExprIns a).1.isEmpty w (addrToExprIns a).2.1 swapped pb = some (core, scrOut))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hcond : cc.interp (if swapped then subFlags vb va else subFlags va vb) = co.evalBits va vb)
    (hfl : ∀ lf, x64CmpMemFlagsOut co (.flag cc) = some lf → lf = !swapped) :
    x64Mach.FallsTo x64Gpr.condReads h k (emitClean ((addrToExprIns a).1 ++ core))
      ((PDst.flag cc : PDst Reg64 RegMm CondCode .bool).gprs ++ x64Scratch) [] maskAll s
      (fun s' => x64Mach.PDstHolds s' .bool (.flag cc) (co.evalBits va vb) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd, (PDst.flag cc : PDst Reg64 RegMm CondCode .bool) =
            .gpr rd →
          AbiGprHolds (x64Mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ lf, x64Gpr.cmpMemFlagsOut? co (.flag cc) = some lf →
          FlagCmpOk x64Mach x64Gpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg?
          (killScrAddr (PDst.flag cc : PDst Reg64 RegMm CondCode .bool).gprs none) s')
      post := by
  have hwn := width_bits_cases w
  refine x64_fallsTo_of_wp fun {_} _ =>
    Program.wp.mono (wp_cmpMemCoreScr w scr a swapped hcore hregs hscr hlv hpb) fun s1 h1 => ?_
  refine ⟨⟨?_, (fun h => nomatch h), fun lf hlf => ?_, h1.2.1, h1.2.2.2.2, trivial⟩,
    x64_frame_of_eq h1.1 h1.2.2.1 (updFlags_maskAll _ _)⟩
  · dsimp only [Machine.PDstHolds]; rw [h1.2.2.2.1, hcond]
  · have hlf_eq := hfl lf hlf; subst hlf_eq
    exact x64FlagCmpOk_of_subFlags hwn fun _ => by
      cases swapped <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        rw [h1.2.2.2.1] <;> simp only [Bool.false_eq_true, ↓reduceIte]

public theorem x64Gpr_cmpMemAddrScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {sa : Option (ScrAddr Reg64)} {co : CmpOp} {n : Nat}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {saOut : Option (ScrAddr Reg64)}
    {va vb : BitVec n} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64CmpMemAddrScr scr sa co n a pb pd = some (c, clob, scrOut, saOut))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch) (_hdst : ∀ r ∈ pd.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (_hsa : ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? sa s)
    (hlv : loadVal (x64Mach.mem s) (.bits n) (a.eval (x64Mach.getGpr s)) = some va)
    (hpb : x64Mach.PArgHolds s (.bits n) pb vb) :
    x64Mach.FallsTo x64Gpr.condReads h k c (pd.gprs ++ x64Scratch) [] clob s
      (fun s' => x64Mach.PDstHolds s' .bool pd (co.evalBits va vb) ∧
        (x64Gpr.zeroExtBoolCmp = true → ∀ rd, pd = .gpr rd →
          AbiGprHolds (x64Mach.getGpr s' rd) .bool (co.evalBits va vb)) ∧
        (∀ lf, x64Gpr.cmpMemFlagsOut? co pd = some lf →
          FlagCmpOk x64Mach x64Gpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        x64Mach.mem s' = x64Mach.mem s ∧ ScrOk x64Mach x64Scratch scrOut s' ∧
        ScrAddrOk x64Mach x64Scratch x64Gpr.scrAddrReg? (killScrAddr pd.gprs saOut) s') post := by
  delta x64CmpMemAddrScr at hc0
  cases hva : x64AddrValid a
  · rw [hva] at hc0; cases hc0
  rw [hva, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc0
  obtain ⟨⟨ci, cl', s''⟩, hw, hmk⟩ := Option.map_eq_some_iff.mp hc0; cases hmk; clear hc0
  refine withWidth_elim hw fun w hn hw' => ?_; clear hw; subst hn
  have hwn := width_bits_cases w
  cases pd with
  | vec _ => cases hw'
  | gpr rd =>
    obtain ⟨⟨core, scr1⟩, hcore, hm⟩ := Option.bind_eq_some_iff.mp hw'; cases hm; clear hw'
    refine x64_fallsTo_of_wp fun {_} _ => ?_; rw [emitClean_append]
    refine Program.wp.append (wp_cmpMemCoreScr w scr a false hcore hregs hscr hlv hpb)
      fun s1 h1 => ?_
    refine Program.wp.mono (wp_setccOnly s1 rd (condOf co)) fun _ h2 => ?_; subst h2
    have hst1 : s1.status = subFlags va vb := h1.2.2.2.1
    refine ⟨⟨?_, (fun h => nomatch h), fun lf hlf => ?_, h1.2.1, ?_, trivial⟩,
      x64_frame_of_eq (fun r hr => by
        have hne := not_mem_rd_x64Scratch hr
        rw [Reg64s.get64_set64_of_ne _ rd r _ hne.1.symm,
          h1.1 r (fun hm => (List.mem_cons.mp hm).elim hne.2.1 fun hm' =>
            hne.2.2 (List.mem_singleton.mp hm'))])
        h1.2.2.1 (updFlags_maskAll _ _)⟩
    · dsimp only [Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1, cond_subFlags hwn co]
    · change x64CmpMemFlagsOut co (.gpr rd) = some lf at hlf
      delta x64CmpMemFlagsOut at hlf; cases hlf
      exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp only [↓reduceIte]; rw [hst1]
    · exact scrOk_mono h1.2.2.2.2 fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h =>
        _hdst rd List.mem_cons_self (h ▸ hr)
  | flag cc =>
    dsimp only [Option.bind_eq_bind] at hw'
    by_cases hcc : (cc == condOf co) = true
    · rw [ite_eq_left hcc] at hw'
      have hcc' := (beq_cond_iff cc (condOf co)).1 hcc
      obtain ⟨⟨core, scr1⟩, hcore, hm⟩ := Option.bind_eq_some_iff.mp hw'; cases hm; clear hw'
      exact cmpMemAddrScr_flag_spec false hcore hregs hscr hlv hpb
        (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hcc', cond_subFlags hwn co])
        (fun lf hlf => by delta x64CmpMemFlagsOut at hlf; dsimp only at hlf
                          rw [ite_eq_left hcc] at hlf; cases hlf; rfl)
    · rw [ite_eq_right hcc] at hw'
      obtain ⟨hccs, hw'⟩ := ite_else_none_eq hw'
      have hcc' := (beq_cond_iff cc (condOf co.swap)).1 hccs
      obtain ⟨⟨core, scr1⟩, hcore, hm⟩ := Option.bind_eq_some_iff.mp hw'; cases hm; clear hw'
      exact cmpMemAddrScr_flag_spec true hcore hregs hscr hlv hpb
        (by simp only [↓reduceIte]; rw [hcc', cond_subFlags hwn, CmpOp.swap_evalBits])
        (fun lf hlf => by delta x64CmpMemFlagsOut at hlf; dsimp only at hlf
                          rw [ite_eq_right hcc, ite_eq_left hccs] at hlf; cases hlf; rfl)

@[expose] public def opBinScrNext (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : List (Reg64 × BitVec 64) :=
  if opBinUsesR11 w k pa pb rd then x64ScrKill [.r11] scr else scr

@[expose] public def opBinScrFbCond (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Prop :=
  match pa with
  | .gpr ra => match pb with
    | .imm cb =>
      w = .W64 ∧ (opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
        opBinAndMask? w k ra cb rd).isNone ∧ !fitsImm32 (cb.setWidth 64)
    | _ => False
  | .imm ca => match pb with
    | .gpr rb =>
      w = .W64 ∧ k.isComm ∧ (opBinLeaImm? w k rb ca rd <|> opBinLeaMul? w k rb ca rd <|>
        opBinAndMask? w k rb ca rd).isNone ∧ !fitsImm32 (ca.setWidth 64)
    | _ => False
  | _ => False

end LeanQbe.T.Amd64
