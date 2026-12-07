module

public import LeanQbe.T.Amd64.IselLemmas4
import LeanQbe.T.Logic.MemLemmas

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

open LeanQbe.T

public section

/-! ## 1. `opBinLeaMul?` Soundness & `W32` Upper-32 Zeroing -/

private theorem setWidth_shl_32 (v : BitVec 64) (sc : AddrScale) :
    (v <<< sc.shift).setWidth 32 = (v.setWidth 32) <<< sc.shift := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := by omega
  cases sc <;> simp [AddrScale.shift, hi, hi64] <;>
    first
    | (by_cases h : i < 1 <;> simp [h] <;> omega)
    | (by_cases h : i < 2 <;> simp [h] <;> omega)
    | (by_cases h : i < 3 <;> simp [h] <;> omega)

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
  · simp only [regW, t_step_simp, Reg64s.set]
    have hsib := atSIB_interp s.regs ra ra sc 0 p
    have hz : ((0 : Int64).toBitVec) = 0#64 := rfl
    simp only [hz, BitVec.add_zero] at hsib
    have h32 : (@AddrExpr.interp _ ⟨.W64⟩ (atSIB ra ra sc 0) s.regs p).zeroExtend 32 =
        (s.regs.get64 ra).setWidth 32 + ((s.regs.get64 ra).setWidth 32 <<< sc.shift) := by
      rw [BitVec.zeroExtend_eq_setWidth]
      have : ((@AddrExpr.interp _ ⟨.W64⟩ (atSIB ra ra sc 0) s.regs p).zeroExtend 64).setWidth
          32 = (@AddrExpr.interp _ ⟨.W64⟩ (atSIB ra ra sc 0) s.regs p).setWidth 32 := by
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide)]
      rw [← this, hsib, setWidth_add_le (by decide), setWidth_shl_32]
    rw [h32]
    exact hk _ ⟨_, by simp [Width.bits], (fun _ => by simp), rfl⟩
  · simp only [regW, t_step_simp, Reg64s.set, atSIB_interp]
    have hz : ((0 : Int64).toBitVec) = 0#64 := rfl
    simp only [hz, BitVec.add_zero]
    exact hk _ ⟨_, by simp [Width.bits, BitVec.setWidth_eq], (fun h => by cases h), rfl⟩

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
  rcases hw with rfl | rfl <;>
    simp only [regW, t_step_simp, Reg64s.set, Effects.All, BitVec.zeroExtend_eq_setWidth]
  · exact hk _ ⟨_, _, by simp [Width.bits], (fun _ => by simp [Width.bits]), rfl⟩
  · exact hk _ ⟨_, _, by simp [Width.bits, BitVec.setWidth_eq], (fun h => by cases h), rfl⟩

private theorem fallsTo_shl2_z (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rd : Reg64) :
    Directive.FallsTo (.instr (x64InsI w (.shl (.reg (regW w rd)) (.imm8 (.int64 2))))) s
      (fun s' =>
        ∃ rv status, rv.setWidth w.bits = ((s.regs.get64 rd).setWidth w.bits <<< 2) ∧
          (w = .W32 → rv = (((s.regs.get64 rd).setWidth w.bits <<< 2).setWidth 64)) ∧
          s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl <;>
    simp only [regW, t_step_simp, BitVec.zeroExtend_eq_setWidth, Effects.All, Reg64s.set]
  · have hm : ((Int64.ofInt 2).toBitVec.take 8).toNat &&& 0x1f = 2 := by decide
    try simp only [hm]
    try simp only [show ((Int64.toBitVec 2).take 8).toNat &&& 31 = 2 by decide]
    simp only [show (2 == 0) = false by decide, show (2 : Nat) < 32 by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    intro _af _of
    refine hk _ ⟨_, _, ?_, ?_, rfl⟩
    · simp [Width.bits]
    · intro _; simp [Width.bits]
  · have hm : ((Int64.ofInt 2).toBitVec.take 8).toNat &&& 0x3f = 2 := by decide
    try simp only [hm]
    try simp only [show ((Int64.toBitVec 2).take 8).toNat &&& 63 = 2 by decide]
    simp only [show (2 == 0) = false by decide, show (2 : Nat) < 64 by decide,
      show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    intro _af _of
    refine hk _ ⟨_, _, ?_, ?_, rfl⟩
    · simp [Width.bits, BitVec.setWidth_eq]
    · intro h; cases h

private theorem bv_mul3 {w : Width} (v : BitVec w.bits) : v + (v <<< 1) = v * 3#w.bits := by
  cases w <;> simp only [Width.bits, BitVec.shiftLeft_eq_mul_twoPow] <;> bv_omega

private theorem bv_mul5 {w : Width} (v : BitVec w.bits) : v + (v <<< 2) = v * 5#w.bits := by
  cases w <;> simp only [Width.bits, BitVec.shiftLeft_eq_mul_twoPow] <;> bv_omega

private theorem bv_mul9 {w : Width} (v : BitVec w.bits) : v + (v <<< 3) = v * 9#w.bits := by
  cases w <;> simp only [Width.bits, BitVec.shiftLeft_eq_mul_twoPow] <;> bv_omega

private theorem bv_mul6 {w : Width} (v : BitVec w.bits) :
    (v + (v <<< 1)) + (v + (v <<< 1)) = v * 6#w.bits := by
  cases w <;> simp only [Width.bits, BitVec.shiftLeft_eq_mul_twoPow] <;> bv_omega

private theorem bv_mul10 {w : Width} (v : BitVec w.bits) :
    (v + (v <<< 2)) + (v + (v <<< 2)) = v * 10#w.bits := by
  cases w <;> simp only [Width.bits, BitVec.shiftLeft_eq_mul_twoPow] <;> bv_omega

private theorem bv_mul12 {w : Width} (v : BitVec w.bits) :
    (v + (v <<< 1)) <<< 2 = v * 12#w.bits := by
  cases w <;> simp only [Width.bits, BitVec.shiftLeft_eq_mul_twoPow] <;> bv_omega

theorem opBinLeaMul_isMul {w : Width} {k : AluBinKind} {ra : Reg64} {cb : BitVec w.bits}
    {rd : Reg64} {res : List Instr × FlagMask} (h : opBinLeaMul? w k ra cb rd = some res) :
    k = .mul := by
  unfold opBinLeaMul? at h
  split at h
  · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1
  · cases h

abbrev OpBinPostZ (gClob : List Reg64) (z32 : Bool) (w : Width) (rd : Reg64)
    (v : BitVec w.bits) (clob : FlagMask) (s s' : MachineData) : Prop :=
  GprHolds (s'.regs.get64 rd) (.bits w.bits) v ∧ s'.dmem = s.dmem ∧
    x64Mach.Frame x64CondReads s s' gClob [] clob ∧
    (z32 = true → w = .W32 → s'.regs.get64 rd = v.setWidth 64)

private theorem opBinPostZ_of_set64 {w : Width} {rd : Reg64} {rv : BitVec w.bits}
    {z32 : Bool} {st : StatusFlags} {clob : FlagMask} {s : MachineData} {rv64 : BitVec 64}
    (h1 : rv64.setWidth w.bits = rv)
    (hz : z32 = true → w = .W32 → rv64 = rv.setWidth 64)
    (hup : x64Mach.UpdFlags x64CondReads s { s with regs := s.regs.set64 rd rv64, status := st }
      clob) :
    OpBinPostZ [rd] z32 w rd rv clob s { s with regs := s.regs.set64 rd rv64, status := st } :=
  ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, h1]), rfl,
    x64_frame_of_eq (fun r hr => by
      simp only [List.mem_singleton] at hr
      exact Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)) rfl hup,
    fun hz' hw => by rw [Reg64s.get64_set64_same]; exact hz hz' hw⟩

private theorem opBin_leaMul_one_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (ra rd : Reg64) (sc : AddrScale)
    (cb va : BitVec w.bits) (s : MachineData)
    (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hmul : va + (va <<< sc.shift) = va * cb) :
    _root_.Program.wp (emitClean [x64InsI w (.lea (regW w rd) (atSIB ra ra sc 0))])
      (OpBinPostZ [rd] z32 w rd (AluBinKind.mul.eval va cb) maskNone s) E s := by
  simp only [emitClean_cons, emitClean_nil, AluBinKind.eval]
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaSIB_scale_z w hw s rd ra sc)) ?_
  rintro s' ⟨rv, hrv, hrvz, rfl⟩
  exact opBinPostZ_of_set64 (by rw [hrv, hra, hmul]) (fun _ hw' => by rw [hrvz hw', hra, hmul])
    (updFlags_of_status_eq rfl _)

private theorem opBin_leaMul_add_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (ra rd : Reg64) (sc : AddrScale)
    (cb va : BitVec w.bits) (s : MachineData)
    (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hmul : (va + (va <<< sc.shift)) + (va + (va <<< sc.shift)) = va * cb) :
    _root_.Program.wp
      (emitClean [x64InsI w (.lea (regW w rd) (atSIB ra ra sc 0)),
                  aluBinI w .add rd (.reg (regW w rd))])
      (OpBinPostZ [rd] z32 w rd (AluBinKind.mul.eval va cb) maskAll s) E s := by
  simp only [emitClean_cons, emitClean_nil, aluBinI, AluBinKind.eval]
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_leaSIB_scale_z w hw s rd ra sc)) ?_
  rintro s1 ⟨rv1, hrv1, _, rfl⟩
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_addSelf_z w hw _ rd)) ?_
  rintro s2 ⟨rv2, st2, hrv2, hrvz2, rfl⟩
  have hrd1 : (Reg64s.set64 s.regs rd rv1 |>.get64 rd).setWidth w.bits =
      va + (va <<< sc.shift) := by
    rw [Reg64s.get64_set64_same, hrv1, hra]
  refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv2, hrd1, hmul]),
    rfl, x64_frame_of_eq ?_ rfl (updFlags_maskAll _ _), fun _ hw' => by
    rw [Reg64s.get64_set64_same, hrvz2 hw', hrd1, hmul]⟩
  intro r hr; simp only [List.mem_singleton] at hr
  rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
    Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)]

private theorem opBin_leaMul_shl2_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (ra rd : Reg64) (va : BitVec w.bits) (s : MachineData)
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp
      (emitClean [x64InsI w (.lea (regW w rd) (atSIB ra ra .s2 0)),
                  x64InsI w (.shl (.reg (regW w rd)) (.imm8 (.int64 2)))])
      (OpBinPostZ [rd] z32 w rd (AluBinKind.mul.eval va 12#w.bits) maskAll s) E s := by
  simp only [emitClean_cons, emitClean_nil, AluBinKind.eval]
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_leaSIB_scale_z w hw s rd ra .s2)) ?_
  rintro s1 ⟨rv1, hrv1, _, rfl⟩
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_shl2_z w hw _ rd)) ?_
  rintro s2 ⟨rv2, st2, hrv2, hrvz2, rfl⟩
  have hmul : (va + (va <<< AddrScale.s2.shift)) <<< 2 = va * 12#w.bits := bv_mul12 va
  have hrd1 : (Reg64s.set64 s.regs rd rv1 |>.get64 rd).setWidth w.bits =
      va + (va <<< AddrScale.s2.shift) := by
    rw [Reg64s.get64_set64_same, hrv1, hra]
  refine ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv2, hrd1, hmul]),
    rfl, x64_frame_of_eq ?_ rfl (updFlags_maskAll _ _), fun _ hw' => by
    rw [Reg64s.get64_set64_same, hrvz2 hw', hrd1, hmul]⟩
  intro r hr; simp only [List.mem_singleton] at hr
  rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
    Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)]

theorem opBin_leaMul_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask}
    (hlea : opBinLeaMul? w k ra cb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (OpBinPostZ [rd] z32 w rd (k.eval va cb) clob s) E s := by
  unfold opBinLeaMul? at hlea
  split at hlea
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff, beq_iff_eq] at hcond
    rcases hcond.1.1 with rfl
    have hw3264 : w = .W32 ∨ w = .W64 := hcond.1.2
    split at hlea
    · rename_i h3; have h3' := beq_iff_eq.mp h3; subst cb
      simp only [Option.some.injEq, Prod.mk.injEq] at hlea; rcases hlea with ⟨rfl, rfl⟩
      exact opBin_leaMul_one_z z32 w hw3264 ra rd .s2 3#w.bits va s hra (bv_mul3 va)
    · split at hlea
      · rename_i h5; have h5' := beq_iff_eq.mp h5; subst cb
        simp only [Option.some.injEq, Prod.mk.injEq] at hlea; rcases hlea with ⟨rfl, rfl⟩
        exact opBin_leaMul_one_z z32 w hw3264 ra rd .s4 5#w.bits va s hra (bv_mul5 va)
      · split at hlea
        · rename_i h9; have h9' := beq_iff_eq.mp h9; subst cb
          simp only [Option.some.injEq, Prod.mk.injEq] at hlea; rcases hlea with ⟨rfl, rfl⟩
          exact opBin_leaMul_one_z z32 w hw3264 ra rd .s8 9#w.bits va s hra (bv_mul9 va)
        · split at hlea
          · rename_i h6; have h6' := beq_iff_eq.mp h6; subst cb
            simp only [Option.some.injEq, Prod.mk.injEq] at hlea; rcases hlea with ⟨rfl, rfl⟩
            exact opBin_leaMul_add_z z32 w hw3264 ra rd .s2 6#w.bits va s hra (bv_mul6 va)
          · split at hlea
            · rename_i h10; have h10' := beq_iff_eq.mp h10; subst cb
              simp only [Option.some.injEq, Prod.mk.injEq] at hlea; rcases hlea with ⟨rfl, rfl⟩
              exact opBin_leaMul_add_z z32 w hw3264 ra rd .s4 10#w.bits va s hra (bv_mul10 va)
            · split at hlea
              · rename_i h12; have h12' := beq_iff_eq.mp h12; subst cb
                simp only [Option.some.injEq, Prod.mk.injEq] at hlea; rcases hlea with ⟨rfl, rfl⟩
                exact opBin_leaMul_shl2_z z32 w hw3264 ra rd va s hra
              · cases hlea
  · cases hlea

/-! ## 2. `x64Gpr.testJcc` (`test %r, %r; js/jns`) Soundness -/

private theorem bv_and_singleBit_eq_zero {n k : Nat} (hk : k < n) (v : BitVec n) :
    ((v &&& (1#n <<< k)) == 0#n) = !v.getLsbD k := by
  cases hbit : v.getLsbD k
  · have hzero : v &&& (1#n <<< k) = 0#n := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik; simp [hbit]
      · rcases Nat.lt_or_gt_of_ne hik with h | h
        · simp [Nat.not_le.mpr h]
        · simp [BitVec.getLsbD_one, show i - k ≠ 0 by omega]
    simp [hzero]
  · have hne : v &&& (1#n <<< k) ≠ 0#n := by
      intro heq
      have hg := congrArg (fun z => z.getLsbD k) heq
      have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hk, decide_true,
        Nat.lt_irrefl, Bool.true_and, Nat.sub_self, BitVec.getLsbD_one,
        hpos, BitVec.getLsbD_zero, hbit, Bool.and_true] at hg
      cases hg
    simp [hne]

private theorem signTestWidth_elim {n : Nat} {mask : BitVec n} {tw : Width}
    (h : signTestWidth? n mask = some tw) :
    tw.bits ≤ n ∧ 0 < tw.bits ∧ mask = 1#n <<< (tw.bits - 1) := by
  unfold signTestWidth? at h
  refine withWidth_elim h fun w hn hw => ?_
  subst hn; dsimp only at hw
  by_cases hs : (mask == (1#w.bits <<< (w.bits - 1))) = true
  · simp only [hs, ↓reduceIte, Option.some.injEq] at hw
    subst hw
    exact ⟨Nat.le_refl _, by cases w <;> decide, beq_iff_eq.mp hs⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hw
    cases w with
    | W64 =>
      dsimp only at hw
      by_cases hm32 : (mask == 0x80000000#64) = true
      · simp only [hm32, ↓reduceIte, Option.some.injEq] at hw
        subst hw
        exact ⟨by decide, by decide, (beq_iff_eq.mp hm32).trans (by decide)⟩
      · simp [hm32] at hw
    | W8 | W16 | W32 => simp at hw

private theorem fallsTo_test_reg_self (w : Width) (s : MachineData) (r : Reg64) :
    Directive.FallsTo (.instr (x64InsI w (.test (.reg (regW w r)) (.reg (regW w r))))) s
      (fun s' => ∃ af, s' = { s with
        status := testFlags ((s.regs.get64 r).setWidth w.bits)
          ((s.regs.get64 r).setWidth w.bits) af }) := by
  intro _ _ _ _ _ hk
  cases w <;> simp only [regW, t_step_simp, Effects.All] <;> intro af <;>
    exact hk _ ⟨af, rfl⟩

theorem x64Gpr_testJcc_spec {h : x64Mach.Host} {k j : Nat} {neg : Bool} {n : Nat} {r : Reg64}
    {mask : BitVec n} {l : Sym} {c : List Directive} {clob : FlagMask} {v : BitVec n}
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
  dsimp only [x64Gpr, x64TestJcc] at hins
  obtain ⟨cins, hcins, rfl⟩ := emitCleanPair_eq_some.mp hins
  dsimp only [x64TestJccIns] at hcins
  cases hsw : signTestWidth? n mask with
  | none => simp [hsw] at hcins
  | some tw =>
    obtain ⟨hle, hpos, hmask⟩ := signTestWidth_elim hsw
    simp only [hsw, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcins
    obtain ⟨rfl, rfl⟩ := hcins
    simp only [emitClean_cons, emitClean_nil] at hc hk
    have hvn : n ≤ 64 := by
      unfold signTestWidth? at hsw
      exact withWidth_elim hsw fun w hn _ => by subst hn; cases w <;> decide
    have hv_reg : (s.regs.get64 r).setWidth n = v := by
      simpa [GprHolds, x64Mach, hvn] using hv
    have htw : (s.regs.get64 r).setWidth tw.bits = v.setWidth tw.bits := by
      rw [← hv_reg, BitVec.setWidth_setWidth_of_le _ hle]
    have hw0 : _root_.Program.wp
        [.instr (x64InsI tw (.test (.reg (regW tw r)) (.reg (regW tw r))))]
        (fun s' => ∃ af, s' = { s with
          status := testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af })
        (fun _ _ => False) s := by
      simpa only [htw] using Directive.FallsTo.wp (fallsTo_test_reg_self tw s r)
    refine Program.wp.eventually hw0 (List.isInfixAt_singleton.mpr hc.cons.1) ?_
      (fun _ _ hf => hf.elim)
    rintro s1 ⟨af, rfl⟩
    refine Host.eventually_of_interp_cps hc.cons.2.cons.1 ?_
    simp only [t_step_simp, x64InsI]
    have hfr : x64Mach.Frame x64Gpr.condReads s
        { s with status := testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af }
        x64Scratch [] maskAll :=
      x64_frame_of_eq (fun _ _ => rfl) rfl (updFlags_maskAll s _)
    have hrun := hk { s with status := testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af }
      hfr rfl
    have hlab : Labels.label l = Host.addrOf j := hl
    have hbit_lt : tw.bits - 1 < n := by omega
    have hsf : (v.setWidth tw.bits).msb = v.getLsbD (tw.bits - 1) := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
      simp [show tw.bits - 1 < tw.bits by omega]
    have hcond : (if neg then CondCode.s else CondCode.ns).interp
          (testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af) =
        (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n := by
      rw [hmask]
      have h0 : (v &&& (1#n <<< (tw.bits - 1)) = 0#n) ↔ v.getLsbD (tw.bits - 1) = false := by
        rw [← beq_iff_eq, bv_and_singleBit_eq_zero hbit_lt v]
        cases v.getLsbD (tw.bits - 1) <;> simp
      cases neg <;>
        simp [testFlags, StatusFlags.from_result, CondCode.interp, CmpOp.evalBits, h0, hsf]
    cases hres : (if neg then CmpOp.ne else CmpOp.eq).evalBits (v &&& mask) 0#n with
    | true =>
      have hcc : (if neg then CondCode.s else CondCode.ns).interp
          (testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af) = true := hcond.trans hres
      simp only [hcc, ↓reduceIte, Effects.All, hlab]
      exact hrun.1 hres
    | false =>
      have hcc : (if neg then CondCode.s else CondCode.ns).interp
          (testFlags (v.setWidth tw.bits) (v.setWidth tw.bits) af) = false := hcond.trans hres
      simp only [hcc, Bool.false_eq_true, ↓reduceIte, Effects.All]
      exact hrun.2 hres


/-! ## 5. `op_spec` Lemma: `opBin` -/

theorem AluBinKind.comm_eq {k : AluBinKind} (hk : k.isComm = true) {n : Nat} (a b : BitVec n) :
    k.eval a b = k.eval b a := by
  cases k <;> simp only [AluBinKind.isComm, AluBinKind.eval, reduceCtorEq] at hk ⊢
  · exact BitVec.add_comm a b
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b
  · exact BitVec.mul_comm a b

abbrev OpBinPostAluZ (gClob : List Reg64) (z32 : Bool) (w : Width) (k : AluBinKind) (rd : Reg64)
    (v : BitVec w.bits) (clob : FlagMask) (s s' : MachineData) : Prop :=
  OpBinPostZ gClob z32 w rd v clob s s' ∧ (clob ≠ maskNone → AluFlagOk k w v s'.status)

private theorem opBinPostAluZ_weaken {g1 g2 : List Reg64} {z32 : Bool} {w : Width}
    {k : AluBinKind} {rd : Reg64} {v : BitVec w.bits} {clob : FlagMask} {s s' : MachineData}
    (hsub : ∀ r ∈ g1, r ∈ g2)
    (h : OpBinPostAluZ g1 z32 w k rd v clob s s') :
    OpBinPostAluZ g2 z32 w k rd v clob s s' :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1.weaken hsub (fun _ hf => hf) (by simp), h.1.2.2.2⟩, h.2⟩

@[expose] def opBinUsesR11 (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Bool :=
  match pa, pb with
  | .gpr ra, .gpr rb =>
    !(ra == rd || (k.isComm && rb == rd) || (k == .sub && rb == rd)) &&
      (opBinLeaReg? w k ra rb rd).isNone && rb == rd
  | .imm ca, .gpr rb =>
    k == .sub && ca != 0#w.bits && ca != ~~~0#w.bits && rb == rd
  | _, _ => false

@[expose] def regImmUsesR10 (w : Width) (k : AluBinKind) (ra : Reg64)
    (cb : BitVec w.bits) (rd : Reg64) : Bool :=
  !(w != .W64 || fitsImm32 (cb.setWidth 64)) &&
    (opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
      opBinAndMask? w k ra cb rd).isNone

@[expose] def opBinCoreClobRegs (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : List Reg64 :=
  let r10 : List Reg64 :=
    match pa, pb with
    | .gpr ra, .imm cb => if regImmUsesR10 w k ra cb rd then [.r10] else []
    | .imm ca, .gpr rb => if k.isComm && regImmUsesR10 w k rb ca rd then [.r10] else []
    | _, _ => []
  let r11 : List Reg64 := if opBinUsesR11 w k pa pb rd then [.r11] else []
  rd :: (r10 ++ r11)

@[expose] def opBinDispHit (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (vh : VariantHint) : Bool :=
  match vh with
  | .disp off =>
    (w == .W32 || w == .W64) && fitsImm32 off.toBitVec &&
      match k, pa, pb with
      | .add, .gpr _, .imm cb => off.toBitVec.setWidth w.bits == cb
      | .add, .imm ca, .gpr _ => off.toBitVec.setWidth w.bits == ca
      | .sub, .gpr _, .imm cb => (-off.toBitVec).setWidth w.bits == cb
      | _, _, _ => false
  | _ => false

@[expose] def opBinDecIncHit (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (vh : VariantHint) : Bool :=
  match vh with
  | .decInc =>
    match k, pa, pb with
    | .sub, .gpr _, .imm cb | .add, .gpr _, .imm cb => cb == 1#w.bits || cb == -1#w.bits
    | .add, .imm ca, .gpr _ => ca == 1#w.bits
    | _, _, _ => false
  | _ => false

@[expose] def opBinClobRegs (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    List Reg64 :=
  if opBinDispHit w k pa pb vh || opBinDecIncHit w k pa pb vh then [rd]
  else opBinCoreClobRegs w k pa pb rd

theorem opBinClobRegs_subset_scratch (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    ∀ r ∈ opBinClobRegs w k pa pb rd vh, r ∈ rd :: x64Scratch := by
  intro r hr
  dsimp only [opBinClobRegs, opBinCoreClobRegs] at hr
  split at hr
  · simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self
  · simp only [List.mem_cons, List.mem_append] at hr
    rcases hr with rfl | hr10 | hr11
    · exact List.mem_cons_self
    · cases pa <;> cases pb <;> simp at hr10
      · rcases hr10 with ⟨_, rfl⟩; simp [x64Scratch]
      · rcases hr10 with ⟨_, rfl⟩; simp [x64Scratch]
    · split at hr11 <;> simp at hr11; subst hr11; simp [x64Scratch]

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
  split
  · simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.append (wp_optMovW w s rd ra hra) ?_
    rintro s1 ⟨hrd1, hr1, hm1, hz1, _⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_imm_z w k s1 rd cb)) ?_
    rintro s2 ⟨rv, st, hrv, hrvz, halu, rfl⟩
    refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
      hm1, x64_frame_of_eq ?_ hz1 (updFlags_maskAll _ _), fun _ hw => by
      rw [Reg64s.get64_set64_same, hrvz hw, hrd1]⟩, fun _ => by simpa [hrd1] using halu⟩
    intro r hr; simp only [List.mem_singleton] at hr
    rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr]
  · simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 (cb.setWidth 64))) ?_
    rintro s1 rfl
    have hra1 : ((s.regs.set64 .r10 (cb.setWidth 64)).get64 ra).setWidth w.bits = va := by
      rw [Reg64s.get64_set64_of_ne _ .r10 ra _ hra10.symm, hra]
    refine Program.wp.append
      (wp_optMovW w { s with regs := s.regs.set64 .r10 (cb.setWidth 64) } rd ra hra1) ?_
    rintro s2 ⟨hrd2, hr2, hm2, hz2, _⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k s2 rd .r10)) ?_
    rintro s3 ⟨rv, st, hrv, hrvz, halu, rfl⟩
    have h10 : (s2.regs.get64 .r10).setWidth w.bits = cb := by
      rw [hr2 .r10 hrd10.symm, Reg64s.get64_set64_same, setWidth_64_setWidth]
    refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd2, h10]),
      hm2, x64_frame_of_eq ?_ hz2 (updFlags_maskAll _ _), fun _ hw => by
      rw [Reg64s.get64_set64_same, hrvz hw, hrd2, h10]⟩, fun _ => by simpa [hrd2, h10] using halu⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1), hr2 r hr.1,
      Reg64s.get64_set64_of_ne _ .r10 r _ (Ne.symm hr.2)]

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
  refine Program.wp.append (wp_optMovW w s rd ra hra) ?_
  rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
  cases isInc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_decW_z w s1 rd)) ?_
    rintro s2 ⟨rv, st, hrv, hrvz, hzf, hcf, rfl⟩
    refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
      hm1, x64_frame_of_eq ?_ hz1 (updFlags_maskDecInc (by rw [hcf, hst1])), fun _ hw => by
      rw [Reg64s.get64_set64_same, hrvz hw, hrd1]⟩, fun _ => by
      rcases hk with rfl | rfl <;> simp only [AluFlagOk] <;> simpa [hrd1] using hzf⟩
    intro r hr; simp only [List.mem_singleton] at hr
    rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr]
  · simp only [↓reduceIte]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_incW_z w s1 rd)) ?_
    rintro s2 ⟨rv, st, hrv, hrvz, hzf, hcf, rfl⟩
    refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
      hm1, x64_frame_of_eq ?_ hz1 (updFlags_maskDecInc (by rw [hcf, hst1])), fun _ hw => by
      rw [Reg64s.get64_set64_same, hrvz hw, hrd1]⟩, fun _ => by
      rcases hk with rfl | rfl <;> simp only [AluFlagOk] <;> simpa [hrd1] using hzf⟩
    intro r hr; simp only [List.mem_singleton] at hr
    rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr]

private theorem opBin_leaImm_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask}
    (hlea : opBinLeaImm? w k ra cb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va cb) clob s) E s := by
  unfold opBinLeaImm? at hlea
  split at hlea
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    let lw : Width := if w == .W64 then .W64 else .W32
    have hlw : lw = .W32 ∨ lw = .W64 := by cases w <;> simp [lw]
    have hle : w.bits ≤ lw.bits := by cases w <;> decide
    have hlow : ∀ (rv : BitVec 64) (off : Int64),
        rv.setWidth lw.bits = (s.regs.get64 ra).setWidth lw.bits + off.toBitVec.setWidth lw.bits →
        rv.setWidth w.bits = va + off.toBitVec.setWidth w.bits := by
      intro rv off hrv
      calc rv.setWidth w.bits
        _ = (rv.setWidth lw.bits).setWidth w.bits := (BitVec.setWidth_setWidth_of_le rv hle).symm
        _ = ((s.regs.get64 ra).setWidth lw.bits +
              off.toBitVec.setWidth lw.bits).setWidth w.bits := by
          rw [hrv]
        _ = ((s.regs.get64 ra).setWidth lw.bits).setWidth w.bits +
            (off.toBitVec.setWidth lw.bits).setWidth w.bits := setWidth_add_le hle _ _
        _ = va + off.toBitVec.setWidth w.bits := by
          rw [BitVec.setWidth_setWidth_of_le _ hle, BitVec.setWidth_setWidth_of_le _ hle, hra]
    rcases hcond.2 with rfl | rfl
    · by_cases hfits : fitsImm32 (cb.signExtend 64) = true
      · simp only [beq_self_eq_true, ↓reduceIte, hfits, Option.some.injEq, Prod.mk.injEq] at hlea
        rcases hlea with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hoff : (Int64.ofBitVec (cb.signExtend 64)).toBitVec.setWidth w.bits = cb := by
          rw [Int64.toBitVec_ofBitVec, ← BitVec.truncate_eq_setWidth]
          exact truncate_signExtend_64 (width_bits_le_64 w) cb
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaDisp_z lw hlw s rd ra _)) ?_
        rintro s' ⟨rv, hrv, hrvz, rfl⟩
        exact ⟨opBinPostZ_of_set64 (by rw [hlow rv _ hrv, hoff]; rfl)
          (fun _ hw => by subst hw; have h32 : lw = .W32 := rfl; rw [hrvz h32, h32, hra, hoff]; rfl)
          (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩
      · simp [hfits] at hlea
    · by_cases hfits : fitsImm32 ((-cb).signExtend 64) = true
      · have hne : (AluBinKind.sub == AluBinKind.add) = false := rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hfits,
          Option.some.injEq, Prod.mk.injEq] at hlea
        rcases hlea with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hoff : (Int64.ofBitVec ((-cb).signExtend 64)).toBitVec.setWidth w.bits = -cb := by
          rw [Int64.toBitVec_ofBitVec, ← BitVec.truncate_eq_setWidth]
          exact truncate_signExtend_64 (width_bits_le_64 w) (-cb)
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaDisp_z lw hlw s rd ra _)) ?_
        rintro s' ⟨rv, hrv, hrvz, rfl⟩
        exact ⟨opBinPostZ_of_set64
          (by rw [hlow rv _ hrv, hoff, AluBinKind.eval, BitVec.sub_eq_add_neg])
          (fun _ hw => by
            subst hw; have h32 : lw = .W32 := rfl
            rw [hrvz h32, h32, hra, hoff, AluBinKind.eval, BitVec.sub_eq_add_neg])
          (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩
      · have hne : (AluBinKind.sub == AluBinKind.add) = false := rfl
        simp [hne, hfits] at hlea
  · simp at hlea

private theorem opBin_leaReg_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rb rd : Reg64) (va vb : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask}
    (hlea : opBinLeaReg? w k ra rb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va)
    (hrb : (s.regs.get64 rb).setWidth w.bits = vb) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) clob s) E s := by
  unfold opBinLeaReg? at hlea
  split at hlea
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff, beq_iff_eq] at hcond
    have hk : k = .add := hcond.1.1.1
    subst hk
    have hw3264 : w = .W32 ∨ w = .W64 := hcond.1.1.2
    split at hlea
    · simp only [Option.some.injEq, Prod.mk.injEq] at hlea
      rcases hlea with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaSIB_z w hw3264 s rd ra rb)) ?_
      rintro s' ⟨rv, hrv, hrvz, rfl⟩
      exact ⟨opBinPostZ_of_set64 (by rw [hrv, hra, hrb]; rfl)
        (fun _ hw => by rw [hrvz hw, hra, hrb]; rfl) (updFlags_of_status_eq rfl _),
        fun h => absurd rfl h⟩
    · split at hlea
      · simp only [Option.some.injEq, Prod.mk.injEq] at hlea
        rcases hlea with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaSIB_z w hw3264 s rd rb ra)) ?_
        rintro s' ⟨rv, hrv, hrvz, rfl⟩
        exact ⟨opBinPostZ_of_set64 (by rw [hrv, hra, hrb, BitVec.add_comm]; rfl)
          (fun _ hw => by rw [hrvz hw, hra, hrb, BitVec.add_comm]; rfl)
          (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩
      · simp at hlea
  · simp at hlea

private theorem opBin_disp_spec [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (rd rb : Reg64) (off : Int64) (va vb : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hwf : ((w == .W32 || w == .W64) && fitsImm32 off.toBitVec) = true)
    (heqv : (s.regs.get64 rb).setWidth w.bits + off.toBitVec.setWidth w.bits = k.eval va vb)
    (hc_eq : c = [x64InsI w (.lea (regW w rd) (atDisp rb off))]) (hcl : clob = maskNone) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ [rd] z32 w k rd (k.eval va vb) clob s) E s := by
  subst hc_eq; subst hcl
  simp only [emitClean_cons, emitClean_nil]
  have hw3264 : w = .W32 ∨ w = .W64 := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff] at hwf; exact hwf.1
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_leaDisp_z w hw3264 s rd rb off)) ?_
  rintro s' ⟨rv, hrv, hrvz, rfl⟩
  exact ⟨opBinPostZ_of_set64 (by rw [hrv, heqv]) (fun _ hw => by rw [hrvz hw, heqv])
    (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩

private theorem mask8_32_lsb :
    ∀ i : Fin 32, (0xff#32 : BitVec 32).getLsbD i.val = decide (i.val < 8) := by decide
private theorem mask8_64_lsb :
    ∀ i : Fin 64, (0xff#64 : BitVec 64).getLsbD i.val = decide (i.val < 8) := by decide
private theorem mask16_32_lsb :
    ∀ i : Fin 32, (0xffff#32 : BitVec 32).getLsbD i.val = decide (i.val < 16) := by decide
private theorem mask16_64_lsb :
    ∀ i : Fin 64, (0xffff#64 : BitVec 64).getLsbD i.val = decide (i.val < 16) := by decide
private theorem mask32_64_lsb :
    ∀ i : Fin 64, (0xffffffff#64 : BitVec 64).getLsbD i.val = decide (i.val < 32) := by decide

private theorem setWidth_8_64_and (w : Width) (hw : w = .W32 ∨ w = .W64) (va : BitVec w.bits) :
    ((va.setWidth 8).setWidth 64).setWidth w.bits = va &&& (0xff#w.bits) ∧
      (w = .W32 → (va.setWidth 8).setWidth 64 = (va &&& 0xff#w.bits).setWidth 64) := by
  rcases hw with rfl | rfl
  · refine ⟨?_, fun _ => ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, mask8_32_lsb ⟨i, hi⟩]
      by_cases h8 : i < 8 <;> simp [BitVec.getLsbD_setWidth, hi, h8]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true,
        Bool.true_and]
      by_cases h32 : i < 32
      · rw [mask8_32_lsb ⟨i, h32⟩]
        by_cases h8 : i < 8 <;> simp [h32, h8]
      · rw [BitVec.getLsbD_of_ge va i (by simp [Width.bits]; omega),
          BitVec.getLsbD_of_ge _ i (by omega)]
        simp [show ¬(i < 8) by omega]
  · refine ⟨?_, fun h => by cases h⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, mask8_64_lsb ⟨i, hi⟩]
    by_cases h8 : i < 8 <;> simp [BitVec.getLsbD_setWidth, hi, h8]

private theorem setWidth_16_64_and (w : Width) (hw : w = .W32 ∨ w = .W64) (va : BitVec w.bits) :
    ((va.setWidth 16).setWidth 64).setWidth w.bits = va &&& (0xffff#w.bits) ∧
      (w = .W32 → (va.setWidth 16).setWidth 64 = (va &&& 0xffff#w.bits).setWidth 64) := by
  rcases hw with rfl | rfl
  · refine ⟨?_, fun _ => ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, mask16_32_lsb ⟨i, hi⟩]
      by_cases h16 : i < 16 <;> simp [BitVec.getLsbD_setWidth, hi, h16]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true,
        Bool.true_and]
      by_cases h32 : i < 32
      · rw [mask16_32_lsb ⟨i, h32⟩]
        by_cases h16 : i < 16 <;> simp [h32, h16]
      · rw [BitVec.getLsbD_of_ge va i (by simp [Width.bits]; omega),
          BitVec.getLsbD_of_ge _ i (by omega)]
        simp [show ¬(i < 16) by omega]
  · refine ⟨?_, fun h => by cases h⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, mask16_64_lsb ⟨i, hi⟩]
    by_cases h16 : i < 16 <;> simp [BitVec.getLsbD_setWidth, hi, h16]

private theorem zeroExtend_32_64_and (va : BitVec 64) :
    (va.setWidth 32).zeroExtend 64 = va &&& 0xffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_and, mask32_64_lsb ⟨i, hi⟩]
  by_cases h32 : i < 32 <;> simp [BitVec.getLsbD_setWidth, hi, h32]

private theorem allOnes_sub_eq_not (n : Nat) (x : BitVec n) : ~~~0#n - x = ~~~x := by
  apply BitVec.eq_of_toNat_eq
  have hlt : x.toNat < 2 ^ n := x.isLt
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_zero, BitVec.toNat_not]
  rw [show 2 ^ n - x.toNat + (2 ^ n - 1 - 0) = 2 ^ n + (2 ^ n - 1 - x.toNat) by omega]
  rw [Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (by omega)

private theorem opBin_andMask_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va : BitVec w.bits) (s : MachineData)
    {c : List Instr} {clob : FlagMask}
    (hz32 : z32 = true → w = .W32)
    (hm : opBinAndMask? w k ra cb rd = some (c, clob))
    (hra : (s.regs.get64 ra).setWidth w.bits = va) :
    _root_.Program.wp (emitClean c) (OpBinPostAluZ [rd] z32 w k rd (k.eval va cb) clob s) E s := by
  unfold opBinAndMask? at hm
  split at hm
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_width_iff, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, hw3264⟩
    split at hm
    · rename_i hff
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      have hff' := beq_iff_eq.mp hff; subst hff'
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movzx8 s rd ra)) ?_
      rintro s' rfl
      have hva : (s.regs.get64 ra).setWidth 8 = va.setWidth 8 := by
        rw [← hra, BitVec.setWidth_setWidth_of_le _ (by rcases hw3264 with rfl | rfl <;> decide)]
      obtain ⟨h1, h2⟩ := setWidth_8_64_and w hw3264 va
      exact ⟨opBinPostZ_of_set64 (by rw [hva, h1]; rfl)
        (fun hz hw => by rw [hva, h2 hw]; rfl) (updFlags_of_status_eq rfl _),
        fun h => absurd rfl h⟩
    · split at hm
      · rename_i hffff
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        have hffff' := beq_iff_eq.mp hffff; subst hffff'
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movzx16 s rd ra)) ?_
        rintro s' rfl
        have hva : (s.regs.get64 ra).setWidth 16 = va.setWidth 16 := by
          rw [← hra, BitVec.setWidth_setWidth_of_le _ (by rcases hw3264 with rfl | rfl <;> decide)]
        obtain ⟨h1, h2⟩ := setWidth_16_64_and w hw3264 va
        exact ⟨opBinPostZ_of_set64 (by rw [hva, h1]; rfl)
          (fun hz hw => by rw [hva, h2 hw]; rfl) (updFlags_of_status_eq rfl _),
          fun h => absurd rfl h⟩
      · split at hm
        · rename_i h32m
          simp only [Bool.and_eq_true, beq_width_iff, beq_iff_eq] at h32m
          rcases h32m with ⟨rfl, hcb⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          have hcb64 : cb = 0xffffffff#64 := by simpa [BitVec.setWidth_eq] using hcb
          subst hcb64
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movlD s rd ra)) ?_
          rintro s' rfl
          have h64 : (s.regs.get64 ra) = va := by simpa [BitVec.setWidth_eq] using hra
          exact ⟨opBinPostZ_of_set64 (by rw [h64, zeroExtend_32_64_and]; rfl)
            (fun hz hw => by cases hw) (updFlags_of_status_eq rfl _),
            fun h => absurd rfl h⟩
        · simp at hm
  · simp at hm

private theorem opBin_immFb_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (ra rd : Reg64) (cb va' : BitVec w.bits)
    {c : List Instr} {clob : FlagMask} (s : MachineData)
    (hz32 : z32 = true → w = .W32)
    (hrd : rd ∉ x64Scratch) (hra_sc : ra ∉ x64Scratch)
    (hra : (s.regs.get64 ra).setWidth w.bits = va')
    (hm : some ((opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
        opBinAndMask? w k ra cb rd).getD
      (if w != .W64 || fitsImm32 (cb.setWidth 64) then
        ((if ra == rd then [] else [movWI w rd ra]) ++ [aluBinI w k rd (immBitsOp w cb)],
          maskAll)
      else
        ([moviI .r10 (cb.setWidth 64)] ++ (if ra == rd then [] else [movWI w rd ra]) ++
          [aluBinI w k rd (.reg (regW w .r10))], maskAll))) = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (if regImmUsesR10 w k ra cb rd then [rd, .r10] else [rd])
        z32 w k rd (k.eval va' cb) clob s) E s := by
  simp only [Option.some.injEq] at hm
  cases hlea : opBinLeaImm? w k ra cb rd with
  | some res =>
    rw [hlea] at hm; change res = (c, clob) at hm; subst res
    have hnone : regImmUsesR10 w k ra cb rd = false := by
      simp [regImmUsesR10, hlea, Option.or]
    rw [hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact opBin_leaImm_z z32 w k ra rd cb va' s hlea hra
  | none =>
    rw [hlea] at hm
    cases hmul : opBinLeaMul? w k ra cb rd with
    | some res =>
      rw [hmul] at hm; change res = (c, clob) at hm; subst res
      have hkmul := opBinLeaMul_isMul hmul
      have hnone : regImmUsesR10 w k ra cb rd = false := by
        simp [regImmUsesR10, hlea, hmul, Option.or]
      rw [hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine Program.wp.mono (opBin_leaMul_z z32 w k ra rd cb va' s hmul hra) ?_
      rintro s' hpost; exact ⟨hpost, fun _ => by subst hkmul; trivial⟩
    | none =>
      rw [hmul] at hm
      cases hand : opBinAndMask? w k ra cb rd with
      | some res =>
        rw [hand] at hm
        have h1 : (none <|> (none : Option (List Instr × FlagMask)) <|> some res) = some res := rfl
        rw [h1] at hm; change res = (c, clob) at hm; subst res
        have hnone : regImmUsesR10 w k ra cb rd = false := by
          simp [regImmUsesR10, hlea, hmul, hand, Option.or]
        rw [hnone]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact opBin_andMask_z z32 w k ra rd cb va' s hz32 hand hra
      | none =>
        rw [hand] at hm
        have h1 : (none <|> (none : Option (List Instr × FlagMask)) <|> none) = none := rfl
        rw [h1, Option.getD_none] at hm
        have hru : regImmUsesR10 w k ra cb rd = !(w != .W64 || fitsImm32 (cb.setWidth 64)) := by
          simp [regImmUsesR10, hlea, hmul, hand, Option.or]
        rw [hru]
        have hpair := @opBin_regImm_z _ E z32 w k ra rd cb va' s hrd hra_sc hra
        dsimp +zetaHave only at hpair; rw [hm] at hpair
        by_cases hcond : (w != .W64 || fitsImm32 (cb.setWidth 64)) = true
        · simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpair ⊢
          exact hpair
        · simp only [hcond, Bool.not_false, ↓reduceIte] at hpair ⊢
          exact hpair

private theorem mem_opBinCoreClobRegs_rd {w : Width} {k : AluBinKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} :
    rd ∈ opBinCoreClobRegs w k pa pb rd := List.mem_cons_self

private theorem opBin_core_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) (rd : Reg64) (s : MachineData) (hz32 : z32 = true → w = .W32)
    (hrd : rd ∉ x64Scratch)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (va vb : BitVec w.bits)
    {c : List Instr} {clob : FlagMask}
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hm : opBinIns w k pa pb rd .default = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (opBinCoreClobRegs w k pa pb rd) z32 w k rd (k.eval va vb) clob s) E s := by
  have wk_rd : ∀ {v} {c' : List Directive} {cl'},
      _root_.Program.wp c' (OpBinPostAluZ [rd] z32 w k rd v cl' s) E s →
      _root_.Program.wp c'
        (OpBinPostAluZ (opBinCoreClobRegs w k pa pb rd) z32 w k rd v cl' s) E s :=
    fun hw => Program.wp.mono hw fun _ h =>
      opBinPostAluZ_weaken (fun _ hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact mem_opBinCoreClobRegs_rd) h
  unfold opBinIns at hm; dsimp +zetaHave only at hm
  cases pa <;> cases pb <;> simp only at hm <;> try contradiction
  · rename_i ra rb; have hra := hpa.2; have hrb := hpb.2
    by_cases h1 : ra == rd
    · have h1eq := (beq_reg64_iff ra rd).1 h1; subst ra
      simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp only [emitClean_cons, emitClean_nil]
      refine wk_rd (Program.wp.mono (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k s rd rb)) ?_)
      rintro s' ⟨rv, st, hrv, hrvz, halu, rfl⟩
      exact ⟨opBinPostZ_of_set64 (by rw [hrv, hra, hrb]) (fun _ hw => by rw [hrvz hw, hra, hrb])
        (updFlags_maskAll _ _), fun _ => by simpa [hra, hrb] using halu⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm
      by_cases h2 : k.isComm && (rb == rd)
      · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        simp only [Bool.and_eq_true, beq_reg64_iff] at h2
        rcases h2 with ⟨hcomm, hrb_eq⟩; subst rb
        refine wk_rd (Program.wp.mono (Directive.FallsTo.wp
          (fallsTo_aluBinIns_reg_z w k s rd ra)) ?_)
        rintro s' ⟨rv, st, hrv, hrvz, halu, rfl⟩
        exact ⟨opBinPostZ_of_set64 (by rw [hrv, hrb, hra, AluBinKind.comm_eq hcomm])
          (fun _ hw => by rw [hrvz hw, hrb, hra, AluBinKind.comm_eq hcomm])
          (updFlags_maskAll _ _), fun _ => by
            simpa [hrb, hra, AluBinKind.comm_eq hcomm] using halu⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases h3 : (k == .sub) && (rb == rd)
        · simp only [h3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          have h3' : k = .sub ∧ rb = rd := by cases k <;> simp_all [beq_reg64_iff]
          rcases h3' with ⟨rfl, rfl⟩
          have hra_ne : ra ≠ rb := fun h => h1 ((beq_reg64_iff ra rb).2 h)
          refine wk_rd (Program.wp.cons (Directive.FallsTo.wp (fallsTo_negW w s rb)) ?_)
          rintro s1 ⟨rv1, st1, hrv1, rfl⟩
          refine Program.wp.mono
            (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w .add _ rb ra)) ?_
          rintro s2 ⟨rv2, st2, hrv2, hrv2z, halu, rfl⟩
          have hres : rv2.setWidth w.bits = va - vb := by
            rw [hrv2, Reg64s.get64_set64_same, hrv1, hrb,
              Reg64s.get64_set64_of_ne _ rb ra _ hra_ne.symm, hra, AluBinKind.eval,
              BitVec.add_comm, ← BitVec.sub_eq_add_neg]
          have hadd : rv1.setWidth w.bits +
              ((s.regs.set64 rb rv1).get64 ra).setWidth w.bits = va - vb := by
            rw [hrv1, hrb, Reg64s.get64_set64_of_ne _ rb ra _ hra_ne.symm, hra,
              BitVec.add_comm, ← BitVec.sub_eq_add_neg]
          refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same]; exact hres),
            rfl, x64_frame_of_eq (fun r hr => by
              simp only [List.mem_singleton] at hr; simp [hr])
            rfl (updFlags_maskAll _ _), fun _ hw => by
            rw [Reg64s.get64_set64_same, hrv2z hw, ← hrv2, hres]; rfl⟩, fun _ => by
            simp only [AluFlagOk, AluBinKind.eval] at halu ⊢
            simp only [Reg64s.get64_set64_same] at halu
            simp only [hadd] at halu; exact halu⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hm
          cases hlea : opBinLeaReg? w k ra rb rd with
          | some res =>
            rw [hlea] at hm; simp only [Option.some.injEq] at hm; subst res
            exact wk_rd (opBin_leaReg_z z32 w k ra rb rd va vb s hlea hra hrb)
          | none =>
            rw [hlea] at hm; dsimp only at hm
            by_cases h4 : rb != rd
            · simp only [h4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              have hrb_ne := (bne_reg64_iff rb rd).1 h4
              refine wk_rd (Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s rd ra)) ?_)
              rintro s1 rfl
              refine Program.wp.mono
                (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k _ rd rb)) ?_
              rintro s2 ⟨rv2, st2, hrv2, hrv2z, halu, rfl⟩
              have hres : rv2.setWidth w.bits = k.eval va vb := by
                rw [hrv2, Reg64s.get64_set64_same, setWidth_movWVal, hra,
                  Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm, hrb]
              refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same]; exact hres),
                rfl, x64_frame_of_eq (fun r hr => by
                  simp only [List.mem_singleton] at hr; simp [hr])
                rfl (updFlags_maskAll _ _), fun _ hw => by
                rw [Reg64s.get64_set64_same, hrv2z hw, Reg64s.get64_set64_same,
                  setWidth_movWVal, hra, Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm,
                  hrb]⟩, fun _ => by
                rw [Reg64s.get64_set64_same, setWidth_movWVal, hra,
                  Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm, hrb] at halu
                exact halu⟩
            · simp only [h4, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              simp only [emitClean_cons, emitClean_nil]
              have hrbeq : (rb == rd) = true := by
                cases hbb : (rb == rd) <;> simp_all [bne]
              have hr11 : opBinUsesR11 w k (.gpr ra) (.gpr rb) rd = true := by
                simp only [opBinUsesR11]
                cases hbb : (ra == rd) <;> simp_all [bne]
              have hclob_eq : opBinCoreClobRegs w k (.gpr ra) (.gpr rb) rd = [rd, .r11] := by
                simp [opBinCoreClobRegs, hr11]
              rw [hclob_eq]
              have hrb11 := (ne_of_not_mem_x64Scratch (hargs rb (by simp [PArg.gprs]))).2
              refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s .r11 ra)) ?_
              rintro s1 rfl
              refine Program.wp.cons
                (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w k _ .r11 rb)) ?_
              rintro s2 ⟨rv2, st2, hrv2, _, halu, rfl⟩
              refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) ?_
              rintro s3 rfl
              have h11 : (rv2.setWidth w.bits) = k.eval va vb := by
                rw [hrv2, Reg64s.get64_set64_same, setWidth_movWVal, hra,
                  Reg64s.get64_set64_of_ne _ .r11 rb _ hrb11.symm, hrb]
              refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by
                  rw [Reg64s.get64_set64_same, setWidth_movWVal,
                    Reg64s.get64_set64_same, h11]),
                rfl, x64_frame_of_eq (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr;
                    simp [hr.1, hr.2])
                rfl (updFlags_maskAll _ _), fun _ hw => by
                subst hw; dsimp only [movWVal]
                rw [Reg64s.get64_set64_same, Reg64s.get64_set64_same, h11]⟩,
                fun _ => by
                  rw [Reg64s.get64_set64_same, setWidth_movWVal, hra,
                    Reg64s.get64_set64_of_ne _ .r11 rb _ hrb11.symm, hrb] at halu
                  exact halu⟩
  · rename_i ra cb; rcases hpb with rfl
    have hclob_eq : opBinCoreClobRegs w k (.gpr ra) (.imm cb) rd =
        if regImmUsesR10 w k ra cb rd then [rd, .r10] else [rd] := by
      simp only [opBinCoreClobRegs, opBinUsesR11]
      split <;> rfl
    rw [hclob_eq]
    exact opBin_immFb_z z32 w k ra rd cb va s hz32 hrd (hargs ra (by simp [PArg.gprs])) hpa.2 hm
  · rename_i ca rb; rcases hpa with rfl; have hrb := hpb.2
    split at hm
    · rename_i hsub0
      have hsub0' : k = .sub ∧ ca = 0#w.bits := by cases k <;> simp_all [beq_iff_eq]
      rcases hsub0' with ⟨rfl, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      rw [AluBinKind.eval, BitVec.zero_sub]
      refine wk_rd (Program.wp.append (wp_optMovW w s rd rb hrb) ?_)
      rintro s1 ⟨hrd1, hr1, hm1, hz1, _⟩
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negW_z w s1 rd)) ?_
      rintro s2 ⟨rv, st, hrv, hrvz, hzf, rfl⟩
      refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
        hm1, x64_frame_of_eq (fun r hr => by
          simp only [List.mem_singleton] at hr
          rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr])
        hz1 (updFlags_maskAll _ _), fun _ hw => by
        rw [Reg64s.get64_set64_same, hrvz hw, hrd1]⟩, fun _ => by
        simpa [AluFlagOk, hrd1] using hzf⟩
    · split at hm
      · rename_i hsub1
        have hsub1' : k = .sub ∧ ca = ~~~0#w.bits := by cases k <;> simp_all [beq_iff_eq]
        rcases hsub1' with ⟨rfl, rfl⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
        simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
        rw [AluBinKind.eval, allOnes_sub_eq_not]
        refine wk_rd (Program.wp.append (wp_optMovW w s rd rb hrb) ?_)
        rintro s1 ⟨hrd1, hr1, hm1, hz1, hst1⟩
        refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_notW_z w s1 rd)) ?_
        rintro s2 ⟨rv, hrv, hrvz, rfl⟩
        refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv, hrd1]),
          hm1, x64_frame_of_eq (fun r hr => by
            simp only [List.mem_singleton] at hr
            rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr), hr1 r hr])
          hz1 (updFlags_of_status_eq hst1 _), fun _ hw => by
          rw [Reg64s.get64_set64_same, hrvz hw, hrd1]⟩, fun h => absurd rfl h⟩
      · split at hm
        · rename_i hcomm
          rw [AluBinKind.comm_eq hcomm]
          have hr11 : opBinUsesR11 w k (.imm ca) (.gpr rb) rd = false := by
            have hk_ne : k ≠ .sub := fun h => by subst h; cases hcomm
            simp [opBinUsesR11, hk_ne]
          have hclob_eq : opBinCoreClobRegs w k (.imm ca) (.gpr rb) rd =
              if regImmUsesR10 w k rb ca rd then [rd, .r10] else [rd] := by
            simp only [opBinCoreClobRegs, hr11, hcomm, Bool.true_and, Bool.false_eq_true,
              ↓reduceIte, List.append_nil]
            split <;> rfl
          rw [hclob_eq]
          exact opBin_immFb_z z32 w k rb rd ca vb s hz32 hrd (hargs rb (by simp [PArg.gprs])) hrb hm
        · rename_i hnot0 hnot1 hnotcomm
          have hk : k = .sub := by cases k <;> simp_all [AluBinKind.isComm]
          subst hk
          split at hm
          · rename_i hne
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            have hrb_ne := (bne_reg64_iff rb rd).1 hne
            refine wk_rd
              (Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_)
            rintro s1 rfl
            refine Program.wp.mono
              (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w .sub _ rd rb)) ?_
            rintro s2 ⟨rv2, st2, hrv2, hrv2z, halu, rfl⟩
            have hrd_c : (({ s with regs := s.regs.set64 rd (ca.setWidth 64) } :
                MachineData).regs.get64 rd).setWidth w.bits = ca := by
              rw [Reg64s.get64_set64_same, setWidth_64_setWidth]
            have hrb_v : (({ s with regs := s.regs.set64 rd (ca.setWidth 64) } :
                MachineData).regs.get64 rb).setWidth w.bits = vb := by
              rw [Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm, hrb]
            refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by
                rw [Reg64s.get64_set64_same, hrv2, hrd_c, hrb_v]),
              rfl, x64_frame_of_eq (fun r hr => by
                simp only [List.mem_singleton] at hr
                rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr),
                  Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr)])
              rfl (updFlags_maskAll _ _), fun _ hw => by
              rw [Reg64s.get64_set64_same, hrv2z hw, hrd_c, hrb_v]⟩,
              fun _ => by
                simp only [AluFlagOk, AluBinKind.eval] at halu ⊢
                rw [Reg64s.get64_set64_same, setWidth_64_setWidth,
                  Reg64s.get64_set64_of_ne _ rd rb _ hrb_ne.symm, hrb] at halu
                exact halu⟩
          · rename_i hne
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
            simp only [emitClean_cons, emitClean_nil]
            have hr11 : opBinUsesR11 w .sub (.imm ca) (.gpr rb) rd = true := by
              simp only [opBinUsesR11]
              simp_all [bne]
            have hclob_eq : opBinCoreClobRegs w .sub (.imm ca) (.gpr rb) rd = [rd, .r11] := by
              simp [opBinCoreClobRegs, AluBinKind.isComm, hr11]
            rw [hclob_eq]
            have hrb11 := (ne_of_not_mem_x64Scratch (hargs rb (by simp [PArg.gprs]))).2
            refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 (ca.setWidth 64))) ?_
            rintro s1 rfl
            refine Program.wp.cons
              (Directive.FallsTo.wp (fallsTo_aluBinIns_reg_z w .sub _ .r11 rb)) ?_
            rintro s2 ⟨rv2, st2, hrv2, _, halu, rfl⟩
            refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) ?_
            rintro s3 rfl
            have h11 : rv2.setWidth w.bits = ca - vb := by
              rw [hrv2, Reg64s.get64_set64_same, setWidth_64_setWidth,
                Reg64s.get64_set64_of_ne _ .r11 rb _ hrb11.symm, hrb]; simp [AluBinKind.eval]
            refine ⟨⟨(GprHolds.bits_iff w _ _).2 (by
                rw [Reg64s.get64_set64_same, setWidth_movWVal, Reg64s.get64_set64_same, h11]
                simp [AluBinKind.eval]),
              rfl, x64_frame_of_eq (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr;
                  simp [hr.1, hr.2])
              rfl (updFlags_maskAll _ _), fun _ hw => by
              subst hw; dsimp only [movWVal]
              rw [Reg64s.get64_set64_same, Reg64s.get64_set64_same, h11]
              simp [AluBinKind.eval]⟩, fun _ => by
              simp only [AluFlagOk, AluBinKind.eval, Width.bits] at halu ⊢
              simp only [Reg64s.get64_set64_same, setWidth_64_setWidth,
                Reg64s.get64_set64_of_ne _ .r11 rb _ hrb11.symm, hrb] at halu
              exact halu⟩
  · rename_i ca cb; rcases hpa with rfl; rcases hpb with rfl
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
    simp only [emitClean_cons, emitClean_nil]
    refine wk_rd (Program.wp.mono
      (Directive.FallsTo.wp (fallsTo_moviD s rd ((k.eval ca cb).setWidth 64))) ?_)
    rintro s' rfl
    exact ⟨opBinPostZ_of_set64 (setWidth_64_setWidth w _) (fun _ _ => rfl)
      (updFlags_of_status_eq rfl _), fun h => absurd rfl h⟩

private theorem opBinIns_disp_nonAddSub (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (off : Int64)
    (hk1 : k ≠ .add) (hk2 : k ≠ .sub) :
    opBinIns w k pa pb rd (.disp off) = opBinIns w k pa pb rd .default := by
  cases k with
  | add => exact absurd rfl hk1
  | sub => exact absurd rfl hk2
  | _ =>
    unfold opBinIns; dsimp +zetaHave only
    by_cases hwf : ((w == .W32 || w == .W64) && fitsImm32 off.toBitVec) = true
    · simp only [hwf, ↓reduceIte]
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte]

private theorem opBinIns_decInc_nonAddSub (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64)
    (hk1 : k ≠ .add) (hk2 : k ≠ .sub) :
    opBinIns w k pa pb rd .decInc = opBinIns w k pa pb rd .default := by
  cases k with
  | add => exact absurd rfl hk1
  | sub => exact absurd rfl hk2
  | _ => unfold opBinIns; dsimp +zetaHave only

private theorem mem_opBinClobRegs_rd {w : Width} {k : AluBinKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint} :
    rd ∈ opBinClobRegs w k pa pb rd vh := by
  dsimp only [opBinClobRegs]; split <;> simp [opBinCoreClobRegs]

theorem opBin_scr_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (k : AluBinKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {vh : VariantHint} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits}
    {s : MachineData} (hz32 : z32 = true → w = .W32)
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpBinPostAluZ (opBinClobRegs w k pa pb rd vh) z32 w k rd (k.eval va vb) clob s) E s := by
  have wk_rd : ∀ {v} {c' : List Directive} {cl'},
      _root_.Program.wp c' (OpBinPostAluZ [rd] z32 w k rd v cl' s) E s →
      _root_.Program.wp c'
        (OpBinPostAluZ (opBinClobRegs w k pa pb rd vh) z32 w k rd v cl' s) E s :=
    fun hw => Program.wp.mono hw fun _ h =>
      opBinPostAluZ_weaken (fun _ hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact mem_opBinClobRegs_rd) h
  have wk_miss : ∀ (hd : opBinDispHit w k pa pb vh = false)
      (hi : opBinDecIncHit w k pa pb vh = false),
      _root_.Program.wp (emitClean c)
        (OpBinPostAluZ (opBinCoreClobRegs w k pa pb rd) z32 w k rd (k.eval va vb) clob s) E s →
      _root_.Program.wp (emitClean c)
        (OpBinPostAluZ (opBinClobRegs w k pa pb rd vh) z32 w k rd (k.eval va vb) clob s) E s := by
    intro hd hi hw
    rw [show opBinClobRegs w k pa pb rd vh = opBinCoreClobRegs w k pa pb rd by
      simp [opBinClobRegs, hd, hi]]
    exact hw
  cases vh with
  | default | adcx | adox | mulxFast | noFlags =>
    exact wk_miss rfl rfl (opBin_core_z z32 w k rd s hz32 hrd pa pb va vb hpa hpb hargs hc)
  | disp off =>
    have hi : opBinDecIncHit w k pa pb (.disp off) = false := rfl
    by_cases hwf : ((w == .W32 || w == .W64) && fitsImm32 off.toBitVec) = true
    · cases k with
      | add =>
        unfold opBinIns at hc; simp only [hwf, ↓reduceIte] at hc
        cases pa <;> cases pb <;>
          try exact wk_miss (by simp [opBinDispHit, hwf]) hi (by
            exact opBin_core_z z32 w .add rd s hz32 hrd _ _ _ _ hpa hpb hargs hc)
        · rename_i rb cb; rcases hpb with rfl
          by_cases hoff : (off.toBitVec.setWidth w.bits == cb) = true
          · simp only [hoff, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            exact wk_rd (opBin_disp_spec z32 w .add rd rb off va cb s hwf
              (by rw [hpa.2, beq_iff_eq.mp hoff]; rfl) hc.1.symm hc.2.symm)
          · simp only [hoff, Bool.false_eq_true, ↓reduceIte] at hc
            exact wk_miss (by simp [opBinDispHit, hwf, hoff]) hi
              (opBin_core_z z32 w .add rd s hz32 hrd (.gpr rb) (.imm cb) va cb hpa rfl hargs hc)
        · rename_i ca rb; rcases hpa with rfl
          by_cases hoff : (off.toBitVec.setWidth w.bits == ca) = true
          · simp only [hoff, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            exact wk_rd (opBin_disp_spec z32 w .add rd rb off ca vb s hwf
              (by rw [hpb.2, beq_iff_eq.mp hoff, AluBinKind.eval, BitVec.add_comm])
              hc.1.symm hc.2.symm)
          · simp only [hoff, Bool.false_eq_true, ↓reduceIte] at hc
            exact wk_miss (by simp [opBinDispHit, hwf, hoff]) hi
              (opBin_core_z z32 w .add rd s hz32 hrd (.imm ca) (.gpr rb) ca vb rfl hpb hargs hc)
      | sub =>
        unfold opBinIns at hc; simp only [hwf, ↓reduceIte] at hc
        cases pa <;> cases pb <;>
          try exact wk_miss (by simp [opBinDispHit, hwf]) hi (by
            exact opBin_core_z z32 w .sub rd s hz32 hrd _ _ _ _ hpa hpb hargs hc)
        rename_i rb cb; rcases hpb with rfl
        by_cases hoff : ((-off.toBitVec).setWidth w.bits == cb) = true
        · simp only [hoff, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          have hn : off.toBitVec.setWidth w.bits = -cb := by
            rw [← beq_iff_eq.mp hoff, setWidth_neg_le (width_bits_le_64 w), BitVec.neg_neg]
          exact wk_rd (opBin_disp_spec z32 w .sub rd rb off va cb s hwf
            (by rw [hpa.2, hn, AluBinKind.eval, BitVec.sub_eq_add_neg]) hc.1.symm hc.2.symm)
        · simp only [hoff, Bool.false_eq_true, ↓reduceIte] at hc
          exact wk_miss (by simp [opBinDispHit, hwf, hoff]) hi
            (opBin_core_z z32 w .sub rd s hz32 hrd (.gpr rb) (.imm cb) va cb hpa rfl hargs hc)
      | mul | and | or | xor =>
        rw [opBinIns_disp_nonAddSub w _ pa pb rd off (by decide) (by decide)] at hc
        exact wk_miss (by simp [opBinDispHit, hwf]) hi
          (opBin_core_z z32 w _ rd s hz32 hrd pa pb va vb hpa hpb hargs hc)
    · unfold opBinIns at hc; simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hc
      exact wk_miss (by simp [opBinDispHit, hwf]) hi
        (opBin_core_z z32 w k rd s hz32 hrd pa pb va vb hpa hpb hargs hc)
  | decInc =>
    have hd : opBinDispHit w k pa pb .decInc = false := rfl
    cases k with
    | add =>
      unfold opBinIns at hc; dsimp +zetaHave only at hc
      cases pa <;> cases pb <;>
        try exact wk_miss hd (by simp [opBinDecIncHit]) (by
          exact opBin_core_z z32 w .add rd s hz32 hrd _ _ _ _ hpa hpb hargs hc)
      · rename_i ra cb; rcases hpb with rfl
        by_cases h1 : (cb == 1#w.bits) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; rcases beq_iff_eq.mp h1 with rfl
          exact wk_rd (opBin_incDec_z z32 w .add (Or.inl rfl) true ra rd va s hpa.2)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
          by_cases h2 : (cb == -1#w.bits) = true
          · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
            rcases hc with ⟨rfl, rfl⟩; rcases beq_iff_eq.mp h2 with rfl
            exact wk_rd (by simpa [AluBinKind.eval, BitVec.sub_eq_add_neg] using
              opBin_incDec_z z32 w .add (Or.inl rfl) false ra rd va s hpa.2)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc
            exact wk_miss hd (by simp [opBinDecIncHit, h1, h2])
              (opBin_core_z z32 w .add rd s hz32 hrd (.gpr ra) (.imm cb) va cb hpa rfl hargs hc)
      · rename_i ca rb; rcases hpa with rfl
        by_cases h1 : (ca == 1#w.bits) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; rcases beq_iff_eq.mp h1 with rfl
          exact wk_rd (by simpa [AluBinKind.eval, BitVec.add_comm] using
            opBin_incDec_z z32 w .add (Or.inl rfl) true rb rd vb s hpb.2)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
          exact wk_miss hd (by simp [opBinDecIncHit, h1])
            (opBin_core_z z32 w .add rd s hz32 hrd (.imm ca) (.gpr rb) ca vb rfl hpb hargs hc)
    | sub =>
      unfold opBinIns at hc; dsimp +zetaHave only at hc
      cases pa <;> cases pb <;>
        try exact wk_miss hd (by simp [opBinDecIncHit]) (by
          exact opBin_core_z z32 w .sub rd s hz32 hrd _ _ _ _ hpa hpb hargs hc)
      rename_i ra cb; rcases hpb with rfl
      by_cases h1 : (cb == 1#w.bits) = true
      · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩; rcases beq_iff_eq.mp h1 with rfl
        exact wk_rd (opBin_incDec_z z32 w .sub (Or.inr rfl) false ra rd va s hpa.2)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases h2 : (cb == -1#w.bits) = true
        · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩; rcases beq_iff_eq.mp h2 with rfl
          exact wk_rd (by simpa [AluBinKind.eval, BitVec.sub_eq_add_neg, BitVec.neg_neg] using
            opBin_incDec_z z32 w .sub (Or.inr rfl) true ra rd va s hpa.2)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hc
          exact wk_miss hd (by simp [opBinDecIncHit, h1, h2])
            (opBin_core_z z32 w .sub rd s hz32 hrd (.gpr ra) (.imm cb) va cb hpa rfl hargs hc)
    | mul | and | or | xor =>
      rw [opBinIns_decInc_nonAddSub w _ pa pb rd (by decide) (by decide)] at hc
      exact wk_miss hd (by simp [opBinDecIncHit])
        (opBin_core_z z32 w _ rd s hz32 hrd pa pb va vb hpa hpb hargs hc)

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

theorem opBin_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (k : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd (k.eval va vb) clob s) E s :=
  Program.wp.mono (opBin_z false w k (fun h => by cases h) hc hrd hargs hpa hpb) fun _ h =>
    ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

theorem opBin_zero32_spec [Host] {E : Int64 → MachineData → Prop} (k : AluBinKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 32} {s : MachineData}
    (hc : opBinIns .W32 k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va)
    (hpb : x64Mach.PArgHolds s (.bits 32) pb vb) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd (k.eval va vb) clob s) E s :=
  Program.wp.mono (opBin_z true .W32 k (fun _ => rfl) hc hrd hargs hpa hpb) fun _ h =>
    ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, fun _ _ => h.1.2.2.2 rfl rfl⟩

theorem opBin_aluZero_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (k : AluBinKind)
    (hk : k ≠ .mul) (eqNe : Bool) (heq : eqNe = (k == .add || k == .sub))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hcl : clob ≠ maskNone)
    (hc : opBinIns w k pa pb rd vh = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (fun s' => OpPost1 (.bits w.bits) rd (k.eval va vb) clob s s' ∧
        (w = .W32 → x64Mach.getGpr s' rd = (k.eval va vb).setWidth 64) ∧
        FlagCmpOk x64Mach x64Gpr s' (k.eval va vb) 0#w.bits eqNe) E s := by
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by
    cases w <;> simp [Width.bits]
  refine Program.wp.mono
    (opBin_z (decide (w = .W32)) w k (fun h => of_decide_eq_true h) hc hrd hargs hpa hpb) ?_
  rintro s' ⟨hp, hflag⟩
  refine ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, fun hw => by subst hw; exact hp.2.2.2 rfl rfl, ?_⟩
  have hf := hflag hcl
  subst heq
  cases k with
  | mul => exact absurd rfl hk
  | add | sub => exact x64FlagCmpOk_of_zf hf
  | and | or | xor =>
    obtain ⟨af, hst⟩ := hf
    exact x64FlagCmpOk_of_testFlags hwn hst


/-! ## 3. Scratch-Constant-Aware (`Scr`) Memory & Core `opScr` Proofs -/

theorem scrOk_mono {scr : List (Reg64 × BitVec 64)} {s s' : MachineData}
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

theorem scrOk_kill {scr : List (Reg64 × BitVec 64)} {killed : List Reg64}
    {s s' : MachineData} (h : ScrOk x64Mach x64Scratch scr s)
    (heq : ∀ r ∈ x64Scratch, r ∉ killed → s'.regs.get64 r = s.regs.get64 r) :
    ScrOk x64Mach x64Scratch (x64ScrKill killed scr) s' := by
  rintro ⟨r, v⟩ hp
  simp only [x64ScrKill, List.mem_filter, Bool.not_eq_true'] at hp
  have hnot := not_mem_of_contains_reg64_false hp.2
  exact ⟨(h (r, v) hp.1).1, (heq r (h (r, v) hp.1).1 hnot).trans (h (r, v) hp.1).2⟩

private theorem scrOk_put {scr : List (Reg64 × BitVec 64)} {rx : Reg64} {c : BitVec 64}
    {s s' : MachineData} (h : ScrOk x64Mach x64Scratch scr s) (hrx : rx ∈ x64Scratch)
    (hval : s'.regs.get64 rx = c)
    (hother : ∀ r ∈ x64Scratch, r ≠ rx → s'.regs.get64 r = s.regs.get64 r) :
    ScrOk x64Mach x64Scratch (x64ScrPut rx c scr) s' := by
  rintro ⟨r, v⟩ hp
  simp only [x64ScrPut, List.mem_cons] at hp
  rcases hp with hp0 | hp
  · cases hp0; exact ⟨hrx, hval⟩
  · have hp' := List.mem_of_mem_take hp
    simp only [List.mem_filter] at hp'
    have hne : r ≠ rx := fun he => by
      have hbeq := (beq_reg64_iff r rx).2 he
      exact Bool.false_ne_true (by simpa [bne, hbeq] using hp'.2)
    exact ⟨(h (r, v) hp'.1).1, (hother r (h (r, v) hp'.1).1 hne).trans (h (r, v) hp'.1).2⟩

theorem x64ScrFind?_spec {c : BitVec 64} {scr : List (Reg64 × BitVec 64)} {r : Reg64}
    (h : x64ScrFind? c scr = some r) : (r, c) ∈ scr := by
  simp only [x64ScrFind?, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨r', v'⟩, hfind, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hv := List.find?_some hfind
  simp only [beq_iff_eq] at hv; subst hv; exact hmem

theorem wp_x64MovImmScr [Host] {E : Int64 → MachineData → Prop}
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
    rw [hf] at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    obtain ⟨hrsc, hrval⟩ := hscr _ (x64ScrFind?_spec hf)
    refine ⟨hrsc, _root_.Program.wp_nil ⟨hrval, scrOk_put hscr hrsc hrval fun _ _ _ => rfl,
      X64RegFrame.refl _ _, rfl, rfl, rfl⟩⟩
  | none =>
    rw [hf] at h; dsimp only at h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
    have hpk : x64ScrPick scr ∈ x64Scratch := by
      unfold x64ScrPick; split <;> first | (split <;> simp [x64Scratch]) | simp [x64Scratch]
    refine ⟨hpk, ?_⟩
    simp only [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s _ c)) ?_
    rintro s1 rfl
    refine ⟨Reg64s.get64_set64_same .., scrOk_put hscr hpk (Reg64s.get64_set64_same ..)
        (fun r _ hne => Reg64s.get64_set64_of_ne _ _ r _ hne.symm),
      X64RegFrame.of_set64 _ _ _ _, rfl, rfl, rfl⟩

theorem wp_movR11Scr [Host] {E : Int64 → MachineData → Prop}
    {scr0 : List (Reg64 × BitVec 64)} {c : BitVec 64} {s : MachineData}
    (hscr : ScrOk x64Mach x64Scratch scr0 s) :
    let mv := if scr0.any (fun p => p.1 == .r11 && p.2 == c) then [] else [moviI .r11 c]
    let scr1 := if scr0.any (fun p => p.1 == .r11 && p.2 == c) then scr0 else x64ScrPut .r11 c scr0
    _root_.Program.wp (emitClean mv) (fun s1 =>
      s1.regs.get64 .r11 = c ∧ ScrOk x64Mach x64Scratch scr1 s1 ∧
      X64RegFrame s s1 [.r11] ∧ s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s :=
        by
  intro mv scr1
  by_cases hany : scr0.any (fun p => p.1 == .r11 && p.2 == c) = true
  · simp only [mv, scr1, hany, ↓reduceIte, emitClean_nil]
    obtain ⟨p, hp, hcond⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_reg64_iff, beq_iff_eq] at hcond
    have hr11 : s.regs.get64 .r11 = c := by
      have hpv : x64Mach.getGpr s p.1 = p.2 := (hscr p hp).2
      dsimp only [x64Mach, Machine.getGpr] at hpv
      rw [← hcond.1, hpv, hcond.2]
    exact _root_.Program.wp_nil ⟨hr11, hscr, X64RegFrame.refl _ _, rfl, rfl, rfl⟩
  · simp only [mv, scr1, hany, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s .r11 c)) ?_
    rintro s1 rfl
    refine ⟨Reg64s.get64_set64_same s.regs .r11 c,
      scrOk_put hscr (by simp [x64Scratch]) (Reg64s.get64_set64_same s.regs .r11 c)
        (fun r _ hne => Reg64s.get64_set64_of_ne s.regs .r11 r c hne.symm),
      X64RegFrame.of_set64 _ .r11 _ _, rfl, rfl, rfl⟩

theorem wp_addrToExpr_scr [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (a : AddrArg Reg64) (ha : ∀ r ∈ a.regs, r ∉ x64Scratch) :
    _root_.Program.wp (addrToExpr a).1 (fun s' =>
      ((addrToExprIns a).1.isEmpty = true → s'.regs.get64 .r10 = s.regs.get64 .r10) ∧
      s'.regs.get64 .r11 = s.regs.get64 .r11 ∧
      (∀ r, r ≠ .r10 → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      (∀ (regs' : Reg64s),
        (∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
          regs'.get64 r = s'.regs.get64 r) →
        ∀ [Labels] (p : Std.Rco Int64),
          (@AddrExpr.interp _ ⟨.W64⟩ (addrToExpr a).2.1 regs' p).zeroExtend 64 =
            a.eval (s.regs.get64)) ∧
      x64Mach.UpdFlags x64CondReads s s' (addrToExpr a).2.2) E s := by
  have hbase := wp_addrToExpr (E := E) s s a ha fun _ _ => rfl
  cases hem : (addrToExprIns a).1.isEmpty with
  | false =>
    refine Program.wp.mono hbase fun s' ⟨h11, hr, hm, hz, haddr, hf⟩ =>
      ⟨(fun hc => by cases hc), h11, hr, hm, hz, (fun regs' hregs _ p => by
        simpa [hem] using haddr regs' (by simpa [hem] using hregs) p), hf⟩
  | true =>
    cases a with
    | imm _ => simp [addrToExprIns] at hem
    | baseDisp r off =>
      dsimp only [addrToExprIns] at hem
      split at hem
      · rename_i h0; have hoff := beq_iff_eq.mp h0; subst hoff
        simp only [addrToExpr, addrToExprIns, h0, ↓reduceIte, emitClean_nil]
        refine _root_.Program.wp_nil ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, ?_,
          updFlags_of_status_eq rfl _⟩
        intro regs' hregs _ p
        have hrr : regs'.get64 r = s.regs.get64 r := hregs r (by simp [AddrArg.regs])
        rw [atReg_interp, hrr]; simp [AddrArg.eval]
      · split at hem
        · rename_i hfit
          simp only [addrToExpr, addrToExprIns, hfit, ↓reduceIte]
          split
          · exact False.elim (by simp_all)
          · refine _root_.Program.wp_nil ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, ?_,
              updFlags_of_status_eq rfl _⟩
            intro regs' hregs _ p
            have hrr : regs'.get64 r = s.regs.get64 r := hregs r (by simp [AddrArg.regs])
            rw [AddrExpr.interp_base_disp, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, hrr]
            rfl
        · simp at hem
    | baseIdxDisp rb ri sc off =>
      dsimp only [addrToExprIns] at hem
      split at hem
      · rename_i h0
        simp only [addrToExpr, addrToExprIns, h0, ↓reduceIte, emitClean_nil]
        refine _root_.Program.wp_nil ⟨fun _ => rfl, rfl, fun _ _ => rfl, rfl, rfl, ?_,
          updFlags_of_status_eq rfl _⟩
        intro regs' hregs _ p
        have hrb : regs'.get64 rb = s.regs.get64 rb := hregs rb (by simp [AddrArg.regs])
        have hri : regs'.get64 ri = s.regs.get64 ri := hregs ri (by simp [AddrArg.regs])
        rw [atSIB_interp, hrb, hri]; rfl
      · simp at hem

private def loadTailDirScr (t : Ty) (rd : Reg64) (addr : AddrExpr) (dir : Directive) : Prop :=
  match t with
  | .bool | .bits 8 => dir = ins32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W8))
  | .bits 16 => dir = ins32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W16))
  | .bits 32 => dir = ins32 (.mov (.reg (d rd)) (.mem addr))
  | .bits 64 => dir = ins (.mov (.reg (q rd)) (.mem addr))
  | _ => False

private theorem wp_load_tail_scr [Host] {E : Int64 → MachineData → Prop} (s : MachineData) (t : Ty)
    (rd : Reg64) (addr : AddrExpr) (addrVal : BitVec 64) (v : Val t)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem t addrVal = some v)
    (dir : Directive) (hd : loadTailDirScr t rd addr dir) :
    _root_.Program.wp [dir] (fun s' =>
      AbiGprHolds (s'.regs.get64 rd) t v ∧
      (∀ r, r ≠ rd → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧ s'.status = s.status) E s := by
  cases t with
  | bool =>
    dsimp only [loadTailDirScr] at hd; subst hd
    obtain ⟨i, hi, h01, rfl⟩ := loadVal_bool_spec hlv
    refine _root_.Program.wp_singleton fun _ _ => ?_
    simp only [t_step_simp, MachineData.load, Effects.All_require_read_access, Width.bytes,
      haddr, hi]
    refine Or.inl ⟨trivial, ⟨?_, fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm,
      trivial, trivial, trivial⟩⟩
    simp only [AbiGprHolds, Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth]
    rcases h01 with rfl | rfl <;> rfl
  | bits n =>
    rcases (by omega : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ (n ≠ 8 ∧ n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64)) with
      rfl | rfl | rfl | rfl | hne
    all_goals first
      | (simp [loadTailDirScr, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2] at hd)
      | (dsimp only [loadTailDirScr] at hd; subst hd
         obtain ⟨i, hi, rfl⟩ := loadVal_bits_spec (by decide) hlv
         refine _root_.Program.wp_singleton fun _ _ => ?_
         simp only [t_step_simp, MachineData.load, Effects.All_require_read_access, Width.bytes,
           haddr, hi]
         refine Or.inl ⟨trivial, ⟨⟨by decide, ?_⟩,
           fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, trivial, trivial, trivial⟩⟩
         first
         | (apply BitVec.eq_of_getLsbD_eq; intro j hj
            simp only [Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth,
              BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
            by_cases hjw : j < 8
            · simp [hjw, show j < 32 by omega]
            · simp [hjw, BitVec.getLsbD_of_ge _ j (by omega)])
         | (apply BitVec.eq_of_getLsbD_eq; intro j hj
            simp only [Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth,
              BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
            by_cases hjw : j < 16
            · simp [hjw, show j < 32 by omega]
            · simp [hjw, BitVec.getLsbD_of_ge _ j (by omega)])
         | rfl
         | simp [Reg64s.get64_set64_same, BitVec.setWidth_eq])
  | float _ | pair _ _ => cases hd

theorem x64Gpr_loadScr_spec {h : x64Mach.Host} {k : Nat}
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
  unfold x64LoadScr at hc0
  rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, clob'⟩, hl, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
  have hva : x64AddrValid a = true := by cases hv : x64AddrValid a <;> simp_all [x64LoadIns]
  have htail : ∃ d_last, emitClean ci = (addrToExpr a).1 ++ [d_last] ∧
      clob' = (addrToExpr a).2.2 ∧ loadTailDirScr t rd (addrToExpr a).2.1 d_last := by
    cases t with
    | bool =>
      simp only [x64LoadIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl⟩
      exact ⟨_, by simp [addrToExpr, emitClean_append, emitClean_cons, emitClean_nil], rfl, rfl⟩
    | bits n =>
      rcases (by omega : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ (n ≠ 8 ∧ n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64)) with
        rfl | rfl | rfl | rfl | hne <;>
        simp only [x64LoadIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hl
      all_goals try (
        rcases hl with ⟨rfl, rfl⟩;
        exact ⟨_, by simp [addrToExpr, emitClean_append, emitClean_cons, emitClean_nil], rfl, rfl⟩)
      simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2] at hl
    | float _ | pair _ _ => simp [x64LoadIns] at hl
  obtain ⟨d_last, hci_eq, rfl, hdl⟩ := htail
  rw [hci_eq]
  refine x64_fallsTo_of_wp fun {_} _ => ?_
  refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
  rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, hf1⟩
  refine Program.wp.mono (wp_load_tail_scr s1 t rd _ (a.eval s.regs.get64) v
    (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv) d_last hdl) ?_
  rintro s2 ⟨hhold, hr2, hm2, hz2, hst2⟩
  have hscr2 : ScrOk x64Mach x64Scratch
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s2 := by
    have hr10_ne : .r10 ≠ rd := fun he => hrd (he ▸ by simp [x64Scratch])
    have hr11_ne : .r11 ≠ rd := fun he => hrd (he ▸ by simp [x64Scratch])
    split
    · rename_i hem
      refine scrOk_mono hscr fun r hr => ?_
      simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hr2 .r10 hr10_ne, hr10 hem]
      · rw [hr2 .r11 hr11_ne, hr11]
    · refine scrOk_kill hscr fun r hr hnot => ?_
      simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd (List.mem_singleton.mpr rfl) hnot
      · rw [hr2 .r11 hr11_ne, hr11]
  refine ⟨⟨hhold, fun _ ht => ?_, hm2.trans hm1, hscr2⟩, x64_frame_of_eq ?_ (hz2.trans hz1) ?_⟩
  · subst ht; exact hhold.2
  · intro r hr; simp only [List.mem_cons, not_or] at hr; rw [hr2 r hr.1, hr1 r hr.2.1]
  · intro cc hdisj; simp only [hst2]; exact hf1 cc hdisj

private theorem wp_storeScr_bits_simple [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (a : AddrArg Reg64) (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (v : BitVec w.bits)
    (scr : List (Reg64 × BitVec 64)) (s : MachineData) (iload : Int)
    (ha : ∀ r ∈ a.regs, r ∉ x64Scratch)
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa v)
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
        else none
      | .vec _ => none) = some (ci, clob)) :
    let scr1 := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
    _root_.Program.wp (emitClean ci) (fun s' =>
      s'.dmem = Mem.storeInt s.dmem (a.eval s.regs.get64) w.bytes v.toInt ∧
      ScrOk x64Mach x64Scratch scr1 s' ∧
      x64Mach.Frame x64CondReads s s' x64Scratch [] clob) E s := by
  intro scr1
  have scr1_of : ∀ {s1 : MachineData},
      ((addrToExprIns a).1.isEmpty = true → s1.regs.get64 .r10 = s.regs.get64 .r10) →
      s1.regs.get64 .r11 = s.regs.get64 .r11 →
      ScrOk x64Mach x64Scratch scr1 s1 := by
    intro s1 hr10 hr11; dsimp only [scr1]; split
    · rename_i hem; refine scrOk_mono hscr fun r hr => ?_
      simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hr10 hem
      · exact hr11
    · refine scrOk_kill hscr fun r hr hnot => ?_
      simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd (List.mem_singleton.mpr rfl) hnot
      · exact hr11
  cases pa with
  | vec _ => simp at hsi
  | gpr rx =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hsi; rcases hsi with ⟨rfl, rfl⟩
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    have hrx := ne_of_not_mem_x64Scratch (hregs rx (by simp [PArg.gprs]))
    refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
    rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, hf1⟩
    dsimp only [addrToExpr] at haddr1
    refine _root_.Program.wp_singleton fun _ _ => ?_
    have hs1x : (s1.regs.get64 rx).setWidth w.bits = v := by
      rw [hr1 rx hrx.1]; exact (GprHolds.bits_iff w _ _).1 hpa
    have haddr_eq := haddr1 s1.regs (fun _ _ => rfl)
    cases w <;>
      simp only [t_step_simp, MachineData.store, Effects.All_require_write_access,
        haddr_eq, hm1, hload, hs1x] <;>
      exact Or.inl ⟨trivial, trivial, scr1_of hr10 hr11,
        x64_frame_of_eq (fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1) hz1 hf1⟩
  | imm c0 =>
    rcases hpa with rfl
    have hfit : (w != .W64 || fitsImm32 (c0.setWidth 64)) = true := by
      cases w
      · rfl
      · rfl
      · rfl
      · rw [Bool.or_eq_true]; exact Or.inr (by
          have h := hnot64imm c0 rfl rfl
          rw [BitVec.setWidth_eq] at h; exact h)
    simp only [hfit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsi
    rcases hsi with ⟨rfl, rfl⟩
    simp only [emitClean_append, emitClean_cons, emitClean_nil]
    have htr : (c0.signExtend 64).truncate w.bits = c0 :=
      truncate_signExtend_64 (width_bits_le_64 w) c0
    refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
    rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, hf1⟩
    dsimp only [addrToExpr] at haddr1
    refine _root_.Program.wp_singleton fun _ _ => ?_
    have haddr_eq := haddr1 s1.regs (fun _ _ => rfl)
    cases w <;>
      simp only [immBitsOp, t_step_simp, Int64.toBitVec_ofBitVec, htr, MachineData.store,
        Effects.All_require_write_access, haddr_eq, hm1, hload] <;>
      exact Or.inl ⟨trivial, trivial, scr1_of hr10 hr11,
        x64_frame_of_eq (fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1) hz1 hf1⟩

theorem x64Gpr_storeScr_spec {h : x64Mach.Host} {k : Nat}
    {scr : List (Reg64 × BitVec 64)} {t : Ty} {pa : PArg Reg64 RegMm CondCode t}
    {a : AddrArg Reg64} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg64 × BitVec 64)} {v : Val t} {s : MachineData} {post : MachineState → Prop}
    (hc0 : x64StoreScr scr t pa a = some (c, clob, scrOut))
    (hregs : ∀ r ∈ pa.gprs ++ a.regs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hpa : x64Mach.PArgHolds s t pa v) (hok : storeOk (x64Mach.mem s) t (a.eval
      (x64Mach.getGpr s))) :
    x64Mach.FallsTo x64Gpr.condReads h k c x64Scratch [] clob s
      (fun s' => x64Mach.mem s' = storeMem (x64Mach.mem s) t (a.eval (x64Mach.getGpr s)) v ∧
        ScrOk x64Mach x64Scratch scrOut s') post := by
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_right _ hr)
  obtain ⟨iload, hload⟩ := hok
  unfold x64StoreScr at hc0
  have hva : x64AddrValid a = true := by cases hv : x64AddrValid a <;> simp_all
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc0
  cases t with
  | float _ | pair _ _ =>
    rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, _⟩; simp [x64StoreIns] at hsi
  | bool =>
    have hload1 : s.dmem.loadInt (a.eval s.regs.get64) 1 = some iload := hload
    rw [storeMem_bool_eq]
    cases pa with
    | flag cc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc0
      rcases hc0 with ⟨rfl, rfl, rfl⟩
      simp only [emitClean_cons, emitClean_append, emitClean_nil]
      have hcc : cc.interp s.status = v := hpa
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s cc .r11)) ?_
      rintro s1 hs1; subst hs1
      have hr1a : ∀ r ∈ a.regs, (s.regs.set64 .r11 ((s.regs.get64 .r11).replaceLow
          (BitVec.ofNat 8 (cc.interp s.status).toNat))).get64 r = s.regs.get64 r := fun r hr =>
        Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch (ha r hr)).2.symm
      have ha_eval : a.eval ((s.regs.set64 .r11 ((s.regs.get64 .r11).replaceLow
          (BitVec.ofNat 8 (cc.interp s.status).toNat))).get64) = a.eval s.regs.get64 := by
        cases a with
        | baseDisp r d => simp [AddrArg.eval, hr1a r List.mem_cons_self]
        | baseIdxDisp b i sc d => simp [AddrArg.eval, hr1a b (by simp [AddrArg.regs]),
          hr1a i (by simp [AddrArg.regs])]
        | imm _ => rfl
      have h10_1 : (s.regs.set64 .r11 ((s.regs.get64 .r11).replaceLow
          (BitVec.ofNat 8 (cc.interp s.status).toNat))).get64 .r10 = s.regs.get64 .r10 :=
        Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide)
      refine Program.wp.append (wp_addrToExpr_scr _ a ha) ?_
      rintro s2 ⟨hr10_2, hr2_11, hr2, hm2, hz2, haddr2, hf2⟩
      dsimp only [addrToExpr] at haddr2
      refine _root_.Program.wp_singleton fun _ _ => ?_
      have hs2_11 : (s2.regs.get64 .r11).setWidth 8 = BitVec.ofNat 8 v.toNat := by
        rw [hr2_11, Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hcc]
      simp only [t_step_simp, MachineData.store, Effects.All_require_write_access, Width.bytes,
        haddr2 s2.regs (fun _ _ => rfl), ha_eval, hm2, hload1, hs2_11]
      refine Or.inl ⟨trivial, ⟨trivial, ?_⟩, x64_frame_of_eq ?_ hz2 hf2⟩
      · rintro ⟨r, v'⟩ hp
        simp only [x64ScrKill, List.mem_filter] at hp
        have hne11 : r ≠ .r11 := fun hm => by simp [hm] at hp
        split at hp
        · rename_i hem
          exact ⟨(hscr (r, v') hp.1).1, by
            have h10 : r = .r10 := by
              have hsc := (hscr (r, v') hp.1).1
              simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hsc
              exact hsc.resolve_right hne11
            subst h10; dsimp only [x64Mach, Machine.getGpr]
            rw [hr10_2 hem, h10_1]; exact (hscr (.r10, v') hp.1).2⟩
        · simp only [List.mem_filter] at hp
          have hne10 : r ≠ .r10 := fun hm => by simp [hm] at hp
          have hsc := (hscr (r, v') hp.1.1).1
          simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hsc
          exact absurd (hsc.resolve_right hne11) hne10
      · intro r hr; have hne := ne_of_not_mem_x64Scratch hr
        rw [hr2 r hne.1, Reg64s.get64_set64_of_ne _ .r11 r _ hne.2.symm]
    | vec _ =>
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, _⟩; simp [x64StoreIns] at hsi
    | gpr rx =>
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      simp only [x64StoreIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsi; rcases hsi with ⟨rfl, rfl⟩
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      have hrx := ne_of_not_mem_x64Scratch (hregs rx (by simp [PArg.gprs]))
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.append (wp_addrToExpr_scr s a ha) ?_
      rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, hf1⟩
      dsimp only [addrToExpr] at haddr1
      refine _root_.Program.wp_singleton fun _ _ => ?_
      have hs1x : (s1.regs.get64 rx).setWidth 8 = BitVec.ofNat 8 v.toNat := by
        rw [hr1 rx hrx.1]; exact hpa
      simp only [t_step_simp, MachineData.store, Effects.All_require_write_access, Width.bytes,
        haddr1 s1.regs (fun _ _ => rfl), hm1, hload1, hs1x]
      refine Or.inl ⟨trivial, ⟨trivial, ?_⟩,
        x64_frame_of_eq (fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1) hz1 hf1⟩
      split
      · rename_i hem; refine scrOk_mono hscr fun r hr => ?_
        simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hr10 hem
        · exact hr11
      · refine scrOk_kill hscr fun r hr hnot => ?_
        simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact absurd (List.mem_singleton.mpr rfl) hnot
        · exact hr11
    | imm b0 =>
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      rcases hpa with rfl
      simp only [x64StoreIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at hsi; rcases hsi with ⟨rfl, rfl⟩
      simp only [emitClean_append, emitClean_cons, emitClean_nil]
      refine x64_fallsTo_of_wp fun {_} _ => Program.wp.append (wp_addrToExpr_scr s a ha) ?_
      rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, hf1⟩
      dsimp only [addrToExpr] at haddr1
      refine _root_.Program.wp_singleton fun _ _ => ?_
      have htrunc : (Int64.ofNat b0.toNat).toBitVec.truncate 8 = BitVec.ofNat 8 b0.toNat := by
        cases b0 <;> rfl
      simp only [t_step_simp, ConstExpr.interp!, MachineData.store,
        Effects.All_require_write_access,
        Width.bytes, haddr1 s1.regs (fun _ _ => rfl), hm1, hload1, htrunc]
      refine Or.inl ⟨trivial, ⟨trivial, ?_⟩,
        x64_frame_of_eq (fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1) hz1 hf1⟩
      split
      · rename_i hem; refine scrOk_mono hscr fun r hr => ?_
        simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hr10 hem
        · exact hr11
      · refine scrOk_kill hscr fun r hr hnot => ?_
        simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact absurd (List.mem_singleton.mpr rfl) hnot
        · exact hr11
  | bits n =>
    rcases (by omega : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ (n ≠ 8 ∧ n ≠ 16 ∧ n ≠ 32 ∧ n ≠ 64)) with
      rfl | rfl | rfl | rfl | hne
    · rw [storeMem_bits_eq s.dmem (Or.inl rfl)]
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      simp only [x64StoreIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsi
      exact x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (wp_storeScr_bits_simple .W8 a pa v scr s iload ha hregs hscr hpa hload
          (fun _ h _ => by cases h) ci cl' (by cases pa <;> exact hsi))
          fun _ ⟨hm, hsc, hfr⟩ => ⟨⟨hm, hsc⟩, hfr⟩
    · rw [storeMem_bits_eq s.dmem (Or.inr (Or.inl rfl))]
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      simp only [x64StoreIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsi
      exact x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (wp_storeScr_bits_simple .W16 a pa v scr s iload ha hregs hscr hpa hload
          (fun _ h _ => by cases h) ci cl' (by cases pa <;> exact hsi))
          fun _ ⟨hm, hsc, hfr⟩ => ⟨⟨hm, hsc⟩, hfr⟩
    · rw [storeMem_bits_eq s.dmem (Or.inr (Or.inr (Or.inl rfl)))]
      rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, hmk⟩
      simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
      simp only [x64StoreIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsi
      exact x64_fallsTo_of_wp fun {_} _ =>
        Program.wp.mono (wp_storeScr_bits_simple .W32 a pa v scr s iload ha hregs hscr hpa hload
          (fun _ h _ => by cases h) ci cl' (by cases pa <;> exact hsi))
          fun _ ⟨hm, hsc, hfr⟩ => ⟨⟨hm, hsc⟩, hfr⟩
    · rw [storeMem_bits_eq s.dmem (Or.inr (Or.inr (Or.inr rfl)))]
      simp only [Ty.bytes, Ty.size] at hload
      cases pa with
      | vec _ => simp [x64StoreIns, hva, withWidth] at hc0
      | gpr rx =>
        rcases Option.map_eq_some_iff.mp hc0 with ⟨⟨ci, cl'⟩, hsi, hmk⟩
        simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl⟩
        simp only [x64StoreIns, hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hsi
        exact x64_fallsTo_of_wp fun {_} _ =>
          Program.wp.mono (wp_storeScr_bits_simple .W64 a
            (.gpr rx) v scr s iload ha hregs hscr hpa hload
            (fun _ _ h => by cases h) ci cl' hsi) fun _ ⟨hm, hsc, hfr⟩ => ⟨⟨hm, hsc⟩, hfr⟩
      | imm c0 =>
        rcases hpa with rfl
        by_cases hfit : fitsImm32 c0 = true
        · simp only [hfit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc0
          rcases hc0 with ⟨rfl, rfl, rfl⟩
          exact x64_fallsTo_of_wp fun {_} _ =>
            Program.wp.mono (wp_storeScr_bits_simple .W64 a
              (.imm c0) c0 scr s iload ha hregs hscr rfl hload
              (fun _ _ h => by cases h; simp [BitVec.setWidth_eq, hfit]) _ _ (by simp [hfit]))
              fun _ ⟨hm, hsc, hfr⟩ => ⟨⟨hm, hsc⟩, hfr⟩
        · simp only [hfit, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc0
          rcases hc0 with ⟨rfl, rfl, rfl⟩
          simp only [emitClean_append, emitClean_cons, emitClean_nil, List.append_assoc]
          rw [show emitClean (addrToExprIns a).1 = (addrToExpr a).1 from rfl]
          refine x64_fallsTo_of_wp fun {_} E' => Program.wp.append (wp_addrToExpr_scr s a ha) ?_
          rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, hf1⟩
          dsimp only [addrToExpr] at haddr1
          have hscr1 : ScrOk x64Mach x64Scratch
              (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s1 := by
            split
            · rename_i hem; refine scrOk_mono hscr fun r hr => ?_
              simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact hr10 hem
              · exact hr11
            · refine scrOk_kill hscr fun r hr hnot => ?_
              simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact absurd (List.mem_singleton.mpr rfl) hnot
              · exact hr11
          by_cases hem : (addrToExprIns a).1.isEmpty = true
          · simp only [hem, ↓reduceIte] at hscr1 ⊢
            cases hmv : x64MovImmScr scr c0 with
            | mk mv pair => cases pair with | mk rx scr2 =>
            obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr1
            refine Program.wp.append hmv_wp ?_
            rintro s2 ⟨hrx_c, hscr2, hfr2, hm2, hz2, hst2⟩
            refine _root_.Program.wp_singleton fun _ _ => ?_
            have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
                s2.regs.get64 r = s1.regs.get64 r := by
              intro r hr; simp only [hem, ↓reduceIte] at hr
              exact hfr2 r fun hm => ha r hr
                (by simp only [List.mem_singleton] at hm; subst hm; exact hrx_sc)
            have haddr_eq := haddr1 s2.regs hregs2
            simp only [t_step_simp, MachineData.store, Effects.All_require_write_access,
              haddr_eq, hm2, hm1, hload, hrx_c]
            refine Or.inl ⟨trivial, ⟨trivial, hscr2⟩, x64_frame_of_eq ?_ (hz2.trans hz1) ?_⟩
            · intro r hr
              rw [hfr2 r fun hm => by
                simp only [List.mem_singleton] at hm; subst hm; exact hr hrx_sc,
                hr1 r (ne_of_not_mem_x64Scratch hr).1]
            · intro cc hd; rw [hst2]; exact hf1 cc hd
          · simp only [hem, Bool.false_eq_true, ↓reduceIte] at hscr1 ⊢
            have hmv11 := wp_movR11Scr (E := E') (c := c0) hscr1
            dsimp only at hmv11
            rw [show (if (x64ScrKill [.r10] scr).any (fun p => p.1 == .r11 && p.2 == c0) = true then
                  ([], Reg64.r11, x64ScrKill [.r10] scr)
                else ([moviI .r11 c0], Reg64.r11,
                  x64ScrPut .r11 c0 (x64ScrKill [.r10] scr))).1 =
                (if (x64ScrKill [.r10] scr).any (fun p => p.1 == .r11 && p.2 == c0) = true then
                  [] else [moviI .r11 c0]) by split <;> rfl,
              show (if (x64ScrKill [.r10] scr).any (fun p => p.1 == .r11 && p.2 == c0) = true then
                  ([], Reg64.r11, x64ScrKill [.r10] scr)
                else ([moviI .r11 c0], Reg64.r11,
                  x64ScrPut .r11 c0 (x64ScrKill [.r10] scr))).2.1 =
                Reg64.r11 by split <;> rfl,
              show (if (x64ScrKill [.r10] scr).any (fun p => p.1 == .r11 && p.2 == c0) = true then
                  ([], Reg64.r11, x64ScrKill [.r10] scr)
                else ([moviI .r11 c0], Reg64.r11,
                  x64ScrPut .r11 c0 (x64ScrKill [.r10] scr))).2.2 =
                (if (x64ScrKill [.r10] scr).any (fun p => p.1 == .r11 && p.2 == c0) = true then
                  x64ScrKill [.r10] scr else x64ScrPut .r11 c0 (x64ScrKill [.r10] scr)) by split <;>
                    rfl]
            refine Program.wp.append hmv11 ?_
            rintro s2 ⟨h11_c, hscr2, hfr2, hm2, hz2, hst2⟩
            refine _root_.Program.wp_singleton fun _ _ => ?_
            have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
                s2.regs.get64 r = s1.regs.get64 r := by
              intro r hr; simp only [hem, Bool.false_eq_true, ↓reduceIte] at hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact hfr2 .r10 (by simp)
              · exact hfr2 r fun hm => ha r hr (by
                  simp only [List.mem_singleton] at hm; subst hm; simp [x64Scratch])
            have haddr_eq := haddr1 s2.regs hregs2
            simp only [t_step_simp, MachineData.store, Effects.All_require_write_access,
              haddr_eq, hm2, hm1, hload, h11_c]
            refine Or.inl ⟨trivial, ⟨trivial, hscr2⟩, x64_frame_of_eq ?_ (hz2.trans hz1) ?_⟩
            · intro r hr; rw [hfr2 r fun hm => by
                  simp only [List.mem_singleton] at hm; subst hm; exact hr (by simp [x64Scratch]),
                hr1 r (ne_of_not_mem_x64Scratch hr).1]
            · intro cc hd; rw [hst2]; exact hf1 cc hd
    · cases pa <;> simp [x64StoreIns, hva, withWidth, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2] at hc0

private theorem wp_cmp_mem_reg_scr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.mem addr) (.reg (regW w ry)))]
      (· = { s with status := subFlags va ((s.regs.get64 ry).setWidth w.bits) }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load, Effects.All_require_read_access,
    haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

private theorem wp_cmp_reg_mem_scr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (s : MachineData) (addr : AddrExpr) (addrVal : BitVec 64) (va : BitVec w.bits) (ry : Reg64)
    (haddr : ∀ [Labels] (p : Std.Rco Int64),
      (@AddrExpr.interp _ ⟨.W64⟩ addr s.regs p).zeroExtend 64 = addrVal)
    (hlv : loadVal s.dmem (.bits w.bits) addrVal = some va) :
    _root_.Program.wp [insW w (.cmp (.reg (regW w ry)) (.regOrMem (.mem addr)))]
      (· = { s with status := subFlags ((s.regs.get64 ry).setWidth w.bits) va }) E s := by
  obtain ⟨i, hi, rfl⟩ := loadVal_width_spec w hlv
  refine _root_.Program.wp_singleton fun _ _ => ?_
  cases w <;> simp only [insW, regW, t_step_simp, MachineData.load, Effects.All_require_read_access,
    haddr, hi] <;> exact Or.inl ⟨trivial, rfl⟩

private theorem wp_cmpMemCoreScr [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (scr : List (Reg64 × BitVec 64)) (a : AddrArg Reg64) (swapped : Bool)
    {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {core : List Instr}
    {scrOut : List (Reg64 × BitVec 64)} {va vb : BitVec w.bits} {s : MachineData}
    (hcore : cmpMemCoreScrIns
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr)
      (addrToExprIns a).1.isEmpty w (addrToExprIns a).2.1 swapped pb = some (core, scrOut))
    (hregs : ∀ r ∈ a.regs ++ pb.gprs, r ∉ x64Scratch)
    (hscr : ScrOk x64Mach x64Scratch scr s)
    (hlv : loadVal s.dmem (.bits w.bits) (a.eval s.regs.get64) = some va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean ((addrToExprIns a).1 ++ core)) (fun s' =>
      (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
      s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
      s'.status = (if swapped then subFlags vb va else subFlags va vb) ∧
      ScrOk x64Mach x64Scratch scrOut s') E s := by
  have ha : ∀ r ∈ a.regs, r ∉ x64Scratch := fun r hr => hregs r (List.mem_append_left _ hr)
  rw [emitClean_append]
  refine Program.wp.append (wp_addrToExpr_scr s a ha) ?_
  rintro s1 ⟨hr10, hr11, hr1, hm1, hz1, haddr1, _⟩
  dsimp only [addrToExpr] at haddr1
  have hscr0 : ScrOk x64Mach x64Scratch
      (if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr) s1 := by
    split
    · rename_i hem; refine scrOk_mono hscr fun r hr => ?_
      simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hr10 hem
      · exact hr11
    · refine scrOk_kill hscr fun r hr hnot => ?_
      simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd (List.mem_singleton.mpr rfl) hnot
      · exact hr11
  cases pb with
  | vec _ => simp [cmpMemCoreScrIns] at hcore
  | gpr ry =>
    have hry10 := (ne_of_not_mem_x64Scratch (hregs ry (by simp [PArg.gprs]))).1
    have hry : (s1.regs.get64 ry).setWidth w.bits = vb := by rw [hr1 ry hry10, hpb.2]
    cases swapped
    · simp only [cmpMemCoreScrIns, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hcore
      rcases hcore with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_cmp_mem_reg_scr w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 rfl
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, by simp [hry], hscr0⟩
    · simp only [cmpMemCoreScrIns, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcore
      rcases hcore with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (wp_cmp_reg_mem_scr w s1 _ (a.eval s.regs.get64) va ry
        (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
      rintro s2 rfl
      exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, by simp [hry], hscr0⟩
  | imm cy =>
    rcases hpb with rfl
    have runLoadConst (sw : Bool)
        (hres : (let scr0 := if (addrToExprIns a).1.isEmpty then scr else x64ScrKill [.r10] scr
          let c64 := cy.setWidth 64
          let (mv, rx, scr1) :=
            if (addrToExprIns a).1.isEmpty then x64MovImmScr scr0 c64
            else if scr0.any (fun p => p.1 == .r11 && p.2 == c64) then ([], .r11, scr0)
            else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
          some (mv ++ [if sw then x64InsI w (.cmp (.reg (regW w rx)) (.regOrMem (.mem
            (addrToExprIns a).2.1)))
                       else x64InsI w (.cmp (.mem (addrToExprIns a).2.1) (.reg (regW w rx)))],
                        scr1)) =
            some (core, scrOut)) :
        _root_.Program.wp (emitClean core) (fun s' =>
          (∀ r, r ∉ x64Scratch → s'.regs.get64 r = s.regs.get64 r) ∧
          s'.dmem = s.dmem ∧ s'.zmms = s.zmms ∧
          s'.status = (if sw then subFlags cy va else subFlags va cy) ∧
          ScrOk x64Mach x64Scratch scrOut s') E s1 := by
      dsimp only at hres
      by_cases hem : (addrToExprIns a).1.isEmpty = true
      · simp only [hem, ↓reduceIte] at hres hscr0
        cases hmv : x64MovImmScr scr (cy.setWidth 64) with | mk mv pair => cases pair with
          | mk rx scr2 =>
        rw [hmv] at hres; simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        obtain ⟨hrx_sc, hmv_wp⟩ := wp_x64MovImmScr hmv hscr0
        rw [emitClean_append]; refine Program.wp.append hmv_wp ?_
        rintro s2 ⟨hrx_c, hscr2, hfr2, hm2, hz2, _⟩
        have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
            s2.regs.get64 r = s1.regs.get64 r := by
          intro r hr; simp only [hem, ↓reduceIte] at hr
          exact hfr2 r fun hm => ha r hr
            (by simp only [List.mem_singleton] at hm; subst hm; exact hrx_sc)
        have hrx_w : (s2.regs.get64 rx).setWidth w.bits = cy := by
          rw [hrx_c, setWidth_64_setWidth]
        simp only [emitClean_cons, emitClean_nil]
        cases sw
        · refine Program.wp.mono (wp_cmp_mem_reg_scr w s2 _ (a.eval s.regs.get64) va rx
            (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
          rintro s3 rfl
          exact ⟨fun r hr => by
            rw [hfr2 r fun hm => by simp only [List.mem_singleton] at hm; subst hm; exact hr hrx_sc,
              hr1 r (ne_of_not_mem_x64Scratch hr).1], hm2.trans hm1, hz2.trans hz1,
            by simp [hrx_w], hscr2⟩
        · refine Program.wp.mono (wp_cmp_reg_mem_scr w s2 _ (a.eval s.regs.get64) va rx
            (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
          rintro s3 rfl
          exact ⟨fun r hr => by
            rw [hfr2 r fun hm => by simp only [List.mem_singleton] at hm; subst hm; exact hr hrx_sc,
              hr1 r (ne_of_not_mem_x64Scratch hr).1], hm2.trans hm1, hz2.trans hz1,
            by simp [hrx_w], hscr2⟩
      · simp only [hem, Bool.false_eq_true, ↓reduceIte] at hres hscr0
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        have hmv11 := wp_movR11Scr (E := E) (c := cy.setWidth 64) hscr0
        dsimp only at hmv11
        rw [show (if (x64ScrKill [.r10] scr).any
          (fun p => p.1 == .r11 && p.2 == cy.setWidth 64) = true then
              ([], Reg64.r11, x64ScrKill [.r10] scr)
            else ([moviI .r11 (cy.setWidth 64)], Reg64.r11,
              x64ScrPut .r11 (cy.setWidth 64) (x64ScrKill [.r10] scr))).1 =
            (if (x64ScrKill [.r10] scr).any
              (fun p => p.1 == .r11 && p.2 == cy.setWidth 64) = true then
              [] else [moviI .r11 (cy.setWidth 64)]) by split <;> rfl,
          show (if (x64ScrKill [.r10] scr).any
            (fun p => p.1 == .r11 && p.2 == cy.setWidth 64) = true then
              ([], Reg64.r11, x64ScrKill [.r10] scr)
            else ([moviI .r11 (cy.setWidth 64)], Reg64.r11,
              x64ScrPut .r11 (cy.setWidth 64) (x64ScrKill [.r10] scr))).2.1 =
            Reg64.r11 by split <;> rfl,
          show (if (x64ScrKill [.r10] scr).any
            (fun p => p.1 == .r11 && p.2 == cy.setWidth 64) = true then
              ([], Reg64.r11, x64ScrKill [.r10] scr)
            else ([moviI .r11 (cy.setWidth 64)], Reg64.r11,
              x64ScrPut .r11 (cy.setWidth 64) (x64ScrKill [.r10] scr))).2.2 =
            (if (x64ScrKill [.r10] scr).any
              (fun p => p.1 == .r11 && p.2 == cy.setWidth 64) = true then
              x64ScrKill [.r10] scr else x64ScrPut .r11 (cy.setWidth 64) (x64ScrKill [.r10] scr)) by
              split <;> rfl,
          emitClean_append]
        refine Program.wp.append hmv11 ?_
        rintro s2 ⟨h11_c, hscr2, hfr2, hm2, hz2, _⟩
        have hregs2 : ∀ r ∈ (if (addrToExprIns a).1.isEmpty then a.regs else .r10 :: a.regs),
            s2.regs.get64 r = s1.regs.get64 r := by
          intro r hr; simp only [hem, Bool.false_eq_true, ↓reduceIte] at hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hfr2 .r10 (by simp)
          · exact hfr2 r fun hm => ha r hr (by
              simp only [List.mem_singleton] at hm; subst hm; simp [x64Scratch])
        have h11_w : (s2.regs.get64 .r11).setWidth w.bits = cy := by
          rw [h11_c, setWidth_64_setWidth]
        simp only [emitClean_cons, emitClean_nil]
        cases sw
        · refine Program.wp.mono (wp_cmp_mem_reg_scr w s2 _ (a.eval s.regs.get64) va .r11
            (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
          rintro s3 rfl
          exact ⟨fun r hr => by
            rw [hfr2 r fun hm => by
                simp only [List.mem_singleton] at hm; subst hm; exact hr (by simp [x64Scratch]),
              hr1 r (ne_of_not_mem_x64Scratch hr).1], hm2.trans hm1, hz2.trans hz1,
            by simp [h11_w], hscr2⟩
        · refine Program.wp.mono (wp_cmp_reg_mem_scr w s2 _ (a.eval s.regs.get64) va .r11
            (fun {_} p => haddr1 s2.regs hregs2 p) (hm2 ▸ hm1 ▸ hlv)) ?_
          rintro s3 rfl
          exact ⟨fun r hr => by
            rw [hfr2 r fun hm => by
                simp only [List.mem_singleton] at hm; subst hm; exact hr (by simp [x64Scratch]),
              hr1 r (ne_of_not_mem_x64Scratch hr).1], hm2.trans hm1, hz2.trans hz1,
            by simp [h11_w], hscr2⟩
    cases swapped
    · simp only [cmpMemCoreScrIns, Bool.false_eq_true, ↓reduceIte] at hcore
      split at hcore
      · simp only [Option.some.injEq, Prod.mk.injEq] at hcore; rcases hcore with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (wp_cmp_mem_imm w s1 _ (a.eval s.regs.get64) va cy
          (fun {_} p => haddr1 s1.regs (fun _ _ => rfl) p) (hm1 ▸ hlv)) ?_
        rintro s2 rfl
        exact ⟨fun r hr => hr1 r (ne_of_not_mem_x64Scratch hr).1, hm1, hz1, rfl, hscr0⟩
      · exact runLoadConst false hcore
    · exact runLoadConst true hcore

theorem x64Gpr_cmpMemAddrScr_spec {h : x64Mach.Host} {k : Nat}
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
  unfold x64CmpMemAddrScr at hc0
  have hva : x64AddrValid a = true := by cases hv : x64AddrValid a <;> simp_all
  simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hc0
  rcases hc0 with ⟨⟨ci, cl', s''⟩, hw, hmk⟩
  simp only [Prod.mk.injEq] at hmk; rcases hmk with ⟨rfl, rfl, rfl, rfl⟩
  refine withWidth_elim hw fun w hn hw' => ?_
  subst hn
  have hwn : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by cases w <;>
    simp [Width.bits]
  cases pd with
  | vec _ => simp at hw'
  | gpr rd =>
    simp only [Option.bind_eq_bind] at hw'
    rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨core, scr1⟩, hcore, hm⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
    refine x64_fallsTo_of_wp fun {_} _ => ?_
    rw [emitClean_append]
    refine Program.wp.append (wp_cmpMemCoreScr w scr a false hcore hregs hscr hlv hpb) ?_
    rintro s1 ⟨hr1, hm1, hz1, hst1, hscr1⟩
    refine Program.wp.mono (wp_setccOnly s1 rd (condOf co)) ?_
    rintro s2 rfl
    refine ⟨⟨?_, (fun h => by cases h), fun lf hlf => ?_, hm1, ?_, trivial⟩,
      x64_frame_of_eq ?_ hz1 (updFlags_maskAll _ _)⟩
    · dsimp only [Machine.PDstHolds, GprHolds]
      rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hst1,
        ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), cond_subFlags hwn co va vb]
    · simp only [x64Gpr, x64CmpMemFlagsOut, Option.some.injEq] at hlf; subst hlf
      exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp [hst1]
    · refine scrOk_mono hscr1 fun r hr => Reg64s.get64_set64_of_ne _ rd r _ fun h =>
        _hdst rd (by simp [PDst.gprs]) (h ▸ hr)
    · intro r hr
      simp only [PDst.gprs, List.cons_append, List.nil_append, List.mem_cons, not_or] at hr
      rw [Reg64s.get64_set64_of_ne _ rd r _ (Ne.symm hr.1),
        hr1 r (by
          simp only [x64Scratch, List.mem_cons, List.not_mem_nil, or_false]
          exact fun h => h.elim hr.2.1 hr.2.2.1)]
  | flag cc =>
    simp only [Option.bind_eq_bind] at hw'
    split at hw'
    · rename_i hcc; have hcc' := (beq_cond_iff cc (condOf co)).1 hcc
      rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨core, scr1⟩, hcore, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      refine Program.wp.mono (wp_cmpMemCoreScr w scr a false hcore hregs hscr hlv hpb) ?_
      rintro s1 ⟨hr1, hm1, hz1, hst1, hscr1⟩
      refine ⟨⟨?_, (fun h => by cases h), fun lf hlf => ?_, hm1, hscr1, trivial⟩,
        x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩
      · dsimp only [Machine.PDstHolds]; simp only [hst1, hcc', Bool.false_eq_true, ↓reduceIte]
        rw [cond_subFlags hwn co va vb]
      · simp only [x64Gpr, x64CmpMemFlagsOut, hcc, ↓reduceIte, Option.some.injEq] at hlf; subst hlf
        exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp [hst1]
    · rename_i hnot
      split at hw' <;> try contradiction
      rename_i hcc; have hcc' := (beq_cond_iff cc (condOf co.swap)).1 hcc
      rcases Option.bind_eq_some_iff.mp hw' with ⟨⟨core, scr1⟩, hcore, hm⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
      refine x64_fallsTo_of_wp fun {_} _ => ?_
      refine Program.wp.mono (wp_cmpMemCoreScr w scr a true hcore hregs hscr hlv hpb) ?_
      rintro s1 ⟨hr1, hm1, hz1, hst1, hscr1⟩
      refine ⟨⟨?_, (fun h => by cases h), fun lf hlf => ?_, hm1, hscr1, trivial⟩,
        x64_frame_of_eq hr1 hz1 (updFlags_maskAll _ _)⟩
      · dsimp only [Machine.PDstHolds]; simp only [hst1, hcc', ↓reduceIte]
        rw [cond_subFlags hwn, CmpOp.swap_evalBits]
      · simp only [x64Gpr, x64CmpMemFlagsOut, hnot, Bool.false_eq_true, ↓reduceIte, hcc,
          Option.some.injEq] at hlf; subst hlf
        exact x64FlagCmpOk_of_subFlags hwn fun _ => by simp only [hst1, ↓reduceIte,
          Bool.false_eq_true]

@[expose] def opBinScrNext (scr : List (Reg64 × BitVec 64)) (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : List (Reg64 × BitVec 64) :=
  match k, pa, pb with
  | _, .gpr ra, .gpr rb =>
    if !(ra == rd || (k.isComm && rb == rd) || (k == .sub && rb == rd)) &&
       (opBinLeaReg? w k ra rb rd).isNone && rb == rd then
      x64ScrKill [.r11] scr
    else scr
  | .sub, .imm ca, .gpr rb =>
    if ca != 0#w.bits && ca != ~~~0#w.bits && rb == rd then x64ScrKill [.r11] scr else scr
  | _, _, _ => scr

@[expose] def opBinScrFbCond (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : Prop :=
  match pa, pb with
  | .gpr ra, .imm cb =>
    w = .W64 ∧ (opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
      opBinAndMask? w k ra cb rd).isNone ∧ !fitsImm32 (cb.setWidth 64)
  | .imm ca, .gpr rb =>
    w = .W64 ∧ k.isComm ∧ (opBinLeaImm? w k rb ca rd <|> opBinLeaMul? w k rb ca rd <|>
      opBinAndMask? w k rb ca rd).isNone ∧ !fitsImm32 (ca.setWidth 64)
  | _, _ => False

end

end LeanQbe.T.Amd64
