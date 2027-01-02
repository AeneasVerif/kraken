module

public import LeanQbe.T.Amd64.IselLemmas3a

/-!
# x64 Scalar `GprTarget` Proofs — Part 3

Completes `opShift`, `opFunnel`, and `x64Gpr_op_noLab` while re-exporting
`LeanQbe.T.Amd64.IselLemmas3a` (`opCmp`, `testOp`, `cmpMem`, `testMem`, `opSelect`).
(`opDiv`/`opAddc`/`opSubb`/`opMulw`, `supportsScalarOp` 1-for-1, and `x64GprSpec`
continue in `IselLemmas4` and `IselLemmas5`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

/-! ## 3. `opShift_spec` (`shl`/`lshr`/`ashr`/`rotl`/`rotr`, BMI2 + 8/16-bit mask trap) -/

public theorem reg64s_ext {r1 r2 : Reg64s} (h : ∀ r : Reg64, r1.get64 r = r2.get64 r) : r1 = r2 :=
  Reg64s.ext_get64 h

public theorem ShiftKind.eval_zero {n : Nat} (sk : ShiftKind) (x : BitVec n) : sk.eval x 0 = x := by
  cases sk <;> dsimp only [ShiftKind.eval] <;>
    first | simp | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])

private theorem shiftMask_imm_eq (w : Width) (c : BitVec w.bits) :
    ∀ [Kraken.Labels] (p : Std.Rco Int64) (s : MachineData),
      (ShiftCountExpr.imm8 (.int64 (Int64.ofNat (c.toNat % w.bits)))).interpMasked s p w =
        c.toNat % w.bits := by
  intro _ p s
  have hlt := Nat.mod_lt c.toNat (width_bits_pos w)
  have h5 : (31 : Nat) = 2 ^ 5 - 1 := rfl
  have h6 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  cases w <;> (
    dsimp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!,
      BitVec.take, Int64.ofNat, Int64.toBitVec, Width.bits] at hlt ⊢
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    first | rw [h5, Nat.and_two_pow_sub_one_eq_mod] | rw [h6, Nat.and_two_pow_sub_one_eq_mod]
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
    first | exact Nat.mod_eq_of_lt hlt | exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)))

private theorem setRegW_eq_set64_z (w : Width) (s : MachineData) (rd : Reg64) (v : w.type)
    (st : StatusFlags) :
    ∃ rv, rv.setWidth w.bits = v ∧ (w = .W32 → rv = v.setWidth 64) ∧
      ({ s with regs := s.regs.set (regW w rd) v, status := st } : MachineData) =
        { s with regs := s.regs.set64 rd rv, status := st } := by
  cases w with
  | W8 => exact ⟨_, replaceLow_setWidth_le (by decide) _ _, (fun h => by cases h), rfl⟩
  | W16 => exact ⟨_, replaceLow_setWidth_le (by decide) _ _, (fun h => by cases h), rfl⟩
  | W32 =>
    dsimp only [regW, Reg64s.set, Width.bits]
    exact ⟨_, by rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq], fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  | W64 => exact ⟨_, BitVec.setWidth_eq _, (fun h => by cases h), rfl⟩

public theorem setRegW_eq_set64 (w : Width) (s : MachineData) (rd : Reg64) (v : w.type)
    (st : StatusFlags) :
    ∃ rv, rv.setWidth w.bits = v ∧
      ({ s with regs := s.regs.set (regW w rd) v, status := st } : MachineData) =
        { s with regs := s.regs.set64 rd rv, status := st } :=
  let ⟨rv, h1, _, h2⟩ := setRegW_eq_set64_z w s rd v st; ⟨rv, h1, h2⟩

private theorem directive_interp_insW [Kraken.Labels] (w : Width) (op : Operation w)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    (insW w op).interp s p next jmp =
      require_exec_access p (fun _ => @Operation.interp _ ⟨.W64⟩ w op p s next jmp) := by
  cases w <;> rfl

private theorem effects_all_ite_undefined {α : Type} [Kraken.NondetSupportingType α] (c : Bool)
    (v : α) (k : α → Effects) (P : MachineState → Prop) (h : ∀ x, (k x).All P) :
    (if c = true then k v else undefined k).All P := by cases c <;> first | exact h | exact h v

private theorem fallsTo_shiftW_z (w : Width) (sk : ShiftKind) (s : MachineData) (rd : Reg64)
    (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Kraken.Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (sk.toOp (.reg (regW w rd)) ce)) s (fun s' =>
      ∃ rv status, rv.setWidth w.bits = sk.eval ((s.regs.get64 rd).setWidth w.bits) k ∧
        (w = .W32 → rv = (sk.eval ((s.regs.get64 rd).setWidth w.bits) k).setWidth 64) ∧
        (sk.isRot = true →
          status.pf = s.status.pf ∧ status.zf = s.status.zf ∧ status.sf = s.status.sf) ∧
        s' = { s with regs := s.regs.set64 rd rv, status }) := by
  intro _ p next _ P hcont
  let a : BitVec w.bits := (s.regs.get64 rd).setWidth w.bits
  have finish : ∀ (st : StatusFlags) (v : BitVec w.bits),
      v = sk.eval a k →
      (sk.isRot = true → st.pf = s.status.pf ∧ st.zf = s.status.zf ∧ st.sf = s.status.sf) →
      (next { s with regs := s.regs.set (regW w rd) v, status := st }).All P := by
    intro st v hv hrot
    obtain ⟨rv, hrv, hrvz, hs⟩ := setRegW_eq_set64_z w s rd v st
    exact hs ▸ hcont _ ⟨rv, st, hrv.trans hv, fun hw => (hrvz hw).trans (by rw [hv]), hrot, rfl⟩
  rw [directive_interp_insW]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 := finish s.status a (ShiftKind.eval_zero sk a).symm (fun _ => ⟨rfl, rfl, rfl⟩)
    cases sk <;> (
      dsimp only [ShiftKind.toOp, Operation.interp, RegOrMem.interp,
        MachineData.set, MachineData.setReg, Kraken.Effects.All]
      rw [hk p, get_regW]; exact h0)
  · have hk0' : (k == 0) = false := beq_false_of_ne hk0
    cases sk <;> (
      dsimp only [ShiftKind.toOp, Operation.interp, RegOrMem.interp,
        MachineData.set, MachineData.setReg, Kraken.Effects.All]
      rw [hk p, hk0', get_regW]
      simp only [Bool.false_eq_true, ↓reduceIte, hk_lt]
      try dsimp only [Kraken.Effects.All]) <;>
      (try intro _af) <;>
      (try refine effects_all_ite_undefined _ _ _ _ fun _of => ?_) <;>
      exact finish _ _ rfl (by
        first | exact fun h => False.elim (Bool.false_ne_true h) | exact fun _ => ⟨rfl, rfl, rfl⟩)

private theorem fallsTo_shiftW (w : Width) (sk : ShiftKind) (s : MachineData) (rd : Reg64)
    (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Kraken.Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (sk.toOp (.reg (regW w rd)) ce)) s (fun s' =>
      ∃ rv status, rv.setWidth w.bits = sk.eval ((s.regs.get64 rd).setWidth w.bits) k ∧
        (sk.isRot = true → status.pf = s.status.pf ∧ status.zf = s.status.zf ∧
          status.sf = s.status.sf) ∧
        s' = { s with regs := s.regs.set64 rd rv, status }) :=
  fun _ _ _ _ hcont => fallsTo_shiftW_z w sk s rd ce k hk_lt hk _ _ _ _
    fun s' ⟨rv, st, h1, _, hrot, h2⟩ => hcont s' ⟨rv, st, h1, hrot, h2⟩

private theorem cl_interpMasked_of_eq (w : Width) (s : MachineData) (vb : BitVec w.bits)
    (hmod : (s.regs.get64 .rcx).toNat % 2 ^ 8 = vb.toNat % w.bits)
    (hw_lt : w = .W8 ∨ w = .W16 → (s.regs.get64 .rcx).toNat % 2 ^ 8 < w.bits) :
    ∀ [Kraken.Labels] (p : Std.Rco Int64),
      ShiftCountExpr.cl.interpMasked s p w = vb.toNat % w.bits := by
  intro _ p; dsimp only [Reg64s.get64, Width.bits] at hmod hw_lt
  cases w <;> (
    dsimp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take, Width.bits]
      at hmod ⊢
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero])
  · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hw_lt (.inl rfl)) (by decide))]; exact hmod
  · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (hw_lt (.inr rfl)) (by decide))]; exact hmod
  · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 8), show (2 ^ 5 : Nat) = 32 from rfl,
      ← Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 8), hmod,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  · rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), show (2 ^ 6 : Nat) = 64 from rfl,
      ← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 8), hmod,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem wp_shiftMaskRcx [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (s : MachineData) (regs0 : Reg64s) {rcxVal : BitVec 64} {vb : BitVec w.bits}
    (hget : regs0.get64 .rcx = rcxVal) (hvb : rcxVal.setWidth w.bits = vb) :
    _root_.Program.wp (shiftMaskRcx w) (fun s' => ∃ rcxM stM,
      (∀ [Kraken.Labels] (p : Std.Rco Int64),
        ShiftCountExpr.cl.interpMasked s' p w = vb.toNat % w.bits) ∧
      (w = .W32 ∨ w = .W64 → stM.pf = s.status.pf ∧ stM.zf = s.status.zf ∧ stM.sf = s.status.sf) ∧
      s' = { s with regs := regs0.set64 .rcx rcxM, status := stM }) E { s with regs := regs0 } := by
  have hvb_nat := congrArg BitVec.toNat hvb
  rw [BitVec.toNat_setWidth] at hvb_nat
  have hrcx0 : regs0.rcx.toBitVec = rcxVal := hget
  have hregs_eq : regs0 = regs0.set64 .rcx rcxVal := reg64s_ext fun r => by
    by_cases hr : r = .rcx
    · rw [hr, Reg64s.get64_set64_same, hget]
    · rw [Reg64s.get64_set64_of_ne _ .rcx r _ (Ne.symm hr)]
  have hnarrow : ∀ (m : Nat) (hm : (w = .W8 ∧ m = 3) ∨ (w = .W16 ∧ m = 4)),
      _root_.Program.wp [ins32 (.and (.reg (d .rcx)) (.imm (.int64 (Int64.ofInt (2 ^ m - 1)))))]
        (fun s' => ∃ rcxM stM,
          (∀ [Kraken.Labels] (p : Std.Rco Int64),
            ShiftCountExpr.cl.interpMasked s' p w = vb.toNat % w.bits) ∧
          (w = .W32 ∨ w = .W64 →
            stM.pf = s.status.pf ∧ stM.zf = s.status.zf ∧ stM.sf = s.status.sf) ∧
          s' = { s with regs := regs0.set64 .rcx rcxM, status := stM })
        E { s with regs := regs0 } := by
    intro m hm
    have hmask : (Int64.toBitVec (Int64.ofInt (2 ^ m - 1))).truncate 32 =
        BitVec.ofNat 32 (2 ^ m - 1) := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hdvd32 : 2 ^ m ∣ 2 ^ 32 := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hdvdW : 2 ^ m ∣ 2 ^ w.bits := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hlt256 : 2 ^ m < 2 ^ 8 := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hle64 : 2 ^ m ≤ 2 ^ 64 := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hpos : 0 < 2 ^ m := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have heqW : 2 ^ m = w.bits := by rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have htoNat : (BitVec.ofNat 32 (2 ^ m - 1)).toNat = 2 ^ m - 1 := by
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine Program.wp.mono (Directive.FallsTo.wp (Q := fun s' => ∃ st',
        (s'.regs.get64 .rcx).toNat = rcxVal.toNat % 2 ^ m ∧
        s' = { s with regs := regs0.set64 .rcx (s'.regs.get64 .rcx), status := st' }) ?_) ?_
    · intro _ _ _ _ _ hk; simp only [t_step_simp, hget]; intro _; refine hk _ ⟨_, ?_, rfl⟩
      rw [Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth, hmask, BitVec.toNat_setWidth,
        BitVec.toNat_and, htoNat, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
        Nat.mod_mod_of_dvd _ hdvd32,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) hle64)]
    · rintro s' ⟨st', hnat, hs'⟩
      have hltW : (s'.regs.get64 .rcx).toNat < w.bits := heqW ▸ hnat ▸ Nat.mod_lt _ hpos
      have hlt8 : (s'.regs.get64 .rcx).toNat < 2 ^ 8 :=
        Nat.lt_trans (hnat ▸ Nat.mod_lt _ hpos) hlt256
      have hmod : (s'.regs.get64 .rcx).toNat % 2 ^ 8 = vb.toNat % w.bits := by
        rw [Nat.mod_eq_of_lt hlt8, hnat, ← hvb_nat, ← heqW]
        exact (Nat.mod_mod_of_dvd _ (heqW ▸ hdvdW)).symm
      exact ⟨s'.regs.get64 .rcx, st', cl_interpMasked_of_eq w s' vb hmod
        (fun _ => by rw [Nat.mod_eq_of_lt hlt8]; exact hltW),
        (fun h => by rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h with h | h <;> cases h),
        (by rw [hs']; dsimp only; rw [Reg64s.get64_set64_same])⟩
  have hwide : ∀ (m : Nat) (hm : (w = .W32 ∧ m = 5) ∨ (w = .W64 ∧ m = 6)),
      _root_.Program.wp [] (fun s' => ∃ rcxM stM,
        (∀ [Kraken.Labels] (p : Std.Rco Int64),
          ShiftCountExpr.cl.interpMasked s' p w = vb.toNat % w.bits) ∧
        (w = .W32 ∨ w = .W64 → stM.pf = s.status.pf ∧ stM.zf = s.status.zf ∧ stM.sf = s.status.sf) ∧
        s' = { s with regs := regs0.set64 .rcx rcxM, status := stM })
      E { s with regs := regs0 } := fun m hm => by
    refine _root_.Program.wp_nil ⟨rcxVal, s.status, ?_, fun _ => ⟨rfl, rfl, rfl⟩,
      congrArg (fun rg => { s with regs := rg }) hregs_eq⟩
    intro _ p
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (
      dsimp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take, Width.bits]
      rw [hrcx0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero])
    · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 8), show (2 ^ 5 : Nat) = 32 from rfl,
        ← hvb_nat, Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32)]
    · rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 6 ∣ 2 ^ 8), show (2 ^ 6 : Nat) = 64 from rfl,
        ← hvb_nat, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64)]
  cases w with
  | W32 => exact hwide 5 (.inl ⟨rfl, rfl⟩)
  | W64 => exact hwide 6 (.inr ⟨rfl, rfl⟩)
  | W8 => exact hnarrow 3 (.inl ⟨rfl, rfl⟩)
  | W16 => exact hnarrow 4 (.inr ⟨rfl, rfl⟩)

private theorem rotateRight_sub_eq_rotateLeft {n : Nat} (a : BitVec n) {k : Nat}
    (hk0 : 0 < k) (hk : k < n) :
    a.rotateRight (n - k) = a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft,
    Nat.mod_eq_of_lt (Nat.sub_lt (Nat.lt_trans hk0 hk) hk0), Nat.mod_eq_of_lt hk,
    Nat.sub_sub_self (Nat.le_of_lt hk)]

private theorem fallsTo_bmi2ShiftW_z (w : Width) (hw : w = .W32 ∨ w = .W64) (sk : ShiftKind)
    {bmiOp : Reg w → RegOrMem w → Reg w → Operation w} (hbmi : sk.toBmi2Op? = some bmiOp)
    (s : MachineData) (rd ra rb : Reg64) :
    Directive.FallsTo (insW w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))) s (fun s' =>
      ∃ rv, rv.setWidth w.bits = sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits) ∧
        (w = .W32 → rv = (sk.eval ((s.regs.get64 ra).setWidth w.bits)
          (((s.regs.get64 rb).setWidth w.bits).toNat % w.bits)).setWidth 64) ∧
        s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have hm32 : ∀ n : Nat, n &&& 31 = n % 32 := fun n => by
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hm64 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  cases sk <;> cases hbmi
  all_goals
    rcases hw with rfl | rfl
    · dsimp only [insW, regW]
      simp only [t_step_simp, MachineData.setReg]
      refine hcont _ ⟨_, ?_, ?_, rfl⟩
      · dsimp only [Width.bits, ShiftKind.eval]
        rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq, hm32]; try rfl
      · intro _; dsimp only [Width.bits, ShiftKind.eval]
        rw [BitVec.zeroExtend_eq_setWidth, hm32]; try rfl
    · dsimp only [insW, regW]
      simp only [t_step_simp, MachineData.setReg]
      refine hcont _ ⟨_, ?_, (fun h => by cases h), rfl⟩
      dsimp only [Width.bits, ShiftKind.eval]
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.setWidth_eq, hm64]; try rfl

private theorem fallsTo_rorxW_z (w : Width) (hw : w = .W32 ∨ w = .W64)
    (s : MachineData) (rd ra : Reg64) (cnt : Nat) (hcnt : cnt < w.bits) :
    Directive.FallsTo (insW w (.rorx (regW w rd) (.reg (regW w ra)) (.int64 (Int64.ofNat cnt)))) s
      (fun s' =>
        ∃ rv, rv.setWidth w.bits = ((s.regs.get64 ra).setWidth w.bits).rotateRight cnt ∧
          (w = .W32 → rv = (((s.regs.get64 ra).setWidth w.bits).rotateRight cnt).setWidth 64) ∧
          s' = { s with regs := s.regs.set64 rd rv }) := by
  intro _ _ _ _ _ hcont
  have h256 : cnt < 256 := Nat.lt_of_lt_of_le hcnt (by rcases hw with rfl | rfl <;> decide)
  have htk : ((Int64.ofNat cnt).toBitVec.take 8).toNat = cnt := by
    dsimp only [BitVec.take, Int64.ofNat, Int64.toBitVec]
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero,
      Nat.mod_eq_of_lt (Nat.lt_trans h256 (by decide)), Nat.mod_eq_of_lt h256]
  rcases hw with rfl | rfl <;> (
    dsimp only [insW, regW, Width.bits] at hcnt ⊢
    simp only [t_step_simp, MachineData.setReg]; rw [htk])
  · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 5 : Nat) = 32 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, by rw [BitVec.zeroExtend_eq_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq],
      fun _ => BitVec.zeroExtend_eq_setWidth, rfl⟩
  · rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (2 ^ 6 : Nat) = 64 from rfl, Nat.mod_eq_of_lt hcnt]
    exact hcont _ ⟨_, by rw [BitVec.setWidth_eq, BitVec.setWidth_eq], (fun h => by cases h), rfl⟩

private theorem eq_w32_or_w64_of_wide {w : Width} {b : Bool}
    (h : ((w == .W32 || w == .W64) && b) = true) : w = .W32 ∨ w = .W64 := by
  cases w <;> first | exact .inl rfl | exact .inr rfl | cases h

private theorem opShift_imm_fallback_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (sk : ShiftKind) {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va cb : BitVec w.bits} {s : MachineData}
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hfb : (do
        let setup ← match pa with
          | .gpr ra => some (if ra == rd then [] else [movWI w rd ra])
          | .imm ca => some [moviI rd (ca.setWidth 64)]
          | .vec _ => none
        let clob := if sk.isRot then maskCF ||| maskOF else maskAll
        some (setup ++ [x64InsI w (sk.toOp (.reg (regW w rd))
          (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))], clob)) = some (c, clob)) :
    _root_.Program.wp (emitClean c)
      (OpPostZ z32 w rd (sk.eval va (cb.toNat % w.bits)) clob s) E s := by
  have hcnt_lt : cb.toNat % w.bits < w.bits := Nat.mod_lt _ (width_bits_pos w)
  have hsetup : ∃ seq : List Instr, c = seq ++ [x64InsI w (sk.toOp (.reg (regW w rd))
      (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))] ∧
      clob = (if sk.isRot then maskCF ||| maskOF else maskAll) ∧
      _root_.Program.wp (emitClean seq) (fun s1 => (s1.regs.get64 rd).setWidth w.bits = va ∧
        (∀ r, r ≠ rd → s1.regs.get64 r = s.regs.get64 r) ∧
        s1.dmem = s.dmem ∧ s1.zmms = s.zmms ∧ s1.status = s.status) E s := by
    cases pa with
    | vec _ => cases hfb
    | gpr ra =>
      rcases Prod.mk.inj (Option.some.inj hfb) with ⟨rfl, rfl⟩
      refine ⟨_, rfl, rfl, ?_⟩
      have hopt := wp_optMovW (E := E) w s rd ra (GprHolds.bits_iff w _ _ |>.1 hpa)
      cases hrr : (ra == rd) with
      | true => rw [hrr] at hopt; rw [ite_eq_left rfl] at hopt ⊢; exact hopt
      | false =>
        rw [hrr] at hopt; rw [ite_eq_right Bool.false_ne_true] at hopt ⊢
        rw [emitClean_cons, emitClean_nil]; cases w <;> exact hopt
    | imm ca =>
      rcases hpa with rfl; rcases Prod.mk.inj (Option.some.inj hfb) with ⟨rfl, rfl⟩
      refine ⟨_, rfl, rfl, ?_⟩; rw [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
      rintro _ rfl
      exact ⟨by rw [Reg64s.get64_set64_same, setWidth_64_setWidth],
        fun r hr => Reg64s.get64_set64_of_ne _ rd r _ hr.symm, rfl, rfl, rfl⟩
  rcases hsetup with ⟨seq, rfl, rfl, hwp⟩
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine Program.wp.append hwp ?_; rintro s1 ⟨hrd1, hfr1, hm1, hz1, hst1⟩
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_shiftW_z w sk s1 rd
    (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))) (cb.toNat % w.bits)
    hcnt_lt (fun p => shiftMask_imm_eq w cb p s1))) ?_
  rintro _ ⟨rv, st, hrv, hrvz, hrot, rfl⟩
  refine OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, hrv, hrd1])
    (fun _ hw32 => by rw [Reg64s.get64_set64_same, hrvz hw32, hrd1]) hm1
    ((X64RegFrame.append_scratch (s := s) (s' := s1) (rd := rd)
      fun r hr _ => hfr1 r hr).set64 List.mem_cons_self rv st) hz1 ?_
  cases hr : sk.isRot with
  | true =>
    rw [ite_eq_left rfl]; obtain ⟨h1, h2, h3⟩ := hrot hr
    exact updFlags_maskCF_OF (h1.trans (congrArg StatusFlags.pf hst1))
      (h2.trans (congrArg StatusFlags.zf hst1)) (h3.trans (congrArg StatusFlags.sf hst1))
  | false => rw [ite_eq_right Bool.false_ne_true]; exact updFlags_maskAll _ _

private theorem mem_r11_rd_sc (rd : Reg64) : ∀ r ∈ [Reg64.r11], r ∈ rd :: x64Scratch :=
  fun _ h =>
    List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem mem_r11_rcx_rd_sc (rd : Reg64) : ∀ r ∈ [Reg64.r11], r ∈ .rcx :: rd :: x64Scratch :=
  fun _ h => List.mem_cons_of_mem _ (mem_r11_rd_sc rd _ h)

private theorem opShift_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool) (w : Width)
    (sk : ShiftKind) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hz32 : z32 = true → w = .W32 ∧ match pb with
      | .imm cb => cb.toNat % 32 ≠ 0 | .gpr _ => true | _ => False)
    (hc : opShiftIns w sk pa pb rd = some (c, clob))
    (_hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPostZ z32 w rd (sk.eval va (vb.toNat % w.bits)) clob s) E s := by
  cases pb with
  | vec _ => cases hc
  | imm cb =>
    rcases hpb with rfl; dsimp only [opShiftIns] at hc
    cases hcnt : (cb.toNat % w.bits == 0) with
    | true =>
      rw [hcnt, ite_eq_left rfl] at hc
      have hnz : z32 = false := by
        cases hb : z32 with
        | false => rfl
        | true => have ⟨hw, hne⟩ := hz32 hb; subst hw; exact absurd (beq_iff_eq.1 hcnt) hne
      subst hnz; rw [beq_iff_eq.1 hcnt, sk.eval_zero]
      exact Program.wp.mono (opCopyBits_spec w hc hpa) fun _ h => ⟨h, fun h0 => by cases h0⟩
    | false =>
      rw [hcnt, ite_eq_right Bool.false_ne_true] at hc
      have hcnt_ne : cb.toNat % w.bits ≠ 0 := fun h => by rw [beq_iff_eq.2 h] at hcnt; cases hcnt
      have hcnt_pos : 0 < cb.toNat % w.bits := Nat.pos_of_ne_zero hcnt_ne
      have hcnt_lt : cb.toNat % w.bits < w.bits := Nat.mod_lt _ (width_bits_pos w)
      cases hbmi : ((w == .W32 || w == .W64) && sk.isRot) with
      | true =>
        rw [hbmi, ite_eq_left rfl] at hc
        have hw := eq_w32_or_w64_of_wide hbmi
        have hrot : sk.isRot = true := (Bool.and_eq_true_iff.mp hbmi).2
        have hrot_eq : va.rotateRight (if sk == .rotl then w.bits - cb.toNat % w.bits
            else cb.toNat % w.bits) = sk.eval va (cb.toNat % w.bits) := by
          cases sk <;> try cases hrot
          · exact rotateRight_sub_eq_rotateLeft va hcnt_pos hcnt_lt
          · rfl
        have hrot_lt : (if sk == .rotl then w.bits - cb.toNat % w.bits
            else cb.toNat % w.bits) < w.bits := by
          cases sk == .rotl
          · exact hcnt_lt
          · exact Nat.sub_lt (width_bits_pos w) hcnt_pos
        cases pa with
        | vec _ => cases hc
        | gpr ra =>
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          rw [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_rorxW_z w hw s rd ra _ hrot_lt)) ?_
          rintro _ ⟨rv, hrv, hrvz, rfl⟩
          have hev : rv.setWidth w.bits = sk.eval va (cb.toNat % w.bits) := by
            rw [hrv, (GprHolds.bits_iff w _ _).1 hpa, hrot_eq]
          exact OpPostZ.of_set64 hev
            (fun _ hw32 => by rw [hrvz hw32, (GprHolds.bits_iff w _ _).1 hpa, hrot_eq])
            (updFlags_of_status_eq rfl _)
        | imm ca =>
          rcases hpa with rfl; rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          rw [emitClean_cons, emitClean_nil]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd _)) ?_
          rintro _ rfl
          exact OpPostZ.of_set64 (setWidth_64_setWidth w _) (fun _ _ => rfl)
            (updFlags_of_status_eq rfl _)
      | false =>
        rw [hbmi, ite_eq_right Bool.false_ne_true] at hc
        cases hshl : ((w == .W32 || w == .W64) && sk == .shl) with
        | false =>
          rw [hshl, ite_eq_right Bool.false_ne_true] at hc
          exact opShift_imm_fallback_wp z32 w sk hpa hc
        | true =>
          rw [hshl, ite_eq_left rfl] at hc
          have hw := eq_w32_or_w64_of_wide hshl
          have hsk : sk = .shl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hshl).2
          subst hsk
          cases pa with
          | vec _ | imm _ => exact opShift_imm_fallback_wp z32 w .shl hpa hc
          | gpr ra =>
            cases hsc : AddrScale.ofShift? (cb.toNat % w.bits) with
            | none => rw [hsc] at hc; exact opShift_imm_fallback_wp z32 w .shl hpa hc
            | some sc =>
              rw [hsc] at hc; dsimp only at hc
              cases hne : (ra != rd && ra != .rsp) with
              | false =>
                rw [hne, ite_eq_right Bool.false_ne_true] at hc
                exact opShift_imm_fallback_wp z32 w .shl hpa hc
              | true =>
                rw [hne, ite_eq_left rfl] at hc
                rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
                rw [emitClean_cons, emitClean_nil]
                have hsh : sc.shift = cb.toNat % w.bits := by
                  rcases hn : cb.toNat % w.bits with _ | _ | _ | _ | _ <;>
                    rw [hn] at hsc <;> cases hsc <;> rfl
                have hz : (0 : Int64).toBitVec.setWidth w.bits = 0#w.bits := by
                  rw [show (0 : Int64).toBitVec = 0#64 from rfl, BitVec.setWidth_zero]
                have hra : (s.regs.get64 ra).setWidth w.bits = va := (GprHolds.bits_iff w _ _).1 hpa
                refine Program.wp.mono
                  (Directive.FallsTo.wp (fallsTo_leaIdx_z w hw s rd ra sc 0)) ?_
                rintro _ ⟨rv, hrv, hrvz, rfl⟩
                exact OpPostZ.of_set64 (by rw [hrv, hz, BitVec.add_zero, hra, hsh]; rfl)
                  (fun _ hw32 => by rw [hrvz hw32, hz, BitVec.add_zero, hra, hsh]; rfl)
                  (updFlags_of_status_eq rfl _)
  | gpr rb =>
    dsimp only [opShiftIns] at hc
    have hvb : (s.regs.get64 rb).setWidth w.bits = vb := (GprHolds.bits_iff w _ _).1 hpb
    cases hbmi : ((w == .W32 || w == .W64) && !sk.isRot) with
    | true =>
      rw [hbmi, ite_eq_left rfl] at hc
      have hw := eq_w32_or_w64_of_wide hbmi
      have hnrot : !sk.isRot = true := (Bool.and_eq_true_iff.mp hbmi).2
      obtain ⟨bmiOp, hbmiOp⟩ : ∃ bmiOp, sk.toBmi2Op? = some bmiOp := by
        cases sk <;> first | exact ⟨_, rfl⟩ | cases hnrot
      rw [hbmiOp] at hc
      cases pa with
      | vec _ => cases hc
      | gpr ra =>
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_bmi2ShiftW_z w hw sk hbmiOp s rd ra rb)) ?_
        rintro _ ⟨rv, hrv, hrvz, rfl⟩
        have hev : rv.setWidth w.bits = sk.eval va (vb.toNat % w.bits) := by
          rw [hrv, (GprHolds.bits_iff w _ _).1 hpa, hvb]
        exact OpPostZ.of_set64 hev
          (fun _ hw32 => by rw [hrvz hw32, (GprHolds.bits_iff w _ _).1 hpa, hvb])
          (updFlags_of_status_eq rfl _)
      | imm ca =>
        rcases hpa with rfl; rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
        rw [emitClean_cons, emitClean_cons, emitClean_nil]
        have hrb_ne := (ne_of_not_mem_x64Scratch
          (hargs rb (List.mem_append_right [] List.mem_cons_self))).2
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 (ca.setWidth 64))) ?_
        rintro _ rfl
        refine Program.wp.mono
          (Directive.FallsTo.wp (fallsTo_bmi2ShiftW_z w hw sk hbmiOp _ rd .r11 rb)) ?_
        rintro _ ⟨rv, hrv, hrvz, rfl⟩
        have hev : rv.setWidth w.bits = sk.eval ca (vb.toNat % w.bits) := by
          rw [hrv, Reg64s.get64_set64_same, setWidth_64_setWidth,
            Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_ne.symm, hvb]
        exact OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, hev])
          (fun _ hw32 => by
            rw [Reg64s.get64_set64_same, hrvz hw32, Reg64s.get64_set64_same, setWidth_64_setWidth,
              Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_ne.symm, hvb])
          rfl (((X64RegFrame.of_set64 s .r11 (ca.setWidth 64) s.status).mono
            (mem_r11_rd_sc rd)).set64 List.mem_cons_self rv s.status)
          rfl (updFlags_of_status_eq rfl _)
    | false =>
      rw [hbmi, ite_eq_right Bool.false_ne_true] at hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨d1, hd1, hm⟩
      rcases Prod.mk.inj (Option.some.inj hm) with ⟨rfl, rfl⟩
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits s .r11 hd1 hpa)) ?_
      rintro _ ⟨rv11, hrv11, rfl⟩
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD _ .r10 .rcx)) ?_; rintro _ rfl
      let s2' : MachineData :=
        { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 (s.regs.get64 .rcx) }
      have hfr2 : X64RegFrame s s2' (.rcx :: rd :: x64Scratch) :=
        ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (mem_r11_rcx_rd_sc rd)).set64
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ s.status
      have h10_2 : s2'.regs.get64 .r10 = s.regs.get64 .rcx := by
        dsimp only [s2']; exact Reg64s.get64_set64_same _ _ _
      have h11_2 : s2'.regs.get64 .r11 = rv11 := by
        dsimp only [s2']
        rw [Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide), Reg64s.get64_set64_same]
      have hrcx_step : _root_.Program.wp (if rb == .rcx then [] else [movW w .rcx rb])
          (fun s3 => ∃ rcxVal, rcxVal.setWidth w.bits = vb ∧
            s3.regs.get64 .r11 = rv11 ∧ s3.regs.get64 .r10 = s.regs.get64 .rcx ∧
            s3.regs.get64 .rcx = rcxVal ∧ X64RegFrame s s3 (.rcx :: rd :: x64Scratch) ∧
            s3.dmem = s.dmem ∧ s3.zmms = s.zmms ∧ s3.status = s.status) E s2' := by
        cases hrc : (rb == .rcx) with
        | true =>
          have heq := (beq_reg64_iff rb .rcx).1 hrc; subst heq; rw [ite_eq_left rfl]
          exact _root_.Program.wp_nil ⟨s.regs.get64 .rcx, hvb, h11_2, h10_2,
            by dsimp only [s2']
               rw [Reg64s.get64_set64_of_ne _ .r10 .rcx _ (by decide),
                 Reg64s.get64_set64_of_ne _ .r11 .rcx _ (by decide)],
            hfr2, rfl, rfl, rfl⟩
        | false =>
          rw [ite_eq_right Bool.false_ne_true]
          refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s2' .rcx rb)) ?_
          rintro _ rfl
          have hrb_ne := ne_of_not_mem_x64Scratch
            (hargs rb (List.mem_append_right _ List.mem_cons_self))
          exact ⟨movWVal w (s2'.regs.get64 rb), by
              rw [setWidth_movWVal]; dsimp only [s2']
              rw [Reg64s.get64_set64_of_ne _ .r10 rb _ hrb_ne.1.symm,
                Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_ne.2.symm, hvb],
            by rw [Reg64s.get64_set64_of_ne _ .rcx .r11 _ (by decide), h11_2],
            by rw [Reg64s.get64_set64_of_ne _ .rcx .r10 _ (by decide), h10_2], rfl,
            hfr2.set64 List.mem_cons_self _ s2'.status, rfl, rfl, rfl⟩
      simp only [List.append_eq, List.nil_append, List.append_assoc]
      refine Program.wp.append hrcx_step ?_
      rintro s3 ⟨rcxVal, hrcxVal, h11_3, h10_3, hrcx3, hfr3, hm3, hz3, hst3⟩
      refine Program.wp.append (wp_shiftMaskRcx w s3 s3.regs hrcx3 hrcxVal) ?_
      rintro _ ⟨rcxM, stM, hcl, hstM, rfl⟩
      have hfr4 := hfr3.set64 List.mem_cons_self rcxM stM
      refine Program.wp.cons
        (Directive.FallsTo.wp (fallsTo_shiftW w sk _ .r11 .cl (vb.toNat % w.bits)
          (Nat.mod_lt _ (width_bits_pos w)) hcl)) ?_
      rintro _ ⟨rv11', st5, hrv11', hrot5, rfl⟩
      have hfr5 := hfr4.set64 (w := .r11)
        (mem_r11_rcx_rd_sc rd .r11 List.mem_cons_self) rv11' st5
      have hres11 : rv11'.setWidth w.bits = sk.eval va (vb.toNat % w.bits) := by
        rw [hrv11', Reg64s.get64_set64_of_ne _ .rcx .r11 _ (by decide), h11_3, hrv11]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD _ .rcx .r10)) ?_; rintro _ rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) ?_; rintro _ rfl
      refine OpPostZ.of_regFrame
        (by rw [Reg64s.get64_set64_same, setWidth_movWVal,
          Reg64s.get64_set64_of_ne _ .rcx .r11 _ (by decide), Reg64s.get64_set64_same, hres11])
        (fun _ hw32 => by
          subst hw32; dsimp only [movWVal]
          rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ .rcx .r11 _ (by decide),
            Reg64s.get64_set64_same, hres11])
        hm3 (((hfr5.set64 List.mem_cons_self _ st5).restore_reg fun _ => by
          rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ .r11 .r10 _ (by decide),
            Reg64s.get64_set64_of_ne _ .rcx .r10 _ (by decide), h10_3]).set64
          List.mem_cons_self _ _) hz3 ?_
      cases w with
      | W8 | W16 => exact updFlags_maskAll _ _
      | W32 | W64 =>
        dsimp only; cases hrot : sk.isRot with
        | false => rw [ite_eq_right Bool.false_ne_true]; exact updFlags_maskAll _ _
        | true =>
          rw [ite_eq_left rfl]; obtain ⟨p1, z1, s1⟩ := hrot5 hrot
          obtain ⟨p0, z0, s0⟩ := hstM (by first | exact .inl rfl | exact .inr rfl)
          exact updFlags_maskCF_OF (p1.trans (p0.trans (congrArg StatusFlags.pf hst3)))
            (z1.trans (z0.trans (congrArg StatusFlags.zf hst3)))
            (s1.trans (s0.trans (congrArg StatusFlags.sf hst3)))

public theorem opShift_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opShiftIns w sk pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPost1 (.bits w.bits) rd (sk.eval va (vb.toNat % w.bits)) clob s) E s :=
  Program.wp.mono (opShift_z false w sk (fun h => by cases h) hc hrd hargs hpa hpb) fun _ h => h.1

public theorem opShift_zero32_spec [Host] {E : Int64 → MachineData → Prop} (sk : ShiftKind)
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 32} {s : MachineData}
    (hz : match pb with | .imm cb => cb.toNat % 32 ≠ 0 | .gpr _ => true | _ => False)
    (hc : opShiftIns .W32 sk pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va)
    (hpb : x64Mach.PArgHolds s (.bits 32) pb vb) :
    _root_.Program.wp (emitClean c)
      (OpPostZ true .W32 rd (sk.eval va (vb.toNat % 32)) clob s) E s :=
  opShift_z true .W32 sk (fun _ => ⟨rfl, by cases pb <;> exact hz⟩) hc hrd hargs hpa hpb

/-! ## 4. `opFunnel_spec` (`fshl`/`fshr` via `shld`/`shrd` on `.W32`/`.W64`) -/

private theorem drop_append_shl_eq (n : Nat) (a b : BitVec n) (k : Nat) :
    (((a.append b) <<< k).drop n).setWidth n = ((a ++ b) <<< k).extractLsb' n n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.drop,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    decide_eq_true ((Nat.add_sub_cancel n n).symm ▸ hi), decide_eq_true hi]; rfl

private theorem take_append_shr_eq (n : Nat) (b a : BitVec n) (k : Nat) :
    (((b.append a) >>> k).take n).setWidth n = ((b ++ a) >>> k).extractLsb' 0 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.take]; rfl

private theorem extractLsb'_hi_append (n : Nat) (a b : BitVec n) :
    ((a ++ b) <<< 0).extractLsb' n n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.shiftLeft_zero, BitVec.getLsbD_append,
    decide_eq_true hi, Bool.true_and, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i)),
    Nat.add_sub_cancel_left]

private theorem extractLsb'_lo_append (n : Nat) (b a : BitVec n) :
    ((b ++ a) >>> 0).extractLsb' 0 n = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.ushiftRight_zero, BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem fallsTo_funnelW_z (w : Width) (_hw : w = .W32 ∨ w = .W64) (isRight : Bool)
    (s : MachineData) (d sreg : Reg64) (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Kraken.Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (if isRight then .shrd (.reg (regW w d)) (regW w sreg) ce
      else .shld (.reg (regW w d)) (regW w sreg) ce)) s (fun s' => ∃ rv status,
      (let va := (s.regs.get64 d).setWidth w.bits
       let vb := (s.regs.get64 sreg).setWidth w.bits
       let res := if isRight then ((vb ++ va) >>> k).extractLsb' 0 w.bits
         else ((va ++ vb) <<< k).extractLsb' w.bits w.bits
       rv.setWidth w.bits = res ∧ (w = .W32 → rv = res.setWidth 64)) ∧
      s' = { s with regs := s.regs.set64 d rv, status }) := by
  intro _ p next _ P hcont
  let va : BitVec w.bits := (s.regs.get64 d).setWidth w.bits
  let vb : BitVec w.bits := (s.regs.get64 sreg).setWidth w.bits
  have hle : ¬ (w.bits < k) := Nat.not_lt.2 (Nat.le_of_lt hk_lt)
  have finish : ∀ (st : StatusFlags) (v : BitVec w.bits),
      v = (if isRight then ((vb ++ va) >>> k).extractLsb' 0 w.bits
           else ((va ++ vb) <<< k).extractLsb' w.bits w.bits) →
      (next { s with regs := s.regs.set (regW w d) v, status := st }).All P := by
    intro st v hv
    obtain ⟨rv, hrv, hrvz, hs⟩ := setRegW_eq_set64_z w s d v st
    exact hs ▸ hcont _ ⟨rv, st, ⟨hrv.trans hv, fun hw32 => (hrvz hw32).trans (by rw [hv])⟩, rfl⟩
  rw [directive_interp_insW]
  by_cases hk0 : k = 0
  · subst hk0
    cases isRight <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Operation.interp, RegOrMem.interp, Reg.interp,
        MachineData.set, MachineData.setReg, Kraken.Effects.All]
      rw [hk p, get_regW, get_regW])
    · exact finish s.status va (extractLsb'_hi_append w.bits va vb).symm
    · exact finish s.status va (extractLsb'_lo_append w.bits vb va).symm
  · have hk0' : (k == 0) = false := beq_false_of_ne hk0
    cases isRight <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Operation.interp, RegOrMem.interp, Reg.interp,
        MachineData.set, MachineData.setReg, Kraken.Effects.All]
      rw [hk p, hk0', get_regW, get_regW]
      simp only [Bool.false_eq_true, ↓reduceIte, hle]
      dsimp only [Kraken.Effects.All]
      intro _af
      refine effects_all_ite_undefined _ _ _ _ fun _of => ?_)
    · exact finish _ _ (drop_append_shl_eq w.bits va vb k)
    · exact finish _ _ (take_append_shr_eq w.bits vb va k)

private theorem fallsTo_funnelW (w : Width) (hw : w = .W32 ∨ w = .W64) (isRight : Bool)
    (s : MachineData) (ce : ShiftCountExpr) (k : Nat) (hk_lt : k < w.bits)
    (hk : ∀ [Kraken.Labels] (p : Std.Rco Int64), ce.interpMasked s p w = k) :
    Directive.FallsTo (insW w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) ce
      else .shld (.reg (regW w .r11)) (regW w .r10) ce)) s (fun s' => ∃ rv status,
      (let va := (s.regs.get64 .r11).setWidth w.bits
       let vb := (s.regs.get64 .r10).setWidth w.bits
       rv.setWidth w.bits = if isRight then ((vb ++ va) >>> k).extractLsb' 0 w.bits
         else ((va ++ vb) <<< k).extractLsb' w.bits w.bits) ∧
      s' = { s with regs := s.regs.set64 .r11 rv, status }) :=
  fun _ _ _ _ hcont => fallsTo_funnelW_z w hw isRight s .r11 .r10 ce k hk_lt hk _ _ _ _
    fun s' ⟨rv, st, h1, h2⟩ => hcont s' ⟨rv, st, h1.1, h2⟩

private theorem wp_xorSwap64 [Host] {E : Int64 → MachineData → Prop} (s : MachineData)
    (a b : Reg64) (hne : a ≠ b) {rest : List Directive} {Q : MachineData → Prop}
    (hk : ∀ st',
      _root_.Program.wp rest Q E
        { s with
          regs := (s.regs.set64 a (s.regs.get64 b)).set64 b (s.regs.get64 a),
          status := st' }) :
    _root_.Program.wp (ins (.xor (.reg (q a)) (.reg (q b))) ::
        ins (.xor (.reg (q b)) (.reg (q a))) :: ins (.xor (.reg (q a)) (.reg (q b))) :: rest)
      Q E s := by
  have xor1 : ∀ (st : MachineData) (x y : Reg64),
      Directive.FallsTo (ins (.xor (.reg (q x)) (.reg (q y)))) st fun st' =>
      ∃ s1, st' = { st with
        regs := st.regs.set64 x (st.regs.get64 x ^^^ st.regs.get64 y), status := s1 } := by
    intro st x y _ _ _ _ _ hkt; dsimp only [q]; simp only [t_step_simp]
    intro _; exact hkt _ ⟨_, rfl⟩
  refine Program.wp.cons (Directive.FallsTo.wp (xor1 s a b)) ?_; rintro _ ⟨_, rfl⟩
  refine Program.wp.cons (Directive.FallsTo.wp (xor1 _ b a)) ?_; rintro _ ⟨_, rfl⟩
  refine Program.wp.cons (Directive.FallsTo.wp (xor1 _ a b)) ?_; rintro _ ⟨st3, rfl⟩; dsimp only
  refine Eq.mp (congrArg (fun rg => _root_.Program.wp rest Q E { s with regs := rg, status := st3 })
    (Reg64s.ext_get64 (regs' := (s.regs.set64 a (s.regs.get64 b)).set64 b (s.regs.get64 a))
      fun r => ?_)).symm (hk st3)
  simp only [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ a b _ hne,
    Reg64s.get64_set64_of_ne _ b a _ hne.symm]
  by_cases ha : r = a
  · rw [ha, Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ b a _ hne.symm,
      Reg64s.get64_set64_same]
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
    cases (s.regs.get64 a).getLsbD i <;> cases (s.regs.get64 b).getLsbD i <;> rfl
  · by_cases hb : r = b
    · rw [hb, Reg64s.get64_set64_of_ne _ a b _ hne, Reg64s.get64_set64_same,
        Reg64s.get64_set64_same]
      apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_xor]
      cases (s.regs.get64 a).getLsbD i <;> cases (s.regs.get64 b).getLsbD i <;> rfl
    · rw [Reg64s.get64_set64_of_ne _ a r _ (Ne.symm ha),
        Reg64s.get64_set64_of_ne _ b r _ (Ne.symm hb),
        Reg64s.get64_set64_of_ne _ a r _ (Ne.symm ha),
        Reg64s.get64_set64_of_ne _ b r _ (Ne.symm hb),
        Reg64s.get64_set64_of_ne _ a r _ (Ne.symm ha)]

public theorem wp_argPair11_10 [Host] {E : Int64 → MachineData → Prop} (w : Width) (s : MachineData)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {va vb : BitVec w.bits} {d1 d2 : Instr}
    (hd1 : argToBitsI w .r11 pa = some d1) (hd2 : argToBitsI w .r10 pb = some d2)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpb_sc : ∀ r ∈ pb.gprs, r ∉ x64Scratch) {rest : List Directive} {Q : MachineData → Prop}
    (hk : ∀ rv11 rv10, rv11.setWidth w.bits = va → rv10.setWidth w.bits = vb →
      _root_.Program.wp rest Q E { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }) :
    _root_.Program.wp (.instr d1 :: .instr d2 :: rest) Q E s := by
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits s .r11 hd1 hpa)) ?_
  rintro _ ⟨rv11, hrv11, rfl⟩
  have hpb1 := x64_pargHolds_bits_set64 .r11 rv11 s.status hpb
    fun r hr => (ne_of_not_mem_x64Scratch (hpb_sc r hr)).2
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits _ .r10 hd2 hpb1)) ?_
  rintro _ ⟨rv10, hrv10, rfl⟩; exact hk rv11 rv10 hrv11 hrv10

/-- Registers potentially modified by `funnelImmSeq` (`⊆ rd :: x64Scratch`). -/
@[expose] public def funnelImmClobRegs (w : Width)
    (dstArg srcArg : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) : List Reg64 :=
  match dstArg, srcArg with
  | .gpr rDst, .gpr rSrc => if rDst == rd || rSrc != rd then [rd] else [rd, .r11]
  | .imm _, .gpr rSrc => if rSrc != rd then [rd] else [rd, .r11]
  | .gpr _, .imm _ => [rd, .r10]
  | _, _ => rd :: x64Scratch

private def FunnelClobPost (z32 : Bool) (w : Width) (rd : Reg64) (want : BitVec w.bits)
    (clobs : List Reg64) (clob : FlagMask) (s s' : MachineData) : Prop :=
  GprHolds (s'.regs.get64 rd) (.bits w.bits) want ∧
    (z32 = true → w = .W32 → s'.regs.get64 rd = want.setWidth 64) ∧
    s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' clobs [] clob

private theorem funnelImm_direct_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (isRight : Bool) (rd rSrc : Reg64)
    (clobs : List Reg64) (cb vDst vSrc : BitVec w.bits) (s s1 : MachineData)
    (hmem : rd ∈ clobs) (hd1' : (s1.regs.get64 rd).setWidth w.bits = vDst)
    (hs1' : (s1.regs.get64 rSrc).setWidth w.bits = vSrc) (hfr1 : X64RegFrame s s1 clobs)
    (hm1 : s1.dmem = s.dmem) (hz1 : s1.zmms = s.zmms) :
    let immCnt := ShiftCountExpr.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))
    let want := if isRight then ((vSrc ++ vDst) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
      else ((vDst ++ vSrc) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits
    _root_.Program.wp [insW w (if isRight then .shrd (.reg (regW w rd)) (regW w rSrc) immCnt
        else .shld (.reg (regW w rd)) (regW w rSrc) immCnt)]
      (FunnelClobPost z32 w rd want clobs maskAll s) E s1 := by
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_funnelW_z w hw isRight s1 rd rSrc _
    (cb.toNat % w.bits) (Nat.mod_lt _ (width_bits_pos w)) (fun p => shiftMask_imm_eq w cb p s1))) ?_
  rintro _ ⟨rv, st, ⟨hrv, hrvz⟩, rfl⟩
  rw [hd1', hs1'] at hrv hrvz
  exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, hrv]),
    fun _ hw32 => by rw [Reg64s.get64_set64_same, hrvz hw32],
    hm1, x64_frame_of_eq (hfr1.set64 hmem rv st) hz1 (updFlags_maskAll _ _)⟩

private theorem funnelImm_viaR11_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (isRight : Bool) (rd rSrc : Reg64)
    (clobs : List Reg64) (cb vDst vSrc : BitVec w.bits) (s s1 : MachineData)
    (hrd_c : rd ∈ clobs) (hr11_c : .r11 ∈ clobs)
    (h11 : (s1.regs.get64 .r11).setWidth w.bits = vDst)
    (hs1' : (s1.regs.get64 rSrc).setWidth w.bits = vSrc) (hfr1 : X64RegFrame s s1 clobs)
    (hm1 : s1.dmem = s.dmem) (hz1 : s1.zmms = s.zmms) :
    let immCnt := ShiftCountExpr.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))
    let want := if isRight then ((vSrc ++ vDst) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
      else ((vDst ++ vSrc) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits
    _root_.Program.wp [insW w (if isRight then .shrd (.reg (regW w .r11)) (regW w rSrc) immCnt
        else .shld (.reg (regW w .r11)) (regW w rSrc) immCnt), movW w rd .r11]
      (FunnelClobPost z32 w rd want clobs maskAll s) E s1 := by
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_funnelW_z w hw isRight s1 .r11 rSrc _
    (cb.toNat % w.bits) (Nat.mod_lt _ (width_bits_pos w)) (fun p => shiftMask_imm_eq w cb p s1))) ?_
  rintro _ ⟨rv11, st, ⟨hrv11, _⟩, rfl⟩
  rw [h11, hs1'] at hrv11
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) ?_; rintro _ rfl
  exact ⟨(GprHolds.bits_iff w _ _).2 (by
      rw [Reg64s.get64_set64_same, setWidth_movWVal, Reg64s.get64_set64_same, hrv11]),
    fun _ hw32 => by
      subst hw32; dsimp only [movWVal]
      rw [Reg64s.get64_set64_same, Reg64s.get64_set64_same, hrv11],
    hm1, x64_frame_of_eq ((hfr1.set64 hr11_c rv11 st).set64 hrd_c _ st) hz1
      (updFlags_maskAll _ _)⟩

private theorem funnelImmSeq_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (isRight : Bool)
    {dstArg srcArg : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {dDst dSrc : Instr} {cb vDst vSrc : BitVec w.bits} {s : MachineData}
    (hd1 : argToBitsI w .r11 dstArg = some dDst) (hd2 : argToBitsI w .r10 srcArg = some dSrc)
    (hrd : rd ∉ x64Scratch)
    (hs_sc : ∀ r ∈ srcArg.gprs, r ∉ x64Scratch)
    (hd_h : x64Mach.PArgHolds s (.bits w.bits) dstArg vDst)
    (hs_h : x64Mach.PArgHolds s (.bits w.bits) srcArg vSrc) :
    let want := if isRight then ((vSrc ++ vDst) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
      else ((vDst ++ vSrc) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits
    _root_.Program.wp
      (emitClean (funnelImmSeq w isRight dstArg srcArg dDst dSrc
        (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))) rd))
      (FunnelClobPost z32 w rd want (funnelImmClobRegs w dstArg srcArg rd) maskAll s) E s := by
  have hrd_sc := ne_of_not_mem_x64Scratch hrd
  have h11_2 : ∀ r ∈ [Reg64.r11], r ∈ [rd, .r11] :=
    fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ List.mem_cons_self
  cases dstArg with
  | vec _ => cases hd1
  | gpr rDst =>
    have hrDst : (s.regs.get64 rDst).setWidth w.bits = vDst := (GprHolds.bits_iff w _ _).1 hd_h
    cases srcArg with
    | vec _ => cases hd2
    | gpr rSrc =>
      have hrSrc : (s.regs.get64 rSrc).setWidth w.bits = vSrc := (GprHolds.bits_iff w _ _).1 hs_h
      have hrSrc_sc := ne_of_not_mem_x64Scratch (hs_sc rSrc List.mem_cons_self)
      dsimp only [funnelImmSeq, funnelImmClobRegs]
      cases h1 : (rDst == rd) with
      | true =>
        have h1' := (beq_reg64_iff rDst rd).1 h1; subst rDst
        rw [Bool.true_or, ite_eq_left rfl, ite_eq_left rfl, emitClean_cons, emitClean_nil]
        exact funnelImm_direct_wp z32 w hw isRight rd rSrc [rd] cb vDst vSrc s s
          List.mem_cons_self hrDst hrSrc (X64RegFrame.refl s _) rfl rfl
      | false =>
        rw [Bool.false_or, ite_eq_right Bool.false_ne_true]
        cases h2 : (rSrc != rd) with
        | true =>
          have h2' : rSrc ≠ rd := (bne_reg64_iff rSrc rd).1 h2
          rw [ite_eq_left rfl, ite_eq_left rfl, emitClean_cons, emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s rd rDst)) ?_; rintro _ rfl
          exact funnelImm_direct_wp z32 w hw isRight rd rSrc [rd] cb vDst vSrc s _
            List.mem_cons_self (by rw [Reg64s.get64_set64_same, setWidth_movWVal, hrDst])
            (by rw [Reg64s.get64_set64_of_ne _ rd rSrc _ h2'.symm, hrSrc])
            (X64RegFrame.of_set64 s rd _ s.status) rfl rfl
        | false =>
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
            emitClean_cons, emitClean_cons, emitClean_cons, emitClean_nil]
          refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s .r11 rDst)) ?_
          rintro _ rfl
          exact funnelImm_viaR11_wp z32 w hw isRight rd rSrc [rd, .r11] cb vDst vSrc s _
            List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
            (by rw [Reg64s.get64_set64_same, setWidth_movWVal, hrDst])
            (by rw [Reg64s.get64_set64_of_ne _ .r11 rSrc _ hrSrc_sc.2.symm, hrSrc])
            ((X64RegFrame.of_set64 s .r11 _ s.status).mono h11_2) rfl rfl
    | imm cSrc =>
      have hvs : cSrc = vSrc := hs_h
      dsimp only [funnelImmSeq, funnelImmClobRegs]
      simp only [emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      refine Program.wp.append (wp_optMovW w s rd rDst hrDst) ?_
      rintro s1 ⟨hrd1, hne1, hm1, hz1, _⟩
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r10 (cSrc.setWidth 64))) ?_
      rintro _ rfl
      have hfr1 : X64RegFrame s s1 [rd, .r10] :=
        fun r hr => hne1 r fun e => hr (e ▸ List.mem_cons_self)
      exact funnelImm_direct_wp z32 w hw isRight rd .r10 [rd, .r10] cb vDst vSrc s _
        List.mem_cons_self (by rw [Reg64s.get64_set64_of_ne _ .r10 rd _ hrd_sc.1.symm, hrd1])
        (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hvs])
        (hfr1.set64 (List.mem_cons_of_mem _ List.mem_cons_self) _ s1.status) hm1 hz1
  | imm cDst =>
    have hvd : cDst = vDst := hd_h
    cases srcArg with
    | vec _ => cases hd2
    | gpr rSrc =>
      have hrSrc : (s.regs.get64 rSrc).setWidth w.bits = vSrc := (GprHolds.bits_iff w _ _).1 hs_h
      have hrSrc_sc := ne_of_not_mem_x64Scratch (hs_sc rSrc List.mem_cons_self)
      dsimp only [funnelImmSeq, funnelImmClobRegs]
      cases h2 : (rSrc != rd) with
      | true =>
        have h2' : rSrc ≠ rd := (bne_reg64_iff rSrc rd).1 h2
        rw [ite_eq_left rfl, ite_eq_left rfl, emitClean_cons, emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rd (cDst.setWidth 64))) ?_
        rintro _ rfl
        exact funnelImm_direct_wp z32 w hw isRight rd rSrc [rd] cb vDst vSrc s _
          List.mem_cons_self (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hvd])
          (by rw [Reg64s.get64_set64_of_ne _ rd rSrc _ h2'.symm, hrSrc])
          (X64RegFrame.of_set64 s rd _ s.status) rfl rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
          emitClean_cons, emitClean_cons, emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 (cDst.setWidth 64))) ?_
        rintro _ rfl
        exact funnelImm_viaR11_wp z32 w hw isRight rd rSrc [rd, .r11] cb vDst vSrc s _
          List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
          (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth, hvd])
          (by rw [Reg64s.get64_set64_of_ne _ .r11 rSrc _ hrSrc_sc.2.symm, hrSrc])
          ((X64RegFrame.of_set64 s .r11 _ s.status).mono h11_2) rfl rfl
    | imm cSrc =>
      dsimp only [funnelImmSeq, funnelImmClobRegs]
      rw [emitClean_cons, emitClean_cons, emitClean_cons, emitClean_cons, emitClean_nil]
      refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
      have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
          (rd :: x64Scratch) :=
        ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (mem_r11_rd_sc rd)).set64
          (List.mem_cons_of_mem _ List.mem_cons_self) rv10 s.status
      exact funnelImm_viaR11_wp z32 w hw isRight rd .r10 (rd :: x64Scratch) cb vDst vSrc s _
        List.mem_cons_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by rw [Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide), Reg64s.get64_set64_same, hrv11])
        (by rw [Reg64s.get64_set64_same, hrv10]) hfr2 rfl rfl

private theorem funnelImmClobRegs_sub (w : Width)
    (dstArg srcArg : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    ∀ r ∈ funnelImmClobRegs w dstArg srcArg rd, r ∈ rd :: x64Scratch := by
  have h10 : ∀ r ∈ [rd, .r10], r ∈ rd :: x64Scratch := fun r hr =>
    (List.mem_cons.mp hr).elim (· ▸ List.mem_cons_self)
      fun h => List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have h11 : ∀ r ∈ [rd, .r11], r ∈ rd :: x64Scratch := fun r hr =>
    (List.mem_cons.mp hr).elim (· ▸ List.mem_cons_self) (mem_r11_rd_sc rd r)
  have h1 : ∀ r ∈ [rd], r ∈ rd :: x64Scratch :=
    fun _ hr => List.mem_singleton.mp hr ▸ List.mem_cons_self
  intro r hr; cases dstArg <;> cases srcArg <;> try exact hr
  · dsimp only [funnelImmClobRegs] at hr
    cases hb : (_ == rd || _ != rd) <;> rw [hb] at hr <;> first | exact h11 r hr | exact h1 r hr
  · exact h10 r hr
  · dsimp only [funnelImmClobRegs] at hr
    cases hb : (_ != rd) <;> rw [hb] at hr <;> first | exact h11 r hr | exact h1 r hr

private theorem opCopyBits_rd_frame [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧ pa ≠ .gpr rd)
    (hc : opCopyBitsIns w pa rd = some (c, clob))
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va) :
    _root_.Program.wp (emitClean c) (FunnelClobPost z32 w rd va [rd] clob s) E s := by
  cases pa with
  | vec _ => cases hc
  | imm ca =>
    rcases hpa with rfl; dsimp only [opCopyBitsIns] at hc
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD s rd (ca.setWidth 64))) ?_
    rintro _ rfl
    exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth]),
      fun _ _ => by rw [Reg64s.get64_set64_same], rfl,
      x64_frame_of_eq (X64RegFrame.of_set64 s rd _ s.status) rfl (updFlags_of_status_eq rfl _)⟩
  | gpr rs =>
    dsimp only [opCopyBitsIns] at hc
    cases hrr : (rs == rd) with
    | true =>
      have heq := (beq_reg64_iff rs rd).1 hrr; subst rs
      rw [hrr, ite_eq_left rfl] at hc; rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact _root_.Program.wp_nil ⟨hpa, fun hz1 _ => absurd rfl (hz hz1).2, rfl,
        Machine.Frame.refl _ _ _ _ _⟩
    | false =>
      rw [hrr, ite_eq_right Bool.false_ne_true] at hc
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s rd rs)) ?_; rintro _ rfl
      have hra := (GprHolds.bits_iff w _ _).1 hpa
      exact ⟨(GprHolds.bits_iff w _ _).2 (by rw [Reg64s.get64_set64_same, setWidth_movWVal, hra]),
        fun _ hw32 => by subst hw32; rw [Reg64s.get64_set64_same]; dsimp only [movWVal]; rw [hra],
        rfl,
        x64_frame_of_eq (X64RegFrame.of_set64 s rd _ s.status) rfl (updFlags_of_status_eq rfl _)⟩

public theorem opFunnel_imm_clob_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (isRight : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {cb : BitVec w.bits} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧
      (cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd))
    (hc : opFunnelIns w isRight pa pb (.imm cb) rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    let want := if isRight then ((va ++ vb) >>> (cb.toNat % w.bits)).extractLsb' 0 w.bits
      else ((va ++ vb) <<< (cb.toNat % w.bits)).extractLsb' w.bits w.bits
    let clobs := if cb.toNat % w.bits == 0 then [rd]
      else funnelImmClobRegs w (if isRight then pb else pa) (if isRight then pa else pb) rd
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHolds (s'.regs.get64 rd) (.bits w.bits) want ∧
      (z32 = true → w = .W32 → s'.regs.get64 rd = want.setWidth 64) ∧
      s'.dmem = s.dmem ∧ x64Mach.Frame x64CondReads s s' clobs [] clob) E s := by
  intro want clobs
  have hd_h : x64Mach.PArgHolds s (.bits w.bits) (if isRight then pb else pa)
      (if isRight then vb else va) := by cases isRight <;> assumption
  have hs_h : x64Mach.PArgHolds s (.bits w.bits) (if isRight then pa else pb)
      (if isRight then va else vb) := by cases isRight <;> assumption
  have hs_sc : ∀ r ∈ (if isRight then pa else pb).gprs, r ∉ x64Scratch := fun r hr => by
    cases isRight
    · exact hargs r (List.mem_append.2 (.inr hr))
    · exact hargs r (List.mem_append.2 (.inl hr))
  dsimp only [opFunnelIns] at hc
  cases hcnt : (cb.toNat % w.bits == 0) with
  | true =>
    rw [hcnt, ite_eq_left rfl] at hc
    rw [show clobs = [rd] from by dsimp only [clobs]; rw [hcnt, ite_eq_left rfl]]
    rw [show want = if isRight then vb else va from by
      dsimp only [want]; rw [beq_iff_eq.1 hcnt]; rcases hw with rfl | rfl <;> cases isRight <;>
        first | exact extractLsb'_hi_append _ va vb | exact extractLsb'_lo_append _ va vb]
    exact opCopyBits_rd_frame z32 w (fun hz1 => by
      obtain ⟨rfl, h⟩ := hz hz1
      exact ⟨rfl, h.resolve_left fun h0 => h0 (beq_iff_eq.1 hcnt)⟩) hc hd_h
  | false =>
    rw [hcnt, ite_eq_right Bool.false_ne_true] at hc
    rw [show clobs = funnelImmClobRegs w (if isRight then pb else pa)
        (if isRight then pa else pb) rd from by
      dsimp only [clobs]; rw [hcnt, ite_eq_right Bool.false_ne_true]]
    rcases Option.bind_eq_some_iff.mp hc with ⟨dDst, hd1, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨dSrc, hd2, h2⟩
    rcases Prod.mk.inj (Option.some.inj h2) with ⟨rfl, rfl⟩
    cases isRight <;> exact funnelImmSeq_wp z32 w hw _ hd1 hd2 hrd hs_sc hd_h hs_h

private theorem opFunnel_tail_wp [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64) (isRight : Bool) (rd : Reg64) (hrd : rd ∉ x64Scratch)
    (va vb vc : BitVec w.bits) (s s2 : MachineData) {rest : List Directive}
    {ce : ShiftCountExpr} {restoreRcx : Bool} {rv11 rv10 : BitVec 64}
    (hrv11 : rv11.setWidth w.bits = if isRight then vb else va)
    (hrv10 : rv10.setWidth w.bits = if isRight then va else vb)
    (h11 : s2.regs.get64 .r11 = rv11) (h10 : s2.regs.get64 .r10 = rv10)
    (hm : s2.dmem = s.dmem) (hz2 : s2.zmms = s.zmms)
    (hce : ∀ [Kraken.Labels] (p : Std.Rco Int64), ce.interpMasked s2 p w = vc.toNat % w.bits)
    (hrest : rest = (if restoreRcx then [movD .rcx rd] else []) ++ [movW w rd .r11])
    (hfr2 : X64RegFrame s s2 (if restoreRcx then .rcx :: rd :: x64Scratch else rd :: x64Scratch))
    (hsav : restoreRcx = true → s2.regs.get64 rd = s.regs.get64 .rcx) :
    let want := if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
      else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits
    _root_.Program.wp (insW w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) ce
      else .shld (.reg (regW w .r11)) (regW w .r10) ce) :: rest)
      (OpPostZ z32 w rd want maskAll s) E s2 := by
  refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_funnelW w hw isRight s2 ce
    (vc.toNat % w.bits) (Nat.mod_lt _ (width_bits_pos w)) hce)) ?_
  rintro _ ⟨rv11', st3, hrv11', rfl⟩; subst hrest
  have hres11 : rv11'.setWidth w.bits =
      if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
      else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits := by
    rw [hrv11', h11, h10, hrv11, hrv10]; cases isRight <;> rfl
  have hmv : _root_.Program.wp (if restoreRcx then [movD .rcx rd] else []) (fun s4 =>
      (s4.regs.get64 .r11).setWidth w.bits =
        (if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
         else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits) ∧
      X64RegFrame s s4 (rd :: x64Scratch) ∧ s4.dmem = s.dmem ∧ s4.zmms = s.zmms)
      E { s2 with regs := s2.regs.set64 .r11 rv11', status := st3 } := by
    cases restoreRcx with
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at hfr2 ⊢
      exact _root_.Program.wp_nil ⟨by rw [Reg64s.get64_set64_same, hres11],
        hfr2.set64 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rv11' st3,
        hm, hz2⟩
    | true =>
      rw [ite_eq_left rfl] at hfr2 ⊢
      have hfr3 : X64RegFrame s { s2 with regs := s2.regs.set64 .r11 rv11', status := st3 }
          (.rcx :: rd :: x64Scratch) :=
        hfr2.set64 (mem_r11_rcx_rd_sc rd .r11 List.mem_cons_self) rv11' st3
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movD _ .rcx rd)) ?_; rintro _ rfl
      have hrd_11 : rd ≠ .r11 := (ne_of_not_mem_x64Scratch hrd).2
      refine ⟨by rw [Reg64s.get64_set64_of_ne _ .rcx .r11 _ (by decide), Reg64s.get64_set64_same,
          hres11],
        (hfr3.set64 List.mem_cons_self _ st3).restore_reg fun _ => by
          rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ .r11 rd _ hrd_11.symm, hsav rfl],
        hm, hz2⟩
  refine Program.wp.append hmv ?_; rintro s4 ⟨h11_4, hfr4, hm4, hz4⟩
  refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w s4 rd .r11)) ?_; rintro _ rfl
  refine OpPostZ.of_regFrame (by rw [Reg64s.get64_set64_same, setWidth_movWVal, h11_4])
    (fun _ hw32 => by subst hw32; dsimp only [movWVal]; rw [Reg64s.get64_set64_same, h11_4])
    hm4 (hfr4.set64 List.mem_cons_self _ s4.status) hz4 (updFlags_maskAll _ _)

private theorem wp_optMovRcx [Host] {E : Int64 → MachineData → Prop} (s0 : MachineData)
    (rc : Reg64) :
    _root_.Program.wp (emitClean (if rc == .rcx then [] else [movI .rcx rc])) (fun s' =>
      s'.regs.get64 .rcx = s0.regs.get64 rc ∧
      (∀ r, r ≠ .rcx → s'.regs.get64 r = s0.regs.get64 r) ∧
      s'.dmem = s0.dmem ∧ s'.zmms = s0.zmms ∧ s'.status = s0.status) E s0 := by
  cases hrc : (rc == .rcx) with
  | true =>
    have heq := (beq_reg64_iff rc .rcx).1 hrc; subst heq; rw [ite_eq_left rfl, emitClean_nil]
    exact _root_.Program.wp_nil ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true, emitClean_cons, emitClean_nil]
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movD s0 .rcx rc)) ?_; rintro _ rfl
    exact ⟨by dsimp only; exact Reg64s.get64_set64_same _ _ _,
      fun r hr => Reg64s.get64_set64_of_ne _ .rcx r _ hr.symm, rfl, rfl, rfl⟩

private theorem opFunnel_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (hw : w = .W32 ∨ w = .W64)
    (isRight : Bool) {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb vc : BitVec w.bits} {s : MachineData}
    (hz : z32 = true → w = .W32 ∧
      match pc with
      | .gpr _ => True
      | .imm cb => cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd
      | .vec _ => False)
    (hc : opFunnelIns w isRight pa pb pc rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpc : x64Mach.PArgHolds s (.bits w.bits) pc vc) :
    _root_.Program.wp (emitClean c) (OpPostZ z32 w rd
      (if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
       else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits) clob s) E s := by
  have hd_h : x64Mach.PArgHolds s (.bits w.bits) (if isRight then pb else pa)
      (if isRight then vb else va) := by cases isRight <;> assumption
  have hs_h : x64Mach.PArgHolds s (.bits w.bits) (if isRight then pa else pb)
      (if isRight then va else vb) := by cases isRight <;> assumption
  have hs_sc : ∀ r ∈ (if isRight then pa else pb).gprs, r ∉ x64Scratch := fun r hr => by
    cases isRight
    · exact hargs r (List.mem_append.2 (.inl (List.mem_append.2 (.inr hr))))
    · exact hargs r (List.mem_append.2 (.inl (List.mem_append.2 (.inl hr))))
  cases pc with
  | vec _ => cases hc
  | imm cb =>
    rcases hpc with rfl
    have hargs2 : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch :=
      fun r hr => hargs r (List.mem_append.2 (.inl hr))
    refine Program.wp.mono (opFunnel_imm_clob_wp z32 w hw isRight hz hc hrd hargs2 hpa hpb) ?_
    rintro _ ⟨hhold, hzv, hm, hfr⟩
    refine ⟨⟨hhold, hm, hfr.weaken (fun r hr => ?_) (fun _ hf => hf) (BitVec.and_not_self _)⟩, hzv⟩
    cases hcnt : (cb.toNat % w.bits == 0)
    · rw [hcnt, ite_eq_right Bool.false_ne_true] at hr; exact funnelImmClobRegs_sub w _ _ rd r hr
    · rw [hcnt, ite_eq_left rfl] at hr; exact List.mem_singleton.mp hr ▸ List.mem_cons_self
  | gpr rc =>
    dsimp only [opFunnelIns] at hc
    rcases Option.bind_eq_some_iff.mp hc with ⟨dDst, hd1, h1⟩
    rcases Option.bind_eq_some_iff.mp h1 with ⟨dSrc, hd2, h2⟩
    have hc_reg := (GprHolds.bits_iff w _ _).1 hpc
    have hrc_mod' : ∀ (s0 : MachineData), s0.regs.get64 .rcx = s.regs.get64 rc →
        ∀ [Kraken.Labels] (p : Std.Rco Int64),
          ShiftCountExpr.cl.interpMasked s0 p w = vc.toNat % w.bits := by
      intro s0 hget _ p; have hrcx0 : s0.regs.rcx.toBitVec = s.regs.get64 rc := hget
      have hvc := congrArg BitVec.toNat hc_reg; rw [BitVec.toNat_setWidth] at hvc
      rcases hw with rfl | rfl <;> (
        dsimp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, BitVec.take, Width.bits]
          at hvc ⊢
        rw [hrcx0, BitVec.extractLsb'_toNat, Nat.shiftRight_zero])
      · rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 8),
          ← Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2 ^ 32), hvc]
      · rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 8),
          ← Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 2 ^ 64), hvc]
    have hrc_sc := ne_of_not_mem_x64Scratch (hargs rc (List.mem_append_right _ List.mem_cons_self))
    have hrd_sc := ne_of_not_mem_x64Scratch hrd
    cases hrcx : (rd == .rcx) with
    | true =>
      have hrd_c : rd = .rcx := (beq_reg64_iff rd .rcx).1 hrcx; subst hrd_c
      rw [hrcx, ite_eq_left rfl] at h2; rcases Prod.mk.inj (Option.some.inj h2) with ⟨rfl, rfl⟩
      simp only [List.cons_append, emitClean_cons]
      refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
      have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
          (.rcx :: x64Scratch) :=
        ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (mem_r11_rd_sc .rcx)).set64
          (List.mem_cons_of_mem _ List.mem_cons_self) rv10 s.status
      change _root_.Program.wp (emitClean ((if rc == .rcx then [] else [movI .rcx rc]) ++
        [x64InsI w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) .cl
          else .shld (.reg (regW w .r11)) (regW w .r10) .cl), movWI w .rcx .r11])) _ E _
      rw [emitClean_append]
      refine Program.wp.append (wp_optMovRcx _ rc) ?_
      rintro s3 ⟨hrcx3, hne3, hm3, hz3, _⟩
      rw [emitClean_cons, emitClean_cons, emitClean_nil]
      exact opFunnel_tail_wp z32 w hw isRight .rcx hrd va vb vc s s3 (restoreRcx := false)
        hrv11 hrv10
        (by rw [hne3 .r11 (by decide), Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide),
          Reg64s.get64_set64_same])
        (by rw [hne3 .r10 (by decide)]; dsimp only; exact Reg64s.get64_set64_same _ _ _) hm3 hz3
        (fun p => hrc_mod' s3 (by
          rw [hrcx3, Reg64s.get64_set64_of_ne _ .r10 rc _ hrc_sc.1.symm,
            Reg64s.get64_set64_of_ne _ .r11 rc _ hrc_sc.2.symm]) p) rfl
        (fun r hr => (hne3 r fun e => hr (e ▸ List.mem_cons_self)).trans (hfr2 r hr))
        (fun h => by cases h)
    | false =>
      rw [hrcx, ite_eq_right Bool.false_ne_true] at h2
      have hrd_ne_c : rd ≠ .rcx := fun h => by rw [(beq_reg64_iff ..).2 h] at hrcx; cases hrcx
      cases hrcd : (rc == rd) with
      | true =>
        have hrc_eq : rc = rd := (beq_reg64_iff rc rd).1 hrcd; subst rc
        rw [hrcd, ite_eq_left rfl] at h2; rcases Prod.mk.inj (Option.some.inj h2) with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
        have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
            (.rcx :: rd :: x64Scratch) :=
          ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (mem_r11_rcx_rd_sc rd)).set64
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rv10 s.status
        refine wp_xorSwap64 _ .rcx rd hrd_ne_c.symm fun st3 => ?_
        exact opFunnel_tail_wp z32 w hw isRight rd hrd va vb vc s _ (restoreRcx := true)
          hrv11 hrv10
          (by rw [Reg64s.get64_set64_of_ne _ rd .r11 _ hrd_sc.2,
            Reg64s.get64_set64_of_ne _ .rcx .r11 _ (by decide),
            Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide), Reg64s.get64_set64_same])
          (by rw [Reg64s.get64_set64_of_ne _ rd .r10 _ hrd_sc.1,
            Reg64s.get64_set64_of_ne _ .rcx .r10 _ (by decide), Reg64s.get64_set64_same])
          rfl rfl (fun p => hrc_mod' _ (by
            rw [Reg64s.get64_set64_of_ne _ rd .rcx _ hrd_ne_c, Reg64s.get64_set64_same,
              Reg64s.get64_set64_of_ne _ .r10 rd _ hrd_sc.1.symm,
              Reg64s.get64_set64_of_ne _ .r11 rd _ hrd_sc.2.symm]) p) rfl
          ((hfr2.set64 List.mem_cons_self _ st3).set64
            (List.mem_cons_of_mem _ List.mem_cons_self) _ st3)
          (fun _ => by
            rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ .r10 .rcx _ (by decide),
              Reg64s.get64_set64_of_ne _ .r11 .rcx _ (by decide)])
      | false =>
        rw [hrcd, ite_eq_right Bool.false_ne_true] at h2
        rcases Prod.mk.inj (Option.some.inj h2) with ⟨rfl, rfl⟩
        simp only [List.cons_append, emitClean_cons]
        have hrc_ne_rd : rc ≠ rd := fun h => by rw [(beq_reg64_iff ..).2 h] at hrcd; cases hrcd
        refine wp_argPair11_10 w s hd1 hd2 hd_h hs_h hs_sc fun rv11 rv10 hrv11 hrv10 => ?_
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD _ rd .rcx)) ?_; rintro _ rfl
        have hfr2 : X64RegFrame s { s with regs := (s.regs.set64 .r11 rv11).set64 .r10 rv10 }
            (.rcx :: rd :: x64Scratch) :=
          ((X64RegFrame.of_set64 s .r11 rv11 s.status).mono (mem_r11_rcx_rd_sc rd)).set64
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) rv10 s.status
        have hfr3 := hfr2.set64 (w := rd) (List.mem_cons_of_mem _ List.mem_cons_self)
          (((s.regs.set64 .r11 rv11).set64 .r10 rv10).get64 .rcx) s.status
        change _root_.Program.wp (emitClean ((if rc == .rcx then [] else [movI .rcx rc]) ++
          [x64InsI w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) .cl
            else .shld (.reg (regW w .r11)) (regW w .r10) .cl),
           movI .rcx rd, movWI w rd .r11])) _ E _
        rw [emitClean_append]
        refine Program.wp.append (wp_optMovRcx _ rc) ?_
        rintro s4 ⟨hrcx4, hne4, hm4, hz4, _⟩
        rw [emitClean_cons, emitClean_cons, emitClean_cons, emitClean_nil]
        exact opFunnel_tail_wp z32 w hw isRight rd hrd va vb vc s s4 (restoreRcx := true)
          hrv11 hrv10
          (by rw [hne4 .r11 (by decide), Reg64s.get64_set64_of_ne _ rd .r11 _ hrd_sc.2,
            Reg64s.get64_set64_of_ne _ .r10 .r11 _ (by decide), Reg64s.get64_set64_same])
          (by rw [hne4 .r10 (by decide), Reg64s.get64_set64_of_ne _ rd .r10 _ hrd_sc.1]
              dsimp only; exact Reg64s.get64_set64_same _ _ _) hm4 hz4
          (fun p => hrc_mod' s4 (by
            rw [hrcx4, Reg64s.get64_set64_of_ne _ rd rc _ hrc_ne_rd.symm,
              Reg64s.get64_set64_of_ne _ .r10 rc _ hrc_sc.1.symm,
              Reg64s.get64_set64_of_ne _ .r11 rc _ hrc_sc.2.symm]) p) rfl
          (fun r hr => (hne4 r fun e => hr (e ▸ List.mem_cons_self)).trans (hfr3 r hr))
          (fun _ => by
            rw [hne4 rd hrd_ne_c, Reg64s.get64_set64_same,
              Reg64s.get64_set64_of_ne _ .r10 .rcx _ (by decide),
              Reg64s.get64_set64_of_ne _ .r11 .rcx _ (by decide)])

public theorem opFunnel_spec [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (hw : w = .W32 ∨ w = .W64)
    (isRight : Bool) {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb vc : BitVec w.bits} {s : MachineData}
    (hc : opFunnelIns w isRight pa pb pc rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpc : x64Mach.PArgHolds s (.bits w.bits) pc vc) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd
      (if isRight then ((va ++ vb) >>> (vc.toNat % w.bits)).extractLsb' 0 w.bits
       else ((va ++ vb) <<< (vc.toNat % w.bits)).extractLsb' w.bits w.bits) clob s) E s :=
  Program.wp.mono (opFunnel_z false w hw isRight (fun h => by cases h) hc hrd hargs hpa hpb hpc)
    fun _ h => h.1

public theorem opFunnel_zero32_spec [Host] {E : Int64 → MachineData → Prop} (isRight : Bool)
    {pa pb pc : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb vc : BitVec 32} {s : MachineData}
    (hz : match pc with
      | .gpr _ => True
      | .imm cb => cb.toNat % 32 ≠ 0 ∨ (if isRight then pb else pa) ≠ .gpr rd
      | .vec _ => False)
    (hc : opFunnelIns .W32 isRight pa pb pc rd = some (c, clob)) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) (hpb : x64Mach.PArgHolds s (.bits 32) pb vb)
    (hpc : x64Mach.PArgHolds s (.bits 32) pc vc) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd
      (if isRight then ((va ++ vb) >>> (vc.toNat % 32)).extractLsb' 0 32
       else ((va ++ vb) <<< (vc.toNat % 32)).extractLsb' 32 32) clob s) E s :=
  opFunnel_z true .W32 (.inl rfl) isRight (fun _ => ⟨rfl, by cases pc <;> exact hz⟩)
    hc hrd hargs hpa hpb hpc

/-! ## 5. `x64Gpr_op_noLab` -/

public theorem x64Gpr_op_noLab {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {c : List Directive} {clob : FlagMask}
    (h : x64Gpr.op code pas dsts vh = some (c, clob)) : ∀ l, Kraken.Directive.label l ∉ c := by
  nolab_auto

end LeanQbe.T.Amd64
