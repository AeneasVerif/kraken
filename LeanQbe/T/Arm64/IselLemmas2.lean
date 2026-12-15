module

public import LeanQbe.T.Arm64.IselLemmas2a

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 2 (Binary ALU, Shifts, Rotates)

Weakest-precondition correctness invariants for `armBinOp`, `neg`, `not`, `armShiftOp`, and
`armRotOp`, re-exporting `LeanQbe.T.Arm64.IselLemmas2a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T

private theorem ite_some_eq {α : Type} {b : Bool} {x y : α}
    (h : (if b then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

private theorem ite_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b then none else x) = some y) : b = false ∧ x = some y := by
  cases b with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem ite_not_none_eq {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if !b then none else x) = some y) : b = true ∧ x = some y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem ite_split {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : (c ∧ a = r) ∨ (¬c ∧ b = r) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by simp only [hc, ↓reduceIte] at h; exact h⟩
  · exact Or.inr ⟨hc, by simp only [hc, ↓reduceIte] at h; exact h⟩

private theorem bind_some_split {α β : Type} {o : Option α} {f : α → Option β} {r : β}
    (h : (o >>= f) = some r) : ∃ a, o = some a ∧ f a = some r := by
  cases ho : o with
  | none => rw [ho] at h; exact nomatch h
  | some a => rw [ho] at h; exact ⟨a, rfl, h⟩

private theorem setWidth_add_of_le {m n : Nat} (h : n ≤ m) (x y : BitVec m) :
    (x + y).setWidth n = x.setWidth n + y.setWidth n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h), Nat.mod_add_mod, Nat.add_mod_mod]

private theorem setWidth_shl_of_le {m n : Nat} (h : n ≤ m) (x : BitVec m) (k : Nat) :
    (x <<< k).setWidth n = x.setWidth n <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, Nat.lt_of_lt_of_le hi h,
    decide_true, Bool.true_and]
  by_cases hik : i < k
  · simp [hik]
  · simp [hik, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi]

private theorem int64_toInt_ofNat_lt64 {amt : Nat} (hlt : amt < 64) :
    (Int64.ofNat amt).toInt.toNat = amt := by
  rw [Int64.toInt_ofNat_of_lt (Nat.lt_trans hlt (by decide : 64 < 2 ^ 63)), Int.toNat_natCast]

@[expose]
public def armBinEval (k : ArmBinK) {m : Nat} : BitVec m → BitVec m → BitVec m :=
  match k with
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)
  | .and => (· &&& ·) | .or => (· ||| ·) | .xor => (· ^^^ ·)

private theorem setWidth_armBinEval_of_le (k : ArmBinK) {m n : Nat} (h : n ≤ m) (x y : BitVec m) :
    (armBinEval k x y).setWidth n = armBinEval k (x.setWidth n) (y.setWidth n) := by
  cases k
  · exact setWidth_add_of_le h x y
  · exact setWidth_sub_of_le h x y
  · exact setWidth_mul_of_le h x y
  · exact BitVec.setWidth_and
  · exact BitVec.setWidth_or
  · exact BitVec.setWidth_xor

public theorem armBinDir_wp [Host] (k : ArmBinK) (w : RegWidth) (d ra rb : XReg)
    (s : MachineData) :
    _root_.Program.wp [armBinDir k w d ra rb] (fun s' =>
      s' = wr s d ((armBinEval k
        ((s.regs.getXReg ra).toBitVec.setWidth w.bits)
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases k <;> cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
         BitVec.shiftLeft_zero, BitVec.add_zero, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq];
       exact hk _ rfl)

private theorem find?_some_prop2 {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by cases h
  | x :: xs, a, h => by
    dsimp only [List.find?] at h
    cases hp : p x <;> rw [hp] at h
    · exact find?_some_prop2 p h
    · cases h; exact hp

private theorem bv_mul_pow2 {n : Nat} (x : BitVec n) {k : Nat} (hk : k < n) :
    x * (1#n <<< k) = x <<< k := by
  have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have h1 : 1 < 2 ^ n := Nat.lt_of_le_of_lt (Nat.two_pow_pos k) hpow
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]

public theorem armSubShiftLslDir_wp [Host] (w : RegWidth) (d ra rb : XReg)
    (amt : Nat) (hlt : amt < w.bits) (s : MachineData) :
    _root_.Program.wp
      [ins (.SUB_s (zr d w) (zr ra w) { reg := zr rb w, amount := Int64.ofNat amt, shift := .LSL })]
      (fun s' => s' = wr s d
        ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) -
          (((s.regs.getXReg rb).toBitVec.setWidth w.bits) <<< amt)).setWidth 64))
      (fun _ _ => False) s := by
  have hamt := int64_toInt_ofNat_lt64 (Nat.lt_of_lt_of_le hlt (by cases w <;> decide))
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, hamt, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl

public theorem armNegShiftLslDir_wp [Host] (w : RegWidth) (d rb : XReg)
    (amt : Nat) (hlt : amt < w.bits) (s : MachineData) :
    _root_.Program.wp
      [ins (.SUB_s (zr d w) (xzr w) { reg := zr rb w, amount := Int64.ofNat amt, shift := .LSL })]
      (fun s' => s' = wr s d
        ((-(((s.regs.getXReg rb).toBitVec.setWidth w.bits) <<< amt)).setWidth 64))
      (fun _ _ => False) s := by
  have hamt := int64_toInt_ofNat_lt64 (Nat.lt_of_lt_of_le hlt (by cases w <;> decide))
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, hamt, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq,
        BitVec.zero_sub]
      exact hk _ rfl

public theorem armAddShiftLslDir_wp [Host] (w : RegWidth) (d ra rb : XReg)
    (amt : Nat) (hlt : amt < w.bits) (s : MachineData) :
    _root_.Program.wp
      [ins (.ADD_s (zr d w) (zr ra w) { reg := zr rb w, amount := Int64.ofNat amt, shift := .LSL })]
      (fun s' => s' = wr s d
        ((((s.regs.getXReg ra).toBitVec.setWidth w.bits) +
          (((s.regs.getXReg rb).toBitVec.setWidth w.bits) <<< amt)).setWidth 64))
      (fun _ _ => False) s := by
  have hamt := int64_toInt_ofNat_lt64 (Nat.lt_of_lt_of_le hlt (by cases w <;> decide))
  cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, hamt, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl

public theorem armShiftImmDir_wp [Host] (k : ArmShiftK) (w : RegWidth) (d ra : XReg)
    (amt : Nat) (hlt : amt < w.bits) (s : MachineData) :
    _root_.Program.wp [match k with
      | .shl => ins (.UBFM (zr d w) (zr ra w) ((w.bits - amt) % w.bits) (w.bits - 1 - amt))
      | .lshr => ins (.UBFM (zr d w) (zr ra w) amt (w.bits - 1))
      | .ashr => ins (.SBFM (zr d w) (zr ra w) amt (w.bits - 1))]
      (fun s' => s' = wr s d ((match k with
        | .shl => ((s.regs.getXReg ra).toBitVec.setWidth w.bits) <<< amt
        | .lshr => ((s.regs.getXReg ra).toBitVec.setWidth w.bits) >>> amt
        | .ashr => ((s.regs.getXReg ra).toBitVec.setWidth w.bits).sshiftRight amt).setWidth 64))
      (fun _ _ => False) s := by
  cases k <;> cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp]
      try rw [evalUBFM_lsl _ hlt]
      try rw [evalUBFM_lsr _ hlt]
      try rw [evalSBFM_asr _ hlt]
      simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl

private theorem bv_not0_sub_eq_not {n : Nat} (vb : BitVec n) : (~~~0#n) - vb = ~~~vb := by
  apply BitVec.eq_of_toNat_eq
  have hlt := vb.isLt
  have hle : vb.toNat ≤ 2 ^ n - 1 := Nat.le_sub_one_of_lt hlt
  simp only [BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_zero, Nat.sub_zero]
  rw [← Nat.sub_add_comm (Nat.le_of_lt hlt), Nat.add_sub_assoc hle, Nat.add_mod_left,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos))]

public theorem armOrnNotDir_wp [Host] (w : RegWidth) (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.ORN_s (zr d w) (xzr w) (sh rx))]
      (fun s' => s' = wr s d ((~~~(s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp P hk => by
    cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         BitVec.zero_or, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl)

private theorem armAddSubImm_wp [Host] {n : Nat} (hn : n ≤ 64) (isSub : Bool) (w : RegWidth)
    (d rx : XReg) (c : BitVec n) (ei : ExtOrImmReg) (hei : armImm12? c = some ei)
    (s : MachineData) :
    _root_.Program.wp [ins (if isSub then .SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
      else .ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei)]
      (fun s' => s' = wr s d ((if isSub then
          (s.regs.getXReg rx).toBitVec.setWidth w.bits - c.setWidth w.bits
        else
          (s.regs.getXReg rx).toBitVec.setWidth w.bits + c.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    have himm := armImm12_some hn hei w p s.regs
    dsimp only [ExtOrImmReg.interp] at himm
    cases isSub <;> cases w <;>
      (simp only [↓reduceIte, Bool.false_eq_true, t_step_simp] at himm ⊢
       rw [himm]; simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl)

public theorem armSubNegDir_wp [Host] (w : RegWidth) (d rx : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.SUB_s (zr d w) (xzr w) (sh rx))]
      (fun s' => s' = wr s d ((-(s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp P hk => by
    cases w <;>
      (simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
         BitVec.zero_sub, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl)

public theorem armAddSubImmI_wp [Host] {n : Nat} (hn : n ≤ 64) {w : RegWidth} (hw : n ≤ w.bits)
    (hw32 : n = 32 → w = .W32) (isSub : Bool) (d rx : XReg) (c : BitVec n) {dir : Instr}
    (h : armAddSubImmI? isSub w d rx c = some dir) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr dir] (fun s' =>
      ∃ val64 : BitVec 64, s' = wr s d val64 ∧
        val64.setWidth n =
          (if isSub then (s.regs.getXReg rx).toBitVec.setWidth n - c
           else (s.regs.getXReg rx).toBitVec.setWidth n + c) ∧
        (n = 32 →
          val64 = (if isSub then (s.regs.getXReg rx).toBitVec.setWidth 32 - c.setWidth 32
            else (s.regs.getXReg rx).toBitVec.setWidth 32 + c.setWidth 32).setWidth 64))
      (fun _ _ => False) s := by
  dsimp only [armAddSubImmI?] at h
  have hrw : ((s.regs.getXReg rx).toBitVec.setWidth w.bits).setWidth n =
      (s.regs.getXReg rx).toBitVec.setWidth n := BitVec.setWidth_setWidth_of_le _ hw
  have hcw : (c.setWidth w.bits).setWidth n = c := by
    rw [BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]
  have hncw : ((-c).setWidth w.bits).setWidth n = -c := by
    rw [BitVec.setWidth_setWidth_of_le _ hw, BitVec.setWidth_eq]
  cases hc : armImm12? c with
  | some ei =>
    simp only [hc, Option.some.injEq] at h
    subst h
    refine armWp_mono (armAddSubImm_wp hn isSub w d rx c ei hc s) ?_
    rintro s' rfl
    refine ⟨_, rfl, ?_, fun hn32 => by
      subst hn32; cases hw32 rfl; cases isSub <;> simp [BitVec.setWidth_eq]⟩
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte,
      BitVec.setWidth_setWidth_of_le _ hn]
    · rw [← hrw, ← hcw]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
    · rw [setWidth_sub_of_le hw, hrw, hcw]
  | none =>
    cases hnc : armImm12? (-c) with
    | none => simp [hc, hnc] at h
    | some ei =>
      simp only [hc, hnc, Option.some.injEq] at h
      subst h
      have hdir : (if isSub then Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei) =
          (if !isSub then Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei) := by
        cases isSub <;> rfl
      have hwp := armAddSubImm_wp hn (!isSub) w d rx (-c) ei hnc s
      rw [show [ins (if !isSub then Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei)] =
          [Kraken.Directive.instr (armIselInsI (if isSub then
            Operation.ADD_e (.low (.reg d) w) (.low (.reg rx) w) ei
          else Operation.SUB_e (.low (.reg d) w) (.low (.reg rx) w) ei))] by
        rw [← hdir]] at hwp
      refine armWp_mono hwp ?_
      rintro s' rfl
      refine ⟨_, rfl, ?_, fun hn32 => by
        subst hn32; cases hw32 rfl
        cases isSub <;> simp [BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_neg]⟩
      cases isSub <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        BitVec.setWidth_setWidth_of_le _ hn]
      · rw [setWidth_sub_of_le hw, hrw, hncw, BitVec.sub_neg]
      · have hadd : ((s.regs.getXReg rx).toBitVec.setWidth w.bits + (-c).setWidth w.bits).setWidth
            n = (s.regs.getXReg rx).toBitVec.setWidth n + (-c) := by
          rw [← hrw, ← hncw]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
        rw [hadd, BitVec.sub_eq_add_neg]

public theorem int64_toInt_ofBitVec_setWidth (w : RegWidth) (c64 : BitVec 64) :
    BitVec.ofInt w.bits (Int64.toInt (Int64.ofBitVec c64)) = c64.setWidth w.bits := by
  rw [Int64.toInt_ofBitVec]
  cases w
  · apply BitVec.eq_of_toNat_eq
    simp only [RegWidth.bits, MemWidth.bits, BitVec.toNat_ofInt, BitVec.toNat_setWidth,
      BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * c64.toNat < 2 ^ 64
    · simp only [h, ↓reduceIte]
      rw [← Int.natCast_emod, Int.toNat_natCast]
    · simp only [h, ↓reduceIte]
      rw [show ((2 ^ 64 : Nat) : Int) = ((2 ^ 32 : Nat) : Int) * ((2 ^ 32 : Nat) : Int) by decide,
        Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left, ← Int.natCast_emod,
        Int.toNat_natCast]
  · simp [BitVec.ofInt_toInt]

public theorem armLogicImm_wp [Host] (k : ArmBinK) (w : RegWidth) (d rx : XReg)
    (c64 : BitVec 64) (dir : Instr)
    (hdir : armLogicImmDirI k w d rx (Int64.ofBitVec c64) = some dir) (s : MachineData) :
    _root_.Program.wp [Kraken.Directive.instr dir]
      (fun s' => s' = wr s d ((armBinEval k
        ((s.regs.getXReg rx).toBitVec.setWidth w.bits)
        (c64.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases k with
  | add | sub | mul => simp [armLogicImmDirI] at hdir
  | and | or | xor =>
    simp only [armLogicImmDirI, Option.some.injEq] at hdir; subst hdir
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      cases w
      · simp only [t_step_simp, ConstExpr.interp!]
        rw [int64_toInt_ofBitVec_setWidth]
        exact hk _ rfl
      · simp only [t_step_simp, ConstExpr.interp!]
        rw [int64_toInt_ofBitVec_setWidth]
        simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
        exact hk _ rfl

public theorem armWrDstScr_wp_core [Host] {n : Nat} (hn64 : n ≤ 64) {d : XReg}
    {val64 : BitVec 64} {target : BitVec n}
    {scrA : List (Reg × BitVec 64)} {p : List Directive} {s sx : MachineData}
    (hwp : _root_.Program.wp p (fun s' => s' = wr sx d val64) (fun _ _ => False) sx)
    (hdm : sx.dmem = s.dmem)
    (hfr : armMach.Frame armCondReads s sx armScratch [] maskNone)
    (hsc : ScrOk armMach armScratch scrA sx)
    (hv : val64.setWidth n = target) (hv32 : n = 32 → val64 = target.setWidth 64) :
    _root_.Program.wp p (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrA s' ∧
        s'.regs.getXReg .X16 = sx.regs.getXReg .X16)) (fun _ _ => False) sx := by
  refine armWp_mono hwp ?_; rintro s' rfl
  refine ⟨⟨⟨hn64, by simpa [get_wr_same] using hv⟩, fun hn32 => by
      simpa [get_wr_same] using hv32 hn32⟩,
    hdm, armFrame_scratch_wr hfr (frame_wr d _ List.mem_cons_self maskNone), fun hd =>
      ⟨scrOk_wr_nonScr hsc hd,
       Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1⟩⟩

public theorem armWrDstScr_wp [Host] {n : Nat} (hn64 : n ≤ 64) {d : XReg}
    (hd : XRegOrSp.reg d ∉ armScratch) {val64 : BitVec 64} {target : BitVec n}
    {scrA : List (Reg × BitVec 64)} {p : List Directive} {s sx : MachineData}
    (hwp : _root_.Program.wp p (fun s' => s' = wr sx d val64) (fun _ _ => False) sx)
    (hdm : sx.dmem = s.dmem)
    (hfr : armMach.Frame armCondReads s sx armScratch [] maskNone)
    (hsc : ScrOk armMach armScratch scrA sx)
    (hv : val64.setWidth n = target) (hv32 : n = 32 → val64 = target.setWidth 64) :
    _root_.Program.wp p (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n target ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      ScrOk armMach armScratch scrA s' ∧
      s'.regs.getXReg .X16 = sx.regs.getXReg .X16) (fun _ _ => False) sx :=
  armWp_mono (armWrDstScr_wp_core hn64 hwp hdm hfr hsc hv hv32) fun _ ⟨hg, hm, hf, hsc16⟩ =>
    ⟨hg, hm, hf, hsc16 hd⟩

private theorem armRepeatElement_setWidth {n : Nat} (hn816 : n = 8 ∨ n = 16) (c : BitVec n) :
    (BitVec.ofNat 64 (armRepeatElement c.toNat 32 n)).setWidth n = c := by
  apply BitVec.eq_of_toNat_eq
  rcases hn816 with rfl | rfl
  · dsimp only [armRepeatElement]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h64 : c.toNat * 0x01010101 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right c.isLt (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt h64, show 0x01010101 = 1 + 256 * 0x010101 by decide, Nat.mul_add,
      Nat.mul_one, Nat.mul_left_comm, show (2 ^ 8 : Nat) = 256 from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  · dsimp only [armRepeatElement]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h64 : c.toNat * 0x00010001 < 2 ^ 64 :=
      Nat.lt_trans (Nat.mul_lt_mul_of_pos_right c.isLt (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt h64, show 0x00010001 = 1 + 65536 * 1 by decide, Nat.mul_add,
      Nat.mul_one, Nat.mul_left_comm, show (2 ^ 16 : Nat) = 65536 from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]

private theorem armBinOpScr_logicSpecial_wp_core [Host] {scr : List (Reg × BitVec 64)}
    (k : ArmBinK) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s)
    (isSwap : Bool) (rx : XReg) (imm : BitVec n)
    (hklog : k = .and ∨ k = .or ∨ k = .xor)
    (hps : if isSwap then
      (armMach.PArgHolds s (.bits n) (.imm imm) va ∧
        armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb)
     else
      (armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
        armMach.PArgHolds s (.bits n) (.imm imm) vb))
    (hspec : (imm = 0#n ∧ ((k = .and ∧ c = armMovImmI d 0#64) ∨
        ((k = .or ∨ k = .xor) ∧
          c = [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]))) ∨
      (imm = ~~~0#n ∧
        ((k = .and ∧
          c = [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]) ∨
         (k = .or ∧ c = armMovImmI d (imm.setWidth 64)) ∨
         (k = .xor ∧
          c = [armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]))))
    (hclob : clob = maskNone) (hsce : scrOut = scr) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  subst hclob; cases hsce
  have hcomm : ∀ (x y : BitVec n), armBinEval k x y = armBinEval k y x := by
    intro x y; rcases hklog with rfl | rfl | rfl <;>
      simp only [armBinEval, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]
  have hval : ∃ vr : BitVec n, (s.regs.getXReg rx).toBitVec.setWidth n = vr ∧
      armBinEval k va vb = armBinEval k vr imm := by
    cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
    · refine ⟨va, ?_, by rw [show imm = vb from hps.2]⟩
      simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
    · refine ⟨vb, ?_, by rw [show imm = va from hps.1, hcomm]⟩
      simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2
  rcases hval with ⟨vr, hrx, heval⟩
  have hmovReg : ∀ (heq : armBinEval k vr imm = vr),
      _root_.Program.wp (emitClean
          [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))])
        (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
          armMach.mem s' = armMach.mem s ∧
          armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
          (XRegOrSp.reg d ∉ armScratch → ScrOk armMach armScratch scr s' ∧
            (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
              s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := fun heq => by
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armWrDstScr_wp_core hn64 (armMovRegDir_wp (armWidthOf n) d rx s)
        rfl hfr0 hscr ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw,
        hrx, heval, heq]
    · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx, heval, heq]
  rcases hspec with ⟨rfl, ⟨rfl, rfl⟩ | ⟨hor, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · refine armWp_mono (armWrDstScr_wp_core hn64 (armMovImm_wp d 0#64 s) rfl hfr0 hscr
        (by rw [heval]; simp [armBinEval])
        (fun hn32 => by subst hn32; rw [heval]; simp [armBinEval]))
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
  · exact hmovReg (by rcases hor with rfl | rfl <;> simp [armBinEval])
  · exact hmovReg (by dsimp only [armBinEval]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
  · have hor : armBinEval .or vr (~~~0#n) = ~~~0#n := by
      dsimp only [armBinEval]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    refine armWp_mono (armWrDstScr_wp_core hn64 (armMovImm_wp d ((~~~0#n).setWidth 64) s)
        rfl hfr0 hscr
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, heval, hor])
        (fun hn32 => by subst hn32; rw [heval, hor]))
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
  · simp only [emitClean_cons, emitClean_nil]
    have hxor : armBinEval .xor vr (~~~0#n) = ~~~vr := by
      dsimp only [armBinEval]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    refine armWp_mono (armWrDstScr_wp_core hn64 (armOrnNotDir_wp (armWidthOf n) d rx s)
        rfl hfr0 hscr ?_ ?_)
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_not hnw,
        BitVec.setWidth_setWidth_of_le _ hnw, hrx, heval, hxor]
    · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrx, heval, hxor]

private theorem armBinOpScr_logicImm_wp_core [Host] {scr : List (Reg × BitVec 64)}
    (k : ArmBinK) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s)
    (isSwap : Bool) (rx : XReg) (imm : BitVec n) (wlog : RegWidth) (c64 : BitVec 64) {dir : Instr}
    (hklog : k = .and ∨ k = .or ∨ k = .xor)
    (hwlog : wlog = armWidthOf n ∨ (n = 8 ∨ n = 16) ∧ wlog = .W32)
    (hc64 : c64.setWidth n = imm) (hc64_32 : n = 32 → c64.setWidth 32 = imm.setWidth 32)
    (hdir : armLogicImmDirI k wlog d rx (Int64.ofBitVec c64) = some dir)
    (hps : if isSwap then
      (armMach.PArgHolds s (.bits n) (.imm imm) va ∧
        armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb)
     else
      (armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
        armMach.PArgHolds s (.bits n) (.imm imm) vb))
    (hc' : c = [dir]) (hclob : clob = maskNone) (hsce : scrOut = scr) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  subst hc' hclob hsce
  simp only [emitClean_cons, emitClean_nil]
  have hnwl : n ≤ wlog.bits := by
    rcases hwlog with rfl | ⟨hn816, rfl⟩; exact hnw; rcases hn816 with rfl | rfl <;> decide
  have hcomm : ∀ {m : Nat} (x y : BitVec m), armBinEval k x y = armBinEval k y x := fun x y => by
    rcases hklog with rfl | rfl | rfl <;>
      simp only [armBinEval, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm]
  have hvr : ∃ vr : BitVec n, (s.regs.getXReg rx).toBitVec.setWidth n = vr ∧
      armBinEval k va vb = armBinEval k vr imm := by
    cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
    · exact ⟨va, by simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2,
        by rw [show imm = vb from hps.2]⟩
    · exact ⟨vb, by simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2,
        by rw [show imm = va from hps.1, hcomm]⟩
  rcases hvr with ⟨vr, hrx, heval⟩
  refine armWp_mono (armWrDstScr_wp_core hn64 (armLogicImm_wp k wlog d rx c64 dir hdir s)
      rfl hfr0 hscr ?_ ?_)
    fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
  · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_armBinEval_of_le k hnwl,
      BitVec.setWidth_setWidth_of_le _ hnwl, BitVec.setWidth_setWidth_of_le _ hnwl,
      hrx, hc64, heval]
  · intro hn32; subst hn32
    rcases hwlog with rfl | ⟨h8 | h16, _⟩ <;> try contradiction
    have hcw : c64.setWidth 32 = imm := by simpa [BitVec.setWidth_eq] using hc64_32 rfl
    rw [show (armWidthOf 32).bits = 32 from rfl, hrx, hcw, heval]

private theorem armMulShiftAdd_spec {n kAdd kShl : Nat} {imm : BitVec n}
    (hmsa : armMulShiftAdd? imm = some (kAdd, kShl)) :
    kAdd + kShl < n ∧ imm = ((1#n <<< kAdd) + 1#n) <<< kShl := by
  delta armMulShiftAdd? at hmsa
  obtain ⟨_, hmsa1⟩ := ite_none_eq hmsa
  cases hf1 : (List.range n).find? (fun k => imm.getLsbD k) with
  | none => rw [hf1] at hmsa1; cases hmsa1
  | some s0 =>
    rw [hf1] at hmsa1; dsimp only at hmsa1
    obtain ⟨_, hmsa2⟩ := ite_none_eq hmsa1
    cases hf2 : armPow2Plus1Shift? (imm >>> s0) with
    | none => rw [hf2] at hmsa2; cases hmsa2
    | some ka =>
      rw [hf2] at hmsa2; dsimp only at hmsa2
      obtain ⟨hguard, heq⟩ := ite_some_eq hmsa2
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hguard
      exact ⟨hguard.1, hguard.2.symm⟩

private theorem armMulShiftAdd_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (d r : XReg) (imm : BitVec n) {vr : BitVec n} {s : MachineData}
    (kAdd kShl : Nat) (hscr : ScrOk armMach armScratch scr s)
    (hr : (s.regs.getXReg r).toBitVec.setWidth n = vr)
    (hspec : kAdd + kShl < n ∧ imm = ((1#n <<< kAdd) + 1#n) <<< kShl) :
    _root_.Program.wp (emitClean
        [armIselInsI (.ADD_s (zr d (armWidthOf n)) (zr r (armWidthOf n))
          { reg := zr r (armWidthOf n), amount := Int64.ofNat kAdd, shift := .LSL }),
         armIselInsI (.UBFM (zr d (armWidthOf n)) (zr d (armWidthOf n))
          (((armWidthOf n).bits - kShl) % (armWidthOf n).bits)
          ((armWidthOf n).bits - 1 - kShl))])
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (vr * imm) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        (XRegOrSp.reg d ∉ armScratch →
          ScrOk armMach armScratch scr s' ∧ s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hle64 : (armWidthOf n).bits ≤ 64 := by cases armWidthOf n <;> decide
  have hkAdd : kAdd < n := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hspec.1
  have hkShl : kShl < n := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hspec.1
  have hklts : kAdd < (armWidthOf n).bits ∧ kShl < (armWidthOf n).bits :=
    ⟨Nat.lt_of_lt_of_le hkAdd hnw, Nat.lt_of_lt_of_le hkShl hnw⟩
  have hmulEq : (vr + (vr <<< kAdd)) <<< kShl = vr * imm := by
    rw [hspec.2, ← bv_mul_pow2 (vr + (vr <<< kAdd)) hkShl,
      show vr + (vr <<< kAdd) = vr * ((1#n <<< kAdd) + 1#n) by
        rw [BitVec.mul_add, BitVec.mul_one, bv_mul_pow2 vr hkAdd, BitVec.add_comm],
      BitVec.mul_assoc, bv_mul_pow2 _ hkShl]
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_cons (armAddShiftLslDir_wp (armWidthOf n) d r r kAdd hklts.1 s) ?_
  rintro s₁ rfl
  refine armWp_mono (armShiftImmDir_wp .shl (armWidthOf n) d d kShl hklts.2 _) ?_
  rintro s₂ rfl
  have h1w : ((wr s d (((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits +
      ((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits <<< kAdd)).setWidth 64)).regs
      |>.getXReg d).toBitVec.setWidth (armWidthOf n).bits =
      (s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits +
      ((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits <<< kAdd) := by
    simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ hle64, BitVec.setWidth_eq]
  rw [wr_wr_same, h1w]
  refine ⟨⟨⟨hn64, ?_⟩, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone, fun hd =>
    ⟨scrOk_wr_nonScr hscr hd,
     Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1⟩⟩
  · rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, setWidth_shl_of_le hnw,
      setWidth_add_of_le hnw, setWidth_shl_of_le hnw, BitVec.setWidth_setWidth_of_le _ hnw, hr,
      hmulEq]
  · intro hn32; subst hn32
    rw [get_wr_same, show (armWidthOf 32).bits = 32 from rfl, hr, hmulEq]

private theorem armMulPow2Minus1_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (d r : XReg) (imm : BitVec n) {vr : BitVec n} {s : MachineData}
    (kshift : Nat) (hscr : ScrOk armMach armScratch scr s)
    (hr : (s.regs.getXReg r).toBitVec.setWidth n = vr)
    (hklt : kshift < n) (himm : imm = (1#n <<< kshift) - 1#n) :
    _root_.Program.wp (emitClean
        [armIselInsI (.SUB_s (zr d (armWidthOf n)) (zr r (armWidthOf n))
          { reg := zr r (armWidthOf n), amount := Int64.ofNat kshift, shift := .LSL }),
         armIselInsI (.SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh d))])
      (fun s' =>
        GprHoldsZ (armMach.getGpr s' (.reg d)) n (vr * imm) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
        (XRegOrSp.reg d ∉ armScratch →
          ScrOk armMach armScratch scr s' ∧ s'.regs.getXReg .X16 = s.regs.getXReg .X16))
      (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hle64 : (armWidthOf n).bits ≤ 64 := by cases armWidthOf n <;> decide
  have hkltw : kshift < (armWidthOf n).bits := Nat.lt_of_lt_of_le hklt hnw
  have hmul : -(vr - (vr <<< kshift)) = vr * imm := by
    rw [himm, BitVec.mul_sub, BitVec.mul_one, bv_mul_pow2 vr hklt, BitVec.neg_sub,
      BitVec.sub_eq_add_neg, BitVec.add_comm]
  simp only [emitClean_cons, emitClean_nil]
  refine armWp_cons (armSubShiftLslDir_wp (armWidthOf n) d r r kshift hkltw s) ?_
  rintro s₁ rfl
  refine armWp_mono (armSubNegDir_wp (armWidthOf n) d d _) ?_
  rintro s₂ rfl
  have h1w : ((wr s d (((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits -
      ((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits <<< kshift)).setWidth 64)).regs
      |>.getXReg d).toBitVec.setWidth (armWidthOf n).bits =
      (s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits -
      ((s.regs.getXReg r).toBitVec.setWidth (armWidthOf n).bits <<< kshift) := by
    simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ hle64, BitVec.setWidth_eq]
  rw [wr_wr_same, h1w]
  refine ⟨⟨⟨hn64, ?_⟩, ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone, fun hd =>
    ⟨scrOk_wr_nonScr hscr hd,
     Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1⟩⟩
  · rw [get_wr_same, BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
      setWidth_sub_of_le hnw, setWidth_shl_of_le hnw, BitVec.setWidth_setWidth_of_le _ hnw, hr,
      hmul]
  · intro hn32; subst hn32
    rw [get_wr_same, show (armWidthOf 32).bits = 32 from rfl, hr, hmul]

private theorem armBinOpScr_mulImm_wp_core [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (d r : XReg) (imm : BitVec n) {vr : BitVec n} {s : MachineData}
    (hscr : ScrOk armMach armScratch scr s)
    (hr : (s.regs.getXReg r).toBitVec.setWidth n = vr) (hrS : XRegOrSp.reg r ∉ armScratch) :
    let res := armMulRegImmScrIns scr (armWidthOf n) d r imm
    _root_.Program.wp (emitClean res.1) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (vr * imm) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch res.2 s' ∧
        s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  dsimp only [armMulRegImmScrIns]
  by_cases hz : imm == 0#n
  · simp only [hz, ↓reduceIte]
    have h0 : vr * imm = 0#n := by rw [beq_iff_eq.mp hz]; simp
    refine armWrDstScr_wp_core hn64 (armMovImm_wp d 0#64 s) rfl hfr0 hscr ?_ ?_
    · simp [h0]
    · intro hn32; subst hn32; simp [h0]
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  by_cases hm1 : imm == ~~~0#n
  · simp only [hm1, ↓reduceIte, emitClean_cons, emitClean_nil]
    have himm : imm = ~~~0#n := beq_iff_eq.mp hm1
    have hmul : -vr = vr * ~~~0#n := by
      rw [show (~~~0#n) = (-1#n) from by
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide]
      simp [BitVec.mul_neg]
    refine armWrDstScr_wp_core hn64 (armSubNegDir_wp (armWidthOf n) d r s) rfl hfr0 hscr ?_ ?_
    · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
        BitVec.setWidth_setWidth_of_le _ hnw, hr, himm]; exact hmul
    · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hr, himm, hmul]
  simp only [hm1, Bool.false_eq_true, ↓reduceIte]
  cases hp2 : armPow2Shift? imm with
  | some kshift =>
    dsimp only
    have hklt : kshift < n := List.mem_range.mp (List.mem_of_find?_eq_some hp2)
    have himm : imm = 1#n <<< kshift :=
      beq_iff_eq.mp (find?_some_prop2 (fun k => imm == 1#n <<< k) hp2)
    have hmul : vr <<< kshift = vr * imm := by rw [himm, bv_mul_pow2 vr hklt]
    by_cases hk0 : kshift == 0
    · cases beq_iff_eq.mp hk0
      simp only [beq_self_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
      have himm1 : imm = 1#n := by simpa using himm
      refine armWrDstScr_wp_core hn64 (armMovRegDir_wp (armWidthOf n) d r s) rfl hfr0 hscr ?_ ?_
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw, hr, himm1]
        simp
      · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hr, himm1]; simp
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
      refine armWrDstScr_wp_core hn64
        (armShiftImmDir_wp .shl (armWidthOf n) d r kshift (Nat.lt_of_lt_of_le hklt hnw) s)
        rfl hfr0 hscr ?_ ?_
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_shl_of_le hnw,
          BitVec.setWidth_setWidth_of_le _ hnw, hr, hmul]
      · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
  | none =>
    dsimp only
    cases hp21 : armPow2Plus1Shift? imm with
    | some kshift =>
      simp only [emitClean_cons, emitClean_nil]
      have hklt : kshift < n :=
        List.mem_range.mp (List.mem_of_mem_tail (List.mem_of_find?_eq_some hp21))
      have himm : imm = (1#n <<< kshift) + 1#n :=
        beq_iff_eq.mp (find?_some_prop2 (fun k => imm == (1#n <<< k) + 1#n) hp21)
      have hmul : vr + (vr <<< kshift) = vr * imm := by
        rw [himm, BitVec.mul_add, BitVec.mul_one, bv_mul_pow2 vr hklt, BitVec.add_comm]
      refine armWrDstScr_wp_core hn64
        (armAddShiftLslDir_wp (armWidthOf n) d r r kshift (Nat.lt_of_lt_of_le hklt hnw) s)
        rfl hfr0 hscr ?_ ?_
      · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_add_of_le hnw, setWidth_shl_of_le hnw,
          BitVec.setWidth_setWidth_of_le _ hnw, hr, hmul]
      · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
    | none =>
      dsimp only
      cases hnp2 : armMulNegPow2? imm with
      | some kshift =>
        simp only [emitClean_cons, emitClean_nil]
        have hklt : kshift < n :=
          List.mem_range.mp (List.mem_of_mem_tail (List.mem_of_find?_eq_some hnp2))
        have himm : imm = -(1#n <<< kshift) :=
          beq_iff_eq.mp (find?_some_prop2 (fun k => imm == -(1#n <<< k)) hnp2)
        have hmul : -(vr <<< kshift) = vr * imm := by
          rw [himm, BitVec.mul_neg, bv_mul_pow2 vr hklt]
        refine armWrDstScr_wp_core hn64
          (armNegShiftLslDir_wp (armWidthOf n) d r kshift (Nat.lt_of_lt_of_le hklt hnw) s)
          rfl hfr0 hscr ?_ ?_
        · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
            setWidth_shl_of_le hnw, BitVec.setWidth_setWidth_of_le _ hnw, hr, hmul]
        · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
      | none =>
        dsimp only
        cases h1mp2 : armMulOneMinusPow2? imm with
        | some kshift =>
          simp only [emitClean_cons, emitClean_nil]
          have hklt : kshift < n :=
            List.mem_range.mp (List.mem_of_mem_tail (List.mem_of_find?_eq_some h1mp2))
          have himm : imm = 1#n - (1#n <<< kshift) :=
            beq_iff_eq.mp (find?_some_prop2 (fun k => imm == 1#n - (1#n <<< k)) h1mp2)
          have hmul : vr - (vr <<< kshift) = vr * imm := by
            rw [himm, BitVec.mul_sub, BitVec.mul_one, bv_mul_pow2 vr hklt]
          refine armWrDstScr_wp_core hn64
            (armSubShiftLslDir_wp (armWidthOf n) d r r kshift (Nat.lt_of_lt_of_le hklt hnw) s)
            rfl hfr0 hscr ?_ ?_
          · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_sub_of_le hnw,
              setWidth_shl_of_le hnw, BitVec.setWidth_setWidth_of_le _ hnw, hr, hmul]
          · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hr, hmul]
        | none =>
          dsimp only
          cases hmsa : armMulShiftAdd? imm with
          | some p => exact armMulShiftAdd_wp hn d r imm p.1 p.2 hscr hr (armMulShiftAdd_spec hmsa)
          | none =>
            dsimp only
            cases hp2m1 : armMulPow2Minus1? imm with
            | some kshift =>
              have hklt : kshift < n :=
                List.mem_range.mp (List.mem_of_mem_tail (List.mem_of_find?_eq_some hp2m1))
              have hprop := (Bool.and_eq_true _ _).mp
                (find?_some_prop2 (fun k => Nat.ble 2 k && imm == (1#n <<< k) - 1#n) hp2m1)
              exact armMulPow2Minus1_wp hn d r imm kshift hscr hr hklt (beq_iff_eq.mp hprop.2)
            | none =>
              dsimp only
              generalize hmov : armMovImmScr scr .X17 (imm.setWidth 64) = ms
              rcases ms with ⟨cim, scr''⟩
              have ha : armArgInScr scr .X16 (.gpr (.reg r) : PArg Reg Empty ArmCond (.bits n)) =
                  some ([], r, scr) := rfl
              have hb : armArgInScr scr .X17 (.imm imm : PArg Reg Empty ArmCond (.bits n)) =
                  some (cim, .X17, scr'') := by simp [armArgInScr, hmov]
              have hpa' : armMach.PArgHolds s (.bits n) (.gpr (.reg r)) vr := ⟨hn64, hr⟩
              have hpb' : armMach.PArgHolds s (.bits n) (.imm imm) imm := rfl
              have hga' : ∀ r' ∈ (PArg.gpr (.reg r) : PArg Reg Empty ArmCond (.bits n)).gprs,
                  r' ∉ armScratch := by simpa [PArg.gprs] using hrS
              rw [emitClean_append, emitClean_cons, emitClean_nil]
              refine armWp_append
                (armArgs2Scr_wp hn64 hn64 ha hb hpa' hpb' hga' (by simp [PArg.gprs]) hscr) ?_
              rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
              refine armWp_mono
                (armWrDstScr_wp_core hn64 (armBinDir_wp .mul (armWidthOf n) d r .X17 s₂)
                  hd₂ hfr₂ hscr₂ ?_ ?_)
                fun s' ⟨hg, hm, hf, hsc16⟩ =>
                  ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, (hsc16 hd).2.trans (hx16_2 ⟨r, rfl⟩)⟩⟩
              · rw [BitVec.setWidth_setWidth_of_le _ hn64, armBinEval, setWidth_mul_of_le hnw,
                  BitVec.setWidth_setWidth_of_le _ hnw, BitVec.setWidth_setWidth_of_le _ hnw,
                  hra, hrb]
              · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]; rfl

private theorem armBinOpScr_fallback_wp_core [Host] {scr : List (Reg × BitVec 64)}
    (k : ArmBinK) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg}
    {scr₁ scr₂ : List (Reg × BitVec 64)}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (ha : armArgInScr scr .X16 pa = some (ca, ra, scr₁))
    (hb : armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂))
    (hceq : c = ca ++ cb ++ [armBinDirI k (armWidthOf n) d ra rb])
    (hclob : clob = maskNone) (hsce : scrOut = scr₂)
    (hOk16 : (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  subst hceq hclob hsce
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
  rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
  refine armWp_mono (armWrDstScr_wp_core hn64 (armBinDir_wp k (armWidthOf n) d ra rb s₂)
      hd₂ hfr₂ hscr₂ ?_ ?_)
    fun s' ⟨hgz, hdm', hfr', hsc16'⟩ => ⟨hgz, hdm', hfr', fun hd => ⟨(hsc16' hd).1, fun h => by
      rcases h with hpaReg | hmul
      · exact (hsc16' hd).2.trans (hx16_2 hpaReg)
      · exact (hsc16' hd).2.trans (hx16_2 (hOk16 hmul))⟩⟩
  · rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_armBinEval_of_le k hnw,
      BitVec.setWidth_setWidth_of_le _ hnw, BitVec.setWidth_setWidth_of_le _ hnw, hra, hrb]
  · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]

private theorem armBinOpScr_addSubImm_wp_core [Host] {scr : List (Reg × BitVec 64)}
    (k : ArmBinK) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s)
    (isSub isSwap : Bool) (hvalid : isSub = false ∨ isSwap = false)
    (rx : XReg) (imm : BitVec n) {dir : Instr}
    (hdir : armAddSubImmI? isSub (armWidthOf n) d rx imm = some dir)
    (hk' : if isSub then k = .sub else k = .add)
    (hps : if isSwap then
      (armMach.PArgHolds s (.bits n) (.imm imm) va ∧
        armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb)
     else
      (armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
        armMach.PArgHolds s (.bits n) (.imm imm) vb))
    (hc' : c = [dir]) (hclob : clob = maskNone) (hsce : scrOut = scr) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  subst hc' hclob hsce
  simp only [emitClean_cons, emitClean_nil]
  have heq : (if isSub then (s.regs.getXReg rx).toBitVec.setWidth n - imm
      else (s.regs.getXReg rx).toBitVec.setWidth n + imm) = armBinEval k va vb := by
    cases isSub <;> simp only [↓reduceIte, Bool.false_eq_true] at hk' ⊢ <;> subst hk' <;>
      cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hps
    · have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
      rw [hra, show imm = vb from hps.2]; rfl
    · have hrb : (s.regs.getXReg rx).toBitVec.setWidth n = vb := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.2.2
      rw [hrb, show imm = va from hps.1, BitVec.add_comm]; rfl
    · have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hps.1.2
      rw [hra, show imm = vb from hps.2]; rfl
    · rcases hvalid with h | h <;> cases h
  refine armWp_mono (armAddSubImmI_wp hn64 hnw (fun e => e ▸ rfl) isSub d rx imm hdir s) ?_
  rintro s' ⟨val64, rfl, hval, hvalZ⟩
  refine ⟨⟨⟨hn64, ?_⟩, fun hn32 => ?_⟩, rfl, frame_wr d _ List.mem_cons_self maskNone,
    fun hd => ⟨scrOk_wr_nonScr hscr hd, fun _ =>
      Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hd).1⟩⟩
  · simpa only [get_wr_same, heq] using hval
  · subst hn32
    simpa only [get_wr_same, BitVec.setWidth_eq, heq] using hvalZ rfl

private theorem armBinOpScr_logicRegImm_cases {scr : List (Reg × BitVec 64)}
    (k : ArmBinK) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (isSwap : Bool) (rx : XReg) (imm : BitVec n) (hklog : k = .and ∨ k = .or ∨ k = .xor)
    (hpab : if isSwap then pa = .imm imm ∧ pb = .gpr (.reg rx)
      else pa = .gpr (.reg rx) ∧ pb = .imm imm)
    (hc : (let w := armWidthOf n; let c64 := imm.setWidth 64
      if imm == 0#n then
        match k with
        | .and => some (armMovImmI d 0#64, maskNone, scr)
        | _ => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh rx))], maskNone, scr)
      else if imm == ~~~0#n then
        match k with
        | .and => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh rx))], maskNone, scr)
        | .or => some (armMovImmI d c64, maskNone, scr)
        | _ => some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rx))], maskNone, scr)
      else if armIsValidLogicalImm w c64 then
        do let dir ← armLogicImmDirI k w d rx (Int64.ofBitVec c64); some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (imm.signExtend 64) then
        do let dir ← armLogicImmDirI k .W32 d rx (Int64.ofBitVec (imm.signExtend 64))
           some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) &&
          armIsValidLogicalImm .W32 (BitVec.ofNat 64 (armRepeatElement imm.toNat 32 n)) then
        do let dir ← armLogicImmDirI k .W32 d rx
             (Int64.ofBitVec (BitVec.ofNat 64 (armRepeatElement imm.toNat 32 n)))
           some ([dir], maskNone, scr)
      else if isSwap then
        do let (ca', ra, scr') ← armArgInScr scr .X16 pa
           some (ca' ++ [armBinDirI k w d ra rx], maskNone, scr')
      else
        do let (cb', rb, scr') ← armArgInScr scr .X17 pb
           some (cb' ++ [armBinDirI k w d rx rb], maskNone, scr')) = some (c, clob, scrOut))
    {P : Prop}
    (hFb : ∀ ca ra scr₁ cb rb scr₂,
      armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
      armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
      c = ca ++ cb ++ [armBinDirI k (armWidthOf n) d ra rb] →
      clob = maskNone → scrOut = scr₂ →
      ((k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) → P)
    (hLogSpec : (imm = 0#n ∧ ((k = .and ∧ c = armMovImmI d 0#64) ∨
        ((k = .or ∨ k = .xor) ∧
          c = [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]))) ∨
      (imm = ~~~0#n ∧
        ((k = .and ∧
          c = [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]) ∨
         (k = .or ∧ c = armMovImmI d (imm.setWidth 64)) ∨
         (k = .xor ∧
          c = [armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]))) →
      clob = maskNone → scrOut = scr → P)
    (hLogImm : ∀ (wlog : RegWidth) (c64 : BitVec 64) (dir : Instr),
      (wlog = armWidthOf n ∨ (n = 8 ∨ n = 16) ∧ wlog = .W32) →
      c64.setWidth n = imm → (n = 32 → c64.setWidth 32 = imm.setWidth 32) →
      armLogicImmDirI k wlog d rx (Int64.ofBitVec c64) = some dir →
      c = [dir] → clob = maskNone → scrOut = scr → P) : P := by
  have hn64 := mem_armWidths_le_64 hn
  dsimp only at hc
  have h := ite_split hc; clear hc; rcases h with ⟨h0, hc⟩ | ⟨_, hc⟩
  · have him0 : imm = 0#n := beq_iff_eq.mp h0
    rcases hklog with rfl | rfl | rfl <;> (
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩)
    · exact hLogSpec (Or.inl ⟨him0, Or.inl ⟨rfl, rfl⟩⟩) rfl rfl
    · exact hLogSpec (Or.inl ⟨him0, Or.inr ⟨Or.inl rfl, rfl⟩⟩) rfl rfl
    · exact hLogSpec (Or.inl ⟨him0, Or.inr ⟨Or.inr rfl, rfl⟩⟩) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hm1, hc⟩ | ⟨_, hc⟩
  · have him1 : imm = ~~~0#n := beq_iff_eq.mp hm1
    rcases hklog with rfl | rfl | rfl <;> (
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩)
    · exact hLogSpec (Or.inr ⟨him1, Or.inl ⟨rfl, rfl⟩⟩) rfl rfl
    · exact hLogSpec (Or.inr ⟨him1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) rfl rfl
    · exact hLogSpec (Or.inr ⟨him1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩) rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨_, hc⟩ | ⟨_, hc⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨dir, hdir, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hLogImm (armWidthOf n) (imm.setWidth 64) dir (Or.inl rfl)
      (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq])
      (fun hn32 => by
        subst hn32; rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
      hdir rfl rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hv2, hc⟩ | ⟨_, hc⟩
  · have hn816 : n = 8 ∨ n = 16 := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp hv2).1
    have h := bind_some_split hc; clear hc; rcases h with ⟨dir, hdir, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hLogImm .W32 (imm.signExtend 64) dir (Or.inr ⟨hn816, rfl⟩)
      (setWidth_signExtend_self hn64 imm)
      (fun hn32 => by rcases hn816 with h | h <;> cases (h.symm.trans hn32))
      hdir rfl rfl rfl
  have h := ite_split hc; clear hc; rcases h with ⟨hv3, hc⟩ | ⟨_, hc⟩
  · have hn816 : n = 8 ∨ n = 16 := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp hv3).1
    have h := bind_some_split hc; clear hc; rcases h with ⟨dir, hdir, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hLogImm .W32 (BitVec.ofNat 64 (armRepeatElement imm.toNat 32 n)) dir (Or.inr ⟨hn816, rfl⟩)
      (armRepeatElement_setWidth hn816 imm)
      (fun hn32 => by rcases hn816 with h | h <;> cases (h.symm.trans hn32))
      hdir rfl rfl rfl
  have hk_ne_mul : k ≠ .mul := by rcases hklog with rfl | rfl | rfl <;> exact fun h => nomatch h
  cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hpab hc <;>
    rcases hpab with ⟨rfl, rfl⟩
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hFb [] rx scr cb' rb scr' rfl hb rfl rfl rfl fun ⟨h, _⟩ => absurd h hk_ne_mul
  · have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
    rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hFb ca' ra scr' [] rx scr' ha rfl (by simp) rfl rfl fun ⟨h, _⟩ => absurd h hk_ne_mul

private theorem armBinOpScr_fb2_cases {scr : List (Reg × BitVec 64)} {k : ArmBinK} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (h : (armArgInScr scr .X16 pa >>= fun a => armArgInScr a.2.2 .X17 pb >>= fun b =>
      some (a.1 ++ b.1 ++ [armBinDirI k (armWidthOf n) d a.2.1 b.2.1], maskNone, b.2.2)) =
      some (c, clob, scrOut))
    (hOk : (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) {P : Prop}
    (hFb : ∀ ca ra scr₁ cb rb scr₂,
      armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
      armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
      c = ca ++ cb ++ [armBinDirI k (armWidthOf n) d ra rb] →
      clob = maskNone → scrOut = scr₂ →
      ((k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) → P) : P := by
  have h1 := bind_some_split h; clear h; rcases h1 with ⟨⟨ca, ra, scr₁⟩, ha, h⟩
  have h2 := bind_some_split h; clear h; rcases h2 with ⟨⟨cb, rb, scr₂⟩, hb, h⟩
  rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
  exact hFb ca ra scr₁ cb rb scr₂ ha hb rfl rfl rfl hOk

private theorem armBinOpScr_mul_cases {scr : List (Reg × BitVec 64)} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armBinOpScrIns scr .mul n pa pb d = some (c, clob, scrOut)) {P : Prop}
    (hFb : n ∈ [8, 16, 32, 64] → ∀ ca ra scr₁ cb rb scr₂,
      armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
      armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
      c = ca ++ cb ++ [armBinDirI .mul (armWidthOf n) d ra rb] →
      clob = maskNone → scrOut = scr₂ →
      ((ArmBinK.mul = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) → P)
    (hMul : n ∈ [8, 16, 32, 64] → ∀ (isSwap : Bool) (rx : XReg) (imm : BitVec n),
      (if isSwap then pa = .imm imm ∧ pb = .gpr (.reg rx)
       else pa = .gpr (.reg rx) ∧ pb = .imm imm) →
      c = (armMulRegImmScrIns scr (armWidthOf n) d rx imm).1 →
      clob = maskNone → scrOut = (armMulRegImmScrIns scr (armWidthOf n) d rx imm).2 → P) : P := by
  delta armBinOpScrIns at hc
  have h0 := ite_not_none_eq hc; clear hc; rcases h0 with ⟨hn_b, hc⟩
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  cases pa with
  | vec vr => exact vr.elim
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm _ => exact armBinOpScr_fb2_cases hc (fun ⟨_, _, h⟩ => nomatch h) (hFb hn)
    | gpr r => cases r with
      | SP => exact armBinOpScr_fb2_cases hc (fun ⟨_, _, h⟩ => nomatch h) (hFb hn)
      | reg rb =>
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact hMul hn true rb ca ⟨rfl, rfl⟩ rfl rfl rfl
  | gpr r => cases r with
    | SP => dsimp only [armArgInScr, bind, Option.bind] at hc; cases hc
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr _ => exact armBinOpScr_fb2_cases hc (fun _ => ⟨ra, rfl⟩) (hFb hn)
      | imm cb =>
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact hMul hn false ra cb ⟨rfl, rfl⟩ rfl rfl rfl

private theorem armBinOpScr_add_cases {scr : List (Reg × BitVec 64)} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armBinOpScrIns scr .add n pa pb d = some (c, clob, scrOut)) {P : Prop}
    (hFb : n ∈ [8, 16, 32, 64] → ∀ ca ra scr₁ cb rb scr₂,
      armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
      armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
      c = ca ++ cb ++ [armBinDirI .add (armWidthOf n) d ra rb] →
      clob = maskNone → scrOut = scr₂ →
      ((ArmBinK.add = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) → P)
    (hAdd : n ∈ [8, 16, 32, 64] → ∀ (isSwap : Bool) (rx : XReg) (imm : BitVec n) (dir : Instr),
      (if isSwap then pa = .imm imm ∧ pb = .gpr (.reg rx)
       else pa = .gpr (.reg rx) ∧ pb = .imm imm) →
      armAddSubImmI? false (armWidthOf n) d rx imm = some dir →
      c = [dir] → clob = maskNone → scrOut = scr → P) : P := by
  delta armBinOpScrIns at hc
  have h0 := ite_not_none_eq hc; clear hc; rcases h0 with ⟨hn_b, hc⟩
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  cases pa with
  | vec vr => exact vr.elim
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm _ => exact armBinOpScr_fb2_cases hc (fun ⟨h, _⟩ => nomatch h) (hFb hn)
    | gpr r => cases r with
      | SP => exact armBinOpScr_fb2_cases hc (fun ⟨h, _⟩ => nomatch h) (hFb hn)
      | reg rb =>
        dsimp only at hc
        cases hdir : armAddSubImmI? false (armWidthOf n) d rb ca with
        | none =>
          rw [hdir] at hc
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hFb hn ca' ra scr' [] rb scr' ha rfl (by simp) rfl rfl fun ⟨h, _⟩ => nomatch h
        | some dir =>
          rw [hdir] at hc
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hAdd hn true rb ca dir ⟨rfl, rfl⟩ hdir rfl rfl rfl
  | gpr r => cases r with
    | SP => dsimp only [armArgInScr, bind, Option.bind] at hc; cases hc
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr _ => exact armBinOpScr_fb2_cases hc (fun _ => ⟨ra, rfl⟩) (hFb hn)
      | imm cb =>
        dsimp only at hc
        cases hdir : armAddSubImmI? false (armWidthOf n) d ra cb with
        | none =>
          rw [hdir] at hc
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hFb hn [] ra scr cb' rb scr' rfl hb rfl rfl rfl fun ⟨h, _⟩ => nomatch h
        | some dir =>
          rw [hdir] at hc
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hAdd hn false ra cb dir ⟨rfl, rfl⟩ hdir rfl rfl rfl

private theorem armBinOpScr_sub_cases {scr : List (Reg × BitVec 64)} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armBinOpScrIns scr .sub n pa pb d = some (c, clob, scrOut)) {P : Prop}
    (hFb : n ∈ [8, 16, 32, 64] → ∀ ca ra scr₁ cb rb scr₂,
      armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
      armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
      c = ca ++ cb ++ [armBinDirI .sub (armWidthOf n) d ra rb] →
      clob = maskNone → scrOut = scr₂ →
      ((ArmBinK.sub = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) → P)
    (hSubImm : n ∈ [8, 16, 32, 64] → ∀ (rx : XReg) (imm : BitVec n) (dir : Instr),
      pa = .gpr (.reg rx) → pb = .imm imm →
      armAddSubImmI? true (armWidthOf n) d rx imm = some dir →
      c = [dir] → clob = maskNone → scrOut = scr → P)
    (hSubSpec : n ∈ [8, 16, 32, 64] → ∀ (ca : BitVec n) (rb : XReg),
      pa = .imm ca → pb = .gpr (.reg rb) →
      ((ca = 0#n ∧ c = [armIselInsI (.SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rb))]) ∨
       (ca = ~~~0#n ∧
        c = [armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rb))])) →
      clob = maskNone → scrOut = scr → P) : P := by
  delta armBinOpScrIns at hc
  have h0 := ite_not_none_eq hc; clear hc; rcases h0 with ⟨hn_b, hc⟩
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  cases pa with
  | vec vr => exact vr.elim
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm _ => exact armBinOpScr_fb2_cases hc (fun ⟨h, _⟩ => nomatch h) (hFb hn)
    | gpr r => cases r with
      | SP => exact armBinOpScr_fb2_cases hc (fun ⟨h, _⟩ => nomatch h) (hFb hn)
      | reg rb =>
        dsimp only at hc
        have h := ite_split hc; clear hc; rcases h with ⟨hca0, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hSubSpec hn ca rb rfl rfl (Or.inl ⟨beq_iff_eq.mp hca0, rfl⟩) rfl rfl
        have h := ite_split hc; clear hc; rcases h with ⟨hcan1, hc⟩ | ⟨_, hc⟩
        · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hSubSpec hn ca rb rfl rfl (Or.inr ⟨beq_iff_eq.mp hcan1, rfl⟩) rfl rfl
        have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca', ra, scr'⟩, ha, hc⟩
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact hFb hn ca' ra scr' [] rb scr' ha rfl (by simp) rfl rfl fun ⟨h, _⟩ => nomatch h
  | gpr r => cases r with
    | SP => dsimp only [armArgInScr, bind, Option.bind] at hc; cases hc
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr _ => exact armBinOpScr_fb2_cases hc (fun _ => ⟨ra, rfl⟩) (hFb hn)
      | imm cb =>
        dsimp only at hc
        cases hdir : armAddSubImmI? true (armWidthOf n) d ra cb with
        | none =>
          rw [hdir] at hc
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb', rb, scr'⟩, hb, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hFb hn [] ra scr cb' rb scr' rfl hb rfl rfl rfl fun ⟨h, _⟩ => nomatch h
        | some dir =>
          rw [hdir] at hc
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact hSubImm hn ra cb dir rfl rfl hdir rfl rfl rfl

private theorem armBinOpScr_log_cases {scr : List (Reg × BitVec 64)} {k : ArmBinK} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hklog : k = .and ∨ k = .or ∨ k = .xor)
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut)) {P : Prop}
    (hFb : n ∈ [8, 16, 32, 64] → ∀ ca ra scr₁ cb rb scr₂,
      armArgInScr scr .X16 pa = some (ca, ra, scr₁) →
      armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂) →
      c = ca ++ cb ++ [armBinDirI k (armWidthOf n) d ra rb] →
      clob = maskNone → scrOut = scr₂ →
      ((k = .mul ∧ ∃ rx, pb = .gpr (.reg rx)) → ∃ rx, pa = .gpr (.reg rx)) → P)
    (hLogSpec : n ∈ [8, 16, 32, 64] →
      ∀ (isSwap : Bool) (rx : XReg) (imm : BitVec n),
      (if isSwap then pa = .imm imm ∧ pb = .gpr (.reg rx)
       else pa = .gpr (.reg rx) ∧ pb = .imm imm) →
      ((imm = 0#n ∧ ((k = .and ∧ c = armMovImmI d 0#64) ∨
        ((k = .or ∨ k = .xor) ∧
          c = [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]))) ∨
       (imm = ~~~0#n ∧
        ((k = .and ∧
          c = [armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))]) ∨
         (k = .or ∧ c = armMovImmI d (imm.setWidth 64)) ∨
         (k = .xor ∧
          c = [armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rx))])))) →
      clob = maskNone → scrOut = scr → P)
    (hLogImm : n ∈ [8, 16, 32, 64] →
      ∀ (isSwap : Bool) (rx : XReg) (imm : BitVec n) (wlog : RegWidth) (c64 : BitVec 64)
        (dir : Instr),
      (if isSwap then pa = .imm imm ∧ pb = .gpr (.reg rx)
       else pa = .gpr (.reg rx) ∧ pb = .imm imm) →
      (wlog = armWidthOf n ∨ (n = 8 ∨ n = 16) ∧ wlog = .W32) →
      c64.setWidth n = imm → (n = 32 → c64.setWidth 32 = imm.setWidth 32) →
      armLogicImmDirI k wlog d rx (Int64.ofBitVec c64) = some dir →
      c = [dir] → clob = maskNone → scrOut = scr → P) : P := by
  have hneMul : k ≠ .mul := by rcases hklog with rfl | rfl | rfl <;> exact fun h => nomatch h
  have hn_b : [8, 16, 32, 64].contains n = true := by
    delta armBinOpScrIns at hc; exact (ite_not_none_eq hc).1
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  cases pa with
  | vec vr => exact vr.elim
  | imm ca => cases pb with
    | vec vr => exact vr.elim
    | imm cb =>
      refine armBinOpScr_fb2_cases (by
        rcases hklog with rfl | rfl | rfl <;>
          (delta armBinOpScrIns at hc; rw [hn_b] at hc; exact hc))
        (fun ⟨h, _⟩ => absurd h hneMul) (hFb hn)
    | gpr r => cases r with
      | SP =>
        refine armBinOpScr_fb2_cases (by
          rcases hklog with rfl | rfl | rfl <;>
            (delta armBinOpScrIns at hc; rw [hn_b] at hc; exact hc))
          (fun ⟨h, _⟩ => absurd h hneMul) (hFb hn)
      | reg rb =>
        exact armBinOpScr_logicRegImm_cases k hn _ _ d true rb ca hklog ⟨rfl, rfl⟩
          (by rcases hklog with rfl | rfl | rfl <;>
            (delta armBinOpScrIns at hc; rw [hn_b] at hc; exact hc))
          (hFb hn) (hLogSpec hn true rb ca ⟨rfl, rfl⟩)
          (fun wlog c64 dir hw hc64 hc32 hd' hc1 hcl hs =>
            hLogImm hn true rb ca wlog c64 dir ⟨rfl, rfl⟩ hw hc64 hc32 hd' hc1 hcl hs)
  | gpr r => cases r with
    | SP =>
      rcases hklog with rfl | rfl | rfl <;>
        (delta armBinOpScrIns at hc; rw [hn_b] at hc
         dsimp only [armArgInScr, bind, Option.bind] at hc; cases hc)
    | reg ra => cases pb with
      | vec vr => exact vr.elim
      | gpr r2 =>
        refine armBinOpScr_fb2_cases (by
          rcases hklog with rfl | rfl | rfl <;>
            (delta armBinOpScrIns at hc; rw [hn_b] at hc; exact hc))
          (fun _ => ⟨ra, rfl⟩) (hFb hn)
      | imm cb =>
        exact armBinOpScr_logicRegImm_cases k hn _ _ d false ra cb hklog ⟨rfl, rfl⟩
          (by rcases hklog with rfl | rfl | rfl <;>
            (delta armBinOpScrIns at hc; rw [hn_b] at hc; exact hc))
          (hFb hn) (hLogSpec hn false ra cb ⟨rfl, rfl⟩)
          (fun wlog c64 dir hw hc64 hc32 hd' hc1 hcl hs =>
            hLogImm hn false ra cb wlog c64 dir ⟨rfl, rfl⟩ hw hc64 hc32 hd' hc1 hcl hs)

private theorem pargHolds_swap {n : Nat} {s : MachineData}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {va vb imm : BitVec n} {isSwap : Bool} {rx : XReg}
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpab : if isSwap then pa = .imm imm ∧ pb = .gpr (.reg rx)
      else pa = .gpr (.reg rx) ∧ pb = .imm imm) :
    if isSwap then
      armMach.PArgHolds s (.bits n) (.imm imm) va ∧
        armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) vb
    else
      armMach.PArgHolds s (.bits n) (.gpr (.reg rx)) va ∧
        armMach.PArgHolds s (.bits n) (.imm imm) vb := by
  cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hpab ⊢ <;>
    rcases hpab with ⟨rfl, rfl⟩ <;> exact ⟨hpa, hpb⟩

private theorem armBinOpScr_log_wp_core [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK)
    {n : Nat} (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (hklog : k = .and ∨ k = .or ∨ k = .xor)
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s :=
  armBinOpScr_log_cases hklog hc
    (fun hn _ _ _ _ _ _ ha hb hceq hcl hsce hOk =>
      armBinOpScr_fallback_wp_core k hn pa pb d hga hgb hscr hpa hpb ha hb hceq hcl hsce hOk)
    (fun hn isSwap rx imm hpab hspec hcl hsce =>
      armBinOpScr_logicSpecial_wp_core k hn pa pb d hscr isSwap rx imm hklog
        (pargHolds_swap hpa hpb hpab) hspec hcl hsce)
    (fun hn isSwap rx imm wlog c64 _ hpab hwlog hc64 hc32 hdir hceq hcl hsce =>
      armBinOpScr_logicImm_wp_core k hn pa pb d hscr isSwap rx imm wlog c64 hklog hwlog hc64
        hc32 hdir (pargHolds_swap hpa hpb hpab) hceq hcl hsce)

private theorem armBinOpScr_subSpec_wp [Host] {scr : List (Reg × BitVec 64)} {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (ca : BitVec n) (rb d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData} (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) (.imm ca) va)
    (hpb : armMach.PArgHolds s (.bits n) (.gpr (.reg rb)) vb)
    (hspec : (ca = 0#n ∧
        c = [armIselInsI (.SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rb))]) ∨
      (ca = ~~~0#n ∧
        c = [armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh rb))]))
    (hclob : clob = maskNone) (hsce : scrOut = scr) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval .sub va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, (PArg.imm ca : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx)) ∨
          (ArmBinK.sub = .mul ∧
            ∃ rx, (PArg.gpr (.reg rb) : PArg Reg Empty ArmCond (.bits n)) = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
  have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
    simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
  subst hclob; cases hsce
  rcases hspec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [emitClean_cons, emitClean_nil]
  · have hva0 : va = 0#n := hpa.symm
    refine armWp_mono (armWrDstScr_wp_core hn64 (armSubNegDir_wp (armWidthOf n) d rb s)
        rfl hfr0 hscr
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
              BitVec.setWidth_setWidth_of_le _ hnw, hrb]; simp [armBinEval, hva0])
        (fun hn32 => by
          subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrb]; simp [armBinEval, hva0]))
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
  · have hvan1 : va = ~~~0#n := hpa.symm
    refine armWp_mono (armWrDstScr_wp_core hn64 (armOrnNotDir_wp (armWidthOf n) d rb s)
        rfl hfr0 hscr
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_not hnw,
              BitVec.setWidth_setWidth_of_le _ hnw, hrb]
            dsimp only [armBinEval]; rw [hvan1, bv_not0_sub_eq_not])
        (fun hn32 => by
          subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hrb]
          dsimp only [armBinEval]; rw [hvan1, bv_not0_sub_eq_not]))
      fun s' ⟨hg, hm, hf, hsc16⟩ => ⟨hg, hm, hf, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩

public theorem armBinOpScr_wp_core [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      (XRegOrSp.reg d ∉ armScratch →
        ScrOk armMach armScratch scrOut s' ∧
        (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16))) (fun _ _ => False) s := by
  cases k with
  | mul =>
    exact armBinOpScr_mul_cases hc
      (fun hn _ _ _ _ _ _ ha hb hceq hcl hsce hOk =>
        armBinOpScr_fallback_wp_core .mul hn pa pb d hga hgb hscr hpa hpb ha hb hceq hcl hsce hOk)
      fun hn isSwap rx imm hpab hceq hcl hsce => by
        subst hceq hcl hsce
        cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hpab <;>
          rcases hpab with ⟨rfl, rfl⟩
        · have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
          exact armWp_mono (armBinOpScr_mulImm_wp_core hn d rx imm hscr hra
              (hga (.reg rx) (by simp [PArg.gprs])))
            fun s' ⟨hg, hm, hfr, hsc16⟩ =>
              ⟨by simpa only [armBinEval, show imm = vb from hpb] using hg,
               hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
        · have hrb : (s.regs.getXReg rx).toBitVec.setWidth n = vb := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
          exact armWp_mono (armBinOpScr_mulImm_wp_core hn d rx imm hscr hrb
              (hgb (.reg rx) (by simp [PArg.gprs])))
            fun s' ⟨hg, hm, hfr, hsc16⟩ =>
              ⟨by simpa only [armBinEval, show imm = va from hpa, BitVec.mul_comm] using hg,
               hm, hfr, fun hd => ⟨(hsc16 hd).1, fun _ => (hsc16 hd).2⟩⟩
  | add =>
    exact armBinOpScr_add_cases hc
      (fun hn _ _ _ _ _ _ ha hb hceq hcl hsce hOk =>
        armBinOpScr_fallback_wp_core .add hn pa pb d hga hgb hscr hpa hpb ha hb hceq hcl hsce hOk)
      fun hn isSwap rx imm dir hpab hdir hceq hcl hsce =>
        armBinOpScr_addSubImm_wp_core .add hn pa pb d hscr false isSwap (Or.inl rfl) rx imm
          hdir rfl (pargHolds_swap hpa hpb hpab) hceq hcl hsce
  | sub =>
    exact armBinOpScr_sub_cases hc
      (fun hn _ _ _ _ _ _ ha hb hceq hcl hsce hOk =>
        armBinOpScr_fallback_wp_core .sub hn pa pb d hga hgb hscr hpa hpb ha hb hceq hcl hsce hOk)
      (fun hn rx imm dir hpaEq hpbEq hdir hceq hcl hsce => by
        subst hpaEq hpbEq
        exact armBinOpScr_addSubImm_wp_core .sub hn _ _ d hscr true false (Or.inr rfl) rx imm
          hdir rfl ⟨hpa, hpb⟩ hceq hcl hsce)
      fun hn ca rb hpaEq hpbEq hspec hcl hsce => by
        subst hpaEq hpbEq; exact armBinOpScr_subSpec_wp hn ca rb d hscr hpa hpb hspec hcl hsce
  | and => exact armBinOpScr_log_wp_core .and pa pb d (Or.inl rfl) hc hga hgb hscr hpa hpb
  | or => exact armBinOpScr_log_wp_core .or pa pb d (Or.inr (Or.inl rfl)) hc hga hgb hscr hpa hpb
  | xor => exact armBinOpScr_log_wp_core .xor pa pb d (Or.inr (Or.inr rfl)) hc hga hgb hscr hpa hpb

public theorem armBinOpScr_wp [Host] {scr : List (Reg × BitVec 64)} (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut))
    (hd : XRegOrSp.reg d ∉ armScratch)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      (((∃ rx, pa = .gpr (.reg rx)) ∨ (k = .mul ∧ ∃ rx, pb = .gpr (.reg rx))) →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s :=
  armWp_mono (armBinOpScr_wp_core k pa pb d hc hga hgb hscr hpa hpb)
    fun _ ⟨hg, hm, hfr, hsc16⟩ => ⟨hg, hm, hfr, hsc16 hd⟩

public theorem armBinOp_wp [Host] (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armBinOpIns k n pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armBinEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  delta armBinOpIns at hc
  rw [Option.map_eq_some_iff] at hc
  rcases hc with ⟨⟨c', clob', scrOut⟩, hc', hpair⟩
  cases hpair
  exact armWp_mono (armBinOpScr_wp_core k pa pb d hc' hga hgb (scrOk_nil s) hpa hpb)
    fun _ ⟨hg, hm, hfr, _⟩ => ⟨hg, hm, hfr⟩

public theorem armBinOpScrIns_clob_none (scr : List (Reg × BitVec 64)) (k : ArmBinK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armBinOpScrIns scr k n pa pb d = some (c, clob, scrOut)) : clob = maskNone := by
  cases k with
  | mul =>
    exact armBinOpScr_mul_cases hc (fun _ _ _ _ _ _ _ _ _ _ h _ _ => h) (fun _ _ _ _ _ _ h _ => h)
  | add =>
    exact armBinOpScr_add_cases hc (fun _ _ _ _ _ _ _ _ _ _ h _ _ => h)
      (fun _ _ _ _ _ _ _ _ h _ => h)
  | sub =>
    exact armBinOpScr_sub_cases hc (fun _ _ _ _ _ _ _ _ _ _ h _ _ => h)
      (fun _ _ _ _ _ _ _ _ h _ => h) (fun _ _ _ _ _ _ h _ => h)
  | and =>
    exact armBinOpScr_log_cases (Or.inl rfl) hc (fun _ _ _ _ _ _ _ _ _ _ h _ _ => h)
      (fun _ _ _ _ _ _ h _ => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h)
  | or =>
    exact armBinOpScr_log_cases (Or.inr (Or.inl rfl)) hc (fun _ _ _ _ _ _ _ _ _ _ h _ _ => h)
      (fun _ _ _ _ _ _ h _ => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h)
  | xor =>
    exact armBinOpScr_log_cases (Or.inr (Or.inr rfl)) hc (fun _ _ _ _ _ _ _ _ _ _ h _ _ => h)
      (fun _ _ _ _ _ _ h _ => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h)

public theorem armNegOp_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (if ![8, 16, 32, 64].contains n then none
      else match pa with
        | .imm cv => some (armMovImmI d ((-cv).setWidth 64), maskNone)
        | .gpr (.reg r) =>
          some ([armIselInsI (.SUB_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh r))],
            maskNone)
        | .gpr .SP => none) = some (c, clob))
    (hp : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (-va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  obtain ⟨hn_b, hc⟩ := ite_not_none_eq hc
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  have hn64 := mem_armWidths_le_64 hn
  have hnw := mem_armWidths_le_armWidth hn
  cases pa with
  | vec vr => exact vr.elim
  | imm cv =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp; subst hp
    exact armImmPool_wp hn64 d s (-cv)
  | gpr r => cases r with
    | SP => cases hc
    | reg rx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
      exact armWrDst_of_eq hn64 d (armSubNegDir_wp (armWidthOf n) d rx s)
        (by rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_neg_of_le hnw,
          BitVec.setWidth_setWidth_of_le _ hnw, hra])
        (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra])

public theorem armNotOp_wp [Host] {n : Nat} (pa : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (if ![8, 16, 32, 64].contains n then none
      else match pa with
        | .imm cv => some (armMovImmI d ((~~~cv).setWidth 64), maskNone)
        | .gpr (.reg r) =>
          some ([armIselInsI (.ORN_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh r))],
            maskNone)
        | .gpr .SP => none) = some (c, clob))
    (hp : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (~~~va) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  obtain ⟨hn_b, hc⟩ := ite_not_none_eq hc
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  have hn64 := mem_armWidths_le_64 hn
  cases pa with
  | vec vr => exact vr.elim
  | imm cv =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp only [Machine.PArgHolds] at hp; subst hp
    exact armImmPool_wp hn64 d s (~~~cv)
  | gpr r => cases r with
    | SP => cases hc
    | reg rx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩; simp only [emitClean_cons, emitClean_nil]
      have hra : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hp.2
      exact armWrDst_of_eq hn64 d (armOrnNotDir_wp (armWidthOf n) d rx s)
        (by apply BitVec.eq_of_getLsbD_eq; intro i hi
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp [hi, armWidthOf, ← hra])
        (fun hn32 => by subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra])

/-! ## 3. Shifts (`armShiftOp`) and rotates (`armRotOp`) -/

@[expose]
public def armShiftEval (k : ArmShiftK) {m : Nat} (a b : BitVec m) : BitVec m :=
  match k with
  | .shl => a <<< (b.toNat % m)
  | .lshr => a >>> (b.toNat % m)
  | .ashr => a.sshiftRight (b.toNat % m)

private theorem armShiftDir_wp [Host] (k : ArmShiftK) (w : RegWidth) (d ra rb : XReg)
  (s : MachineData) :
    _root_.Program.wp [match k with
      | .shl => ins (.LSLV (zr d w) (zr ra w) (zr rb w))
      | .lshr => ins (.LSRV (zr d w) (zr ra w) (zr rb w))
      | .ashr => ins (.ASRV (zr d w) (zr ra w) (zr rb w))]
      (fun s' => s' = wr s d ((armShiftEval k
        ((s.regs.getXReg ra).toBitVec.setWidth w.bits)
        ((s.regs.getXReg rb).toBitVec.setWidth w.bits)).setWidth 64))
      (fun _ _ => False) s := by
  cases k <;> cases w <;>
    exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
      simp only [t_step_simp, BitVec.ushiftRight_eq, RegWidth.bits, MemWidth.bits,
        BitVec.setWidth_eq]
      exact hk _ rfl

private theorem armAndiMask32_wp [Host] {n : Nat} (hn : n = 8 ∨ n = 16) (src : XReg) (s :
  MachineData) :
    _root_.Program.wp [ins (.AND_i (.low (.reg .X17) .W32) (zr src .W32) (armShiftMaskConst n))]
      (fun s' => s' = wr s .X17 (((s.regs.getXReg src).toBitVec.setWidth 32 &&& BitVec.ofNat 32 (n
        - 1)).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    have hmask : (BitVec.ofInt 32 (Int64.ofNat (n - 1)).toInt) = BitVec.ofNat 32 (n - 1) := by
      rcases hn with rfl | rfl <;> decide
    simp only [t_step_simp, ConstExpr.interp!, armShiftMaskConst, hmask]; exact hk _ rfl

private theorem armAndiMask32_eq {n : Nat} (hn : n = 8 ∨ n = 16) {x : BitVec 32} {v : BitVec n}
    (hx : x.setWidth n = v) :
    x &&& BitVec.ofNat 32 (n - 1) = v.setWidth 32 &&& BitVec.ofNat 32 (n - 1) := by
  have hnw : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and]
  by_cases hin : i < n
  · have hxi := congrArg (fun z => z.getLsbD i) hx
    simp only [BitVec.getLsbD_setWidth, hin, hi, decide_true, Bool.true_and] at hxi ⊢
    rw [hxi]
  · simp [getLsbD_shiftMask_ge hn hin]

private theorem evalUBFM_w32_slice (x : BitVec 32) {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi < 32) :
    evalUBFM (w := .W32) x lo hi = ((x >>> lo).setWidth (hi - lo + 1)).setWidth 32 := by
  have hlo : lo % 32 = lo := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hhi)
  have hhi' : hi % 32 = hi := Nat.mod_eq_of_lt hhi
  change (if hi % 32 ≥ lo % 32 then
      ((x >>> (lo % 32)).take (hi % 32 - lo % 32 + 1)).zeroExtend 32
    else
      ((x.take (hi % 32 + 1)).zeroExtend 32) <<< (32 - lo % 32)) = _
  rw [hlo, hhi']
  simp only [hle, ↓reduceIte, BitVec.zeroExtend, BitVec.take]
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi32]

private theorem evalSBFM_w32_slice (x : BitVec 32) {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi < 32) :
    evalSBFM (w := .W32) x lo hi = ((x >>> lo).setWidth (hi - lo + 1)).signExtend 32 := by
  have hlo : lo % 32 = lo := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hhi)
  have hhi' : hi % 32 = hi := Nat.mod_eq_of_lt hhi
  change (if hi % 32 ≥ lo % 32 then
      ((x >>> (lo % 32)).take (hi % 32 - lo % 32 + 1)).signExtend 32
    else
      ((x.take (hi % 32 + 1)).signExtend (32 - (32 - lo % 32))).zeroExtend 32 <<<
        (32 - lo % 32)) = _
  rw [hlo, hhi']
  simp only [hle, ↓reduceIte, BitVec.take]
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hiw
  simp [hiw]

private theorem sub_one_sub_add_one {a n : Nat} (ha : a < n) : n - 1 - a + 1 = n - a := by
  have hle : a ≤ n - 1 := Nat.le_sub_one_of_lt ha
  rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt ha)]

public theorem ubfm_lshr_subword {n : Nat} (hn : n = 8 ∨ n = 16) (x : BitVec 32) {v : BitVec n}
    (hx : x.setWidth n = v) {amt : Nat} (hamt : amt < n) :
    evalUBFM (w := .W32) x amt (n - 1) = (v >>> amt).setWidth 32 := by
  have hle : amt ≤ n - 1 := Nat.le_sub_one_of_lt hamt
  have hhi : n - 1 < 32 := by rcases hn with rfl | rfl <;> decide
  rw [evalUBFM_w32_slice x hle hhi, sub_one_sub_add_one hamt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi32, decide_true, Bool.true_and]
  by_cases hiw : i < n - amt
  · have hadd : amt + i < n := Nat.add_comm i amt ▸ Nat.add_lt_of_lt_sub hiw
    have hbit := congrArg (fun z => z.getLsbD (amt + i)) hx
    simp only [BitVec.getLsbD_setWidth, hadd, decide_true, Bool.true_and] at hbit
    simp only [hiw, decide_true, Bool.true_and, hbit]
  · have hge : n ≤ amt + i := Nat.add_comm i amt ▸ Nat.le_add_of_sub_le (Nat.le_of_not_lt hiw)
    have h0 : v.getLsbD (amt + i) = false := BitVec.getLsbD_of_ge v _ hge
    simp [hiw, h0]

public theorem sbfm_ashr_subword {n : Nat} (hn : n = 8 ∨ n = 16) (x : BitVec 32) {v : BitVec n}
    (hx : x.setWidth n = v) {amt : Nat} (hamt : amt < n) :
    (evalSBFM (w := .W32) x amt (n - 1)).setWidth n = v.sshiftRight amt := by
  have hle : amt ≤ n - 1 := Nat.le_sub_one_of_lt hamt
  have hhi : n - 1 < 32 := by rcases hn with rfl | rfl <;> decide
  have hnw : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hn0 : 0 < n := by rcases hn with rfl | rfl <;> decide
  rw [evalSBFM_w32_slice x hle hhi, sub_one_sub_add_one hamt]
  apply BitVec.eq_of_getLsbD_eq; intro i hin
  have hi32 : i < 32 := Nat.lt_of_lt_of_le hin hnw
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight,
    hin, hi32, decide_true, Bool.true_and, Nat.not_le_of_gt hin, decide_false, Bool.not_false]
  by_cases hiw : i < n - amt
  · have hadd : amt + i < n := Nat.add_comm i amt ▸ Nat.add_lt_of_lt_sub hiw
    have hbit := congrArg (fun z => z.getLsbD (amt + i)) hx
    simp only [BitVec.getLsbD_setWidth, hadd, decide_true, Bool.true_and] at hbit
    simp only [hiw, ↓reduceIte, BitVec.getLsbD_ushiftRight, decide_true, Bool.true_and, hadd, hbit]
  · have hge : ¬ (amt + i < n) :=
      Nat.not_lt_of_ge (Nat.add_comm i amt ▸ Nat.le_add_of_sub_le (Nat.le_of_not_lt hiw))
    have hlast : n - 1 < n := Nat.sub_lt hn0 Nat.one_pos
    have hbit := congrArg (fun z => z.getLsbD (n - 1)) hx
    simp only [BitVec.getLsbD_setWidth, hlast, decide_true, Bool.true_and] at hbit
    have hpos : 0 < n - amt := Nat.sub_pos_of_lt hamt
    have hsum : amt + (n - amt - 1) = n - 1 := by
      rw [← Nat.add_sub_assoc hpos, Nat.add_sub_cancel' (Nat.le_of_lt hamt)]
    simp only [hiw, ↓reduceIte, hge, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, Nat.sub_lt hpos Nat.one_pos, decide_true, Bool.true_and,
      hsum, hbit]

private theorem ubfm_rot_subword {n : Nat} (hn : n = 8 ∨ n = 16) (v : BitVec n) {k : Nat}
    (_hk0 : 0 < k) (hk : k < n) :
    (evalUBFM (w := .W32) (v.setWidth 32 ||| v.setWidth 32 <<< n) k (k + n - 1)).setWidth n =
      v.rotateRight k := by
  have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
  have hnw : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have h2n : n + n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  have hle : k ≤ k + n - 1 := Nat.le_sub_of_add_le (Nat.add_le_add_left hn0 k)
  have hhi : k + n - 1 < 32 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hk n) h2n)
  have hlen : k + n - 1 - k + 1 = n := by
    rw [Nat.add_sub_assoc hn0, Nat.add_sub_cancel_left, Nat.sub_add_cancel hn0]
  have hkmod : k % n = k := Nat.mod_eq_of_lt hk
  rw [evalUBFM_w32_slice _ hle hhi, hlen]
  apply BitVec.eq_of_getLsbD_eq; intro i hin
  have hi32 : i < 32 := Nat.lt_of_lt_of_le hin hnw
  have hki32 : k + i < 32 := Nat.lt_of_lt_of_le (Nat.add_lt_add hk hin) h2n
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight, hin, hi32, hki32, decide_true,
    Bool.true_and, hkmod]
  by_cases hlt : k + i < n
  · have hi' : i < n - k := Nat.lt_sub_of_add_lt (Nat.add_comm k i ▸ hlt)
    simp only [hlt, hi', decide_true, Bool.not_true, Bool.false_and,
      Bool.or_false, ↓reduceIte]
  · have hge : n ≤ k + i := Nat.le_of_not_lt hlt
    have h0 : v.getLsbD (k + i) = false := BitVec.getLsbD_of_ge v _ hge
    have hi' : ¬ (i < n - k) := Nat.not_lt_of_ge (Nat.sub_le_of_le_add (Nat.add_comm k i ▸ hge))
    have heq : k + i - n = i - (n - k) := by
      have h1 : k + i - n + (n - k) = i := by
        rw [← Nat.sub_add_comm hge, Nat.add_right_comm k i (n - k),
          Nat.add_sub_cancel' (Nat.le_of_lt hk), Nat.add_sub_cancel_left]
      exact Nat.eq_sub_of_add_eq h1
    have hsub32 : i - (n - k) < 32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi32
    simp only [hlt, hi', h0, heq, hsub32, decide_true, decide_false, Bool.not_false,
      Bool.false_or, Bool.true_and, ↓reduceIte]

private theorem armAndiMask32_reg_eq {n : Nat} (hn : n = 8 ∨ n = 16) (s s' : MachineData)
    (rb : XReg) (vb : BitVec n)
    (hs' : s' = wr s .X17
      (((s.regs.getXReg rb).toBitVec.setWidth 32 &&& BitVec.ofNat 32 (n - 1)).setWidth 64))
    (hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb) :
    (s'.regs.getXReg .X17).toBitVec.setWidth 32 = vb.setWidth 32 &&& BitVec.ofNat 32 (n - 1) := by
  have hnw : n ≤ 32 := by rcases hn with rfl | rfl <;> decide
  rw [hs']; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  exact armAndiMask32_eq hn (by rwa [BitVec.setWidth_setWidth_of_le _ hnw])

private theorem armShift3264_var_wp [Host] (k : ArmShiftK) {n : Nat} (hn' : n = 32 ∨ n = 64)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg} {s : MachineData}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    let w := armWidthOf n
    _root_.Program.wp (emitClean (ca ++ cb ++ [match k with
        | .shl => armIselInsI (.LSLV (zr d w) (zr ra w) (zr rb w))
        | .lshr => armIselInsI (.LSRV (zr d w) (zr ra w) (zr rb w))
        | .ashr => armIselInsI (.ASRV (zr d w) (zr ra w) (zr rb w))]))
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  intro w
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hclean : emitClean [match k with
        | .shl => armIselInsI (.LSLV (zr d w) (zr ra w) (zr rb w))
        | .lshr => armIselInsI (.LSRV (zr d w) (zr ra w) (zr rb w))
        | .ashr => armIselInsI (.ASRV (zr d w) (zr ra w) (zr rb w))] =
      [match k with
        | .shl => ins (.LSLV (zr d w) (zr ra w) (zr rb w))
        | .lshr => ins (.LSRV (zr d w) (zr ra w) (zr rb w))
        | .ashr => ins (.ASRV (zr d w) (zr ra w) (zr rb w))] := by cases k <;> rfl
  rw [emitClean_append, hclean]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂⟩
  refine armWrDst_after_scratch hn64 d (armShiftDir_wp k w d ra rb s₂) hd₂ hfr₂ ?_ ?_
  · rcases hn' with rfl | rfl
    · rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb,
        BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
    · rw [show (armWidthOf 64).bits = 64 from rfl, hra, hrb, BitVec.setWidth_eq, BitVec.setWidth_eq]
  · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]

private theorem armShift816_var_wp [Host] (k : ArmShiftK) {n : Nat} (hn' : n = 8 ∨ n = 16)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg} {s : MachineData}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    let ra' : XReg := match k with | .shl => ra | .lshr | .ashr => .X16
    _root_.Program.wp (emitClean (ca ++ cb ++
        (match k with
          | .shl => []
          | .lshr => [armExt32I false n .X16 ra]
          | .ashr => [armExt32I true n .X16 ra]) ++
        [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))] ++
        [match k with
          | .shl => armIselInsI (.LSLV (zr d .W32) (zr ra' .W32) (zr .X17 .W32))
          | .lshr => armIselInsI (.LSRV (zr d .W32) (zr ra' .W32) (zr .X17 .W32))
          | .ashr => armIselInsI (.ASRV (zr d .W32) (zr ra' .W32) (zr .X17 .W32))]))
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  intro ra'
  have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := Nat.le_trans hnw32 (by decide)
  simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, hneA, hneB, hd₂, _, hfr₂⟩
  cases k <;> dsimp only [ra'] <;> simp only [emitClean_append, emitClean_cons, emitClean_nil]
  · refine armScratch_cons x17_mem_scratch hd₂ hfr₂ (armAndiMask32_wp hn' rb s₂)
      fun s₃ hs₃ hd₃ hfr₃ => ?_
    refine armWrDst_after_scratch hn64 d (armShiftDir_wp .shl .W32 d ra .X17 s₃) hd₃ hfr₃ ?_
      (fun h => absurd h hn32)
    have h17 := armAndiMask32_reg_eq hn' s₂ s₃ rb vb hs₃ hrb
    have hra3 : (s₃.regs.getXReg ra).toBitVec.setWidth n = va := by
      rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm]; exact hra
    simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17]
    have hres := shl_subword_mask hn' ((s₃.regs.getXReg ra).toBitVec.setWidth 32) vb
    rw [BitVec.setWidth_setWidth_of_le _ hnw32, hra3] at hres
    rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact hres
  · refine armScratch_cons x16_mem_scratch hd₂ hfr₂ (armExt32_wp false hn0 hnw32 .X16 ra s₂ va hra)
      fun s₃ hs₃ hd₃ hfr₃ => ?_
    refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armAndiMask32_wp hn' rb s₃)
      fun s₄ hs₄ hd₄ hfr₄ => ?_
    refine armWrDst_after_scratch hn64 d (armShiftDir_wp .lshr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
      (fun h => absurd h hn32)
    have h17 := armAndiMask32_reg_eq hn' s₃ s₄ rb vb hs₄ (by
      rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb)
    have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = va.setWidth 32 := by
      rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₃]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
    rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact lshr_subword_mask hn' va vb
  · refine armScratch_cons x16_mem_scratch hd₂ hfr₂ (armExt32_wp true hn0 hnw32 .X16 ra s₂ va hra)
      fun s₃ hs₃ hd₃ hfr₃ => ?_
    refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armAndiMask32_wp hn' rb s₃)
      fun s₄ hs₄ hd₄ hfr₄ => ?_
    refine armWrDst_after_scratch hn64 d (armShiftDir_wp .ashr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
      (fun h => absurd h hn32)
    have h17 := armAndiMask32_reg_eq hn' s₃ s₄ rb vb hs₄ (by
      rw [hs₃, Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb)
    have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 = va.signExtend 32 := by
      rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₃]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
    rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact ashr_subword_mask hn' va vb

private theorem armShift3264_imm_wp [Host] (k : ArmShiftK) {n : Nat} (hn' : n = 32 ∨ n = 64)
    (ra d : XReg) (cb : BitVec n) {va vb : BitVec n} {s : MachineData}
    (hcb : cb = vb) (hra : (s.regs.getXReg ra).toBitVec.setWidth n = va) :
    _root_.Program.wp (emitClean [if (cb.toNat % n == 0) = true then
          armIselInsI (.ORR_s (zr d (armWidthOf n)) (xzr (armWidthOf n)) (sh ra))
        else match k with
          | .shl => armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
              (((armWidthOf n).bits - cb.toNat % n) % (armWidthOf n).bits)
              ((armWidthOf n).bits - 1 - cb.toNat % n))
          | .lshr => armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
              (cb.toNat % n) ((armWidthOf n).bits - 1))
          | .ashr => armIselInsI (.SBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
              (cb.toNat % n) ((armWidthOf n).bits - 1))])
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  subst hcb; simp only [emitClean_cons, emitClean_nil]
  by_cases hamt0 : (cb.toNat % n == 0) = true
  · simp only [hamt0, ↓reduceIte]
    have hz : cb.toNat % n = 0 := beq_iff_eq.mp hamt0
    have hsh0 : armShiftEval k va cb = va := by cases k <;> simp [armShiftEval, hz]
    refine armWrDst_of_eq hn64 d (armMovRegDir_wp (armWidthOf n) d ra s) ?_ ?_
    · rcases hn' with rfl | rfl
      · rw [show (armWidthOf 32).bits = 32 from rfl, BitVec.setWidth_setWidth_of_le _ hn64,
          BitVec.setWidth_eq, hra, hsh0]
      · rw [show (armWidthOf 64).bits = 64 from rfl, BitVec.setWidth_eq, BitVec.setWidth_eq,
          hra, hsh0]
    · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra, hsh0]
  · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
    have hlt : cb.toNat % n < (armWidthOf n).bits := by
      rcases hn' with rfl | rfl <;> exact Nat.mod_lt _ (by decide)
    have hins : [Kraken.Directive.instr (match k with
        | .shl => armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (((armWidthOf n).bits - cb.toNat % n) % (armWidthOf n).bits)
            ((armWidthOf n).bits - 1 - cb.toNat % n))
        | .lshr => armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (cb.toNat % n) ((armWidthOf n).bits - 1))
        | .ashr => armIselInsI (.SBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (cb.toNat % n) ((armWidthOf n).bits - 1)))] =
      [match k with
        | .shl => ins (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (((armWidthOf n).bits - cb.toNat % n) % (armWidthOf n).bits)
            ((armWidthOf n).bits - 1 - cb.toNat % n))
        | .lshr => ins (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (cb.toNat % n) ((armWidthOf n).bits - 1))
        | .ashr => ins (.SBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n))
            (cb.toNat % n) ((armWidthOf n).bits - 1))] := by cases k <;> rfl
    rw [hins]
    refine armWrDst_of_eq hn64 d
      (armShiftImmDir_wp k (armWidthOf n) d ra (cb.toNat % n) hlt s) ?_ ?_
    · rcases hn' with rfl | rfl
      · rw [show (armWidthOf 32).bits = 32 from rfl, hra, BitVec.setWidth_setWidth_of_le _ hn64,
          BitVec.setWidth_eq]; cases k <;> rfl
      · rw [show (armWidthOf 64).bits = 64 from rfl, hra, BitVec.setWidth_eq, BitVec.setWidth_eq]
        cases k <;> rfl
    · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra]; cases k <;> rfl

private theorem armShift816_imm_wp [Host] (k : ArmShiftK) {n : Nat} (hn' : n = 8 ∨ n = 16)
    (ra d : XReg) (cb : BitVec n) {va vb : BitVec n} {s : MachineData}
    (hcb : cb = vb) (hra : (s.regs.getXReg ra).toBitVec.setWidth n = va) :
    _root_.Program.wp (emitClean [match k with
        | .shl => if (cb.toNat % n == 0) = true then
            armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ra))
          else armIselInsI (.UBFM (zr d .W32) (zr ra .W32) (32 - cb.toNat % n) (31 - cb.toNat % n))
        | .lshr => armIselInsI (.UBFM (zr d .W32) (zr ra .W32) (cb.toNat % n) (n - 1))
        | .ashr => armIselInsI (.SBFM (zr d .W32) (zr ra .W32) (cb.toNat % n) (n - 1))])
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := Nat.le_trans hnw32 (by decide)
  have hra32 : ((s.regs.getXReg ra).toBitVec.setWidth 32).setWidth n = va := by
    rw [BitVec.setWidth_setWidth_of_le _ hnw32, hra]
  have hamtLt : cb.toNat % n < n := Nat.mod_lt _ hn0
  have hamtLt32 : cb.toNat % n < 32 := Nat.lt_of_lt_of_le hamtLt hnw32
  subst hcb; simp only [emitClean_cons, emitClean_nil]
  cases k with
  | shl =>
    by_cases hamt0 : (cb.toNat % n == 0) = true
    · simp only [hamt0, ↓reduceIte]
      have hz : cb.toNat % n = 0 := beq_iff_eq.mp hamt0
      refine armWrDst_of_eq hn64 d (armMovRegDir_wp .W32 d ra s) ?_ (fun h => absurd h hn32)
      rw [BitVec.setWidth_setWidth_of_le _ hn64, hra32]; simp [armShiftEval, hz]
    · simp only [hamt0, Bool.false_eq_true, ↓reduceIte]
      have hamtPos : 0 < cb.toNat % n := Nat.pos_of_ne_zero fun e => hamt0 (beq_iff_eq.mpr e)
      have hmod : (32 - cb.toNat % n) % 32 = 32 - cb.toNat % n :=
        Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hamtPos)
      have hwp := armShiftImmDir_wp .shl .W32 d ra (cb.toNat % n) hamtLt32 s
      simp only [RegWidth.bits, MemWidth.bits, hmod] at hwp
      refine armWrDst_of_eq hn64 d hwp ?_ (fun h => absurd h hn32)
      rw [BitVec.setWidth_setWidth_of_le _ hn64, setWidth_shl_of_le hnw32, hra32]; rfl
  | lshr =>
    refine armWrDst_of_eq hn64 d (armDirFallsTo_wp fun {_} _ _ _ _ hk => by
      simp only [t_step_simp, ubfm_lshr_subword hn' _ hra32 hamtLt, RegWidth.bits, MemWidth.bits]
      exact hk _ rfl) ?_ (fun h => absurd h hn32)
    rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw32,
      BitVec.setWidth_eq]; rfl
  | ashr =>
    refine armWrDst_of_eq hn64 d (armDirFallsTo_wp fun {_} _ _ _ _ hk => by
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits]; exact hk _ rfl) ?_
      (fun h => absurd h hn32)
    rw [BitVec.setWidth_setWidth_of_le _ hn64, sbfm_ashr_subword hn' _ hra32 hamtLt]; rfl

public theorem armShiftOp_wp [Host] (k : ArmShiftK) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armShiftOpIns k n pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n (armShiftEval k va vb) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  delta armShiftOpIns at hc
  obtain ⟨hn_b, hc⟩ := ite_not_none_eq hc
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  have h := ite_split hc; clear hc; rcases h with ⟨hn3264, hc⟩ | ⟨hn3264, hc⟩
  · have hn' : n = 32 ∨ n = 64 := by simpa only [Bool.or_eq_true, beq_iff_eq] using hn3264
    cases pa with
    | vec vr => exact vr.elim
    | imm _ =>
      have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra⟩, ha, hc⟩
      have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb⟩, hb, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact armShift3264_var_wp k hn' _ _ d ha hb hga hgb hpa hpb
    | gpr r => cases r with
      | SP => dsimp only [armArgInIns, armArgInScr, Option.map, bind, Option.bind] at hc; cases hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | gpr _ =>
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra'⟩, ha, hc⟩
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb'⟩, hb, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armShift3264_var_wp k hn' _ _ d ha hb hga hgb hpa hpb
        | imm cb =>
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armShift3264_imm_wp k hn' ra d cb hpb
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2)
  · have hn' : n = 8 ∨ n = 16 := by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn3264 ⊢
    cases pa with
    | vec vr => exact vr.elim
    | imm _ =>
      have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra⟩, ha, hc⟩
      have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb⟩, hb, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact armShift816_var_wp k hn' _ _ d ha hb hga hgb hpa hpb
    | gpr r => cases r with
      | SP => dsimp only [armArgInIns, armArgInScr, Option.map, bind, Option.bind] at hc; cases hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | gpr _ =>
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra'⟩, ha, hc⟩
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb'⟩, hb, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armShift816_var_wp k hn' _ _ d ha hb hga hgb hpa hpb
        | imm cb =>
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armShift816_imm_wp k hn' ra d cb hpb
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2)

private theorem armRorvDir_wp [Host] (w : RegWidth) (d ra rb : XReg) (s : MachineData) :
    _root_.Program.wp [ins (.RORV (zr d w) (zr ra w) (zr rb w))]
      (fun s' => s' = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth w.bits).rotateRight
        (((s.regs.getXReg rb).toBitVec.setWidth w.bits).toNat % w.bits)).setWidth 64))
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;> (
      simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]
      exact hk _ rfl)

private theorem armExtrDir_wp [Host] (w : RegWidth) (d ra : XReg) (k : Nat) (s : MachineData) :
    _root_.Program.wp [ins (.EXTR (zr d w) (zr ra w) (zr ra w) k)]
      (fun s' => s' = wr s d ((((s.regs.getXReg ra).toBitVec.setWidth
        w.bits).rotateRight k).setWidth 64))
      (fun _ _ => False) s := by
  cases w <;> exact armDirFallsTo_wp fun {_} p next jmp Q hk => by
    simp only [t_step_simp]; rw [evalEXTR_rotr]
    simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq]; exact hk _ rfl

private theorem rotateRight_sub_eq_rotateLeft {n : Nat} (hn : 0 < n) (x : BitVec n) (m : Nat) :
    x.rotateRight ((n - m % n) % n) = x.rotateLeft (m % n) := by
  have hr : m % n < n := Nat.mod_lt m hn
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and,
    Nat.mod_mod, Nat.mod_eq_of_lt hr]
  by_cases h0 : m % n = 0
  · simp only [h0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, hi, ↓reduceIte, Nat.zero_add,
      Nat.not_lt_zero]
  · have hpos : 0 < m % n := Nat.pos_of_ne_zero h0
    have hnr : n - m % n < n := Nat.sub_lt hn hpos
    have hsub : n - (n - m % n) = m % n := Nat.sub_sub_self (Nat.le_of_lt hr)
    rw [Nat.mod_eq_of_lt hnr, hsub]

private theorem neg_toNat_mod_of_dvd {n : Nat} (hn : 0 < n) (hdvd : n ∣ 2 ^ n) (y : BitVec n) :
    (-y).toNat % n = (n - y.toNat % n) % n := by
  rw [BitVec.toNat_neg, Nat.mod_mod_of_dvd _ hdvd]
  rcases hdvd with ⟨q, hq⟩
  have hlt : y.toNat < n * q := hq ▸ y.isLt
  have hqle : y.toNat / n + 1 ≤ q := Nat.div_lt_of_lt_mul hlt
  have heq : 2 ^ n - y.toNat = n * (q - (y.toNat / n + 1)) + (n - y.toNat % n) := by
    have hsum : n * (q - (y.toNat / n + 1)) + (n - y.toNat % n) + y.toNat = 2 ^ n := by
      have hdiv := Nat.div_add_mod y.toNat n
      have hmod : y.toNat % n ≤ n := Nat.le_of_lt (Nat.mod_lt _ hn)
      calc n * (q - (y.toNat / n + 1)) + (n - y.toNat % n) + y.toNat
          = n * (q - (y.toNat / n + 1)) + (n - y.toNat % n) +
              (n * (y.toNat / n) + y.toNat % n) := by rw [hdiv]
        _ = n * (q - (y.toNat / n + 1)) + n * (y.toNat / n) + (n - y.toNat % n + y.toNat % n) := by
            rw [Nat.add_assoc, Nat.add_left_comm (n - y.toNat % n), ← Nat.add_assoc]
        _ = n * (q - (y.toNat / n + 1) + (y.toNat / n + 1)) := by
            rw [Nat.sub_add_cancel hmod, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        _ = 2 ^ n := by rw [Nat.sub_add_cancel hqle, hq]
    exact (Nat.eq_sub_of_add_eq hsum).symm
  rw [heq, Nat.mul_add_mod]

private theorem armRot3264_var_wp [Host] (isLeft : Bool) {n : Nat} (hn' : n = 32 ∨ n = 64)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hc : (let w := armWidthOf n
      do let (ca, ra) ← armArgInIns .X16 pa; let (cb, rb) ← armArgInIns .X17 pb
         if isLeft then
           some (ca ++ cb ++
             [armIselInsI (.SUB_s (zr .X17 w) (xzr w) (sh rb)),
              armIselInsI (.RORV (zr d w) (zr ra w) (zr .X17 w))], maskNone)
         else some (ca ++ cb ++ [armIselInsI (.RORV (zr d w) (zr ra w) (zr rb w))], maskNone)) =
      some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n
          (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob)
      (fun _ _ => False) s := by
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hdvd : n ∣ 2 ^ n := by rcases hn' with rfl | rfl <;> decide
  have hrot_neg : va.rotateRight ((-vb).toNat % n) = va.rotateLeft (vb.toNat % n) := by
    rw [neg_toNat_mod_of_dvd hn0 hdvd vb]; exact rotateRight_sub_eq_rotateLeft hn0 va vb.toNat
  dsimp only at hc
  have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra⟩, ha, hc⟩
  have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb⟩, hb, hc⟩
  have hceq : (ca ++ cb ++ (if isLeft then
      [armIselInsI (.SUB_s (zr .X17 (armWidthOf n)) (xzr (armWidthOf n)) (sh rb)),
       armIselInsI (.RORV (zr d (armWidthOf n)) (zr ra (armWidthOf n)) (zr .X17 (armWidthOf n)))]
      else [armIselInsI (.RORV (zr d (armWidthOf n)) (zr ra (armWidthOf n))
        (zr rb (armWidthOf n)))])) = c ∧ maskNone = clob := by
    cases isLeft <;>
      (simp only [↓reduceIte, Bool.false_eq_true] at hc ⊢; exact Prod.mk.inj (Option.some.inj hc))
  rcases hceq with ⟨rfl, rfl⟩
  rw [emitClean_append]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, hneA, _, hd₂, _, hfr₂⟩
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
  · refine armWrDst_after_scratch hn64 d (armRorvDir_wp (armWidthOf n) d ra rb s₂) hd₂ hfr₂ ?_ ?_
    · rcases hn' with rfl | rfl
      · rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb,
          BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq]
      · rw [show (armWidthOf 64).bits = 64 from rfl, hra, hrb, BitVec.setWidth_eq,
          BitVec.setWidth_eq]
    · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra, hrb]
  · refine armScratch_cons x17_mem_scratch hd₂ hfr₂ (armSubNegDir_wp (armWidthOf n) .X17 rb s₂)
      fun s₃ hs₃ hd₃ hfr₃ => ?_
    refine armWrDst_after_scratch hn64 d (armRorvDir_wp (armWidthOf n) d ra .X17 s₃) hd₃ hfr₃ ?_ ?_
    · rcases hn' with rfl | rfl <;> (
        rw [hs₃]
        try rw [show (armWidthOf 32).bits = 32 from rfl]
        try rw [show (armWidthOf 64).bits = 64 from rfl]
        simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
          Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm, BitVec.setWidth_setWidth_of_le _ hn64]
        rw [hra, hrb, BitVec.setWidth_eq, BitVec.setWidth_eq, hrot_neg])
    · intro hn32; subst hn32
      rw [hs₃, show (armWidthOf 32).bits = 32 from rfl]
      simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneA.symm, BitVec.setWidth_setWidth_of_le _ hn64]
      rw [hra, hrb, BitVec.setWidth_eq, hrot_neg]

private theorem armRot3264_imm_wp [Host] (isLeft : Bool) {n : Nat} (hn' : n = 32 ∨ n = 64)
    (ra d : XReg) (cb : BitVec n) {va vb : BitVec n} {s : MachineData}
    (hcb : cb = vb) (hra : (s.regs.getXReg ra).toBitVec.setWidth n = va) :
    _root_.Program.wp (emitClean [armIselInsI (.EXTR (zr d (armWidthOf n)) (zr ra (armWidthOf n))
        (zr ra (armWidthOf n)) (if isLeft then (n - cb.toNat % n) % n else cb.toNat % n))])
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n
          (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  have hkEq : va.rotateRight (if isLeft then (n - vb.toNat % n) % n else vb.toNat % n) =
      if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n) := by
    cases isLeft
    · rfl
    · exact rotateRight_sub_eq_rotateLeft hn0 va vb.toNat
  subst hcb; simp only [emitClean_cons, emitClean_nil]
  refine armWrDst_of_eq hn64 d (armExtrDir_wp (armWidthOf n) d ra _ s) ?_ ?_
  · rcases hn' with rfl | rfl
    · rw [show (armWidthOf 32).bits = 32 from rfl, hra, BitVec.setWidth_setWidth_of_le _ hn64,
        BitVec.setWidth_eq]; exact hkEq
    · rw [show (armWidthOf 64).bits = 64 from rfl, hra, BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hkEq
  · intro hn32; subst hn32; rw [show (armWidthOf 32).bits = 32 from rfl, hra]; exact congrArg _ hkEq

private theorem armRot_dup816_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16) (ra : XReg)
    {va : BitVec n} {s s₂ : MachineData}
    (hra : (s₂.regs.getXReg ra).toBitVec.setWidth n = va)
    (hd₂ : s₂.dmem = s.dmem) (hfr₂ : armMach.Frame armCondReads s s₂ armScratch [] maskNone) :
    _root_.Program.wp (emitClean [armExt32I false n .X16 ra,
        armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
          { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL })])
      (fun s₃ => (s₃.regs.getXReg .X16).toBitVec.setWidth 32 =
          (va.setWidth 32 ||| va.setWidth 32 <<< n) ∧
        (∀ r, r ≠ .X16 → s₃.regs.getXReg r = s₂.regs.getXReg r) ∧
        s₃.dmem = s.dmem ∧ armMach.Frame armCondReads s s₃ armScratch [] maskNone)
      (fun _ _ => False) s₂ := by
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n < 64 := Nat.lt_of_le_of_lt hnw32 (by decide)
  simp only [emitClean_cons, emitClean_nil]
  refine armScratch_cons x16_mem_scratch hd₂ hfr₂ (armExt32_wp false hn0 hnw32 .X16 ra s₂ va hra)
    fun s₂' hs₂' hd₂' hfr₂' => ?_
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => s' = wr s₂' .X16 (BitVec.setWidth 64
      (va.setWidth 32 ||| va.setWidth 32 <<< n))) fun {_} _ _ _ _ hk => by
    simp only [t_step_simp, hs₂', Reg64s.getXReg_setXReg_same, RegWidth.bits, MemWidth.bits,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq,
      Bool.false_eq_true, ↓reduceIte, int64_toInt_ofNat_lt64 hn64]
    exact hk _ (by rw [hs₂']; rfl)) fun s₃ hs₃ => ?_
  rw [hs₃]
  refine ⟨by simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq],
    fun r hr => by rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ hr.symm, hs₂',
      Reg64s.getXReg_setXReg_of_ne _ _ _ _ hr.symm],
    hd₂', armFrame_scratch_trans hfr₂' (frame_wr .X16 _ x16_mem_scratch maskNone)⟩

private theorem armRot816_var_wp [Host] (isLeft : Bool) {n : Nat} (hn' : n = 8 ∨ n = 16)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {ca cb : List Instr} {ra rb : XReg} {s : MachineData}
    (ha : armArgInIns .X16 pa = some (ca, ra)) (hb : armArgInIns .X17 pb = some (cb, rb))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean (ca ++ cb ++
        [armExt32I false n .X16 ra,
         armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
           { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL })] ++
        (if isLeft then
          [armIselInsI (.SUB_s (zr .X17 .W32) (xzr .W32) (sh rb)),
           armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr .X17 .W32) (armShiftMaskConst n))]
         else [armIselInsI (.AND_i (.low (.reg .X17) .W32) (zr rb .W32) (armShiftMaskConst n))]) ++
        [armIselInsI (.LSRV (zr d .W32) (zr .X16 .W32) (zr .X17 .W32))]))
      (fun s' => GprHoldsZ (armMach.getGpr s' (.reg d)) n
          (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (.reg d :: armScratch) [] maskNone)
      (fun _ _ => False) s := by
  have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := Nat.le_trans hnw32 (by decide)
  simp only [List.append_assoc]
  rw [← List.append_assoc ca cb, emitClean_append (ca ++ cb)]
  refine armWp_append (armArgs2_wp hn64 hn64 ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, _, hneB, hd₂, _, hfr₂⟩
  rw [emitClean_append]
  refine armWp_append (armRot_dup816_wp hn' ra hra hd₂ hfr₂) ?_
  rintro s₃ ⟨h16₃, hkeep₃, hd₃, hfr₃⟩
  have hrb₃ : (s₃.regs.getXReg rb).toBitVec.setWidth n = vb := by rw [hkeep₃ rb hneB]; exact hrb
  cases isLeft <;>
    simp only [Bool.false_eq_true, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
  · refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armAndiMask32_wp hn' rb s₃)
      fun s₄ hs₄ hd₄ hfr₄ => ?_
    refine armWrDst_after_scratch hn64 d (armShiftDir_wp .lshr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
      (fun h => absurd h hn32)
    have h17 := armAndiMask32_reg_eq hn' s₃ s₄ rb vb hs₄ hrb₃
    have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 =
        (va.setWidth 32 ||| va.setWidth 32 <<< n) := by
      rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide)]; exact h16₃
    simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
    rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact rotr_subword_mask hn' va vb
  · refine armScratch_cons x17_mem_scratch hd₃ hfr₃ (armSubNegDir_wp .W32 .X17 rb s₃)
      fun s₃' hs₃' hd₃' hfr₃' => ?_
    refine armScratch_cons x17_mem_scratch hd₃' hfr₃' (armAndiMask32_wp hn' .X17 s₃')
      fun s₄ hs₄ hd₄ hfr₄ => ?_
    refine armWrDst_after_scratch hn64 d (armShiftDir_wp .lshr .W32 d .X16 .X17 s₄) hd₄ hfr₄ ?_
      (fun h => absurd h hn32)
    have h17 : (s₄.regs.getXReg .X17).toBitVec.setWidth 32 =
        (0#32 - vb.setWidth 32) &&& BitVec.ofNat 32 (n - 1) := by
      rw [hs₄]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
      have hsub : (0#32 - vb.setWidth 32).setWidth n = -vb := by
        rw [BitVec.zero_sub, setWidth_neg_of_le hnw32, BitVec.setWidth_setWidth_of_le _ hnw32,
          BitVec.setWidth_eq]
      have h17' : ((s₃'.regs.getXReg .X17).toBitVec.setWidth 32).setWidth n = -vb := by
        rw [hs₃', Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, RegWidth.bits,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_setWidth_of_le _ hnw32, setWidth_neg_of_le hnw32,
          BitVec.setWidth_setWidth_of_le _ hnw32, hrb₃]
      rw [armAndiMask32_eq hn' h17', ← armAndiMask32_eq hn' hsub]
    have h16 : (s₄.regs.getXReg .X16).toBitVec.setWidth 32 =
        (va.setWidth 32 ||| va.setWidth 32 <<< n) := by
      rw [hs₄, Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide), hs₃',
        Reg64s.getXReg_setXReg_of_ne _ _ _ _ (by decide)]; exact h16₃
    simp only [armShiftEval, RegWidth.bits, BitVec.setWidth_setWidth_of_le _ hn64, h17, h16]
    rw [← BitVec.setWidth_setWidth_of_le _ hnw32]; exact rotl_subword_mask hn' va vb

private theorem armRot816_imm_wp [Host] (isLeft : Bool) {n : Nat} (hn' : n = 8 ∨ n = 16)
    (ra d : XReg) (cb : BitVec n) {va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {s : MachineData} (hcb : cb = vb)
    (hra : (s.regs.getXReg ra).toBitVec.setWidth n = va)
    (hc : (let k := if isLeft then (n - cb.toNat % n) % n else cb.toNat % n
      if k == 0 then some ([armIselInsI (.ORR_s (zr d .W32) (xzr .W32) (sh ra))], maskNone)
      else some ([armExt32I false n .X16 ra,
        armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
          { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL }),
        armIselInsI (.UBFM (zr d .W32) (zr .X16 .W32) k (k + n - 1))], maskNone)) =
      some (c, clob)) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n
        (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  have hn32 : n ≠ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  have hn64 : n ≤ 64 := Nat.le_trans hnw32 (by decide)
  let krot := if isLeft then (n - cb.toNat % n) % n else cb.toNat % n
  have hk_eq : va.rotateRight krot =
      if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n) := by
    dsimp only [krot]; rw [hcb]; cases isLeft
    · rfl
    · exact rotateRight_sub_eq_rotateLeft hn0 va vb.toNat
  dsimp only at hc
  have h := ite_split hc; clear hc; rcases h with ⟨hk0, hc⟩ | ⟨hk0, hc⟩
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    simp only [emitClean_cons, emitClean_nil]
    have hk0' : krot = 0 := beq_iff_eq.mp hk0
    have hrot0 : va.rotateRight 0 = va := by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [hk0', hrot0] at hk_eq
    refine armWrDst_of_eq hn64 d (armMovRegDir_wp .W32 d ra s) ?_ (fun h => absurd h hn32)
    rw [BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_setWidth_of_le _ hnw32, hra, ← hk_eq]
  · rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
    have hkPos : 0 < krot := Nat.pos_of_ne_zero fun e => hk0 (beq_iff_eq.mpr e)
    have hkLt : krot < n := by dsimp only [krot]; cases isLeft <;> exact Nat.mod_lt _ hn0
    have hfr0 := Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone
    rw [show [armExt32I false n .X16 ra,
        armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
          { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL }),
        armIselInsI (.UBFM (zr d .W32) (zr .X16 .W32) krot (krot + n - 1))] =
        [armExt32I false n .X16 ra,
         armIselInsI (.ORR_s (zr .X16 .W32) (zr .X16 .W32)
           { reg := zr .X16 .W32, amount := Int64.ofNat n, shift := .LSL })] ++
        [armIselInsI (.UBFM (zr d .W32) (zr .X16 .W32) krot (krot + n - 1))] from rfl,
      emitClean_append]
    refine armWp_append (armRot_dup816_wp hn' ra hra rfl hfr0) ?_
    rintro s₃ ⟨h16₃, _, hd₃, hfr₃⟩
    simp only [emitClean_cons, emitClean_nil]
    refine armWrDst_after_scratch hn64 d (armDirFallsTo_wp fun {_} _ _ _ _ hk => by
      simp only [t_step_simp, h16₃, RegWidth.bits, MemWidth.bits]; exact hk _ rfl) hd₃ hfr₃ ?_
      (fun h => absurd h hn32)
    rw [BitVec.setWidth_setWidth_of_le _ hn64, ubfm_rot_subword hn' va hkPos hkLt, hk_eq]

public theorem armRotOp_wp [Host] (isLeft : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armRotOpIns isLeft n pa pb d = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      GprHoldsZ (armMach.getGpr s' (.reg d)) n
        (if isLeft then va.rotateLeft (vb.toNat % n) else va.rotateRight (vb.toNat % n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (.reg d :: armScratch) [] clob) (fun _ _ => False) s := by
  delta armRotOpIns at hc
  obtain ⟨hn_b, hc⟩ := ite_not_none_eq hc
  have hn : n ∈ [8, 16, 32, 64] := by simpa using hn_b
  have h := ite_split hc; clear hc; rcases h with ⟨hn3264, hc⟩ | ⟨hn3264, hc⟩
  · have hn' : n = 32 ∨ n = 64 := by simpa only [Bool.or_eq_true, beq_iff_eq] using hn3264
    cases pa with
    | vec vr => exact vr.elim
    | imm _ => exact armRot3264_var_wp isLeft hn' _ _ d hga hgb hpa hpb hc
    | gpr r => cases r with
      | SP => dsimp only [armArgInIns, armArgInScr, Option.map, bind, Option.bind] at hc; cases hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | gpr _ => exact armRot3264_var_wp isLeft hn' _ _ d hga hgb hpa hpb hc
        | imm cb =>
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armRot3264_imm_wp isLeft hn' ra d cb hpb
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2)
  · have hn' : n = 8 ∨ n = 16 := by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn3264 ⊢
    cases pa with
    | vec vr => exact vr.elim
    | imm _ =>
      have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra⟩, ha, hc⟩
      have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb⟩, hb, hc⟩
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact armRot816_var_wp isLeft hn' _ _ d ha hb hga hgb hpa hpb
    | gpr r => cases r with
      | SP => dsimp only [armArgInIns, armArgInScr, Option.map, bind, Option.bind] at hc; cases hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | gpr _ =>
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨ca, ra'⟩, ha, hc⟩
          have h := bind_some_split hc; clear hc; rcases h with ⟨⟨cb, rb'⟩, hb, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
          exact armRot816_var_wp isLeft hn' _ _ d ha hb hga hgb hpa hpb
        | imm cb =>
          exact armRot816_imm_wp isLeft hn' ra d cb hpb
            (by simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2) hc

end LeanQbe.T.Arm64
