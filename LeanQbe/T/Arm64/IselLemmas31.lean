module

public import LeanQbe.T.Arm64.IselLemmas31a

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3.1 (`armAddcOp`, `armSubbOp`, `PureIns`)

Weakest-precondition correctness for `armAddcOp` / `armSubbOp` and `PureIns` / `PureB` bounds,
re-exporting `LeanQbe.T.Arm64.IselLemmas31a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

private theorem adds_carry_iff {n : Nat} (a b : BitVec n) :
    (StatusFlags.adds (a + b) a b).c = decide (2 ^ n ≤ a.toNat + b.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hp := Nat.two_pow_pos n
  simp only [StatusFlags.adds, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_add]
  by_cases h : 2 ^ n ≤ a.toNat + b.toNat
  · have hlt : a.toNat + b.toNat - 2 ^ n < 2 ^ n :=
      Nat.sub_lt_left_of_lt_add h (Nat.add_lt_add ha hb)
    have hm : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
    simp only [h, hm, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have hlt2 : a.toNat + b.toNat - 2 ^ n < a.toNat + b.toNat := Nat.sub_lt_self hp h
    have : ((a.toNat + b.toNat - 2 ^ n : Nat) : Int) = ((a.toNat + b.toNat : Nat) : Int) := by
      simpa only [Int.natCast_add] using heq
    exact Nat.ne_of_lt hlt2 (Int.ofNat.inj this)
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]
    simp only [h, decide_false, bne_eq_false_iff_eq, Int.natCast_add]

private theorem adcs_carry_iff {n : Nat} (hn : n = 32 ∨ n = 64) (a b : BitVec n) (c : Bool) :
    (BitVec.unsigned (a + b + BitVec.ofNat n c.toNat) !=
      a.unsigned + b.unsigned + (if c = true then (1 : Int) else 0)) =
      decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
  have h1 : 1 < 2 ^ n := by rcases hn with rfl | rfl <;> decide
  have ha := a.isLt; have hb := b.isLt; have hp := Nat.two_pow_pos n
  have hc1 : c.toNat ≤ 1 := by cases c <;> decide
  have hc : c.toNat < 2 ^ n := Nat.lt_of_le_of_lt hc1 h1
  have hci : (if c = true then (1 : Int) else 0) = (c.toNat : Int) := by cases c <;> rfl
  simp only [BitVec.unsigned, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, hci]
  rw [Nat.mod_add_mod]
  by_cases h : 2 ^ n ≤ a.toNat + b.toNat + c.toNat
  · have hlt : a.toNat + b.toNat + c.toNat - 2 ^ n < 2 ^ n := by
      have hsum : a.toNat + b.toNat + c.toNat < 2 ^ n + 2 ^ n := by
        have h1' : a.toNat + b.toNat ≤ 2 ^ n - 1 + (2 ^ n - 1) :=
          Nat.add_le_add (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
        omega
      exact Nat.sub_lt_left_of_lt_add h hsum
    have hm : (a.toNat + b.toNat + c.toNat) % 2 ^ n = a.toNat + b.toNat + c.toNat - 2 ^ n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
    simp only [h, hm, decide_true, bne_iff_ne, ne_eq]
    intro heq
    have hlt2 : a.toNat + b.toNat + c.toNat - 2 ^ n < a.toNat + b.toNat + c.toNat :=
      Nat.sub_lt_self hp h
    have : ((a.toNat + b.toNat + c.toNat - 2 ^ n : Nat) : Int) =
        ((a.toNat + b.toNat + c.toNat : Nat) : Int) := by
      simpa only [Int.natCast_add] using heq
    exact Nat.ne_of_lt hlt2 (Int.ofNat.inj this)
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]
    simp only [h, decide_false, bne_eq_false_iff_eq, Int.natCast_add]

private theorem subs_borrow_iff {n : Nat} (a b : BitVec n) :
    (!(StatusFlags.subs (a - b) a b).c) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  simp only [StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · have hlt : 2 ^ n - b.toNat + a.toNat < 2 ^ n := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt hb)]
      exact Nat.sub_lt_left_of_lt_add (Nat.le_trans (Nat.le_of_lt hb) (Nat.le_add_right _ _))
        (Nat.add_comm (2 ^ n) b.toNat ▸ Nat.add_lt_add_left h (2 ^ n))
    rw [Nat.mod_eq_of_lt hlt]
    simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    intro heq
    have hnn := Int.natCast_nonneg (2 ^ n - b.toNat + a.toNat)
    rw [heq] at hnn
    exact Nat.not_le_of_lt h (Int.ofNat_le.mp (Int.le_of_sub_nonneg hnn))
  · have hle : b.toNat ≤ a.toNat := Nat.le_of_not_lt h
    have hm : 2 ^ n - b.toNat + a.toNat = 2 ^ n + (a.toNat - b.toNat) := by
      rw [← Nat.sub_add_comm (Nat.le_of_lt hb), Nat.add_sub_assoc hle]
    rw [hm, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)]
    simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq, Int.ofNat_sub hle]

private theorem sbcs_borrow_iff {n : Nat} (a b : BitVec n) (cflag : Bool) :
    (!decide ((a.unsigned : Int) ≥ b.unsigned + (if cflag = true then 0 else 1))) =
      decide (a.toNat < b.toNat + (!cflag).toNat) := by
  have hci : (if cflag = true then (0 : Int) else 1) = ((!cflag).toNat : Int) := by
    cases cflag <;> rfl
  simp only [BitVec.unsigned, hci, ge_iff_le, ← Int.natCast_add, Int.ofNat_le]
  by_cases h : a.toNat < b.toNat + (!cflag).toNat
  · rw [decide_eq_false (Nat.not_le_of_lt h), decide_eq_true h]; rfl
  · rw [decide_eq_true (Nat.le_of_not_lt h), decide_eq_false h]; rfl

private theorem flagCond_interp {n : Nat} (isSub : Bool) (a b res : BitVec n)
    (cflag : Bool) (hres : res = if isSub then a - b else a + b)
    (hcf : cflag = if isSub then decide (a.toNat < b.toNat)
                   else decide (2 ^ n ≤ a.toNat + b.toNat)) :
    (if isSub then ArmCond.cc else ArmCond.cs).interp
      (if isSub then StatusFlags.subs res a b else StatusFlags.adds res a b) = cflag := by
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres hcf ⊢
  · subst hres hcf; exact adds_carry_iff a b
  · subst hres hcf; exact subs_borrow_iff a b

private theorem ite_pos_eq {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : p) (h : (if p then a else b) = r) : a = r := by
  simp only [hp, ↓reduceIte] at h; exact h

private theorem ite_neg_eq {α : Type} {p : Prop} [Decidable p] {a b r : α}
    (hp : ¬p) (h : (if p then a else b) = r) : b = r := by
  simp only [hp, ↓reduceIte] at h; exact h

private theorem pure_ite_or {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (h : (if c then a else b) = r) : a = r ∨ b = r := by
  by_cases hc : c
  · exact Or.inl (ite_pos_eq hc h)
  · exact Or.inr (ite_neg_eq hc h)

private theorem pure_ite_peel {α : Type} {c : Prop} [Decidable c] {a b r : α} {Q : Prop}
    (hi : (if c then a else b) = r) (ha : a = r → Q) (hb : b = r → Q) : Q := by
  by_cases hc : c
  · exact ha (ite_pos_eq hc hi)
  · exact hb (ite_neg_eq hc hi)

private theorem elim_none_eq_some {α : Type} {P : Prop} {x : α}
    (h : (none : Option α) = some x) : P := by
  cases h

private theorem bind1_some {α β : Type} {x : Option α} {f : α → β} {y : β}
    (h : (x >>= fun a => some (f a)) = some y) : ∃ a, x = some a ∧ f a = y := by
  rcases Option.bind_eq_some_iff.mp h with ⟨a, ha, hs⟩
  exact ⟨a, ha, Option.some.inj hs⟩

private theorem bind2_some {α β γ : Type} {x : Option α} {y : Option β}
    {f : α → β → γ} {z : γ}
    (h : (x >>= fun a => y >>= fun b => some (f a b)) = some z) :
    ∃ a b, x = some a ∧ y = some b ∧ f a b = z := by
  rcases Option.bind_eq_some_iff.mp h with ⟨a, ha, h2⟩
  rcases Option.bind_eq_some_iff.mp h2 with ⟨b, hb, hs⟩
  exact ⟨a, b, ha, hb, Option.some.inj hs⟩


private theorem armAndi1Sub_wp [Host] (isSubb : Bool) (rc : XReg) {b : Bool} {s : MachineData}
    (hb : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat) (_hrc16 : rc ≠ .X16) :
    _root_.Program.wp
      [ins (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
       if isSubb then ins (.SUBS_s (xzr .W32) (xzr .W32) (sh .X16))
       else ins (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32) (.imm { imm := .int64 1, shift :=
           .S0 }))]
      (fun s₁ => (∀ r, r ∉ armScratch → get s₁ r = get s r) ∧ s₁.dmem = s.dmem ∧
        (if isSubb then ((!s₁.status.c) = b) else (s₁.status.c = b))) (fun _ _ => False) s := by
  refine armWp_cons (armDirFallsTo_wp (Q := fun s' =>
      s' = wr s .X16 (((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32).setWidth 64))
    fun {_} p next jmp Q hk => by
      simp only [t_step_simp, Int64.toInt_one, RegWidth.bits, MemWidth.bits]; exact hk _ rfl)
    fun s₀ hs₀ => ?_
  have hw16 : (s₀.regs.getXReg .X16).toBitVec.setWidth 32 = if b then 1#32 else 0#32 := by
    rw [hs₀]; simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    exact andi_bit0_mask hb
  have hkeep0 : ∀ r, r ∉ armScratch → get s₀ r = get s r := fun r hr => by
    rw [hs₀]; exact get_wr_of_ne s .X16 _ r (ne_of_not_mem_armScratch hr).1
  cases isSubb
  · let st0 := StatusFlags.subs (BitVec.setWidth 32 (s₀.regs.getXReg .X16).toBitVec - 1#32)
      (BitVec.setWidth 32 (s₀.regs.getXReg .X16).toBitVec) 1#32
    refine armWp_mono (armDirFallsTo_wp (d :=
        ins (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32) (.imm { imm := .int64 1, shift := .S0 })))
      (Q := fun s' => s' = { s₀ with status := st0 })
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, Int64.toInt_one, RegWidth.bits, MemWidth.bits]
        dsimp only [xzr]; exact hk _ rfl) ?_
    rintro s₁ rfl; refine ⟨hkeep0, by rw [hs₀], ?_⟩; simp only [st0, hw16]; cases b <;> decide
  · let st1 := StatusFlags.subs (0#32 - BitVec.setWidth 32 (s₀.regs.getXReg .X16).toBitVec)
      0#32 (BitVec.setWidth 32 (s₀.regs.getXReg .X16).toBitVec)
    refine armWp_mono (armDirFallsTo_wp (d := ins (.SUBS_s (xzr .W32) (xzr .W32) (sh .X16)))
      (Q := fun s' => s' = { s₀ with status := st1 })
      fun {_} p next jmp Q hk => by
        simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits]
        dsimp only [xzr]; exact hk _ rfl) ?_
    rintro s₁ rfl; refine ⟨hkeep0, by rw [hs₀], ?_⟩; simp only [st1, hw16]; cases b <;> decide

private theorem armCarryFinish_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64)
    (res : BitVec n) (cflag : Bool) (d : XReg) (cout : PDst Reg Empty ArmCond .bool)
    (flagCond : ArmCond) (s s₃ : MachineData) (post : List Directive)
    (hp : (cout = .flag flagCond ∧ post = []) ∨
      (∃ dc, dc ≠ d ∧ cout = .gpr (.reg dc) ∧ post = [armCset64 dc flagCond]))
    (hres : (s₃.regs.getXReg d).toBitVec = res.setWidth 64)
        (hflag : flagCond.interp s₃.status = cflag)
    (hdm : s₃.dmem = s.dmem) (hkeep : ∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r) :
    _root_.Program.wp post (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool], rvs = (res, cflag, ()) ∧
        TRel (armMach.PDstHoldsZ s') (as :=
            [.bits n, .bool]) ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout,
              ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts :=
            [.bits n, .bool]) ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout,
              ()) ++ armScratch)
        [] maskNZCV) (fun _ _ => False) s₃ := by
  have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
  rcases hp with ⟨rfl, rfl⟩ | ⟨dc, hdc, rfl, rfl⟩
  · exact armWp_nil ⟨⟨(res, cflag, ()), rfl, .cons ⟨hn64,
      by simpa [get_reg] using hres⟩ (.cons hflag .nil)⟩, hdm, armFrame_nzcv hkeep⟩
  · refine armWp_mono (armCset64_wp dc flagCond s₃) ?_; rintro s₄ rfl
    refine ⟨⟨(res, cflag, ()), rfl, .cons ?_ (.cons ?_ .nil)⟩, hdm, armFrame_nzcv fun r hr => ?_⟩
    · refine ⟨hn64, ?_⟩
      dsimp only [armMach, get_reg]
      rw [Reg64s.getXReg_setXReg_of_ne s₃.regs dc d _ hdc]
      exact hres
    · change AbiGprHolds
        (get (wr s₃ dc (BitVec.ofNat 64 (flagCond.interp s₃.status).toNat)) (.reg dc)) .bool cflag
      rw [AbiGprHolds, get_wr_same, hflag]
    · have hne : r ≠ .reg d ∧ r ≠ .reg dc ∧ r ∉ armScratch := by
        simpa [tupDstGprs, armScratch] using hr
      rw [get_wr_of_ne s₃ dc _ r hne.2.1]
      exact hkeep r (fun hm => by
        simp only [List.mem_cons] at hm; rcases hm with rfl | hm; exact hne.1 rfl
        exact hne.2.2 (by simpa [armScratch] using hm))

private theorem armSubbBorrowShift_wp [Host] (rc : XReg) {b : Bool} {s : MachineData}
    (hb : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 b.toNat) :
    _root_.Program.wp
      [ins (.SUBS_s (xzr .W32) (xzr .W32)
        { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })]
      (fun s₁ => (∀ r, r ∉ armScratch → get s₁ r = get s r) ∧ s₁.dmem = s.dmem ∧
        (!s₁.status.c) = b) (fun _ _ => False) s := by
  have hsh : (s.regs.getXReg rc).toBitVec.setWidth 32 <<< 31 =
      if b then 0x80000000#32 else 0#32 := by
    have hb0 := congrArg (fun z => z.getLsbD 0) hb
    simp only [BitVec.getLsbD_setWidth, show (0 : Nat) < 8 by decide, decide_true, Bool.true_and]
      at hb0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h31 : i < 31
    · cases b <;> simp only [h31, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and]
      · simp
      · rw [BitVec.getLsbD]
        simp only [BitVec.toNat_ofNat, show (0x80000000 : Nat) % 2 ^ 32 = 2 ^ 31 by decide]
        exact (Nat.testBit_two_pow_of_ne (by omega)).symm
    · have hi31 : i = 31 := by omega
      subst hi31
      simp only [Nat.lt_irrefl, decide_false, Bool.not_false, Bool.true_and, Nat.sub_self,
        show (0 : Nat) < 32 by decide, decide_true, hb0]
      cases b <;> decide
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' =>
      s' = { s with status :=
        (StatusFlags.subs (0#32 - (s.regs.getXReg rc).toBitVec.setWidth 32 <<< 31)
          0#32 ((s.regs.getXReg rc).toBitVec.setWidth 32 <<< 31)) })
    fun {_} p next jmp Q hk => by
      have hamt : Int64.toInt (Int64.ofNat 31) = 31 := by decide
      simp only [t_step_simp, Reg64s.setRegOrZr_xzr, hamt, RegWidth.bits, MemWidth.bits]
      exact hk _ rfl) ?_
  rintro s₁ rfl
  refine ⟨fun _ _ => rfl, rfl, ?_⟩
  dsimp only; rw [hsh]; cases b <;> decide

private theorem armArgInZr_wp [Host] {n : Nat} (hn' : n = 32 ∨ n = 64) {tmp : XReg}
    (htmp : XRegOrSp.reg tmp ∈ armScratch) (pa : PArg Reg Empty ArmCond (.bits n))
    {va : BitVec n} {ci : List Instr} {rz : RegOrZr (armWidthOf n)} {s : MachineData}
    (ha : armArgInZrIns tmp (armWidthOf n) pa = some (ci, rz))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hpa : armMach.PArgHolds s (.bits n) pa va) :
    _root_.Program.wp (emitClean ci) (fun s' =>
      (s'.regs.getRegOrZr rz).setWidth n = va ∧
      (rz = xzr (armWidthOf n) ∨ rz = zr tmp (armWidthOf n) ∨
        ∃ rx, rz = zr rx (armWidthOf n) ∧ XRegOrSp.reg rx ∉ armScratch) ∧
      (∀ r, r ≠ .reg tmp → get s' r = get s r) ∧
      s'.dmem = s.dmem ∧ s'.status = s.status ∧
      armMach.Frame armCondReads s s' armScratch [] maskNone) (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  delta armArgInZrIns at ha
  cases pa with
  | vec vr => exact vr.elim
  | gpr r => cases r with
    | SP => exact elim_none_eq_some ha
    | reg rx =>
      rcases Option.some.inj ha with ⟨rfl, rfl⟩
      refine armWp_nil ⟨?_, Or.inr (Or.inr ⟨rx, rfl, hga (.reg rx) (by simp)⟩),
        fun _ _ => rfl, rfl, rfl, Machine.Frame.refl _ _ _ _ _⟩
      have hrx : (s.regs.getXReg rx).toBitVec.setWidth n = va := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
      rw [getRegOrZr_zr]
      rcases hn' with rfl | rfl <;> simpa [armWidthOf, BitVec.setWidth_eq] using hrx
  | imm c =>
    have hc : c = va := hpa
    by_cases hz : (c == 0#n) = true
    · rcases Option.some.inj (ite_pos_eq hz ha) with ⟨rfl, rfl⟩
      have hv0 : va = 0#n := hc.symm.trans (beq_iff_eq.mp hz)
      refine armWp_nil ⟨?_, Or.inl rfl, fun _ _ => rfl, rfl, rfl, Machine.Frame.refl _ _ _ _ _⟩
      rw [hv0]; rcases hn' with rfl | rfl <;> simp [armWidthOf, xzr]
    · rcases Option.some.inj (ite_neg_eq hz ha) with ⟨rfl, rfl⟩
      refine armWp_mono (armMovImm_wp tmp (c.setWidth 64) s) ?_
      rintro s' rfl
      refine ⟨?_, Or.inr (Or.inl rfl), fun r hr => get_wr_of_ne s tmp _ r hr, rfl, rfl,
        frame_wr tmp _ htmp maskNone⟩
      rw [getRegOrZr_zr]
      rcases hn' with rfl | rfl <;>
        simp [armWidthOf, Reg64s.getXReg_setXReg_same,
          BitVec.setWidth_setWidth_of_le _ hn64, BitVec.setWidth_eq, hc]

private theorem armArgs2Zr_wp [Host] {n : Nat} (hn' : n = 32 ∨ n = 64)
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {va vb : BitVec n}
    {ca cb : List Instr} {ra rb : RegOrZr (armWidthOf n)} {s : MachineData}
    (ha : armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra))
    (hb : armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb))
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch) :
    _root_.Program.wp (emitClean (ca ++ cb)) (fun s₂ =>
      (s₂.regs.getRegOrZr ra).setWidth n = va ∧
      (s₂.regs.getRegOrZr rb).setWidth n = vb ∧
      s₂.dmem = s.dmem ∧ s₂.status = s.status ∧
      armMach.Frame armCondReads s s₂ armScratch [] maskNone) (fun _ _ => False) s := by
  rw [emitClean_append]
  refine armWp_append (armArgInZr_wp hn' x16_mem_scratch pa ha hga hpa) ?_
  rintro s₁ ⟨hra₁, hkind₁, hkeep₁, hd₁, hst₁, hfr₁⟩
  have hpb₁ := Machine.PArgHolds.frame hfr₁ hpb
    (fun r hr => hgb r (hr ▸ by simp [PArg.gprs])) (fun v => v.elim) (fun _ ht => nomatch ht)
  refine armWp_mono (armArgInZr_wp hn' x17_mem_scratch pb hb hgb hpb₁) ?_
  rintro s₂ ⟨hrb₂, _, hkeep₂, hd₂, hst₂, hfr₂⟩
  have hra₂ : (s₂.regs.getRegOrZr ra).setWidth n = va := by
    rcases hkind₁ with rfl | rfl | ⟨rx, rfl, hrx⟩
    · rcases hn' with rfl | rfl <;>
        simpa [armWidthOf, xzr, getRegOrZr_low_xzr] using hra₁
    · have h16 : (s₂.regs.getXReg .X16).toBitVec = (s₁.regs.getXReg .X16).toBitVec :=
        hkeep₂ (.reg .X16) (by decide)
      rw [getRegOrZr_zr, h16, ← getRegOrZr_zr]; exact hra₁
    · have hrxNe : XRegOrSp.reg rx ≠ .reg .X17 := fun h => hrx (h ▸ x17_mem_scratch)
      have hrxEq : (s₂.regs.getXReg rx).toBitVec = (s₁.regs.getXReg rx).toBitVec :=
        hkeep₂ (.reg rx) hrxNe
      rw [getRegOrZr_zr, hrxEq, ← getRegOrZr_zr]; exact hra₁
  exact ⟨hra₂, hrb₂, hd₂.trans hd₁, hst₂.trans hst₁, armFrame_scratch_trans hfr₁ hfr₂⟩

private theorem armCarry_runCarryZr_wp [Host] (isSub : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {vcin : Bool} {s : MachineData}
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hn' : n = 32 ∨ n = 64) {pre ca cb : List Instr} {ra rb : RegOrZr (armWidthOf n)}
    (ha : armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra))
    (hb : armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb))
    (hpre : _root_.Program.wp (emitClean pre)
      (fun sx => (∀ r, r ∉ armScratch → get sx r = get s r) ∧ sx.dmem = s.dmem ∧
        (if isSub then (!sx.status.c) = vcin else sx.status.c = vcin))
      (fun _ _ => False) s) :
    _root_.Program.wp (emitClean (pre ++ ca ++ cb ++ [armIselInsI (if isSub
        then .SBCS (zr d (armWidthOf n)) ra rb
        else .ADCS (zr d (armWidthOf n)) ra rb)]))
      (fun s₃ => (s₃.regs.getXReg d).toBitVec =
          BitVec.setWidth 64 (if isSub then va - vb - BitVec.ofNat n vcin.toNat
           else va + vb + BitVec.ofNat n vcin.toNat) ∧
        (if isSub then ArmCond.cc else ArmCond.cs).interp s₃.status =
          (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
           else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) ∧
        s₃.dmem = s.dmem ∧
        (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s := by
  let flagCond : ArmCond := if isSub then .cc else .cs
  let res : BitVec n :=
    if isSub then va - vb - BitVec.ofNat n vcin.toNat
    else va + vb + BitVec.ofNat n vcin.toNat
  let cflag : Bool :=
    if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
    else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)
  change _root_.Program.wp _ (fun s₃ => (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
    flagCond.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
    (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) _ s
  have hp_eq : pre ++ ca ++ cb ++ [armIselInsI (if isSub
        then .SBCS (zr d (armWidthOf n)) ra rb
        else .ADCS (zr d (armWidthOf n)) ra rb)] =
      pre ++ ((ca ++ cb) ++ [armIselInsI (if isSub
        then .SBCS (zr d (armWidthOf n)) ra rb
        else .ADCS (zr d (armWidthOf n)) ra rb)]) := by
    simp [List.append_assoc]
  rw [hp_eq, emitClean_append]
  refine armWp_append hpre ?_; rintro sx ⟨hkeepx, hdmx, hcx⟩
  have hfrx : armMach.Frame armCondReads s sx armScratch [] maskNZCV := armFrame_nzcv hkeepx
  have hpax := Machine.PArgHolds.frame hfrx hpa
    (fun r hr => hga r (hr ▸ by simp [PArg.gprs])) (fun v => v.elim) (fun _ ht => nomatch ht)
  have hpbx := Machine.PArgHolds.frame hfrx hpb
    (fun r hr => hgb r (hr ▸ by simp [PArg.gprs])) (fun v => v.elim) (fun _ ht => nomatch ht)
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgs2Zr_wp hn' ha hb hpax hpbx hga hgb) ?_
  rintro s₂ ⟨hra, hrb, hd₂, hst₂, hfr₂⟩
  have hcs₂ : s₂.status.c = if isSub then !vcin else vcin := by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcx ⊢
    · rw [hst₂]; exact hcx
    · rw [hst₂, ← hcx, Bool.not_not]
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => ∃ st,
      s' = { wr s₂ d (BitVec.setWidth 64 res) with status := st } ∧
        flagCond.interp st = cflag)
    fun {_} p next jmp Q' hk => by
      cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcs₂ ⊢
      all_goals rcases hn' with rfl | rfl <;> (
        have hra := (BitVec.setWidth_eq (s₂.regs.getRegOrZr ra)).symm.trans hra
        have hrb := (BitVec.setWidth_eq (s₂.regs.getRegOrZr rb)).symm.trans hrb
        simp only [t_step_simp, hra, hrb, hcs₂]
        cases vcin <;> first
          | exact hk _ ⟨_, rfl, adcs_carry_iff (by decide) va vb _⟩
          | exact hk _ ⟨_, rfl, sbcs_borrow_iff va vb _⟩)) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
  refine ⟨by simp, hflag₃, hd₂.trans hdmx, fun r hr => ?_⟩
  have hne : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  exact (get_wr_of_ne s₂ d _ r hne.1).trans ((hfr₂.1 r hne.2).trans (hkeepx r hne.2))

private theorem armCarry_addsSubsZr_step_wp [Host] (isSub : Bool) {n : Nat} (hn' : n = 32 ∨ n = 64)
    (d : XReg) (ra rb : RegOrZr (armWidthOf n)) (va vb res : BitVec n) (cflag : Bool)
    (s₂ : MachineData) (hra : (s₂.regs.getRegOrZr ra).setWidth n = va)
    (hrb : (s₂.regs.getRegOrZr rb).setWidth n = vb)
    (hres : res = if isSub then va - vb else va + vb)
    (hcf : cflag = if isSub then decide (va.toNat < vb.toNat)
                   else decide (2 ^ n ≤ va.toNat + vb.toNat)) :
    _root_.Program.wp [Kraken.Directive.instr (armIselInsI (if isSub
        then .SUBS_s (zr d (armWidthOf n)) ra { reg := rb, amount := 0, shift := .LSL }
        else .ADDS_s (zr d (armWidthOf n)) ra { reg := rb, amount := 0, shift := .LSL }))]
      (fun s' => ∃ st, s' = { wr s₂ d (BitVec.setWidth 64 res) with status := st } ∧
        (if isSub then ArmCond.cc else ArmCond.cs).interp st = cflag)
      (fun _ _ => False) s₂ :=
  armDirFallsTo_wp fun {_} _ _ _ _ hk => by
    cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres hcf ⊢
    all_goals rcases hn' with rfl | rfl <;> (
      have hra := (BitVec.setWidth_eq (s₂.regs.getRegOrZr ra)).symm.trans hra
      have hrb := (BitVec.setWidth_eq (s₂.regs.getRegOrZr rb)).symm.trans hrb
      simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
        hra, hrb, ← hres]
      exact hk _ ⟨_, rfl, flagCond_interp _ va vb res cflag hres hcf⟩)

private theorem armCarry_runNoCinZr_wp [Host] (isSub : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (d : XReg)
    {va vb : BitVec n} {vcin : Bool} {s : MachineData}
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hn' : n = 32 ∨ n = 64) {ca cb : List Instr} {ra rb : RegOrZr (armWidthOf n)}
    (hvF : vcin = false)
    (ha : armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra))
    (hb : armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb)) :
    _root_.Program.wp (emitClean (ca ++ cb ++ [armIselInsI (if isSub
        then .SUBS_s (zr d (armWidthOf n)) ra { reg := rb, amount := 0, shift := .LSL }
        else .ADDS_s (zr d (armWidthOf n)) ra { reg := rb, amount := 0, shift := .LSL })]))
      (fun s₃ => (s₃.regs.getXReg d).toBitVec =
          BitVec.setWidth 64 (if isSub then va - vb - BitVec.ofNat n vcin.toNat
           else va + vb + BitVec.ofNat n vcin.toNat) ∧
        (if isSub then ArmCond.cc else ArmCond.cs).interp s₃.status =
          (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
           else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) ∧
        s₃.dmem = s.dmem ∧
        (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s := by
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgs2Zr_wp hn' ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, hd₂, _, hfr₂⟩
  have hres0 : (if isSub then va - vb - BitVec.ofNat n vcin.toNat
      else va + vb + BitVec.ofNat n vcin.toNat) = if isSub then va - vb else va + vb := by
    cases isSub <;> simp [hvF]
  have hcf0 : (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
      else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) =
      if isSub then decide (va.toNat < vb.toNat) else decide (2 ^ n ≤ va.toNat + vb.toNat) := by
    cases isSub <;> simp [hvF]
  refine armWp_mono (armCarry_addsSubsZr_step_wp isSub hn' d ra rb va vb _ _ s₂ hra hrb hres0 hcf0)
    fun _ ⟨st, hs', hflag₃⟩ => ?_
  subst hs'
  refine ⟨by simp, hflag₃, hd₂, fun r hr => ?_⟩
  exact (get_wr_of_ne s₂ d _ r fun e => hr (e ▸ List.mem_cons_self)).trans
    (hfr₂.1 r fun hm => hr (List.mem_cons_of_mem _ hm))

private theorem armCarry_runImm12_wp [Host] (isSub : Bool) {n : Nat} (d : XReg)
    {va vb : BitVec n} {vcin : Bool} {s : MachineData}
    (hn' : n = 32 ∨ n = 64) (rx : XReg) (vr c12 : BitVec n) (ei : ExtOrImmReg)
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hei : armImm12? c12 = some ei)
    (hresEq : (if isSub then va - vb - BitVec.ofNat n vcin.toNat
               else va + vb + BitVec.ofNat n vcin.toNat) =
      (if isSub then vr - c12 else vr + c12))
    (hcfEq : (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
              else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) =
      (if isSub then decide (vr.toNat < c12.toNat)
       else decide (2 ^ n ≤ vr.toNat + c12.toNat))) :
    _root_.Program.wp (emitClean [armIselInsI (if isSub
        then .SUBS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei
        else .ADDS_e (zr d (armWidthOf n)) (.low (.reg rx) (armWidthOf n)) ei)])
      (fun s₃ => (s₃.regs.getXReg d).toBitVec =
          BitVec.setWidth 64 (if isSub then va - vb - BitVec.ofNat n vcin.toNat
           else va + vb + BitVec.ofNat n vcin.toNat) ∧
        (if isSub then ArmCond.cc else ArmCond.cs).interp s₃.status =
          (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
           else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) ∧
        s₃.dmem = s.dmem ∧
        (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s := by
  let flagCond : ArmCond := if isSub then .cc else .cs
  let res : BitVec n :=
    if isSub then va - vb - BitVec.ofNat n vcin.toNat
    else va + vb + BitVec.ofNat n vcin.toNat
  let cflag : Bool :=
    if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
    else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)
  change res = _ at hresEq
  change cflag = _ at hcfEq
  change _root_.Program.wp _ (fun s₃ => (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
    flagCond.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
    (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) _ s
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => ∃ st,
      s' = { wr s d (BitVec.setWidth 64 res) with status := st } ∧
        flagCond.interp st = cflag)
    fun {_} p next jmp Q' hk => by
      have himm := armImm12_some hn64 hei (armWidthOf n) p s.regs
      dsimp only [ExtOrImmReg.interp] at himm
      cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hresEq hcfEq ⊢
      all_goals rcases hn' with rfl | rfl <;> (
        try (rw [show armWidthOf 32 = .W32 from rfl] at himm ⊢)
        try (rw [show armWidthOf 64 = .W64 from rfl] at himm ⊢; rw [BitVec.setWidth_eq] at hrx)
        simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at himm ⊢
        rw [himm, hrx, ← hresEq]
        exact hk _ ⟨_, rfl, flagCond_interp _ vr c12 res cflag hresEq hcfEq⟩)) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
  refine ⟨by simp, hflag₃, rfl, fun r hr => ?_⟩
  exact get_wr_of_ne s d _ r fun e => hr (e ▸ List.mem_cons_self)

private theorem getRegOrZr_zr_eq3264 {n : Nat} (hn : n = 32 ∨ n = 64) (regs : Reg64s) (rx : XReg) :
    (regs.getRegOrZr (zr rx (armWidthOf n))).setWidth n =
      (regs.getXReg rx).toBitVec.setWidth n := by
  rcases hn with rfl | rfl <;> (rw [getRegOrZr_zr]; exact BitVec.setWidth_eq _)

private theorem armCarry_runGprCinZero_wp [Host] (isSub : Bool) {n : Nat} (d : XReg)
    {va vb : BitVec n} {vcin : Bool} {s : MachineData}
    (hn' : n = 32 ∨ n = 64) (rx rc : XReg) (vr : BitVec n)
    (hrxS : XRegOrSp.reg rx ∉ armScratch)
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vcin.toNat)
    (hresEq : (if isSub then va - vb - BitVec.ofNat n vcin.toNat
               else va + vb + BitVec.ofNat n vcin.toNat) =
      (if isSub then vr - BitVec.ofNat n vcin.toNat else vr + BitVec.ofNat n vcin.toNat))
    (hcfEq : (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
              else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) =
      (if isSub then decide (vr.toNat < vcin.toNat)
       else decide (2 ^ n ≤ vr.toNat + vcin.toNat))) :
    _root_.Program.wp (emitClean
        [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
         armIselInsI (if isSub
           then .SUBS_s (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (sh .X16)
           else .ADDS_s (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (sh .X16))])
      (fun s₃ => (s₃.regs.getXReg d).toBitVec =
          BitVec.setWidth 64 (if isSub then va - vb - BitVec.ofNat n vcin.toNat
           else va + vb + BitVec.ofNat n vcin.toNat) ∧
        (if isSub then ArmCond.cc else ArmCond.cs).interp s₃.status =
          (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
           else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) ∧
        s₃.dmem = s.dmem ∧
        (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s := by
  let flagCond : ArmCond := if isSub then .cc else .cs
  let res : BitVec n :=
    if isSub then va - vb - BitVec.ofNat n vcin.toNat
    else va + vb + BitVec.ofNat n vcin.toNat
  let cflag : Bool :=
    if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
    else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)
  change res = _ at hresEq
  change cflag = _ at hcfEq
  change _root_.Program.wp _ (fun s₃ => (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
    flagCond.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
    (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) _ s
  have hn64 : n ≤ 64 := by rcases hn' with rfl | rfl <;> decide
  rw [emitClean_cons, emitClean_cons, emitClean_nil]
  refine armWp_cons (armDirFallsTo_wp (Q := fun s' =>
      s' = wr s .X16 (((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32).setWidth 64))
    fun {_} p next jmp Q' hk => by
      simp only [t_step_simp, Int64.toInt_one, RegWidth.bits, MemWidth.bits]; exact hk _ rfl) ?_
  rintro s₀ rfl
  have hrx0 : ((wr s .X16 (((s.regs.getXReg rc).toBitVec.setWidth 32 &&&
      1#32).setWidth 64)).regs.getXReg
      rx).toBitVec.setWidth n = vr := by
    rw [Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hrxS).1.symm]; exact hrx
  have h16n : ((wr s .X16 (((s.regs.getXReg rc).toBitVec.setWidth 32 &&&
      1#32).setWidth 64)).regs.getXReg
      .X16).toBitVec.setWidth n = BitVec.ofNat n vcin.toNat := by
    simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec,
      BitVec.setWidth_setWidth_of_le _ hn64]
    rw [andi_bit0_mask hrc]
    rcases hn' with rfl | rfl <;> cases vcin <;> decide
  let v16 : BitVec 64 := ((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32).setWidth 64
  have hvcNat : (BitVec.ofNat n vcin.toNat).toNat = vcin.toNat := by
    rcases hn' with rfl | rfl <;> cases vcin <;> decide
  refine armWp_mono (armCarry_addsSubsZr_step_wp isSub hn' d (zr rx (armWidthOf n))
      (zr .X16 (armWidthOf n)) vr (BitVec.ofNat n vcin.toNat) res cflag (wr s .X16 v16)
      ((getRegOrZr_zr_eq3264 hn' _ rx).trans hrx0) ((getRegOrZr_zr_eq3264 hn' _ .X16).trans h16n)
      hresEq (by rwa [hvcNat])) fun _ ⟨st, hs', hflag₃⟩ => ?_
  subst hs'
  refine ⟨by simp, hflag₃, rfl, fun r hr => ?_⟩
  have hne : r ≠ XRegOrSp.reg d ∧ r ≠ XRegOrSp.reg .X16 :=
    ⟨fun e => hr (e ▸ List.mem_cons_self),
     (ne_of_not_mem_armScratch fun hm => hr (List.mem_cons_of_mem _ hm)).1⟩
  change get (wr (wr s .X16 _) d _) r = get s r
  rw [get_wr_of_ne _ d _ r hne.1, get_wr_of_ne _ .X16 _ r hne.2]

private theorem armCarry_preTrue_wp [Host] (isSub : Bool) (s : MachineData) :
    _root_.Program.wp (emitClean [armIselInsI (if isSub
        then .ADDS_s (xzr .W32) (xzr .W32) { reg := xzr .W32, amount := 0, shift := .LSL }
        else .SUBS_s (xzr .W32) (xzr .W32) { reg := xzr .W32, amount := 0, shift := .LSL })])
      (fun sx => (∀ r, r ∉ armScratch → get sx r = get s r) ∧ sx.dmem = s.dmem ∧
        (if isSub then (!sx.status.c) = true else sx.status.c = true)) (fun _ _ => False) s := by
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
  · exact armWp_mono (armDirFallsTo_wp
      (d := ins (.SUBS_s (xzr .W32) (xzr .W32) { reg := xzr .W32, amount := 0, shift := .LSL }))
      (Q := fun s' => s' = { s with status := StatusFlags.subs 0#32 0#32 0#32 })
      fun {_} p next jmp Q' hk => by
        simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero, BitVec.sub_zero]; dsimp only [xzr]; exact hk _ rfl)
      fun sx hsx => by subst hsx; exact ⟨fun _ _ => rfl, rfl, rfl⟩
  · exact armWp_mono (armDirFallsTo_wp
      (d := ins (.ADDS_s (xzr .W32) (xzr .W32) { reg := xzr .W32, amount := 0, shift := .LSL }))
      (Q := fun s' => s' = { s with status := StatusFlags.adds 0#32 0#32 0#32 })
      fun {_} p next jmp Q' hk => by
        simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero, BitVec.add_zero]; dsimp only [xzr]; exact hk _ rfl)
      fun sx hsx => by subst hsx; exact ⟨fun _ _ => rfl, rfl, rfl⟩

private theorem armCarry_body_wp [Host] {n : Nat} (d : XReg)
    (cout : PDst Reg Empty ArmCond .bool) (flagCond : ArmCond) (res : BitVec n) (cflag : Bool)
    {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hn' : n = 32 ∨ n = 64) (post m : List Instr)
    (hpostClean : (cout = .flag flagCond ∧ (emitClean post : List Directive) = []) ∨
      (∃ dc, dc ≠ d ∧ cout = .gpr (.reg dc) ∧ emitClean post = [armCset64 dc flagCond]))
    (hcm : c = m ++ post ∧ clob = maskNZCV)
    (Q : MachineData → Prop)
    (hQ : Q = (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (res, cflag, ()) ∧
        TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
        [] maskNZCV))
    (hmain : _root_.Program.wp (emitClean m) (fun s₃ =>
      (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
      flagCond.interp s₃.status = cflag ∧
      s₃.dmem = s.dmem ∧
      (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s) :
    _root_.Program.wp (emitClean c) Q (fun _ _ => False) s := by
  rcases hcm with ⟨rfl, rfl⟩; subst hQ
  rw [emitClean_append]
  refine armWp_append hmain ?_
  rintro s₃ ⟨hd₃, hf₃, hdm₃, hk₃⟩
  exact armCarryFinish_wp hn' res cflag d cout flagCond s s₃ (emitClean post) hpostClean
    hd₃ hf₃ hdm₃ hk₃

private theorem armCarryPost_unpack' (isSub : Bool) (d : XReg)
    (cout : PDst Reg Empty ArmCond .bool) (post : List Instr)
    (hp : (if isSub then
        match cout with
        | .flag .cc => some []
        | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cc]
        | _ => none
      else
        match cout with
        | .flag .cs => some []
        | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc .cs]
        | _ => none) = some post) :
    ((cout = .flag (if isSub then .cc else .cs) ∧ (emitClean post : List Directive) = []) ∨
      (∃ dc, dc ≠ d ∧ cout = .gpr (.reg dc) ∧
        emitClean post = [armCset64 dc (if isSub then .cc else .cs)])) ∧
    PureIns 1 post := by
  have hreg : ∀ fc (dc : XReg),
      (if dc == d then none else some [armCset64I dc fc]) = some post →
      (∃ dc', dc' ≠ d ∧ (PDst.gpr (XRegOrSp.reg dc) : PDst Reg Empty ArmCond .bool) =
        .gpr (.reg dc') ∧ emitClean post = [armCset64 dc' fc]) ∧ PureIns 1 post := fun fc dc h => by
    by_cases heq : (dc == d) = true
    · exact elim_none_eq_some (ite_pos_eq heq h)
    · cases Option.some.inj (ite_neg_eq heq h)
      exact ⟨⟨dc, fun e => by subst e; exact heq (by cases dc <;> rfl), rfl, rfl⟩,
        PureIns.single rfl⟩
  cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
  · cases cout with
    | vec vr => exact vr.elim
    | flag cf =>
      cases cf <;> first | (cases Option.some.inj hp; exact ⟨.inl ⟨rfl, rfl⟩, .nil⟩) | cases hp
    | gpr r => cases r with | SP => cases hp | reg dc =>
      obtain ⟨h1, h2⟩ := hreg .cs dc hp; exact ⟨Or.inr h1, h2⟩
  · cases cout with
    | vec vr => exact vr.elim
    | flag cf =>
      cases cf <;> first | (cases Option.some.inj hp; exact ⟨.inl ⟨rfl, rfl⟩, .nil⟩) | cases hp
    | gpr r => cases r with | SP => cases hp | reg dc =>
      obtain ⟨h1, h2⟩ := hreg .cc dc hp; exact ⟨Or.inr h1, h2⟩

private theorem width3264_of_not_bad {n : Nat} {vh : VariantHint}
    (hok : ¬((!(n == 32 || n == 64) || vh != .default) = true)) : n = 32 ∨ n = 64 := by
  by_cases h32 : n = 32
  · exact Or.inl h32
  · by_cases h64 : n = 64
    · exact Or.inr h64
    · exfalso; apply hok; simp [h32, h64]

private theorem armAddcOpIns_cases {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {cin : PArg Reg Empty ArmCond .bool}
    {d : XReg} {cout : PDst Reg Empty ArmCond .bool} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask}
    (hc : armAddcOpIns n pa pb cin d cout vh = some (c, clob))
    {Goal : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → FlagMask → Prop}
    {MG : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → Prop}
    (hWrap : ∀ p m, n = 32 ∨ n = 64 →
      ((cout = .flag .cs ∧ (emitClean p : List Directive) = []) ∨
        (∃ dc, dc ≠ d ∧ cout = .gpr (.reg dc) ∧ emitClean p = [armCset64 dc .cs])) →
      PureIns 1 p → MG pa pb cin m → Goal pa pb cin (m ++ p) maskNZCV)
    (hFlag : ∀ ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.flag .cs) (ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)]))
    (hImm12L : ∀ ra cb ei, n = 32 ∨ n = 64 → armImm12? cb = some ei →
      MG (.gpr (.reg ra)) (.imm cb) (.imm false)
        [armIselInsI (.ADDS_e (zr d (armWidthOf n)) (.low (.reg ra) (armWidthOf n)) ei)])
    (hImm12R : ∀ ca rb ei, n = 32 ∨ n = 64 → armImm12? ca = some ei →
      MG (.imm ca) (.gpr (.reg rb)) (.imm false)
        [armIselInsI (.ADDS_e (zr d (armWidthOf n)) (.low (.reg rb) (armWidthOf n)) ei)])
    (hNoCin : ∀ ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.imm false) (ca ++ cb ++ [armIselInsI (.ADDS_s (zr d (armWidthOf n)) ra
        { reg := rb, amount := 0, shift := .LSL })]))
    (hImm1L : ∀ ra, n = 32 ∨ n = 64 →
      MG (.gpr (.reg ra)) (.imm 0#n) (.imm true)
        [armIselInsI (.ADDS_e (zr d (armWidthOf n)) (.low (.reg ra) (armWidthOf n))
          (.imm { imm := .int64 1, shift := .S0 }))])
    (hImm1R : ∀ rb, n = 32 ∨ n = 64 →
      MG (.imm 0#n) (.gpr (.reg rb)) (.imm true)
        [armIselInsI (.ADDS_e (zr d (armWidthOf n)) (.low (.reg rb) (armWidthOf n))
          (.imm { imm := .int64 1, shift := .S0 }))])
    (hPreTrue : ∀ ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.imm true) ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
          { reg := xzr .W32, amount := 0, shift := .LSL })] ++
        ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)]))
    (hGpr0L : ∀ ra rc, n = 32 ∨ n = 64 →
      MG (.gpr (.reg ra)) (.imm 0#n) (.gpr (.reg rc))
        [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
         armIselInsI (.ADDS_s (zr d (armWidthOf n)) (zr ra (armWidthOf n)) (sh .X16))])
    (hGpr0R : ∀ rb rc, n = 32 ∨ n = 64 →
      MG (.imm 0#n) (.gpr (.reg rb)) (.gpr (.reg rc))
        [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
         armIselInsI (.ADDS_s (zr d (armWidthOf n)) (zr rb (armWidthOf n)) (sh .X16))])
    (hGpr : ∀ rc ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.gpr (.reg rc))
        ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
          armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
            (.imm { imm := .int64 1, shift := .S0 }))] ++
        ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) :
    Goal pa pb cin c clob := by
  delta armAddcOpIns at hc
  by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
  · exact elim_none_eq_some (ite_pos_eq hok hc)
  replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
  have hn' := width3264_of_not_bad hok
  rcases bind2_some hc with ⟨p, m, hp, hm, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  obtain ⟨hpostClean, hpPure⟩ := armCarryPost_unpack' false d cout p hp
  refine hWrap p m hn' hpostClean hpPure ?_
  clear hWrap hp hpostClean hpPure hok
  cases cin with
  | vec vr => exact vr.elim
  | flag cf =>
    clear hImm12L hImm12R hNoCin hImm1L hImm1R hPreTrue hGpr0L hGpr0R hGpr
    cases cf <;> try exact elim_none_eq_some hm
    rcases bind2_some hm with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
    exact hFlag ca ra cb rb hn' ha hb
  | imm bv =>
    clear hFlag hGpr0L hGpr0R hGpr
    cases bv
    · clear hImm1L hImm1R hPreTrue
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some (ca ++ cb ++ [armIselInsI (.ADDS_s (zr d (armWidthOf n)) ra
            { reg := rb, amount := 0, shift := .LSL })])) = some m →
          MG pa pb (.imm false) m := fun hdo => by
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact hNoCin ca ra cb rb hn' ha hb
      cases pa with
      | vec vr => exact vr.elim
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact runFb hm
          | imm cb =>
            change (match armImm12? cb with | some _ => _ | none => _) = some m at hm
            cases hei : armImm12? cb with
            | some ei =>
              rw [hei] at hm; rcases Option.some.inj hm with rfl; exact hImm12L ra cb ei hn' hei
            | none =>
              rw [hei] at hm; rcases bind1_some hm with ⟨⟨cb', rb⟩, hb, rfl⟩
              exact hNoCin [] (zr ra (armWidthOf n)) cb' rb hn' rfl hb
      | imm ca => cases pb with
        | vec vr => exact vr.elim | imm _ => exact runFb hm
        | gpr r2 => cases r2 with
          | SP => exact runFb hm
          | reg rb =>
            change (match armImm12? ca with | some _ => _ | none => _) = some m at hm
            cases hei : armImm12? ca with
            | some ei =>
              rw [hei] at hm; rcases Option.some.inj hm with rfl; exact hImm12R ca rb ei hn' hei
            | none =>
              rw [hei] at hm; rcases bind1_some hm with ⟨⟨ca', ra⟩, ha, rfl⟩
              simpa only [List.append_nil] using hNoCin ca' ra [] (zr rb (armWidthOf n)) hn' ha rfl
    · clear hImm12L hImm12R hNoCin
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                  { reg := xzr .W32, amount := 0, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m →
          MG pa pb (.imm true) m := fun hdo => by
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact hPreTrue ca ra cb rb hn' ha hb
      cases pa with
      | vec vr => exact vr.elim
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact runFb hm
          | imm cb =>
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              obtain rfl : cb = 0#n := beq_iff_eq.mp hz; exact hImm1L ra hn'
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa only [List.append_nil] using hPreTrue [] (zr ra _) cb' rb hn' rfl hb
      | imm ca => cases pb with
        | vec vr => exact vr.elim | imm _ => exact runFb hm
        | gpr r2 => cases r2 with
          | SP => exact runFb hm
          | reg rb =>
            by_cases hz : (ca == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              obtain rfl : ca = 0#n := beq_iff_eq.mp hz; exact hImm1R rb hn'
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨ca', ra⟩, ha, rfl⟩
              simpa only [List.append_nil] using hPreTrue ca' ra [] (zr rb _) hn' ha rfl
  | gpr r =>
    clear hFlag hImm12L hImm12R hNoCin hImm1L hImm1R hPreTrue
    cases r with
    | SP => exact elim_none_eq_some hm
    | reg rc =>
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                 armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
                   (.imm { imm := .int64 1, shift := .S0 }))] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m →
          MG pa pb (.gpr (.reg rc)) m := fun hdo => by
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact hGpr rc ca ra cb rb hn' ha hb
      cases pa with
      | vec vr => exact vr.elim
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact runFb hm
          | imm cb =>
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              obtain rfl : cb = 0#n := beq_iff_eq.mp hz; exact hGpr0L ra rc hn'
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa only [List.append_nil] using hGpr rc [] (zr ra (armWidthOf n)) cb' rb hn' rfl hb
      | imm ca => cases pb with
        | vec vr => exact vr.elim | imm _ => exact runFb hm
        | gpr r2 => cases r2 with
          | SP => exact runFb hm
          | reg rb =>
            by_cases hz : (ca == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              obtain rfl : ca = 0#n := beq_iff_eq.mp hz; exact hGpr0R rb rc hn'
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨ca', ra⟩, ha, rfl⟩
              simpa only [List.append_nil] using hGpr rc ca' ra [] (zr rb (armWidthOf n)) hn' ha rfl

private theorem armSubbOpIns_cases {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {bin : PArg Reg Empty ArmCond .bool}
    {d : XReg} {bout : PDst Reg Empty ArmCond .bool} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask}
    (hc : armSubbOpIns n pa pb bin d bout vh = some (c, clob))
    {Goal : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → FlagMask → Prop}
    {MG : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → Prop}
    (hWrap : ∀ p m, n = 32 ∨ n = 64 →
      ((bout = .flag .cc ∧ (emitClean p : List Directive) = []) ∨
        (∃ dc, dc ≠ d ∧ bout = .gpr (.reg dc) ∧ emitClean p = [armCset64 dc .cc])) →
      PureIns 1 p → MG pa pb bin m → Goal pa pb bin (m ++ p) maskNZCV)
    (hFlag : ∀ ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.flag .cc) (ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)]))
    (hImm12 : ∀ ra cb ei, n = 32 ∨ n = 64 → armImm12? cb = some ei →
      MG (.gpr (.reg ra)) (.imm cb) (.imm false)
        [armIselInsI (.SUBS_e (zr d (armWidthOf n)) (.low (.reg ra) (armWidthOf n)) ei)])
    (hNoCin : ∀ ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.imm false) (ca ++ cb ++ [armIselInsI (.SUBS_s (zr d (armWidthOf n)) ra
        { reg := rb, amount := 0, shift := .LSL })]))
    (hImm1 : ∀ ra, n = 32 ∨ n = 64 →
      MG (.gpr (.reg ra)) (.imm 0#n) (.imm true)
        [armIselInsI (.SUBS_e (zr d (armWidthOf n)) (.low (.reg ra) (armWidthOf n))
          (.imm { imm := .int64 1, shift := .S0 }))])
    (hPreTrue : ∀ ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.imm true) ([armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
          { reg := xzr .W32, amount := 0, shift := .LSL })] ++
        ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)]))
    (hGpr0 : ∀ ra rc, n = 32 ∨ n = 64 →
      MG (.gpr (.reg ra)) (.imm 0#n) (.gpr (.reg rc))
        [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
         armIselInsI (.SUBS_s (zr d (armWidthOf n)) (zr ra (armWidthOf n)) (sh .X16))])
    (hGpr : ∀ rc ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb (.gpr (.reg rc)) ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
          { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })] ++
        ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) :
    Goal pa pb bin c clob := by
  delta armSubbOpIns at hc
  by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
  · exact elim_none_eq_some (ite_pos_eq hok hc)
  replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
  have hn' := width3264_of_not_bad hok
  rcases bind2_some hc with ⟨p, m, hp, hm, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  obtain ⟨hpostClean, hpPure⟩ := armCarryPost_unpack' true d bout p hp
  refine hWrap p m hn' hpostClean hpPure ?_
  clear hWrap hp hpostClean hpPure hok
  cases bin with
  | vec vr => exact vr.elim
  | flag cf =>
    clear hImm12 hNoCin hImm1 hPreTrue hGpr0 hGpr
    cases cf <;> try exact elim_none_eq_some hm
    rcases bind2_some hm with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
    exact hFlag ca ra cb rb hn' ha hb
  | imm bv =>
    clear hFlag hGpr0 hGpr
    cases bv
    · clear hImm1 hPreTrue
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some (ca ++ cb ++ [armIselInsI (.SUBS_s (zr d (armWidthOf n)) ra
            { reg := rb, amount := 0, shift := .LSL })])) = some m →
          MG pa pb (.imm false) m := fun hdo => by
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact hNoCin ca ra cb rb hn' ha hb
      cases pa with
      | vec vr => exact vr.elim | imm _ => exact runFb hm
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact runFb hm
          | imm cb =>
            change (match armImm12? cb with | some _ => _ | none => _) = some m at hm
            cases hei : armImm12? cb with
            | some ei =>
              rw [hei] at hm; rcases Option.some.inj hm with rfl; exact hImm12 ra cb ei hn' hei
            | none =>
              rw [hei] at hm; rcases bind1_some hm with ⟨⟨cb', rb⟩, hb, rfl⟩
              exact hNoCin [] (zr ra (armWidthOf n)) cb' rb hn' rfl hb
    · clear hImm12 hNoCin
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
                  { reg := xzr .W32, amount := 0, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) = some m →
          MG pa pb (.imm true) m := fun hdo => by
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact hPreTrue ca ra cb rb hn' ha hb
      cases pa with
      | vec vr => exact vr.elim | imm _ => exact runFb hm
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact runFb hm
          | imm cb =>
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              obtain rfl : cb = 0#n := beq_iff_eq.mp hz; exact hImm1 ra hn'
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa only [List.append_nil] using hPreTrue [] (zr ra _) cb' rb hn' rfl hb
  | gpr r =>
    clear hFlag hImm12 hNoCin hImm1 hPreTrue
    cases r with
    | SP => exact elim_none_eq_some hm
    | reg rc =>
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                  { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) = some m →
          MG pa pb (.gpr (.reg rc)) m := fun hdo => by
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact hGpr rc ca ra cb rb hn' ha hb
      cases pa with
      | vec vr => exact vr.elim | imm _ => exact runFb hm
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact runFb hm
          | imm cb =>
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              obtain rfl : cb = 0#n := beq_iff_eq.mp hz; exact hGpr0 ra rc hn'
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa only [List.append_nil] using hGpr rc [] (zr ra (armWidthOf n)) cb' rb hn' rfl hb

private theorem armCarryOp_addc_wp [Host] {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (cin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (cout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vcin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armAddcOpIns n pa pb cin d cout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ cin.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpc : armMach.PArgHolds s .bool cin vcin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (va + vb + BitVec.ofNat n vcin.toNat,
          decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat), ()) ∧
        TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s := by
  let MG : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → Prop := fun pa pb cin m =>
    (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
    (∀ r ∈ cin.gprs, r ∉ armScratch) →
    armMach.PArgHolds s (.bits n) pa va → armMach.PArgHolds s (.bits n) pb vb →
    armMach.PArgHolds s .bool cin vcin →
    _root_.Program.wp (emitClean m) (fun s₃ =>
      (s₃.regs.getXReg d).toBitVec = (va + vb + BitVec.ofNat n vcin.toNat).setWidth 64 ∧
      ArmCond.cs.interp s₃.status = decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat) ∧
      s₃.dmem = s.dmem ∧ (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r))
      (fun _ _ => False) s
  revert hga hgb hgc hpa hpb hpc
  refine armAddcOpIns_cases hc (MG := MG)
    (Goal := fun pa pb cin c clob =>
      (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
      (∀ r ∈ cin.gprs, r ∉ armScratch) →
      armMach.PArgHolds s (.bits n) pa va → armMach.PArgHolds s (.bits n) pb vb →
      armMach.PArgHolds s .bool cin vcin →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rvs : Tup Val [.bits n, .bool],
          rvs = (va + vb + BitVec.ofNat n vcin.toNat,
            decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat), ()) ∧
          TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s'
          (tupDstGprs (ts := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
          [] clob) (fun _ _ => False) s)
    (fun p m hn' hpc' _ hm hga hgb hgc hpa hpb hpc =>
      armCarry_body_wp d cout .cs _ _ hn' p m hpc' ⟨rfl, rfl⟩ _ rfl (hm hga hgb hgc hpa hpb hpc))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ca ra cb rb hn' ha hb hga hgb _ hpa hpb hpc
    simpa only [List.nil_append, Bool.false_eq_true, ↓reduceIte] using
      armCarry_runCarryZr_wp false pa pb d hga hgb hpa hpb hn' (pre := []) ha hb
        (armWp_nil ⟨fun _ _ => rfl, rfl, hpc⟩)
  · intro ra cb ei hn' hei _ _ _ hpa hpb hpc
    obtain rfl : vcin = false := hpc.symm; obtain rfl : cb = vb := hpb
    exact armCarry_runImm12_wp false d hn' ra va cb ei hpa.2 hei (by simp) (by simp)
  · intro ca rb ei hn' hei _ _ _ hpa hpb hpc
    obtain rfl : vcin = false := hpc.symm; obtain rfl : ca = va := hpa
    exact armCarry_runImm12_wp false d hn' rb vb ca ei hpb.2 hei
      (by simp [BitVec.add_comm]) (by simp [Nat.add_comm])
  · intro ca ra cb rb hn' ha hb hga hgb _ hpa hpb hpc
    exact armCarry_runNoCinZr_wp false pa pb d hga hgb hpa hpb hn' hpc.symm ha hb
  · intro ra hn' _ _ _ hpa hpb hpc
    obtain rfl : vcin = true := hpc.symm; obtain rfl : vb = 0#n := hpb.symm
    exact armCarry_runImm12_wp false d hn' ra va 1#n _ hpa.2
      (by rcases hn' with rfl | rfl <;> rfl) (by simp)
      (by rcases hn' with rfl | rfl <;> simp)
  · intro rb hn' _ _ _ hpa hpb hpc
    obtain rfl : vcin = true := hpc.symm; obtain rfl : va = 0#n := hpa.symm
    exact armCarry_runImm12_wp false d hn' rb vb 1#n _ hpb.2
      (by rcases hn' with rfl | rfl <;> rfl) (by simp)
      (by rcases hn' with rfl | rfl <;> simp)
  · intro ca ra cb rb hn' ha hb hga hgb _ hpa hpb hpc
    obtain rfl : vcin = true := hpc.symm
    exact armCarry_runCarryZr_wp false pa pb d hga hgb hpa hpb hn' ha hb
      (armCarry_preTrue_wp false s)
  · intro ra rc hn' hga _ _ hpa hpb hpc
    obtain rfl : vb = 0#n := hpb.symm
    exact armCarry_runGprCinZero_wp false d hn' ra rc va (hga (.reg ra) List.mem_cons_self)
      hpa.2 hpc (by simp) (by simp)
  · intro rb rc hn' _ hgb _ hpa hpb hpc
    obtain rfl : va = 0#n := hpa.symm
    exact armCarry_runGprCinZero_wp false d hn' rb rc vb (hgb (.reg rb) List.mem_cons_self)
      hpb.2 hpc (by simp) (by simp)
  · intro rc ca ra cb rb hn' ha hb hga hgb hgc hpa hpb hpc
    exact armCarry_runCarryZr_wp false pa pb d hga hgb hpa hpb hn' ha hb
      (armAndi1Sub_wp false rc hpc
        (xreg_ne_scratch_of_not_mem (hgc (.reg rc) List.mem_cons_self)).1)

private theorem armCarryOp_subb_wp [Host] {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (cin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (cout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vcin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSubbOpIns n pa pb cin d cout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpc : armMach.PArgHolds s .bool cin vcin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (va - vb - BitVec.ofNat n vcin.toNat,
          decide (va.toNat < vb.toNat + vcin.toNat), ()) ∧
        TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s := by
  let MG : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → Prop := fun pa pb cin m =>
    (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
    armMach.PArgHolds s (.bits n) pa va → armMach.PArgHolds s (.bits n) pb vb →
    armMach.PArgHolds s .bool cin vcin →
    _root_.Program.wp (emitClean m) (fun s₃ =>
      (s₃.regs.getXReg d).toBitVec = (va - vb - BitVec.ofNat n vcin.toNat).setWidth 64 ∧
      ArmCond.cc.interp s₃.status = decide (va.toNat < vb.toNat + vcin.toNat) ∧
      s₃.dmem = s.dmem ∧ (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r))
      (fun _ _ => False) s
  revert hga hgb hpa hpb hpc
  refine armSubbOpIns_cases hc (MG := MG)
    (Goal := fun pa pb cin c clob =>
      (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
      armMach.PArgHolds s (.bits n) pa va → armMach.PArgHolds s (.bits n) pb vb →
      armMach.PArgHolds s .bool cin vcin →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rvs : Tup Val [.bits n, .bool],
          rvs = (va - vb - BitVec.ofNat n vcin.toNat,
            decide (va.toNat < vb.toNat + vcin.toNat), ()) ∧
          TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s'
          (tupDstGprs (ts := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
          [] clob) (fun _ _ => False) s)
    (fun p m hn' hpc' _ hm hga hgb hpa hpb hpc =>
      armCarry_body_wp d cout .cc _ _ hn' p m hpc' ⟨rfl, rfl⟩ _ rfl (hm hga hgb hpa hpb hpc))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ca ra cb rb hn' ha hb hga hgb hpa hpb hpc
    simpa only [List.nil_append, ↓reduceIte] using
      armCarry_runCarryZr_wp true pa pb d hga hgb hpa hpb hn' (pre := []) ha hb
        (armWp_nil ⟨fun _ _ => rfl, rfl, hpc⟩)
  · intro ra cb ei hn' hei _ _ hpa hpb hpc
    obtain rfl : vcin = false := hpc.symm; obtain rfl : cb = vb := hpb
    exact armCarry_runImm12_wp true d hn' ra va cb ei hpa.2 hei (by simp) (by simp)
  · intro ca ra cb rb hn' ha hb hga hgb hpa hpb hpc
    exact armCarry_runNoCinZr_wp true pa pb d hga hgb hpa hpb hn' hpc.symm ha hb
  · intro ra hn' _ _ hpa hpb hpc
    obtain rfl : vcin = true := hpc.symm; obtain rfl : vb = 0#n := hpb.symm
    exact armCarry_runImm12_wp true d hn' ra va 1#n _ hpa.2
      (by rcases hn' with rfl | rfl <;> rfl) (by simp)
      (by rcases hn' with rfl | rfl <;> simp)
  · intro ca ra cb rb hn' ha hb hga hgb hpa hpb hpc
    obtain rfl : vcin = true := hpc.symm
    exact armCarry_runCarryZr_wp true pa pb d hga hgb hpa hpb hn' ha hb (armCarry_preTrue_wp true s)
  · intro ra rc hn' hga _ hpa hpb hpc
    obtain rfl : vb = 0#n := hpb.symm
    exact armCarry_runGprCinZero_wp true d hn' ra rc va (hga (.reg ra) List.mem_cons_self)
      hpa.2 hpc (by simp) (by simp)
  · intro rc ca ra cb rb hn' ha hb hga hgb hpa hpb hpc
    exact armCarry_runCarryZr_wp true pa pb d hga hgb hpa hpb hn' ha hb
      (armSubbBorrowShift_wp rc hpc)

private theorem trel_pdstHoldsZ_to_pdstHolds {s' : MachineData} {ts : List Ty}
    {dsts : Tup (PDst Reg Empty ArmCond) ts} {rvs : Tup Val ts}
    (h : TRel (armMach.PDstHoldsZ s') dsts rvs) : TRel (armMach.PDstHolds s') dsts rvs := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons hd.toPDstHolds ih

private theorem pargHoldsZ_to_pargHolds {isZ : Reg → Bool} {s : MachineData} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {v : Val t}
    (h : armMach.PArgHoldsZ isZ s t pa v) : armMach.PArgHolds s t pa v := by
  cases pa with
  | gpr r => dsimp only [Machine.PArgHoldsZ, Machine.PArgHolds] at h ⊢
             split at h; exact h.toGprHolds; exact h
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact h

public theorem armAddcOp_wp [Host] {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (cin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (cout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vcin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armAddcOpIns n pa pb cin d cout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ cin.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpc : armMach.PArgHolds s .bool cin vcin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (va + vb + BitVec.ofNat n vcin.toNat,
          decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat), ()) ∧
        TRel (armMach.PDstHolds s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s :=
  armWp_mono (armCarryOp_addc_wp pa pb cin d cout vh hc hga hgb hgc hpa hpb hpc)
    fun _ ⟨⟨rvs, hr, hdh⟩, hm, hfr⟩ => ⟨⟨rvs, hr, trel_pdstHoldsZ_to_pdstHolds hdh⟩, hm, hfr⟩

public theorem armSubbOp_wp [Host] {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (bin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (bout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vbin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSubbOpIns n pa pb bin d bout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (_hgc : ∀ r ∈ bin.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpb' : armMach.PArgHolds s .bool bin vbin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (va - vb - BitVec.ofNat n vbin.toNat,
          decide (va.toNat < vb.toNat + vbin.toNat), ()) ∧
        TRel (armMach.PDstHolds s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), bout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), bout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s :=
  armWp_mono (armCarryOp_subb_wp pa pb bin d bout vh hc hga hgb hpa hpb hpb')
    fun _ ⟨⟨rvs, hr, hdh⟩, hm, hfr⟩ => ⟨⟨rvs, hr, trel_pdstHoldsZ_to_pdstHolds hdh⟩, hm, hfr⟩

private theorem armSub1Z_wp [Host] (rc : XReg) {b : Bool} {s : MachineData}
    (hrc : (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 b.toNat) :
    _root_.Program.wp (emitClean
        [armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
          (.imm { imm := .int64 1, shift := .S0 }))])
      (fun sx => (∀ r, r ∉ armScratch → get sx r = get s r) ∧ sx.dmem = s.dmem ∧
        sx.status.c = b) (fun _ _ => False) s := by
  rw [emitClean_cons, emitClean_nil]
  let w32 := (s.regs.getXReg rc).toBitVec.setWidth 32
  have hw32 : w32 = BitVec.ofNat 32 b.toNat := by
    dsimp only [w32]; rw [hrc]; cases b <;> decide
  let st0 := StatusFlags.subs (w32 - 1#32) w32 1#32
  refine armWp_mono (armDirFallsTo_wp
    (Q := fun s' => s' = { s with status := st0 })
    fun {_} p next jmp Q' hk => by
      simp only [t_step_simp, Int64.toInt_one, RegWidth.bits, MemWidth.bits]
      dsimp only [xzr, w32]; exact hk _ rfl) ?_
  rintro sx rfl
  refine ⟨fun _ _ => rfl, rfl, ?_⟩
  simp only [st0, hw32]; cases b <;> decide

private theorem armCarry_runGprZCinZero_wp [Host] (isSub : Bool) {n : Nat} (d : XReg)
    {va vb : BitVec n} {vcin : Bool} {s : MachineData}
    (hn' : n = 32 ∨ n = 64) (rx rc : XReg) (vr : BitVec n)
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hrc : (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 vcin.toNat)
    (hresEq : (if isSub then va - vb - BitVec.ofNat n vcin.toNat
               else va + vb + BitVec.ofNat n vcin.toNat) =
      (if isSub then vr - BitVec.ofNat n vcin.toNat else vr + BitVec.ofNat n vcin.toNat))
    (hcfEq : (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
              else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) =
      (if isSub then decide (vr.toNat < vcin.toNat)
       else decide (2 ^ n ≤ vr.toNat + vcin.toNat))) :
    _root_.Program.wp (emitClean
        [armIselInsI (if isSub
          then .SUBS_s (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (sh rc)
          else .ADDS_s (zr d (armWidthOf n)) (zr rx (armWidthOf n)) (sh rc))])
      (fun s₃ => (s₃.regs.getXReg d).toBitVec =
          BitVec.setWidth 64 (if isSub then va - vb - BitVec.ofNat n vcin.toNat
           else va + vb + BitVec.ofNat n vcin.toNat) ∧
        (if isSub then ArmCond.cc else ArmCond.cs).interp s₃.status =
          (if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
           else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)) ∧
        s₃.dmem = s.dmem ∧
        (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s := by
  let flagCond : ArmCond := if isSub then .cc else .cs
  let res : BitVec n :=
    if isSub then va - vb - BitVec.ofNat n vcin.toNat
    else va + vb + BitVec.ofNat n vcin.toNat
  let cflag : Bool :=
    if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
    else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)
  change res = _ at hresEq
  change cflag = _ at hcfEq
  change _root_.Program.wp _ (fun s₃ => (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
    flagCond.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
    (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) _ s
  have hrcn : (s.regs.getXReg rc).toBitVec.setWidth n = BitVec.ofNat n vcin.toNat := by
    rw [hrc]; rcases hn' with rfl | rfl <;> cases vcin <;> decide
  have hvcNat : (BitVec.ofNat n vcin.toNat).toNat = vcin.toNat := by
    rcases hn' with rfl | rfl <;> cases vcin <;> decide
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armCarry_addsSubsZr_step_wp isSub hn' d (zr rx (armWidthOf n))
      (zr rc (armWidthOf n)) vr (BitVec.ofNat n vcin.toNat) res cflag s
      ((getRegOrZr_zr_eq3264 hn' _ rx).trans hrx) ((getRegOrZr_zr_eq3264 hn' _ rc).trans hrcn)
      hresEq (by rwa [hvcNat])) fun _ ⟨st, hs', hflag₃⟩ => ?_
  subst hs'
  refine ⟨by simp, hflag₃, rfl, fun r hr => ?_⟩
  exact get_wr_of_ne s d _ r fun e => hr (e ▸ List.mem_cons_self)

private theorem armAddcOpZIns_cases {isZ : Reg → Bool} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {cin : PArg Reg Empty ArmCond .bool}
    {d : XReg} {cout : PDst Reg Empty ArmCond .bool} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask}
    (hc : armAddcOpZIns isZ n pa pb cin d cout vh = some (c, clob))
    {Goal : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → FlagMask → Prop}
    {MG : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      XReg → List Instr → Prop}
    (hFb : armAddcOpIns n pa pb cin d cout vh = some (c, clob) → Goal pa pb cin c clob)
    (hWrap : ∀ p m rc, n = 32 ∨ n = 64 → isZ (.reg rc) = true →
      ((cout = .flag .cs ∧ (emitClean p : List Directive) = []) ∨
        (∃ dc, dc ≠ d ∧ cout = .gpr (.reg dc) ∧ emitClean p = [armCset64 dc .cs])) →
      PureIns 1 p → MG pa pb rc m → Goal pa pb (.gpr (.reg rc)) (m ++ p) maskNZCV)
    (hGpr0L : ∀ ra rc, n = 32 ∨ n = 64 →
      MG (.gpr (.reg ra)) (.imm 0#n) rc
        [armIselInsI (.ADDS_s (zr d (armWidthOf n)) (zr ra (armWidthOf n)) (sh rc))])
    (hGpr0R : ∀ rb rc, n = 32 ∨ n = 64 →
      MG (.imm 0#n) (.gpr (.reg rb)) rc
        [armIselInsI (.ADDS_s (zr d (armWidthOf n)) (zr rb (armWidthOf n)) (sh rc))])
    (hGpr : ∀ rc ca ra cb rb, n = 32 ∨ n = 64 →
      armArgInZrIns .X16 (armWidthOf n) pa = some (ca, ra) →
      armArgInZrIns .X17 (armWidthOf n) pb = some (cb, rb) →
      MG pa pb rc ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
          (.imm { imm := .int64 1, shift := .S0 }))] ++
        ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) :
    Goal pa pb cin c clob := by
  delta armAddcOpZIns at hc
  cases cin with
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact hFb hc
  | gpr r => cases r with
    | SP => exact hFb hc
    | reg rc =>
      by_cases hiz : isZ (.reg rc) = true
      · clear hFb
        replace hc := ite_neg_eq (by simp [hiz] : ¬(!isZ (.reg rc)) = true) hc
        by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
        · exact elim_none_eq_some (ite_pos_eq hok hc)
        replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
        have hn' := width3264_of_not_bad hok
        rcases bind2_some hc with ⟨p, m, hp, hm, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        obtain ⟨hpostClean, hpPure⟩ := armCarryPost_unpack' false d cout p hp
        refine hWrap p m rc hn' hiz hpostClean hpPure ?_
        clear hWrap hp hpostClean hpPure hok hiz
        have runFb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
                    (.imm { imm := .int64 1, shift := .S0 }))] ++
              ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m →
            MG pa pb rc m := fun hdo => by
          rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
          exact hGpr rc ca ra cb rb hn' ha hb
        cases pa with
        | vec vr => exact vr.elim
        | gpr r1 => cases r1 with
          | SP => exact runFb hm
          | reg ra => cases pb with
            | vec vr => exact vr.elim | gpr _ => exact runFb hm
            | imm cb =>
              by_cases hz : (cb == 0#n) = true
              · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
                obtain rfl : cb = 0#n := beq_iff_eq.mp hz; exact hGpr0L ra rc hn'
              · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
                simpa only [List.append_nil] using hGpr rc [] (zr ra _) cb' rb hn' rfl hb
        | imm ca => cases pb with
          | vec vr => exact vr.elim | imm _ => exact runFb hm
          | gpr r2 => cases r2 with
            | SP => exact runFb hm
            | reg rb =>
              by_cases hz : (ca == 0#n) = true
              · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
                obtain rfl : ca = 0#n := beq_iff_eq.mp hz; exact hGpr0R rb rc hn'
              · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨ca', ra⟩, ha, rfl⟩
                simpa only [List.append_nil] using hGpr rc ca' ra [] (zr rb _) hn' ha rfl
      · exact hFb (ite_pos_eq (by simp [hiz] : (!isZ (.reg rc)) = true) hc)

public theorem armAddcOpZ_wp [Host] (isZ : Reg → Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (cin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (cout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vcin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armAddcOpZIns isZ n pa pb cin d cout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ cin.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHoldsZ isZ s (.bits n) pa va)
    (hpb : armMach.PArgHoldsZ isZ s (.bits n) pb vb)
    (hpc : armMach.PArgHoldsZ isZ s .bool cin vcin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (va + vb + BitVec.ofNat n vcin.toNat,
          decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat), ()) ∧
        TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s := by
  let MG : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      XReg → List Instr → Prop := fun pa pb rc m =>
    (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
    armMach.PArgHolds s (.bits n) pa va → armMach.PArgHolds s (.bits n) pb vb →
    (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 vcin.toNat →
    _root_.Program.wp (emitClean m) (fun s₃ =>
      (s₃.regs.getXReg d).toBitVec = (va + vb + BitVec.ofNat n vcin.toNat).setWidth 64 ∧
      ArmCond.cs.interp s₃.status = decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat) ∧
      s₃.dmem = s.dmem ∧ (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r))
      (fun _ _ => False) s
  revert hga hgb hgc hpa hpb hpc
  refine armAddcOpZIns_cases hc (MG := MG)
    (Goal := fun pa pb cin c clob =>
      (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
      (∀ r ∈ cin.gprs, r ∉ armScratch) →
      armMach.PArgHoldsZ isZ s (.bits n) pa va → armMach.PArgHoldsZ isZ s (.bits n) pb vb →
      armMach.PArgHoldsZ isZ s .bool cin vcin →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rvs : Tup Val [.bits n, .bool],
          rvs = (va + vb + BitVec.ofNat n vcin.toNat,
            decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat), ()) ∧
          TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s'
          (tupDstGprs (ts := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
          [] clob) (fun _ _ => False) s)
    (fun h0 hga hgb hgc hpa hpb hpc =>
      armCarryOp_addc_wp pa pb cin d cout vh h0 hga hgb hgc
        (pargHoldsZ_to_pargHolds hpa) (pargHoldsZ_to_pargHolds hpb) (pargHoldsZ_to_pargHolds hpc))
    (fun p m rc hn' hiz hpc' _ hm hga hgb _ hpa hpb hpc =>
      have hrc : (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 vcin.toNat := by
        dsimp only [Machine.PArgHoldsZ] at hpc; simp [hiz, AbiGprHolds, get_reg] at hpc; exact hpc
      armCarry_body_wp d cout .cs _ _ hn' p m hpc' ⟨rfl, rfl⟩ _ rfl
        (hm hga hgb (pargHoldsZ_to_pargHolds hpa) (pargHoldsZ_to_pargHolds hpb) hrc))
    ?_ ?_ ?_
  · intro ra rc hn' _ _ hpa hpb hrc
    obtain rfl : vb = 0#n := hpb.symm
    exact armCarry_runGprZCinZero_wp false d hn' ra rc va hpa.2 hrc (by simp) (by simp)
  · intro rb rc hn' _ _ hpa hpb hrc
    obtain rfl : va = 0#n := hpa.symm
    exact armCarry_runGprZCinZero_wp false d hn' rb rc vb hpb.2 hrc (by simp) (by simp)
  · intro rc ca ra cb rb hn' ha hb hga hgb hpa hpb hrc
    exact armCarry_runCarryZr_wp false pa pb d hga hgb hpa hpb hn' ha hb (armSub1Z_wp rc hrc)

private theorem armSubbOpZIns_cases {isZ : Reg → Bool} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {bin : PArg Reg Empty ArmCond .bool}
    {d : XReg} {bout : PDst Reg Empty ArmCond .bool} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask}
    (hc : armSubbOpZIns isZ n pa pb bin d bout vh = some (c, clob))
    {Goal : PArg Reg Empty ArmCond (.bits n) → PArg Reg Empty ArmCond (.bits n) →
      PArg Reg Empty ArmCond .bool → List Instr → FlagMask → Prop}
    (hFb : armSubbOpIns n pa pb bin d bout vh = some (c, clob) → Goal pa pb bin c clob)
    (hGpr0 : ∀ p ra rc, n = 32 ∨ n = 64 → isZ (.reg rc) = true →
      ((bout = .flag .cc ∧ (emitClean p : List Directive) = []) ∨
        (∃ dc, dc ≠ d ∧ bout = .gpr (.reg dc) ∧ emitClean p = [armCset64 dc .cc])) →
      PureIns 1 p →
      Goal (.gpr (.reg ra)) (.imm 0#n) (.gpr (.reg rc))
        ([armIselInsI (.SUBS_s (zr d (armWidthOf n)) (zr ra (armWidthOf n)) (sh rc))] ++ p)
        maskNZCV) :
    Goal pa pb bin c clob := by
  delta armSubbOpZIns at hc
  cases bin with
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact hFb hc
  | gpr r => cases r with
    | SP => exact hFb hc
    | reg rc => cases pa with
      | vec vr => exact vr.elim | imm _ => exact hFb hc
      | gpr r1 => cases r1 with
        | SP => exact hFb hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim | gpr _ => exact hFb hc
          | imm cb =>
            by_cases hcond : (isZ (.reg rc) && cb == 0#n) = true
            · clear hFb
              replace hc := ite_pos_eq hcond hc
              obtain ⟨hiz, hcb0⟩ := Bool.and_eq_true _ _ |>.mp hcond
              by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
              · exact elim_none_eq_some (ite_pos_eq hok hc)
              replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
              have hn' := width3264_of_not_bad hok
              rcases bind1_some hc with ⟨p, hp, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              obtain ⟨hpostClean, hpPure⟩ := armCarryPost_unpack' true d bout p hp
              obtain rfl : cb = 0#n := beq_iff_eq.mp hcb0
              exact hGpr0 p ra rc hn' hiz hpostClean hpPure
            · exact hFb (ite_neg_eq hcond hc)

public theorem armSubbOpZ_wp [Host] (isZ : Reg → Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (bin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (bout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vbin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSubbOpZIns isZ n pa pb bin d bout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ bin.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHoldsZ isZ s (.bits n) pa va)
    (hpb : armMach.PArgHoldsZ isZ s (.bits n) pb vb)
    (hpb' : armMach.PArgHoldsZ isZ s .bool bin vbin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (va - vb - BitVec.ofNat n vbin.toNat,
          decide (va.toNat < vb.toNat + vbin.toNat), ()) ∧
        TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), bout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), bout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s := by
  revert hga hgb hgc hpa hpb hpb'
  refine armSubbOpZIns_cases hc
    (Goal := fun pa pb bin c clob =>
      (∀ r ∈ pa.gprs, r ∉ armScratch) → (∀ r ∈ pb.gprs, r ∉ armScratch) →
      (∀ r ∈ bin.gprs, r ∉ armScratch) →
      armMach.PArgHoldsZ isZ s (.bits n) pa va → armMach.PArgHoldsZ isZ s (.bits n) pb vb →
      armMach.PArgHoldsZ isZ s .bool bin vbin →
      _root_.Program.wp (emitClean c) (fun s' =>
        (∃ rvs : Tup Val [.bits n, .bool],
          rvs = (va - vb - BitVec.ofNat n vbin.toNat,
            decide (va.toNat < vb.toNat + vbin.toNat), ()) ∧
          TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), bout, ()) rvs) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s'
          (tupDstGprs (ts := [.bits n, .bool])
            ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), bout, ()) ++ armScratch)
          [] clob) (fun _ _ => False) s)
    ?_ ?_
  · intro h0 hga hgb _ hpa hpb hpb'
    exact armCarryOp_subb_wp pa pb bin d bout vh h0 hga hgb
      (pargHoldsZ_to_pargHolds hpa) (pargHoldsZ_to_pargHolds hpb) (pargHoldsZ_to_pargHolds hpb')
  · intro p ra rc hn' hiz hpc' _ _ _ _ hpa hpb hpb'
    have hvb0 : vb = 0#n := hpb.symm; subst hvb0
    have hrc : (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 vbin.toNat := by
      dsimp only [Machine.PArgHoldsZ] at hpb'
      simp [hiz, AbiGprHolds, get_reg] at hpb'; exact hpb'
    refine armCarry_body_wp d bout .cc _ _ hn' p _ hpc' ⟨rfl, rfl⟩ _ rfl ?_
    exact armCarry_runGprZCinZero_wp true d hn' ra rc va (pargHoldsZ_to_pargHolds hpa).2 hrc
      (by simp) (by simp)

private theorem armOpZIns_cases {isZ : Reg → Bool} {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg Empty ArmCond) sig} {dsts : Tup (PDst Reg Empty ArmCond) rs}
    {vh : VariantHint} {ci : List Instr} {clob : FlagMask}
    (hc : armOpZIns isZ code pas dsts vh = some (ci, clob))
    {Goal : {sig rs : List Ty} → OpCode sig rs → Tup (PArg Reg Empty ArmCond) sig →
      Tup (PDst Reg Empty ArmCond) rs → Prop}
    (hAddc : ∀ n pa pb cin d cout,
      armAddcOpZIns isZ n pa pb cin d cout vh = some (ci, clob) →
      Goal (.addc n) (pa, pb, cin, ()) (.gpr (.reg d), cout, ()))
    (hSubb : ∀ n pa pb bin d bout,
      armSubbOpZIns isZ n pa pb bin d bout vh = some (ci, clob) →
      Goal (.subb n) (pa, pb, bin, ()) (.gpr (.reg d), bout, ())) :
    Goal code pas dsts := by
  cases code with
  | addc n =>
    rcases pas with ⟨pa, pb, cin, ⟨⟩⟩; rcases dsts with ⟨pd, cout, ⟨⟩⟩
    cases pd with | vec v => exact v.elim | gpr r => cases r with
      | SP => exact elim_none_eq_some hc | reg d => exact hAddc n pa pb cin d cout hc
  | subb n =>
    rcases pas with ⟨pa, pb, bin, ⟨⟩⟩; rcases dsts with ⟨pd, bout, ⟨⟩⟩
    cases pd with | vec v => exact v.elim | gpr r => cases r with
      | SP => exact elim_none_eq_some hc | reg d => exact hSubb n pa pb bin d bout hc
  | _ => exact elim_none_eq_some hc

public theorem armOpZ_zext {h : Host} {k : Nat} {isZ : Reg → Bool} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : armOpZ isZ code pas dsts vh = some (c, clob))
    (hga : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (_hgd : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hargs : TRel (armMach.PArgHoldsZ isZ s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHoldsZ s') dsts rvs) ∧
        armMach.mem s' = armMach.mem s) post := by
  letI := h
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hc
  revert hga hargs hwp
  refine armOpZIns_cases hci
    (Goal := fun {sig rs} code pas dsts => ∀ (vs : Tup Val sig) (P : Tup Val rs → Prop),
      (∀ r ∈ tupArgGprs pas, r ∉ armScratch) → TRel (armMach.PArgHoldsZ isZ s) pas vs →
      code.wp vs P →
      armMach.FallsTo armCondReads h k (emitClean ci) (tupDstGprs dsts ++ armScratch) [] clob s
        (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHoldsZ s') dsts rvs) ∧
          armMach.mem s' = armMach.mem s) post)
    ?_ ?_ vs P
  · intro n pa pb cin d cout h0 vs P hga hargs hwp
    rcases vs with ⟨va, vb, vcin, ⟨⟩⟩
    cases hargs with | cons hpa hrest => cases hrest with | cons hpb hrest2 =>
    cases hrest2 with | cons hpc _ =>
    exact armFallsTo_of_wp (armWp_mono (armAddcOpZ_wp isZ pa pb cin d cout vh h0
      (fun r hr => hga r (List.mem_append_left _ hr))
      (fun r hr => hga r (List.mem_append_right _ (List.mem_append_left _ hr)))
      (fun r hr => hga r (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hr))))
      hpa hpb hpc) fun _ ⟨⟨_, rfl, hdh⟩, hm, hfr⟩ => ⟨⟨⟨_, hwp, hdh⟩, hm⟩, hfr⟩)
  · intro n pa pb bin d bout h0 vs P hga hargs hwp
    rcases vs with ⟨va, vb, vbin, ⟨⟩⟩
    cases hargs with | cons hpa hrest => cases hrest with | cons hpb hrest2 =>
    cases hrest2 with | cons hpc _ =>
    exact armFallsTo_of_wp (armWp_mono (armSubbOpZ_wp isZ pa pb bin d bout vh h0
      (fun r hr => hga r (List.mem_append_left _ hr))
      (fun r hr => hga r (List.mem_append_right _ (List.mem_append_left _ hr)))
      (fun r hr => hga r (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ hr))))
      hpa hpb hpc) fun _ ⟨⟨_, rfl, hdh⟩, hm, hfr⟩ => ⟨⟨⟨_, hwp, hdh⟩, hm⟩, hfr⟩)

public theorem armOpZ_spec {h : Host} {k : Nat} {isZ : Reg → Bool} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg Empty ArmCond) sig}
    {dsts : Tup (PDst Reg Empty ArmCond) rs} {vh : VariantHint}
    {c : List Directive} {clob : FlagMask} {vs : Tup Val sig} {P : Tup Val rs → Prop}
    {s : MachineData} {post : MachineState → Prop}
    (hc : armOpZ isZ code pas dsts vh = some (c, clob))
    (hga : ∀ r ∈ tupArgGprs pas, r ∉ armScratch)
    (hgd : ∀ r ∈ tupDstGprs dsts, r ∉ armScratch)
    (hargs : TRel (armMach.PArgHoldsZ isZ s) pas vs) (hwp : code.wp vs P) :
    armMach.FallsTo armCondReads h k c (tupDstGprs dsts ++ armScratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (armMach.PDstHolds s') dsts rvs) ∧
        armMach.mem s' = armMach.mem s) post :=
  fun hinf hpost =>
    armOpZ_zext hc hga hgd hargs hwp hinf fun s' ⟨⟨rvs, hP, hdh⟩, hm⟩ hfr =>
      hpost s' ⟨⟨rvs, hP, trel_pdstHoldsZ_to_pdstHolds hdh⟩, hm⟩ hfr

/-! ## `PureIns` / `PureB` Bounds for `testOp`, `select`, `addc`, and `subb` -/

private theorem pure_regImm_test3264 {w : Nat} (rx : XReg) (cy : BitVec w) {ci : List Instr}
    (h : (if armIsValidLogicalImm (armWidthOf w) (cy.setWidth 64) then
        some [armIselInsI (.ANDS_i (xzr (armWidthOf w)) (zr rx (armWidthOf w))
          (.int64 (Int64.ofBitVec (cy.setWidth 64))))]
      else if cy == ~~~0#w then
        some [armIselInsI (.ANDS_s (xzr (armWidthOf w)) (zr rx (armWidthOf w)) (sh rx))]
      else if cy == 0#w then
        some [armIselInsI (.ANDS_s (xzr (armWidthOf w)) (xzr (armWidthOf w))
          { reg := xzr (armWidthOf w), amount := 0, shift := .LSL })]
      else do
        let (cb, ry) ← armArgInIns .X17 (.imm cy)
        some (cb ++ [armIselInsI (.ANDS_s (xzr (armWidthOf w)) (zr rx (armWidthOf w)) (sh ry))])) =
      some ci) : PureIns 11 ci := by
  refine pure_ite_peel h (fun h1 => ?_) fun h1 => pure_ite_peel h1 (fun h2 => ?_) fun h2 =>
    pure_ite_peel h2 (fun h3 => ?_) fun h3 => ?_
  · cases Option.some.inj h1; exact (PureIns.single rfl).mono (by decide)
  · cases Option.some.inj h2; exact (PureIns.single rfl).mono (by decide)
  · cases Option.some.inj h3; exact (PureIns.single rfl).mono (by decide)
  · rcases bind1_some h3 with ⟨⟨cb, ry⟩, hb, rfl⟩
    exact ((armArgInIns_pure hb).append (PureIns.single rfl)).mono (by decide)

private theorem pure_regImm_test816 {w : Nat} (rx : XReg) (cy : BitVec w) {ci : List Instr}
    (h : (if armIsValidLogicalImm .W32 (cy.setWidth 64) then
        some [armIselInsI
          (.ANDS_i (xzr .W32) (zr rx .W32) (.int64 (Int64.ofBitVec (cy.setWidth 64))))]
      else if cy == 0#w then
        some [armIselInsI (.ANDS_s (xzr .W32) (xzr .W32)
          { reg := xzr .W32, amount := 0, shift := .LSL })]
      else some (armMovImmI .X17 (cy.setWidth 64) ++
        [armIselInsI (.ANDS_s (xzr .W32) (zr rx .W32) (sh .X17))])) = some ci) :
    PureIns 11 ci := by
  refine pure_ite_peel h (fun h1 => ?_) (fun h1 => pure_ite_peel h1 (fun h2 => ?_) (fun h2 => ?_))
  · cases Option.some.inj h1; exact (PureIns.single rfl).mono (by decide)
  · cases Option.some.inj h2; exact (PureIns.single rfl).mono (by decide)
  · cases Option.some.inj h2
    exact ((armMovImmI_pure .X17 _).append (PureIns.single rfl)).mono (by decide)

public theorem armTestDirectIns_pure {w : Nat} {pa pb : PArg Reg Empty ArmCond (.bits w)}
    {ci : List Instr} (h : armTestDirectIns w pa pb = some ci) : PureIns 11 ci := by
  dsimp only [armTestDirectIns] at h
  refine pure_ite_peel h (fun h => ?_) (fun h => ?_)
  · cases pa with
    | vec v => exact v.elim
    | gpr r1 => cases r1 with
      | SP => exact elim_none_eq_some h
      | reg rx => cases pb with
        | vec v => exact v.elim
        | gpr r2 => cases r2 with
          | SP => exact elim_none_eq_some h
          | reg _ => cases Option.some.inj h; exact (PureIns.single rfl).mono (by decide)
        | imm cy => dsimp only at h; exact pure_regImm_test3264 rx cy h
    | imm cx => cases pb with
      | vec v => exact v.elim
      | gpr r2 => cases r2 with
        | SP => exact elim_none_eq_some h
        | reg ry => dsimp only at h; exact pure_regImm_test3264 ry cx h
      | imm _ =>
        rcases bind2_some h with ⟨⟨ca, _⟩, ⟨cb, _⟩, ha, hb, rfl⟩
        exact (((armArgInIns_pure ha).append (armArgInIns_pure hb)).append
          (PureIns.single rfl)).mono (by decide)
  · cases pa with
    | vec v => exact v.elim
    | gpr r1 => cases r1 with
      | SP => exact elim_none_eq_some h
      | reg rx => cases pb with
        | vec v => exact v.elim
        | gpr r2 => cases r2 with
          | SP => exact elim_none_eq_some h
          | reg _ =>
            cases Option.some.inj h
            exact (PureIns.two (armExt32I_pure _ _ _ _) rfl).mono (by decide)
        | imm cy => dsimp only at h; exact pure_regImm_test816 rx cy h
    | imm cx => cases pb with
      | vec v => exact v.elim
      | gpr r2 => cases r2 with
        | SP => exact elim_none_eq_some h
        | reg ry => dsimp only at h; exact pure_regImm_test816 ry cx h
      | imm _ =>
        cases Option.some.inj h
        exact (((armMovImmI_pure .X16 _).append (armMovImmI_pure .X17 _)).append
          (PureIns.single rfl)).mono (by decide)

public section
macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (apply armTestDirectIns_pure; assumption))
end

private theorem pure_testOp_fallback {w : Nat} {pa pb : PArg Reg Empty ArmCond (.bits w)}
    {d : XReg} {wc : ArmCond} {ci : List Instr} {cl : FlagMask}
    (h : ((armTestDirectIns w pa pb).bind fun tst => some (tst ++ [armCset64I d wc], maskNZCV)) =
      some (ci, cl)) : PureIns 13 ci := by
  rcases bind1_some h with ⟨tst, ht, hpair⟩
  cases (Prod.mk.inj hpair).1
  exact ((armTestDirectIns_pure ht).append (PureIns.single rfl)).mono (by decide)

private theorem pure_testOp_regImm {w : Nat} {neg : Bool} {pa pb : PArg Reg Empty ArmCond (.bits w)}
    {d rx : XReg} {cy : BitVec w} {wc : ArmCond} {ci : List Instr} {cl : FlagMask}
    (h : (match if neg then armSingleBit? w cy else none with
      | some 0 => some ([armIselInsI (.ANDS_i (zr d (armWidthOf w)) (zr rx (armWidthOf w))
          (.int64 1))], maskNZCV)
      | some k => some ([armIselInsI (.UBFM (zr d (armWidthOf w)) (zr rx (armWidthOf w)) k k)],
          maskNone)
      | none => (armTestDirectIns w pa pb).bind fun tst =>
          some (tst ++ [armCset64I d wc], maskNZCV)) = some (ci, cl)) : PureIns 13 ci := by
  cases hs : (if neg then armSingleBit? w cy else none) with
  | none => rw [hs] at h; exact pure_testOp_fallback h
  | some k =>
    rw [hs] at h
    cases k with
    | zero => cases (Prod.mk.inj (Option.some.inj h)).1; exact (PureIns.single rfl).mono (by decide)
    | succ _ =>
      cases (Prod.mk.inj (Option.some.inj h)).1; exact (PureIns.single rfl).mono (by decide)

public theorem armTestOp_pureB {w neg pa pb pd c cl}
    (h : armTestOp w neg pa pb pd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 13) fun _ _ ht => by
    dsimp only [armTestOpIns] at ht
    refine pure_ite_peel ht (fun h0 => elim_none_eq_some h0) (fun ht => ?_)
    cases pd with
    | vec vr => exact vr.elim
    | flag cf =>
      refine pure_ite_peel ht (fun h1 => ?_) (fun h1 => elim_none_eq_some h1)
      rcases bind1_some h1 with ⟨tst, htd, hpair⟩
      cases (Prod.mk.inj hpair).1; exact (armTestDirectIns_pure htd).mono (by decide)
    | gpr r => cases r with
      | SP => exact elim_none_eq_some ht
      | reg d => cases pa with
        | vec v => exact v.elim
        | imm cx => cases pb with
          | vec v => exact v.elim
          | imm _ =>
            cases (Prod.mk.inj (Option.some.inj ht)).1
            exact (armMovImmI_pure d _).mono (by decide)
          | gpr r2 => cases r2 with
            | SP => exact pure_testOp_fallback ht
            | reg ry => exact pure_testOp_regImm ht
        | gpr r1 => cases r1 with
          | SP => exact pure_testOp_fallback ht
          | reg rx => cases pb with
            | vec v => exact v.elim
            | gpr _ => exact pure_testOp_fallback ht
            | imm cy => exact pure_testOp_regImm ht

private theorem pure_sel_arg1 {scr : List (Reg × BitVec 64)} {n : Nat} {tmp : XReg}
    {p : PArg Reg Empty ArmCond (.bits n)}
    {f : List Instr × XReg × List (Reg × BitVec 64) → Instr}
    {ci : List Instr} {scr' : List (Reg × BitVec 64)}
    (h : ((armArgInScr scr tmp p) >>= fun q => some (q.1 ++ [f q], q.2.2)) =
      some (ci, scr')) (hf : ∀ q, isPureInstr (f q) = true) : PureIns 9 ci := by
  rcases bind1_some h with ⟨q, ha, hpair⟩
  cases (Prod.mk.inj hpair).1
  exact ((armArgInScr_pure ha).append (PureIns.single (hf q))).mono (by decide)

private theorem pure_sel_arg2 {scr : List (Reg × BitVec 64)} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {f : List Instr × XReg × List (Reg × BitVec 64) →
      List Instr × XReg × List (Reg × BitVec 64) → Instr}
    {ci : List Instr} {scr' : List (Reg × BitVec 64)}
    (h : ((armArgInScr scr .X16 pa) >>= fun q1 =>
      (armArgInScr q1.2.2 .X17 pb) >>= fun q2 => some (q1.1 ++ q2.1 ++ [f q1 q2], q2.2.2)) =
      some (ci, scr')) (hf : ∀ q1 q2, isPureInstr (f q1 q2) = true) : PureIns 9 ci := by
  rcases Option.bind_eq_some_iff.mp h with ⟨q1, ha, h2⟩
  rcases bind1_some h2 with ⟨q2, hb, hpair⟩
  cases (Prod.mk.inj hpair).1
  exact (((armArgInScr_pure ha).append (armArgInScr_pure hb)).append
    (PureIns.single (hf q1 q2))).mono (by decide)

private theorem armSelectCondScrIns_pure {scr n cond pa pb d ci scr'}
    (h : armSelectCondScrIns scr n cond pa pb d = some (ci, scr')) : PureIns 9 ci := by
  dsimp only [armSelectCondScrIns] at h
  cases pa with
  | vec v => exact v.elim
  | imm ca => cases pb with
    | vec v => exact v.elim
    | gpr r2 => cases r2 with
      | SP => dsimp only at h; exact pure_sel_arg2 h fun _ _ => by rfl
      | reg _ =>
        dsimp only at h
        repeat' (first
          | (cases (Prod.mk.inj (Option.some.inj h)).1; exact (PureIns.single rfl).mono (by decide))
          | exact pure_sel_arg1 h fun _ => by rfl
          | rcases pure_ite_or h with h | h)
    | imm cb =>
      dsimp only at h
      repeat' (first
        | (cases (Prod.mk.inj (Option.some.inj h)).1; exact (armMovImmI_pure d _).mono (by decide))
        | (cases (Prod.mk.inj (Option.some.inj h)).1; exact (PureIns.single rfl).mono (by decide))
        | exact pure_sel_arg1 h fun _ => by rfl
        | exact pure_sel_arg2 h fun _ _ => by rfl
        | rcases pure_ite_or h with h | h)
  | gpr r1 => cases r1 with
    | SP => dsimp only at h; exact pure_sel_arg2 h fun _ _ => by rfl
    | reg _ => cases pb with
      | vec v => exact v.elim
      | gpr _ => dsimp only at h; exact pure_sel_arg2 h fun _ _ => by rfl
      | imm _ =>
        dsimp only at h
        repeat' (first
          | (cases (Prod.mk.inj (Option.some.inj h)).1; exact (PureIns.single rfl).mono (by decide))
          | exact pure_sel_arg1 h fun _ => by rfl
          | rcases pure_ite_or h with h | h)

private theorem armSelectBoolGprFast?_pure {scr n rc pa pb d ci cl scr'}
    (h : armSelectBoolGprFast? scr n rc pa pb d = some (ci, cl, scr')) : PureIns 2 ci := by
  dsimp only [armSelectBoolGprFast?] at h
  cases pa with
  | vec v => exact v.elim | gpr _ => exact elim_none_eq_some h
  | imm ca => cases pb with
    | vec v => exact v.elim | gpr _ => exact elim_none_eq_some h
    | imm cb =>
      dsimp only at h
      refine pure_ite_peel h (fun h => ?_) fun h => pure_ite_peel h (fun h => ?_) elim_none_eq_some
      · cases hp : armPow2Shift? ca with
        | some _ =>
          rw [hp] at h; cases (Prod.mk.inj (Option.some.inj h)).1
          exact (PureIns.single rfl).mono (by decide)
        | none =>
          rw [hp] at h
          cases hm : armPow2Shift? (-ca) with
          | none => rw [hm] at h; exact elim_none_eq_some h
          | some _ =>
            rw [hm] at h; cases (Prod.mk.inj (Option.some.inj h)).1
            exact (PureIns.single rfl).mono (by decide)
      · cases hp : armPow2Shift? cb with
        | some _ =>
          rw [hp] at h; dsimp only at h
          refine pure_ite_peel h elim_none_eq_some fun h => ?_
          cases (Prod.mk.inj (Option.some.inj h)).1; exact PureIns.two rfl rfl
        | none =>
          rw [hp] at h
          cases hm : armPow2Shift? (-cb) with
          | none => rw [hm] at h; exact elim_none_eq_some h
          | some _ =>
            rw [hm] at h; dsimp only at h
            refine pure_ite_peel h elim_none_eq_some fun h => ?_
            cases (Prod.mk.inj (Option.some.inj h)).1; exact PureIns.two rfl rfl

public theorem armSelectOpScrIns_pure {scr n pc pa pb d ci cl scr'}
    (h : armSelectOpScrIns scr n pc pa pb d = some (ci, cl, scr')) : PureIns 10 ci := by
  dsimp only [armSelectOpScrIns] at h
  refine pure_ite_peel h elim_none_eq_some fun h => ?_
  cases pc with
  | vec vr => exact vr.elim
  | imm b =>
    cases b <;> (dsimp only at h; rcases Option.map_eq_some_iff.mp h with ⟨⟨c', _⟩, hc', hpair⟩
                 cases (Prod.mk.inj hpair).1; exact (armCopyBitsIns_pure hc').mono (by decide))
  | flag _ =>
    dsimp only at h; rcases bind1_some h with ⟨⟨c', _⟩, hc', hpair⟩
    cases (Prod.mk.inj hpair).1; exact (armSelectCondScrIns_pure hc').mono (by decide)
  | gpr r => cases r with
    | SP => exact elim_none_eq_some h
    | reg rc =>
      dsimp only at h
      cases hfast : armSelectBoolGprFast? scr n rc pa pb d with
      | some res =>
        rw [hfast] at h; rcases Option.some.inj h with rfl
        exact (armSelectBoolGprFast?_pure hfast).mono (by decide)
      | none =>
        rw [hfast] at h
        rcases bind1_some h with ⟨⟨c', _⟩, hc', hpair⟩
        cases (Prod.mk.inj hpair).1
        exact ((PureIns.single rfl).append (armSelectCondScrIns_pure hc')).mono (by decide)

public theorem armSelectOpIns_pure {n pc pa pb d ci cl}
    (h : armSelectOpIns n pc pa pb d = some (ci, cl)) : PureIns 10 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armSelectOpScrIns_pure h1

private theorem pure_zr2_main {n : Nat} {w : RegWidth} {pa pb : PArg Reg Empty ArmCond (.bits n)}
    {pre ca cb : List Instr} {ra rb : RegOrZr w} {last : Instr} {k : Nat}
    (hpre : PureIns k pre) (hk : k ≤ 2) (hlast : isPureInstr last = true)
    (ha : armArgInZrIns .X16 w pa = some (ca, ra))
    (hb : armArgInZrIns .X17 w pb = some (cb, rb)) :
    PureIns 11 (pre ++ ca ++ cb ++ [last]) :=
  (((hpre.append (armArgInZrIns_pure ha)).append (armArgInZrIns_pure hb)).append
    (PureIns.single hlast)).mono (by omega)

public theorem armAddcOpIns_pure {n pa pb cin d cout vh ci cl}
    (h : armAddcOpIns n pa pb cin d cout vh = some (ci, cl)) : PureIns 12 ci :=
  armAddcOpIns_cases h (Goal := fun _ _ _ ci _ => PureIns 12 ci)
    (MG := fun _ _ _ m => PureIns 11 m)
    (fun _ _ _ _ hp hm => hm.append hp)
    (fun _ _ _ _ _ ha hb => by
      simpa only [List.nil_append] using pure_zr2_main (PureIns.nil (n := 0)) (by decide) rfl ha hb)
    (fun _ _ _ _ hei => by refine (PureIns.single ?_).mono (by decide); exact armImm12?_pure hei)
    (fun _ _ _ _ hei => by refine (PureIns.single ?_).mono (by decide); exact armImm12?_pure hei)
    (fun _ _ _ _ _ ha hb => by
      simpa only [List.nil_append] using pure_zr2_main (PureIns.nil (n := 0)) (by decide) rfl ha hb)
    (fun _ _ => (PureIns.single rfl).mono (by decide))
    (fun _ _ => (PureIns.single rfl).mono (by decide))
    (fun _ _ _ _ _ ha hb => pure_zr2_main (PureIns.single rfl) (by decide) rfl ha hb)
    (fun _ _ _ => (PureIns.two rfl rfl).mono (by decide))
    (fun _ _ _ => (PureIns.two rfl rfl).mono (by decide))
    (fun _ _ _ _ _ _ ha hb => pure_zr2_main (PureIns.two rfl rfl) (by decide) rfl ha hb)

public theorem armSubbOpIns_pure {n pa pb bin d bout vh ci cl}
    (h : armSubbOpIns n pa pb bin d bout vh = some (ci, cl)) : PureIns 12 ci :=
  armSubbOpIns_cases h (Goal := fun _ _ _ ci _ => PureIns 12 ci)
    (MG := fun _ _ _ m => PureIns 11 m)
    (fun _ _ _ _ hp hm => hm.append hp)
    (fun _ _ _ _ _ ha hb => by
      simpa only [List.nil_append] using pure_zr2_main (PureIns.nil (n := 0)) (by decide) rfl ha hb)
    (fun _ _ _ _ hei => by refine (PureIns.single ?_).mono (by decide); exact armImm12?_pure hei)
    (fun _ _ _ _ _ ha hb => by
      simpa only [List.nil_append] using pure_zr2_main (PureIns.nil (n := 0)) (by decide) rfl ha hb)
    (fun _ _ => (PureIns.single rfl).mono (by decide))
    (fun _ _ _ _ _ ha hb => pure_zr2_main (PureIns.single rfl) (by decide) rfl ha hb)
    (fun _ _ _ => (PureIns.two rfl rfl).mono (by decide))
    (fun _ _ _ _ _ _ ha hb => pure_zr2_main (PureIns.single rfl) (by decide) rfl ha hb)

public theorem armAddcOpZIns_pure {isZ n pa pb cin d cout vh ci cl}
    (h : armAddcOpZIns isZ n pa pb cin d cout vh = some (ci, cl)) : PureIns 12 ci :=
  armAddcOpZIns_cases h (Goal := fun _ _ _ ci _ => PureIns 12 ci)
    (MG := fun _ _ _ m => PureIns 11 m)
    (fun h0 => armAddcOpIns_pure h0)
    (fun _ _ _ _ _ _ hp hm => hm.append hp)
    (fun _ _ _ => (PureIns.single rfl).mono (by decide))
    (fun _ _ _ => (PureIns.single rfl).mono (by decide))
    (fun _ _ _ _ _ _ ha hb => pure_zr2_main (PureIns.single rfl) (by decide) rfl ha hb)

public theorem armSubbOpZIns_pure {isZ n pa pb bin d bout vh ci cl}
    (h : armSubbOpZIns isZ n pa pb bin d bout vh = some (ci, cl)) : PureIns 12 ci :=
  armSubbOpZIns_cases h (Goal := fun _ _ _ ci _ => PureIns 12 ci)
    (fun h0 => armSubbOpIns_pure h0)
    (fun _ _ _ _ _ _ hp => ((PureIns.single rfl).append hp).mono (by decide))

public theorem armOpZ_pureB {isZ sig rs} {code : OpCode sig rs} {pas dsts vh c cl}
    (h : armOpZ isZ code pas dsts vh = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 12) fun _ _ hz =>
    armOpZIns_cases hz (Goal := fun _ _ _ => PureIns 12 _)
      (fun _ _ _ _ _ _ h0 => armAddcOpZIns_pure h0)
      (fun _ _ _ _ _ _ h0 => armSubbOpZIns_pure h0)

end LeanQbe.T.Arm64
