module

public import LeanQbe.T.Arm64.IselLemmas31a

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3.1 (`armAddcOp`, `armSubbOp`, `PureIns`)

Weakest-precondition correctness for `armAddcOp` / `armSubbOp` and `PureIns` / `PureB` bounds,
re-exporting `LeanQbe.T.Arm64.IselLemmas31a`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open LeanQbe.T

private theorem adds_carry_iff {n : Nat} (a b : BitVec n) :
    (StatusFlags.adds (a + b) a b).c = decide (2 ^ n ≤ a.toNat + b.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hp := Nat.two_pow_pos n
  simp only [StatusFlags.adds, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_add]
  by_cases h : 2 ^ n ≤ a.toNat + b.toNat
  · have hm : (a.toNat + b.toNat) % 2 ^ n = a.toNat + b.toNat - 2 ^ n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h, hm, decide_true, bne_iff_ne, ne_eq]; rw [Int.ofNat_sub h]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; simp [h]

private theorem adcs_carry_iff {n : Nat} (hn : n = 32 ∨ n = 64) (a b : BitVec n) (c : Bool) :
    (BitVec.unsigned (a + b + BitVec.ofNat n c.toNat) !=
      a.unsigned + b.unsigned + (if c = true then (1 : Int) else 0)) =
      decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
  have h1 : 1 < 2 ^ n := by rcases hn with rfl | rfl <;> decide
  have ha := a.isLt; have hb := b.isLt
  have hc1 : c.toNat ≤ 1 := by cases c <;> decide
  have hc : c.toNat < 2 ^ n := by omega
  simp only [BitVec.unsigned, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  rw [Nat.mod_add_mod]
  by_cases h : 2 ^ n ≤ a.toNat + b.toNat + c.toNat
  · have hm : (a.toNat + b.toNat + c.toNat) % 2 ^ n = a.toNat + b.toNat + c.toNat - 2 ^ n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    simp only [h, hm, decide_true, bne_iff_ne, ne_eq]
    rw [Int.ofNat_sub h]
    cases c
    · rw [show false.toNat = 0 from rfl]
      simp only [Nat.add_zero, ↓reduceIte, Bool.false_eq_true]; omega
    · rw [show true.toNat = 1 from rfl]; simp only [↓reduceIte]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; simp only [h, decide_false, bne_eq_false_iff_eq]
    cases c
    · rw [show false.toNat = 0 from rfl]
      simp only [Nat.add_zero, ↓reduceIte, Bool.false_eq_true]; omega
    · rw [show true.toNat = 1 from rfl]; simp only [↓reduceIte]; omega

private theorem subs_borrow_iff {n : Nat} (a b : BitVec n) :
    (!(StatusFlags.subs (a - b) a b).c) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt; have hb := b.isLt; have hp := Nat.two_pow_pos n
  simp only [StatusFlags.subs, StatusFlags.from_result, BitVec.unsigned, BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [show ((2 ^ n - b.toNat + a.toNat : Nat) : Int) = (2 ^ n : Nat) - (b.toNat : Int) + (a.toNat
        : Int) by omega]
    omega
  · have hm : 2 ^ n - b.toNat + a.toNat = 2 ^ n + (a.toNat - b.toNat) := by omega
    rw [hm, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [h, decide_false, Bool.not_eq_false', beq_iff_eq]
    rw [Int.ofNat_sub (by omega : b.toNat ≤ a.toNat)]

private theorem sbcs_borrow_iff {n : Nat} (a b : BitVec n) (cflag : Bool) :
    (!decide ((a.unsigned : Int) ≥ b.unsigned + (if cflag = true then 0 else 1))) =
      decide (a.toNat < b.toNat + (!cflag).toNat) := by
  dsimp only [BitVec.unsigned]
  cases cflag
  · change (!decide ((a.toNat : Int) ≥ (b.toNat : Int) + 1)) = decide (a.toNat < b.toNat + 1)
    by_cases h : a.toNat < b.toNat + 1
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl
  · change (!decide ((a.toNat : Int) ≥ (b.toNat : Int) + 0)) = decide (a.toNat < b.toNat + 0)
    by_cases h : a.toNat < b.toNat + 0
    · rw [decide_eq_false (by omega), decide_eq_true h]; rfl
    · rw [decide_eq_true (by omega), decide_eq_false h]; rfl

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

private theorem armCarryPost_unpack (flagCond : ArmCond) (d : XReg)
    (cout : PDst Reg Empty ArmCond .bool) (post : List Instr)
    (hp : (match cout with
      | .flag cf => if cf == flagCond then some [] else none
      | .gpr (.reg dc) => if dc == d then none else some [armCset64I dc flagCond]
      | _ => none) = some post) :
    (cout = .flag flagCond ∧ (emitClean post : List Directive) = []) ∨
      (∃ dc, dc ≠ d ∧ cout = .gpr (.reg dc) ∧ emitClean post = [armCset64 dc flagCond]) := by
  cases cout with
  | vec vr => exact vr.elim
  | flag cf =>
    dsimp only at hp; split at hp
    · rcases Option.some.inj hp with rfl
      exact Or.inl ⟨congrArg PDst.flag (beq_iff_eq.mp ‹_›), rfl⟩
    · cases hp
  | gpr r => cases r with
    | SP => cases hp
    | reg dc =>
      dsimp only at hp; split at hp; · cases hp
      rename_i hne
      rcases Option.some.inj hp with rfl
      exact Or.inr ⟨dc,
        fun h => by subst h; exact absurd (by cases dc <;> rfl : (dc == dc) = true) hne,
        rfl, rfl⟩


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
      · rcases hn' with rfl | rfl
        · change s₂.regs.getRegOrZr (w := .W32) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W32) rb = vb at hrb
          simp only [t_step_simp, hra, hrb, hcs₂]
          cases vcin
          · exact hk _ ⟨_, rfl, adcs_carry_iff (Or.inl rfl) va vb false⟩
          · exact hk _ ⟨_, rfl, adcs_carry_iff (Or.inl rfl) va vb true⟩
        · change s₂.regs.getRegOrZr (w := .W64) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W64) rb = vb at hrb
          simp only [t_step_simp, hra, hrb, hcs₂]
          cases vcin
          · exact hk _ ⟨_, rfl, adcs_carry_iff (Or.inr rfl) va vb false⟩
          · exact hk _ ⟨_, rfl, adcs_carry_iff (Or.inr rfl) va vb true⟩
      · rcases hn' with rfl | rfl
        · change s₂.regs.getRegOrZr (w := .W32) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W32) rb = vb at hrb
          simp only [t_step_simp, hra, hrb, hcs₂]
          cases vcin
          · exact hk _ ⟨_, rfl, sbcs_borrow_iff va vb true⟩
          · exact hk _ ⟨_, rfl, sbcs_borrow_iff va vb false⟩
        · change s₂.regs.getRegOrZr (w := .W64) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W64) rb = vb at hrb
          simp only [t_step_simp, hra, hrb, hcs₂]
          cases vcin
          · exact hk _ ⟨_, rfl, sbcs_borrow_iff va vb true⟩
          · exact hk _ ⟨_, rfl, sbcs_borrow_iff va vb false⟩) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
  refine ⟨by simp, hflag₃, hd₂.trans hdmx,
    fun r hr => ?_⟩
  have hne : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  exact (get_wr_of_ne s₂ d _ r hne.1).trans ((hfr₂.1 r hne.2).trans (hkeepx r hne.2))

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
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armArgs2Zr_wp hn' ha hb hpa hpb hga hgb) ?_
  rintro s₂ ⟨hra, hrb, hd₂, _, hfr₂⟩
  have hres0 : res = if isSub then va - vb else va + vb := by
    cases isSub <;> simp [res, hvF]
  have hcflag0 : cflag = if isSub then decide (va.toNat < vb.toNat)
      else decide (2 ^ n ≤ va.toNat + vb.toNat) := by
    cases isSub <;> simp [cflag, hvF]
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => ∃ st,
      s' = { wr s₂ d (BitVec.setWidth 64 res) with status := st } ∧
        flagCond.interp st = cflag)
    fun {_} p next jmp Q' hk => by
      cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres0 hcflag0 ⊢
      · rcases hn' with rfl | rfl
        · change s₂.regs.getRegOrZr (w := .W32) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W32) rb = vb at hrb
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hra, hrb, ← hres0]
          exact hk _ ⟨_, rfl, flagCond_interp false va vb res cflag hres0 hcflag0⟩
        · change s₂.regs.getRegOrZr (w := .W64) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W64) rb = vb at hrb
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hra, hrb, ← hres0]
          exact hk _ ⟨_, rfl, flagCond_interp false va vb res cflag hres0 hcflag0⟩
      · rcases hn' with rfl | rfl
        · change s₂.regs.getRegOrZr (w := .W32) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W32) rb = vb at hrb
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hra, hrb, ← hres0]
          exact hk _ ⟨_, rfl, flagCond_interp true va vb res cflag hres0 hcflag0⟩
        · change s₂.regs.getRegOrZr (w := .W64) ra = va at hra
          change s₂.regs.getRegOrZr (w := .W64) rb = vb at hrb
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hra, hrb, ← hres0]
          exact hk _ ⟨_, rfl, flagCond_interp true va vb res cflag hres0 hcflag0⟩) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
  refine ⟨by simp, hflag₃, hd₂, fun r hr => ?_⟩
  have hne : r ≠ .reg d ∧ r ∉ armScratch :=
    ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
  exact (get_wr_of_ne s₂ d _ r hne.1).trans (hfr₂.1 r hne.2)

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
      · rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl] at himm ⊢
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at himm ⊢
          rw [himm, hrx, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp false vr c12 res cflag hresEq hcfEq⟩
        · rw [show armWidthOf 64 = .W64 from rfl] at himm ⊢
          rw [BitVec.setWidth_eq] at hrx
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at himm ⊢
          rw [himm, hrx, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp false vr c12 res cflag hresEq hcfEq⟩
      · rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl] at himm ⊢
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at himm ⊢
          rw [himm, hrx, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp true vr c12 res cflag hresEq hcfEq⟩
        · rw [show armWidthOf 64 = .W64 from rfl] at himm ⊢
          rw [BitVec.setWidth_eq] at hrx
          simp only [t_step_simp, RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq] at himm ⊢
          rw [himm, hrx, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp true vr c12 res cflag hresEq hcfEq⟩) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
  refine ⟨by simp, hflag₃, rfl, fun r hr => ?_⟩
  exact get_wr_of_ne s d _ r fun e => hr (e ▸ List.mem_cons_self)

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
  have hvcNat : (BitVec.ofNat n vcin.toNat).toNat = vcin.toNat := by
    rcases hn' with rfl | rfl <;> cases vcin <;> decide
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => ∃ st,
      s' = { wr (wr s .X16 (((s.regs.getXReg rc).toBitVec.setWidth 32 &&& 1#32).setWidth 64)) d
          (BitVec.setWidth 64 res) with status := st } ∧
        flagCond.interp st = cflag)
    fun {_} p next jmp Q' hk => by
      cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hresEq hcfEq ⊢
      · rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl]
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hrx0, h16n, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp false vr _ res cflag hresEq (by rwa [hvcNat])⟩
        · rw [show armWidthOf 64 = .W64 from rfl]
          rw [BitVec.setWidth_eq] at hrx0 h16n
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            BitVec.setWidth_eq, hrx0, h16n, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp false vr _ res cflag hresEq (by rwa [hvcNat])⟩
      · rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl]
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hrx0, h16n, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp true vr _ res cflag hresEq (by rwa [hvcNat])⟩
        · rw [show armWidthOf 64 = .W64 from rfl]
          rw [BitVec.setWidth_eq] at hrx0 h16n
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            BitVec.setWidth_eq, hrx0, h16n, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp true vr _ res cflag hresEq (by rwa [hvcNat])⟩) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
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
  let res : BitVec n := va + vb + BitVec.ofNat n vcin.toNat
  let cflag : Bool := decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)
  let runCarryZr := armCarry_runCarryZr_wp false pa pb d (vcin := vcin) hga hgb hpa hpb
  let runNoCinZr := armCarry_runNoCinZr_wp false pa pb d (vcin := vcin) hga hgb hpa hpb
  let runImm12 := armCarry_runImm12_wp false d (va := va) (vb := vb) (vcin := vcin) (s := s)
  let runGprCinZero :=
    armCarry_runGprCinZero_wp false d (va := va) (vb := vb) (vcin := vcin) (s := s)
  let preTrue := armCarry_preTrue_wp false s
  delta armAddcOpIns at hc
  by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
  · exact elim_none_eq_some (ite_pos_eq hok hc)
  replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
  have hn' : n = 32 ∨ n = 64 := by
    by_cases h32 : n = 32
    · exact Or.inl h32
    · by_cases h64 : n = 64
      · exact Or.inr h64
      · exfalso; apply hok; simp [h32, h64]
  have h1imm : armImm12? (1#n) = some (.imm { imm := .int64 1, shift := .S0 }) := by
    rcases hn' with rfl | rfl <;> rfl
  have h1nat : (1#n : BitVec n).toNat = 1 := by rcases hn' with rfl | rfl <;> decide
  rcases bind2_some hc with ⟨post, m, hpost, hm, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have hpostClean := armCarryPost_unpack .cs d cout post (by
    cases cout with
    | vec vr => exact vr.elim
    | flag cf => cases cf <;> first | exact hpost | exact elim_none_eq_some hpost
    | gpr r => cases r with | SP => exact hpost | reg _ => exact hpost)
  refine @armCarry_body_wp _ n d cout .cs res cflag _ _ s hn' post m hpostClean ⟨rfl, rfl⟩ _ rfl ?_
  let Pmain : Prop := _root_.Program.wp (emitClean m) (fun s₃ =>
    (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
    ArmCond.cs.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
    (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s
  change Pmain
  cases cin with
  | vec vr => exact vr.elim
  | flag cf =>
    cases cf <;> try exact elim_none_eq_some hm
    rcases bind2_some hm with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
    simpa [Pmain] using runCarryZr hn' (pre := []) ha hb (armWp_nil ⟨fun _ _ => rfl, rfl, hpc⟩)
  | imm bv =>
    simp only [Machine.PArgHolds] at hpc; subst hpc
    cases bv
    · have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some (ca ++ cb ++ [armIselInsI (.ADDS_s (zr d (armWidthOf n)) ra
            { reg := rb, amount := 0, shift := .LSL })])) = some m → Pmain := by
        intro hdo
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact runNoCinZr hn' rfl ha hb
      cases pa with
      | vec vr => exact vr.elim
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact runFb hm
          | imm cb =>
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            change (match armImm12? cb with | some ei => _ | none => _) = some m at hm
            cases hei : armImm12? cb with
            | some ei =>
              rw [hei] at hm; rcases Option.some.inj hm with rfl
              exact runImm12 hn' ra va cb ei hra hei (by simp [hcb]) (by simp [hcb])
            | none =>
              rw [hei] at hm
              rcases bind1_some hm with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa [Pmain, res, cflag] using
                runNoCinZr hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl rfl hb
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => exact runFb hm
        | gpr r2 => cases r2 with
          | SP => exact runFb hm
          | reg rb =>
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            have hca : ca = va := hpa
            change (match armImm12? ca with | some ei => _ | none => _) = some m at hm
            cases hei : armImm12? ca with
            | some ei =>
              rw [hei] at hm; rcases Option.some.inj hm with rfl
              exact runImm12 hn' rb vb ca ei hrb hei
                (by simp [hca, BitVec.add_comm])
                (by simp [hca, Nat.add_comm])
            | none =>
              rw [hei] at hm
              rcases bind1_some hm with ⟨⟨ca', ra⟩, ha, rfl⟩
              simpa [Pmain, sh, res, cflag] using
                runNoCinZr hn' (cb := []) (rb := zr rb (armWidthOf n)) rfl ha rfl
    · have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                  { reg := xzr .W32, amount := 0, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m → Pmain := by
        intro hdo
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact runCarryZr hn' ha hb preTrue
      cases pa with
      | vec vr => exact vr.elim
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact runFb hm
          | imm cb =>
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hz)
              exact runImm12 hn' ra va 1#n _ hra h1imm
                (by simp [hvb0]) (by simp [hvb0, h1nat])
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa [Pmain, res, cflag] using
                runCarryZr hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl hb preTrue
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => exact runFb hm
        | gpr r2 => cases r2 with
          | SP => exact runFb hm
          | reg rb =>
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            have hca : ca = va := hpa
            by_cases hz : (ca == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              have hva0 : va = 0#n := hca.symm.trans (beq_iff_eq.mp hz)
              exact runImm12 hn' rb vb 1#n _ hrb h1imm
                (by simp [hva0]) (by simp [hva0, h1nat])
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨ca', ra⟩, ha, rfl⟩
              simpa [Pmain, res, cflag] using
                runCarryZr hn' (cb := []) (rb := zr rb (armWidthOf n)) ha rfl preTrue
  | gpr r => cases r with
    | SP => exact elim_none_eq_some hm
    | reg rc =>
      have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vcin.toNat := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hpc
      have hpreGpr : _root_.Program.wp (emitClean
          [armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
           armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
             (.imm { imm := .int64 1, shift := .S0 }))])
          (fun sx => (∀ r, r ∉ armScratch → get sx r = get s r) ∧ sx.dmem = s.dmem ∧
            (if false then (!sx.status.c) = vcin else sx.status.c = vcin))
          (fun _ _ => False) s :=
        armAndi1Sub_wp false rc hrc
          (xreg_ne_scratch_of_not_mem (hgc (.reg rc) (by simp [PArg.gprs]))).1
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                 armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
                   (.imm { imm := .int64 1, shift := .S0 }))] ++
            ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m → Pmain := by
        intro hdo
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact runCarryZr hn' ha hb hpreGpr
      cases pa with
      | vec vr => exact vr.elim
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact runFb hm
          | imm cb =>
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hz)
              exact runGprCinZero hn' ra rc va (hga (.reg ra) (by simp)) hra hrc
                (by simp [hvb0]) (by simp [hvb0])
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa [Pmain] using
                runCarryZr hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl hb hpreGpr
      | imm ca => cases pb with
        | vec vr => exact vr.elim
        | imm _ => exact runFb hm
        | gpr r2 => cases r2 with
          | SP => exact runFb hm
          | reg rb =>
            have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
            have hca : ca = va := hpa
            by_cases hz : (ca == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              have hva0 : va = 0#n := hca.symm.trans (beq_iff_eq.mp hz)
              exact runGprCinZero hn' rb rc vb (hgb (.reg rb) (by simp)) hrb hrc
                (by simp [hva0]) (by simp [hva0])
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨ca', ra⟩, ha, rfl⟩
              simpa [Pmain] using
                runCarryZr hn' (cb := []) (rb := zr rb (armWidthOf n)) ha rfl hpreGpr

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
  let res : BitVec n := va - vb - BitVec.ofNat n vcin.toNat
  let cflag : Bool := decide (va.toNat < vb.toNat + vcin.toNat)
  let runCarryZr := armCarry_runCarryZr_wp true pa pb d (vcin := vcin) hga hgb hpa hpb
  let runNoCinZr := armCarry_runNoCinZr_wp true pa pb d (vcin := vcin) hga hgb hpa hpb
  let runImm12 := armCarry_runImm12_wp true d (va := va) (vb := vb) (vcin := vcin) (s := s)
  let runGprCinZero :=
    armCarry_runGprCinZero_wp true d (va := va) (vb := vb) (vcin := vcin) (s := s)
  let preTrue := armCarry_preTrue_wp true s
  delta armSubbOpIns at hc
  by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
  · exact elim_none_eq_some (ite_pos_eq hok hc)
  replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
  have hn' : n = 32 ∨ n = 64 := by
    by_cases h32 : n = 32
    · exact Or.inl h32
    · by_cases h64 : n = 64
      · exact Or.inr h64
      · exfalso; apply hok; simp [h32, h64]
  have h1imm : armImm12? (1#n) = some (.imm { imm := .int64 1, shift := .S0 }) := by
    rcases hn' with rfl | rfl <;> rfl
  have h1nat : (1#n : BitVec n).toNat = 1 := by rcases hn' with rfl | rfl <;> decide
  rcases bind2_some hc with ⟨post, m, hpost, hm, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
  have hpostClean := armCarryPost_unpack .cc d cout post (by
    cases cout with
    | vec vr => exact vr.elim
    | flag cf => cases cf <;> first | exact hpost | exact elim_none_eq_some hpost
    | gpr r => cases r with | SP => exact hpost | reg _ => exact hpost)
  refine @armCarry_body_wp _ n d cout .cc res cflag _ _ s hn' post m hpostClean ⟨rfl, rfl⟩ _ rfl ?_
  let Pmain : Prop := _root_.Program.wp (emitClean m) (fun s₃ =>
    (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
    ArmCond.cc.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
    (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s
  change Pmain
  cases cin with
  | vec vr => exact vr.elim
  | flag cf =>
    cases cf <;> try exact elim_none_eq_some hm
    rcases bind2_some hm with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
    simpa [Pmain] using runCarryZr hn' (pre := []) ha hb (armWp_nil ⟨fun _ _ => rfl, rfl, hpc⟩)
  | imm bv =>
    simp only [Machine.PArgHolds] at hpc; subst hpc
    cases bv
    · have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some (ca ++ cb ++ [armIselInsI (.SUBS_s (zr d (armWidthOf n)) ra
            { reg := rb, amount := 0, shift := .LSL })])) = some m → Pmain := by
        intro hdo
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact runNoCinZr hn' rfl ha hb
      cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact runFb hm
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact runFb hm
          | imm cb =>
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            change (match armImm12? cb with | some ei => _ | none => _) = some m at hm
            cases hei : armImm12? cb with
            | some ei =>
              rw [hei] at hm; rcases Option.some.inj hm with rfl
              exact runImm12 hn' ra va cb ei hra hei (by simp [hcb]) (by simp [hcb])
            | none =>
              rw [hei] at hm
              rcases bind1_some hm with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa [Pmain, res, cflag] using
                runNoCinZr hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl rfl hb
    · have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
                  { reg := xzr .W32, amount := 0, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) = some m → Pmain := by
        intro hdo
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact runCarryZr hn' ha hb preTrue
      cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact runFb hm
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact runFb hm
          | imm cb =>
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hz)
              exact runImm12 hn' ra va 1#n _ hra h1imm
                (by simp [hvb0]) (by simp [hvb0, h1nat])
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa [Pmain, res, cflag] using
                runCarryZr hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl hb preTrue
  | gpr r => cases r with
    | SP => exact elim_none_eq_some hm
    | reg rc =>
      have hrc : (s.regs.getXReg rc).toBitVec.setWidth 8 = BitVec.ofNat 8 vcin.toNat := by
        simpa [Machine.PArgHolds, GprHolds, get_reg] using hpc
      have hpreGpr : _root_.Program.wp (emitClean
          [armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
            { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })])
          (fun sx => (∀ r, r ∉ armScratch → get sx r = get s r) ∧ sx.dmem = s.dmem ∧
            (if true then (!sx.status.c) = vcin else sx.status.c = vcin))
          (fun _ _ => False) s :=
        armSubbBorrowShift_wp rc hrc
      have runFb : (do
          let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
          let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
          some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                  { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })] ++
            ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) = some m → Pmain := by
        intro hdo
        rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
        exact runCarryZr hn' ha hb hpreGpr
      cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact runFb hm
      | gpr r1 => cases r1 with
        | SP => exact runFb hm
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact runFb hm
          | imm cb =>
            have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
              simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
            have hcb : cb = vb := hpb
            by_cases hz : (cb == 0#n) = true
            · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
              have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hz)
              exact runGprCinZero hn' ra rc va (hga (.reg ra) (by simp)) hra hrc
                (by simp [hvb0]) (by simp [hvb0])
            · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
              simpa [Pmain] using
                runCarryZr hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl hb hpreGpr

private theorem armCarryOp_wp [Host] (isSub : Bool) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (cin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (cout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vcin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : (if isSub then armSubbOpIns n pa pb cin d cout vh
           else armAddcOpIns n pa pb cin d cout vh) = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ cin.gprs, r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hpc : armMach.PArgHolds s .bool cin vcin) :
    _root_.Program.wp (emitClean c) (fun s' =>
      (∃ rvs : Tup Val [.bits n, .bool],
        rvs = (if isSub then va - vb - BitVec.ofNat n vcin.toNat
               else va + vb + BitVec.ofNat n vcin.toNat,
          if isSub then decide (va.toNat < vb.toNat + vcin.toNat)
          else decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat), ()) ∧
        TRel (armMach.PDstHoldsZ s') (as := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) rvs) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s'
        (tupDstGprs (ts := [.bits n, .bool])
          ((PDst.gpr (.reg d) : PDst Reg Empty ArmCond (.bits n)), cout, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s := by
  cases isSub
  · exact armCarryOp_addc_wp pa pb cin d cout vh hc hga hgb hgc hpa hpb hpc
  · exact armCarryOp_subb_wp pa pb cin d cout vh hc hga hgb hpa hpb hpc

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
  armWp_mono (armCarryOp_wp false pa pb cin d cout vh hc hga hgb hgc hpa hpb hpc)
    fun _ ⟨⟨rvs, hr, hdh⟩, hm, hfr⟩ => ⟨⟨rvs, hr, trel_pdstHoldsZ_to_pdstHolds hdh⟩, hm, hfr⟩

public theorem armSubbOp_wp [Host] {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (bin : PArg Reg Empty ArmCond .bool)
    (d : XReg) (bout : PDst Reg Empty ArmCond .bool) (vh : VariantHint)
    {va vb : BitVec n} {vbin : Bool} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armSubbOpIns n pa pb bin d bout vh = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hgc : ∀ r ∈ bin.gprs, r ∉ armScratch)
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
  armWp_mono (armCarryOp_wp true pa pb bin d bout vh hc hga hgb hgc hpa hpb hpb')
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
  refine armWp_mono (armDirFallsTo_wp (Q := fun s' => ∃ st,
      s' = { wr s d (BitVec.setWidth 64 res) with status := st } ∧
        flagCond.interp st = cflag)
    fun {_} p next jmp Q' hk => by
      cases isSub <;> simp only [Bool.false_eq_true, ↓reduceIte] at hresEq hcfEq ⊢
      · rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl]
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hrx, hrcn, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp false vr _ res cflag hresEq (by rwa [hvcNat])⟩
        · rw [show armWidthOf 64 = .W64 from rfl]
          rw [BitVec.setWidth_eq] at hrx hrcn
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            BitVec.setWidth_eq, hrx, hrcn, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp false vr _ res cflag hresEq (by rwa [hvcNat])⟩
      · rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl]
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            hrx, hrcn, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp true vr _ res cflag hresEq (by rwa [hvcNat])⟩
        · rw [show armWidthOf 64 = .W64 from rfl]
          rw [BitVec.setWidth_eq] at hrx hrcn
          simp only [t_step_simp, Int64.toInt_zero, Int.toNat_zero, BitVec.shiftLeft_zero,
            BitVec.setWidth_eq, hrx, hrcn, ← hresEq]
          exact hk _ ⟨_, rfl, flagCond_interp true vr _ res cflag hresEq (by rwa [hvcNat])⟩) ?_
  rintro s₃ ⟨st, rfl, hflag₃⟩
  refine ⟨by simp, hflag₃, rfl, fun r hr => ?_⟩
  exact get_wr_of_ne s d _ r fun e => hr (e ▸ List.mem_cons_self)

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
  have hpa0 := pargHoldsZ_to_pargHolds hpa
  have hpb0 := pargHoldsZ_to_pargHolds hpb
  have hpc0 := pargHoldsZ_to_pargHolds hpc
  have fb : armAddcOpIns n pa pb cin d cout vh = some (c, clob) → _ := fun h0 =>
    armCarryOp_wp false pa pb cin d cout vh h0 hga hgb hgc hpa0 hpb0 hpc0
  delta armAddcOpZIns at hc
  cases cin with
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact fb hc
  | gpr r => cases r with
    | SP => exact fb hc
    | reg rc =>
      by_cases hiz : isZ (.reg rc) = true
      · replace hc := ite_neg_eq (by simp [hiz] : ¬(!isZ (.reg rc)) = true) hc
        by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
        · exact elim_none_eq_some (ite_pos_eq hok hc)
        replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
        have hn' : n = 32 ∨ n = 64 := by
          by_cases h32 : n = 32
          · exact Or.inl h32
          · by_cases h64 : n = 64
            · exact Or.inr h64
            · exfalso; apply hok; simp [h32, h64]
        rcases bind2_some hc with ⟨post, m, hpost, hm, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hpostClean := armCarryPost_unpack .cs d cout post (by
          cases cout with
          | vec vr => exact vr.elim
          | flag cf => cases cf <;> first | exact hpost | exact elim_none_eq_some hpost
          | gpr r => cases r with | SP => exact hpost | reg _ => exact hpost)
        let res : BitVec n := va + vb + BitVec.ofNat n vcin.toNat
        let cflag : Bool := decide (2 ^ n ≤ va.toNat + vb.toNat + vcin.toNat)
        refine armCarry_body_wp d cout .cs res cflag hn' post m hpostClean ⟨rfl, rfl⟩ _ rfl ?_
        have hrc : (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 vcin.toNat := by
          dsimp only [Machine.PArgHoldsZ] at hpc; simp [hiz, AbiGprHolds, get_reg] at hpc; exact hpc
        have hpreZ := armSub1Z_wp rc hrc
        let Pmain : Prop := _root_.Program.wp (emitClean m) (fun s₃ =>
          (s₃.regs.getXReg d).toBitVec = res.setWidth 64 ∧
          ArmCond.cs.interp s₃.status = cflag ∧ s₃.dmem = s.dmem ∧
          (∀ r, r ∉ (.reg d :: armScratch) → get s₃ r = get s r)) (fun _ _ => False) s
        change Pmain
        have runFb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
                    (.imm { imm := .int64 1, shift := .S0 }))] ++
              ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m → Pmain := by
          intro hdo
          rcases bind2_some hdo with ⟨⟨ca, ra⟩, ⟨cb, rb⟩, ha, hb, rfl⟩
          simpa [Pmain] using
            armCarry_runCarryZr_wp false pa pb d hga hgb hpa0 hpb0 hn' ha hb hpreZ
        cases pa with
        | vec vr => exact vr.elim
        | gpr r1 => cases r1 with
          | SP => exact runFb hm
          | reg ra => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact runFb hm
            | imm cb =>
              have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
                simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa0.2
              have hcb : cb = vb := hpb0
              by_cases hz : (cb == 0#n) = true
              · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
                have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hz)
                exact armCarry_runGprZCinZero_wp false d hn' ra rc va hra hrc
                  (by simp [hvb0]) (by simp [hvb0])
              · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨cb', rb⟩, hb, rfl⟩
                simpa [Pmain] using armCarry_runCarryZr_wp false (.gpr (.reg ra)) (.imm cb) d
                  hga hgb hpa0 hpb0 hn' (ca := []) (ra := zr ra (armWidthOf n)) rfl hb hpreZ
        | imm ca => cases pb with
          | vec vr => exact vr.elim
          | imm _ => exact runFb hm
          | gpr r2 => cases r2 with
            | SP => exact runFb hm
            | reg rb =>
              have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
                simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb0.2
              have hca : ca = va := hpa0
              by_cases hz : (ca == 0#n) = true
              · rcases Option.some.inj (ite_pos_eq hz hm) with rfl
                have hva0 : va = 0#n := hca.symm.trans (beq_iff_eq.mp hz)
                exact armCarry_runGprZCinZero_wp false d hn' rb rc vb hrb hrc
                  (by simp [hva0]) (by simp [hva0])
              · rcases bind1_some (ite_neg_eq hz hm) with ⟨⟨ca', ra⟩, ha, rfl⟩
                simpa [Pmain] using armCarry_runCarryZr_wp false (.imm ca) (.gpr (.reg rb)) d
                  hga hgb hpa0 hpb0 hn' (cb := []) (rb := zr rb (armWidthOf n)) ha rfl hpreZ
      · exact fb (ite_pos_eq (by simp [hiz] : (!isZ (.reg rc)) = true) hc)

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
  have hpa0 := pargHoldsZ_to_pargHolds hpa
  have hpb0 := pargHoldsZ_to_pargHolds hpb
  have hpc0 := pargHoldsZ_to_pargHolds hpb'
  have fb : armSubbOpIns n pa pb bin d bout vh = some (c, clob) → _ := fun h0 =>
    armCarryOp_wp true pa pb bin d bout vh h0 hga hgb hgc hpa0 hpb0 hpc0
  delta armSubbOpZIns at hc
  cases bin with
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact fb hc
  | gpr r => cases r with
    | SP => exact fb hc
    | reg rc => cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact fb hc
      | gpr r1 => cases r1 with
        | SP => exact fb hc
        | reg ra => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact fb hc
          | imm cb =>
            by_cases hcond : (isZ (.reg rc) && cb == 0#n) = true
            · replace hc := ite_pos_eq hcond hc
              have ⟨hiz, hcb0⟩ : isZ (.reg rc) = true ∧ (cb == 0#n) = true := by
                simpa [Bool.and_eq_true] using hcond
              by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
              · exact elim_none_eq_some (ite_pos_eq hok hc)
              replace hc := ite_neg_eq hok hc; dsimp (config := { iota := false }) only at hc
              have hn' : n = 32 ∨ n = 64 := by
                by_cases h32 : n = 32
                · exact Or.inl h32
                · by_cases h64 : n = 64
                  · exact Or.inr h64
                  · exfalso; apply hok; simp [h32, h64]
              rcases bind1_some hc with ⟨post, hpost, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              have hpostClean := armCarryPost_unpack .cc d bout post (by
                cases bout with
                | vec vr => exact vr.elim
                | flag cf => cases cf <;> first | exact hpost | exact elim_none_eq_some hpost
                | gpr r => cases r with | SP => exact hpost | reg _ => exact hpost)
              let res : BitVec n := va - vb - BitVec.ofNat n vbin.toNat
              let cflag : Bool := decide (va.toNat < vb.toNat + vbin.toNat)
              refine armCarry_body_wp d bout .cc res cflag hn' post _ hpostClean ⟨rfl, rfl⟩ _ rfl ?_
              have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
                simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa0.2
              have hrc : (s.regs.getXReg rc).toBitVec = BitVec.ofNat 64 vbin.toNat := by
                dsimp only [Machine.PArgHoldsZ] at hpb'
                simp [hiz, AbiGprHolds, get_reg] at hpb'; exact hpb'
              have hvb0 : vb = 0#n := hpb0.symm.trans (beq_iff_eq.mp hcb0)
              exact armCarry_runGprZCinZero_wp true d hn' ra rc va hra hrc
                (by simp [hvb0]) (by simp [hvb0])
            · exact fb (ite_neg_eq hcond hc)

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
  cases code with
  | addc n =>
    rcases pas with ⟨pa, pb, cin, ⟨⟩⟩
    rcases dsts with ⟨pd, cout, ⟨⟩⟩
    rcases vs with ⟨va, vb, vcin, ⟨⟩⟩
    cases hargs with | cons hpa hrest =>
    cases hrest with | cons hpb hrest2 =>
    cases hrest2 with | cons hpc _ =>
    cases pd with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => exact elim_none_eq_some hci
      | reg d =>
        have hga' : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
          hga r (List.mem_append_left _ hr)
        have hgb' : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
          hga r (List.mem_append_right _ (List.mem_append_left _ hr))
        have hgc' : ∀ r ∈ cin.gprs, r ∉ armScratch := fun r hr =>
          hga r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
        refine armFallsTo_of_wp (armWp_mono
          (armAddcOpZ_wp isZ pa pb cin d cout vh hci hga' hgb' hgc' hpa hpb hpc) ?_)
        rintro s' ⟨⟨rvs, rfl, hdh⟩, hm, hfr⟩
        exact ⟨⟨⟨_, hwp, hdh⟩, hm⟩, hfr⟩
  | subb n =>
    rcases pas with ⟨pa, pb, bin, ⟨⟩⟩
    rcases dsts with ⟨pd, bout, ⟨⟩⟩
    rcases vs with ⟨va, vb, vbin, ⟨⟩⟩
    cases hargs with | cons hpa hrest =>
    cases hrest with | cons hpb hrest2 =>
    cases hrest2 with | cons hpc _ =>
    cases pd with
    | vec v => exact v.elim
    | gpr r => cases r with
      | SP => exact elim_none_eq_some hci
      | reg d =>
        have hga' : ∀ r ∈ pa.gprs, r ∉ armScratch := fun r hr =>
          hga r (List.mem_append_left _ hr)
        have hgb' : ∀ r ∈ pb.gprs, r ∉ armScratch := fun r hr =>
          hga r (List.mem_append_right _ (List.mem_append_left _ hr))
        have hgc' : ∀ r ∈ bin.gprs, r ∉ armScratch := fun r hr =>
          hga r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hr)))
        refine armFallsTo_of_wp (armWp_mono
          (armSubbOpZ_wp isZ pa pb bin d bout vh hci hga' hgb' hgc' hpa hpb hpc) ?_)
        rintro s' ⟨⟨rvs, rfl, hdh⟩, hm, hfr⟩
        exact ⟨⟨⟨_, hwp, hdh⟩, hm⟩, hfr⟩
  | _ => exact elim_none_eq_some hci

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

public theorem armTestDirectIns_pure {w : Nat} {pa pb : PArg Reg Empty ArmCond (.bits w)}
    {ci : List Instr} (h : armTestDirectIns w pa pb = some ci) : PureIns 11 ci := by
  dsimp only [armTestDirectIns] at h
  split at h <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

public section
macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (apply armTestDirectIns_pure; assumption))
end

public theorem armTestOp_pureB {w neg pa pb pd c cl}
    (h : armTestOp w neg pa pb pd = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 13) fun _ _ ht => by
    dsimp only [armTestOpIns] at ht; split at ht; · cases ht
    cases pd with
    | vec vr => exact vr.elim
    | flag _ => pure_ins ht
    | gpr r => cases r with
      | SP => cases ht
      | reg _ =>
        cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
        all_goals try cases ‹Reg›
        all_goals try cases ‹Reg›
        all_goals pure_ins ht

private theorem armSelectCondScrIns_pure {scr n cond pa pb d ci scr'}
    (h : armSelectCondScrIns scr n cond pa pb d = some (ci, scr')) : PureIns 9 ci := by
  have ite_peel : ∀ {α : Type} {c : Prop} [Decidable c] {a b r : α} {Q : Prop},
      (if c then a else b) = r → (a = r → Q) → (b = r → Q) → Q := by
    intro _ c _ _ _ _ _ hi ha hb; by_cases hc : c <;> simp only [hc, ↓reduceIte] at hi
    · exact ha hi
    · exact hb hi
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals
    unfold armSelectCondScrIns at h
    dsimp only at h
    (repeat' (apply ite_peel h <;> (clear h; intro h)))
    pure_ins h

private theorem armSelectCondScrIns_pure_fst {scr n cond pa pb d p}
    (h : armSelectCondScrIns scr n cond pa pb d = some p) : PureIns 9 p.1 := by
  rcases p with ⟨_, _⟩; exact armSelectCondScrIns_pure h

local macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (
      first
      | (apply armSelectCondScrIns_pure; assumption)
      | (apply armSelectCondScrIns_pure_fst; assumption)))

private theorem armSelectBoolGprFast?_pure {scr n rc pa pb d ci cl scr'}
    (h : armSelectBoolGprFast? scr n rc pa pb d = some (ci, cl, scr')) : PureIns 2 ci := by
  dsimp only [armSelectBoolGprFast?] at h
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals pure_ins h

public theorem armSelectOpScrIns_pure {scr n pc pa pb d ci cl scr'}
    (h : armSelectOpScrIns scr n pc pa pb d = some (ci, cl, scr')) : PureIns 10 ci := by
  dsimp only [armSelectOpScrIns] at h; split at h; · cases h
  cases pc with
  | vec vr => exact vr.elim
  | imm b => cases b <;> pure_ins h
  | flag _ => pure_ins h
  | gpr r => cases r with
    | SP => simp at h
    | reg rc =>
      dsimp only at h
      cases hfast : armSelectBoolGprFast? scr n rc pa pb d with
      | some res =>
        rw [hfast] at h; rcases Option.some.inj h with rfl
        exact (armSelectBoolGprFast?_pure hfast).mono (by decide)
      | none => rw [hfast] at h; pure_ins h

public theorem armSelectOpIns_pure {n pc pa pb d ci cl}
    (h : armSelectOpIns n pc pa pb d = some (ci, cl)) : PureIns 10 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armSelectOpScrIns_pure h1

private theorem isPureInstr_adds_e_of_imm12 (w : RegWidth) (rd : RegOrZr w) (rn : RegOrSp w)
    {n : Nat} {c : BitVec n} {ei : ExtOrImmReg} (h : armImm12? c = some ei) :
    isPureInstr (armIselInsI (.ADDS_e rd rn ei)) = true :=
  armImm12?_pure h

private theorem isPureInstr_subs_e_of_imm12 (w : RegWidth) (rd : RegOrZr w) (rn : RegOrSp w)
    {n : Nat} {c : BitVec n} {ei : ExtOrImmReg} (h : armImm12? c = some ei) :
    isPureInstr (armIselInsI (.SUBS_e rd rn ei)) = true :=
  armImm12?_pure h

private theorem pureIns_of_zr1 {n : Nat} {tmp : XReg} {w : RegWidth}
    {pa : PArg Reg Empty ArmCond (.bits n)} {m : List Instr}
    {f : List Instr × RegOrZr w → List Instr}
    (h : (armArgInZrIns tmp w pa).bind (fun q => some (f q)) = some m)
    (hf : ∀ ca ra, PureIns 4 ca → PureIns 11 (f (ca, ra))) : PureIns 11 m := by
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, hs⟩
  cases hs; exact hf ca ra (armArgInZrIns_pure ha)

private theorem pureIns_of_zr2 {n : Nat} {w : RegWidth}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {m : List Instr}
    {f : List Instr × RegOrZr w → List Instr × RegOrZr w → List Instr}
    (h : (armArgInZrIns .X16 w pa).bind
      (fun q1 => (armArgInZrIns .X17 w pb).bind (fun q2 => some (f q1 q2))) = some m)
    (hf : ∀ ca ra cb rb, PureIns 4 ca → PureIns 4 cb → PureIns 11 (f (ca, ra) (cb, rb))) :
    PureIns 11 m := by
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨ca, ra⟩, ha, h2⟩
  rcases Option.bind_eq_some_iff.mp h2 with ⟨⟨cb, rb⟩, hb, hs⟩
  cases hs; exact hf ca ra cb rb (armArgInZrIns_pure ha) (armArgInZrIns_pure hb)

public theorem armAddcOpIns_pure {n pa pb cin d cout vh ci cl}
    (h : armAddcOpIns n pa pb cin d cout vh = some (ci, cl)) : PureIns 12 ci := by
  delta armAddcOpIns at h
  by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
  · exact elim_none_eq_some (ite_pos_eq hok h)
  replace h := ite_neg_eq hok h; dsimp (config := { iota := false }) only at h
  rcases bind2_some h with ⟨p, m, hp, hm, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, _⟩
  have hp' : PureIns 1 p := by
    cases cout with
    | vec vr => exact vr.elim
    | flag cf =>
      cases cf <;> first
        | exact elim_none_eq_some hp
        | (cases Option.some.inj hp; exact PureIns.nil)
    | gpr r => cases r with
      | SP => exact elim_none_eq_some hp
      | reg dc =>
        by_cases hdc : (dc == d) = true
        · exact elim_none_eq_some (ite_pos_eq hdc hp)
        · cases Option.some.inj (ite_neg_eq hdc hp); exact PureIns.single rfl
  have hm' : PureIns 11 m := by
    cases cin with
    | vec vr => exact vr.elim
    | flag cf =>
      cases cf <;> first
        | exact elim_none_eq_some hm
        | (refine pureIns_of_zr2 hm fun _ _ _ _ _ _ => ?_; pure_ins)
    | imm b =>
      cases b
      · have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some (ca ++ cb ++ [armIselInsI (.ADDS_s (zr d (armWidthOf n)) ra
              { reg := rb, amount := 0, shift := .LSL })])) = some m → PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              change (match armImm12? cb with | some _ => _ | none => _) = some m at hm
              cases h12 : armImm12? cb with
              | some _ =>
                rw [h12] at hm; cases Option.some.inj hm
                exact (PureIns.single (isPureInstr_adds_e_of_imm12 _ _ _ h12)).mono (by decide)
              | none =>
                rw [h12] at hm; refine pureIns_of_zr1 hm fun _ _ _ => ?_; pure_ins
        | imm ca => cases pb with
          | vec vr => exact vr.elim
          | imm _ => exact hfb hm
          | gpr r2 => cases r2 with
            | SP => exact hfb hm
            | reg _ =>
              change (match armImm12? ca with | some _ => _ | none => _) = some m at hm
              cases h12 : armImm12? ca with
              | some _ =>
                rw [h12] at hm; cases Option.some.inj hm
                exact (PureIns.single (isPureInstr_adds_e_of_imm12 _ _ _ h12)).mono (by decide)
              | none =>
                rw [h12] at hm; refine pureIns_of_zr1 hm fun _ _ _ => ?_; pure_ins
      · have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                    { reg := xzr .W32, amount := 0, shift := .LSL })] ++
              ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m →
            PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              by_cases hz : (cb == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
        | imm ca => cases pb with
          | vec vr => exact vr.elim
          | imm _ => exact hfb hm
          | gpr r2 => cases r2 with
            | SP => exact hfb hm
            | reg _ =>
              by_cases hz : (ca == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
    | gpr r => cases r with
      | SP => exact elim_none_eq_some hm
      | reg rc =>
        have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.AND_i (.low (.reg .X16) .W32) (zr rc .W32) (.int64 1)),
                   armIselInsI (.SUBS_e (xzr .W32) (.low (.reg .X16) .W32)
                     (.imm { imm := .int64 1, shift := .S0 }))] ++
              ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m →
            PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              by_cases hz : (cb == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
        | imm ca => cases pb with
          | vec vr => exact vr.elim
          | imm _ => exact hfb hm
          | gpr r2 => cases r2 with
            | SP => exact hfb hm
            | reg _ =>
              by_cases hz : (ca == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
  exact hm'.append hp'

public theorem armSubbOpIns_pure {n pa pb bin d bout vh ci cl}
    (h : armSubbOpIns n pa pb bin d bout vh = some (ci, cl)) : PureIns 12 ci := by
  delta armSubbOpIns at h
  by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
  · exact elim_none_eq_some (ite_pos_eq hok h)
  replace h := ite_neg_eq hok h; dsimp (config := { iota := false }) only at h
  rcases bind2_some h with ⟨p, m, hp, hm, hpair⟩
  rcases Prod.mk.inj hpair with ⟨rfl, _⟩
  have hp' : PureIns 1 p := by
    cases bout with
    | vec vr => exact vr.elim
    | flag cf =>
      cases cf <;> first
        | exact elim_none_eq_some hp
        | (cases Option.some.inj hp; exact PureIns.nil)
    | gpr r => cases r with
      | SP => exact elim_none_eq_some hp
      | reg dc =>
        by_cases hdc : (dc == d) = true
        · exact elim_none_eq_some (ite_pos_eq hdc hp)
        · cases Option.some.inj (ite_neg_eq hdc hp); exact PureIns.single rfl
  have hm' : PureIns 11 m := by
    cases bin with
    | vec vr => exact vr.elim
    | flag cf =>
      cases cf <;> first
        | exact elim_none_eq_some hm
        | (refine pureIns_of_zr2 hm fun _ _ _ _ _ _ => ?_; pure_ins)
    | imm b =>
      cases b
      · have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some (ca ++ cb ++ [armIselInsI (.SUBS_s (zr d (armWidthOf n)) ra
              { reg := rb, amount := 0, shift := .LSL })])) = some m → PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | imm _ => exact hfb hm
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              change (match armImm12? cb with | some _ => _ | none => _) = some m at hm
              cases h12 : armImm12? cb with
              | some _ =>
                rw [h12] at hm; cases Option.some.inj hm
                exact (PureIns.single (isPureInstr_subs_e_of_imm12 _ _ _ h12)).mono (by decide)
              | none =>
                rw [h12] at hm; refine pureIns_of_zr1 hm fun _ _ _ => ?_; pure_ins
      · have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
                    { reg := xzr .W32, amount := 0, shift := .LSL })] ++
              ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) = some m →
            PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | imm _ => exact hfb hm
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              by_cases hz : (cb == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
    | gpr r => cases r with
      | SP => exact elim_none_eq_some hm
      | reg rc =>
        have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.SUBS_s (xzr .W32) (xzr .W32)
                    { reg := zr rc .W32, amount := Int64.ofNat 31, shift := .LSL })] ++
              ca ++ cb ++ [armIselInsI (.SBCS (zr d (armWidthOf n)) ra rb)])) = some m →
            PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | imm _ => exact hfb hm
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              by_cases hz : (cb == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
  exact hm'.append hp'

public theorem armAddcOpZIns_pure {isZ n pa pb cin d cout vh ci cl}
    (h : armAddcOpZIns isZ n pa pb cin d cout vh = some (ci, cl)) : PureIns 12 ci := by
  delta armAddcOpZIns at h
  cases cin with
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact armAddcOpIns_pure h
  | gpr r => cases r with
    | SP => exact armAddcOpIns_pure h
    | reg rc =>
      by_cases hnz : (!isZ (.reg rc)) = true
      · exact armAddcOpIns_pure (ite_pos_eq hnz h)
      replace h := ite_neg_eq hnz h
      by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
      · exact elim_none_eq_some (ite_pos_eq hok h)
      replace h := ite_neg_eq hok h; dsimp (config := { iota := false }) only at h
      rcases bind2_some h with ⟨p, m, hp, hm, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, _⟩
      have hp' : PureIns 1 p := by
        cases cout with
        | vec vr => exact vr.elim
        | flag cf =>
          cases cf <;> first
            | exact elim_none_eq_some hp
            | (cases Option.some.inj hp; exact PureIns.nil)
        | gpr r => cases r with
          | SP => exact elim_none_eq_some hp
          | reg dc =>
            by_cases hdc : (dc == d) = true
            · exact elim_none_eq_some (ite_pos_eq hdc hp)
            · cases Option.some.inj (ite_neg_eq hdc hp); exact PureIns.single rfl
      have hm' : PureIns 11 m := by
        have hfb : (do
            let (ca, ra) ← armArgInZrIns .X16 (armWidthOf n) pa
            let (cb, rb) ← armArgInZrIns .X17 (armWidthOf n) pb
            some ([armIselInsI (.SUBS_e (xzr .W32) (.low (.reg rc) .W32)
                    (.imm { imm := .int64 1, shift := .S0 }))] ++
              ca ++ cb ++ [armIselInsI (.ADCS (zr d (armWidthOf n)) ra rb)])) = some m →
            PureIns 11 m :=
          fun h0 => pureIns_of_zr2 h0 fun _ _ _ _ _ _ => by pure_ins
        cases pa with
        | vec vr => exact vr.elim
        | gpr r1 => cases r1 with
          | SP => exact hfb hm
          | reg _ => cases pb with
            | vec vr => exact vr.elim
            | gpr _ => exact hfb hm
            | imm cb =>
              by_cases hz : (cb == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
        | imm ca => cases pb with
          | vec vr => exact vr.elim
          | imm _ => exact hfb hm
          | gpr r2 => cases r2 with
            | SP => exact hfb hm
            | reg _ =>
              by_cases hz : (ca == 0#n) = true
              · cases Option.some.inj (ite_pos_eq hz hm); pure_ins
              · refine pureIns_of_zr1 (ite_neg_eq hz hm) fun _ _ _ => ?_; pure_ins
      exact hm'.append hp'

public theorem armSubbOpZIns_pure {isZ n pa pb bin d bout vh ci cl}
    (h : armSubbOpZIns isZ n pa pb bin d bout vh = some (ci, cl)) : PureIns 12 ci := by
  delta armSubbOpZIns at h
  cases bin with
  | vec vr => exact vr.elim
  | flag _ | imm _ => exact armSubbOpIns_pure h
  | gpr r => cases r with
    | SP => exact armSubbOpIns_pure h
    | reg rc => cases pa with
      | vec vr => exact vr.elim
      | imm _ => exact armSubbOpIns_pure h
      | gpr r1 => cases r1 with
        | SP => exact armSubbOpIns_pure h
        | reg _ => cases pb with
          | vec vr => exact vr.elim
          | gpr _ => exact armSubbOpIns_pure h
          | imm cb =>
            by_cases hcond : (isZ (.reg rc) && cb == 0#n) = true
            · replace h := ite_pos_eq hcond h
              by_cases hok : (!(n == 32 || n == 64) || vh != .default) = true
              · exact elim_none_eq_some (ite_pos_eq hok h)
              replace h := ite_neg_eq hok h; dsimp (config := { iota := false }) only at h
              rcases bind1_some h with ⟨p, hp, hpair⟩
              rcases Prod.mk.inj hpair with ⟨rfl, _⟩
              have hp' : PureIns 1 p := by
                cases bout with
                | vec vr => exact vr.elim
                | flag cf =>
                  cases cf <;> first
                    | exact elim_none_eq_some hp
                    | (cases Option.some.inj hp; exact PureIns.nil)
                | gpr r => cases r with
                  | SP => exact elim_none_eq_some hp
                  | reg dc =>
                    by_cases hdc : (dc == d) = true
                    · exact elim_none_eq_some (ite_pos_eq hdc hp)
                    · cases Option.some.inj (ite_neg_eq hdc hp); exact PureIns.single rfl
              exact ((PureIns.single rfl).append hp').mono (by decide)
            · exact armSubbOpIns_pure (ite_neg_eq hcond h)

public theorem armOpZ_pureB {isZ sig rs} {code : OpCode sig rs} {pas dsts vh c cl}
    (h : armOpZ isZ code pas dsts vh = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h (n := 12) fun _ _ hz => by
    cases code with
    | addc _ =>
      rcases pas with ⟨_, _, _, ⟨⟩⟩; rcases dsts with ⟨pd, _, ⟨⟩⟩
      cases pd with
      | vec v => exact v.elim
      | gpr r => cases r with
        | SP => exact elim_none_eq_some hz
        | reg _ => exact armAddcOpZIns_pure hz
    | subb _ =>
      rcases pas with ⟨_, _, _, ⟨⟩⟩; rcases dsts with ⟨pd, _, ⟨⟩⟩
      cases pd with
      | vec v => exact v.elim
      | gpr r => cases r with
        | SP => exact elim_none_eq_some hz
        | reg _ => exact armSubbOpZIns_pure hz
    | _ => exact elim_none_eq_some hz

end LeanQbe.T.Arm64
