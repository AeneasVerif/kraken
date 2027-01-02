module

public import LeanQbe.T.Arm64.IselLemmas30a

/-!
# AArch64 Scalar Instruction Selection Proofs — Part 3.0 (`armCmpOp`)

Weakest-precondition correctness for `armCmpOp` and `PureIns` bounds for division/compare ops,
re-exporting `LeanQbe.T.Arm64.IselLemmas30a`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open LeanQbe.T Kraken.AArch64

private theorem armImm12_toNat_lt {n : Nat} {c : BitVec n} {ei : ExtOrImmReg}
    (h : armImm12? c = some ei) : c.toNat < 16777216 := by
  dsimp only [armImm12?] at h
  split at h
  · rename_i hlt; have := Nat.blt_eq.mp hlt; omega
  · split at h
    · rename_i hand; simp only [Bool.and_eq_true, Nat.blt_eq] at hand; exact hand.1
    · cases h

theorem adds_eq_subs_neg {w : Nat} (hw : 32 ≤ w) (x k : BitVec w)
    (hk0 : k ≠ 0#w) (hklt : k.toNat < 16777216) :
    StatusFlags.adds (x + k) x k = StatusFlags.subs (x - (-k)) x (-k) := by
  have hpow : 16777216 < 2 ^ (w - 1) := by
    have : 2 ^ 31 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 16777216 < 2 ^ 31 := by decide
    omega
  have hxlt := x.isLt
  have hkpos : 0 < k.toNat := by
    rcases Nat.eq_zero_or_pos k.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hk0
    · exact h
  have hpoww : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have hw1 : (w - 1) + 1 = w := by omega
    calc 2 ^ w = 2 ^ ((w - 1) + 1) := by rw [hw1]
      _ = 2 * 2 ^ (w - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hres : x + k = x - (-k) := by rw [BitVec.sub_neg]
  have hnknat : (-k).toNat = 2 ^ w - k.toNat := by
    rw [BitVec.toNat_neg]; exact Nat.mod_eq_of_lt (by omega)
  have hc : ((x + k).unsigned != x.unsigned + k.unsigned) =
      ((x - (-k)).unsigned == x.unsigned - (-k).unsigned) := by
    rw [← hres]; simp only [BitVec.unsigned, BitVec.toNat_add]
    by_cases hsum : x.toNat + k.toNat < 2 ^ w
    · have hm : (x.toNat + k.toNat) % 2 ^ w = x.toNat + k.toNat := Nat.mod_eq_of_lt hsum
      rw [hm, hnknat]
      have hb1 : (((x.toNat + k.toNat : Nat) : Int) != (x.toNat : Int) + (k.toNat : Int)) =
          false := by simp
      have hb2 : (((x.toNat + k.toNat : Nat) : Int) ==
          (x.toNat : Int) - ((2 ^ w - k.toNat : Nat) : Int)) = false :=
        beq_false_of_ne (by omega)
      exact hb1.trans hb2.symm
    · have hq : 2 ^ w ≤ x.toNat + k.toNat := by omega
      have hm : (x.toNat + k.toNat) % 2 ^ w = x.toNat + k.toNat - 2 ^ w := by
        rw [Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega)]
      rw [hm, hnknat]
      have hb1 : (((x.toNat + k.toNat - 2 ^ w : Nat) : Int) !=
          (x.toNat : Int) + (k.toNat : Int)) = true := bne_iff_ne.mpr (by omega)
      have hb2 : (((x.toNat + k.toNat - 2 ^ w : Nat) : Int) ==
          (x.toNat : Int) - ((2 ^ w - k.toNat : Nat) : Int)) = true := beq_iff_eq.mpr (by omega)
      exact hb1.trans hb2.symm
  have hksgn : k.signed = (k.toNat : Int) := by
    simp only [BitVec.signed, BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hnksgn : (-k).signed = -(k.toNat : Int) := by
    simp only [BitVec.signed, BitVec.toInt_eq_toNat_cond, hnknat]; split <;> omega
  have hv : ((x + k).signed != x.signed + k.signed) =
      ((x - (-k)).signed != x.signed - (-k).signed) := by
    rw [← hres, hksgn, hnksgn,
      show x.signed - -(k.toNat : Int) = x.signed + (k.toNat : Int) by omega]
  simp only [StatusFlags.adds, StatusFlags.subs, StatusFlags.from_result]
  rw [hc, hv, hres]

private theorem armSubsImm_wp [Host] {n : Nat} (hn : n ≤ 64) (w : RegWidth) (rx : XReg)
    (imm : BitVec n) (ei : ExtOrImmReg) (hei : armImm12? imm = some ei) (s : MachineData) :
    _root_.Program.wp [ins (.SUBS_e (xzr w) (.low (.reg rx) w) ei)]
      (fun s' => s' =
        { s with
          status := StatusFlags.subs
            ((s.regs.getXReg rx).toBitVec.setWidth w.bits - imm.setWidth w.bits)
            ((s.regs.getXReg rx).toBitVec.setWidth w.bits) (imm.setWidth w.bits) })
      (fun _ _ => False) s := by
  refine armDirFallsTo_wp fun {_} p next jmp Q hk => ?_
  have himm := armImm12_some hn hei w p s.regs
  dsimp only [ExtOrImmReg.interp] at himm
  cases w <;>
    (simp only [t_step_simp, Reg64s.setRegOrZr_xzr] at himm ⊢
     rw [himm]
     exact hk _ (by simp [RegWidth.bits, MemWidth.bits]))

private theorem armAddsImm_wp [Host] {n : Nat} (hn : n ≤ 64) (w : RegWidth) (rx : XReg)
    (imm : BitVec n) (ei : ExtOrImmReg) (hei : armImm12? imm = some ei) (s : MachineData) :
    _root_.Program.wp [ins (.ADDS_e (xzr w) (.low (.reg rx) w) ei)]
      (fun s' => s' =
        { s with
          status := StatusFlags.adds
            ((s.regs.getXReg rx).toBitVec.setWidth w.bits + imm.setWidth w.bits)
            ((s.regs.getXReg rx).toBitVec.setWidth w.bits) (imm.setWidth w.bits) })
      (fun _ _ => False) s := by
  refine armDirFallsTo_wp fun {_} p next jmp Q hk => ?_
  have himm := armImm12_some hn hei w p s.regs
  dsimp only [ExtOrImmReg.interp] at himm
  cases w <;>
    (simp only [t_step_simp, Reg64s.setRegOrZr_xzr] at himm ⊢
     rw [himm]
     exact hk _ (by simp [RegWidth.bits, MemWidth.bits]))

theorem armCmpImm_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64) (w : RegWidth)
    (hw : w.bits = n) (rx : XReg) (imm : BitVec n) {cmp : List Instr}
    (hc : armCmpImmIns? w rx imm = some cmp) (s : MachineData) :
    _root_.Program.wp (emitClean cmp)
      (fun sx =>
        sx.status = StatusFlags.subs
          ((s.regs.getXReg rx).toBitVec.setWidth n - imm)
          ((s.regs.getXReg rx).toBitVec.setWidth n) imm ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
  have hw32 : 32 ≤ w.bits := by rw [hw]; rcases hn with rfl | rfl <;> decide
  dsimp only [armCmpImmIns?] at hc
  cases himm : armImm12? imm with
  | some ei =>
    simp only [himm, Option.some.injEq] at hc
    subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armSubsImm_wp hn64 w rx imm ei himm s) ?_
    rintro s₁ rfl
    refine ⟨?_, rfl, armFrame_nzcv fun _ _ => rfl⟩
    cases w <;> simp only [RegWidth.bits, MemWidth.bits] at hw <;> subst hw <;>
      simp [BitVec.setWidth_eq]
  | none =>
    simp only [himm] at hc
    split at hc
    · cases hc
    · rename_i hne0
      have himm0 : imm ≠ 0#n := fun e => hne0 (beq_iff_eq.mpr e)
      have hnimm0 : -imm ≠ 0#n := fun h => himm0 (by simpa using congrArg (- ·) h)
      cases hni : armImm12? (-imm) with
      | none => simp [hni] at hc
      | some ei =>
        simp only [hni, Option.some.injEq] at hc
        subst hc
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armAddsImm_wp hn64 w rx (-imm) ei hni s) ?_
        rintro s₁ rfl
        refine ⟨?_, rfl, armFrame_nzcv fun _ _ => rfl⟩
        have hlt : (-imm).toNat < 16777216 := armImm12_toNat_lt hni
        cases w <;> simp only [RegWidth.bits, MemWidth.bits] at hw <;> subst hw <;>
          simp only [BitVec.setWidth_eq] <;>
          rw [adds_eq_subs_neg (by decide) _ _ hnimm0 hlt, BitVec.neg_neg]

theorem armCmpImm_regs_wp [Host] {n : Nat} (hn : n = 32 ∨ n = 64) (w : RegWidth)
    (hw : w.bits = n) (rx : XReg) (imm : BitVec n) {cmp : List Instr}
    (hc : armCmpImmIns? w rx imm = some cmp) (s : MachineData) :
    _root_.Program.wp (emitClean cmp)
      (fun sx =>
        sx.regs = s.regs ∧
        sx.status = StatusFlags.subs
          ((s.regs.getXReg rx).toBitVec.setWidth n - imm)
          ((s.regs.getXReg rx).toBitVec.setWidth n) imm ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV)
      (fun _ _ => False) s := by
  have hn64 : n ≤ 64 := by rcases hn with rfl | rfl <;> decide
  dsimp only [armCmpImmIns?] at hc
  cases himm : armImm12? imm with
  | some ei =>
    simp only [himm, Option.some.injEq] at hc; subst hc
    simp only [emitClean_cons, emitClean_nil]
    refine armWp_mono (armSubsImm_wp hn64 w rx imm ei himm s) ?_
    rintro s₁ rfl
    refine ⟨rfl, ?_, rfl, armFrame_nzcv fun _ _ => rfl⟩
    cases w <;> simp only [RegWidth.bits, MemWidth.bits] at hw <;> subst hw <;>
      simp [BitVec.setWidth_eq]
  | none =>
    simp only [himm] at hc; split at hc
    · cases hc
    · rename_i hne0
      have himm0 : imm ≠ 0#n := fun e => hne0 (beq_iff_eq.mpr e)
      have hnimm0 : -imm ≠ 0#n := fun h => himm0 (by simpa using congrArg (- ·) h)
      cases hni : armImm12? (-imm) with
      | none => simp [hni] at hc
      | some ei =>
        simp only [hni, Option.some.injEq] at hc; subst hc
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armAddsImm_wp hn64 w rx (-imm) ei hni s) ?_
        rintro s₁ rfl
        refine ⟨rfl, ?_, rfl, armFrame_nzcv fun _ _ => rfl⟩
        have hlt : (-imm).toNat < 16777216 := armImm12_toNat_lt hni
        cases w <;> simp only [RegWidth.bits, MemWidth.bits] at hw <;> subst hw <;>
          simp only [BitVec.setWidth_eq] <;>
          rw [adds_eq_subs_neg (by decide) _ _ hnimm0 hlt, BitVec.neg_neg]

theorem subword_and_eq_zero {n : Nat} (hn : n ≤ 32) {x : BitVec 32} {va cy : BitVec n}
    (hx : x.setWidth n = va) :
    ((x &&& cy.setWidth 32) == 0#32) = ((va &&& cy) == 0#n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h32 : i < 32 := Nat.lt_of_lt_of_le hi hn
    have hb := congrArg (fun z => z.getLsbD i) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, h32, decide_true, Bool.true_and,
      BitVec.getLsbD_zero] at hb
    have hxi : x.getLsbD i = va.getLsbD i := by
      rw [← hx, BitVec.getLsbD_setWidth]; simp [hi]
    rw [BitVec.getLsbD_and, ← hxi, BitVec.getLsbD_zero]
    exact hb
  · intro h0; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_zero]
    by_cases hin : i < n
    · have hb := congrArg (fun z => z.getLsbD i) h0
      have hxi : x.getLsbD i = va.getLsbD i := by
        rw [← hx, BitVec.getLsbD_setWidth]; simp [hin]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hb
      rw [hxi]; exact hb
    · have hc : cy.getLsbD i = false := by
        cases h : cy.getLsbD i; rfl; exact absurd (BitVec.lt_of_getLsbD h) hin
      rw [hc, Bool.and_false]

theorem testCond_eq_of_z {w n : Nat} (neg : Bool) (r1 : BitVec w) (r2 : BitVec n)
    (hz : (r1 == 0#w) = (r2 == 0#n)) :
    (if neg then ArmCond.ne else ArmCond.eq).interp
        (StatusFlags.from_result r1 { c := false, v := false }) =
      (if neg then CmpOp.ne else CmpOp.eq).evalBits r2 0#n := by
  have hzd : (r1 == 0#w) = decide (r2 = 0#n) := by
    cases h1 : (r1 == 0#w) <;> cases h2 : (r2 == 0#n) <;> simp_all [beq_iff_eq]
  cases neg <;>
    dsimp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp,
      StatusFlags.from_result, CmpOp.evalBits] <;>
    simp [BitVec.zero, hzd]

theorem armAndsImm_wp [Host] (w : RegWidth) (rx : XReg) (c64 : BitVec 64)
    (s : MachineData) :
    _root_.Program.wp
      [ins (.ANDS_i (xzr w) (zr rx w) (.int64 (Int64.ofBitVec c64)))]
      (fun s' => s' = { s with
        status := StatusFlags.from_result
          ((s.regs.getXReg rx).toBitVec.setWidth w.bits &&& c64.setWidth w.bits)
          { c := false, v := false } })
      (fun _ _ => False) s :=
  armDirFallsTo_wp fun {_} p next jmp Q hk => by
    cases w <;>
      (simp only [t_step_simp, Reg64s.setRegOrZr_xzr, ConstExpr.interp!]
       rw [int64_toInt_ofBitVec_setWidth]
       exact hk _ rfl)


theorem abiGprHolds_bool_01' {v : BitVec 64} {b : Bool}
    (h : v = BitVec.ofNat 64 b.toNat) : AbiGprHolds v .bool b := by
  cases b <;> simp [AbiGprHolds, h]

private theorem armZeroAndsFinishScr_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16) (o : CmpOp)
    (neg : Bool) (rx : XReg) (dst : PDst Reg Empty ArmCond .bool)
    {scr : List (Reg × BitVec 64)} {vr : BitVec n} {c : List Instr} {clob : FlagMask}
    {s : MachineData}
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hscr : ScrOk armMach armScratch scr s)
    (hev : o.evalBits vr 0#n = (if neg then CmpOp.ne else CmpOp.eq).evalBits vr 0#n)
    (hfin : (match dst with
      | .flag cf =>
        if cf == (if neg then ArmCond.ne else ArmCond.eq) then
          some ([armIselInsI (.ANDS_i (xzr .W32) (zr rx .W32)
            (.int64 (if n == 8 then 0xFF else 0xFFFF)))], maskNZCV)
        else none
      | .gpr (.reg d) =>
        some ([armIselInsI (.ANDS_i (xzr .W32) (zr rx .W32)
            (.int64 (if n == 8 then 0xFF else 0xFFFF))),
          armCset64I d (if neg then ArmCond.ne else ArmCond.eq)], maskNZCV)
      | .gpr .SP | .vec _ => none) = some (c, clob))
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits vr 0#n) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits vr 0#n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch) [] clob ∧
      ScrOk armMach armScratch scr s' ∧
      s'.regs.getXReg .X16 = s.regs.getXReg .X16) (fun _ _ => False) s := by
  have ands816_wp :
      let c64 : BitVec 64 := BitVec.ofNat 64 (if n == 8 then 0xFF else 0xFFFF)
      _root_.Program.wp
        [ins (.ANDS_i (xzr .W32) (zr rx .W32) (.int64 (if n == 8 then 0xFF else 0xFFFF)))]
        (fun s' => (if neg then ArmCond.ne else ArmCond.eq).interp s'.status =
            (if neg then CmpOp.ne else CmpOp.eq).evalBits vr 0#n ∧
          s'.dmem = s.dmem ∧
          armMach.Frame armCondReads s s' armScratch [] maskNZCV ∧
          ScrOk armMach armScratch scr s' ∧
          s'.regs = s.regs)
        (fun _ _ => False) s := by
    intro c64
    have hc64 : (if n == 8 then (0xFF : Int64) else 0xFFFF) = Int64.ofBitVec c64 := by
      rcases hn' with rfl | rfl <;> rfl
    rw [hc64]
    refine armWp_mono (armAndsImm_wp .W32 rx c64 s) ?_
    rintro sx rfl
    refine ⟨?_, rfl, armFrame_nzcv fun _ _ => rfl, scrOk_of_keeps hscr fun _ _ => rfl, rfl⟩
    have hmask : c64.setWidth 32 = (~~~0#n).setWidth 32 := by
      rcases hn' with rfl | rfl <;> rfl
    have hrx32 : ((s.regs.getXReg rx).toBitVec.setWidth 32).setWidth n = vr := by
      rwa [BitVec.setWidth_setWidth_of_le _ (by rcases hn' with rfl | rfl <;> decide)]
    have hz : ((s.regs.getXReg rx).toBitVec.setWidth 32 &&& c64.setWidth 32 == 0#32) =
        (vr == 0#n) := by
      rw [hmask, subword_and_eq_zero (by rcases hn' with rfl | rfl <;> decide) hrx32]
      have hand : vr &&& ~~~0#n = vr := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hand]
    simpa [RegWidth.bits, MemWidth.bits] using testCond_eq_of_z neg _ vr hz
  cases dst with
  | vec vr' => exact vr'.elim
  | flag cf =>
    dsimp only at hfin
    by_cases heqc : (cf == (if neg then ArmCond.ne else ArmCond.eq)) = true
    · simp only [heqc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hfin
      rcases hfin with ⟨rfl, rfl⟩
      have hcf : cf = (if neg then ArmCond.ne else ArmCond.eq) := by
        cases cf <;> cases neg <;> first | rfl | exact absurd heqc (by decide)
      subst hcf
      simp only [emitClean_cons, emitClean_nil]
      refine armWp_mono ands816_wp ?_
      rintro sx ⟨hcc, hdm, hfr, hsc, hregs⟩
      refine ⟨?_, (fun _ h => by cases h), hdm, hfr, hsc, congrArg (fun r => r.getXReg .X16) hregs⟩
      simpa [Machine.PDstHolds, hev] using hcc
    · simp only [heqc, Bool.false_eq_true, ↓reduceIte] at hfin; cases hfin
  | gpr r => cases r with | SP => cases hfin | reg d =>
    rcases Option.some.inj hfin with ⟨rfl, rfl⟩
    simp only [emitClean_cons, emitClean_nil]
    have hdScr : XRegOrSp.reg d ∉ armScratch := hd (.reg d) (by simp [tupDstGprs])
    have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hdScr).1.symm
    refine armWp_cons ands816_wp ?_
    rintro sx ⟨hcc, hdm, hfr, hsc, hregs⟩
    refine armWp_mono (armCset64_wp d (if neg then .ne else .eq) sx) ?_
    rintro sy rfl
    refine ⟨?_, ?_, hdm, armFrame_nzcv fun r hr => ?_, scrOk_wr_nonScr hsc hdScr,
      (Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm).trans
        (congrArg (fun r => r.getXReg .X16) hregs)⟩
    · simp only [Machine.PDstHolds, GprHolds, get_wr_same, hcc, hev]
      cases (if neg then CmpOp.ne else CmpOp.eq).evalBits vr 0#n <;> rfl
    · intro rd hrd; cases hrd
      exact abiGprHolds_bool_01' (by simp [get_wr_same, hcc, hev])
    · have hne : r ≠ .reg d ∧ r ∉ armScratch :=
        ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
      rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2

private theorem armZeroCmpScr_wp [Host] {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (o : CmpOp) (rx : XReg) (dst : PDst Reg Empty ArmCond .bool)
    {scr : List (Reg × BitVec 64)} {vr : BitVec n} {c : List Instr} {clob : FlagMask}
    {s : MachineData}
    (hc : armZeroCmpIns? o n rx dst = some (c, clob))
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits vr 0#n) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits vr 0#n)) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch) [] clob ∧
      ScrOk armMach armScratch scr s' ∧
      s'.regs.getXReg .X16 = s.regs.getXReg .X16) (fun _ _ => False) s := by
  have hnw := mem_armWidths_le_armWidth hn
  have hn0 : 0 < n := by rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> decide
  have sltBitEq : ((s.regs.getXReg rx).toBitVec.setWidth (armWidthOf n).bits).getLsbD (n - 1) =
      vr.slt 0#n := by
    have hnltw : n - 1 < (armWidthOf n).bits := by omega
    rw [← hrx, BitVec.getLsbD_setWidth]
    have hbit : vr.slt 0#n = vr.msb := by
      simp only [BitVec.slt, BitVec.toInt_eq_msb_cond, BitVec.msb_zero, BitVec.toNat_zero,
        Bool.false_eq_true, ↓reduceIte]
      have hlt : (vr.toNat : Int) < (2 : Int) ^ n := by exact_mod_cast vr.isLt
      have h0 : (0 : Int) ≤ vr.toNat := Int.natCast_nonneg _
      cases hv : vr.msb <;> simp <;> try omega
    rw [← hrx] at hbit
    rw [hbit, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
    simp [show n - 1 < n by omega, hnltw]
  cases o with
  | slt =>
    cases dst with
    | vec vr' => exact vr'.elim
    | flag _ => dsimp only [armZeroCmpIns?] at hc; cases hc
    | gpr r => cases r with
      | SP => dsimp only [armZeroCmpIns?] at hc; cases hc
      | reg d =>
        dsimp only [armZeroCmpIns?] at hc; rcases Option.some.inj hc with ⟨rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hdScr : XRegOrSp.reg d ∉ armScratch := hd (.reg d) (by simp [tupDstGprs])
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl
        all_goals
          (refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
             simp only [armWidthOf, t_step_simp]
             rw [evalUBFM_bit _ (by decide)]; exact hk _ rfl) ?_
           rintro s' rfl
           refine ⟨?_, ?_, rfl, frame_wr d _ List.mem_cons_self maskNone,
             scrOk_wr_nonScr hscr hdScr,
             Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hdScr).1⟩
           · simp only [Machine.PDstHolds, GprHolds, get_wr_same, RegWidth.bits, MemWidth.bits]
             have heval : CmpOp.slt.evalBits vr 0#_ = vr.slt 0#_ := rfl
             rw [heval, ← sltBitEq]; simp only [armWidthOf, RegWidth.bits, MemWidth.bits]
             cases ((s.regs.getXReg rx).toBitVec.setWidth _).getLsbD _ <;> decide
           · intro rd hrd; cases hrd
             have heval : CmpOp.slt.evalBits vr 0#_ = vr.slt 0#_ := rfl
             rw [heval, ← sltBitEq]
             refine abiGprHolds_bool_01' ?_
             simp only [get_wr_same, armWidthOf, RegWidth.bits, MemWidth.bits]
             cases ((s.regs.getXReg rx).toBitVec.setWidth _).getLsbD _ <;> decide)
  | sge =>
    cases dst with
    | vec vr' => exact vr'.elim
    | flag _ => dsimp only [armZeroCmpIns?] at hc; cases hc
    | gpr r => cases r with
      | SP => dsimp only [armZeroCmpIns?] at hc; cases hc
      | reg d =>
        dsimp only [armZeroCmpIns?] at hc; split at hc
        · rename_i hn816
          have hn' : n = 8 ∨ n = 16 := by
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
          rcases Option.some.inj hc with ⟨rfl, rfl⟩
          simp only [emitClean_cons, emitClean_nil]
          have hdScr : XRegOrSp.reg d ∉ armScratch := hd (.reg d) (by simp [tupDstGprs])
          have hw32 : armWidthOf n = .W32 := by rcases hn' with rfl | rfl <;> rfl
          have hsge : CmpOp.sge.evalBits vr 0#n = !(vr.slt 0#n) := by
            simp only [CmpOp.evalBits, BitVec.sle, BitVec.slt]
            by_cases hlt : vr.toInt < (0#n).toInt
            · simp only [hlt, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
            · simp only [hlt, decide_false, Bool.not_false, decide_eq_true_eq]; omega
          have hbit32 : ((s.regs.getXReg rx).toBitVec.setWidth 32).getLsbD (n - 1) =
              vr.slt 0#n := by
            simpa [hw32] using sltBitEq
          refine armWp_cons (armDirFallsTo_wp (Q := fun s' => s' = wr s d
              ((BitVec.ofNat 32
                (((s.regs.getXReg rx).toBitVec.setWidth 32).getLsbD (n - 1)).toNat).setWidth 64))
            fun {_} p next jmp Q hk => by
              simp only [t_step_simp]
              rw [evalUBFM_bit _ (by rcases hn' with rfl | rfl <;> decide)]
              exact hk _ rfl) ?_
          rintro s₁ rfl
          refine armWp_mono (armDirFallsTo_wp (Q := fun s₂ => s₂ = wr (wr s d
              ((BitVec.ofNat 32 (((s.regs.getXReg rx).toBitVec.setWidth 32).getLsbD
                (n - 1)).toNat).setWidth 64)) d
              ((BitVec.ofNat 32 (((s.regs.getXReg rx).toBitVec.setWidth 32).getLsbD
                (n - 1)).toNat ^^^ 1#32).setWidth 64))
            fun {_} p next jmp Q hk => by
              simp only [t_step_simp, ConstExpr.interp!, Reg64s.setRegOrSp, Reg64s.setRegOrSp64,
                RegWidth.bits, MemWidth.bits, Reg64s.getXReg_setXReg_same,
                BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
                show BitVec.ofInt 32 (Int64.toInt 1) = 1#32 from rfl]
              exact hk _ rfl) ?_
          rintro s₂ rfl; rw [wr_wr_same]
          refine ⟨?_, ?_, rfl, frame_wr d _ List.mem_cons_self maskNone,
            scrOk_wr_nonScr hscr hdScr,
            Reg64s.getXReg_setXReg_of_ne _ _ _ _ (xreg_ne_scratch_of_not_mem hdScr).1⟩
          · simp only [Machine.PDstHolds, GprHolds, get_wr_same, hsge, ← hbit32]
            cases ((s.regs.getXReg rx).toBitVec.setWidth 32).getLsbD (n - 1) <;> decide
          · intro rd hrd; cases hrd; refine abiGprHolds_bool_01' ?_
            simp only [get_wr_same, hsge, ← hbit32]
            cases ((s.regs.getXReg rx).toBitVec.setWidth 32).getLsbD (n - 1) <;> decide
        · cases hc
  | eq =>
    dsimp only [armZeroCmpIns?] at hc; split at hc
    · rename_i hn816
      have hn' : n = 8 ∨ n = 16 := by
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
      dsimp only [armCmpCond] at hc
      exact armZeroAndsFinishScr_wp hn' .eq false rx dst hrx hscr rfl hc hd
    · cases hc
  | ne =>
    dsimp only [armZeroCmpIns?] at hc; split at hc
    · rename_i hn816
      have hn' : n = 8 ∨ n = 16 := by
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
      dsimp only [armCmpCond] at hc
      exact armZeroAndsFinishScr_wp hn' .ne true rx dst hrx hscr rfl hc hd
    · cases hc
  | ule =>
    cases dst with
    | vec vr' => exact vr'.elim
    | flag _ => dsimp only [armZeroCmpIns?] at hc; cases hc
    | gpr r => cases r with
      | SP => dsimp only [armZeroCmpIns?] at hc; cases hc
      | reg d =>
        dsimp only [armZeroCmpIns?] at hc; split at hc
        · rename_i hn816
          have hn' : n = 8 ∨ n = 16 := by
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
          have hev : CmpOp.ule.evalBits vr 0#n = CmpOp.eq.evalBits vr 0#n := by
            simp only [CmpOp.evalBits, BitVec.ule, BitVec.toNat_zero, Nat.le_zero]
            by_cases hv : vr = 0#n
            · simp [hv]
            · have hne0 : vr.toNat ≠ 0 := fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h))
              simp [hv, hne0]
          exact armZeroAndsFinishScr_wp hn' .ule false rx (.gpr (.reg d)) hrx hscr hev hc hd
        · cases hc
  | ugt =>
    cases dst with
    | vec vr' => exact vr'.elim
    | flag _ => dsimp only [armZeroCmpIns?] at hc; cases hc
    | gpr r => cases r with
      | SP => dsimp only [armZeroCmpIns?] at hc; cases hc
      | reg d =>
        dsimp only [armZeroCmpIns?] at hc; split at hc
        · rename_i hn816
          have hn' : n = 8 ∨ n = 16 := by
            rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
          have hev : CmpOp.ugt.evalBits vr 0#n = CmpOp.ne.evalBits vr 0#n := by
            simp only [CmpOp.evalBits, BitVec.ult, BitVec.toNat_zero]
            by_cases hv : vr = 0#n
            · simp [hv]
            · have hpos : 0 < vr.toNat :=
                Nat.pos_of_ne_zero (fun h => hv (BitVec.eq_of_toNat_eq (by simpa using h)))
              simp [hv, hpos]
          exact armZeroAndsFinishScr_wp hn' .ugt true rx (.gpr (.reg d)) hrx hscr hev hc hd
        · cases hc
  | ult | uge | sle | sgt => dsimp only [armZeroCmpIns?] at hc; cases hc


private theorem cmp_sub3264 {sx : MachineData} {m : Nat} (hm : m = 32 ∨ m = 64) {x y : BitVec m}
    (hst : sx.status = StatusFlags.subs (x - y) x y) :
    FlagCmpOk armMach armGpr sx x y false := by
  intro co' cc' _ hco'; cases hco'; dsimp only [Machine.evalCond, armMach]; rw [hst]
  exact armCmpCond_subs hm co' x y

private theorem cmp_signExtEval {m : Nat} (hm : m = 8 ∨ m = 16) (co' : CmpOp) (x y : BitVec m) :
    co'.evalBits (x.signExtend 32) (y.signExtend 32) = co'.evalBits x y := by
  have hle : m ≤ 32 := by rcases hm with rfl | rfl <;> decide
  have hmsb : ∀ z : BitVec m, (z.signExtend 32).msb = z.msb := fun z => by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hz : z.msb = z.getLsbD (m - 1) := by
      rcases hm with rfl | rfl <;> exact BitVec.msb_eq_getLsbD_last z
    rw [hz]; rcases hm with rfl | rfl <;> simp
  have hseNat : ∀ z : BitVec m,
      (z.signExtend 32).toNat = if z.msb then 2 ^ 32 - 2 ^ m + z.toNat else z.toNat := fun z => by
    have hltz := z.isLt; have hlt32 := (z.signExtend 32).isLt
    have hti := BitVec.toInt_signExtend_of_le (x := z) hle
    rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, hmsb z] at hti
    cases hz : z.msb <;> simp only [hz, ↓reduceIte, Bool.false_eq_true] at hti ⊢ <;>
      rcases hm with rfl | rfl <;> omega
  have hmle : ∀ z : BitVec m, z.msb = true ↔ 2 ^ (m - 1) ≤ z.toNat := fun z => by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
  have hult : ∀ a b : BitVec m, (a.signExtend 32).ult (b.signExtend 32) = a.ult b := fun a b => by
    have ha := a.isLt; have hb := b.isLt; simp only [BitVec.ult, hseNat]
    cases ha' : a.msb <;> cases hb' : b.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha2 : ¬(2 ^ (m - 1) ≤ a.toNat) := fun h => by
        have := (hmle a).mpr h; rw [ha'] at this; cases this
      have hb2 : 2 ^ (m - 1) ≤ b.toNat := (hmle b).mp hb'
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      rcases hm with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at ha2 hb2 <;> omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha2 : 2 ^ (m - 1) ≤ a.toNat := (hmle a).mp ha'
      have hb2 : ¬(2 ^ (m - 1) ≤ b.toNat) := fun h => by
        have := (hmle b).mpr h; rw [hb'] at this; cases this
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      rcases hm with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at ha2 hb2 <;> omega
    · simp only [↓reduceIte]
      have ha2 : 2 ^ (m - 1) ≤ a.toNat := (hmle a).mp ha'
      have hb2 : 2 ^ (m - 1) ≤ b.toNat := (hmle b).mp hb'
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      rcases hm with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at ha2 hb2 <;> omega
  have heq : (x.signExtend 32 = y.signExtend 32) ↔ x = y := by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have h' := congrArg (BitVec.setWidth m) h
    simpa only [setWidth_signExtend_self hle] using h'
  have hule : ∀ a b : BitVec m, (a.signExtend 32).ule (b.signExtend 32) = a.ule b := fun a b => by
    have ha := a.isLt; have hb := b.isLt; simp only [BitVec.ule, hseNat]
    cases ha' : a.msb <;> cases hb' : b.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha2 : ¬(2 ^ (m - 1) ≤ a.toNat) := fun h => by
        have := (hmle a).mpr h; rw [ha'] at this; cases this
      have hb2 : 2 ^ (m - 1) ≤ b.toNat := (hmle b).mp hb'
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      rcases hm with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at ha2 hb2 <;> omega
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha2 : 2 ^ (m - 1) ≤ a.toNat := (hmle a).mp ha'
      have hb2 : ¬(2 ^ (m - 1) ≤ b.toNat) := fun h => by
        have := (hmle b).mpr h; rw [hb'] at this; cases this
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      rcases hm with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at ha2 hb2 <;> omega
    · simp only [↓reduceIte]
      have ha2 : 2 ^ (m - 1) ≤ a.toNat := (hmle a).mp ha'
      have hb2 : 2 ^ (m - 1) ≤ b.toNat := (hmle b).mp hb'
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      rcases hm with rfl | rfl <;> simp only [Nat.reduceSub, Nat.reducePow] at ha2 hb2 <;> omega
  cases co' with
  | eq => simp only [CmpOp.evalBits, heq]
  | ne => simp only [CmpOp.evalBits, ne_eq, heq]
  | ult => exact hult x y
  | ule => exact hule x y
  | ugt => exact hult y x
  | uge => exact hule y x
  | slt | sle | sgt | sge => exact cmp_subword_signed hm _ rfl x y

private theorem cmp_sub816 {n : Nat} {sx : MachineData} (hn' : n = 8 ∨ n = 16) {x y : BitVec n}
    (hst : sx.status = StatusFlags.subs (x.signExtend 32 - y.signExtend 32)
      (x.signExtend 32) (y.signExtend 32)) :
    FlagCmpOk armMach armGpr sx x y false := by
  intro co' cc' _ hco'; cases hco'; dsimp only [Machine.evalCond, armMach]; rw [hst]
  exact (armCmpCond_subs (Or.inl rfl) co' _ _).trans (cmp_signExtEval hn' co' x y)

private theorem cmpScr_flagsExtract {o : CmpOp} {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (hfl : armCmpFlagsOut o n pa pb dst = some lf) :
    ((n = 32 ∨ n = 64) ∨ armIsSignedCmp o = true) ∧
    (match pa, pb with
      | .gpr (.reg ra), .imm cb =>
        (!(cb == 0#n && (!(n == 32 || n == 64) || (armZeroCmpIns? o n ra dst).isSome))) = true ∧
          (!(cb != 0#n && armCmpPow2Special o n cb dst)) = true ∧
          lf = true
      | .imm ca, .gpr (.reg rb) =>
        if ca == 0#n then
          (n == 32 || n == 64) = true ∧ armZeroCmpIns? o.swap n rb dst = none ∧ lf = false
        else if n == 32 || n == 64 then lf = !(armCmpImmIns? (armWidthOf n) rb ca).isSome
        else lf = false
      | .gpr (.reg _), .gpr (.reg _) => lf = true
      | _, _ => False) := by
  delta armCmpFlagsOut at hfl
  by_cases h1 : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left h1] at hfl; cases hfl
  · rw [ite_eq_right h1] at hfl
    by_cases hnotbad : ((n == 8 || n == 16) && !armIsSignedCmp o) = true
    · rw [ite_eq_left hnotbad] at hfl; cases hfl
    · rw [ite_eq_right hnotbad] at hfl
      have hsgnOk : (n = 32 ∨ n = 64) ∨ armIsSignedCmp o = true := by
        rcases mem_armWidths hn with rfl | rfl | rfl | rfl
        · simp at hnotbad; exact Or.inr hnotbad
        · simp at hnotbad; exact Or.inr hnotbad
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
      refine ⟨hsgnOk, ?_⟩
      simp only [Option.bind_eq_some_iff] at hfl
      rcases hfl with ⟨lf', hlf', hfin⟩
      have hlfEq : lf' = lf := by
        cases dst with
        | gpr r => cases r <;> simp at hfin; exact hfin
        | flag cf =>
          dsimp only at hfin
          by_cases hcf : (cf == armCmpCond (if lf' then o else o.swap)) = true
          · simp only [hcf, ↓reduceIte, Option.some.injEq] at hfin; exact hfin
          · simp only [hcf, ↓reduceIte, reduceCtorEq] at hfin
        | vec v => exact v.elim
      subst hlfEq
      cases pa with
      | vec v => exact v.elim
      | imm ca => cases pb with
        | vec v => exact v.elim
        | imm _ => simp at hlf'
        | gpr r2 => cases r2 with
          | SP => simp at hlf'
          | reg rb =>
            dsimp only at hlf'
            cases hca0 : ca == 0#n <;>
              simp only [hca0, Bool.false_eq_true, ↓reduceIte] at hlf' ⊢
            · cases hn3264 : n == 32 || n == 64 <;>
                simp only [hn3264, Bool.false_eq_true, ↓reduceIte] at hlf' ⊢ <;>
                cases hlf' <;> rfl
            · cases hn3264 : n == 32 || n == 64
              · simp [hn3264] at hlf'
              · cases hzc : armZeroCmpIns? o.swap n rb dst
                · simp only [hn3264, Bool.not_true, Bool.false_or, hzc, Option.isSome_none,
                    Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlf'
                  exact ⟨rfl, rfl, hlf'.symm⟩
                · simp only [hn3264, Bool.not_true, Bool.false_or, hzc, Option.isSome_some,
                    ↓reduceIte] at hlf'
                  cases hlf'
      | gpr r1 => cases r1 with
        | SP => simp at hlf'
        | reg ra => cases pb with
          | vec v => exact v.elim
          | imm cb =>
            dsimp only at hlf'
            cases hcond : (cb == 0#n && (!(n == 32 || n == 64) ||
                (armZeroCmpIns? o n ra dst).isSome)) <;>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hlf'
            · cases hsp : (cb != 0#n && armCmpPow2Special o n cb dst) <;>
                simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hlf'
              · cases hlf'; exact ⟨by rw [hcond]; rfl, by rw [hsp]; rfl, rfl⟩
              · cases hlf'
            · cases hlf'
          | gpr r2 => cases r2 with | SP => simp at hlf' | reg rb => cases hlf'; rfl

private theorem cmpScr_sgn816 {o : CmpOp} {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool} {lf : Bool}
    (hn' : n = 8 ∨ n = 16) (hfl : armCmpFlagsOut o n pa pb dst = some lf) :
    armIsSignedCmp o = true := by
  rcases (cmpScr_flagsExtract hn hfl).1 with (rfl | rfl) | hs
  · rcases hn' with h | h <;> cases h
  · rcases hn' with h | h <;> cases h
  · exact hs

private abbrev cmpScrFinish (dst : PDst Reg Empty ArmCond .bool) (cmpCode : List Instr)
    (cond : ArmCond) (scrOut : List (Reg × BitVec 64)) :
    Option (List Instr × FlagMask × List (Reg × BitVec 64)) :=
  match dst with
  | .flag cf => if cf == cond then some (cmpCode, maskNZCV, scrOut) else none
  | .gpr (.reg d) => some (cmpCode ++ [armCset64I d cond], maskNZCV, scrOut)
  | .gpr .SP | .vec _ => none

private theorem cmpScr_finish [Host] {o : CmpOp} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask}
    {scrMid scrOut : List (Reg × BitVec 64)} {s s' : MachineData}
    {cmpCode : List Instr} {cond : ArmCond} {Keep : Prop}
    (hcmp : _root_.Program.wp (emitClean cmpCode)
      (fun sx => cond.interp sx.status = o.evalBits va vb ∧
        (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
          FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false) ∧
        sx.dmem = s.dmem ∧ armMach.Frame armCondReads s sx armScratch [] maskNZCV ∧
        ScrOk armMach armScratch scrMid sx ∧
        (Keep → sx.regs.getXReg .X16 = s'.regs.getXReg .X16)) (fun _ _ => False) s')
    (hfin : cmpScrFinish dst cmpCode cond scrMid = some (c, clob, scrOut))
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch) :
    _root_.Program.wp (emitClean c)
      (fun sy => armMach.PDstHolds sy .bool dst (o.evalBits va vb) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr sy rd) .bool (o.evalBits va vb)) ∧
        (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
          FlagCmpOk armMach armGpr sy (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem sy = armMach.mem s ∧
        armMach.Frame armCondReads s sy (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
          [] clob ∧
        ScrOk armMach armScratch scrOut sy ∧
        (Keep → sy.regs.getXReg .X16 = s'.regs.getXReg .X16)) (fun _ _ => False) s' := by
  cases dst with
  | vec vr => exact vr.elim
  | flag cf =>
    dsimp only [cmpScrFinish] at hfin; split at hfin
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      rcases Option.some.inj hfin with ⟨rfl, rfl, rfl⟩
      exact armWp_mono hcmp fun _ ⟨hcc, hfc, hdm, hfr, hsc, hx16⟩ =>
        ⟨hcc, (fun _ h => by cases h), hfc, hdm, hfr, hsc, hx16⟩
    · cases hfin
  | gpr r => cases r with | SP => cases hfin | reg d =>
    rcases Option.some.inj hfin with ⟨rfl, rfl, rfl⟩
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    have hdScr : XRegOrSp.reg d ∉ armScratch := hd (.reg d) (by simp [tupDstGprs])
    have hd16 : .X16 ≠ d := (xreg_ne_scratch_of_not_mem hdScr).1.symm
    refine armWp_append hcmp ?_; rintro sx ⟨hcc, hfc, hdm, hfr, hsc, hx16⟩
    refine armWp_mono (armCset64_wp d cond sx) ?_; rintro sy rfl
    refine ⟨?_, ?_, hfc, hdm, armFrame_nzcv fun r hr => ?_, scrOk_wr_nonScr hsc hdScr,
      fun h => (Reg64s.getXReg_setXReg_of_ne _ _ _ _ hd16.symm).trans (hx16 h)⟩
    · simp only [Machine.PDstHolds, GprHolds, get_wr_same, hcc]; cases o.evalBits va vb <;> rfl
    · intro rd hrd; cases hrd; refine abiGprHolds_bool_01' ?_
      simp [get_wr_same, hcc]
    · have hne : r ≠ .reg d ∧ r ∉ armScratch :=
        ⟨fun e => hr (e ▸ List.mem_cons_self), fun hm => hr (List.mem_cons_of_mem _ hm)⟩
      rw [get_wr_of_ne sx d _ r hne.1]; exact hfr.1 r hne.2

private theorem cmpScr_imm816 [Host] (o : CmpOp) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    (hn' : n = 8 ∨ n = 16) (isSwap : Bool) (rx : XReg)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool)
    {scr : List (Reg × BitVec 64)} {va vb vr vimm : BitVec n} (o' : CmpOp)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vr)
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hsweq : if isSwap then o' = o.swap ∧ va = vimm ∧ vb = vr
      else o' = o ∧ va = vr ∧ vb = vimm)
    (hfin : (let sgn := armIsSignedCmp o
      let c32 := if sgn then vimm.signExtend 32 else vimm.setWidth 32
      let ext := armExt32I sgn n .X16 rx
      let scr1 := armKillScr [.reg .X16] scr
      match armCmpImmIns? .W32 .X16 c32 with
      | some cmp => cmpScrFinish dst (ext :: cmp) (armCmpCond o') scr1
      | none =>
        let (ci17, scr2) := armMovImmScr scr1 .X17 (c32.setWidth 64)
        cmpScrFinish dst
          (ext :: ci17 ++ [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
          (armCmpCond o') scr2) = some (c, clob, scrOut))
    (hsgnOk : ∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
      (isSwap = false → lf = true) ∧ (isSwap = true → lf = false)) :
    _root_.Program.wp (emitClean c)
      (fun sy => armMach.PDstHolds sy .bool dst (o.evalBits va vb) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr sy rd) .bool (o.evalBits va vb)) ∧
        (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
          FlagCmpOk armMach armGpr sy (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem sy = armMach.mem s ∧
        armMach.Frame armCondReads s sy (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
          [] clob ∧
        ScrOk armMach armScratch scrOut sy ∧
        ((n = 32 ∨ n = 64) ∧ (∃ rx, pa = .gpr (.reg rx)) →
          sy.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  dsimp only at hfin
  have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
  have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
  let sgn := armIsSignedCmp o
  let c32 := if sgn then vimm.signExtend 32 else vimm.setWidth 32
  let scr1 := armKillScr [.reg .X16] scr
  have hevalSub : o'.evalBits (if sgn then vr.signExtend 32 else vr.setWidth 32) c32 =
      o.evalBits va vb := by
    have ho'sgn : armIsSignedCmp o' = sgn := by
      cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hsweq
      · rcases hsweq with ⟨rfl, _⟩; rfl
      · rcases hsweq with ⟨rfl, _⟩; cases o <;> rfl
    cases hsgn : sgn
    · simp only [hsgn, Bool.false_eq_true, ↓reduceIte, c32]
      cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hsweq
      · rcases hsweq with ⟨rfl, rfl, rfl⟩
        exact cmp_subword_unsigned hn' o' (hsgn ▸ ho'sgn) va vb
      · rcases hsweq with ⟨rfl, rfl, rfl⟩
        rw [CmpOp.swap_evalBits]; exact cmp_subword_unsigned hn' o hsgn va vb
    · simp only [hsgn, ↓reduceIte, c32]
      cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hsweq
      · rcases hsweq with ⟨rfl, rfl, rfl⟩
        exact cmp_subword_signed hn' o' (hsgn ▸ ho'sgn) va vb
      · rcases hsweq with ⟨rfl, rfl, rfl⟩
        rw [CmpOp.swap_evalBits]; exact cmp_subword_signed hn' o hsgn va vb
  have mkFlagOk : ∀ sx, (sgn = true → FlagCmpOk armMach armGpr sx vr vimm false) →
      ∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
      FlagCmpOk armMach armGpr sx (if lf then va else vb) (if lf then vb else va) false := by
    intro sx hfc lf hfl
    have hsg := cmpScr_sgn816 hn hn' hfl
    have hsw := hsgnOk hfl
    cases isSwap <;> simp only [↓reduceIte, Bool.false_eq_true] at hsweq
    · rcases hsweq with ⟨rfl, rfl, rfl⟩; obtain rfl := hsw.1 rfl; exact hfc hsg
    · rcases hsweq with ⟨rfl, rfl, rfl⟩; obtain rfl := hsw.2 rfl; exact hfc hsg
  cases hci : armCmpImmIns? .W32 .X16 c32 with
  | some cmp =>
    rw [hci] at hfin; dsimp only at hfin
    refine cmpScr_finish (cmpCode := armExt32I sgn n .X16 rx :: cmp) (cond := armCmpCond o')
      (scrMid := scr1) ?_ hfin hd
    rw [emitClean_cons]
    refine armWp_cons (armExt32_wp sgn hn0 hnw32 .X16 rx s vr hrx) ?_
    rintro s₁ rfl
    have hscr₁ : ScrOk armMach armScratch scr1
        (wr s .X16 ((if sgn then vr.signExtend 32 else vr.setWidth 32).setWidth 64)) :=
      scrOk_wr_kill hscr
    refine armWp_mono (armCmpImm_regs_wp (Or.inl rfl) .W32 rfl .X16 c32 hci _) ?_
    rintro sx ⟨hreg, hst, hdm, hfr⟩
    have h16 :
        let v32 := if sgn then vr.signExtend 32 else vr.setWidth 32
        ((wr s .X16 (v32.setWidth 64)).regs.getXReg .X16).toBitVec.setWidth 32 = v32 := by
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    rw [h16] at hst
    have hcc : (armCmpCond o').interp sx.status = o.evalBits va vb := by
      rw [hst, armCmpCond_subs (Or.inl rfl)]; exact hevalSub
    refine ⟨hcc, mkFlagOk sx fun hs => ?_, hdm, armFrame_nzcv fun r hr => ?_,
      scrOk_of_keeps hscr₁ (fun r _ => by cases r <;> simp [get_reg, get_sp, hreg]),
      fun ⟨hn3264, _⟩ => by rcases hn' with rfl | rfl <;> rcases hn3264 with h | h <;> cases h⟩
    · dsimp only [sgn] at hs; dsimp only [sgn, c32] at hst
      have hv' : (if armIsSignedCmp o then vr.signExtend 32 else vr.setWidth 32) =
          vr.signExtend 32 := by simp [hs]
      have hc' : (if armIsSignedCmp o then vimm.signExtend 32 else vimm.setWidth 32) =
          vimm.signExtend 32 := by simp [hs]
      rw [hv', hc'] at hst; exact cmp_sub816 hn' hst
    · exact (hfr.1 r hr).trans ((frame_wr .X16 _ x16_mem_scratch maskNone).1 r hr)
  | none =>
    rw [hci] at hfin; dsimp only at hfin
    generalize hm17 : armMovImmScr scr1 .X17 (c32.setWidth 64) = ms17
    rcases ms17 with ⟨ci17, scr2⟩; rw [hm17] at hfin; dsimp only at hfin
    refine cmpScr_finish (cmpCode := armExt32I sgn n .X16 rx :: ci17 ++
        [armIselInsI (.SUBS_s (xzr .W32) (zr .X16 .W32) (sh .X17))])
      (cond := armCmpCond o') (scrMid := scr2) ?_ hfin hd
    rw [List.cons_append, emitClean_cons, emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_cons (armExt32_wp sgn hn0 hnw32 .X16 rx s vr hrx) ?_
    rintro s₁ hs₁
    have hfr₁ : armMach.Frame armCondReads s s₁ armScratch [] maskNone :=
      hs₁ ▸ frame_wr .X16 _ x16_mem_scratch maskNone
    have hscr₁ : ScrOk armMach armScratch scr1 s₁ := hs₁ ▸ scrOk_wr_kill hscr
    have hmov := armMovImmScr_wp x17_mem_scratch (c32.setWidth 64) hscr₁
    rw [hm17] at hmov; dsimp only at hmov
    refine armWp_append hmov ?_
    rintro s₂ ⟨h17₂', hx₂, _, hdm₂, hst₂, hfr₂, hscr₂⟩
    have hfr₂' : armMach.Frame armCondReads s s₂ armScratch [] maskNone :=
      armFrame_scratch_trans hfr₁
        (hfr₂.weaken (fun r hr => by simp_all [armScratch]) (fun v => v.elim) rfl)
    have h16₂ : (s₂.regs.getXReg .X16).toBitVec.setWidth 32 =
        if sgn then vr.signExtend 32 else vr.setWidth 32 := by
      rw [hx₂ .X16 (by decide), hs₁]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    have h17₂ : (s₂.regs.getXReg .X17).toBitVec.setWidth 32 = c32 := by
      rw [h17₂', BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    refine armWp_mono (armStatusScratch_after (s := s) (s₂ := s₂)
      (armDirFallsTo_wp fun {_} p next jmp Q hk => by
        simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero, Int.toNat_zero,
          BitVec.shiftLeft_zero, RegWidth.bits, MemWidth.bits, h16₂, h17₂]
        exact hk _ rfl) (by rw [hdm₂, hs₁]) hfr₂') ?_
    rintro s₃ ⟨hr₃, hst₃, hdm₃, hfr₃⟩
    refine ⟨hst₃ ▸ (armCmpCond_subs (Or.inl rfl) o' _ _).trans hevalSub,
      mkFlagOk s₃ fun hs => ?_, hdm₃, hfr₃, scrOk_of_keeps hscr₂ (fun r _ => by
        cases r with | SP => simp [get_sp, hr₃] | reg x =>
          simpa [get_reg] using congrArg (fun rg => (rg.getXReg x).toBitVec) hr₃),
      fun ⟨hn3264, _⟩ => by rcases hn' with rfl | rfl <;> rcases hn3264 with h | h <;> cases h⟩
    · dsimp only [sgn] at hs; dsimp only [sgn, c32] at hst₃
      have hv' : (if armIsSignedCmp o then vr.signExtend 32 else vr.setWidth 32) =
          vr.signExtend 32 := by simp [hs]
      have hc' : (if armIsSignedCmp o then vimm.signExtend 32 else vimm.setWidth 32) =
          vimm.signExtend 32 := by simp [hs]
      rw [hv', hc'] at hst₃; exact cmp_sub816 hn' hst₃

theorem armExtCmpNarrow_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16) (sgn : Bool)
    (baseR extR : XReg) {va32 : BitVec 32} {vb : BitVec n} {s : MachineData}
    (hba : (s.regs.getXReg baseR).toBitVec.setWidth 32 = va32)
    (hbb : (s.regs.getXReg extR).toBitVec.setWidth n = vb) :
    _root_.Program.wp
      [Kraken.Directive.instr (armExtCmpInstrI .W32 baseR extR (armExtOfNarrow sgn n) .E0)]
      (fun s' =>
        let vb32 := if sgn then vb.signExtend 32 else vb.setWidth 32
        s' = { s with status := StatusFlags.subs (va32 - vb32) va32 vb32 })
      (fun _ _ => False) s := by
  have hunsigned : ∀ {m : Nat} (hm : m ≤ 32) (x : BitVec m),
      BitVec.ofInt 32 x.unsigned = x.setWidth 32 := by
    intro m hm x
    rw [BitVec.unsigned, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hpow : 2 ^ m ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hm
    simp [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpow)]
  have hsigned : ∀ {m : Nat} (hm : m ≤ 32) (x : BitVec m),
      BitVec.ofInt 32 x.signed = x.signExtend 32 := fun hm x => by
    have hx : x.signed = (x.signExtend 32).signed := by
      rw [BitVec.signed, BitVec.signed, BitVec.toInt_signExtend_of_le hm]
    rw [hx, BitVec.signed, BitVec.ofInt_toInt]
  have hextr : ∀ (m : Nat) (x : BitVec 64), BitVec.extractLsb' 0 m x = x.setWidth m := by
    intro m x; apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']
  refine armDirFallsTo_wp fun {_} p next jmp Q hk => ?_
  have hext :
      BitVec.ofInt 32 ((armExtRegExpr extR (armExtOfNarrow sgn n) .E0).interp s.regs p) =
        if sgn then vb.signExtend 32 else vb.setWidth 32 := by
    have hreg64 : s.regs.getRegOrZr64 (zr extR .W32).base = s.regs.getXReg extR := rfl
    rcases hn' with rfl | rfl <;> cases sgn <;>
      simp only [armExtOfNarrow, armExtRegExpr, ExtRegExpr.interp, BitVec.apply_extend,
        ArmExtType.toKraken, hreg64, BitVec.take, hextr, MemWidth.bits, hbb,
        beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, show (16 == 8) = false from rfl] <;>
      first
        | exact hunsigned (by decide) vb
        | exact hsigned (by decide) vb
  simp only [armExtCmpInstrI, armIselInsI, t_step_simp, Reg64s.setRegOrZr_xzr,
    RegWidth.bits, MemWidth.bits, hba, hext]
  exact hk _ rfl

private theorem cmpScr_fallback [Host] (o : CmpOp) {n : Nat} (hn : n ∈ [8, 16, 32, 64])
    {scr scr₁ scr₂ scrOut : List (Reg × BitVec 64)}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {dst : PDst Reg Empty ArmCond .bool}
    {va vb : BitVec n} {ca cb c : List Instr} {ra rb : XReg} {clob : FlagMask}
    {s : MachineData}
    (ha : armArgInScr scr .X16 pa = some (ca, ra, scr₁))
    (hb : armArgInScr scr₁ .X17 pb = some (cb, rb, scr₂))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb)
    (hlf : ∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf → lf = true)
    (hfb : (if n == 32 || n == 64 then
        cmpScrFinish dst
          (ca ++ cb ++ [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr ra (armWidthOf n)) (sh rb))])
          (armCmpCond o) scr₂
      else
        cmpScrFinish dst
          (ca ++ cb ++ [armExt32I (armIsSignedCmp o) n .X16 ra,
            armExtCmpInstrI .W32 .X16 rb (armExtOfNarrow (armIsSignedCmp o) n) .E0])
          (armCmpCond o) (armKillScr [.reg .X16] scr₂)) = some (c, clob, scrOut)) :
    _root_.Program.wp (emitClean c)
      (fun sy => armMach.PDstHolds sy .bool dst (o.evalBits va vb) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr sy rd) .bool (o.evalBits va vb)) ∧
        (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
          FlagCmpOk armMach armGpr sy (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem sy = armMach.mem s ∧
        armMach.Frame armCondReads s sy (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
          [] clob ∧
        ScrOk armMach armScratch scrOut sy ∧
        ((n = 32 ∨ n = 64) ∧ (∃ rx, pa = .gpr (.reg rx)) →
          sy.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  have hn64 := mem_armWidths_le_64 hn
  split at hfb
  · rename_i hn3264
    have hn' : n = 32 ∨ n = 64 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
    refine cmpScr_finish (cmpCode := ca ++ cb ++
        [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr ra (armWidthOf n)) (sh rb))])
      (cond := armCmpCond o) (scrMid := scr₂) ?_ hfb hd
    rw [emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
    rintro s₂ ⟨hra, hrb, _, _, hd₂, _, hfr₂, hscr₂, hx16_2⟩
    rcases hn' with rfl | rfl
    · rw [show armWidthOf 32 = .W32 from rfl]
      refine armWp_mono (armStatusScratch_after (armDirFallsTo_wp (Q := fun s' =>
          s' = { s₂ with status := StatusFlags.subs (va - vb) va vb })
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero, Int.toNat_zero,
            BitVec.shiftLeft_zero]
          rw [hra, hrb]; exact hk _ rfl) hd₂ hfr₂) ?_
      rintro s₃ ⟨hr₃, hst₃, hdm₃, hfr₃⟩
      refine ⟨hst₃ ▸ armCmpCond_subs (Or.inl rfl) o va vb, ?_, hdm₃, hfr₃,
        scrOk_of_keeps hscr₂ (fun r _ => by
          cases r with | SP => simp [get_sp, hr₃] | reg x =>
            simpa [get_reg] using congrArg (fun rg => (rg.getXReg x).toBitVec) hr₃),
        fun ⟨_, hpaReg⟩ => (congrArg (fun rg => rg.getXReg .X16) hr₃).trans (hx16_2 hpaReg)⟩
      · intro lf hfl; obtain rfl := hlf hfl; exact cmp_sub3264 (Or.inl rfl) hst₃
    · rw [show armWidthOf 64 = .W64 from rfl]
      refine armWp_mono (armStatusScratch_after (armDirFallsTo_wp (Q := fun s' =>
          s' = { s₂ with status := StatusFlags.subs (va - vb) va vb })
        fun {_} p next jmp Q hk => by
          simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero, Int.toNat_zero,
            BitVec.shiftLeft_zero, BitVec.setWidth_eq] at hra hrb ⊢
          rw [hra, hrb]; exact hk _ rfl) hd₂ hfr₂) ?_
      rintro s₃ ⟨hr₃, hst₃, hdm₃, hfr₃⟩
      refine ⟨hst₃ ▸ armCmpCond_subs (Or.inr rfl) o va vb, ?_, hdm₃, hfr₃,
        scrOk_of_keeps hscr₂ (fun r _ => by
          cases r with | SP => simp [get_sp, hr₃] | reg x =>
            simpa [get_reg] using congrArg (fun rg => (rg.getXReg x).toBitVec) hr₃),
        fun ⟨_, hpaReg⟩ => (congrArg (fun rg => rg.getXReg .X16) hr₃).trans (hx16_2 hpaReg)⟩
      · intro lf hfl; obtain rfl := hlf hfl; exact cmp_sub3264 (Or.inr rfl) hst₃
  · rename_i hn816
    have hn' : n = 8 ∨ n = 16 := by
      rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
    have hn0 : 0 < n := by rcases hn' with rfl | rfl <;> decide
    have hnw32 : n ≤ 32 := by rcases hn' with rfl | rfl <;> decide
    refine cmpScr_finish (cmpCode := ca ++ cb ++ [armExt32I (armIsSignedCmp o) n .X16 ra,
        armExtCmpInstrI .W32 .X16 rb (armExtOfNarrow (armIsSignedCmp o) n) .E0])
      (cond := armCmpCond o) (scrMid := armKillScr [.reg .X16] scr₂) ?_ hfb hd
    simp only [List.append_assoc]; rw [← List.append_assoc ca cb, emitClean_append]
    refine armWp_append (armArgs2Scr_wp hn64 hn64 ha hb hpa hpb hga hgb hscr) ?_
    rintro s₂ ⟨hra, hrb, _, hneB, hd₂, _, hfr₂, hscr₂, _⟩
    simp only [emitClean_cons, emitClean_nil]
    refine armScratch_cons x16_mem_scratch hd₂ hfr₂
      (armExt32_wp (armIsSignedCmp o) hn0 hnw32 .X16 ra s₂ va hra)
      fun s₂' hs₂' hd₂' hfr₂' => ?_
    have hrb' : (s₂'.regs.getXReg rb).toBitVec.setWidth n = vb := by
      rw [hs₂', Reg64s.getXReg_setXReg_of_ne _ _ _ _ hneB.symm]; exact hrb
    have hscr₂' : ScrOk armMach armScratch (armKillScr [.reg .X16] scr₂) s₂' :=
      hs₂' ▸ scrOk_wr_kill hscr₂
    have h16₂' : (s₂'.regs.getXReg .X16).toBitVec.setWidth 32 =
        if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32 := by
      rw [hs₂']; simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    refine armWp_mono (armStatusScratch_after
      (armExtCmpNarrow_wp hn' (armIsSignedCmp o) .X16 rb h16₂' hrb') hd₂' hfr₂') ?_
    rintro s₄ ⟨hr₄, hst₄, hdm₄, hfr₄⟩
    refine ⟨?_, ?_, hdm₄, hfr₄, scrOk_of_keeps hscr₂' (fun r _ => by
        cases r with | SP => simp [get_sp, hr₄] | reg x =>
          simpa [get_reg] using congrArg (fun rg => (rg.getXReg x).toBitVec) hr₄),
      fun ⟨hn3264, _⟩ => by rcases hn' with rfl | rfl <;> rcases hn3264 with h | h <;> cases h⟩
    · rw [hst₄, armCmpCond_subs (Or.inl rfl)]
      cases hsgn : armIsSignedCmp o
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact cmp_subword_unsigned hn' o hsgn va vb
      · simp only [↓reduceIte]; exact cmp_subword_signed hn' o hsgn va vb
    · intro lf hfl; have hsgn := cmpScr_sgn816 hn hn' hfl; obtain rfl := hlf hfl
      have h16 : (if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32) =
          va.signExtend 32 := by simp [hsgn]
      have h17 : (if armIsSignedCmp o then vb.signExtend 32 else vb.setWidth 32) =
          vb.signExtend 32 := by simp [hsgn]
      rw [h16, h17] at hst₄; exact cmp_sub816 hn' hst₄

private theorem cmp_cmn816_eval {n : Nat} (hn' : n = 8 ∨ n = 16) (o : CmpOp)
    (ho : armIsSignedCmp o = true) (v32 : BitVec 32) (va : BitVec n)
    (hva : v32.setWidth n = va) :
    let res := v32 <<< (32 - n)
    (armCmpCond o).interp (StatusFlags.adds res 0#32 res) = o.evalBits va 0#n := by
  intro res
  have hle : n ≤ 32 := by rcases hm : hn' with rfl | rfl <;> decide
  have hzero : (res == BitVec.zero 32) = (va == 0#n) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    rw [← hva]
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun x => x.getLsbD (i + (32 - n))) h
      have hlt : i + (32 - n) < 32 := by rcases hn' with rfl | rfl <;> omega
      simp only [res, BitVec.getLsbD_shiftLeft, hlt, decide_true, Bool.true_and,
        show ¬(i + (32 - n) < 32 - n) by omega, decide_false, Bool.not_false,
        show i + (32 - n) - (32 - n) = i by omega, BitVec.zero] at hbit
      simp [hi, hbit]
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [res, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.zero]
      by_cases hlt : i < 32 - n
      · simp [hlt]
      · have hj : i - (32 - n) < n := by rcases hn' with rfl | rfl <;> omega
        have hbit := congrArg (fun x => x.getLsbD (i - (32 - n))) h
        simp only [BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and,
          BitVec.getLsbD_zero] at hbit
        simp [hlt, hbit]
  have hmsb : res.msb = va.msb := by
    rw [← hva, BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    rcases hn' with rfl | rfl <;> simp [res]
  have hmsb_int : va.msb = decide (va.toInt < 0) := by
    rw [BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, Bool.eq_iff_iff]
    have hva_lt := va.isLt
    simp only [decide_eq_true_eq]
    by_cases h2 : 2 * va.toNat < 2 ^ n
    · have hlt1 : ¬(2 ^ (n - 1) ≤ va.toNat) := by rcases hn' with rfl | rfl <;> omega
      simp only [h2, ↓reduceIte]
      have hlt2 : ¬(va.toNat : Int) < 0 := by omega
      simp [hlt1, hlt2]
    · have hge1 : 2 ^ (n - 1) ≤ va.toNat := by rcases hn' with rfl | rfl <;> omega
      simp only [h2, ↓reduceIte]
      have hlt2 : (va.toNat : Int) - (2 ^ n : Nat) < 0 := by omega
      simp only [hge1, hlt2]
  have hv0 : va = 0#n ↔ va.toInt = 0 :=
    ⟨fun h => h ▸ BitVec.toInt_zero,
     fun h => BitVec.eq_of_toInt_eq (h.trans BitVec.toInt_zero.symm)⟩
  have hcF : ((res.unsigned != (0#32).unsigned + res.unsigned) : Bool) = false := by
    simp [BitVec.unsigned]
  have hvF : ((res.signed != (0#32).signed + res.signed) : Bool) = false := by
    simp [BitVec.signed]
  simp only [StatusFlags.adds, StatusFlags.from_result, hcF, hvF]
  cases o <;> simp only [armIsSignedCmp] at ho
  all_goals first
    | (cases ho; done)
    | (dsimp only [armCmpCond, ArmCond.interp, ArmCond.toKraken, CondCode.interp, CmpOp.evalBits];
       simp only [BitVec.slt, BitVec.sle, BitVec.toInt_zero, hzero, hmsb, hmsb_int];
       rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
         bne_iff_ne, ne_eq, beq_iff_eq, beq_eq_false_iff_ne,
         decide_eq_true_eq, decide_eq_false_iff_not, hv0]; omega)

private theorem cmp_cmn816_wp [Host] {n : Nat} (hn' : n = 8 ∨ n = 16) (o o' : CmpOp)
    (ho' : armIsSignedCmp o' = true) (rx : XReg)
    {scr : List (Reg × BitVec 64)} {va vb vx : BitVec n}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool)
    {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)} {s : MachineData}
    (hrx : (s.regs.getXReg rx).toBitVec.setWidth n = vx)
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (heval : o'.evalBits vx 0#n = o.evalBits va vb)
    (hnofl : ∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf → False)
    (hfin : cmpScrFinish dst [armIselInsI (.ADDS_s (xzr .W32) (xzr .W32)
      { reg := zr rx .W32, amount := Int64.ofNat (32 - n), shift := .LSL })]
      (armCmpCond o') scr = some (c, clob, scrOut)) :
    _root_.Program.wp (emitClean c)
      (fun sy => armMach.PDstHolds sy .bool dst (o.evalBits va vb) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr sy rd) .bool (o.evalBits va vb)) ∧
        (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
          FlagCmpOk armMach armGpr sy (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem sy = armMach.mem s ∧
        armMach.Frame armCondReads s sy (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
          [] clob ∧
        ScrOk armMach armScratch scrOut sy ∧
        (armCmpKeepSa o n pa pb dst = true →
          sy.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  refine cmpScr_finish ?_ hfin hd
  rw [emitClean_cons, emitClean_nil]
  refine armWp_mono (armStatusScratch_after (armDirFallsTo_wp (Q := fun s' =>
      let res := (s.regs.getXReg rx).toBitVec.setWidth 32 <<< (32 - n)
      s' = { s with status := StatusFlags.adds res 0#32 res })
    fun {_} p next jmp Q hk => by
      have hamt : Int64.toInt (Int64.ofNat (32 - n)) = (32 - n : Int) := by
        rcases hn' with rfl | rfl <;> decide
      simp only [t_step_simp, Reg64s.setRegOrZr_xzr, hamt, RegWidth.bits, MemWidth.bits,
        BitVec.zero_add]
      rcases hn' with rfl | rfl <;> exact hk _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone)) ?_
  rintro sx ⟨hrx', hst, hdm, hfr⟩
  refine ⟨?_, fun hfl => False.elim (hnofl hfl), hdm, hfr,
    scrOk_of_keeps hscr (fun r _ => by
      cases r with | SP => simp [get_sp, hrx'] | reg x =>
        simpa [get_reg] using congrArg (fun rg => (rg.getXReg x).toBitVec) hrx'),
    fun _ => congrArg (fun rg => rg.getXReg .X16) hrx'⟩
  have hrx32 : ((s.regs.getXReg rx).toBitVec.setWidth 32).setWidth n = vx := by
    rwa [BitVec.setWidth_setWidth_of_le _ (by rcases hn' with rfl | rfl <;> decide)]
  rw [hst, cmp_cmn816_eval hn' o' ho' _ vx hrx32, heval]

private theorem armCmpImmIns?_isSome_indep {m : Nat} (w : RegWidth) (ra rb : XReg)
    (cb : BitVec m) :
    (armCmpImmIns? w ra cb).isSome = (armCmpImmIns? w rb cb).isSome := by
  unfold armCmpImmIns?
  cases armImm12? cb with
  | some _ => rfl
  | none => by_cases h : cb == 0#m <;> simp [h] <;> cases armImm12? (-cb) <;> rfl

private theorem armCmp_adds_self_eval {n : Nat} (hn' : n = 32 ∨ n = 64) (o : CmpOp)
    (ho : (o == .ult || o == .uge) = true) (va : BitVec n) :
    (armCmpCond o).interp (StatusFlags.adds (va + va) va va) = o.evalBits va (1#n <<< (n - 1)) := by
  have hcarry : ((va + va).unsigned != va.unsigned + va.unsigned) =
      decide (2 ^ (n - 1) ≤ va.toNat) := by
    have hva := va.isLt
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rcases hn' with rfl | rfl <;> decide
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, BitVec.unsigned, BitVec.toNat_add]
    rw [← Int.natCast_add, Int.ofNat_inj]
    by_cases hlt : va.toNat < 2 ^ (n - 1)
    · have hmod : (va.toNat + va.toNat) % 2 ^ n = va.toNat + va.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    · have hmod : (va.toNat + va.toNat) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by omega)
      constructor <;> intro _ <;> omega
  have hpow : (1#n <<< (n - 1)).toNat = 2 ^ (n - 1) := by rcases hn' with rfl | rfl <;> decide
  cases o <;> simp only [Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self] at ho <;>
    (dsimp only [armCmpCond, ArmCond.interp, ArmCond.toKraken, CondCode.interp,
       StatusFlags.adds, StatusFlags.from_result, CmpOp.evalBits];
     simp only [hcarry, BitVec.ult, BitVec.ule, hpow];
     try (rw [Bool.eq_iff_iff]; simp))

private theorem armCmpPow2?_spec {n : Nat} {c : BitVec n} {k : Nat}
    (h : armCmpPow2? c = some k) : 0 < k ∧ k < n ∧ c = 1#n <<< k := by
  have hfind : (List.range n).tail.find? (fun k => c == 1#n <<< k) = some k := h
  have hmem : k ∈ (List.range n).tail := List.mem_of_find?_eq_some hfind
  have hklt : k < n := List.mem_range.mp (List.mem_of_mem_tail hmem)
  have hkpos : 0 < k := by
    cases n with
    | zero => simp at hmem
    | succ m =>
      rw [List.range_succ_eq_map] at hmem
      simp only [List.tail_cons, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨j, _, rfl⟩; omega
  have heq : (c == 1#n <<< k) = true := @List.find?_some _ (fun k => c == 1#n <<< k) _ _ hfind
  exact ⟨hkpos, hklt, beq_iff_eq.mp heq⟩

private theorem bv_and_hiMask_eq_zero {n k : Nat} (hk : k < n) (va : BitVec n) :
    (va &&& ~~~((1#n <<< k) - 1#n) == 0#n) = decide (va.toNat < 2 ^ k) := by
  have hpow : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hk
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub_nat : ((1#n <<< k) - 1#n).toNat = 2 ^ k - 1 := by
    have h1k : (1#n <<< k).toNat = 2 ^ k := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
    have h1 : (1#n).toNat = 1 := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ n by omega)]
    rw [BitVec.toNat_sub, h1k, h1]
    have : 2 ^ n - 1 + 2 ^ k = 2 ^ n + (2 ^ k - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmask_bit : ∀ i, i < n → (~~~((1#n <<< k) - 1#n)).getLsbD i = decide (k ≤ i) := by
    intro i hi
    rw [BitVec.getLsbD_not]
    simp only [hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD, hsub_nat, Nat.testBit_two_pow_sub_one]
    by_cases hlt : i < k <;> simp [hlt, show k ≤ i ↔ ¬ i < k by omega]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  have hiff_shr : va &&& ~~~((1#n <<< k) - 1#n) = 0#n ↔ va >>> k = 0#n := by
    constructor
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
      by_cases hkj : k + j < n
      · have hb := congrArg (fun z => z.getLsbD (k + j)) h
        simp only [BitVec.getLsbD_and, hmask_bit (k + j) hkj, show k ≤ k + j by omega,
          decide_true, Bool.and_true, BitVec.getLsbD_zero] at hb
        exact hb
      · rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
    · intro h
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, hmask_bit i hi, BitVec.getLsbD_zero]
      by_cases hki : k ≤ i
      · have hj : i - k < n := by omega
        have hb := congrArg (fun z => z.getLsbD (i - k)) h
        simp only [BitVec.getLsbD_ushiftRight, show k + (i - k) = i by omega,
          BitVec.getLsbD_zero] at hb
        simp [hki, hb]
      · simp [hki]
  rw [hiff_shr]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] at hnat
    exact (Nat.div_eq_zero_iff_lt hpow_pos).mp hnat
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h

private theorem armCmpRangeMask_eval {n : Nat} (o : CmpOp) {cb : BitVec n}
    {k : Nat} {wantZero : Bool} (hm : armCmpRangeMask? o cb = some (k, wantZero)) (va : BitVec n) :
    (if wantZero then ArmCond.eq else ArmCond.ne).interp
        (StatusFlags.from_result (va &&& ~~~((1#n <<< k) - 1#n)) { c := false, v := false }) =
      o.evalBits va cb := by
  have hcond : (if wantZero then ArmCond.eq else ArmCond.ne).interp
        (StatusFlags.from_result (va &&& ~~~((1#n <<< k) - 1#n)) { c := false, v := false }) =
      if wantZero then (va &&& ~~~((1#n <<< k) - 1#n) == 0#n)
      else !(va &&& ~~~((1#n <<< k) - 1#n) == 0#n) := by
    cases wantZero <;>
      dsimp only [ArmCond.interp, ArmCond.toKraken, CondCode.interp, StatusFlags.from_result] <;>
      simp [BitVec.zero]
  have hcbPlus1 : ∀ {k' : Nat}, cb ≠ ~~~0#n → armCmpPow2? (cb + 1#n) = some k' →
      k' < n ∧ cb.toNat + 1 = 2 ^ k' := by
    intro k' hne' hk'
    rcases armCmpPow2?_spec hk' with ⟨hkpos, hklt, hcb1⟩
    have hcb_lt := cb.isLt
    have hltMax : cb.toNat + 1 < 2 ^ n :=
      Nat.lt_of_le_of_ne (by omega) fun heq => hne' (BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_not, BitVec.toNat_zero]; omega))
    have hpow : (1#n <<< k').toNat = 2 ^ k' := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hklt)]
    have h := congrArg BitVec.toNat hcb1
    have h1lt : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1lt,
      Nat.mod_eq_of_lt hltMax, hpow] at h
    exact ⟨hklt, h⟩
  rw [hcond]
  cases o with
  | ult =>
    dsimp only [armCmpRangeMask?] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq⟩
    rcases Prod.mk.inj heq with ⟨hk_eq, rfl⟩; subst hk_eq
    rcases armCmpPow2?_spec hk' with ⟨_, hklt, rfl⟩
    have hpow : (1#n <<< k').toNat = 2 ^ k' := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hklt)]
    simp [bv_and_hiMask_eq_zero hklt va, CmpOp.evalBits, BitVec.ult, hpow]
  | ule =>
    dsimp only [armCmpRangeMask?] at hm
    split at hm; · cases hm
    rename_i hne
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq⟩
    rcases Prod.mk.inj heq with ⟨hk_eq, rfl⟩; subst hk_eq
    obtain ⟨hklt, hcb_nat⟩ := hcbPlus1 (fun h => hne (beq_iff_eq.mpr h)) hk'
    simp only [↓reduceIte, bv_and_hiMask_eq_zero hklt va, CmpOp.evalBits, BitVec.ule]
    rw [Bool.eq_iff_iff]; simp; omega
  | ugt =>
    dsimp only [armCmpRangeMask?] at hm
    split at hm; · cases hm
    rename_i hne
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq⟩
    rcases Prod.mk.inj heq with ⟨hk_eq, rfl⟩; subst hk_eq
    obtain ⟨hklt, hcb_nat⟩ := hcbPlus1 (fun h => hne (beq_iff_eq.mpr h)) hk'
    simp only [Bool.false_eq_true, ↓reduceIte, bv_and_hiMask_eq_zero hklt va, CmpOp.evalBits,
      BitVec.ult]
    rw [Bool.eq_iff_iff]; simp; omega
  | uge =>
    dsimp only [armCmpRangeMask?] at hm
    rcases Option.map_eq_some_iff.mp hm with ⟨k', hk', heq⟩
    rcases Prod.mk.inj heq with ⟨hk_eq, rfl⟩; subst hk_eq
    rcases armCmpPow2?_spec hk' with ⟨_, hklt, rfl⟩
    have hpow : (1#n <<< k').toNat = 2 ^ k' := by
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hklt)]
    simp only [Bool.false_eq_true, ↓reduceIte, bv_and_hiMask_eq_zero hklt va, CmpOp.evalBits,
      BitVec.ule, hpow]
    rw [Bool.eq_iff_iff]; simp
  | eq | ne | slt | sle | sgt | sge => dsimp only [armCmpRangeMask?] at hm; cases hm

private theorem armCmpScr_powHalf_wp [Host] {scr : List (Reg × BitVec 64)} (o : CmpOp) {n : Nat}
    (hn : n ∈ [8, 16, 32, 64]) (hn' : n = 32 ∨ n = 64)
    (ra : XReg) (cb : BitVec n) (dst : PDst Reg Empty ArmCond .bool)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hra : (s.regs.getXReg ra).toBitVec.setWidth n = va) (hcb : cb = vb)
    (hcbNz : (cb != 0#n) = true) (hnone16 : (armCmpImmIns? (armWidthOf n) .X16 cb).isSome = false)
    (hc : (match o, dst with
      | .uge, .gpr (.reg d) =>
        some ([armIselInsI (.UBFM (zr d (armWidthOf n)) (zr ra (armWidthOf n)) (n - 1) (n - 1))],
          maskNone, scr)
      | _, _ =>
        match dst with
        | .flag cf =>
          if cf == armCmpCond o then
            some ([armIselInsI (.ADDS_s (xzr (armWidthOf n)) (zr ra (armWidthOf n)) (sh ra))],
              maskNZCV, scr)
          else none
        | .gpr (.reg d) =>
          some ([armIselInsI (.ADDS_s (xzr (armWidthOf n)) (zr ra (armWidthOf n)) (sh ra))] ++
            [armCset64I d (armCmpCond o)], maskNZCV, scr)
        | .gpr .SP => none
        | .vec _ => none) = some (c, clob, scrOut))
    (hoU : (o == .ult || o == .uge) = true) (hcbHalf : cb = 1#n <<< (n - 1))
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
      (∀ {lf}, armCmpFlagsOut o n (.gpr (.reg ra)) (.imm cb) dst = some lf →
        FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
        [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      (armCmpKeepSa o n (.gpr (.reg ra)) (.imm cb) dst = true →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  have hn3264 : (n == 32 || n == 64) = true := by rcases hn' with rfl | rfl <;> rfl
  have hspTrue : armCmpPow2Special o n cb dst = true := by
    dsimp only [armCmpPow2Special]
    rw [hn3264, hnone16]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hoU, hcbHalf,
      beq_self_eq_true, Bool.and_self, Bool.true_or]
  have hnofl : ∀ {lf}, armCmpFlagsOut o n (.gpr (.reg ra)) (.imm cb) dst = some lf → False := by
    intro lf hfl
    have hbad := (cmpScr_flagsExtract hn hfl).2.2.1
    simp [hcbNz, hspTrue] at hbad
  have hadds : ∀ (hfin : cmpScrFinish dst
      [armIselInsI (.ADDS_s (xzr (armWidthOf n)) (zr ra (armWidthOf n)) (sh ra))]
      (armCmpCond o) scr = some (c, clob, scrOut)),
      _root_.Program.wp (emitClean c) (fun s' =>
        armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
        (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
        (∀ {lf}, armCmpFlagsOut o n (.gpr (.reg ra)) (.imm cb) dst = some lf →
          FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
        armMach.mem s' = armMach.mem s ∧
        armMach.Frame armCondReads s s' (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
          [] clob ∧
        ScrOk armMach armScratch scrOut s' ∧
        (armCmpKeepSa o n (.gpr (.reg ra)) (.imm cb) dst = true →
          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
    intro hfin
    refine cmpScr_finish ?_ hfin hd
    rw [emitClean_cons, emitClean_nil]
    refine armWp_mono (armStatusScratch_after (armDirFallsTo_wp (Q := fun s' =>
        s' = { s with status := StatusFlags.adds (va + va) va va })
      fun {_} p next jmp Q hk => by
        rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl]
          simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero,
            Int.toNat_zero, BitVec.shiftLeft_zero, hra]
          exact hk _ rfl
        · rw [show armWidthOf 64 = .W64 from rfl]
          rw [BitVec.setWidth_eq] at hra
          simp only [t_step_simp, Reg64s.setRegOrZr_xzr, Int64.toInt_zero,
            Int.toNat_zero, BitVec.shiftLeft_zero, BitVec.setWidth_eq, hra]
          exact hk _ rfl) rfl
      (Machine.Frame.refl (M := armMach) armCondReads s armScratch [] maskNone)) ?_
    rintro sx ⟨hrx', hst, hdm, hfr⟩
    refine ⟨?_, fun hfl => False.elim (hnofl hfl), hdm, hfr,
      scrOk_of_keeps hscr (fun r _ => by
        cases r with | SP => simp [get_sp, hrx'] | reg x =>
          simpa [get_reg] using congrArg (fun rg => (rg.getXReg x).toBitVec) hrx'),
      fun _ => congrArg (fun rg => rg.getXReg .X16) hrx'⟩
    rw [hst, armCmp_adds_self_eval hn' o hoU va, ← hcbHalf, hcb]
  cases o <;> simp only [Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self] at hoU
  · exact hadds (by cases dst with
      | vec vr => exact vr.elim
      | flag cf => simpa [cmpScrFinish] using hc
      | gpr r => cases r with
        | SP => cases hc
        | reg d => simpa [cmpScrFinish] using hc)
  · cases dst with
    | vec vr => exact vr.elim
    | flag cf => exact hadds (by simpa [cmpScrFinish] using hc)
    | gpr r => cases r with
      | SP => simp at hc
      | reg d =>
        rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
        simp only [emitClean_cons, emitClean_nil]
        have hdScr : XRegOrSp.reg d ∉ armScratch :=
          hd (.reg d) (by simp [tupDstGprs])
        have hugeBit : va.getLsbD (n - 1) = CmpOp.uge.evalBits va vb := by
          rw [← hcb, hcbHalf, ← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
          have hpow : (1#n <<< (n - 1)).toNat = 2 ^ (n - 1) := by
            rcases hn' with rfl | rfl <;> decide
          simp [CmpOp.evalBits, BitVec.ule, hpow]
        rcases hn' with rfl | rfl
        · rw [show armWidthOf 32 = .W32 from rfl]
          refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
            simp only [t_step_simp]
            rw [evalUBFM_bit _ (by decide)]; exact hk _ rfl) ?_
          rintro s' rfl
          refine ⟨?_, ?_, fun hfl => False.elim (hnofl hfl), rfl,
            frame_wr d _ List.mem_cons_self maskNone,
            scrOk_wr_nonScr hscr hdScr,
            fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _
              (xreg_ne_scratch_of_not_mem hdScr).1⟩
          · simp only [Machine.PDstHolds, GprHolds, get_wr_same, RegWidth.bits,
              MemWidth.bits, hra, hugeBit]
            cases CmpOp.uge.evalBits va vb <;> decide
          · intro rd hrd; cases hrd
            refine abiGprHolds_bool_01' ?_
            simp only [get_wr_same, RegWidth.bits, MemWidth.bits, hra, hugeBit]
            cases CmpOp.uge.evalBits va vb <;> decide
        · rw [show armWidthOf 64 = .W64 from rfl]
          rw [BitVec.setWidth_eq] at hra
          refine armWp_mono (armDirFallsTo_wp fun {_} p next jmp Q hk => by
            simp only [t_step_simp]
            rw [evalUBFM_bit _ (by decide)]; exact hk _ rfl) ?_
          rintro s' rfl
          refine ⟨?_, ?_, fun hfl => False.elim (hnofl hfl), rfl,
            frame_wr d _ List.mem_cons_self maskNone,
            scrOk_wr_nonScr hscr hdScr,
            fun _ => Reg64s.getXReg_setXReg_of_ne _ _ _ _
              (xreg_ne_scratch_of_not_mem hdScr).1⟩
          · simp only [Machine.PDstHolds, GprHolds, get_wr_same, RegWidth.bits,
              MemWidth.bits, BitVec.setWidth_eq, hra, hugeBit]
            cases CmpOp.uge.evalBits va vb <;> decide
          · intro rd hrd; cases hrd
            refine abiGprHolds_bool_01' ?_
            simp only [get_wr_same, RegWidth.bits, MemWidth.bits,
              BitVec.setWidth_eq, hra, hugeBit]

theorem armCmpOpScr_wp [Host] {scr : List (Reg × BitVec 64)} (o : CmpOp) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    {s : MachineData}
    (hc : armCmpOpScrIns scr o n pa pb dst = some (c, clob, scrOut))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hscr : ScrOk armMach armScratch scr s)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
      (∀ rd, dst = .gpr rd → AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
      (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
        FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
        [] clob ∧
      ScrOk armMach armScratch scrOut s' ∧
      (armCmpKeepSa o n pa pb dst = true →
        s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
  have keepWrap : ∀ {sy : MachineData} {P : MachineData → Prop},
      (P sy ∧ (((n = 32 ∨ n = 64) ∧ (∃ rx, pa = .gpr (.reg rx))) →
        sy.regs.getXReg .X16 = s.regs.getXReg .X16)) →
      (armCmpKeepSa o n pa pb dst = true → (n = 32 ∨ n = 64) ∧ (∃ rx, pa = .gpr (.reg rx))) →
      P sy ∧ (armCmpKeepSa o n pa pb dst = true → sy.regs.getXReg .X16 = s.regs.getXReg .X16) :=
    fun ⟨hp, hx⟩ hk => ⟨hp, fun h => hx (hk h)⟩
  delta armCmpOpScrIns at hc
  by_cases hbadw : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hbadw] at hc; cases hc
  · rw [ite_eq_right hbadw] at hc
    have hn : n ∈ [8, 16, 32, 64] := by
      have h := not_not_eq_true hbadw
      simpa only [List.contains_eq_mem, decide_eq_true_eq] using h
    cases pa with
    | vec vr => exact vr.elim
    | gpr r => cases r with
      | SP => cases pb with
        | vec vr => exact vr.elim
        | imm _ | gpr _ => dsimp only at hc; simp [armArgInScr] at hc
      | reg ra => cases pb with
        | vec vr => exact vr.elim
        | gpr r2 => cases r2 with
          | SP => dsimp only at hc; simp [armArgInScr] at hc
          | reg rb =>
            dsimp only at hc; simp only [bind, Option.bind_eq_some_iff] at hc
            rcases hc with ⟨⟨ca', ra', scr₁⟩, ha, ⟨cb', rb', scr₂⟩, hb, hfin⟩
            refine armWp_mono (cmpScr_fallback o hn ha hb hga hgb hd hscr hpa hpb
              (fun hfl => (cmpScr_flagsExtract hn hfl).2) hfin) ?_
            rintro sy ⟨h1, h2, h3, h4, h5, h6, hx⟩
            exact ⟨h1, h2, h3, h4, h5, h6, fun hk => hx (by
              delta armCmpKeepSa at hk; dsimp only at hk
              simp only [Bool.or_eq_true, beq_iff_eq] at hk
              exact ⟨hk, ra, rfl⟩)⟩
        | imm cb =>
          dsimp only at hc
          have hra : (s.regs.getXReg ra).toBitVec.setWidth n = va := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpa.2
          have hcb : cb = vb := hpb
          have hlfT : ∀ {lf}, armCmpFlagsOut o n (.gpr (.reg ra)) (.imm cb) dst = some lf →
              lf = true := fun hfl => (cmpScr_flagsExtract hn hfl).2.2.2
          by_cases hcb0 : cb == 0#n
          · simp only [hcb0, ↓reduceIte] at hc
            have hvb0 : vb = 0#n := hcb.symm.trans (beq_iff_eq.mp hcb0)
            cases hzc : armZeroCmpIns? o n ra dst with
            | some rz =>
              rw [hzc] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              refine armWp_mono (armZeroCmpScr_wp hn o ra dst hzc hra hd hscr) ?_
              rintro sy ⟨h1, h1a, h2, h3, h4, hx16⟩
              refine ⟨hvb0 ▸ h1, fun rd hrd => hvb0 ▸ h1a rd hrd, fun hfl => ?_,
                h2, h3, h4, fun _ => hx16⟩
              have hbad := (cmpScr_flagsExtract hn hfl).2.1
              simp [hcb0, hzc] at hbad
            | none =>
              rw [hzc] at hc
              by_cases hn3264 : (n == 32 || n == 64) = true
              · have hn' : n = 32 ∨ n = 64 := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
                simp only [hn3264, ↓reduceIte] at hc
                rcases option_none_or_some (armCmpImmIns? (armWidthOf n) ra cb) with
                  hnone | ⟨cmp, hcmp⟩
                · rw [hnone] at hc; cases hc
                · rw [hcmp] at hc
                  have hw : (armWidthOf n).bits = n := by rcases hn' with rfl | rfl <;> rfl
                  refine cmpScr_finish
                    (armWp_mono (armCmpImm_regs_wp hn' (armWidthOf n) hw ra cb hcmp s) ?_) hc hd
                  rintro s₁ ⟨hr₁, hst, hdm, hfr⟩; rw [hra, hcb] at hst
                  refine ⟨hst ▸ armCmpCond_subs hn' o va vb, ?_, hdm, hfr,
                    scrOk_of_keeps hscr (fun r _ => by cases r <;> simp [get_reg, get_sp, hr₁]),
                    fun _ => congrArg (fun rg => rg.getXReg .X16) hr₁⟩
                  · intro lf hfl; obtain rfl := hlfT hfl; exact cmp_sub3264 hn' hst
              · have hn' : n = 8 ∨ n = 16 := by
                  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | simp at hn3264
                simp only [hn3264, Bool.false_eq_true, ↓reduceIte] at hc
                by_cases hsgn : armIsSignedCmp o = true
                · simp only [hsgn, ↓reduceIte] at hc
                  exact cmp_cmn816_wp hn' o o hsgn ra (.gpr (.reg ra)) (.imm cb) dst hra hd hscr
                    (hvb0 ▸ rfl)
                    (fun hfl => by
                      have hbad := (cmpScr_flagsExtract hn hfl).2.1
                      simp [hcb0, hn3264] at hbad)
                    (by cases dst with
                      | vec vr => exact vr.elim
                      | flag cf => simpa [cmpScrFinish] using hc
                      | gpr r => cases r with
                        | SP => cases hc
                        | reg d => simpa [cmpScrFinish] using hc)
                · split at hc
                  · exact absurd ‹_› hsgn
                  rcases option_none_or_some (armCmpImmIns? .W32 .X16 0#32) with
                    hnone | ⟨cmp, hcmp⟩
                  · rw [hnone] at hc; cases hc
                  · rw [hcmp] at hc
                    have hcb0' : cb = 0#n := beq_iff_eq.mp hcb0
                    have hsgnF : armIsSignedCmp o = false := Bool.eq_false_iff.mpr hsgn
                    have hc32 : cb.setWidth 32 = 0#32 := by
                      rw [hcb0']; rcases hn' with rfl | rfl <;> decide
                    refine armWp_mono (cmpScr_imm816 o hn hn' false ra _ _ dst o hra hd hscr
                      ⟨rfl, rfl, hcb.symm⟩
                      (by
                      cases dst with
                        | vec vr => exact vr.elim
                        | flag cf => simpa [cmpScrFinish, hc32, hcmp, hsgnF, armExt32I] using hc
                        | gpr r => cases r with
                          | SP => cases hc
                          | reg d =>
                            simpa [cmpScrFinish, hc32, hcmp, hsgnF, armExt32I,
                              List.append_assoc] using hc)
                      (fun hfl => ⟨fun _ => hlfT hfl, fun h => (by cases h)⟩)) ?_
                    rintro sy ⟨h1, h2, h3, h4, h5, h6, _⟩
                    exact ⟨h1, h2, h3, h4, h5, h6, fun hk => by
                      delta armCmpKeepSa at hk; dsimp only at hk
                      simp [hn3264, hzc] at hk⟩
          · simp only [hcb0, Bool.false_eq_true, ↓reduceIte] at hc; split at hc
            · rename_i hn3264
              have hn' : n = 32 ∨ n = 64 := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
              rcases option_none_or_some (armCmpImmIns? (armWidthOf n) ra cb) with
                hnone | ⟨cmp, hcmp⟩
              · simp only [hnone] at hc
                have hcbNz : (cb != 0#n) = true := by
                  simp only [bne_iff_ne, ne_eq]
                  exact fun h => hcb0 (beq_iff_eq.mpr h)
                have hnone16 : (armCmpImmIns? (armWidthOf n) .X16 cb).isSome = false := by
                  rw [← armCmpImmIns?_isSome_indep (armWidthOf n) ra .X16 cb, hnone]; rfl
                by_cases hpowHalf : ((o == .ult || o == .uge) && cb == (1#n <<< (n - 1))) = true
                · simp only [hpowHalf, ↓reduceIte] at hc
                  simp only [Bool.and_eq_true, beq_iff_eq] at hpowHalf
                  exact armCmpScr_powHalf_wp o hn hn' ra cb dst hra hcb hcbNz hnone16
                    hc hpowHalf.1 hpowHalf.2 hd hscr
                · simp only [hpowHalf, Bool.false_eq_true, ↓reduceIte] at hc
                  have hfbRange : (do
                      let (cb', rb, scr') ← armArgInScr scr .X17 (.imm cb)
                      cmpScrFinish dst
                        (cb' ++ [armIselInsI (.SUBS_s (xzr (armWidthOf n)) (zr ra (armWidthOf n))
                          (sh rb))]) (armCmpCond o) scr') = some (c, clob, scrOut) →
                      _root_.Program.wp (emitClean c) (fun s' =>
                        armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
                        (∀ rd, dst = .gpr rd →
                          AbiGprHolds (armMach.getGpr s' rd) .bool (o.evalBits va vb)) ∧
                        (∀ {lf}, armCmpFlagsOut o n (.gpr (.reg ra)) (.imm cb) dst = some lf →
                          FlagCmpOk armMach armGpr s' (if lf then va else vb)
                            (if lf then vb else va) false) ∧
                        armMach.mem s' = armMach.mem s ∧
                        armMach.Frame armCondReads s s'
                          (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch) [] clob ∧
                        ScrOk armMach armScratch scrOut s' ∧
                        (armCmpKeepSa o n (.gpr (.reg ra)) (.imm cb) dst = true →
                          s'.regs.getXReg .X16 = s.regs.getXReg .X16)) (fun _ _ => False) s := by
                    intro hdo
                    simp only [bind, Option.bind_eq_some_iff] at hdo
                    rcases hdo with ⟨⟨cb', rb', scr₂⟩, hb, hfin⟩
                    have hfb' := cmpScr_fallback o hn (ca := []) (ra := ra) (clob := clob)
                      (scrOut := scrOut) rfl hb hga hgb hd hscr hpa hpb hlfT (by
                        simp only [hn3264, ↓reduceIte]; exact hfin)
                    refine armWp_mono hfb' ?_
                    rintro sy ⟨h1, h2, h3, h4, h5, h6, hx⟩
                    exact ⟨h1, h2, h3, h4, h5, h6, fun _ => hx ⟨hn', ra, rfl⟩⟩
                  cases hrm : armCmpRangeMask? o cb with
                  | none =>
                    rw [hrm] at hc
                    exact hfbRange (by cases dst with
                      | vec vr => exact vr.elim
                      | flag cf => exact hc
                      | gpr r => cases r with
                        | SP => exact hc
                        | reg d => simpa [cmpScrFinish, List.append_assoc] using hc)
                  | some kw =>
                    rcases kw with ⟨k, wantZero⟩
                    rw [hrm] at hc
                    cases dst with
                    | vec vr => exact vr.elim
                    | flag cf => exact hfbRange hc
                    | gpr r => cases r with
                      | SP => exact hfbRange hc
                      | reg d =>
                        simp only [Option.some.injEq, Prod.mk.injEq] at hc
                        rcases hc with ⟨rfl, rfl, rfl⟩
                        have hspTrue : armCmpPow2Special o n cb (.gpr (.reg d)) = true := by
                          dsimp only [armCmpPow2Special]
                          rw [hn3264, hnone16, hrm]
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            Option.isSome_some, Bool.or_true]
                        have hnofl : ∀ {lf},
                            armCmpFlagsOut o n (.gpr (.reg ra)) (.imm cb) (.gpr (.reg d)) =
                              some lf → False := by
                          intro lf hfl
                          have hbad := (cmpScr_flagsExtract hn hfl).2.2.1
                          simp [hcbNz, hspTrue] at hbad
                        refine cmpScr_finish (cmpCode := [armIselInsI (.ANDS_i (xzr (armWidthOf n))
                            (zr ra (armWidthOf n))
                            (.int64 (Int64.ofBitVec ((~~~((1#n <<< k) - 1#n)).setWidth 64))))])
                          (cond := if wantZero then .eq else .ne) (scrMid := scr) ?_ rfl hd
                        rw [emitClean_cons, emitClean_nil]
                        refine armWp_mono (armAndsImm_wp (armWidthOf n) ra
                          ((~~~((1#n <<< k) - 1#n)).setWidth 64) s) ?_
                        rintro sx rfl
                        refine ⟨?_, fun hfl => False.elim (hnofl hfl), rfl,
                          frame_setStatus _ _, hscr, fun _ => rfl⟩
                        rcases hn' with rfl | rfl
                        · rw [show armWidthOf 32 = .W32 from rfl]
                          simp only [RegWidth.bits, MemWidth.bits,
                            BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
                            BitVec.setWidth_eq, hra]
                          rw [← hcb]; exact armCmpRangeMask_eval o hrm va
                        · rw [show armWidthOf 64 = .W64 from rfl]
                          rw [BitVec.setWidth_eq] at hra
                          simp only [RegWidth.bits, MemWidth.bits, BitVec.setWidth_eq, hra]
                          rw [← hcb]; exact armCmpRangeMask_eval o hrm va
              · simp only [hcmp] at hc
                have hw : (armWidthOf n).bits = n := by rcases hn' with rfl | rfl <;> rfl
                refine cmpScr_finish
                  (armWp_mono (armCmpImm_regs_wp hn' (armWidthOf n) hw ra cb hcmp s) ?_) hc hd
                rintro s₁ ⟨hr₁, hst, hdm, hfr⟩; rw [hra, hcb] at hst
                refine ⟨hst ▸ armCmpCond_subs hn' o va vb, ?_, hdm, hfr,
                  scrOk_of_keeps hscr (fun r _ => by cases r <;> simp [get_reg, get_sp, hr₁]),
                  fun _ => congrArg (fun rg => rg.getXReg .X16) hr₁⟩
                · intro lf hfl; obtain rfl := hlfT hfl; exact cmp_sub3264 hn' hst
            · rename_i hn816
              have hn' : n = 8 ∨ n = 16 := by
                rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
              refine armWp_mono (cmpScr_imm816 o hn hn' false ra _ _ dst o hra hd hscr
                ⟨rfl, rfl, hcb.symm⟩
                (by cases hci' : armCmpImmIns? .W32 .X16
                      (if armIsSignedCmp o then vb.signExtend 32 else vb.setWidth 32) <;>
                    cases dst with
                    | vec vr => exact vr.elim
                    | flag cf => simpa [hcb, hci', cmpScrFinish] using hc
                    | gpr r => cases r with
                      | SP => simp [hcb, hci'] at hc
                      | reg d => simpa [hcb, hci', cmpScrFinish, List.append_assoc] using hc)
                (fun hfl => ⟨fun _ => hlfT hfl, fun h => (by cases h)⟩)) ?_
              rintro sy ⟨h1, h2, h3, h4, h5, h6, _⟩
              exact ⟨h1, h2, h3, h4, h5, h6, fun hk => by
                delta armCmpKeepSa at hk; dsimp only at hk; simp [hn816, hcb0] at hk⟩
    | imm ca => cases pb with
      | vec vr => exact vr.elim
      | imm _ =>
        dsimp only at hc; simp only [bind, Option.bind_eq_some_iff] at hc
        rcases hc with ⟨⟨ca', ra', scr₁⟩, ha, ⟨cb', rb', scr₂⟩, hb, hfin⟩
        refine armWp_mono (cmpScr_fallback o hn ha hb hga hgb hd hscr hpa hpb
          (fun hfl => False.elim (cmpScr_flagsExtract hn hfl).2) hfin) ?_
        rintro sy ⟨h1, h2, h3, h4, h5, h6, _⟩
        exact ⟨h1, h2, h3, h4, h5, h6, fun hk => by delta armCmpKeepSa at hk; cases hk⟩
      | gpr r => cases r with
        | SP => dsimp only at hc; simp [armArgInScr] at hc
        | reg rb =>
          dsimp only at hc
          have hrb : (s.regs.getXReg rb).toBitVec.setWidth n = vb := by
            simpa [Machine.PArgHolds, GprHolds, get_reg] using hpb.2
          have hca : ca = va := hpa
          by_cases hca0 : ca == 0#n
          · simp only [hca0, ↓reduceIte] at hc
            have hva0 : va = 0#n := hca.symm.trans (beq_iff_eq.mp hca0)
            have hlfF : ∀ {lf}, armCmpFlagsOut o n (.imm ca) (.gpr (.reg rb)) dst = some lf →
                lf = false := fun hfl => by
              have h := (cmpScr_flagsExtract hn hfl).2
              simp only [hca0, ↓reduceIte] at h; exact h.2.2
            cases hzc : armZeroCmpIns? o.swap n rb dst with
            | some rz =>
              rw [hzc] at hc; rcases Option.some.inj hc with ⟨rfl, rfl, rfl⟩
              refine armWp_mono (armZeroCmpScr_wp hn o.swap rb dst hzc hrb hd hscr) ?_
              rintro sy ⟨h1, h1a, h2, h3, h4, hx16⟩
              refine ⟨by rw [CmpOp.swap_evalBits] at h1; exact hva0 ▸ h1, fun rd hrd => by
                rw [CmpOp.swap_evalBits] at h1a; exact hva0 ▸ h1a rd hrd, fun hfl => ?_,
                h2, h3, h4, fun _ => hx16⟩
              have h := (cmpScr_flagsExtract hn hfl).2; simp [hca0, hzc] at h
            | none =>
              rw [hzc] at hc
              by_cases hn3264 : (n == 32 || n == 64) = true
              · have hn' : n = 32 ∨ n = 64 := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
                simp only [hn3264, ↓reduceIte] at hc
                rcases option_none_or_some (armCmpImmIns? (armWidthOf n) rb ca) with
                  hnone | ⟨cmp, hcmp⟩
                · rw [hnone] at hc; cases hc
                · rw [hcmp] at hc
                  have hw : (armWidthOf n).bits = n := by rcases hn' with rfl | rfl <;> rfl
                  refine cmpScr_finish
                    (armWp_mono (armCmpImm_regs_wp hn' (armWidthOf n) hw rb ca hcmp s) ?_) hc hd
                  rintro s₁ ⟨hr₁, hst, hdm, hfr⟩; rw [hrb, hca] at hst
                  refine ⟨?_, ?_, hdm, hfr,
                    scrOk_of_keeps hscr (fun r _ => by cases r <;> simp [get_reg, get_sp, hr₁]),
                    fun _ => congrArg (fun rg => rg.getXReg .X16) hr₁⟩
                  · rw [hst, armCmpCond_subs hn' o.swap vb va, CmpOp.swap_evalBits]
                  · intro lf hfl; obtain rfl := hlfF hfl; exact cmp_sub3264 hn' hst
              · have hn' : n = 8 ∨ n = 16 := by
                  rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;>
                    first | exact Or.inl rfl | exact Or.inr rfl | simp at hn3264
                simp only [hn3264, Bool.false_eq_true, ↓reduceIte] at hc
                by_cases hsgn : armIsSignedCmp o = true
                · simp only [hsgn, ↓reduceIte] at hc
                  have hsgn' : armIsSignedCmp o.swap = true := by cases o <;> exact hsgn
                  exact cmp_cmn816_wp hn' o o.swap hsgn' rb (.imm ca) (.gpr (.reg rb)) dst
                    hrb hd hscr (by rw [CmpOp.swap_evalBits, hva0])
                    (fun hfl => by
                      have h := (cmpScr_flagsExtract hn hfl).2
                      simp [hca0, hn3264] at h)
                    (by cases dst with
                      | vec vr => exact vr.elim
                      | flag cf => simpa [cmpScrFinish] using hc
                      | gpr r => cases r with
                        | SP => cases hc
                        | reg d => simpa [cmpScrFinish] using hc)
                · split at hc
                  · exact absurd ‹_› hsgn
                  rcases option_none_or_some (armCmpImmIns? .W32 .X16 0#32) with
                    hnone | ⟨cmp, hcmp⟩
                  · rw [hnone] at hc; cases hc
                  · rw [hcmp] at hc
                    have hca0' : ca = 0#n := beq_iff_eq.mp hca0
                    have hsgnF : armIsSignedCmp o = false := Bool.eq_false_iff.mpr hsgn
                    have hc32 : ca.setWidth 32 = 0#32 := by
                      rw [hca0']; rcases hn' with rfl | rfl <;> decide
                    refine armWp_mono (cmpScr_imm816 o hn hn' true rb _ _ dst o.swap hrb hd hscr
                      ⟨rfl, hca.symm, rfl⟩
                      (by
                      cases dst with
                        | vec vr => exact vr.elim
                        | flag cf => simpa [cmpScrFinish, hc32, hcmp, hsgnF, armExt32I] using hc
                        | gpr r => cases r with
                          | SP => cases hc
                          | reg d =>
                            simpa [cmpScrFinish, hc32, hcmp, hsgnF, armExt32I,
                              List.append_assoc] using hc)
                      (fun hfl => ⟨fun h => (by cases h), fun _ => hlfF hfl⟩)) ?_
                    rintro sy ⟨h1, h2, h3, h4, h5, h6, _⟩
                    exact ⟨h1, h2, h3, h4, h5, h6, fun hk => by
                      delta armCmpKeepSa at hk; dsimp only at hk
                      simp [hca0, hn3264, hzc] at hk⟩
          · simp only [hca0, Bool.false_eq_true, ↓reduceIte] at hc; split at hc
            · rename_i hn3264
              have hn' : n = 32 ∨ n = 64 := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hn3264; exact hn3264
              rcases option_none_or_some (armCmpImmIns? (armWidthOf n) rb ca) with
                hnone | ⟨cmp, hcmp⟩
              · simp only [hnone, bind, Option.bind_eq_some_iff] at hc
                rcases hc with ⟨⟨ca', ra', scr₁⟩, ha, hfin⟩
                have hlfT : ∀ {lf}, armCmpFlagsOut o n (.imm ca) (.gpr (.reg rb)) dst = some lf →
                    lf = true := fun hfl => by
                  have h := (cmpScr_flagsExtract hn hfl).2
                  simp [hca0, hn3264, hnone] at h; exact h
                have hfb' := cmpScr_fallback o hn (cb := []) (rb := rb) (clob := clob)
                  (scrOut := scrOut) ha rfl hga hgb hd hscr hpa hpb hlfT (by
                    simp only [hn3264, ↓reduceIte, List.append_nil]
                    cases dst with
                    | vec vr => exact vr.elim
                    | flag cf => simpa [cmpScrFinish] using hfin
                    | gpr r => cases r with
                      | SP => simp at hfin
                      | reg d => simpa [cmpScrFinish, List.append_assoc] using hfin)
                refine armWp_mono hfb' ?_
                · rintro sy ⟨h1, h2, h3, h4, h5, h6, _⟩
                  exact ⟨h1, h2, h3, h4, h5, h6, fun hk => by
                    delta armCmpKeepSa at hk; dsimp only at hk
                    simp [hca0, hnone] at hk⟩
              · simp only [hcmp] at hc
                have hw : (armWidthOf n).bits = n := by rcases hn' with rfl | rfl <;> rfl
                have hlfF : ∀ {lf}, armCmpFlagsOut o n (.imm ca) (.gpr (.reg rb)) dst = some lf →
                    lf = false := fun hfl => by
                  have h := (cmpScr_flagsExtract hn hfl).2
                  simp [hca0, hn3264, hcmp] at h; exact h
                refine cmpScr_finish
                  (armWp_mono (armCmpImm_regs_wp hn' (armWidthOf n) hw rb ca hcmp s) ?_) hc hd
                rintro s₁ ⟨hr₁, hst, hdm, hfr⟩; rw [hrb, hca] at hst
                refine ⟨?_, ?_, hdm, hfr,
                  scrOk_of_keeps hscr (fun r _ => by cases r <;> simp [get_reg, get_sp, hr₁]),
                  fun _ => congrArg (fun rg => rg.getXReg .X16) hr₁⟩
                · rw [hst, armCmpCond_subs hn' o.swap vb va, CmpOp.swap_evalBits]
                · intro lf hfl; obtain rfl := hlfF hfl; exact cmp_sub3264 hn' hst
            · rename_i hn816
              have hn' : n = 8 ∨ n = 16 := by
                rcases mem_armWidths hn with rfl | rfl | rfl | rfl <;> simp at hn816 ⊢
              have hlfF : ∀ {lf}, armCmpFlagsOut o n (.imm ca) (.gpr (.reg rb)) dst = some lf →
                  lf = false := fun hfl => by
                have h := (cmpScr_flagsExtract hn hfl).2; simp [hca0, hn816] at h; exact h
              refine armWp_mono (cmpScr_imm816 o hn hn' true rb _ _ dst o.swap hrb hd hscr
                ⟨rfl, hca.symm, rfl⟩
                (by cases hci' : armCmpImmIns? .W32 .X16
                      (if armIsSignedCmp o then va.signExtend 32 else va.setWidth 32) <;>
                    cases dst with
                    | vec vr => exact vr.elim
                    | flag cf => simpa [hca, hci', cmpScrFinish] using hc
                    | gpr r => cases r with
                      | SP => simp [hca, hci'] at hc
                      | reg d => simpa [hca, hci', cmpScrFinish, List.append_assoc] using hc)
                (fun hfl => ⟨fun h => (by cases h), fun _ => hlfF hfl⟩)) ?_
              rintro sy ⟨h1, h2, h3, h4, h5, h6, _⟩
              exact ⟨h1, h2, h3, h4, h5, h6, fun hk => by
                delta armCmpKeepSa at hk; dsimp only at hk; simp [hca0, hn816] at hk⟩


theorem armCmpOpScrIns_nil_fst (o : CmpOp) (n : Nat)
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool) :
    (armCmpOpScrIns [] o n pa pb dst).map (fun (c, cl, _) => (c, cl)) =
      armCmpOpIns o n pa pb dst :=
  rfl

theorem armCmpOp_wp [Host] (o : CmpOp) {n : Nat}
    (pa pb : PArg Reg Empty ArmCond (.bits n)) (dst : PDst Reg Empty ArmCond .bool)
    {va vb : BitVec n} {c : List Instr} {clob : FlagMask} {s : MachineData}
    (hc : armCmpOpIns o n pa pb dst = some (c, clob))
    (hga : ∀ r ∈ pa.gprs, r ∉ armScratch) (hgb : ∀ r ∈ pb.gprs, r ∉ armScratch)
    (hd : ∀ r ∈ tupDstGprs (ts := [.bool]) (dst, ()), r ∉ armScratch)
    (hpa : armMach.PArgHolds s (.bits n) pa va) (hpb : armMach.PArgHolds s (.bits n) pb vb) :
    _root_.Program.wp (emitClean c) (fun s' =>
      armMach.PDstHolds s' .bool dst (o.evalBits va vb) ∧
      (∀ {lf}, armCmpFlagsOut o n pa pb dst = some lf →
        FlagCmpOk armMach armGpr s' (if lf then va else vb) (if lf then vb else va) false) ∧
      armMach.mem s' = armMach.mem s ∧
      armMach.Frame armCondReads s s' (tupDstGprs (ts := [.bool]) (dst, ()) ++ armScratch)
        [] clob) (fun _ _ => False) s := by
  unfold armCmpOpIns at hc
  rw [Option.map_eq_some_iff] at hc
  rcases hc with ⟨⟨c', clob', scrOut⟩, hc', hpair⟩
  cases hpair
  exact armWp_mono (armCmpOpScr_wp o pa pb dst hc' hga hgb hd (scrOk_nil s) hpa hpb)
    fun _ ⟨hp, _, hfl, hm, hfr, _⟩ => ⟨hp, hfl, hm, hfr⟩

/-! ## `PureIns` Bounds for Division/Remainder & Compare Ops -/

theorem armDivRemOpIns_pure {k n pa pb d ci cl}
    (h : armDivRemOpIns k n pa pb d = some (ci, cl)) : PureIns 12 ci := by
  delta armDivRemOpIns at h
  by_cases hw : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hw] at h; cases h
  · rw [ite_eq_right hw] at h
    cases k <;> dsimp only at h <;>
      simp only [ite_true, ite_false, Bool.false_eq_true] at h <;> split at h
    all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
    all_goals pure_ins h

private theorem armCmpDstScr_pure {m : Nat} {cmpCode : List Instr} {cond : ArmCond}
    {dst : PDst Reg Empty ArmCond Ty.bool} {scrOut : List (Reg × BitVec 64)}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (hm : (match dst with
      | PDst.flag c => if (c == cond) = true then
          some (cmpCode, maskNZCV, scrOut) else none
      | PDst.gpr (XRegOrSp.reg d) =>
          some (cmpCode ++ [armCset64I d cond], maskNZCV, scrOut)
      | PDst.gpr XRegOrSp.SP => none
      | PDst.vec _ => none) = some (ci, cl, scr'))
    (hc : PureIns m cmpCode) : PureIns (m + 1) ci := by
  cases dst <;> try cases ‹Reg›
  all_goals pure_ins hm

macro_rules
  | `(tactic| pure_ins_raw) => `(tactic| (apply armCmpDstScr_pure; assumption; pure_ins_raw))

theorem armCmpOpScrIns_pure {scr o n pa pb dst ci cl scr'}
    (h : armCmpOpScrIns scr o n pa pb dst = some (ci, cl, scr')) : PureIns 12 ci := by
  delta armCmpOpScrIns at h
  by_cases hw : (![8, 16, 32, 64].contains n) = true
  · rw [ite_eq_left hw] at h; cases h
  · rw [ite_eq_right hw] at h
    cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
    all_goals try cases ‹Reg›
    all_goals try cases ‹Reg›
    all_goals pure_ins h

theorem armCmpOpIns_pure {o n pa pb dst ci cl}
    (h : armCmpOpIns o n pa pb dst = some (ci, cl)) : PureIns 12 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armCmpOpScrIns_pure h1

end LeanQbe.T.Arm64
