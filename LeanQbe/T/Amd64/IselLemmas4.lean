module

public import LeanQbe.T.Amd64.IselLemmas3
import Kraken.X64.Parser

/-!
# x64 Scalar `GprTarget` Proofs — Part 4

Functional correctness (`_root_.Program.wp`) of `opDiv`, `opAddc`, `opSubb`, and `opMulw`,
plus additional `ParserChecks` against `Kraken.X64.Parser`.
(Top-level `supportsScalarOp` 1-for-1, `x64Gpr_op_spec`, and `x64GprSpec` follow.)
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

section ParserChecks
open Kraken.X64.Parser

example : ⸨prog| negb %r10b ⸩ = [ins8 (.neg (.reg (b8 .r10)))] := rfl
example : ⸨prog| sbbl $1, %eax ⸩ = [ins32 (.sbb (.reg (d .rax)) (.imm (.int64 1)))] := rfl
example : ⸨prog| adcxq %r11, %rax ⸩ = [ins (.adcx (q .rax) (.reg (q .r11)))] := rfl
example : ⸨prog| adoxl %r11d, %eax ⸩ = [ins32 (.adox (d .rax) (.reg (d .r11)))] := rfl
example : ⸨prog| mull %r11d ⸩ = [ins32 (.mul (.reg (d .r11)))] := rfl
example : ⸨prog| imull %r11d ⸩ = [ins32 (.imul1 (.reg (d .r11)))] := rfl
example : ⸨prog| divq %r11 ⸩ = [ins (.div (.reg (q .r11)))] := rfl
example : ⸨prog| idivl %r11d ⸩ = [ins32 (.idiv (.reg (d .r11)))] := rfl
example : ⸨prog| seto %al; movzbl %al, %eax ⸩ = setccMove .rax .o := rfl

end ParserChecks

public section

/-! ## 1. BitVec / Integer Arithmetic Helpers for `div`, `adc`, `sbb`, and `mulw` -/

private theorem sshiftRight_last_eq {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.sshiftRight (w - 1) = if x.msb then BitVec.allOnes w else 0#w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_sshiftRight]
  have hnle : ¬(w ≤ i) := Nat.not_le.mpr hi
  cases i with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_lt hw (by decide : 0 < 1), hnle, ↓reduceIte, decide_false,
      Bool.not_false, Bool.true_and, ← BitVec.msb_eq_getLsbD_last x]
    cases x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, hi, decide_true]
  | succ j =>
    have hge : ¬(w - 1 + (j + 1) < w) := Nat.not_lt.mpr (by
      rw [← Nat.add_assoc, Nat.add_right_comm, Nat.sub_add_cancel hw]; exact Nat.le_add_right w j)
    simp only [hge, hnle, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
    cases x.msb <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero, hi, decide_true]

private theorem int_natAbs_le_of_bounds {m : Nat} {x : Int}
    (h1 : -(m : Int) ≤ x) (h2 : x ≤ (m : Int)) : x.natAbs ≤ m :=
  (Int.le_total 0 x).elim (fun hp => Int.ofNat_le.mp (Int.natAbs_of_nonneg hp ▸ h2)) fun hn => by
    have h3 : -x ≤ (m : Int) := by have := Int.neg_le_neg h1; rwa [Int.neg_neg] at this
    have h4 : (x.natAbs : Int) = -x := by
      have := Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos hn); rwa [Int.natAbs_neg] at this
    exact Int.ofNat_le.mp (h4 ▸ h3)

private theorem int_bounds_of_natAbs_lt {m : Nat} {x : Int} (h : x.natAbs < m) :
    -(m : Int) ≤ x ∧ x < (m : Int) := by
  have h1 : (x.natAbs : Int) < (m : Int) := Int.ofNat_lt.mpr h
  rcases Int.le_total 0 x with hp | hn
  · exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg m)) hp,
      Int.natAbs_of_nonneg hp ▸ h1⟩
  · have h4 : (x.natAbs : Int) = -x := by
      have := Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos hn); rwa [Int.natAbs_neg] at this
    exact ⟨Int.le_of_lt (by have := Int.neg_lt_neg (h4 ▸ h1); rwa [Int.neg_neg] at this),
      Int.lt_of_le_of_lt hn (Int.lt_of_le_of_lt (Int.natCast_nonneg _) h1)⟩

theorem sdiv_bounds {n : Nat} (hn : 1 < n) (a b : BitVec n)
    (hdef : LeanQbe.T.sdivDefined a b = true) :
    b ≠ 0#n ∧
    (-(2 ^ (n - 1) : Int) ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt < (2 ^ (n - 1) : Int)) ∧
    (-(2 ^ (n - 1) : Int) ≤ a.toInt.tmod b.toInt ∧ a.toInt.tmod b.toInt < (2 ^ (n - 1) : Int)) := by
  have hb0 : b ≠ 0#n := by intro hb; subst hb; simp [LeanQbe.T.sdivDefined] at hdef
  have hnotmin : ¬ (a = BitVec.intMin n ∧ b = BitVec.allOnes n) := by
    intro ⟨ha, hb⟩; subst ha hb; simp [LeanQbe.T.sdivDefined] at hdef
  have hcast : ((2 ^ (n - 1) : Nat) : Int) = (2 ^ (n - 1) : Int) := by norm_cast
  have ha_ge : -((2 ^ (n - 1) : Nat) : Int) ≤ a.toInt := by
    rw [hcast]; simpa using BitVec.le_toInt a
  have ha_lt : a.toInt < ((2 ^ (n - 1) : Nat) : Int) := hcast ▸ BitVec.toInt_lt
  have hb_ge : -((2 ^ (n - 1) : Nat) : Int) ≤ b.toInt := by
    rw [hcast]; simpa using BitVec.le_toInt b
  have hb_lt : b.toInt < ((2 ^ (n - 1) : Nat) : Int) := hcast ▸ BitVec.toInt_lt
  have hb_ne0 : b.toInt ≠ 0 := fun h => hb0 (BitVec.toInt_inj.1 (by simpa using h))
  have hn0 : 0 < n := Nat.lt_trans (by decide) hn
  have hq_range : -(2 ^ (n - 1) : Int) ≤ a.toInt.tdiv b.toInt ∧
      a.toInt.tdiv b.toInt < (2 ^ (n - 1) : Int) := by
    rw [← hcast]
    by_cases hneg1 : b.toInt = -1
    · have hb_ones : b = BitVec.allOnes n :=
        BitVec.toInt_inj.1 (by simp [BitVec.toInt_allOnes, hn0, hneg1])
      have ha_nmin : a.toInt ≠ -((2 ^ (n - 1) : Nat) : Int) := fun ha_min =>
        hnotmin ⟨BitVec.toInt_inj.1 (by
          rw [BitVec.toInt_intMin, ha_min,
            Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.sub_lt hn0 (by decide))),
            hcast]), hb_ones⟩
      rw [hneg1, Int.tdiv_neg, Int.tdiv_one]
      have ha_gt := (Int.lt_or_eq_of_le ha_ge).resolve_right (Ne.symm ha_nmin)
      exact ⟨Int.neg_le_neg (Int.le_of_lt ha_lt),
        by have := Int.neg_lt_neg ha_gt; rwa [Int.neg_neg] at this⟩
    by_cases hpos1 : b.toInt = 1
    · rw [hpos1, Int.tdiv_one]; exact ⟨ha_ge, ha_lt⟩
    have hba : 2 ≤ b.toInt.natAbs := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne
      (Int.natAbs_pos.2 hb_ne0) (Ne.symm fun h => (Int.natAbs_eq_iff.mp h).elim hpos1 hneg1))
    have haa := int_natAbs_le_of_bounds ha_ge (Int.le_of_lt ha_lt)
    exact int_bounds_of_natAbs_lt (by
      rw [Int.natAbs_tdiv]
      exact Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.div_le_div_left hba (by decide)) (Nat.div_le_div_right haa))
        (Nat.div_lt_self (Nat.pow_pos (by decide)) (by decide)))
  have hba_le := int_natAbs_le_of_bounds hb_ge (Int.le_of_lt hb_lt)
  exact ⟨hb0, hq_range, hcast ▸ int_bounds_of_natAbs_lt (by
    rw [Int.natAbs_tmod]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Int.natAbs_pos.2 hb_ne0)) hba_le)⟩

theorem setWidth_ofInt_le {m n : Nat} (hmn : m ≤ n) (z : Int) :
    (BitVec.ofInt n z).setWidth m = BitVec.ofInt m z := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hdvd : ((2 ^ m : Nat) : Int) ∣ ((2 ^ n : Nat) : Int) := by
    exact_mod_cast Nat.pow_dvd_pow 2 hmn
  have hpos : ∀ k, ((2 ^ k : Nat) : Int) ≠ 0 := fun k => by
    exact_mod_cast Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
  rw [← Int.ofNat_inj]
  have hmod1 : (((z % ((2 ^ n : Nat) : Int)).toNat % 2 ^ m : Nat) : Int) =
      ((z % ((2 ^ n : Nat) : Int)).toNat : Int) % ((2 ^ m : Nat) : Int) := by exact_mod_cast rfl
  rw [hmod1, Int.toNat_of_nonneg (Int.emod_nonneg _ (hpos n)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (hpos m))]
  exact Int.emod_emod_of_dvd _ hdvd

private theorem cf_adc_eq {n : Nat} (a b : BitVec n) (c : Bool) :
    ((a + b + BitVec.ofNat n c.toNat).unsigned != a.unsigned + b.unsigned + (c.toNat : Int)) =
      decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
  dsimp only [BitVec.unsigned]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hc1 : c.toNat ≤ 1 := by cases c <;> decide
  by_cases hn0 : n = 0
  · subst hn0; have ha0 := Nat.lt_one_iff.mp a.isLt; have hb0 := Nat.lt_one_iff.mp b.isLt
    cases c <;> simp only [Bool.toNat, ha0, hb0] <;> decide
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow hn0 2
  rw [Nat.mod_add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc1 h2)]
  by_cases hge : 2 ^ n ≤ a.toNat + b.toNat + c.toNat
  · have hac : a.toNat + c.toNat ≤ 2 ^ n :=
      Nat.le_trans (Nat.add_le_add (Nat.le_sub_one_of_lt a.isLt) hc1)
        (Nat.le_of_eq (Nat.sub_add_cancel (Nat.lt_of_lt_of_le (by decide) h2)))
    have hlt2 : a.toNat + b.toNat + c.toNat - 2 ^ n < 2 ^ n :=
      Nat.sub_lt_left_of_lt_add hge
        (by rw [Nat.add_right_comm]; exact Nat.add_lt_add_of_le_of_lt hac b.isLt)
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2, decide_eq_true hge, bne_iff_ne]
    intro heq
    rw [Int.ofNat_sub hge, Int.natCast_add, Int.natCast_add] at heq
    have h0 : ((2 ^ n : Nat) : Int) = 0 := by
      have := congrArg (fun z => (a.toNat : Int) + b.toNat + c.toNat - z) heq
      rwa [Int.sub_self, Int.sub_eq_add_neg, Int.neg_sub, ← Int.add_sub_assoc, Int.add_comm,
        Int.add_sub_cancel] at this
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h2) (Int.ofNat_inj.mp h0)
  · rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge), decide_eq_false hge, bne_eq_false_iff_eq]
    exact_mod_cast rfl

private theorem cf_sbb_eq {n : Nat} (a b : BitVec n) (c : Bool) :
    ((a - b - BitVec.ofNat n c.toNat).unsigned != a.unsigned - b.unsigned - (c.toNat : Int)) =
      decide (a.toNat < b.toNat + c.toNat) := by
  by_cases hn0 : n = 0
  · subst hn0; have : a = 0#0 := Subsingleton.elim _ _; have : b = 0#0 := Subsingleton.elim _ _
    subst_vars; cases c <;> decide
  let d : BitVec n := BitVec.ofNat n c.toNat; let v : BitVec n := a - b - d
  have hsum : v + (b + d) = a := by
    dsimp [v]; rw [BitVec.add_comm b d, ← BitVec.add_assoc, BitVec.sub_add_cancel,
      BitVec.sub_add_cancel]
  have hpow : 2 ≤ 2 ^ n := Nat.le_self_pow hn0 2; have hcn : c.toNat ≤ 1 := by cases c <;> decide
  have hdn : d.toNat = c.toNat := by
    dsimp only [d]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hcn hpow)
  have hmod : (v.toNat + b.toNat + d.toNat) % 2 ^ n = a.toNat := by
    have h := congrArg BitVec.toNat hsum
    rwa [BitVec.toNat_add, BitVec.toNat_add, Nat.add_mod_mod, ← Nat.add_assoc] at h
  by_cases hlt : a.toNat < b.toNat + c.toNat
  · rw [decide_eq_true hlt, bne_iff_ne]; intro heq
    have hneg : (a.toNat : Int) - b.toNat - c.toNat < 0 := by
      rw [Int.sub_sub, ← Int.natCast_add]; exact Int.sub_neg_of_lt (Int.ofNat_lt.mpr hlt)
    exact Int.not_le.mpr hneg (heq ▸ Int.natCast_nonneg v.toNat)
  · rw [decide_eq_false hlt, bne_eq_false_iff_eq]
    rcases Nat.lt_or_ge (v.toNat + b.toNat + d.toNat) (2 ^ n) with h2 | hge'
    · have hmod2 := hdn ▸ (Nat.mod_eq_of_lt h2).symm.trans hmod
      change (v.toNat : Int) = (a.toNat : Int) - b.toNat - c.toNat
      rw [← hmod2, Int.natCast_add, Int.natCast_add, Int.add_right_comm, Int.add_sub_cancel,
        Int.add_sub_cancel]
    · have h1 : v.toNat + d.toNat ≤ 2 ^ n := hdn ▸
        Nat.le_trans (Nat.add_le_add (Nat.le_sub_one_of_lt v.isLt) hcn)
          (Nat.le_of_eq (Nat.sub_add_cancel (Nat.lt_of_lt_of_le (by decide) hpow)))
      have hlt2 := Nat.sub_lt_left_of_lt_add hge'
        (by rw [Nat.add_right_comm]; exact Nat.add_lt_add_of_le_of_lt h1 b.isLt)
      have hsum_eq :=
        hdn ▸ ((Nat.mod_eq_sub_mod hge').trans (Nat.mod_eq_of_lt hlt2)).symm.trans hmod
      exact absurd (by
        rw [← hsum_eq, Nat.add_assoc]
        exact Nat.sub_lt_left_of_lt_add (Nat.add_assoc .. ▸ hdn ▸ hge')
          (Nat.add_lt_add_right v.isLt (b.toNat + c.toNat))) hlt

theorem umulw_hi {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n ((a.unsigned * b.unsigned) >>> n) = BitVec.ofNat n (a.toNat * b.toNat / 2 ^ n) :=
      by
  have hun : a.unsigned * b.unsigned = ↑(a.toNat * b.toNat) := rfl
  rw [hun]
  apply BitVec.eq_of_toNat_eq
  have hsh : ((↑(a.toNat * b.toNat) : Int) >>> n) = ↑(a.toNat * b.toNat / 2 ^ n) := by
    rw [Int.shiftRight_eq_div_pow]; norm_cast
  rw [hsh]
  simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  exact_mod_cast (rfl : ((a.toNat * b.toNat / 2 ^ n : Nat) : Int) % ((2 ^ n : Nat) : Int) =
    ↑(a.toNat * b.toNat / 2 ^ n % 2 ^ n))

private theorem umulw_lo {n : Nat} (a b : BitVec n) :
    BitVec.ofInt n (a.unsigned * b.unsigned) = a * b := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.unsigned, BitVec.toNat_ofInt, BitVec.toNat_mul]
  exact_mod_cast (rfl : ((a.toNat * b.toNat : Nat) : Int) % ((2 ^ n : Nat) : Int) =
    ↑((a.toNat * b.toNat) % 2 ^ n))
private theorem imul1_low_W (w : Width) (hw : w = .W32 ∨ w = .W64) (a b : BitVec w.bits) :
    (BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).take w.bits = a * b ∧
    ((BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).drop w.bits).setWidth w.bits =
      (BitVec.ofInt (w.bits + w.bits) (a.toInt * b.toInt)).extractLsb' w.bits w.bits := by
  have hlo : (BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).take w.bits = a * b := by
    have hmul : a * b = BitVec.ofInt w.bits (a.toInt * b.toInt) := by
      have := BitVec.ofInt_mul (n := w.bits) a.toInt b.toInt
      rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at this; exact this.symm
    have htake : (BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).take w.bits =
        (BitVec.ofInt (w.bits * 2) (a.toInt * b.toInt)).setWidth w.bits :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.take, BitVec.toNat_setWidth])
    rw [hmul, htake, setWidth_ofInt_le (by rcases hw with rfl | rfl <;> decide)]
  exact ⟨hlo, by rcases hw with rfl | rfl <;> exact BitVec.setWidth_eq _⟩

/-! ## 2. `opDiv_spec` (`udiv`/`sdiv`/`urem`/`srem` at `[8, 16, 32, 64]`) -/

private theorem fallsTo_xorl_self (s : MachineData) (r : Reg64) :
    Directive.FallsTo (ins32 (.xor (.reg (d r)) (.reg (d r)))) s (fun s' =>
      ∃ status, s' = { s with regs := s.regs.set64 r 0#64, status }) := by
  intro _ _ _ _ _ hk; simp only [t_step_simp]; intro af
  rw [BitVec.xor_self, BitVec.zeroExtend_eq_setWidth]; exact hk _ ⟨_, rfl⟩
private theorem sdiv_sign_ext_int {k : Nat} (hk : 0 < k) (va : BitVec k) :
    (if va.msb then BitVec.allOnes k else 0#k).toInt * (2 : Int) ^ k + (va.toNat : Int) =
      va.toInt := by
  cases hmsb : va.msb
  · rw [ite_eq_right Bool.false_ne_true, BitVec.toInt_zero, Int.zero_mul, Int.zero_add,
      BitVec.toInt_eq_msb_cond, hmsb, ite_eq_right Bool.false_ne_true]
  · rw [ite_eq_left rfl, BitVec.toInt_allOnes, BitVec.toInt_eq_msb_cond, hmsb, ite_eq_left rfl]
    simp only [hk, ↓reduceIte, Int.neg_one_mul]; rw [Int.add_comm]; exact Int.sub_eq_add_neg.symm

private theorem fallsTo_divCore (w : Width) (hw : w = .W32 ∨ w = .W64) (isSigned : Bool)
    (s : MachineData) (va vb : BitVec w.bits)
    (hrax : (s.regs.get64 .rax).setWidth w.bits = va)
    (hr11 : (s.regs.get64 .r11).setWidth w.bits = vb)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#w.bits) :
    Directive.FallsTo (insW w (if isSigned then .idiv (.reg (regW w .r11)) else .div (.reg
      (regW w .r11))))
      { s with regs := s.regs.set64 .rdx (if isSigned then
          ((if va.msb then BitVec.allOnes w.bits else 0#w.bits).setWidth 64) else 0#64) }
      (fun s' => ∃ rax' rdx' status',
        rax'.setWidth w.bits = (if isSigned then va.sdiv vb else va / vb) ∧
        rdx'.setWidth w.bits = (if isSigned then va.srem vb else va % vb) ∧
        (w = .W32 → rax' = (if isSigned then va.sdiv vb else va / vb).setWidth 64 ∧
          rdx' = (if isSigned then va.srem vb else va % vb).setWidth 64) ∧
        s' = { s with regs := (s.regs.set64 .rax rax').set64 .rdx rdx', status := status' }) := by
  intro _ _ _ _ _ hk
  have hregs_eq : ∀ d0 a' b', (((s.regs.set64 .rdx d0).set64 .rax a').set64 .rdx b') =
      (s.regs.set64 .rax a').set64 .rdx b' := fun d0 a' b' => by
    rw [Reg64s.set64_set64_comm _ .rdx .rax _ _ (by decide), Reg64s.set64_set64_same]
  have hr11_rdx : ((s.regs.set64 .rdx (if isSigned then
      (if va.msb then BitVec.allOnes w.bits else 0#w.bits).setWidth 64 else 0#64)).get64
        .r11).setWidth w.bits = vb := by
    rw [Reg64s.get64_set64_of_ne _ .rdx .r11 _ (by decide), hr11]
  have hrax_rdx : ((s.regs.set64 .rdx (if isSigned then
      (if va.msb then BitVec.allOnes w.bits else 0#w.bits).setWidth 64 else 0#64)).get64
        .rax).setWidth w.bits = va := by
    rw [Reg64s.get64_set64_of_ne _ .rdx .rax _ (by decide), hrax]
  cases isSigned
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr11_rdx hrax_rdx
    have hlo : (0#w.bits).toNat * 2 ^ w.bits + va.toNat = va.toNat := by simp
    have hq_ok : BitVec.ofNat w.bits (va.toNat / vb.toNat) = va / vb :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.udiv_def])
    have hr_ok : BitVec.ofNat w.bits (va.toNat % vb.toNat) = va % vb :=
      BitVec.eq_of_toNat_eq (by simp [BitVec.umod_def])
    have hbnz_beq : (vb == 0) = false := beq_eq_false_iff_ne.2 hdef
    have hq_rt : ((BitVec.ofNat w.bits (va.toNat / vb.toNat)).toNat != va.toNat / vb.toNat) =
        false := by
      simp only [bne_eq_false_iff_eq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) va.isLt)
    rcases hw with rfl | rfl
    · dsimp only [insW, regW, Width.bits] at hlo hq_rt hbnz_beq hr11_rdx hrax_rdx hq_ok hr_ok ⊢
      simp only [t_step_simp, Bool.false_eq_true, Bool.or_false, ↓reduceIte, hr11_rdx, hrax_rdx,
        Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_zero,
        hbnz_beq, hlo, hq_rt, hregs_eq]
      exact fun st => hk _ ⟨_, _, st,
        by rw [ite_eq_right Bool.false_ne_true, hq_ok, setWidth_64_setWidth .W32],
        by rw [ite_eq_right Bool.false_ne_true, hr_ok, setWidth_64_setWidth .W32],
        fun _ => ⟨by rw [ite_eq_right Bool.false_ne_true, hq_ok],
          by rw [ite_eq_right Bool.false_ne_true, hr_ok]⟩, rfl⟩
    · dsimp only [insW, regW, Width.bits] at hlo hq_rt hbnz_beq hr11_rdx hrax_rdx hq_ok hr_ok ⊢
      rw [BitVec.setWidth_eq] at hr11_rdx hrax_rdx
      simp only [t_step_simp, Bool.false_eq_true, Bool.or_false, ↓reduceIte, hr11_rdx, hrax_rdx,
        Reg64s.get64_set64_same, hbnz_beq, hlo, hq_rt, hregs_eq]
      exact fun st => hk _ ⟨_, _, st,
        by rw [ite_eq_right Bool.false_ne_true, BitVec.setWidth_eq, hq_ok],
        by rw [ite_eq_right Bool.false_ne_true, BitVec.setWidth_eq, hr_ok],
        (fun h => by cases h), rfl⟩
  · simp only [↓reduceIte] at hr11_rdx hrax_rdx
    obtain ⟨hb0, ⟨hq_ge, hq_lt⟩, _⟩ :=
      sdiv_bounds (by rcases hw with rfl | rfl <;> decide) va vb hdef
    have hq_ok : BitVec.ofInt w.bits (va.toInt.tdiv vb.toInt) = va.sdiv vb :=
      BitVec.eq_of_toInt_eq ((BitVec.toInt_ofInt _).trans (BitVec.toInt_sdiv _ _).symm)
    have hr_ok : BitVec.ofInt w.bits (va.toInt.tmod vb.toInt) = va.srem vb := by
      rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]
    have hguard : (vb == 0 || ((BitVec.ofInt w.bits (va.toInt.tdiv vb.toInt)).toInt !=
        va.toInt.tdiv vb.toInt)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, BitVec.toInt_ofInt]
      exact ⟨hb0, by rcases hw with rfl | rfl <;> exact Int.bmod_eq_of_le hq_ge hq_lt⟩
    rcases hw with rfl | rfl
    · dsimp only [insW, regW, Width.bits] at hr11_rdx hrax_rdx hq_ok hr_ok hguard ⊢
      have hn_eq : (((if va.msb then BitVec.allOnes 32 else 0#32).setWidth 64).setWidth 32).toInt *
          (2 : Int) ^ 32 + (va.toNat : Int) = va.toInt := by
        rw [setWidth_64_setWidth .W32]; exact sdiv_sign_ext_int (by decide) va
      simp only [t_step_simp, ↓reduceIte, Bool.false_eq_true, hr11_rdx, hrax_rdx,
        Reg64s.get64_set64_same, BitVec.zeroExtend_eq_setWidth, hn_eq, hguard, hregs_eq]
      exact fun st => hk _ ⟨_, _, st, by rw [ite_eq_left rfl, hq_ok, setWidth_64_setWidth .W32],
        by rw [ite_eq_left rfl, hr_ok, setWidth_64_setWidth .W32],
        fun _ => ⟨by rw [ite_eq_left rfl, hq_ok], by rw [ite_eq_left rfl, hr_ok]⟩, rfl⟩
    · dsimp only [insW, regW, Width.bits] at hr11_rdx hrax_rdx hq_ok hr_ok hguard ⊢
      simp only [BitVec.setWidth_eq] at hr11_rdx hrax_rdx
      have hn_eq := sdiv_sign_ext_int (by decide : 0 < 64) va
      simp only [t_step_simp, ↓reduceIte, Bool.false_eq_true, hr11_rdx, hrax_rdx,
        Reg64s.get64_set64_same, BitVec.setWidth_eq, hn_eq, hguard, hregs_eq]
      exact fun st => hk _ ⟨_, _, st, by rw [ite_eq_left rfl, BitVec.setWidth_eq, hq_ok],
        by rw [ite_eq_left rfl, BitVec.setWidth_eq, hr_ok], (fun h => by cases h), rfl⟩

private noncomputable def divExt32 (w : Width) (isSigned : Bool) (v : BitVec w.bits) : BitVec 32 :=
  if isSigned then v.signExtend 32 else v.setWidth 32
private noncomputable def divArgExtI (w : Width) (isSigned : Bool) (t : Reg64) :
    PArg Reg64 RegMm CondCode (.bits w.bits) → Option Instr
  | .gpr r => match w with
    | .W8 => some (x64InsI .W32
      (if isSigned then .movsx (.reg (d t)) (.reg (b8 r)) else .movzx (.reg (d t)) (.reg (b8 r))))
    | .W16 => some (x64InsI .W32
      (if isSigned then .movsx (.reg (d t)) (.reg (h16 r)) else .movzx (.reg (d t)) (.reg (h16 r))))
    | .W32 => some (movlI t r) | .W64 => some (movI t r)
  | .imm c => some (moviI t (if isSigned then c.signExtend 64 else c.setWidth 64))
  | .vec _ => none
private noncomputable def divCoreIns (w : Width) (isSigned : Bool) : List Instr :=
  if w == .W64 then
    if isSigned then
      [movI .rdx .rax, x64InsI .W64 (.sar (.reg (q .rdx)) (.imm8 (.int64 63))),
       x64InsI .W64 (.idiv (.reg (q .r11)))]
    else [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))), x64InsI .W64 (.div (.reg (q .r11)))]
  else if isSigned then
    [movlI .rdx .rax, x64InsI .W32 (.sar (.reg (d .rdx)) (.imm8 (.int64 31))),
     x64InsI .W32 (.idiv (.reg (d .r11)))]
  else [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))), x64InsI .W32 (.div (.reg (d .r11)))]
private theorem if_neg_congr {α : Type _} {a b : Bool} {t e₁ e₂ : α} (h : a = b) (he : e₁ = e₂) :
    (if !a then t else e₁) = (if !b then t else e₂) := h ▸ he ▸ rfl
private theorem option_bind_congr {α β : Type _} {m₁ m₂ : Option α} (hm : m₁ = m₂)
    {f g : α → Option β} (hf : ∀ x, f x = g x) : m₁.bind f = m₂.bind g := by
  subst hm; cases m₁ <;> simp [Option.bind, hf]

private theorem opDiv_eq_parts (w : Width) (isSigned isRem : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    opDivIns w isSigned isRem pa pb rd =
      (if rd == .r10 || rd == .r11 then none else do
         let da ← divArgExtI w isSigned .r10 pa; let db ← divArgExtI w isSigned .r11 pb
         let core := divCoreIns w isSigned; let res : Reg64 := if isRem then .rdx else .rax
         let mvRes (dst src : Reg64) : List Instr :=
           if dst == src then [] else [if w == .W64 then movI dst src else movlI dst src]
         let seq := if rd == .rax then
             [da, db, movI .rax .r10, movI .r10 .rdx] ++ core ++ mvRes .rax res ++ [movI .rdx .r10]
           else if rd == .rdx then
             [da, db, movI .rdx .rax, movI .rax .r10, movI .r10 .rdx] ++ core ++
               mvRes .rdx res ++ [movI .rax .r10]
           else
             [da, db, movI rd .rax, movI .rax .r10, movI .r10 .rdx] ++ core ++
               [movI .r11 res, movI .rdx .r10, movI .rax rd,
                if w == .W64 then movI rd .r11 else movlI rd .r11]
         some (seq, maskAll)) := by
  delta opDivIns; dsimp +zetaHave only; simp only [Option.bind_eq_bind]
  by_cases hg : (rd == .r10 || rd == .r11) = true
  · simp only [hg, ↓reduceIte]
  simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte]
  refine option_bind_congr ?_ fun _ => option_bind_congr ?_ fun _ => ?_
  · cases pa with | gpr _ => cases w <;> rfl | _ => rfl
  · cases pb with | gpr _ => cases w <;> rfl | _ => rfl
  · cases w <;> rfl

private theorem fallsTo_divArgExt (w : Width) (isSigned : Bool) (s0 : MachineData) (t : Reg64)
    (p : PArg Reg64 RegMm CondCode (.bits w.bits)) (v : BitVec w.bits) {d0 : Instr}
    (hd : divArgExtI w isSigned t p = some d0) (hp0 : x64Mach.PArgHolds s0 (.bits w.bits) p v) :
    Directive.FallsTo (.instr d0) s0 (fun s' => ∃ rv : BitVec 64,
      (if w == .W64 then rv = v.setWidth 64 else rv.setWidth 32 = divExt32 w isSigned v) ∧
        s' = { s0 with regs := s0.regs.set64 t rv }) := by
  have h32 := setWidth_64_setWidth .W32
  cases p with
  | vec _ => cases hd
  | imm c0 =>
    rcases hp0 with rfl; cases hd; intro _ p0 next0 jmp0 P0 hk
    refine fallsTo_moviD s0 t _ p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_, ?_, rfl⟩
    cases w <;> cases isSigned <;> dsimp only [divExt32] <;> first
      | exact BitVec.setWidth_setWidth_of_le c0 (by decide)
      | exact setWidth_signExtend_of_le (by decide) (by decide) c0 | rfl
      | exact BitVec.eq_of_toInt_eq (BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 64))
  | gpr rs =>
    have hrs := (GprHolds.bits_iff w _ _).1 hp0; intro _ p0 next0 jmp0 P0 hk
    cases w <;> cases isSigned <;> cases hd <;> simp only [Width.bits] at hrs
    · exact fallsTo_movzx8 s0 t rs p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_, by simp [divExt32,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), hrs], rfl⟩
    · exact fallsTo_movsx8 .W32 (.inl rfl) s0 t rs p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_,
        by simp [divExt32, h32, hrs], rfl⟩
    · exact fallsTo_movzx16 s0 t rs p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_, by simp [divExt32,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), hrs], rfl⟩
    · exact fallsTo_movsx16 .W32 (.inl rfl) s0 t rs p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_,
        by simp [divExt32, h32, hrs], rfl⟩
    · exact fallsTo_movlD s0 t rs p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_, by simp [divExt32, h32,
        hrs, BitVec.setWidth_eq], rfl⟩
    · refine fallsTo_movlD s0 t rs p0 next0 jmp0 P0 fun _ rfl => hk _ ⟨_, ?_, rfl⟩
      simp only [show (Width.W32 == .W64) = false by decide, Bool.false_eq_true, ↓reduceIte,
        divExt32, BitVec.zeroExtend_eq_setWidth, h32, hrs]
      exact (BitVec.eq_of_toInt_eq (BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 32))).symm
    · exact fallsTo_movD s0 t rs p0 next0 jmp0 P0 fun _ rfl =>
        hk _ ⟨_, by simpa [BitVec.setWidth_eq] using hrs, rfl⟩
    · exact fallsTo_movD s0 t rs p0 next0 jmp0 P0 fun _ rfl =>
        hk _ ⟨_, by simpa [BitVec.setWidth_eq] using hrs, rfl⟩

private theorem divExt32_sub32_props (w : Width) (hw816 : w = .W8 ∨ w = .W16)
    (isSigned isRem : Bool) (va vb : BitVec w.bits)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#w.bits) :
    (if isSigned then sdivDefined (divExt32 w isSigned va) (divExt32 w isSigned vb) = true
     else divExt32 w isSigned vb ≠ 0#32) ∧
    (if isSigned then (if isRem then (divExt32 w isSigned va).srem (divExt32 w isSigned vb)
        else (divExt32 w isSigned va).sdiv (divExt32 w isSigned vb))
     else (if isRem then divExt32 w isSigned va % divExt32 w isSigned vb
        else divExt32 w isSigned va / divExt32 w isSigned vb)).setWidth w.bits =
      (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
       else (if isRem then va % vb else va / vb)) := by
  have hwle : w.bits ≤ 32 := by rcases hw816 with rfl | rfl <;> decide
  have hpow : 2 ^ w.bits < 2 ^ 32 := by rcases hw816 with rfl | rfl <;> decide
  have ha := Nat.lt_trans va.isLt hpow; have hb := Nat.lt_trans vb.isLt hpow
  cases isSigned
  · refine ⟨fun h => hdef (BitVec.eq_of_toNat_eq (by
      have h1 := congrArg BitVec.toNat h
      simp only [divExt32, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth,
        BitVec.toNat_zero] at h1; rwa [Nat.mod_eq_of_lt hb] at h1)), ?_⟩
    have hva32 := Nat.mod_eq_of_lt ha; have hvb32 := Nat.mod_eq_of_lt hb
    cases isRem <;> dsimp only [divExt32] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      apply BitVec.eq_of_toNat_eq
    · simp only [BitVec.toNat_setWidth, BitVec.udiv_def, BitVec.toNat_ofNat, hva32, hvb32]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) va.isLt) hpow),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) va.isLt)]
    · have hrem_lt : va.toNat % vb.toNat < 2 ^ w.bits := Nat.lt_trans (Nat.mod_lt _
        (Nat.pos_of_ne_zero fun h => hdef (BitVec.eq_of_toNat_eq (by simpa using h)))) vb.isLt
      simp only [BitVec.toNat_setWidth, BitVec.umod_def, BitVec.toNat_ofNat, hva32, hvb32]
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hrem_lt hpow), Nat.mod_eq_of_lt hrem_lt]
  · simp only [sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne] at hdef
    refine ⟨?_, ?_⟩
    · simp only [divExt32, ↓reduceIte, sdivDefined, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      refine ⟨fun h => hdef.1 (BitVec.toInt_inj.1 (by
          have := congrArg BitVec.toInt h; rw [BitVec.toInt_signExtend_of_le hwle] at this
          simpa using this)), Or.inl fun h1 => ?_⟩
      have h2 := congrArg BitVec.toInt h1; rw [BitVec.toInt_signExtend_of_le hwle,
        show (BitVec.intMin 32).toInt = -2 ^ 31 by decide] at h2
      have hlt : (-2 ^ 31 : Int) < -(2 ^ (w.bits - 1) : Int) := by
        rcases hw816 with rfl | rfl <;> decide
      exact Int.not_le.mpr hlt (h2 ▸ BitVec.le_toInt va)
    · cases isRem <;> dsimp only [divExt32] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have h1 := BitVec.eq_of_toInt_eq ((BitVec.toInt_ofInt _).trans
          (BitVec.toInt_sdiv (va.signExtend 32) (vb.signExtend 32)).symm)
        rw [← h1, BitVec.toInt_signExtend_of_le hwle, BitVec.toInt_signExtend_of_le hwle,
          setWidth_ofInt_le hwle]
        exact BitVec.eq_of_toInt_eq ((BitVec.toInt_ofInt _).trans (BitVec.toInt_sdiv va vb).symm)
      · have h1 : (va.signExtend 32).srem (vb.signExtend 32) =
          BitVec.ofInt 32 ((va.signExtend 32).toInt.tmod (vb.signExtend 32).toInt) := by
          rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]
        rw [h1, BitVec.toInt_signExtend_of_le hwle, BitVec.toInt_signExtend_of_le hwle,
          setWidth_ofInt_le hwle, ← BitVec.toInt_srem, BitVec.ofInt_toInt]

private theorem divExt32_props (w : Width) (hw : w ≠ .W64) (isSigned isRem : Bool)
    (va vb : BitVec w.bits)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#w.bits) :
    (if isSigned then sdivDefined (divExt32 w isSigned va) (divExt32 w isSigned vb) = true
     else divExt32 w isSigned vb ≠ 0#32) ∧
    (if isSigned then
       (if isRem then (divExt32 w isSigned va).srem (divExt32 w isSigned vb)
        else (divExt32 w isSigned va).sdiv (divExt32 w isSigned vb))
     else
       (if isRem then divExt32 w isSigned va % divExt32 w isSigned vb
        else divExt32 w isSigned va / divExt32 w isSigned vb)).setWidth w.bits =
      (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
       else (if isRem then va % vb else va / vb)) := by
  cases w
  · exact divExt32_sub32_props .W8 (.inl rfl) isSigned isRem va vb hdef
  · exact divExt32_sub32_props .W16 (.inr rfl) isSigned isRem va vb hdef
  · cases isSigned <;> refine ⟨by simpa [divExt32] using hdef,
      by cases isRem <;> simp [divExt32, BitVec.setWidth_eq]⟩
  · exact absurd rfl hw

private theorem fallsTo_sarSign (w : Width) (hw : w = .W32 ∨ w = .W64) (st0 : MachineData)
    (x : BitVec w.bits) (hrax0 : (st0.regs.get64 .rax).setWidth w.bits = x)
    (hrdx0 : st0.regs.get64 .rdx = if w == .W64 then st0.regs.get64 .rax
      else (((st0.regs.get64 .rax).setWidth 32).setWidth 64)) :
    Directive.FallsTo (insW w (.sar (.reg (regW w .rdx)) (.imm8 (.int64
      (Int64.ofNat (w.bits - 1)))))) st0 (fun s' => s' = { st0 with
        regs := st0.regs.set64 .rdx
          ((if x.msb then BitVec.allOnes w.bits else 0#w.bits).setWidth 64),
        status := s'.status }) := by
  intro _ _ _ _ _ hk; have hbit := sshiftRight_last_eq (width_bits_pos w) x
  rcases hw with rfl | rfl
  · have h32 : (x.setWidth 64).setWidth 32 = x := setWidth_64_setWidth .W32 x
    dsimp only [insW, regW, Width.bits] at hrdx0 hrax0 hbit ⊢
    rw [show (Width.W32 == .W64) = false from rfl, ite_eq_right Bool.false_ne_true] at hrdx0
    simp only [t_step_simp, hrdx0, BitVec.zeroExtend_eq_setWidth, h32, hrax0,
      show (((Int64.ofNat 31).toBitVec.take 8).toNat &&& 31) = 31 by decide,
      show (31 == 0) = false from rfl, show (31 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    intro _ _; rw [hbit]; exact hk _ rfl
  · have hrax64 : st0.regs.get64 .rax = x := (BitVec.setWidth_eq _).symm.trans hrax0
    dsimp only [insW, regW, Width.bits] at hrdx0 hbit ⊢
    rw [show (Width.W64 == .W64) = true from rfl, ite_eq_left rfl] at hrdx0
    simp only [t_step_simp, hrdx0, hrax64,
      show (((Int64.ofNat 63).toBitVec.take 8).toNat &&& 63) = 63 by decide,
      show (63 == 0) = false from rfl, show (63 == 1) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    intro _ _; rw [hbit]; refine hk _ ?_; simp only [BitVec.setWidth_eq]

private theorem wp_divCoreRun [Host] {E : Int64 → MachineData → Prop}
    (w : Width) (isSigned isRem : Bool) (va vb : BitVec w.bits)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#w.bits) (st0 : MachineData)
    (ha_ok : if (w == .W64) = true then st0.regs.get64 .rax = va.setWidth 64
      else (st0.regs.get64 .rax).setWidth 32 = divExt32 w isSigned va)
    (hb_ok : if (w == .W64) = true then st0.regs.get64 .r11 = vb.setWidth 64
      else (st0.regs.get64 .r11).setWidth 32 = divExt32 w isSigned vb) :
    _root_.Program.wp (emitClean (divCoreIns w isSigned)) (fun s' => ∃ rax' rdx' status',
      (if isRem then rdx' else rax').setWidth w.bits =
        (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
         else (if isRem then va % vb else va / vb)) ∧
      (w = .W32 → (if isRem then rdx' else rax') =
        (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
         else (if isRem then va % vb else va / vb)).setWidth 64) ∧
      s' = { st0 with regs := (st0.regs.set64 .rax rax').set64 .rdx rdx', status := status' })
      E st0 := by
  let want := if isSigned then (if isRem then va.srem vb else va.sdiv vb)
    else (if isRem then va % vb else va / vb)
  let Post (s' : MachineData) : Prop := ∃ rax' rdx' status',
    (if isRem then rdx' else rax').setWidth w.bits = want ∧
    (w = .W32 → (if isRem then rdx' else rax') = want.setWidth 64) ∧
    s' = { st0 with regs := (st0.regs.set64 .rax rax').set64 .rdx rdx', status := status' }
  change _root_.Program.wp _ Post E st0
  by_cases hw64 : w = .W64
  · subst w; simp only [show (Width.W64 == .W64) = true by decide, ↓reduceIte,
      BitVec.setWidth_eq] at ha_ok hb_ok
    have hra : (st0.regs.get64 .rax).setWidth 64 = va := by rw [ha_ok, BitVec.setWidth_eq]
    have hrb : (st0.regs.get64 .r11).setWidth 64 = vb := by rw [hb_ok, BitVec.setWidth_eq]
    have fin64 : ∀ stS, _root_.Program.wp [insW .W64 (if isSigned then .idiv (.reg (regW .W64 .r11))
        else .div (.reg (regW .W64 .r11)))] Post E { st0 with
          regs := st0.regs.set64 .rdx (if isSigned then
            ((if va.msb then BitVec.allOnes 64 else 0#64).setWidth 64) else 0#64),
          status := stS } := fun stS =>
      Program.wp.mono (Directive.FallsTo.wp (fallsTo_divCore .W64 (.inr rfl) isSigned
        { st0 with status := stS } va vb hra hrb hdef)) fun _ ⟨a', b', st', ha, hb, _, hs'⟩ =>
        ⟨a', b', st', by cases isRem <;> cases isSigned <;> simpa [want] using (by assumption),
          (fun h => by cases h), hs'⟩
    cases isSigned
    · simp only [divCoreIns, show (Width.W64 == .W64) = true by decide, Bool.false_eq_true,
        ↓reduceIte, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_xorl_self st0 .rdx)) ?_
      rintro _ ⟨st1, rfl⟩; exact fin64 st1
    · simp only [divCoreIns, show (Width.W64 == .W64) = true by decide, ↓reduceIte,
        emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD st0 .rdx .rax)) ?_; rintro _ rfl
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sarSign .W64 (.inr rfl) _ va
        (by rw [Reg64s.get64_set64_of_ne _ .rdx .rax _ (by decide)]; exact hra)
        (by rw [Reg64s.get64_set64_same]; rfl))) ?_
      rintro s2 hs2
      have hs2' : s2 = { st0 with
          regs := st0.regs.set64 .rdx ((if va.msb then BitVec.allOnes 64 else 0#64).setWidth 64),
          status := s2.status } := by rw [hs2]; congr 1
      rw [hs2']; exact fin64 s2.status
  · have hbeq : (w == .W64) = false := by cases w <;> first | exact absurd rfl hw64 | decide
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at ha_ok hb_ok
    obtain ⟨hdef32, hres32⟩ := divExt32_props w hw64 isSigned isRem va vb hdef
    have hwle : w.bits ≤ 32 := by cases w <;> first | exact absurd rfl hw64 | decide
    have fin32 : ∀ stS, _root_.Program.wp [insW .W32 (if isSigned then .idiv (.reg (regW .W32 .r11))
        else .div (.reg (regW .W32 .r11)))] Post E { st0 with
          regs := st0.regs.set64 .rdx (if isSigned then
            ((if (divExt32 w isSigned va).msb then BitVec.allOnes 32 else 0#32).setWidth 64)
            else 0#64), status := stS } := fun stS => by
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_divCore .W32 (.inl rfl) isSigned
        { st0 with status := stS } (divExt32 w isSigned va) (divExt32 w isSigned vb)
        ha_ok hb_ok hdef32)) ?_
      rintro _ ⟨a', b', st', _, _, hz, hs'⟩; obtain ⟨hza, hzb⟩ := hz rfl
      have hfin : (if isRem then b' else a') = (if isSigned then
          (if isRem then (divExt32 w isSigned va).srem (divExt32 w isSigned vb)
           else (divExt32 w isSigned va).sdiv (divExt32 w isSigned vb))
        else (if isRem then divExt32 w isSigned va % divExt32 w isSigned vb
          else divExt32 w isSigned va / divExt32 w isSigned vb)).setWidth 64 := by
        cases isRem <;> simpa using (by assumption)
      exact ⟨a', b', st',
        by rw [hfin, BitVec.setWidth_setWidth_of_le _ (Nat.le_trans hwle (by decide))]
           exact hres32,
        fun hw32 => by subst hw32; rw [hfin]; cases isSigned <;> simp [divExt32, want], hs'⟩
    cases isSigned
    · simp only [divCoreIns, hbeq, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_xorl_self st0 .rdx)) ?_
      rintro _ ⟨st1, rfl⟩; exact fin32 st1
    · simp only [divCoreIns, hbeq, Bool.false_eq_true, ↓reduceIte, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movlD st0 .rdx .rax)) ?_; rintro _ rfl
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_sarSign .W32 (.inl rfl) _
        (divExt32 w true va)
        (by rw [Reg64s.get64_set64_of_ne _ .rdx .rax _ (by decide)]; exact ha_ok)
        (by rw [Reg64s.get64_set64_same]; simp))) ?_
      rintro s2 hs2
      have hs2' : s2 = { st0 with
          regs := st0.regs.set64 .rdx
            ((if (divExt32 w true va).msb then BitVec.allOnes 32 else 0#32).setWidth 64),
          status := s2.status } := by rw [hs2]; congr 1
      rw [hs2']; exact fin32 s2.status

private theorem wp_movStep [Host] {E : Int64 → MachineData → Prop} {s : MachineData}
    {a b : Reg64} {rg : Reg64s} {stf : StatusFlags} {rest : List Instr} {Q : MachineData → Prop}
    (h : _root_.Program.wp (emitClean rest) Q E
      { s with regs := rg.set64 a (rg.get64 b), status := stf }) :
    _root_.Program.wp (emitClean (movI a b :: rest)) Q E { s with regs := rg, status := stf } := by
  rw [emitClean_cons]
  exact Program.wp.cons (Directive.FallsTo.wp
    (fallsTo_movD { s with regs := rg, status := stf } a b)) fun _ hr => hr ▸ h

private theorem wp_mvWStep [Host] {E : Int64 → MachineData → Prop} (w : Width)
    {s : MachineData} {a b : Reg64} {rg : Reg64s} {stf : StatusFlags} {rest : List Instr}
    {Q : MachineData → Prop} {want : BitVec w.bits}
    (hok : (rg.get64 b).setWidth w.bits = want)
    (h32 : w = .W32 → rg.get64 b = want.setWidth 64)
    (h : ∀ rv : BitVec 64, rv.setWidth w.bits = want → (w = .W32 → rv = want.setWidth 64) →
      _root_.Program.wp (emitClean rest) Q E { s with regs := rg.set64 a rv, status := stf }) :
    _root_.Program.wp (emitClean ((if w == .W64 then movI a b else movlI a b) :: rest)) Q E
      { s with regs := rg, status := stf } := by
  rw [emitClean_cons]
  cases w with
  | W64 =>
    simp only [show (Width.W64 == .W64) = true from rfl, ↓reduceIte]
    exact Program.wp.cons (Directive.FallsTo.wp
      (fallsTo_movD { s with regs := rg, status := stf } a b)) fun _ hr =>
      hr ▸ h _ hok (fun h => by cases h)
  | W8 | W16 | W32 =>
    simp only [show (Width.W8 == .W64) = false from rfl,
      show (Width.W16 == .W64) = false from rfl, show (Width.W32 == .W64) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    refine Program.wp.cons (Directive.FallsTo.wp
      (fallsTo_movlD { s with regs := rg, status := stf } a b)) ?_
    rintro _ rfl; rw [BitVec.zeroExtend_eq_setWidth]
    refine h _ (by rw [BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_setWidth_of_le _ (by decide)]; exact hok) fun hw32 => by
        cases hw32 <;> (dsimp only; rw [h32 rfl]; exact congrArg _ (setWidth_64_setWidth .W32 want))

private theorem wp_mvResStep [Host] {E : Int64 → MachineData → Prop} (w : Width)
    {s : MachineData} {dst res : Reg64} {rg : Reg64s} {stf : StatusFlags} {rest : List Instr}
    {Q : MachineData → Prop} {want : BitVec w.bits}
    (hok : (rg.get64 res).setWidth w.bits = want)
    (h32 : w = .W32 → rg.get64 res = want.setWidth 64)
    (h : ∀ rg' : Reg64s, (rg'.get64 dst).setWidth w.bits = want →
      (w = .W32 → rg'.get64 dst = want.setWidth 64) →
      (∀ r, r ≠ dst → rg'.get64 r = rg.get64 r) →
      _root_.Program.wp (emitClean rest) Q E { s with regs := rg', status := stf }) :
    _root_.Program.wp (emitClean ((if dst == res then []
      else [if w == .W64 then movI dst res else movlI dst res]) ++ rest)) Q E
      { s with regs := rg, status := stf } := by
  by_cases hdr : dst = res
  · subst hdr; simp only [reg64_beq_self, ↓reduceIte, List.nil_append]
    exact h rg hok h32 fun _ _ => rfl
  · simp only [reg64_beq_false_of_ne hdr, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
    exact wp_mvWStep w hok h32 fun rv h1 h2 => h (rg.set64 dst rv)
      (by rw [Reg64s.get64_set64_same]; exact h1)
      (fun hw => by rw [Reg64s.get64_set64_same]; exact h2 hw)
      (fun r hr => Reg64s.get64_set64_of_ne _ dst r _ hr.symm)

private theorem opDiv_z [Host] {E : Int64 → MachineData → Prop} (z32 : Bool)
    (w : Width) (isSigned isRem : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opDivIns w isSigned isRem pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#w.bits) :
    _root_.Program.wp (emitClean c) (OpPostZ z32 w rd
      (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
       else (if isRem then va % vb else va / vb)) clob s) E s := by
  have hrd_sc := ne_of_not_mem_x64Scratch hrd; rw [opDiv_eq_parts] at hc
  have hnotsc : (rd == .r10 || rd == .r11) = false := by
    rw [reg64_beq_false_of_ne hrd_sc.1, reg64_beq_false_of_ne hrd_sc.2]; rfl
  rw [hnotsc, ite_eq_right Bool.false_ne_true] at hc
  rcases Option.bind_eq_some_iff.mp hc with ⟨da, hda, hc⟩
  rcases Option.bind_eq_some_iff.mp hc with ⟨db, hdb, hc⟩
  rcases Prod.mk.inj (Option.some.inj hc) with ⟨hseq, rfl⟩; rw [← hseq]
  let want := if isSigned then (if isRem then va.srem vb else va.sdiv vb)
    else (if isRem then va % vb else va / vb)
  let res : Reg64 := if isRem then .rdx else .rax
  have hp_cons : ∀ (xs : List Instr),
      (∀ rv10 rv11 : BitVec 64,
        (if (w == .W64) = true then rv10 = va.setWidth 64
          else rv10.setWidth 32 = divExt32 w isSigned va) →
        (if (w == .W64) = true then rv11 = vb.setWidth 64
          else rv11.setWidth 32 = divExt32 w isSigned vb) →
        _root_.Program.wp (emitClean xs) (OpPostZ z32 w rd want maskAll s) E
          { s with regs := (s.regs.set64 .r10 rv10).set64 .r11 rv11 }) →
      _root_.Program.wp (emitClean (da :: db :: xs)) (OpPostZ z32 w rd want maskAll s) E s :=
    fun xs hxs => by
    rw [emitClean_cons, emitClean_cons]
    refine Program.wp.cons (Directive.FallsTo.wp
      (fallsTo_divArgExt w isSigned s .r10 pa va hda hpa)) fun _ ⟨rv10, h10, hr10⟩ =>
      hr10 ▸ Program.wp.cons (Directive.FallsTo.wp (fallsTo_divArgExt w isSigned _ .r11 pb vb hdb
        (x64_pargHolds_bits_set64 .r10 rv10 s.status hpb fun r hr =>
          (ne_of_not_mem_x64Scratch (hargs r (List.mem_append_right _ hr))).1)))
        fun _ ⟨rv11, h11, hr11⟩ => hr11 ▸ hxs rv10 rv11 h10 h11
  have finPost : ∀ (rg : Reg64s) (stf : StatusFlags),
      (rg.get64 rd).setWidth w.bits = want → (w = .W32 → rg.get64 rd = want.setWidth 64) →
      (∀ r : Reg64, r ≠ rd → r ∉ x64Scratch → rg.get64 r = s.regs.get64 r) →
      _root_.Program.wp (emitClean []) (OpPostZ z32 w rd want maskAll s) E
        { s with regs := rg, status := stf } := fun rg stf hrd_w hrd32 hfr => by
    rw [emitClean_nil]
    exact _root_.Program.wp_nil ⟨⟨(GprHolds.bits_iff w _ _).2 hrd_w, rfl,
      x64_frame_of_eq (fun r hr => hfr r (fun e => hr (e ▸ List.mem_cons_self))
        (fun hm => hr (List.mem_cons_of_mem _ hm))) rfl (updFlags_maskAll _ _)⟩, fun _ => hrd32⟩
  have hrunCore : ∀ (rg : Reg64s) (stf : StatusFlags) (rest : List Instr) (rv10 rv11 : BitVec 64)
      (st' : MachineData → Prop),
      (if (w == .W64) = true then rv10 = va.setWidth 64
       else rv10.setWidth 32 = divExt32 w isSigned va) →
      (if (w == .W64) = true then rv11 = vb.setWidth 64
       else rv11.setWidth 32 = divExt32 w isSigned vb) →
      rg.get64 .rax = rv10 → rg.get64 .r11 = rv11 →
      (∀ rax' rdx' status',
        (((rg.set64 .rax rax').set64 .rdx rdx').get64 res).setWidth w.bits = want →
        (w = .W32 → ((rg.set64 .rax rax').set64 .rdx rdx').get64 res = want.setWidth 64) →
        _root_.Program.wp (emitClean rest) st' E
          { s with regs := (rg.set64 .rax rax').set64 .rdx rdx', status := status' }) →
      _root_.Program.wp (emitClean (divCoreIns w isSigned ++ rest)) st' E
        { s with regs := rg, status := stf } :=
    fun rg stf rest rv10 rv11 st' h10 h11 hax h11' k => by
    rw [emitClean_append]
    refine Program.wp.append (wp_divCoreRun w isSigned isRem va vb hdef
      { s with regs := rg, status := stf } (by rw [hax]; exact h10) (by rw [h11']; exact h11)) ?_
    rintro _ ⟨rax', rdx', status', hres, hresz, rfl⟩
    refine k rax' rdx' status' ?_ ?_
    · dsimp only [res]; cases isRem <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Reg64s.get64_set64, reduceCtorEq] <;> exact hres
    · intro hw32; have h3 := hresz hw32; dsimp only [res]; cases isRem <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Reg64s.get64_set64, reduceCtorEq] <;> exact h3
  clear hda hdb hseq hargs hpa hpb
  by_cases hrax : rd = .rax
  · subst hrax
    simp only [reg64_beq_self, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    refine hp_cons _ fun rv10 rv11 h10 h11 => wp_movStep (wp_movStep (hrunCore _ _ _ rv10 rv11 _
      h10 h11 (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte])
      (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte])
      fun rax' rdx' status' hres hresz =>
      wp_mvResStep w hres hresz fun rg' hg1 hg2 hrg' => wp_movStep (finPost _ _
        (by rw [Reg64s.get64_set64_of_ne _ .rdx .rax _ (by decide)]; exact hg1)
        (fun hw => by rw [Reg64s.get64_set64_of_ne _ .rdx .rax _ (by decide)]; exact hg2 hw)
        (fun r hr hsc => by
          have hne := ne_of_not_mem_x64Scratch hsc
          by_cases hd : r = .rdx
          · subst hd; rw [Reg64s.get64_set64_same, hrg' .r10 (by decide)]
            simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte]
          · rw [Reg64s.get64_set64_of_ne _ .rdx r _ (Ne.symm hd), hrg' r hr]
            simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, Ne.symm hd, hr.symm,
              hne.1.symm, hne.2.symm]))))
  by_cases hrdx : rd = .rdx
  · subst hrdx
    simp only [show (Reg64.rdx == .rax) = false from rfl, reg64_beq_self,
      Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    refine hp_cons _ fun rv10 rv11 h10 h11 => wp_movStep (wp_movStep (wp_movStep (hrunCore _ _ _
      rv10 rv11 _ h10 h11 (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte])
      (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte])
      fun rax' rdx' status' hres hresz =>
      wp_mvResStep w hres hresz fun rg' hg1 hg2 hrg' => wp_movStep (finPost _ _
        (by rw [Reg64s.get64_set64_of_ne _ .rax .rdx _ (by decide)]; exact hg1)
        (fun hw => by rw [Reg64s.get64_set64_of_ne _ .rax .rdx _ (by decide)]; exact hg2 hw)
        (fun r hr hsc => by
          have hne := ne_of_not_mem_x64Scratch hsc
          by_cases ha : r = .rax
          · subst ha; rw [Reg64s.get64_set64_same, hrg' .r10 (by decide)]
            simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte]
          · rw [Reg64s.get64_set64_of_ne _ .rax r _ (Ne.symm ha), hrg' r hr]
            simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, Ne.symm ha, hr.symm,
              hne.1.symm, hne.2.symm])))))
  simp only [reg64_beq_false_of_ne hrax, reg64_beq_false_of_ne hrdx, Bool.false_eq_true,
    ↓reduceIte, List.cons_append, List.nil_append]
  refine hp_cons _ fun rv10 rv11 h10 h11 => wp_movStep (wp_movStep (wp_movStep (hrunCore _ _ _
    rv10 rv11 _ h10 h11 (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrd_sc.1])
    (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrd_sc.2])
    fun rax' rdx' status' hres hresz =>
    wp_movStep (wp_movStep (wp_movStep (wp_mvWStep w (want := want)
      (by rw [Reg64s.get64_set64_of_ne _ .rax .r11 _ (by decide),
            Reg64s.get64_set64_of_ne _ .rdx .r11 _ (by decide), Reg64s.get64_set64_same]
          exact hres)
      (fun hw => by
        rw [Reg64s.get64_set64_of_ne _ .rax .r11 _ (by decide),
          Reg64s.get64_set64_of_ne _ .rdx .r11 _ (by decide), Reg64s.get64_set64_same]
        exact hresz hw)
      fun rv hm1 hm2 => finPost _ _
        (by rw [Reg64s.get64_set64_same]; exact hm1)
        (fun hw => by rw [Reg64s.get64_set64_same]; exact hm2 hw)
        (fun r hr hsc => by
          have hne := ne_of_not_mem_x64Scratch hsc
          by_cases ha : r = .rax
          · subst ha; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
              hrax, Ne.symm hrax, Ne.symm hrdx, hrd_sc.1.symm, hrd_sc.2.symm]
          by_cases hd : r = .rdx
          · subst hd; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrdx, hrd_sc.1]
          simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
            hr.symm, Ne.symm ha, Ne.symm hd, hne.1.symm, hne.2.symm])))))))

theorem opDiv_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (isSigned isRem : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opDivIns w isSigned isRem pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#w.bits) :
    _root_.Program.wp (emitClean c) (OpPost1 (.bits w.bits) rd
      (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
       else (if isRem then va % vb else va / vb)) clob s) E s :=
  Program.wp.mono (opDiv_z false w isSigned isRem hc hrd hargs hpa hpb hdef) fun _ h => h.1

theorem opDiv_zero32_spec [Host] {E : Int64 → MachineData → Prop} (isSigned isRem : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits 32)} {rd : Reg64}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec 32} {s : MachineData}
    (hc : opDivIns .W32 isSigned isRem pa pb rd = some (c, clob))
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits 32) pa va) (hpb : x64Mach.PArgHolds s (.bits 32) pb vb)
    (hdef : if isSigned then sdivDefined va vb = true else vb ≠ 0#32) :
    _root_.Program.wp (emitClean c) (OpPostZ true .W32 rd
      (if isSigned then (if isRem then va.srem vb else va.sdiv vb)
       else (if isRem then va % vb else va / vb)) clob s) E s :=
  opDiv_z true .W32 isSigned isRem hc hrd hargs hpa hpb hdef

/-! ## 3. `OpPost2`, `opAddc_spec`, and `opSubb_spec` -/

abbrev OpPost2 (t0 t1 : Ty) (pd0 : PDst Reg64 RegMm CondCode t0)
    (pd1 : PDst Reg64 RegMm CondCode t1)
    (v0 : Val t0) (v1 : Val t1) (clob : FlagMask) (s s' : MachineData) : Prop :=
  x64Mach.PDstHolds s' t0 pd0 v0 ∧ x64Mach.PDstHolds s' t1 pd1 v1 ∧ s'.dmem = s.dmem ∧
    x64Mach.Frame x64CondReads s s'
      (@tupDstGprs Reg64 RegMm CondCode [t0, t1] (pd0, pd1, ()) ++ x64Scratch) [] clob

theorem opPost2_fallsTo {t0 t1 : Ty} {pd0 : PDst Reg64 RegMm CondCode t0}
    {pd1 : PDst Reg64 RegMm CondCode t1} {c : List Directive} {clob : FlagMask}
    {s : MachineData} {v0 : Val t0} {v1 : Val t1} {P : Tup Val [t0, t1] → Prop}
    (hp : P (v0, v1, ())) (hwp : ∀ [Host] (E : Int64 → MachineData → Prop),
      _root_.Program.wp c (OpPost2 t0 t1 pd0 pd1 v0 v1 clob s) E s)
    {h : Host} {k : Nat} {post : MachineState → Prop} :
    x64Mach.FallsTo x64Gpr.condReads h k c
      (@tupDstGprs Reg64 RegMm CondCode [t0, t1] (pd0, pd1, ()) ++ x64Scratch) [] clob s
      (fun s' => (∃ rvs, P rvs ∧ TRel (x64Mach.PDstHolds s') (pd0, pd1, ()) rvs) ∧
        x64Mach.mem s' = x64Mach.mem s) post := by
  refine x64_fallsTo_of_wp fun {_} _ => Program.wp.mono (hwp _) ?_
  rintro s' ⟨h0, h1, hmem, hfr⟩
  exact ⟨⟨⟨(v0, v1, ()), hp, TRel.cons h0 (TRel.cons h1 .nil)⟩, hmem⟩, hfr⟩

private noncomputable def x64SetupCfIns : PArg Reg64 RegMm CondCode .bool → Option (List Instr)
  | .flag .c => some []
  | .flag cc => some [x64InsI .W8 (.setcc cc (.reg (b8 .r10))), x64InsI .W8 (.neg (.reg (b8 .r10)))]
  | .gpr rc => some
    [x64InsI .W8 (.mov (.reg (b8 .r10)) (.reg (b8 rc))), x64InsI .W8 (.neg (.reg (b8 .r10)))]
  | .imm false => some []
  | .imm true => some [moviI .r10 1, x64InsI .W8 (.neg (.reg (b8 .r10)))]
  | .vec _ => none
private noncomputable def x64CarryOutSeqIns (flagCc : CondCode) :
    PDst Reg64 RegMm CondCode .bool → Option (List Instr)
  | .flag cc => if cc == flagCc then some [] else none
  | .gpr rc => some (setccMoveIns rc flagCc) | .vec _ => none
private noncomputable def x64AdcFallbackIns (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (pc : PArg Reg64 RegMm CondCode .bool)
    (rd : Reg64) (dc : PDst Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) := do
  let setupCf ← x64SetupCfIns pc
  let core ← carryCoreIns w true
    (fun dst src => x64InsI w (.adc (.reg (regW w dst)) (.reg (regW w src))))
    (fun dst imm => x64InsI w (.adc (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
  let core' := match pc with | .imm false => core.map adcToAddI | _ => core
  let tail ← x64CarryOutSeqIns .c dc; some (setupCf ++ core' ++ tail, maskAll)
private noncomputable def x64DistinctDst (rd : Reg64) : PDst Reg64 RegMm CondCode .bool → Bool
  | .gpr rc => rc != rd | _ => true

private theorem opAddc_eq (w : Width) (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits))
    (pc : PArg Reg64 RegMm CondCode .bool)
    (rd : Reg64) (dc : PDst Reg64 RegMm CondCode .bool) (vh : VariantHint) :
    opAddcIns w pa pb pc (.gpr rd) dc vh =
      (if !x64DistinctDst rd dc then none else match vh with
       | .adcx => match pc with
         | .flag .c => do
           let core ← carryCoreIns w true
             (fun dst src => x64InsI w (.adcx (regW w dst) (.reg (regW w src))))
             (fun dst _ => x64InsI w (.adcx (regW w dst) (.reg (regW w dst)))) false pa pb rd
           let tail ← x64CarryOutSeqIns .c dc
           some (core ++ tail, maskCF)
         | _ => x64AdcFallbackIns w pa pb pc rd dc
       | .adox => match pc with
         | .flag .o => do
           let core ← carryCoreIns w true
             (fun dst src => x64InsI w (.adox (regW w dst) (.reg (regW w src))))
             (fun dst _ => x64InsI w (.adox (regW w dst) (.reg (regW w dst)))) false pa pb rd
           let tail ← x64CarryOutSeqIns .o dc
           some (core ++ tail, maskOF)
         | _ => x64AdcFallbackIns w pa pb pc rd dc
       | _ => x64AdcFallbackIns w pa pb pc rd dc) := by
  delta opAddcIns; dsimp -zeta only
  refine if_neg_congr (by cases dc <;> rfl) ?_
  extract_lets coutSeq jp adcFallback
  have hcout : coutSeq = fun fc => x64CarryOutSeqIns fc dc := funext fun _ => by
    dsimp only [coutSeq, x64CarryOutSeqIns]; cases dc <;> rfl
  have hfb : adcFallback = x64AdcFallbackIns w pa pb pc rd dc := by
    dsimp only [adcFallback, jp, x64AdcFallbackIns, x64SetupCfIns]
    rw [hcout]
    cases pc with | flag cc => cases cc <;> rfl | imm b => cases b <;> rfl | _ => rfl
  rw [hfb, hcout]
  cases vh <;> first | rfl | (cases pc with | flag cc => cases cc <;> rfl | _ => rfl)

private theorem opSubb_eq (w : Width) (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits))
    (pc : PArg Reg64 RegMm CondCode .bool) (rd : Reg64) (db : PDst Reg64 RegMm CondCode .bool) :
    opSubbIns w pa pb pc (.gpr rd) db =
      (if !x64DistinctDst rd db then none else do
         let setupCf ← x64SetupCfIns pc
         let core ← carryCoreIns w false
           (fun dst src => x64InsI w (.sbb (.reg (regW w dst)) (.reg (regW w src))))
           (fun dst imm => x64InsI w (.sbb (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
         let core' := match pc with | .imm false => core.map sbbToSubI | _ => core
         let tail ← x64CarryOutSeqIns .c db; some (setupCf ++ core' ++ tail, maskAll)) := by
  delta opSubbIns; dsimp -zeta only; refine if_neg_congr (by cases db <;> rfl) ?_
  extract_lets jp
  have hjp : ∀ setupCf, jp setupCf = (do
      let core ← carryCoreIns w false
        (fun dst src => x64InsI w (.sbb (.reg (regW w dst)) (.reg (regW w src))))
        (fun dst imm => x64InsI w (.sbb (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
      let tail ← x64CarryOutSeqIns .c db
      some (setupCf ++ (match pc with | .imm false => core.map sbbToSubI | _ => core) ++ tail,
        maskAll)) := fun setupCf => by
    dsimp only [jp]; simp only [Option.bind_eq_bind]
    refine option_bind_congr rfl fun core => ?_; extract_lets
    cases db with | flag cc => cases cc <;> rfl | _ => rfl
  cases pc with
  | flag cc => cases cc <;> exact hjp _
  | imm b => cases b <;> exact hjp _
  | gpr _ => exact hjp _
  | vec _ => rfl

private theorem pargholds_set64_r10 {s : MachineData} {w : Width}
    {p : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {v : BitVec w.bits} {rv10 : BitVec 64} {st1 : StatusFlags}
    (hp : x64Mach.PArgHolds s (.bits w.bits) p v) (hg : ∀ r ∈ p.gprs, r ∉ x64Scratch) :
    x64Mach.PArgHolds
      { s with regs := s.regs.set64 .r10 rv10, status := st1 } (.bits w.bits) p v :=
  x64_pargHolds_bits_set64 .r10 rv10 st1 hp fun r hr => (ne_of_not_mem_x64Scratch (hg r hr)).1

private theorem wp_setupCarryCf [Host] {E : Int64 → MachineData → Prop}
    {pc : PArg Reg64 RegMm CondCode .bool} {vc : Bool} {s : MachineData} {sc : List Instr}
    (hnef : pc ≠ .imm false)
    (hsc : x64SetupCfIns pc = some sc) (hpc : x64Mach.PArgHolds s .bool pc vc) :
    _root_.Program.wp (emitClean sc)
      (fun s' => ∃ rv10 st', st'.cf = vc ∧
        s' = { s with regs := s.regs.set64 .r10 rv10, status := st' })
      E s := by
  have fallsTo_negb_r10 : ∀ (st : MachineData) (b : Bool),
      ((st.regs.get64 .r10).setWidth 8 = BitVec.ofNat 8 b.toNat) →
      Directive.FallsTo (ins8 (.neg (.reg (b8 .r10)))) st (fun s' =>
        ∃ rv st', st'.cf = b ∧ s' = { st with regs := st.regs.set64 .r10 rv, status := st' }) := by
    intro st b hr10 _ _ _ _ _ hk
    simp only [t_step_simp, hr10, StatusFlags.from_result]
    exact hk _ ⟨_, _, by cases b <;> rfl, rfl⟩
  cases pc with
  | vec _ => cases hsc
  | imm b0 =>
    cases b0
    · exact absurd rfl hnef
    · rcases hpc with rfl; cases hsc; rw [emitClean_cons, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r10 1)) ?_; rintro _ rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negb_r10 _ true
        (by rw [Reg64s.get64_set64_same]; rfl))) ?_; rintro _ ⟨rv, st', hcf, rfl⟩
      exact ⟨rv, st', hcf, rfl⟩
  | gpr rc =>
    have hrc : (s.regs.get64 rc).setWidth 8 = BitVec.ofNat 8 vc.toNat := hpc
    cases hsc; rw [emitClean_cons, emitClean_cons, emitClean_nil]
    refine Program.wp.cons (Directive.FallsTo.wp (d := ins8 (.mov (.reg (b8 .r10)) (.reg (b8 rc))))
      (Q := fun s1 => ∃ rv10 : BitVec 64, rv10.setWidth 8 = BitVec.ofNat 8 vc.toNat ∧
        s1 = { s with regs := s.regs.set64 .r10 rv10 })
      (by intro _ _ _ _ _ hk; simp only [t_step_simp, hrc]
          exact hk _ ⟨_, replaceLow_setWidth_le (by decide) _ _, rfl⟩)) ?_
    rintro _ ⟨_, hrv10, rfl⟩
    refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negb_r10 _ vc
      (by rw [Reg64s.get64_set64_same, hrv10]))) ?_; rintro _ ⟨rv, st', hcf, rfl⟩
    exact ⟨rv, st', hcf, rfl⟩
  | flag cc =>
    have hcc : cc.interp s.status = vc := hpc
    cases cc with
    | c => cases hsc; exact _root_.Program.wp_nil ⟨s.regs.get64 .r10, s.status, hcc, by congr 1⟩
    | o | no | nc | z | nz | be | a | s | ns | p | np | l | ge | le | g =>
      cases hsc; rw [emitClean_cons, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_setcc s _ .r10)) ?_; rintro _ rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_negb_r10 _ vc
        (by rw [Reg64s.get64_set64_same, replaceLow_setWidth_le (by decide), hcc]))) ?_
      rintro _ ⟨rv, st', hcf, rfl⟩; exact ⟨rv, st', hcf, rfl⟩

private theorem wp_carryCore [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (isComm supportsImm : Bool) (mkReg : Reg64 → Reg64 → Instr)
    (mkImm : Reg64 → BitVec w.bits → Instr)
    (evalRes : BitVec w.bits → BitVec w.bits → Bool → BitVec w.bits)
    (evalSt : StatusFlags → BitVec w.bits → BitVec w.bits → StatusFlags → Prop)
    (hcomm : isComm = true → ∀ a b c, evalRes a b c = evalRes b a c ∧
      ∀ st st', evalSt st a b st' ↔ evalSt st b a st')
    (getFlag : StatusFlags → Bool)
    (hstepReg : ∀ (st0 : MachineData) (d sreg : Reg64) (a b : BitVec w.bits),
      (st0.regs.get64 d).setWidth w.bits = a → (st0.regs.get64 sreg).setWidth w.bits = b →
      Directive.FallsTo (.instr (mkReg d sreg)) st0 (fun s' => ∃ rv' st',
        rv'.setWidth w.bits = evalRes a b (getFlag st0.status) ∧ evalSt st0.status a b st' ∧
        s' = { st0 with regs := st0.regs.set64 d rv', status := st' }))
    (hstepImm : supportsImm = true → ∀ (st0 : MachineData) (d : Reg64) (a b : BitVec w.bits),
      (w != .W64 || fitsImm32 (b.setWidth 64)) = true → (st0.regs.get64 d).setWidth w.bits = a →
      Directive.FallsTo (.instr (mkImm d b)) st0 (fun s' => ∃ rv' st',
        rv'.setWidth w.bits = evalRes a b (getFlag st0.status) ∧ evalSt st0.status a b st' ∧
        s' = { st0 with regs := st0.regs.set64 d rv', status := st' }))
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {cr : List Instr}
    {va vb : BitVec w.bits} {s0 s_orig : MachineData}
    (hcr : carryCoreIns w isComm mkReg mkImm supportsImm pa pb rd = some cr)
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s0 (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s0 (.bits w.bits) pb vb)
    (hregs0 : ∀ r, r ∉ x64Scratch → s0.regs.get64 r = s_orig.regs.get64 r)
    (hm0 : s0.dmem = s_orig.dmem) (hz0 : s0.zmms = s_orig.zmms) :
    _root_.Program.wp (emitClean cr) (fun s' => ∃ rv' st',
      rv'.setWidth w.bits = evalRes va vb (getFlag s0.status) ∧ evalSt s0.status va vb st' ∧
      (∀ r, r ≠ rd → r ∉ x64Scratch → s'.regs.get64 r = s_orig.regs.get64 r) ∧
      s'.regs.get64 rd = rv' ∧ s'.dmem = s_orig.dmem ∧
      s'.zmms = s_orig.zmms ∧ s'.status = st') E s0 := by
  have hrd_sc := ne_of_not_mem_x64Scratch hrd
  let Post (xa xb : BitVec w.bits) (s' : MachineData) : Prop := ∃ rv' st',
    rv'.setWidth w.bits = evalRes xa xb (getFlag s0.status) ∧ evalSt s0.status xa xb st' ∧
    (∀ r, r ≠ rd → r ∉ x64Scratch → s'.regs.get64 r = s_orig.regs.get64 r) ∧
    s'.regs.get64 rd = rv' ∧ s'.dmem = s_orig.dmem ∧ s'.zmms = s_orig.zmms ∧ s'.status = st'
  have finOne : ∀ {sc : MachineData} {xa xb : BitVec w.bits} {ins : Instr},
      (∀ r, r ≠ rd → r ∉ x64Scratch → sc.regs.get64 r = s_orig.regs.get64 r) →
      sc.dmem = s_orig.dmem → sc.zmms = s_orig.zmms → sc.status = s0.status →
      Directive.FallsTo (.instr ins) sc (fun s' => ∃ rv' st',
        rv'.setWidth w.bits = evalRes xa xb (getFlag sc.status) ∧ evalSt sc.status xa xb st' ∧
        s' = { sc with regs := sc.regs.set64 rd rv', status := st' }) →
      _root_.Program.wp [.instr ins] (Post xa xb) E sc := fun hfr hmc hzc hstc hft =>
    Program.wp.mono (Directive.FallsTo.wp hft) fun _ ⟨rv', st', hrv', hest', hEq⟩ => by
      subst hEq; rw [hstc] at hrv' hest'
      exact ⟨rv', st', hrv', hest', fun r hr' hsc' =>
        (Reg64s.get64_set64_of_ne _ rd r _ hr'.symm).trans (hfr r hr' hsc'),
        Reg64s.get64_set64_same .., hmc, hzc, rfl⟩
  have runRegImm : ∀ (s1 : MachineData) (ra : Reg64) (cb xa : BitVec w.bits),
      ra ≠ .r10 → (s1.regs.get64 ra).setWidth w.bits = xa →
      (∀ r, r ≠ rd → r ∉ x64Scratch → s1.regs.get64 r = s_orig.regs.get64 r) →
      s1.dmem = s_orig.dmem → s1.zmms = s_orig.zmms → s1.status = s0.status →
      _root_.Program.wp (emitClean (let pre := if ra == rd then [] else [movWI w rd ra]
         if supportsImm && (w != .W64 || fitsImm32 (cb.setWidth 64)) then pre ++ [mkImm rd cb]
         else [moviI .r10 (cb.setWidth 64)] ++ pre ++ [mkReg rd .r10]))
        (Post xa cb) E s1 := fun s1 ra cb xa hra_ne10 hra1 hr1 hm1 hz1 hst1 => by
    have hpre_wp : ∀ (sb : MachineData), (sb.regs.get64 ra).setWidth w.bits = xa →
        (∀ r, r ≠ rd → r ∉ x64Scratch → sb.regs.get64 r = s_orig.regs.get64 r) →
        sb.dmem = s_orig.dmem → sb.zmms = s_orig.zmms → sb.status = s0.status →
        _root_.Program.wp (if ra == rd then [] else [movW w rd ra]) (fun sc =>
          (sc.regs.get64 rd).setWidth w.bits = xa ∧
          (∀ r, r ≠ rd → r ∉ x64Scratch → sc.regs.get64 r = s_orig.regs.get64 r) ∧
          sc.regs.get64 .r10 = sb.regs.get64 .r10 ∧ sc.dmem = s_orig.dmem ∧
          sc.zmms = s_orig.zmms ∧ sc.status = s0.status) E sb := fun sb hsb hfrb hmb hzb hstb =>
      Program.wp.mono (wp_optMovW w sb rd ra hsb) fun sc ⟨hcrd, hne, hmc, hzc, hstc⟩ =>
        ⟨hcrd, fun r hrd' hsc' => (hne r hrd').trans (hfrb r hrd' hsc'),
         hne .r10 hrd_sc.1.symm, hmc.trans hmb, hzc.trans hzb, hstc.trans hstb⟩
    by_cases him : (supportsImm && (w != .W64 || fitsImm32 (cb.setWidth 64))) = true
    · simp only [him, ↓reduceIte, emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
      simp only [Bool.and_eq_true] at him
      refine Program.wp.append (hpre_wp s1 hra1 hr1 hm1 hz1 hst1) ?_
      rintro sc ⟨hcrd, hfr, _, hmc, hzc, hstc⟩
      exact finOne hfr hmc hzc hstc (hstepImm him.1 sc rd xa cb him.2 hcrd)
    · simp only [him, Bool.false_eq_true, ↓reduceIte, emitClean_append, emitClean_ite,
        emitClean_cons, emitClean_nil]
      change _root_.Program.wp (moviD .r10 (cb.setWidth 64) ::
        ((if ra == rd then [] else [movW w rd ra]) ++ [.instr (mkReg rd .r10)])) _ E s1
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s1 .r10 (cb.setWidth 64))) ?_
      rintro _ rfl
      refine Program.wp.append (hpre_wp _
        (by rw [Reg64s.get64_set64_of_ne _ .r10 ra _ hra_ne10.symm, hra1])
        (fun r hrd' hsc' => by
          rw [Reg64s.get64_set64_of_ne _ .r10 r _ (ne_of_not_mem_x64Scratch hsc').1.symm]
          exact hr1 r hrd' hsc') hm1 hz1 hst1) ?_
      rintro sc ⟨hcrd, hfr, hr10, hmc, hzc, hstc⟩
      exact finOne hfr hmc hzc hstc (hstepReg sc rd .r10 xa cb hcrd
        (by rw [hr10, Reg64s.get64_set64_same, setWidth_64_setWidth]))
  have runViaR11 : ∀ (s1 : MachineData) (rb : Reg64) (a b : BitVec w.bits),
      (s1.regs.get64 .r11).setWidth w.bits = a → (s1.regs.get64 rb).setWidth w.bits = b →
      (∀ r, r ∉ x64Scratch → s1.regs.get64 r = s_orig.regs.get64 r) →
      s1.dmem = s_orig.dmem → s1.zmms = s_orig.zmms → s1.status = s0.status →
      _root_.Program.wp (emitClean [mkReg .r11 rb, movWI w rd .r11]) (Post a b) E s1 :=
    fun s1 rb a b hr11 hrb hfr1 hm1 hz1 hst1 => by
      simp only [emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (hstepReg s1 .r11 rb a b hr11 hrb)) ?_
      rintro _ ⟨rv2, st', hrv2, hest', rfl⟩
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movW w _ rd .r11)) ?_; rintro _ rfl
      rw [hst1] at hrv2 hest'
      exact ⟨_, st', (setWidth_movWVal w _).trans hrv2, hest', fun r hr' hsc' => by
        rw [Reg64s.get64_set64_of_ne _ rd r _ hr'.symm,
          Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch hsc').2.symm, hfr1 r hsc'],
        by rw [Reg64s.get64_set64_same, Reg64s.get64_set64_same], hm1, hz1, rfl⟩
  cases pa with
  | vec _ => delta carryCoreIns at hcr; dsimp only at hcr; cases hcr
  | imm ca =>
    rcases hpa with rfl; cases pb with
    | vec _ => delta carryCoreIns at hcr; dsimp only at hcr; cases hcr
    | imm cb =>
      rcases hpb with rfl; delta carryCoreIns at hcr; dsimp only at hcr; cases hcr
      simp only [emitClean_cons]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s0 rd (ca.setWidth 64))) ?_
      rintro _ rfl
      exact runRegImm _ rd cb ca hrd_sc.1 (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
        (fun r hr hsc => by rw [Reg64s.get64_set64_of_ne _ rd r _ hr.symm, hregs0 r hsc])
        hm0 hz0 rfl
    | gpr rb =>
      have hrb_sc :=
        ne_of_not_mem_x64Scratch (hargs rb (List.mem_append_right [] List.mem_cons_self))
      have hrb := (GprHolds.bits_iff w _ _).1 hpb
      delta carryCoreIns at hcr; dsimp +zetaHave only at hcr
      by_cases hc : isComm = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at hcr; subst hcr
        obtain ⟨heq, hest⟩ := hcomm hc ca vb (getFlag s0.status)
        refine Program.wp.mono (runRegImm s0 rb ca vb hrb_sc.1 hrb (fun r _ hsc => hregs0 r hsc)
          hm0 hz0 rfl) fun _ ⟨rv', st', hrv', hest', hfr', hrd', hm', hz', hst'⟩ =>
          ⟨rv', st', hrv'.trans heq.symm, (hest s0.status st').2 hest', hfr', hrd', hm', hz', hst'⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcr; subst hcr
        simp only [emitClean_cons]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s0 .r11 (ca.setWidth 64))) ?_
        rintro _ rfl
        exact runViaR11 _ rb ca vb (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
          (by rw [Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_sc.2.symm, hrb])
          (fun r hsc => by
            rw [Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch hsc).2.symm,
              hregs0 r hsc]) hm0 hz0 rfl
  | gpr ra =>
    have hra_sc := ne_of_not_mem_x64Scratch (hargs ra (List.mem_append_left _ List.mem_cons_self))
    have hra := (GprHolds.bits_iff w _ _).1 hpa
    cases pb with
    | vec _ => delta carryCoreIns at hcr; dsimp only at hcr; cases hcr
    | imm cb =>
      rcases hpb with rfl; delta carryCoreIns at hcr; dsimp only at hcr; cases hcr
      exact runRegImm s0 ra cb va hra_sc.1 hra (fun r _ hsc => hregs0 r hsc) hm0 hz0 rfl
    | gpr rb =>
      have hrb_sc := ne_of_not_mem_x64Scratch
        (hargs rb (List.mem_append_right _ List.mem_cons_self))
      have hrb := (GprHolds.bits_iff w _ _).1 hpb; delta carryCoreIns at hcr; dsimp only at hcr
      by_cases h1 : ra == rd
      · have := (beq_reg64_iff ra rd).1 h1; subst ra
        simp only [h1, ↓reduceIte, Option.some.injEq] at hcr; subst hcr
        simp only [emitClean_cons, emitClean_nil]
        exact finOne (fun r _ hsc => hregs0 r hsc) hm0 hz0 rfl (hstepReg s0 rd rb va vb hra hrb)
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcr
      by_cases h2 : isComm && (rb == rd)
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hcr; subst hcr
        simp only [Bool.and_eq_true, beq_reg64_iff] at h2; rcases h2 with ⟨hc, rfl⟩
        obtain ⟨heq, hest⟩ := hcomm hc va vb (getFlag s0.status)
        simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.mono (finOne (fun r _ hsc => hregs0 r hsc) hm0 hz0 rfl
          (hstepReg s0 rb ra vb va hrb hra)) fun _ ⟨rv', st', hrv', hest', r'⟩ =>
          ⟨rv', st', hrv'.trans heq.symm, (hest s0.status st').2 hest', r'⟩
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcr
      by_cases h3 : rb != rd
      · simp only [h3, ↓reduceIte, Option.some.injEq] at hcr; subst hcr
        have hrb_rd := (bne_reg64_iff rb rd).1 h3; simp only [emitClean_cons, emitClean_nil]
        refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s0 rd ra)) ?_; rintro _ rfl
        exact finOne (fun r hr hsc => by
            rw [Reg64s.get64_set64_of_ne _ rd r _ hr.symm, hregs0 r hsc]) hm0 hz0 rfl
          (hstepReg _ rd rb va vb (by rw [Reg64s.get64_set64_same, setWidth_movWVal, hra])
            (by rw [Reg64s.get64_set64_of_ne _ rd rb _ hrb_rd.symm, hrb]))
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcr; subst hcr
      simp only [emitClean_cons]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movW w s0 .r11 ra)) ?_; rintro _ rfl
      exact runViaR11 _ rb va vb (by rw [Reg64s.get64_set64_same, setWidth_movWVal, hra])
        (by rw [Reg64s.get64_set64_of_ne _ .r11 rb _ hrb_sc.2.symm, hrb])
        (fun r hsc => by
          rw [Reg64s.get64_set64_of_ne _ .r11 r _ (ne_of_not_mem_x64Scratch hsc).2.symm,
            hregs0 r hsc]) hm0 hz0 rfl

private theorem wp_coutSeq [Host] {E : Int64 → MachineData → Prop} (w : Width) (flagCc : CondCode)
    {dsum : Reg64} {dc : PDst Reg64 RegMm CondCode .bool} {tl : List Instr} {clob : FlagMask}
    {vsum : BitVec w.bits} {vc : Bool} {s s_mid : MachineData}
    (htl : x64CarryOutSeqIns flagCc dc = some tl) (hdist : x64DistinctDst dsum dc = true)
    (hvsum : (s_mid.regs.get64 dsum).setWidth w.bits = vsum)
    (hfc : flagCc.interp s_mid.status = vc) (hregs : ∀ r, r ≠ dsum → r ∉ x64Scratch →
      s_mid.regs.get64 r = s.regs.get64 r)
    (hm : s_mid.dmem = s.dmem) (hz : s_mid.zmms = s.zmms) (hup :
      x64Mach.UpdFlags x64CondReads s s_mid clob) :
    _root_.Program.wp (emitClean tl)
      (OpPost2 (.bits w.bits) .bool (.gpr dsum) dc vsum vc clob s) E s_mid := by
  cases dc with
  | vec _ => cases htl
  | flag cc =>
    delta x64CarryOutSeqIns at htl; dsimp only at htl
    by_cases heq : cc == flagCc
    · have := (beq_cond_iff cc flagCc).1 heq; subst cc; rw [heq] at htl; cases htl
      exact _root_.Program.wp_nil ⟨(GprHolds.bits_iff w _ _).2 hvsum, hfc, hm,
        x64_frame_of_eq (fun r hr => hregs r (fun h => hr (h ▸ List.mem_cons_self))
          (fun h => hr (List.mem_cons_of_mem _ h))) hz hup⟩
    · rw [Bool.eq_false_iff.mpr heq] at htl; cases htl
  | gpr rc =>
    have hrc_ne : rc ≠ dsum := (bne_reg64_iff rc dsum).1 hdist; cases htl
    refine Program.wp.mono (wp_setccMove s_mid rc flagCc) fun _ hr => hr ▸
      ⟨(GprHolds.bits_iff w _ _).2 (by
          dsimp only [Machine.getGpr]; rw [Reg64s.get64_set64_of_ne _ rc dsum _ hrc_ne, hvsum]),
        by delta Machine.PDstHolds GprHolds; dsimp only
           rw [Reg64s.get64_set64_same, hfc]; cases vc <;> rfl, hm,
        x64_frame_of_eq (fun r hr' => by
          dsimp only [Machine.getGpr]
          rw [Reg64s.get64_set64_of_ne _ rc r _
              (fun h => hr' (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)),
            hregs r (fun h => hr' (h ▸ List.mem_cons_self))
              (fun h => hr' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))]) hz hup⟩

private theorem carryCoreIns_map (w : Width) (isComm supp : Bool) (f : Instr → Instr)
    (hmov : ∀ d r, f (movWI w d r) = movWI w d r) (hmovi : ∀ d c, f (moviI d c) = moviI d c)
    (mr : Reg64 → Reg64 → Instr) (mi : Reg64 → BitVec w.bits → Instr)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) {cr : List Instr}
    (hcr : carryCoreIns w isComm mr mi supp pa pb rd = some cr) :
    carryCoreIns w isComm (fun d s => f (mr d s)) (fun d c => f (mi d c)) supp pa pb rd =
      some (cr.map f) := by
  have hri : ∀ (ra : Reg64) (cb : BitVec w.bits),
      ((let pre := if ra == rd then [] else [movWI w rd ra]
        if supp && (w != .W64 || fitsImm32 (cb.setWidth 64)) then pre ++ [mi rd cb]
        else [moviI .r10 (cb.setWidth 64)] ++ pre ++ [mr rd .r10]).map f) =
      (let pre := if ra == rd then [] else [movWI w rd ra]
       if supp && (w != .W64 || fitsImm32 (cb.setWidth 64)) then pre ++ [f (mi rd cb)]
       else [moviI .r10 (cb.setWidth 64)] ++ pre ++ [f (mr rd .r10)]) := fun ra cb => by
    cases (ra == rd) <;> cases (supp && (w != .W64 || fitsImm32 (cb.setWidth 64))) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
        List.map_cons, List.map_nil, hmov, hmovi]
  cases pa <;> cases pb <;> (delta carryCoreIns at hcr ⊢; dsimp only at hcr ⊢) <;>
    try (cases hcr; done)
  · cases h1 : (_ == rd) <;> cases h2 : (isComm && _ == rd) <;> cases h3 : (_ != rd) <;> (
      simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcr ⊢
      rw [← hcr]; simp only [List.map_cons, List.map_nil, hmov])
  · cases Option.some.inj hcr; exact congrArg some (hri _ _).symm
  · cases isComm <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcr ⊢; rw [← hcr]
      (first | exact (hri _ _).symm | simp only [List.map_cons, List.map_nil, hmov, hmovi]))
  · cases Option.some.inj hcr
    simp only [Option.some.injEq, List.map_cons, hmovi]; congr 1; exact (hri _ _).symm

private noncomputable def x64MapPlainCore (isSub : Bool) :
    PArg Reg64 RegMm CondCode .bool → List Instr → List Instr
  | .imm false, cr => cr.map (if isSub then sbbToSubI else adcToAddI) | _, cr => cr
private noncomputable def adcSbbRes {n : Nat} (isSub : Bool) (a b : BitVec n) (c : Bool) :
    BitVec n :=
  if isSub then a - b - BitVec.ofNat n c.toNat else a + b + BitVec.ofNat n c.toNat
private noncomputable def adcSbbCf {n : Nat} (isSub : Bool) (a b : BitVec n) (c : Bool) : Bool :=
  if isSub then decide (a.toNat < b.toNat + c.toNat)
  else decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat)
private noncomputable def adcSbbOp (w : Width) (isSub useCf : Bool) (d : Reg64) (rhs : Operand w) :
    Operation w :=
  if useCf then if isSub then .sbb (.reg (regW w d)) rhs else .adc (.reg (regW w d)) rhs
  else if isSub then .sub (.reg (regW w d)) rhs else .add (.reg (regW w d)) rhs
private theorem fallsTo_adcSbb_finish (w : Width) (isSub useCf : Bool)
    (st0 : MachineData) (d : Reg64) (a b : BitVec w.bits)
    (P : MachineState → Prop) (next : MachineData → Effects)
    (hk : ∀ s', (∃ rv' st',
      rv'.setWidth w.bits = adcSbbRes isSub a b (useCf && st0.status.cf) ∧
      st'.cf = adcSbbCf isSub a b (useCf && st0.status.cf) ∧
      s' = { st0 with regs := st0.regs.set64 d rv', status := st' }) → (next s').All P)
    (res : BitVec w.bits) (st' : StatusFlags)
    (hres : res = adcSbbRes isSub a b (useCf && st0.status.cf))
    (hcf : st'.cf = adcSbbCf isSub a b (useCf && st0.status.cf)) :
    (next { st0 with regs := st0.regs.set (regW w d) res, status := st' }).All P := by
  obtain ⟨rv', hrv', heq⟩ := setRegW_eq_set64 w st0 d res st'
  exact hk _ ⟨rv', st', hrv'.trans hres, hcf, heq⟩
private theorem cf_adc_comm {n : Nat} (a b : BitVec n) (c : Bool) :
    ((b + a + BitVec.ofNat n c.toNat).unsigned != b.unsigned + a.unsigned + (c.toNat : Int)) =
      decide (2 ^ n ≤ a.toNat + b.toNat + c.toNat) := by
  rw [BitVec.add_comm b a, Int.add_comm b.unsigned a.unsigned]; exact cf_adc_eq a b c
private theorem cf_add0_comm {n : Nat} (a b : BitVec n) :
    ((b + a).unsigned != b.unsigned + a.unsigned) = decide (2 ^ n ≤ a.toNat + b.toNat + 0) := by
  have h := cf_adc_comm a b false; dsimp only [Bool.toNat, cond] at h
  rwa [show BitVec.ofNat _ 0 = 0#_ from rfl, BitVec.add_zero, Int.natCast_zero, Int.add_zero] at h
private theorem cf_sub0_eq {n : Nat} (a b : BitVec n) :
    ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat + 0) := by
  have h := cf_sbb_eq a b false; dsimp only [Bool.toNat, cond] at h
  rwa [show BitVec.ofNat _ 0 = 0#_ from rfl, BitVec.sub_zero, Int.natCast_zero, Int.sub_zero] at h

private theorem fallsTo_adcSbb_reg (w : Width) (hw : w = .W32 ∨ w = .W64) (isSub useCf : Bool)
    (st0 : MachineData) (d sreg : Reg64) (a b : BitVec w.bits)
    (hd : (st0.regs.get64 d).setWidth w.bits = a)
    (hs : (st0.regs.get64 sreg).setWidth w.bits = b) :
    Directive.FallsTo (.instr (x64InsI w (adcSbbOp w isSub useCf d (.reg (regW w sreg))))) st0
      (fun s' => ∃ rv' st', rv'.setWidth w.bits = adcSbbRes isSub a b (useCf && st0.status.cf) ∧
        st'.cf = adcSbbCf isSub a b (useCf && st0.status.cf) ∧
        s' = { st0 with regs := st0.regs.set64 d rv', status := st' }) := by
  intro _ _ _ _ P hk
  cases useCf <;> rcases hw with rfl | rfl <;> cases isSub <;> (
    dsimp only [adcSbbOp, Width.bits] at a b hd hs ⊢
    simp only [Width.bits, Bool.false_eq_true, ↓reduceIte, t_step_simp, hd, hs]
    refine fallsTo_adcSbb_finish _ _ _ st0 d a b P _ hk _ _ ?_ ?_
    · simp only [adcSbbRes, Width.bits, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        Bool.true_and, Bool.toNat, cond]
      try first | exact (BitVec.add_comm b a ▸ (BitVec.add_zero _).symm)
                | exact (BitVec.sub_zero _).symm | rw [BitVec.add_comm b a]
    · simp only [adcSbbCf, Width.bits, Bool.false_eq_true, ↓reduceIte, StatusFlags.from_result,
        Bool.false_and, Bool.true_and, Bool.toNat, cond]
      first | exact cf_sbb_eq a b st0.status.cf | exact cf_sub0_eq a b
            | exact cf_adc_comm a b st0.status.cf | exact cf_add0_comm a b)

private theorem fallsTo_adcSbb_imm (w : Width) (hw : w = .W32 ∨ w = .W64) (isSub useCf : Bool)
    (st0 : MachineData) (d : Reg64) (a b : BitVec w.bits)
    (hd : (st0.regs.get64 d).setWidth w.bits = a) :
    Directive.FallsTo (.instr (x64InsI w (adcSbbOp w isSub useCf d (immBitsOp w b)))) st0
      (fun s' => ∃ rv' st', rv'.setWidth w.bits = adcSbbRes isSub a b (useCf && st0.status.cf) ∧
        st'.cf = adcSbbCf isSub a b (useCf && st0.status.cf) ∧
        s' = { st0 with regs := st0.regs.set64 d rv', status := st' }) := by
  intro _ _ _ _ P hk
  cases useCf <;> rcases hw with rfl | rfl <;> cases isSub <;> (
    dsimp only [adcSbbOp, Width.bits] at a b hd ⊢
    simp only [immBitsOp, Width.bits, Bool.false_eq_true, ↓reduceIte, t_step_simp, hd,
      Int64.toBitVec_ofBitVec]
    rw [truncate_signExtend_64 (by decide)]
    refine fallsTo_adcSbb_finish _ _ _ st0 d a b P _ hk _ _ ?_ ?_
    · simp only [adcSbbRes, Width.bits, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        Bool.true_and, Bool.toNat, cond]
      try first | exact (BitVec.add_comm b a ▸ (BitVec.add_zero _).symm)
                | exact (BitVec.sub_zero _).symm | rw [BitVec.add_comm b a]
    · simp only [adcSbbCf, Width.bits, Bool.false_eq_true, ↓reduceIte, StatusFlags.from_result,
        Bool.false_and, Bool.true_and, Bool.toNat, cond]
      first | exact cf_sbb_eq a b st0.status.cf | exact cf_sub0_eq a b
            | exact cf_adc_comm a b st0.status.cf | exact cf_add0_comm a b)

private theorem wp_adcSbbCore [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (hw : w = .W32 ∨ w = .W64) (isSub useCf : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {dc : PDst Reg64 RegMm CondCode .bool} {cr tl : List Instr}
    {va vb : BitVec w.bits} {vc : Bool} {s0 s_orig : MachineData}
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hdist : x64DistinctDst rd dc = true)
    (hpa : x64Mach.PArgHolds s0 (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s0 (.bits w.bits) pb vb)
    (hvc : (useCf && s0.status.cf) = vc)
    (hregs0 : ∀ r, r ∉ x64Scratch → s0.regs.get64 r = s_orig.regs.get64 r)
    (hm0 : s0.dmem = s_orig.dmem) (hz0 : s0.zmms = s_orig.zmms)
    (hcr : carryCoreIns w (!isSub)
      (fun dst src => x64InsI w (adcSbbOp w isSub useCf dst (.reg (regW w src))))
      (fun dst imm => x64InsI w (adcSbbOp w isSub useCf dst (immBitsOp w imm)))
      true pa pb rd = some cr)
    (htl : x64CarryOutSeqIns .c dc = some tl) :
    _root_.Program.wp (emitClean (cr ++ tl))
      (OpPost2 (.bits w.bits) .bool (.gpr rd) dc
        (adcSbbRes isSub va vb vc) (adcSbbCf isSub va vb vc) maskAll s_orig) E s0 := by
  have hcore := wp_carryCore (E := E) w (!isSub) true _ _ (adcSbbRes isSub)
    (fun st a b st' => st'.cf = adcSbbCf isSub a b (useCf && st.cf))
    (fun hc a b _ => by
      cases isSub with | true => cases hc | false =>
        exact ⟨by dsimp only [adcSbbRes]; rw [ite_eq_right Bool.false_ne_true,
          ite_eq_right Bool.false_ne_true, BitVec.add_comm a b], fun _ _ => by
          dsimp only [adcSbbCf]; rw [ite_eq_right Bool.false_ne_true,
            ite_eq_right Bool.false_ne_true, Nat.add_comm a.toNat b.toNat]⟩)
    (fun st => useCf && st.cf)
    (fallsTo_adcSbb_reg w hw isSub useCf)
    (fun _ st0 d a b _ hd => fallsTo_adcSbb_imm w hw isSub useCf st0 d a b hd)
    hcr hrd hargs hpa hpb hregs0 hm0 hz0
  rw [emitClean_append]
  refine Program.wp.append hcore ?_
  rintro s2 ⟨rv', st2, hrv', hest2, hfr2, hrd2, hm2, hz2, hst2⟩; rw [hvc] at hrv' hest2
  exact wp_coutSeq w .c htl hdist (by rw [hrd2, hrv']) (by rw [hst2]; exact hest2)
    hfr2 hm2 hz2 (updFlags_maskAll _ _)

private theorem wp_cfCarrySeq [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (hw : w = .W32 ∨ w = .W64) (isSub : Bool)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {rd : Reg64} {dc : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {vc : Bool} {s : MachineData}
    (hrd : rd ∉ x64Scratch) (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hdist : x64DistinctDst rd dc = true)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hc : (do
      let sc ← x64SetupCfIns pc
      let cr ← carryCoreIns w (!isSub)
        (fun dst src => x64InsI w (adcSbbOp w isSub true dst (.reg (regW w src))))
        (fun dst imm => x64InsI w (adcSbbOp w isSub true dst (immBitsOp w imm))) true pa pb rd
      let cr' := x64MapPlainCore isSub pc cr
      let tl ← x64CarryOutSeqIns .c dc; some (sc ++ cr' ++ tl, maskAll)) = some (c, clob))
    (hpc : x64Mach.PArgHolds s .bool pc vc) :
    _root_.Program.wp (emitClean c)
      (OpPost2 (.bits w.bits) .bool (.gpr rd) dc
        (adcSbbRes isSub va vb vc) (adcSbbCf isSub va vb vc) clob s) E s := by
  rcases Option.bind_eq_some_iff.mp hc with ⟨sc, hsc, hc⟩
  rcases Option.bind_eq_some_iff.mp hc with ⟨cr, hcr, hc⟩
  rcases Option.bind_eq_some_iff.mp hc with ⟨tl, htl, hc⟩
  rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
  by_cases hpf : pc = .imm false
  · subst hpf; rcases hpc with rfl; cases hsc
    delta x64MapPlainCore; dsimp only; rw [List.nil_append]
    have hcr' := carryCoreIns_map w (!isSub) true (if isSub then sbbToSubI else adcToAddI)
      (fun d r => by cases w <;> cases isSub <;> rfl)
      (fun d c => by cases isSub <;> (dsimp only [moviI]; cases fitsUImm32 c <;> rfl))
      _ _ pa pb rd hcr
    exact wp_adcSbbCore w hw isSub false hrd hargs hdist hpa hpb rfl (fun _ _ => rfl) rfl rfl
      (by cases isSub <;> exact hcr') htl
  · have hcrEq : x64MapPlainCore isSub pc cr = cr := by
      cases pc with
      | imm b => cases b <;> first | exact absurd rfl hpf | rfl
      | _ => rfl
    rw [hcrEq, List.append_assoc, emitClean_append]
    refine Program.wp.append (wp_setupCarryCf hpf hsc hpc) ?_; rintro _ ⟨rv10, st1, hcf1, rfl⟩
    exact wp_adcSbbCore w hw isSub true hrd hargs hdist
      (pargholds_set64_r10 hpa (fun r hr => hargs r (List.mem_append.2 (.inl hr))))
      (pargholds_set64_r10 hpb (fun r hr => hargs r (List.mem_append.2 (.inr hr))))
      (Bool.true_and _ ▸ hcf1)
      (fun r hr => Reg64s.get64_set64_of_ne _ .r10 r _ (ne_of_not_mem_x64Scratch hr).1.symm)
      rfl rfl hcr htl

private theorem wp_adx_gen [Host] {E : Int64 → MachineData → Prop} (w : Width)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {dc : PDst Reg64 RegMm CondCode .bool} {cr tl : List Instr}
    {va vb : BitVec w.bits} {vc : Bool} {s : MachineData}
    (mkReg : Reg64 → Reg64 → Instr) (mkDummy : Reg64 → BitVec w.bits → Instr)
    (flagCc : CondCode) (getF : StatusFlags → Bool) (updSt : StatusFlags → Bool → StatusFlags)
    (clob : FlagMask) (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hdist : x64DistinctDst rd dc = true)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) (hpc : getF s.status = vc)
    (hcr : carryCoreIns w true mkReg mkDummy false pa pb rd = some cr)
    (htl : x64CarryOutSeqIns flagCc dc = some tl)
    (hstep : ∀ (st0 : MachineData) (d sreg : Reg64) (a b : BitVec w.bits),
      (st0.regs.get64 d).setWidth w.bits = a → (st0.regs.get64 sreg).setWidth w.bits = b →
      Directive.FallsTo (.instr (mkReg d sreg)) st0 (fun s' => ∃ rv' st',
        rv'.setWidth w.bits = a + b + BitVec.ofNat w.bits (getF st0.status).toNat ∧
        st' = updSt st0.status (decide (2 ^ w.bits ≤ a.toNat + b.toNat + (getF st0.status).toNat)) ∧
        s' = { st0 with regs := st0.regs.set64 d rv', status := st' }))
    (hgetF : ∀ st b, flagCc.interp (updSt st b) = b) (hupd : ∀ (s0 s1 : MachineData) (b : Bool),
      s1.status = updSt s0.status b → x64Mach.UpdFlags x64CondReads s0 s1 clob) :
    _root_.Program.wp (emitClean (cr ++ tl))
      (OpPost2 (.bits w.bits) .bool (.gpr rd) dc (va + vb + BitVec.ofNat w.bits vc.toNat)
        (decide (2 ^ w.bits ≤ va.toNat + vb.toNat + vc.toNat)) clob s) E s := by
  have hcore := wp_carryCore (E := E) w true false mkReg mkDummy
    (fun a b c => a + b + BitVec.ofNat w.bits c.toNat)
    (fun st a b st' => st' = updSt st (decide (2 ^ w.bits ≤ a.toNat + b.toNat + (getF st).toNat)))
    (fun _ a b _ => ⟨by rw [BitVec.add_comm a b], fun _ _ => by rw [Nat.add_comm a.toNat b.toNat]⟩)
    getF hstep (fun h => by cases h) hcr hrd hargs hpa hpb (fun _ _ => rfl) rfl rfl
  rw [emitClean_append]
  refine Program.wp.append hcore ?_
  rintro s2 ⟨rv', st2, hrv', hest2, hfr2, hrd2, hm2, hz2, hst2⟩; rw [hpc] at hrv' hest2
  exact wp_coutSeq w flagCc htl hdist (by rw [hrd2, hrv']) (by rw [hst2, hest2, hgetF])
    hfr2 hm2 hz2 (hupd s s2 _ (hst2.trans hest2))

private theorem wp_adx [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (hw : w = .W32 ∨ w = .W64) (isCf : Bool) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {rd : Reg64} {dc : PDst Reg64 RegMm CondCode .bool} {cr tl : List Instr}
    {va vb : BitVec w.bits} {vc : Bool} {s : MachineData} (hrd : rd ∉ x64Scratch)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch) (hdist : x64DistinctDst rd dc = true)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hpc : (if isCf then s.status.cf else s.status.of) = vc)
    (hcr : carryCoreIns w true
      (fun dst src => x64InsI w
        (if isCf then .adcx (regW w dst) (.reg (regW w src))
         else .adox (regW w dst) (.reg (regW w src))))
      (fun dst _ => x64InsI w
        (if isCf then .adcx (regW w dst) (.reg (regW w dst))
         else .adox (regW w dst) (.reg (regW w dst)))) false pa pb rd = some cr)
    (htl : x64CarryOutSeqIns (if isCf then .c else .o) dc = some tl) :
    _root_.Program.wp (emitClean (cr ++ tl))
      (OpPost2 (.bits w.bits) .bool (.gpr rd) dc (va + vb + BitVec.ofNat w.bits vc.toNat)
        (decide (2 ^ w.bits ≤ va.toNat + vb.toNat + vc.toNat))
        (if isCf then maskCF else maskOF) s) E s := by
  cases isCf <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc hcr htl ⊢ <;> first
    | refine wp_adx_gen w _ _ .o StatusFlags.of (fun st b => { st with of := b }) maskOF
        hrd hargs hdist hpa hpb hpc hcr htl ?_ (fun _ _ => rfl)
        (fun _ _ _ h => updFlags_maskOF (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]))
    | refine wp_adx_gen w _ _ .c StatusFlags.cf (fun st b => { st with cf := b }) maskCF
        hrd hargs hdist hpa hpb hpc hcr htl ?_ (fun _ _ => rfl)
        (fun _ _ _ h => updFlags_maskCF (by rw [h]) (by rw [h]) (by rw [h]) (by rw [h]))
  all_goals
    intro st0 d sreg a b hd hs _ _ _ _ _ hk
    rcases hw with rfl | rfl <;> (dsimp only [x64InsI, regW, Width.bits] at hd hs ⊢)
    · simp only [t_step_simp, Reg.interp, Reg64s.get_low32, hd, hs, BitVec.zeroExtend_eq_setWidth]
      exact hk _ ⟨_, _, by rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
          BitVec.setWidth_eq, BitVec.add_comm b a],
        by simp only [← cf_adc_eq a b _, BitVec.add_comm a b, Int.add_comm a.unsigned b.unsigned],
        rfl⟩
    · simp only [t_step_simp, Reg.interp, Reg64s.get_low64]
      rw [← BitVec.setWidth_eq (st0.regs.get64 d), ← BitVec.setWidth_eq (st0.regs.get64 sreg),
        hd, hs]
      exact hk _ ⟨_, _, by rw [BitVec.setWidth_eq, BitVec.add_comm b a],
        by simp only [← cf_adc_eq a b _, BitVec.add_comm a b, Int.add_comm a.unsigned b.unsigned],
        rfl⟩

theorem opAddc_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (hw : w = .W32 ∨ w = .W64)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {dsum : PDst Reg64 RegMm CondCode (.bits w.bits)} {dc : PDst Reg64 RegMm CondCode .bool}
    {vh : VariantHint} {c : List Instr} {clob : FlagMask}
    {va vb : BitVec w.bits} {vc : Bool} {s : MachineData}
    (hc : opAddcIns w pa pb pc dsum dc vh = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hdst : ∀ r ∈ @tupDstGprs Reg64 RegMm CondCode [.bits w.bits, .bool] (dsum, dc, ()),
      r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) (hpc : x64Mach.PArgHolds s .bool pc vc) :
    _root_.Program.wp (emitClean c)
      (OpPost2 (.bits w.bits) .bool dsum dc (va + vb + BitVec.ofNat w.bits vc.toNat)
        (decide (2 ^ w.bits ≤ va.toNat + vb.toNat + vc.toNat)) clob s) E s := by
  cases dsum with
  | vec _ => delta opAddcIns at hc; dsimp only at hc; cases hc
  | gpr rd =>
    have hrd : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    have hargs_ab : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch := fun r hr =>
      hargs r (List.mem_append.2 (.inl hr))
    rw [opAddc_eq] at hc
    by_cases hdist : x64DistinctDst rd dc = true
    · simp only [hdist, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      have fb : x64AdcFallbackIns w pa pb pc rd dc = some (c, clob) →
          _root_.Program.wp (emitClean c) (OpPost2 (.bits w.bits) .bool (.gpr rd) dc
          (va + vb + BitVec.ofNat w.bits vc.toNat) (decide
            (2 ^ w.bits ≤ va.toNat + vb.toNat + vc.toNat)) clob s) E s :=
        fun h => wp_cfCarrySeq w hw false hrd hargs_ab hdist hpa hpb (by
          cases pc with
          | imm b => cases b <;> exact h
          | _ => exact h) hpc
      cases vh with
      | adcx | adox =>
        cases pc with
        | flag cc =>
          cases cc with
          | c | o =>
            first | exact fb hc | (
              simp only [Option.bind_eq_bind] at hc
              rcases Option.bind_eq_some_iff.mp hc with ⟨cr, hcr, h1⟩
              rcases Option.bind_eq_some_iff.mp h1 with ⟨tl, htl, h2⟩
              rcases Prod.mk.inj (Option.some.inj h2) with ⟨rfl, rfl⟩
              first | exact wp_adx w hw true hrd hargs_ab hdist hpa hpb hpc hcr htl
                    | exact wp_adx w hw false hrd hargs_ab hdist hpa hpb hpc hcr htl)
          | _ => exact fb hc
        | _ => exact fb hc
      | _ => exact fb hc
    · simp [hdist] at hc

theorem opSubb_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (hw : w = .W32 ∨ w = .W64)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pc : PArg Reg64 RegMm CondCode .bool}
    {ddiff : PDst Reg64 RegMm CondCode (.bits w.bits)} {db : PDst Reg64 RegMm CondCode .bool}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {vc : Bool} {s : MachineData}
    (hc : opSubbIns w pa pb pc ddiff db = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs ++ pc.gprs, r ∉ x64Scratch)
    (hdst : ∀ r ∈ @tupDstGprs Reg64 RegMm CondCode [.bits w.bits, .bool] (ddiff, db, ()),
      r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) (hpc : x64Mach.PArgHolds s .bool pc vc) :
    _root_.Program.wp (emitClean c)
      (OpPost2 (.bits w.bits) .bool ddiff db (va - vb - BitVec.ofNat w.bits vc.toNat)
        (decide (va.toNat < vb.toNat + vc.toNat)) clob s) E s := by
  cases ddiff with
  | vec _ => delta opSubbIns at hc; dsimp only at hc; cases hc
  | gpr rd =>
    have hrd : rd ∉ x64Scratch := hdst rd List.mem_cons_self
    have hargs_ab : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch := fun r hr =>
      hargs r (List.mem_append.2 (.inl hr))
    rw [opSubb_eq] at hc; by_cases hdist : x64DistinctDst rd db = true
    · simp only [hdist, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      exact wp_cfCarrySeq w hw true hrd hargs_ab hdist hpa hpb (by
        cases pc with
        | imm b => cases b <;> exact hc
        | _ => exact hc) hpc
    · simp [hdist] at hc

/-! ## 4. `opMulw_spec` (`umulw`/`smulw` at `[32, 64]`, `.mulxFast` + `.mul`/`.imul1`) -/

private theorem fallsTo_mulx (w : Width) (hw : w = .W32 ∨ w = .W64) (s : MachineData)
    (rlo rhi src : Reg64) (va vb : BitVec w.bits)
    (hsrc : (s.regs.get64 src).setWidth w.bits = va)
    (hrdx : (s.regs.get64 .rdx).setWidth w.bits = vb) :
    Directive.FallsTo (insW w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w src)))) s
      (fun s' => ∃ vlo vhi, vlo.setWidth w.bits = va * vb ∧
        vhi.setWidth w.bits = BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits) ∧
        s' = { s with regs := (s.regs.set64 rlo vlo).set64 rhi vhi }) := by
  intro _ _ _ _ _ hk
  rcases hw with rfl | rfl
  · dsimp only [insW, regW, Width.bits] at hsrc hrdx ⊢
    simp only [t_step_simp, Reg64s.get_low32] at hsrc hrdx ⊢
    rw [hsrc, hrdx]; refine hk _ ⟨_, _, ?_, ?_, rfl⟩
    · rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32, umulw_lo]
    · rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32, umulw_hi]
  · dsimp only [insW, regW, Width.bits] at hsrc hrdx ⊢
    simp only [t_step_simp, Reg64s.get_low64, Reg64s.set_low64] at hsrc hrdx ⊢
    rw [← BitVec.setWidth_eq (s.regs.get64 src), hsrc,
      ← BitVec.setWidth_eq (s.regs.get64 .rdx), hrdx]
    exact hk _ ⟨_, _, by rw [BitVec.setWidth_eq, umulw_lo],
      by rw [BitVec.setWidth_eq, umulw_hi], rfl⟩

private theorem opMulwFast_spec [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (hw : w = .W32 ∨ w = .W64) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {rlo rhi : Reg64} {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hrlo_hi : rlo ≠ rhi) (hrlo_sc : rlo ≠ .r10 ∧ rlo ≠ .r11) (hrhi_sc : rhi ≠ .r10 ∧ rhi ≠ .r11)
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb)
    (hc : opMulwFastIns w pa pb rlo rhi = some (c, clob)) :
    _root_.Program.wp (emitClean c) (OpPost2 (.bits w.bits) (.bits w.bits) (.gpr rlo) (.gpr rhi)
      (va * vb) (BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits)) clob s) E s := by
  let loWant := va * vb
  let hiWant := BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits)
  let Post := OpPost2 (.bits w.bits) (.bits w.bits) (.gpr rlo) (.gpr rhi) loWant hiWant maskNone s
  have hloComm : vb * va = loWant := BitVec.mul_comm vb va
  have hhiComm : BitVec.ofNat w.bits (vb.toNat * va.toNat / 2 ^ w.bits) = hiWant := by
    dsimp only [hiWant]; rw [Nat.mul_comm vb.toNat va.toNat]
  have mkPost : ∀ (rg : Reg64s), (rg.get64 rlo).setWidth w.bits = loWant →
      (rg.get64 rhi).setWidth w.bits = hiWant →
      (∀ r, r ≠ rlo → r ≠ rhi → r ≠ .r10 → r ≠ .r11 → rg.get64 r = s.regs.get64 r) →
      Post { s with regs := rg } := fun rg h1 h2 hfr =>
    ⟨(GprHolds.bits_iff w _ _).2 h1, (GprHolds.bits_iff w _ _).2 h2, rfl,
      x64_frame_of_eq (fun r hr => hfr r
        (fun e => hr (e ▸ List.mem_cons_self))
        (fun e => hr (e ▸ List.mem_cons_of_mem _ List.mem_cons_self))
        (fun e => hr (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (fun e => hr (e ▸ List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        rfl (updFlags_of_status_eq rfl _)⟩
  have finDirect : ∀ (rg : Reg64s) (src : Reg64) (x y : BitVec w.bits),
      x * y = loWant → BitVec.ofNat w.bits (x.toNat * y.toNat / 2 ^ w.bits) = hiWant →
      (rg.get64 src).setWidth w.bits = x → (rg.get64 .rdx).setWidth w.bits = y →
      (∀ r, r ≠ .r10 → r ≠ .r11 → rg.get64 r = s.regs.get64 r) →
      _root_.Program.wp [insW w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w src)))]
        Post E { s with regs := rg } := fun rg src x y hlo hhi hsrc hrdx hfr => by
    refine Program.wp.mono
      (Directive.FallsTo.wp (fallsTo_mulx w hw { s with regs := rg } rlo rhi src x y hsrc hrdx)) ?_
    rintro _ ⟨vlo, vhi, hvlo, hvhi, rfl⟩
    exact mkPost _ (by simp only [Reg64s.get64_set64, hrlo_hi.symm, ↓reduceIte, hvlo, hlo])
      (by simp only [Reg64s.get64_set64, ↓reduceIte, hvhi, hhi])
      fun r h1 h2 h3 h4 => by
        simp only [Reg64s.get64_set64, h1.symm, h2.symm, ↓reduceIte, hfr r h3 h4]
  have finSaveRdx : ∀ (src : Reg64) (ldRdx : Instr) (x y : BitVec w.bits),
      src ≠ .rdx → src ≠ .r10 →
      x * y = loWant → BitVec.ofNat w.bits (x.toNat * y.toNat / 2 ^ w.bits) = hiWant →
      (s.regs.get64 src).setWidth w.bits = x →
      (∀ s1 : MachineData, (∀ r, r ≠ .r10 → s1.regs.get64 r = s.regs.get64 r) →
        Directive.FallsTo (.instr ldRdx) s1 (fun s2 => ∃ rvd, rvd.setWidth w.bits = y ∧
          s2 = { s1 with regs := s1.regs.set64 .rdx rvd })) →
      _root_.Program.wp (emitClean ((if rlo == .rdx || rhi == .rdx then [] else [movI .r10 .rdx]) ++
        [ldRdx, x64InsI w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w src)))] ++
        (if rlo == .rdx || rhi == .rdx then [] else [movI .rdx .r10]))) Post E s :=
    fun src ldRdx x y hsrc_d hsrc_10 hlo hhi hsrc hld => by
    simp only [List.append_assoc, emitClean_append, emitClean_ite, emitClean_cons, emitClean_nil]
    by_cases hskip : (rlo == .rdx || rhi == .rdx) = true
    · rw [hskip, ite_eq_left rfl, ite_eq_left rfl, List.nil_append, List.append_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (hld s (fun _ _ => rfl))) ?_
      rintro _ ⟨rvd, hrvd, rfl⟩
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_mulx w hw _ rlo rhi src x y
        (by rw [Reg64s.get64_set64_of_ne _ .rdx src _ hsrc_d.symm, hsrc])
        (by rw [Reg64s.get64_set64_same, hrvd]))) ?_
      rintro _ ⟨vlo, vhi, hvlo, hvhi, rfl⟩
      have hskip' : rlo = .rdx ∨ rhi = .rdx :=
        (Bool.or_eq_true_iff.mp hskip).imp (beq_reg64_iff ..).1 (beq_reg64_iff ..).1
      exact mkPost _ (by simp only [Reg64s.get64_set64, hrlo_hi.symm, ↓reduceIte, hvlo, hlo])
        (by simp only [Reg64s.get64_set64, ↓reduceIte, hvhi, hhi]) fun r h1 h2 _ _ => by
          have hr_d : r ≠ .rdx := hskip'.elim (· ▸ h1) (· ▸ h2)
          simp only [Reg64s.get64_set64, h1.symm, h2.symm, hr_d.symm, ↓reduceIte]
    · have hsf := Bool.eq_false_iff.mpr hskip
      rw [hsf, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        List.cons_append, List.nil_append]
      have hlo_d : rlo ≠ .rdx := fun h => by rw [(beq_reg64_iff ..).2 h] at hsf; cases hsf
      have hhi_d : rhi ≠ .rdx := fun h => by
        rw [(beq_reg64_iff ..).2 h, Bool.or_true] at hsf; cases hsf
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_movD s .r10 .rdx)) ?_; rintro _ rfl
      refine Program.wp.cons (Directive.FallsTo.wp (hld
        { s with regs := s.regs.set64 .r10 (s.regs.get64 .rdx) }
        (fun r hr => Reg64s.get64_set64_of_ne _ .r10 r _ hr.symm))) ?_
      rintro _ ⟨rvd, hrvd, rfl⟩
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_mulx w hw _ rlo rhi src x y
        (by simp only [Reg64s.get64_set64, hsrc_d.symm, hsrc_10.symm, ↓reduceIte, hsrc])
        (by rw [Reg64s.get64_set64_same, hrvd]))) ?_
      rintro _ ⟨vlo, vhi, hvlo, hvhi, rfl⟩
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_movD _ .rdx .r10)) ?_; rintro _ rfl
      exact mkPost _ (by simp only [Reg64s.get64_set64, hlo_d.symm, hrlo_hi.symm, ↓reduceIte,
          hvlo, hlo])
        (by simp only [Reg64s.get64_set64, hhi_d.symm, ↓reduceIte, hvhi, hhi])
        fun r h1 h2 h3 _ => by
          by_cases hd : r = .rdx
          · subst hd; simp only [Reg64s.get64_set64, reduceCtorEq, hrhi_sc.1, hrlo_sc.1, ↓reduceIte]
          · simp only [Reg64s.get64_set64, Ne.symm hd, h1.symm, h2.symm, h3.symm, ↓reduceIte]
  have finGprImm : ∀ (r : Reg64) (vr ci : BitVec w.bits), r ≠ .r10 →
      (s.regs.get64 r).setWidth w.bits = vr →
      vr * ci = loWant → BitVec.ofNat w.bits (vr.toNat * ci.toNat / 2 ^ w.bits) = hiWant →
      _root_.Program.wp (emitClean (if r == .rdx then
          [moviI .r11 (ci.setWidth 64),
           x64InsI w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w .r11)))]
        else
          (if rlo == .rdx || rhi == .rdx then [] else [movI .r10 .rdx]) ++
          [moviI .rdx (ci.setWidth 64),
           x64InsI w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w r)))] ++
          (if rlo == .rdx || rhi == .rdx then [] else [movI .rdx .r10]))) Post E s :=
    fun r vr ci hr10 hr hlo hhi => by
    by_cases hrd : r = .rdx
    · subst hrd; rw [reg64_beq_self, ite_eq_left rfl, emitClean_cons, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s .r11 (ci.setWidth 64))) ?_
      rintro _ rfl
      exact finDirect _ .r11 ci vr (BitVec.mul_comm ci vr ▸ hlo)
        (Nat.mul_comm ci.toNat vr.toNat ▸ hhi)
        (by rw [Reg64s.get64_set64_same, setWidth_64_setWidth])
        (by rw [Reg64s.get64_set64_of_ne _ .r11 .rdx _ (by decide), hr])
        (fun r' _ h11 => Reg64s.get64_set64_of_ne _ .r11 r' _ h11.symm)
    · rw [reg64_beq_false_of_ne hrd, ite_eq_right Bool.false_ne_true]
      exact finSaveRdx r (moviI .rdx (ci.setWidth 64)) vr ci hrd hr10 hlo hhi hr
        fun s1 _ _ p next jmp P hk => fallsTo_moviD s1 .rdx (ci.setWidth 64) p next jmp P
          fun _ h => hk _ ⟨ci.setWidth 64, setWidth_64_setWidth w ci, h⟩
  cases pa with
  | vec _ => delta opMulwFastIns at hc; dsimp only at hc; cases hc
  | gpr ra =>
    have hra := (GprHolds.bits_iff w _ _).1 hpa
    have hra_sc := ne_of_not_mem_x64Scratch (hargs ra (List.mem_append_left _ List.mem_cons_self))
    cases pb with
    | vec _ => delta opMulwFastIns at hc; dsimp only at hc; cases hc
    | gpr rb =>
      have hrb := (GprHolds.bits_iff w _ _).1 hpb
      have hrb_sc := ne_of_not_mem_x64Scratch
        (hargs rb (List.mem_append_right _ List.mem_cons_self))
      delta opMulwFastIns at hc; dsimp only at hc
      by_cases had : ra = .rdx
      · subst had; rw [reg64_beq_self, ite_eq_left rfl] at hc
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        exact finDirect s.regs rb vb va hloComm hhiComm hrb hra (fun _ _ _ => rfl)
      rw [reg64_beq_false_of_ne had, ite_eq_right Bool.false_ne_true] at hc
      by_cases hbd : rb = .rdx
      · subst hbd; rw [reg64_beq_self, ite_eq_left rfl] at hc
        rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩; rw [emitClean_cons, emitClean_nil]
        exact finDirect s.regs ra va vb rfl rfl hra hrb (fun _ _ _ => rfl)
      rw [reg64_beq_false_of_ne hbd, ite_eq_right Bool.false_ne_true] at hc
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      exact finSaveRdx ra (movWI w .rdx rb) va vb had hra_sc.1 rfl rfl hra
        fun s1 hs1 _ p next jmp P hk => fallsTo_movW w s1 .rdx rb p next jmp P fun _ h =>
          hk _ ⟨_, by rw [setWidth_movWVal, hs1 rb hrb_sc.1, hrb], h⟩
    | imm cb =>
      rcases hpb with rfl; delta opMulwFastIns at hc; dsimp only at hc
      have h := finGprImm ra va cb hra_sc.1 hra rfl rfl
      cases had : (ra == .rdx) <;>
        (simp only [had, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc h;
         rcases hc with ⟨rfl, rfl⟩; exact h)
  | imm ca =>
    rcases hpa with rfl
    cases pb with
    | vec _ => delta opMulwFastIns at hc; dsimp only at hc; cases hc
    | gpr rb =>
      have hrb := (GprHolds.bits_iff w _ _).1 hpb
      have hrb_sc := ne_of_not_mem_x64Scratch
        (hargs rb (List.mem_append_right [] List.mem_cons_self))
      delta opMulwFastIns at hc; dsimp only at hc
      have h := finGprImm rb vb ca hrb_sc.1 hrb hloComm hhiComm
      cases hbd : (rb == .rdx) <;>
        (simp only [hbd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hc h;
         rcases hc with ⟨rfl, rfl⟩; exact h)
    | imm cb =>
      rcases hpb with rfl; delta opMulwFastIns at hc; dsimp only at hc
      rcases Prod.mk.inj (Option.some.inj hc) with ⟨rfl, rfl⟩
      rw [emitClean_cons, emitClean_cons, emitClean_nil]
      refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_moviD s rlo (loWant.setWidth 64))) ?_
      rintro _ rfl
      refine Program.wp.mono (Directive.FallsTo.wp (fallsTo_moviD _ rhi (hiWant.setWidth 64))) ?_
      rintro _ rfl
      exact mkPost _ (by simp only [Reg64s.get64_set64, hrlo_hi.symm, ↓reduceIte,
          setWidth_64_setWidth])
        (by simp only [Reg64s.get64_set64, ↓reduceIte, setWidth_64_setWidth])
        fun r h1 h2 _ _ => by simp only [Reg64s.get64_set64, h1.symm, h2.symm, ↓reduceIte]

private theorem fallsTo_mulCore (w : Width) (hw : w = .W32 ∨ w = .W64) (isSigned : Bool)
    (s : MachineData) (va vb : BitVec w.bits)
    (hrax : (s.regs.get64 .rax).setWidth w.bits = va) (hr11 : (s.regs.get64 .r11).setWidth w.bits =
      vb) :
    Directive.FallsTo (insW w (if isSigned then .imul1 (.reg (regW w .r11)) else .mul (.reg
      (regW w .r11)))) s
      (fun s' => ∃ rax' rdx' status', rax'.setWidth w.bits = va * vb ∧
        rdx'.setWidth w.bits =
          (if isSigned then (BitVec.ofInt (w.bits + w.bits)
            (va.toInt * vb.toInt)).extractLsb' w.bits w.bits
                                else BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits)) ∧
        s' = { s with regs := (s.regs.set64 .rax rax').set64 .rdx rdx', status := status' }) := by
  intro _ _ _ _ _ hk
  cases isSigned <;> rcases hw with rfl | rfl <;>
    (dsimp only [insW, regW, Width.bits] at hrax hr11 ⊢)
  · simp only [t_step_simp, Reg64s.get_low32, show (Width.W32 == .W8) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hrax hr11 ⊢
    rw [hrax, hr11]; exact fun _ _ _ _ => hk _ ⟨_, _, _,
      by rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32],
      by rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32,
        ite_eq_right Bool.false_ne_true, umulw_hi], rfl⟩
  · simp only [t_step_simp, Reg64s.get_low64, Reg64s.set_low64,
      show (Width.W64 == .W8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrax hr11 ⊢
    rw [← BitVec.setWidth_eq (s.regs.get64 .rax), hrax, ← BitVec.setWidth_eq (s.regs.get64 .r11),
      hr11]
    exact fun _ _ _ _ => hk _ ⟨_, _, _, BitVec.setWidth_eq _,
      by rw [BitVec.setWidth_eq, ite_eq_right Bool.false_ne_true, umulw_hi], rfl⟩
  · obtain ⟨hlo, hhi⟩ := imul1_low_W .W32 (.inl rfl) va vb
    simp only [t_step_simp, Reg64s.get_low32, show (Width.W32 == .W8) = false from rfl,
      Bool.false_eq_true, ↓reduceIte] at hrax hr11 ⊢
    rw [hrax, hr11]; exact fun _ _ _ _ => hk _ ⟨_, _, _,
      by rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32, hlo],
      by rw [BitVec.zeroExtend_eq_setWidth, setWidth_64_setWidth .W32, ite_eq_left rfl]; exact hhi,
      rfl⟩
  · obtain ⟨hlo, hhi⟩ := imul1_low_W .W64 (.inr rfl) va vb
    simp only [t_step_simp, Reg64s.get_low64, Reg64s.set_low64,
      show (Width.W64 == .W8) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hrax hr11 ⊢
    rw [← BitVec.setWidth_eq (s.regs.get64 .rax), hrax, ← BitVec.setWidth_eq (s.regs.get64 .r11),
      hr11]
    exact fun _ _ _ _ => hk _ ⟨_, _, _, by rw [BitVec.setWidth_eq, hlo],
      by rw [BitVec.setWidth_eq, ite_eq_left rfl]; exact hhi, rfl⟩

private noncomputable def mulwHi (w : Width) (isSigned : Bool) (va vb : BitVec w.bits) :
    BitVec w.bits :=
  if isSigned then (BitVec.ofInt (w.bits + w.bits) (va.toInt * vb.toInt)).extractLsb' w.bits w.bits
  else BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits)
private theorem wp_mulStep [Host] {E : Int64 → MachineData → Prop} (w : Width)
    (hw : w = .W32 ∨ w = .W64) (isSigned : Bool) (va vb : BitVec w.bits) {s : MachineData}
    {rg : Reg64s} {stf : StatusFlags} {rest : List Instr} {Q : MachineData → Prop}
    (ha : (rg.get64 .rax).setWidth w.bits = va) (hb : (rg.get64 .r11).setWidth w.bits = vb)
    (h : ∀ rax' rdx' st', rax'.setWidth w.bits = va * vb →
      rdx'.setWidth w.bits = mulwHi w isSigned va vb → _root_.Program.wp (emitClean rest) Q E
        { s with regs := (rg.set64 .rax rax').set64 .rdx rdx', status := st' }) :
    _root_.Program.wp (emitClean (x64InsI w
      (if isSigned then .imul1 (.reg (regW w .r11)) else .mul (.reg (regW w .r11))) :: rest))
      Q E { s with regs := rg, status := stf } := by
  rw [emitClean_cons]
  exact Program.wp.cons (Directive.FallsTo.wp (fallsTo_mulCore w hw isSigned
    { s with regs := rg, status := stf } va vb ha hb)) fun _ ⟨a', d', st', ha', hd', hr⟩ =>
    hr ▸ h a' d' st' ha' hd'
private theorem wp_finMul [Host] {E : Int64 → MachineData → Prop} {w : Width} {isSigned : Bool}
    {rlo rhi : Reg64} {va vb : BitVec w.bits} {s : MachineData} {rg : Reg64s} {stf : StatusFlags}
    (hlo : (rg.get64 rlo).setWidth w.bits = va * vb)
    (hhi : (rg.get64 rhi).setWidth w.bits = mulwHi w isSigned va vb)
    (hfr : ∀ r, r ≠ rlo → r ≠ rhi → r ≠ .r10 → r ≠ .r11 → rg.get64 r = s.regs.get64 r) :
    _root_.Program.wp (emitClean []) (OpPost2 (.bits w.bits) (.bits w.bits) (.gpr rlo) (.gpr rhi)
      (va * vb) (mulwHi w isSigned va vb) maskAll s) E { s with regs := rg, status := stf } := by
  rw [emitClean_nil]
  exact _root_.Program.wp_nil ⟨(GprHolds.bits_iff w _ _).2 hlo, (GprHolds.bits_iff w _ _).2 hhi,
    rfl, x64_frame_of_eq (fun r hr => hfr r (fun e => hr (e ▸ List.mem_cons_self))
      (fun e => hr (e ▸ List.mem_cons_of_mem _ List.mem_cons_self))
      (fun e => hr (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (fun e => hr (e ▸ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      rfl (updFlags_maskAll _ _)⟩
private theorem reg64_and_beq_false {a b c d : Reg64} (h : ¬(a = c ∧ b = d)) :
    (a == c && b == d) = false := by
  cases h1 : (a == c) <;> cases h2 : (b == d) <;> first
    | rfl | exact absurd ⟨(beq_reg64_iff ..).1 h1, (beq_reg64_iff ..).1 h2⟩ h

theorem opMulw_spec [Host] {E : Int64 → MachineData → Prop} (w : Width) (hw : w = .W32 ∨ w = .W64)
    (isSigned : Bool) {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {dlo dhi : PDst Reg64 RegMm CondCode (.bits w.bits)} {vh : VariantHint}
    {c : List Instr} {clob : FlagMask} {va vb : BitVec w.bits} {s : MachineData}
    (hc : opMulwIns w isSigned pa pb dlo dhi vh = some (c, clob))
    (hargs : ∀ r ∈ pa.gprs ++ pb.gprs, r ∉ x64Scratch)
    (hdst : ∀ r ∈ @tupDstGprs Reg64 RegMm CondCode [.bits w.bits, .bits w.bits] (dlo, dhi, ()),
      r ∉ x64Scratch)
    (hpa : x64Mach.PArgHolds s (.bits w.bits) pa va)
    (hpb : x64Mach.PArgHolds s (.bits w.bits) pb vb) :
    _root_.Program.wp (emitClean c) (OpPost2 (.bits w.bits) (.bits w.bits) dlo dhi (va * vb)
      (if isSigned then (BitVec.ofInt (w.bits + w.bits)
        (va.toInt * vb.toInt)).extractLsb' w.bits w.bits
       else BitVec.ofNat w.bits (va.toNat * vb.toNat / 2 ^ w.bits)) clob s) E s := by
  cases dlo with
  | vec _ => delta opMulwIns at hc; dsimp only at hc; cases hc
  | gpr rlo =>
    cases dhi with
    | vec _ => delta opMulwIns at hc; dsimp only at hc; cases hc
    | gpr rhi =>
      have hrlo_sc := ne_of_not_mem_x64Scratch (hdst rlo List.mem_cons_self)
      have hrhi_sc := ne_of_not_mem_x64Scratch
        (hdst rhi (List.mem_cons_of_mem _ List.mem_cons_self))
      delta opMulwIns at hc; dsimp +zetaHave only at hc
      cases heq : (rlo == rhi) with
      | true => rw [heq, ite_eq_left rfl] at hc; cases hc
      | false =>
        have hrlo_hi : rlo ≠ rhi := fun h => by rw [(beq_reg64_iff ..).2 h] at heq; cases heq
        rw [heq, ite_eq_right Bool.false_ne_true] at hc
        cases hmx : (!isSigned && vh == .mulxFast) with
        | true =>
          rw [hmx, ite_eq_left rfl] at hc
          have his : isSigned = false := by cases isSigned <;> first | rfl | cases hmx
          subst his; rw [ite_eq_right Bool.false_ne_true]
          exact opMulwFast_spec w hw hrlo_hi hrlo_sc hrhi_sc hargs hpa hpb hc
        | false =>
          rw [hmx, ite_eq_right Bool.false_ne_true] at hc
          rcases Option.bind_eq_some_iff.mp hc with ⟨da, hda, hc⟩
          rcases Option.bind_eq_some_iff.mp hc with ⟨db, hdb, hc⟩
          rcases Prod.mk.inj (Option.some.inj hc) with ⟨hseq, rfl⟩; rw [← hseq]
          let Post := OpPost2 (.bits w.bits) (.bits w.bits) (.gpr rlo) (.gpr rhi) (va * vb)
            (mulwHi w isSigned va vb) maskAll s
          change _root_.Program.wp _ Post E s
          have hp_cons : ∀ (xs : List Instr), (∀ rv10 rv11, rv10.setWidth w.bits = va →
              rv11.setWidth w.bits = vb → _root_.Program.wp (emitClean xs) Post E
                { s with regs := (s.regs.set64 .r10 rv10).set64 .r11 rv11 }) →
              _root_.Program.wp (emitClean (da :: db :: xs)) Post E s := fun xs hxs => by
            rw [emitClean_cons, emitClean_cons]
            refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits s .r10 hda hpa)) ?_
            rintro _ ⟨rv10, h10, rfl⟩
            have hpb1 := x64_pargHolds_bits_set64 .r10 rv10 s.status hpb
              fun r hr => (ne_of_not_mem_x64Scratch (hargs r (List.mem_append_right _ hr))).1
            refine Program.wp.cons (Directive.FallsTo.wp (fallsTo_argToBits _ .r11 hdb hpb1)) ?_
            rintro _ ⟨rv11, h11, rfl⟩; exact hxs rv10 rv11 h10 h11
          clear hda hdb hseq hargs hdst hpa hpb hmx heq
          rcases hrlo_sc with ⟨hrlo10, hrlo11⟩; rcases hrhi_sc with ⟨hrhi10, hrhi11⟩
          by_cases hc1 : rlo = .rax ∧ rhi = .rdx
          · rcases hc1 with ⟨rfl, rfl⟩; simp only [reg64_beq_self, Bool.and_self, ↓reduceIte]
            refine hp_cons _ fun rv10 rv11 h10 h11 => wp_movStep (wp_mulStep w hw isSigned va vb
              (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, h10])
              (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, h11])
              fun _ _ _ ha' hd' => wp_finMul
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, ha'])
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hd'])
                fun r h1 h2 h3 h4 => by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                  h1.symm, h2.symm, h3.symm, h4.symm])
          rw [reg64_and_beq_false hc1, ite_eq_right Bool.false_ne_true]
          by_cases hc2 : rlo = .rdx ∧ rhi = .rax
          · rcases hc2 with ⟨rfl, rfl⟩; simp only [reg64_beq_self, Bool.and_self, ↓reduceIte]
            refine hp_cons _ fun rv10 rv11 h10 h11 => wp_movStep (wp_mulStep w hw isSigned va vb
              (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, h10])
              (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, h11])
              fun _ _ _ ha' hd' => wp_movStep (wp_movStep (wp_movStep (wp_finMul
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, ha'])
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hd'])
                fun r h1 h2 h3 h4 => by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                  h1.symm, h2.symm, h3.symm, h4.symm]))))
          rw [reg64_and_beq_false hc2, ite_eq_right Bool.false_ne_true]
          by_cases hlo_a : rlo = .rax
          · subst hlo_a; have hhi_d : rhi ≠ .rdx := fun h => hc1 ⟨rfl, h⟩
            rw [reg64_beq_self, ite_eq_left rfl]
            refine hp_cons _ fun rv10 rv11 h10 h11 =>
              wp_movStep (wp_movStep (wp_mulStep w hw isSigned va vb
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, h10])
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, h11])
                fun _ _ _ ha' hd' => wp_movStep (wp_movStep (wp_finMul
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrlo_hi.symm, ha'])
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hhi_d.symm, hd'])
                  fun r h1 h2 h3 h4 => by
                    by_cases hd : r = .rdx
                    · subst hd; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrhi10]
                    simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                      Ne.symm hd, h1.symm, h2.symm, h3.symm, h4.symm]))))
          rw [reg64_beq_false_of_ne hlo_a, ite_eq_right Bool.false_ne_true]
          have hlo_a : rlo ≠ .rax := hlo_a
          by_cases hhi_d : rhi = .rdx
          · subst hhi_d; rw [reg64_beq_self, ite_eq_left rfl]
            refine hp_cons _ fun rv10 rv11 h10 h11 =>
              wp_movStep (wp_movStep (wp_mulStep w hw isSigned va vb
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrlo10, h10])
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrlo11, h11])
                fun _ _ _ ha' hd' => wp_movStep (wp_movStep (wp_movStep (wp_finMul
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hlo_a.symm, ha'])
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrlo_hi, hd'])
                  fun r h1 h2 h3 h4 => by
                    by_cases ha : r = .rax
                    · subst ha; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                        hrlo10, hrlo_hi.symm, hlo_a.symm]
                    simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                      Ne.symm ha, h1.symm, h2.symm, h3.symm, h4.symm])))))
          rw [reg64_beq_false_of_ne hhi_d, ite_eq_right Bool.false_ne_true]
          have hhi_d : rhi ≠ .rdx := hhi_d
          by_cases hlo_d : rlo = .rdx
          · subst hlo_d; have hhi_a : rhi ≠ .rax := fun h => hc2 ⟨rfl, h⟩
            rw [reg64_beq_self, ite_eq_left rfl]
            refine hp_cons _ fun rv10 rv11 h10 h11 =>
              wp_movStep (wp_movStep (wp_mulStep w hw isSigned va vb
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrhi10, h10])
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrhi11, h11])
                fun _ _ _ ha' hd' => wp_movStep (wp_movStep (wp_movStep (wp_movStep (wp_finMul
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hhi_a, ha'])
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                    hhi_a.symm, hhi_d.symm, hd'])
                  fun r h1 h2 h3 h4 => by
                    by_cases ha : r = .rax
                    · subst ha; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                        hrhi10, hhi_d.symm, hhi_a.symm]
                    simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                      Ne.symm ha, h1.symm, h2.symm, h3.symm, h4.symm]))))))
          rw [reg64_beq_false_of_ne hlo_d, ite_eq_right Bool.false_ne_true]
          have hlo_d : rlo ≠ .rdx := hlo_d
          by_cases hhi_a : rhi = .rax
          · subst hhi_a; rw [reg64_beq_self, ite_eq_left rfl]
            refine hp_cons _ fun rv10 rv11 h10 h11 =>
              wp_movStep (wp_movStep (wp_mulStep w hw isSigned va vb
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrlo10, h10])
                (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrlo11, h11])
                fun _ _ _ ha' hd' => wp_movStep (wp_movStep (wp_movStep (wp_movStep (wp_finMul
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                    hlo_d.symm, hlo_a.symm, ha'])
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hlo_d, hd'])
                  fun r h1 h2 h3 h4 => by
                    by_cases hd : r = .rdx
                    · subst hd; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                        hrlo10, hlo_d.symm, hlo_a.symm]
                    simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                      Ne.symm hd, h1.symm, h2.symm, h3.symm, h4.symm]))))))
          rw [reg64_beq_false_of_ne hhi_a, ite_eq_right Bool.false_ne_true]
          have hhi_a : rhi ≠ .rax := hhi_a
          refine hp_cons _ fun rv10 rv11 h10 h11 =>
            wp_movStep (wp_movStep (wp_movStep (wp_mulStep w hw isSigned va vb
              (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrhi10, hrlo10, h10])
              (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte, hrhi11, hrlo11, h11])
              fun _ _ _ ha' hd' => wp_movStep (wp_movStep (wp_movStep (wp_movStep
                (wp_movStep (wp_movStep (wp_finMul
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                    hlo_d.symm, hrlo_hi.symm, hrlo10.symm, hlo_a.symm, ha'])
                  (by simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                    hhi_d.symm, hlo_d, hd'])
                  fun r h1 h2 h3 h4 => by
                    by_cases hd : r = .rdx
                    · subst hd; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                        hrhi10, hhi_a.symm, hrlo_hi, hrhi10.symm, hhi_d.symm, hlo_d]
                    by_cases ha : r = .rax
                    · subst ha; simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                        hrlo10, hlo_d.symm, hlo_a.symm, hrlo_hi.symm, h2.symm]
                    simp only [Reg64s.get64_set64, reduceCtorEq, ↓reduceIte,
                      Ne.symm hd, Ne.symm ha, h1.symm, h2.symm, h3.symm, h4.symm])))))))))

end

end LeanQbe.T.Amd64
