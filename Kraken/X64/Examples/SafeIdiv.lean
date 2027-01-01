module

import Kraken.Tactics
public import Kraken.X64.OmniSemantics
import Kraken.X64.Parser
import Std.Tactic.BVDecide

/-!
# Trap-Free Signed 64-Bit Division / Remainder (`safeIdiv`)

Verifies the branch-guarded x86-64 signed 64-bit division/remainder sequence:
```asm
; in: rax = x, rcx = d     out: rax = q, rdx = r, rcx same
    lea  rdx, [rcx+1]
    cmp  rdx, 1
    jbe  cold          ; d is 0 or -1: only divisors that can trap
    cqo
    idiv rcx
done:
    jmp  exit
cold:                  ; rdx = d+1
    imul rdx, rax      ; r = x if d=0, 0 if d=-1
    neg  rax
    and  rax, rcx      ; q = 0 if d=0, -x if d=-1
    jmp  done
exit:
```

For ALL 64-bit bitvectors `x = s.regs.rax.toBitVec` and `d = s.regs.rcx.toBitVec`
(including `d = 0` and `(INT64_MIN, -1)`):
- Execution never traps (`idiv` never raises `#DE`).
- Reaches `done:` (`safeIdiv_reaches_done`) and `exit:` (`safeIdiv_correct : FragmentSpec ...`) with
  `rax = x.sdiv d` (`0` if `d = 0`, `-x` if `d = -1`, signed truncating quotient otherwise) and
  `rdx = x.srem d` (`x` if `d = 0`, `0` if `d = -1`, signed truncating remainder otherwise).
- Preserves `rcx`, all other GPRs, `zmms`, `df`, and `dmem`.
- Satisfies `x = d * q + r` everywhere and `r.toInt.natAbs < d.toInt.natAbs` whenever `d ≠ 0`.
-/

open Kraken (WellFormedLayout Labels label! label?_eq_some_addrOf)
open Kraken.X64 Kraken.X64.Parser

public section

namespace Examples.X64.SafeIdiv

def safeIdiv : Program := ⸨prog|
  leaq 1(%rcx), %rdx
  cmpq $1, %rdx
  jbe cold
  cqo
  idivq %rcx
done:
  jmp exit
cold:
  imulq %rax, %rdx
  negq %rax
  andq %rcx, %rax
  jmp done
exit:
⸩

private theorem sdiv_eq_ofInt (x d : BitVec 64) :
    x.sdiv d = BitVec.ofInt 64 (x.toInt.tdiv d.toInt) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]

private theorem srem_eq_ofInt (x d : BitVec 64) :
    x.srem d = BitVec.ofInt 64 (x.toInt.tmod d.toInt) := by
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

private theorem sdiv_zero (x : BitVec 64) : x.sdiv 0#64 = 0#64 := by
  rw [sdiv_eq_ofInt]; simp

private theorem sdiv_neg_one (x : BitVec 64) : x.sdiv (-1#64) = -x := by
  rw [sdiv_eq_ofInt]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_neg]

private theorem srem_zero (x : BitVec 64) : x.srem 0#64 = x := by
  rw [srem_eq_ofInt]; simp

private theorem srem_neg_one (x : BitVec 64) : x.srem (-1#64) = 0#64 := by
  rw [srem_eq_ofInt]; simp

private theorem sdiv_ite (x d : BitVec 64) :
    x.sdiv d = if d = 0#64 then 0#64 else if d = -1#64 then -x else x.sdiv d := by
  split
  · next h => subst h; exact sdiv_zero x
  · split
    · next h => subst h; exact sdiv_neg_one x
    · rfl

private theorem srem_ite (x d : BitVec 64) :
    x.srem d = if d = 0#64 then x else if d = -1#64 then 0#64 else x.srem d := by
  split
  · next h => subst h; exact srem_zero x
  · split
    · next h => subst h; exact srem_neg_one x
    · rfl

private theorem tdiv_ofInt_eq_self (x d : BitVec 64) (hd0 : d ≠ 0#64) (hd1 : d ≠ -1#64) :
    (BitVec.ofInt 64 (x.toInt.tdiv d.toInt)).toInt = x.toInt.tdiv d.toInt := by
  rw [BitVec.toInt_ofInt]
  have hx1 : -(2 ^ 63 : Int) ≤ x.toInt := x.le_toInt
  have hx2 : x.toInt < 2 ^ 63 := x.toInt_lt
  have hd_int0 : d.toInt ≠ 0 := fun h => hd0 (BitVec.eq_of_toInt_eq (by simpa using h))
  have hd_int1 : d.toInt ≠ -1 := fun h => hd1 (BitVec.eq_of_toInt_eq (by simpa using h))
  by_cases hdpos1 : d.toInt = 1
  · simp only [hdpos1, Int.tdiv_one]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  · have hnat2 : 2 ≤ d.toInt.natAbs := by omega
    have hq_nat : (x.toInt.tdiv d.toInt).natAbs = x.toInt.natAbs / d.toInt.natAbs :=
      Int.natAbs_tdiv x.toInt d.toInt
    have hq_lt : (x.toInt.tdiv d.toInt).natAbs < 2 ^ 63 := by
      have h1 : x.toInt.natAbs ≤ 2 ^ 63 := by omega
      have h2 : x.toInt.natAbs / d.toInt.natAbs ≤ 2 ^ 63 / 2 :=
        Nat.le_trans (Nat.div_le_div_left hnat2 (by omega)) (Nat.div_le_div_right h1)
      omega
    exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem cqo_dividend_eq (x : BitVec 64) :
    (if x.msb then (-1#64 : BitVec 64) else 0#64).toInt * 2 ^ 64 + x.toNat = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond x]
  have hmsb : x.msb = decide (2 ^ 63 ≤ x.toNat) := BitVec.msb_eq_decide x
  have hneg1 : (-1#64 : BitVec 64).toInt = -1 := by decide
  have hzero : (0#64 : BitVec 64).toInt = 0 := by decide
  by_cases h : x.msb = true
  · have hge : ¬(2 * x.toNat < 2 ^ 64) := by rw [hmsb, decide_eq_true_eq] at h; omega
    simp [h, hge]; omega
  · have hlt : 2 * x.toNat < 2 ^ 64 := by rw [hmsb, decide_eq_true_eq] at h; omega
    simp [h, hlt]

private theorem jbe_branch_iff (d : BitVec 64) :
    ((↑d.toNat != (↑(d + 1#64).toNat : Int) - 1 || d == 0#64) = true) ↔
      (d = 0#64 ∨ d = -1#64) := by
  have hlt : d.toNat < 2 ^ 64 := d.isLt
  have hadd : (d + 1#64).toNat = (d.toNat + 1) % 2 ^ 64 := by
    rw [BitVec.toNat_add]; simp
  have heq0 : d = 0#64 ↔ d.toNat = 0 := by
    constructor
    · intro h; subst h; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)
  have heqm1 : d = -1#64 ↔ d.toNat = 2 ^ 64 - 1 := by
    constructor
    · intro h; subst h; decide
    · intro h; exact BitVec.eq_of_toNat_eq (by simpa using h)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, hadd, heq0, heqm1]
  omega

private theorem sdiv_mul_add_srem (x d : BitVec 64) :
    d * x.sdiv d + x.srem d = x := by
  rw [sdiv_eq_ofInt, srem_eq_ofInt]
  have h : BitVec.ofInt 64 d.toInt * BitVec.ofInt 64 (x.toInt.tdiv d.toInt) +
      BitVec.ofInt 64 (x.toInt.tmod d.toInt) = x := by
    rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add,
      show d.toInt * x.toInt.tdiv d.toInt + x.toInt.tmod d.toInt = x.toInt from by
        have := Int.tmod_add_tdiv_mul x.toInt d.toInt
        rw [Int.mul_comm d.toInt]
        omega,
      BitVec.ofInt_toInt]
  simpa only [BitVec.ofInt_toInt] using h

private theorem srem_natAbs_lt (x d : BitVec 64) (hd : d ≠ 0#64) :
    (x.srem d).toInt.natAbs < d.toInt.natAbs := by
  rw [BitVec.toInt_srem, Int.natAbs_tmod]
  exact Nat.mod_lt _ (Int.natAbs_pos.mpr fun h => hd (BitVec.eq_of_toInt_eq (by simpa using h)))

/-- `safeIdiv` executes trap-free for all 64-bit `(rax, rcx)` and reaches `done:` with
`rax = x.sdiv d`, `rdx = x.srem d`, and all other GPRs, `zmms`, `df`, and `dmem` preserved. -/
theorem safeIdiv_reaches_done [layout : WellFormedLayout safeIdiv] (s : MachineData) :
    let := safeIdiv.toExecutable.labels
    let x := s.regs.rax.toBitVec
    let d := s.regs.rcx.toBitVec
    Eventually (step1 safeIdiv.toExecutable)
      (fun st =>
        st.pc = label! "done" ∧
        st.data.regs = { s.regs with
          rax := UInt64.ofBitVec (x.sdiv d)
          rdx := UInt64.ofBitVec (x.srem d) } ∧
        st.data.zmms = s.zmms ∧
        st.data.df = s.df ∧
        st.data.dmem = s.dmem)
      ⟨s, layout.start⟩ := by
  kprologue safeIdiv with s
  sym => kstep 3; tactic =>
  simp (config := { zetaDelta := true }) only [BitVec.unsigned, BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.shiftRight_zero, BitVec.ofNat_toNat,
    Int64.reduceToInt, BitVec.ofInt_toInt, BitVec.setWidth_eq, BitVec.ofInt_ofNat]
  have hsub : rcx.toBitVec + 0#64 + 1#64 - 1#64 = rcx.toBitVec := by bv_decide
  have hadd0 : rcx.toBitVec + 0#64 + 1#64 = rcx.toBitVec + 1#64 := by bv_decide
  rw [show BitVec.ofNat 64 rcx.toNat = rcx.toBitVec from BitVec.eq_of_toNat_eq (by simp), hsub, hadd0]
  split
  next hcold =>
    have hd_cases := (jbe_branch_iff rcx.toBitVec).mp hcold
    sym => kstep 4; tactic =>
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      Reg64s.mk.injEq, and_true, true_and]
    rcases hd_cases with hd | hd
    · simp only [hd, sdiv_zero, srem_zero]
      constructor <;> apply UInt64.eq_of_toBitVec_eq <;> dsimp only <;> bv_decide
    · simp only [hd, sdiv_neg_one, srem_neg_one]
      constructor <;> apply UInt64.eq_of_toBitVec_eq <;> dsimp only <;> bv_decide
  next hhot =>
    have hnot : ¬(rcx.toBitVec = 0#64 ∨ rcx.toBitVec = -1#64) :=
      fun h => hhot ((jbe_branch_iff rcx.toBitVec).mpr h)
    have hd0 : rcx.toBitVec ≠ 0#64 := fun h => hnot (Or.inl h)
    have hd1 : rcx.toBitVec ≠ -1#64 := fun h => hnot (Or.inr h)
    sym => kstep 2; tactic =>
    rename_i n_val
    have hn : n_val = rax.toBitVec.toInt := by
      simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.setWidth_eq,
        BitVec.ofNat_toNat]
      simpa [show BitVec.ofNat 64 rax.toNat = rax.toBitVec from BitVec.eq_of_toNat_eq (by simp),
        apply_ite BitVec.toInt]
        using cqo_dividend_eq rax.toBitVec
    rw [hn]
    have hdiv_ok :
        ((rcx.toBitVec == 0 ||
          (BitVec.ofInt 64 (rax.toBitVec.toInt.tdiv rcx.toBitVec.toInt)).toInt !=
            rax.toBitVec.toInt.tdiv rcx.toBitVec.toInt)) = false := by
      rw [tdiv_ofInt_eq_self _ _ hd0 hd1]
      simp [hd0]
    simp only [hdiv_ok, Bool.false_eq_true, ↓reduceIte]
    intro _
    refine .done _ ⟨rfl, ?_, rfl, rfl, rfl⟩
    rw [← sdiv_eq_ofInt, ← srem_eq_ofInt]

/-- Full `FragmentSpec` correctness for `safeIdiv` (from entry to `exit:`):
- Trap-free for all 64-bit `(rax, rcx)`.
- Computes `rax = q = x.sdiv d` (`0` if `d = 0`, `-x` if `d = -1`, signed truncating quotient otherwise)
  and `rdx = r = x.srem d` (`x` if `d = 0`, `0` if `d = -1`, signed truncating remainder otherwise).
- Satisfies `x = d * q + r` everywhere and `r.toInt.natAbs < d.toInt.natAbs` for `d ≠ 0`.
- Preserves `rcx`, all other GPRs, `zmms`, `df`, and `dmem`. -/
theorem safeIdiv_correct [layout : WellFormedLayout safeIdiv] :
    FragmentSpec safeIdiv (fun _ => True) fun s s' =>
      let x := s.regs.rax.toBitVec
      let d := s.regs.rcx.toBitVec
      let q := x.sdiv d
      let r := x.srem d
      s'.regs = { s.regs with
        rax := UInt64.ofBitVec q
        rdx := UInt64.ofBitVec r } ∧
      s'.regs.rcx = s.regs.rcx ∧
      q = (if d = 0#64 then 0#64 else if d = -1#64 then -x else x.sdiv d) ∧
      r = (if d = 0#64 then x else if d = -1#64 then 0#64 else x.srem d) ∧
      x = d * q + r ∧
      (d ≠ 0#64 → r.toInt.natAbs < d.toInt.natAbs) ∧
      s'.zmms = s.zmms ∧
      s'.df = s.df ∧
      s'.dmem = s.dmem := by
  intro s _
  change Eventually (step1 safeIdiv.toExecutable) _ ⟨s, layout.start⟩
  refine eventually_trans _ _ _ _ (safeIdiv_reaches_done s) ?_
  rintro ⟨data, pc⟩ ⟨hpc, hregs, hzmms, hdf, hdmem⟩
  dsimp only at hpc hregs hzmms hdf hdmem
  rw [hpc, Labels.label!_of_label? (label?_eq_some_addrOf (p := safeIdiv) (lbl := "done") rfl)]
  sym => kstep; tactic =>
  refine .done _ ⟨rfl, hregs, ?_, ?_, ?_, (sdiv_mul_add_srem _ _).symm,
    fun hd => srem_natAbs_lt _ _ hd, hzmms, hdf, hdmem⟩
  · simp [hregs]
  · exact sdiv_ite _ _
  · exact srem_ite _ _

/-- info: 'Examples.X64.SafeIdiv.safeIdiv_reaches_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms safeIdiv_reaches_done

/-- info: 'Examples.X64.SafeIdiv.safeIdiv_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms safeIdiv_correct

end Examples.X64.SafeIdiv
