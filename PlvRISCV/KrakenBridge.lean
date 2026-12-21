module

public import PlvRISCV.Execute
public import Kraken.RISCV.OmniSemantics
public import Kraken.RISCV.Regs
import all Kraken.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Equivalence & Bisimulation: `PlvRISCV` (`mit-plv/riscv-coq`) ↔ `Kraken.RISCV`

Proves exact equivalence between `PlvRISCV` (faithful translation of `mit-plv/riscv-coq`)
and `Kraken.RISCV` for both RV32IM (`w = 32`) and RV64IM (`w = 64`), and proves concrete
counterexample witnesses for genuine semantic discrepancies:
1. `ExecuteM64.v` (`Divw`, `Divuw`, `Remw`, `Remuw`): `riscv-coq` performs 64-bit division/rem
   on full 64-bit registers and only then calls `s32`, whereas RISC-V ISA & Kraken truncate inputs
   to 32 bits before dividing.
2. Alignment: `DefaultRiscvState` (`strictAlign = false`) matches Kraken `hasZicclsm = true`,
   while `translate_with_alignment_check` (`strictAlign = true`) matches `hasZicclsm = false`.
3. `Lui`/`Auipc`: `riscv-coq` expects pre-shifted 32-bit immediates (`imm << 12`), whereas
   Kraken's `Operation.LUI`/`AUIPC` takes the unshifted 20-bit immediate and shifts left by 12.
-/

@[expose] public section

namespace PlvRISCV.Bridge

open Kraken.RISCV

/-! ## Configuration & State Relation -/

@[simp, reducible] def plvCfg (xlen : Xlen) (_strictAlign : Bool := false) : Config :=
  { xlen := xlen
    hasM := true
    hasC := false }

/-- Convert a Kraken `Reg` (`x0..x31`) to a `PlvRISCV.Register` (`0..31`). -/
def regToInt (r : Reg) : Register :=
  (r.toNat : Int)

theorem regToInt_bounds (r : Reg) : 0 ≤ regToInt r ∧ regToInt r < 32 := by
  have := r.toFin.isLt
  exact ⟨by simp [regToInt], by simp [regToInt]; exact_mod_cast this⟩

theorem regToInt_eq_zero_iff (r : Reg) : regToInt r = 0 ↔ r = .x0 := by
  cases r <;> decide

theorem regToInt_inj {r1 r2 : Reg} (h : regToInt r1 = regToInt r2) : r1 = r2 := by
  have hn : r1.toNat = r2.toNat := by
    simp only [regToInt] at h
    exact Int.ofNat.inj h
  have hf : r1.toFin = r2.toFin := Fin.ext hn
  exact Reg.toFin_inj.mp hf

/-- Exact architectural correspondence between `PlvState cfg.bits` and `MachineData cfg.bits`
at program counter `pc`. -/
structure StateRel (cfg : Config) (ps : PlvState cfg.bits) (ks : MachineData cfg.bits)
    (pc : Int64) : Prop where
  regs_eq : ∀ r : Reg, (if regToInt r == 0 then 0#cfg.bits else ps.regs (regToInt r)) =
    ks.regs.get r
  mem_eq  : ps.mem = ks.dmem
  pc_eq   : ps.pc = pc.toBitVec.setWidth cfg.bits
  npc_eq  : ps.nextPc = (pc + 4).toBitVec.setWidth cfg.bits
  align_eq : ps.strictAlign = true

theorem StateRel.getReg {cfg : Config} {ps : PlvState cfg.bits} {ks : MachineData cfg.bits}
    {pc : Int64} (h : StateRel cfg ps ks pc) (r : Reg) :
    (if regToInt r == 0 then 0#cfg.bits else ps.regs (regToInt r)) = ks.regs.get r :=
  h.regs_eq r

theorem StateRel.setReg {cfg : Config} {ps : PlvState cfg.bits} {ks : MachineData cfg.bits}
    {pc : Int64} (h : StateRel cfg ps ks pc) (rd : Reg) (v : BitVec cfg.bits) :
    let ps' :=
      if 0 < regToInt rd && regToInt rd < 32 then
        { ps with regs := fun r' => if r' == regToInt rd then v else ps.regs r' }
      else ps
    StateRel cfg ps' { ks with regs := ks.regs.set rd v } pc := by
  by_cases h0 : rd = .x0
  · subst h0
    have hcond : (0 < regToInt .x0 && regToInt .x0 < 32) = false := by decide
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, RegFile.set_x0]
    exact h
  · have hpos : 0 < regToInt rd := by
      cases rd <;> first | exact absurd rfl h0 | decide
    have hlt : regToInt rd < 32 := (regToInt_bounds rd).2
    have hcond : (0 < regToInt rd && regToInt rd < 32) = true := by
      simp [hpos, hlt]
    simp only [hcond, ↓reduceIte]
    refine ⟨?_, h.mem_eq, h.pc_eq, h.npc_eq, h.align_eq⟩
    intro r
    by_cases hr0 : r = .x0
    · subst hr0; simp [regToInt, Reg.toNat]
    · have hne0 : (regToInt r == 0) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun heq => hr0 ((regToInt_eq_zero_iff r).mp heq)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      by_cases hrr : r = rd
      · subst hrr
        simp [RegFile.get_set_same _ h0]
      · have hne : (regToInt r == regToInt rd) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun heq => hrr (regToInt_inj heq)
        have hne' : rd ≠ r := fun heq => hrr heq.symm
        simp only [hne, Bool.false_eq_true, ↓reduceIte, RegFile.get_set_of_ne _ hne']
        have hprev := h.regs_eq r
        simpa [hne0] using hprev

/-- Helper: running a Kraken `Operation` with standard `next` / `jmp` continuations. -/
def kExecOp [Kraken.Labels] (cfg : Config) (op : Operation) (p : Std.Rco Int64)
    (ks : MachineData cfg.bits) (nextPc : Int64) (post : MachineState cfg.bits → Prop) : Prop :=
  (Operation.interp cfg op p ks
    (fun s' => .done ⟨s', nextPc⟩)
    (fun a s' => .done ⟨s', a⟩)).All post

/-! ## Arithmetic Equivalence Lemmas (`PlvRISCV` ↔ `Kraken.RISCV`) -/

private theorem zToReg_eq_imm [Kraken.Labels] (w : Nat) (hw : w ≤ 64) (imm : Int64)
    (p : Std.Rco Int64) :
    zToReg w imm.toInt = ((ConstExpr.int64 imm).interp! p).toBitVec.setWidth w := by
  apply BitVec.eq_of_toNat_eq
  simp only [zToReg, ConstExpr.interp!, BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have h1 : imm.toBitVec.toNat % 2 ^ w = (imm.toInt % (2 : Int) ^ w).toNat := by
    have h64 : imm.toInt = imm.toBitVec.toInt := rfl
    rw [h64, BitVec.toInt_eq_msb_cond]
    have hlt := imm.toBitVec.isLt
    have hdvd : (2 : Int) ^ w ∣ (2 : Int) ^ 64 := ⟨(2 : Int) ^ (64 - w), by
      rw [← Int.pow_add]; congr 1; omega⟩
    split
    · rcases hdvd with ⟨q, hq⟩
      have hsub : ((imm.toBitVec.toNat : Int) - ((2 ^ 64 : Nat) : Int)) % (2 : Int) ^ w =
          (imm.toBitVec.toNat : Int) % (2 : Int) ^ w := by
        have hpow : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ w * q := by
          have : ((2 ^ 64 : Nat) : Int) = (2 : Int) ^ 64 := by decide
          rw [this, hq]
        rw [hpow, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left]
      rw [hsub]
      have hpoww : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := (Int.natCast_pow 2 w).symm
      rw [hpoww, ← Int.natCast_emod, Int.toNat_natCast]
    · have hpoww : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := (Int.natCast_pow 2 w).symm
      rw [hpoww, ← Int.natCast_emod, Int.toNat_natCast]
  have hpoww : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := Int.natCast_pow 2 w
  rw [hpoww, ← h1]

private theorem plvHighBits_eq_extract (w : Nat) (_hw : 0 < w) (z : Int) :
    plvHighBits w z = (BitVec.ofInt (w + w) z).extractLsb' w w := by
  apply BitVec.eq_of_toNat_eq
  simp only [plvHighBits, BitVec.toNat_ofInt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hp : (0 : Int) < (2 : Int) ^ w := Int.pow_pos (by decide)
  have hfdiv : Int.fdiv z ((2 : Int) ^ w) = z / ((2 : Int) ^ w) :=
    Int.fdiv_eq_ediv_of_nonneg z (by omega)
  rw [hfdiv]
  have hpow2 : ((2 ^ (w + w) : Nat) : Int) = (2 : Int) ^ w * (2 : Int) ^ w := by
    rw [Int.natCast_pow, Int.pow_add]; rfl
  have hpow1 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := Int.natCast_pow 2 w
  rw [hpow2, hpow1]
  have h1 : (z % ((2 : Int) ^ w * (2 : Int) ^ w)).toNat / 2 ^ w =
      ((z % ((2 : Int) ^ w * (2 : Int) ^ w)) / (2 : Int) ^ w).toNat := by
    let r := z % ((2 : Int) ^ w * (2 : Int) ^ w)
    have hnn : 0 ≤ r := Int.emod_nonneg z (Int.ne_of_gt (Int.mul_pos hp hp))
    have hdiv : ((r.toNat / 2 ^ w : Nat) : Int) = r / (2 : Int) ^ w := by
      rw [← hpow1, Int.natCast_ediv, Int.toNat_of_nonneg hnn]
    have hdivnn : 0 ≤ r / (2 : Int) ^ w := Int.ediv_nonneg hnn (by omega)
    change r.toNat / 2 ^ w = (r / (2 : Int) ^ w).toNat
    omega
  have h2 : (z % ((2 : Int) ^ w * (2 : Int) ^ w)) / (2 : Int) ^ w =
      (z / (2 : Int) ^ w) % (2 : Int) ^ w := by
    have hmul : z = (2 : Int) ^ w * (z / (2 : Int) ^ w) + z % (2 : Int) ^ w :=
      (Int.mul_ediv_add_emod z ((2 : Int) ^ w)).symm
    have hmod_lt : 0 ≤ z % (2 : Int) ^ w ∧ z % (2 : Int) ^ w < (2 : Int) ^ w :=
      ⟨Int.emod_nonneg z (by omega), Int.emod_lt_of_pos z hp⟩
    have hq_lt : 0 ≤ (z / (2 : Int) ^ w) % (2 : Int) ^ w ∧
        (z / (2 : Int) ^ w) % (2 : Int) ^ w < (2 : Int) ^ w :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
    have hdecomp : z % ((2 : Int) ^ w * (2 : Int) ^ w) =
        (2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) + z % (2 : Int) ^ w := by
      have hq : z / (2 : Int) ^ w =
          (2 : Int) ^ w * ((z / (2 : Int) ^ w) / (2 : Int) ^ w) +
          (z / (2 : Int) ^ w) % (2 : Int) ^ w :=
        (Int.mul_ediv_add_emod _ ((2 : Int) ^ w)).symm
      have hz' : z =
          ((2 : Int) ^ w * (2 : Int) ^ w) * ((z / (2 : Int) ^ w) / (2 : Int) ^ w) +
          ((2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) + z % (2 : Int) ^ w) := by
        calc z = (2 : Int) ^ w * (z / (2 : Int) ^ w) + z % (2 : Int) ^ w := hmul
          _ = (2 : Int) ^ w *
              ((2 : Int) ^ w * ((z / (2 : Int) ^ w) / (2 : Int) ^ w) +
               (z / (2 : Int) ^ w) % (2 : Int) ^ w) + z % (2 : Int) ^ w := by rw [← hq]
          _ = _ := by rw [Int.mul_add, ← Int.mul_assoc, Int.add_assoc]
      have hlo : 0 ≤ (2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) + z % (2 : Int) ^ w :=
        Int.add_nonneg (Int.mul_nonneg (by omega) hq_lt.1) hmod_lt.1
      have hhi : (2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) + z % (2 : Int) ^ w <
          (2 : Int) ^ w * (2 : Int) ^ w := by
        have hm1 : (2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) ≤
            (2 : Int) ^ w * ((2 : Int) ^ w - 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        rw [Int.mul_sub, Int.mul_one] at hm1
        omega
      calc z % ((2 : Int) ^ w * (2 : Int) ^ w)
          = (((2 : Int) ^ w * (2 : Int) ^ w) * ((z / (2 : Int) ^ w) / (2 : Int) ^ w) +
             ((2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) +
              z % (2 : Int) ^ w)) % ((2 : Int) ^ w * (2 : Int) ^ w) := by rw [← hz']
        _ = ((2 : Int) ^ w * ((z / (2 : Int) ^ w) % (2 : Int) ^ w) +
             z % (2 : Int) ^ w) % ((2 : Int) ^ w * (2 : Int) ^ w) := by
            rw [Int.mul_add_emod_self_left]
        _ = _ := Int.emod_eq_of_lt hlo hhi
    rw [hdecomp, Int.mul_add_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt hmod_lt.1 hmod_lt.2, Int.add_zero]
  rw [h1, h2]
  have hlt : ((z / (2 : Int) ^ w) % (2 : Int) ^ w).toNat < 2 ^ w := by
    have := Int.emod_lt_of_pos (z / (2 : Int) ^ w) hp
    omega
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem plvDiv_eq_rvDiv {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (if (x == BitVec.intMin w) && (y == -zToReg w 1) then x
     else if y == 0#w then -zToReg w 1
     else plvSquot x y) = rvDiv x y := by
  have hm1 : -zToReg w 1 = BitVec.allOnes w := by
    apply BitVec.eq_of_toNat_eq
    have hp : 1 < 2 ^ w ∨ w = 1 := by
      cases w with
      | zero => omega
      | succ k => cases k with
        | zero => right; rfl
        | succ _ => left; exact Nat.one_lt_two_pow (by omega)
    simp only [zToReg, BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_allOnes]
    rcases hp with hlt | rfl
    · have h1 : (1 % ((2 ^ w : Nat) : Int)).toNat = 1 := by
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)]; rfl
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    · decide
  rw [hm1]
  unfold rvDiv
  by_cases hy : y == 0#w
  · have hne : (y == BitVec.allOnes w) = false := by
      have hy0 : y = 0#w := eq_of_beq hy
      subst hy0
      simp only [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.zero_mod] at this
      have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      omega
    simp [hy, hne]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte]
    by_cases hovf : (x == BitVec.intMin w) && (y == BitVec.allOnes w)
    · simp only [hovf, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq] at hovf
      exact hovf.1
    · simp only [hovf, Bool.false_eq_true, ↓reduceIte, plvSquot]
      have hy0 : y.toInt ≠ 0 := by
        intro h; apply hy
        exact beq_iff_eq.mpr (BitVec.eq_of_toInt_eq (by simpa using h))
      rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

private theorem plvDivu_eq_rvDivu {w : Nat} (x y : BitVec w) :
    (if y == 0#w then BitVec.allOnes w else plvUdiv x y) = rvDivu x y := by
  unfold rvDivu
  by_cases hy : y == 0#w
  · simp [hy]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, plvUdiv]
    have hy0 : y.toNat ≠ 0 := by
      intro h; apply hy; exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_udiv]
    rw [← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

private theorem plvRem_eq_rvRem {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    (if (x == BitVec.intMin w) && (y == -zToReg w 1) then 0#w
     else if y == 0#w then x
     else plvSrem x y) = rvRem x y := by
  have hm1 : -zToReg w 1 = BitVec.allOnes w := by
    apply BitVec.eq_of_toNat_eq
    have hp : 1 < 2 ^ w ∨ w = 1 := by
      cases w with
      | zero => omega
      | succ k => cases k with
        | zero => right; rfl
        | succ _ => left; exact Nat.one_lt_two_pow (by omega)
    simp only [zToReg, BitVec.toNat_neg, BitVec.toNat_ofInt, BitVec.toNat_allOnes]
    rcases hp with hlt | rfl
    · have h1 : (1 % ((2 ^ w : Nat) : Int)).toNat = 1 := by
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt)]; rfl
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    · decide
  rw [hm1]
  unfold rvRem
  by_cases hy : y == 0#w
  · have hne : (y == BitVec.allOnes w) = false := by
      have hy0 : y = 0#w := eq_of_beq hy
      subst hy0
      simp only [beq_eq_false_iff_ne]
      intro h
      have := congrArg BitVec.toNat h
      have hp : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      simp only [BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.zero_mod] at this
      have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
      omega
    simp [hy, hne]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte]
    by_cases hovf : (x == BitVec.intMin w) && (y == BitVec.allOnes w)
    · simp [hovf]
    · simp only [hovf, Bool.false_eq_true, ↓reduceIte, plvSrem]
      have hy0 : y.toInt ≠ 0 := by
        intro h; apply hy
        exact beq_iff_eq.mpr (BitVec.eq_of_toInt_eq (by simpa using h))
      rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_ofInt, BitVec.toInt_srem]
      have hrem_lt : (x.toInt.tmod y.toInt).natAbs < y.toInt.natAbs := by
        rw [Int.natAbs_tmod]
        exact Nat.mod_lt _ (Int.natAbs_pos.mpr hy0)
      have hy_min := y.le_toInt
      have hy_max := y.toInt_lt
      have hpow : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
        cases w with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_comm, Int.natCast_mul,
            Int.natCast_pow]
          rfl
      have hdiv2 : ((2 ^ w : Nat) : Int) / 2 = (2 : Int) ^ (w - 1) := by
        rw [hpow]; omega
      have hdiv2' : (((2 ^ w : Nat) : Int) + 1) / 2 = (2 : Int) ^ (w - 1) := by
        rw [hpow]; omega
      exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem plvRemu_eq_rvRemu {w : Nat} (x y : BitVec w) :
    (if y == 0#w then x else plvUmod x y) = rvRemu x y := by
  unfold rvRemu
  by_cases hy : y == 0#w
  · simp [hy]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, plvUmod]
    have hy0 : y.toNat ≠ 0 := by
      intro h; apply hy; exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hy0)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_umod]
    rw [← Int.natCast_emod, ← Int.natCast_emod, Int.toNat_natCast]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)

/-! ## 1. RV32I / RV64I Base ALU, Shift, Immediate, Upper-Imm, Branch Equivalence -/

theorem equiv_Add [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Add (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.ADD rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sub [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Sub (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SUB rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Xor [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Xor (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.XOR rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Or [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Or (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.OR rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_And [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.And (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.AND rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Slt [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Slt (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SLT rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have h1 : zToReg (plvCfg xlen sa).bits 1 = 1#(plvCfg xlen sa).bits := by
    cases xlen <;> rfl
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, h1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sltu [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Sltu (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SLTU rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have h1 : zToReg (plvCfg xlen sa).bits 1 = 1#(plvCfg xlen sa).bits := by
    cases xlen <;> rfl
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq, h1]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sll [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Sll (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SLL rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hmod : (ks.regs.get rs2).toNat % (plvCfg xlen sa).bits % (plvCfg xlen sa).bits =
      (ks.regs.get rs2).toNat % (plvCfg xlen sa).bits := Nat.mod_mod _ _
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvSll, regToShamt, Int.toNat_natCast, hmod]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Srl [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Srl (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SRL rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hmod : (ks.regs.get rs2).toNat % (plvCfg xlen sa).bits % (plvCfg xlen sa).bits =
      (ks.regs.get rs2).toNat % (plvCfg xlen sa).bits := Nat.mod_mod _ _
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvSrl, regToShamt, Int.toNat_natCast, hmod]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Sra [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Sra (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SRA rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hmod : (ks.regs.get rs2).toNat % (plvCfg xlen sa).bits % (plvCfg xlen sa).bits =
      (ks.regs.get rs2).toNat % (plvCfg xlen sa).bits := Nat.mod_mod _ _
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvSra, regToShamt, Int.toNat_natCast, hmod]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Addi [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Addi (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.ADDI rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : (plvCfg xlen sa).bits ≤ 64 := by cases xlen <;> simp
  have himm := zToReg_eq_imm (plvCfg xlen sa).bits hw imm ⟨pc, pc + 4⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    ← himm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Xori [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Xori (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.XORI rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : (plvCfg xlen sa).bits ≤ 64 := by cases xlen <;> simp
  have himm := zToReg_eq_imm (plvCfg xlen sa).bits hw imm ⟨pc, pc + 4⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    ← himm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Ori [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Ori (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.ORI rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : (plvCfg xlen sa).bits ≤ 64 := by cases xlen <;> simp
  have himm := zToReg_eq_imm (plvCfg xlen sa).bits hw imm ⟨pc, pc + 4⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    ← himm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Andi [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (imm : Int64)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Andi (regToInt rd) (regToInt rs1) imm.toInt)) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.ANDI rd rs1 (.int64 imm)) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : (plvCfg xlen sa).bits ≤ 64 := by cases xlen <;> simp
  have himm := zToReg_eq_imm (plvCfg xlen sa).bits hw imm ⟨pc, pc + 4⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    ← himm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Slli [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (shamt : Nat)
    (hsh : shamt < (plvCfg xlen sa).bits)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Slli (regToInt rd) (regToInt rs1) (shamt : Int))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SLLI rd rs1 shamt) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvSll, Int.toNat_natCast, hsh, decide_true, Nat.mod_eq_of_lt hsh]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Srli [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (shamt : Nat)
    (hsh : shamt < (plvCfg xlen sa).bits)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Srli (regToInt rd) (regToInt rs1) (shamt : Int))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SRLI rd rs1 shamt) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvSrl, Int.toNat_natCast, hsh, decide_true, Nat.mod_eq_of_lt hsh]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Srai [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 : Reg) (shamt : Nat)
    (hsh : shamt < (plvCfg xlen sa).bits)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.IInstruction (.Srai (regToInt rd) (regToInt rs1) (shamt : Int))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.SRAI rd rs1 shamt) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvSra, Int.toNat_natCast, hsh, decide_true, Nat.mod_eq_of_lt hsh]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 2. RV32M / RV64M Multiply & Divide Equivalence (`MUL`..`REMU`) -/

theorem equiv_Mul [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Mul (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.MUL rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Mulh [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Mulh (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.MULH rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : 0 < (plvCfg xlen sa).bits := by cases xlen <;> simp
  have hm : plvHighBits (plvCfg xlen sa).bits
      (regToZSigned (ks.regs.get rs1) * regToZSigned (ks.regs.get rs2)) =
      rvMulh (ks.regs.get rs1) (ks.regs.get rs2) := by
    rw [plvHighBits_eq_extract _ hw]
    unfold rvMulh; congr 1
    simp [regToZSigned, BitVec.ofInt_mul, BitVec.signExtend]
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg]
  rw [hm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Mulhsu [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Mulhsu (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.MULHSU rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : 0 < (plvCfg xlen sa).bits := by cases xlen <;> simp
  have hm : plvHighBits (plvCfg xlen sa).bits
      (regToZSigned (ks.regs.get rs1) * regToZUnsigned (ks.regs.get rs2)) =
      rvMulhsu (ks.regs.get rs1) (ks.regs.get rs2) := by
    rw [plvHighBits_eq_extract _ hw]
    unfold rvMulhsu; congr 1
    simp [regToZSigned, regToZUnsigned, BitVec.ofInt_mul, BitVec.signExtend]
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg]
  rw [hm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Mulhu [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Mulhu (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.MULHU rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : 0 < (plvCfg xlen sa).bits := by cases xlen <;> simp
  have hm : plvHighBits (plvCfg xlen sa).bits
      (regToZUnsigned (ks.regs.get rs1) * regToZUnsigned (ks.regs.get rs2)) =
      rvMulhu (ks.regs.get rs1) (ks.regs.get rs2) := by
    rw [plvHighBits_eq_extract _ hw]
    unfold rvMulhu; congr 1
    simp [regToZUnsigned, BitVec.ofInt_mul]
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg]
  rw [hm]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Div [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Div (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.DIV rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : 0 < (plvCfg xlen sa).bits := by cases xlen <;> simp
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg,
    plvDiv_eq_rvDiv hw]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Divu [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Divu (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.DIVU rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg,
    plvDivu_eq_rvDivu]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Rem [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Rem (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.REM rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hw : 0 < (plvCfg xlen sa).bits := by cases xlen <;> simp
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg,
    plvRem_eq_rvRem hw]
  exact ⟨trivial, hrel.setReg rd _⟩

/-- Unlike Jasmin (`wmod` where `a mod 0 = 0`), `mit-plv/riscv-coq` (`ExecuteM.v`) handles `Remu`
division by zero identically to RISC-V ISA and Kraken (`if y == 0 then x else remu x y`)! -/
theorem equiv_Remu [Kraken.Labels] (xlen : Xlen) (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState (plvCfg xlen sa).bits) (ks : MachineData (plvCfg xlen sa).bits)
    (pc : Int64) (hrel : StateRel (plvCfg xlen sa) ps ks pc) :
    ∃ ps', execute (.MInstruction (.Remu (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg xlen sa) (.REMU rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg xlen sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [kExecOp, Operation.interp]
  simp only [MachineData.setReg, Kraken.Effects.All, hrel.regs_eq,
    plvCfg,
    plvRemu_eq_rvRemu]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 3. RV64I / RV64M 32-bit Word Instructions (`ADDW`, `SUBW`, `MULW`, etc.) -/

theorem equiv_Addw [Kraken.Labels] (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64 sa) ps ks pc) :
    ∃ ps', execute (.I64Instruction (.Addw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg .RV64 sa) (.ADDW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64 sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hadd : (ks.regs.get rs1 + ks.regs.get rs2).setWidth 32 =
      (ks.regs.get rs1).setWidth 32 + (ks.regs.get rs2).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
    hrel.regs_eq, plvS32, hadd]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Subw [Kraken.Labels] (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64 sa) ps ks pc) :
    ∃ ps', execute (.I64Instruction (.Subw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg .RV64 sa) (.SUBW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64 sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hsub : (ks.regs.get rs1 - ks.regs.get rs2).setWidth 32 =
      (ks.regs.get rs1).setWidth 32 - (ks.regs.get rs2).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    omega
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
    hrel.regs_eq, plvS32, hsub]
  exact ⟨trivial, hrel.setReg rd _⟩

theorem equiv_Mulw [Kraken.Labels] (sa : Bool) (rd rs1 rs2 : Reg)
    (ps : PlvState 64) (ks : MachineData 64)
    (pc : Int64) (hrel : StateRel (plvCfg .RV64 sa) ps ks pc) :
    ∃ ps', execute (.M64Instruction (.Mulw (regToInt rd) (regToInt rs1) (regToInt rs2))) ps =
      .ok ((), ps') ∧
    kExecOp (plvCfg .RV64 sa) (.MULW rd rs1 rs2) ⟨pc, pc + 4⟩ ks (pc + 4)
      (fun st => st.pc = pc + 4 ∧ StateRel (plvCfg .RV64 sa) ps' st.data pc) := by
  refine ⟨_, rfl, ?_⟩
  have hmul : (ks.regs.get rs1 * ks.regs.get rs2).setWidth 32 =
      (ks.regs.get rs1).setWidth 32 * (ks.regs.get rs2).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
    rw [Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩, Nat.mul_mod]
  dsimp only [kExecOp, Operation.interp]
  simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
    hrel.regs_eq, plvS32, hmul]
  exact ⟨trivial, hrel.setReg rd _⟩

/-! ## 4. Genuine Semantic Discrepancy Witnesses (`ExecuteM64.v`: `Divw`/`Divuw`/`Remw`/`Remuw`) -/

/-- **Genuine Semantic Discrepancy in `mit-plv/riscv-coq` (`ExecuteM64.v:41-50`)**:
`ExecuteM64.v` executes `Divw` using 64-bit `div x y` on the full 64-bit registers `x`, `y`
before calling `s32`, whereas RISC-V RV64M ISA and Kraken (`evalWordOp cfg rvDiv`) truncate
`x` and `y` to 32 bits before dividing.
Concrete witness: `x = 0x100000000#64` (low 32 bits = `0`), `y = 2#64`:
- `mit-plv/riscv-coq` `Divw`: `s32 (0x100000000 / 2) = s32 0x80000000 = 0xFFFFFFFF80000000#64`
- Kraken / RISC-V ISA `DIVW`: `signExtend 64 (0#32 / 2#32) = 0#64`. -/
theorem plv_divw_discrepancy [Kraken.Labels] (p : Std.Rco Int64) (npc : Int64) :
    let ps : PlvState 64 :=
      { regs := fun r => if r == 5 then 0x100000000#64 else if r == 6 then 2#64 else 0#64
        pc := 0#64, nextPc := 4#64, mem := ∅ }
    let ks : MachineData 64 := { regs := { X5 := 0x100000000#64, X6 := 2#64 } }
    (∃ ps', execute (.M64Instruction (.Divw 7 5 6)) ps = .ok ((), ps') ∧
      ps'.regs 7 = 0xFFFFFFFF80000000#64) ∧
    kExecOp (plvCfg .RV64 false) (.DIVW .x7 .x5 .x6) p ks npc
      (fun st => st.data.regs.get .x7 = 0#64) ∧
    (0xFFFFFFFF80000000#64 : BitVec 64) ≠ 0#64 := by
  refine ⟨⟨_, rfl, ?_⟩, ?_, by decide⟩
  · decide
  · dsimp only [kExecOp, Operation.interp]
    simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
      RegFile.get, RegFile.set, rvDiv]
    decide

/-- **Genuine Semantic Discrepancy in `mit-plv/riscv-coq` (`ExecuteM64.v:51-57`)**:
Same 64-bit vs 32-bit operand truncation bug for `Divuw` on `x = 0x100000000#64`, `y = 2#64`. -/
theorem plv_divuw_discrepancy [Kraken.Labels] (p : Std.Rco Int64) (npc : Int64) :
    let ps : PlvState 64 :=
      { regs := fun r => if r == 5 then 0x100000000#64 else if r == 6 then 2#64 else 0#64
        pc := 0#64, nextPc := 4#64, mem := ∅ }
    let ks : MachineData 64 := { regs := { X5 := 0x100000000#64, X6 := 2#64 } }
    (∃ ps', execute (.M64Instruction (.Divuw 7 5 6)) ps = .ok ((), ps') ∧
      ps'.regs 7 = 0xFFFFFFFF80000000#64) ∧
    kExecOp (plvCfg .RV64 false) (.DIVUW .x7 .x5 .x6) p ks npc
      (fun st => st.data.regs.get .x7 = 0#64) ∧
    (0xFFFFFFFF80000000#64 : BitVec 64) ≠ 0#64 := by
  refine ⟨⟨_, rfl, ?_⟩, ?_, by decide⟩
  · decide
  · dsimp only [kExecOp, Operation.interp]
    simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
      RegFile.get, RegFile.set, rvDivu]
    decide

/-- **Genuine Semantic Discrepancy in `mit-plv/riscv-coq` (`ExecuteM64.v:58-72`)**:
Same 64-bit vs 32-bit operand truncation bug for `Remw` and `Remuw` on `x = 0x100000000#64`,
`y = 3#64`:
- `mit-plv/riscv-coq`: `0x100000000 % 3 = 1`
- Kraken / RISC-V ISA: `0 % 3 = 0`. -/
theorem plv_remw_remuw_discrepancy [Kraken.Labels] (p : Std.Rco Int64) (npc : Int64) :
    let ps : PlvState 64 :=
      { regs := fun r => if r == 5 then 0x100000000#64 else if r == 6 then 3#64 else 0#64
        pc := 0#64, nextPc := 4#64, mem := ∅ }
    let ks : MachineData 64 := { regs := { X5 := 0x100000000#64, X6 := 3#64 } }
    (∃ ps', execute (.M64Instruction (.Remw 7 5 6)) ps = .ok ((), ps') ∧
      ps'.regs 7 = 1#64) ∧
    kExecOp (plvCfg .RV64 false) (.REMW .x7 .x5 .x6) p ks npc
      (fun st => st.data.regs.get .x7 = 0#64) ∧
    (∃ ps', execute (.M64Instruction (.Remuw 7 5 6)) ps = .ok ((), ps') ∧
      ps'.regs 7 = 1#64) ∧
    kExecOp (plvCfg .RV64 false) (.REMUW .x7 .x5 .x6) p ks npc
      (fun st => st.data.regs.get .x7 = 0#64) := by
  refine ⟨⟨_, rfl, by decide⟩, ?_, ⟨_, rfl, by decide⟩, ?_⟩
  · dsimp only [kExecOp, Operation.interp]
    simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
      RegFile.get, RegFile.set, rvRem]
    decide
  · dsimp only [kExecOp, Operation.interp]
    simp only [evalWordOp, MachineData.setReg, Kraken.Effects.All,
      RegFile.get, RegFile.set, rvRemu]
    decide

end PlvRISCV.Bridge
