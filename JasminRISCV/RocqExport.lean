module

public import JasminRISCV.ArchSem
public import JasminRISCV.WordEquiv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `JasminRISCV` Rocq Back-Translation Export Surface (`lean4export` → `rocq-lean-import`)

Defines a `PSigma`-free pure `Nat`/`Bool` computational mirror of Jasmin RISC-V's instruction
semantics, condition evaluation, and immediate checking (`JasminRISCV.RocqExport`), and proves
in Lean 4 that every exported function is extensionally equal to the corresponding `BitVec`-based
definition in `JasminRISCV.{Decl,Word,InstrDecl,ArchSem}`.

The `RocqExport` functions are exported via `lean4export` and imported into Rocq via
`rocq-lean-import` (`JasminRISCV/rocq/Equiv.v`), where they are proved equivalent to upstream
Jasmin RISC-V (`riscv_decl.v`, `riscv_instr_decl.v`, `riscv.v`).
-/

@[expose] public section

namespace JasminRISCV.RocqExport

/-! ## `PSigma`-Free Pure `Nat` Export Definitions -/

def mod32 (x : Nat) : Nat := x % 4294967296

def isNeg32 (x : Nat) : Bool := decide (2147483648 ≤ x % 4294967296)

def abs32 (x : Nat) : Nat :=
  let u := x % 4294967296
  if 2147483648 ≤ u then 4294967296 - u else u

def add32 (a b : Nat) : Nat := (a % 4294967296 + b % 4294967296) % 4294967296

def sub32 (a b : Nat) : Nat :=
  (a % 4294967296 + (4294967296 - b % 4294967296)) % 4294967296

def neg32 (a : Nat) : Nat := (4294967296 - a % 4294967296) % 4294967296

def not32 (a : Nat) : Nat := 4294967295 - a % 4294967296

def slt32Bool (a b : Nat) : Bool :=
  decide ((a % 4294967296 + 2147483648) % 4294967296 <
          (b % 4294967296 + 2147483648) % 4294967296)

def sltu32Bool (a b : Nat) : Bool :=
  decide (a % 4294967296 < b % 4294967296)

def slt32 (a b : Nat) : Nat := if slt32Bool a b then 1 else 0

def sltu32 (a b : Nat) : Nat := if sltu32Bool a b then 1 else 0

def bitwiseAux (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    (if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) then 1 else 0) +
      2 * bitwiseAux f k (a / 2) (b / 2)

def and32 (a b : Nat) : Nat := bitwiseAux Bool.and 32 (a % 4294967296) (b % 4294967296)

def or32 (a b : Nat) : Nat := bitwiseAux Bool.or 32 (a % 4294967296) (b % 4294967296)

def xor32 (a b : Nat) : Nat := bitwiseAux Bool.xor 32 (a % 4294967296) (b % 4294967296)

def sll32 (a b : Nat) : Nat := (Nat.shiftLeft (a % 4294967296) (b % 32)) % 4294967296

def srl32 (a b : Nat) : Nat := Nat.shiftRight (a % 4294967296) (b % 32)

def sra32 (a b : Nat) : Nat :=
  let ua := a % 4294967296
  let sh := b % 32
  let q := Nat.shiftRight ua sh
  if 2147483648 ≤ ua then
    (q + (4294967296 - Nat.shiftLeft 1 (32 - sh))) % 4294967296
  else q

def mul32 (a b : Nat) : Nat := ((a % 4294967296) * (b % 4294967296)) % 4294967296

def mulhu32 (a b : Nat) : Nat := ((a % 4294967296) * (b % 4294967296) / 4294967296) % 4294967296

def mulh32 (a b : Nat) : Nat :=
  let p := abs32 a * abs32 b
  if isNeg32 a == isNeg32 b then (p / 4294967296) % 4294967296
  else neg32 ((p + 4294967295) / 4294967296)

def mulhsu32 (a b : Nat) : Nat :=
  let p := abs32 a * (b % 4294967296)
  if isNeg32 a then neg32 ((p + 4294967295) / 4294967296)
  else (p / 4294967296) % 4294967296

def div32 (a b : Nat) : Nat :=
  let ub := b % 4294967296
  if ub == 0 then 4294967295
  else
    let q := abs32 a / abs32 b
    if isNeg32 a == isNeg32 b then q % 4294967296 else neg32 q

def divu32 (a b : Nat) : Nat :=
  let ub := b % 4294967296
  if ub == 0 then 4294967295 else (a % 4294967296) / ub

def rem32 (a b : Nat) : Nat :=
  let ua := a % 4294967296
  let ub := b % 4294967296
  if ub == 0 then ua
  else
    let r := abs32 a % abs32 b
    if isNeg32 a then neg32 r else r % 4294967296

/-- Mirrors Jasmin's `riscv_remu_semi := wmod` under Rocq 9.x (`a mod 0 = a`). -/
def remu32 (a b : Nat) : Nat :=
  let ua := a % 4294967296
  let ub := b % 4294967296
  if ub == 0 then ua else ua % ub

def extendTo32 (sg : Signedness) (ws : WSize) (v : Nat) : Nat :=
  match ws with
  | .u8 =>
    let u := v % 256
    match sg with
    | .unsigned => u
    | .signed => if 128 ≤ u then u + 4294967040 else u
  | .u16 =>
    let u := v % 65536
    match sg with
    | .unsigned => u
    | .signed => if 32768 ≤ u then u + 4294901760 else u
  | .u32 => v % 4294967296
  | _ => v % 4294967296

def evalCondKindNat (ck : ConditionKind) (x y : Nat) : Bool :=
  match ck with
  | .eq => decide (x % 4294967296 = y % 4294967296)
  | .ne => decide (x % 4294967296 ≠ y % 4294967296)
  | .lt .signed => slt32Bool x y
  | .lt .unsigned => sltu32Bool x y
  | .ge .signed => !slt32Bool x y
  | .ge .unsigned => !sltu32Bool x y

def checkCAimmNat (chk : RiscvCAimmCond) (w : Nat) : Bool :=
  let u := w % 4294967296
  match chk with
  | .bits12Signed => decide (u ≤ 2047 ∨ 4294965248 ≤ u)
  | .bits5Unsigned => decide (u ≤ 31)
  | .bits2Unsigned => decide (u ≤ 3)

/-- Instruction validity predicate (`id_valid` in `riscv_instr_decl.v`). -/
def isValidOpNat (hasM hasZknd hasZkne : Bool) (op : RiscvOp) : Bool :=
  match op with
  | .ADD | .ADDI | .SUB | .SLT | .SLTI | .SLTU | .SLTIU
  | .AND | .ANDI | .OR | .ORI | .XOR | .XORI
  | .SLL | .SLLI | .SRL | .SRLI | .SRA | .SRAI
  | .MV | .LA | .LI | .NOT | .NEG => true
  | .LOAD sg ws =>
    match sg with
    | .signed =>
      match ws with
      | .u8 | .u16 | .u32 => true
      | .u64 | .u128 | .u256 => false
    | .unsigned =>
      match ws with
      | .u8 | .u16 => true
      | .u32 | .u64 | .u128 | .u256 => false
  | .STORE ws =>
    match ws with
    | .u8 | .u16 | .u32 => true
    | .u64 | .u128 | .u256 => false
  | .MUL | .MULH | .MULHU | .MULHSU | .DIV | .DIVU | .REM | .REMU => hasM
  | .AES32DSI | .AES32DSMI => hasZknd
  | .AES32ESI | .AES32ESMI => hasZkne

/-- Unified 32-bit operation evaluator for all 34 RV32IM + pseudo instructions in `RiscvOp`.
Returns `none` for the 4 Zkn scalar-AES instructions (`AES32*`), which are 3-operand crypto ops
outside the RV32IM core proved equivalent to Kraken. -/
def evalRiscvOpNat (op : RiscvOp) (a b : Nat) : Option Nat :=
  match op with
  | .ADD | .ADDI => some (add32 a b)
  | .SUB => some (sub32 a b)
  | .SLT | .SLTI => some (slt32 a b)
  | .SLTU | .SLTIU => some (sltu32 a b)
  | .AND | .ANDI => some (and32 a b)
  | .OR | .ORI => some (or32 a b)
  | .XOR | .XORI => some (xor32 a b)
  | .SLL | .SLLI => some (sll32 a b)
  | .SRL | .SRLI => some (srl32 a b)
  | .SRA | .SRAI => some (sra32 a b)
  | .MV | .LA | .LI => some (mod32 a)
  | .NOT => some (not32 a)
  | .NEG => some (neg32 a)
  | .LOAD s ws => some (extendTo32 s ws a)
  | .STORE ws => some (extendTo32 .unsigned ws a)
  | .MUL => some (mul32 a b)
  | .MULH => some (mulh32 a b)
  | .MULHU => some (mulhu32 a b)
  | .MULHSU => some (mulhsu32 a b)
  | .DIV => some (div32 a b)
  | .DIVU => some (divu32 a b)
  | .REM => some (rem32 a b)
  | .REMU => some (remu32 a b)
  | .AES32DSI | .AES32DSMI | .AES32ESI | .AES32ESMI => none

/-! ## Lean 4 Equivalence Proofs (`RocqExport` ↔ `JasminRISCV`) -/

private theorem bv32_toInt_eq (x : BitVec 32) :
    x.toInt = if 2147483648 ≤ x.toNat then (x.toNat : Int) - 4294967296 else (x.toNat : Int) := by
  have hlt : x.toNat < 4294967296 := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem bv32_isNeg_iff (x : BitVec 32) :
    isNeg32 x.toNat = decide (x.toInt < 0) := by
  have hlt : x.toNat < 4294967296 := x.isLt
  have hi := bv32_toInt_eq x
  simp only [isNeg32, Nat.mod_eq_of_lt hlt]
  by_cases h : 2147483648 ≤ x.toNat
  · simp [h, show x.toInt < 0 by omega]
  · simp [h, show ¬ (x.toInt < 0) by omega]

private theorem bv32_abs32_eq (x : BitVec 32) :
    abs32 x.toNat = x.toInt.natAbs := by
  have hlt : x.toNat < 4294967296 := x.isLt
  have hi := bv32_toInt_eq x
  simp only [abs32, Nat.mod_eq_of_lt hlt]
  split <;> omega

theorem add32_eq (a b : BitVec 32) :
    add32 a.toNat b.toNat = (riscvAddSemi a b).toNat := by
  simp [add32, riscvAddSemi, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem sub32_eq (a b : BitVec 32) :
    sub32 a.toNat b.toNat = (riscvSubSemi a b).toNat := by
  simp only [sub32, riscvSubSemi, BitVec.toNat_sub, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt]
  have ha := a.isLt; have hb := b.isLt; omega

theorem neg32_eq (a : BitVec 32) :
    neg32 a.toNat = (-a).toNat := by
  simp only [neg32, BitVec.toNat_neg, Nat.mod_eq_of_lt a.isLt]

theorem not32_eq (a : BitVec 32) :
    not32 a.toNat = (Word.wnot a).toNat := by
  have h1 : Word.wnot a = ~~~a := by
    unfold Word.wnot
    exact BitVec.xor_allOnes
  rw [h1, BitVec.toNat_not]
  simp only [not32, Nat.mod_eq_of_lt a.isLt]
  rfl

theorem slt32Bool_eq (a b : BitVec 32) :
    slt32Bool a.toNat b.toNat = Word.wlt .signed a b := by
  have ha := bv32_toInt_eq a
  have hb := bv32_toInt_eq b
  have hltA := a.isLt; have hltB := b.isLt
  unfold slt32Bool Word.wlt Word.wsigned
  rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
  by_cases h : a.toInt < b.toInt
  · have h' : (a.toNat + 2147483648) % 4294967296 < (b.toNat + 2147483648) % 4294967296 := by
      split at ha <;> split at hb <;> omega
    simp [h, h']
  · have h' : ¬ ((a.toNat + 2147483648) % 4294967296 < (b.toNat + 2147483648) % 4294967296) := by
      split at ha <;> split at hb <;> omega
    simp [h, h']

theorem sltu32Bool_eq (a b : BitVec 32) :
    sltu32Bool a.toNat b.toNat = Word.wlt .unsigned a b := by
  unfold sltu32Bool Word.wlt Word.wunsigned
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  by_cases h : a.toNat < b.toNat
  · simp [h, show (a.toNat : Int) < (b.toNat : Int) by omega]
  · simp [h, show ¬ ((a.toNat : Int) < (b.toNat : Int)) by omega]

theorem slt32_eq (a b : BitVec 32) :
    slt32 a.toNat b.toNat = (riscvSltSemi a b).toNat := by
  simp only [slt32, riscvSltSemi, slt32Bool_eq]
  cases Word.wlt .signed a b <;> rfl

theorem sltu32_eq (a b : BitVec 32) :
    sltu32 a.toNat b.toNat = (riscvSltuSemi a b).toNat := by
  simp only [sltu32, riscvSltuSemi, sltu32Bool_eq]
  cases Word.wlt .unsigned a b <;> rfl

private theorem bitwiseAux_testBit (f : Bool → Bool → Bool) (k a b i : Nat) :
    (bitwiseAux f k a b).testBit i =
      if i < k then f (a.testBit i) (b.testBit i) else false := by
  induction k generalizing a b i with
  | zero => simp [bitwiseAux]
  | succ k ih =>
    simp only [bitwiseAux]
    cases i with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      cases f (decide (a % 2 = 1)) (decide (b % 2 = 1)) <;> simp <;> omega
    | succ i =>
      have hdiv : ((if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) then 1 else 0) +
          2 * bitwiseAux f k (a / 2) (b / 2)) / 2 = bitwiseAux f k (a / 2) (b / 2) := by
        cases f (decide (a % 2 = 1)) (decide (b % 2 = 1)) <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv, ih, Nat.testBit_succ, Nat.testBit_succ]
      by_cases h : i < k <;> simp [h, show (i + 1 < k + 1) ↔ i < k by omega]

theorem and32_eq (a b : BitVec 32) :
    and32 a.toNat b.toNat = (riscvAndSemi a b).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [and32, riscvAndSemi, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
    bitwiseAux_testBit, BitVec.toNat_and, Nat.testBit_and]
  by_cases hi : i < 32
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha]

theorem or32_eq (a b : BitVec 32) :
    or32 a.toNat b.toNat = (riscvOrSemi a b).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [or32, riscvOrSemi, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
    bitwiseAux_testBit, BitVec.toNat_or, Nat.testBit_or]
  by_cases hi : i < 32
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha, hb]

theorem xor32_eq (a b : BitVec 32) :
    xor32 a.toNat b.toNat = (riscvXorSemi a b).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [xor32, riscvXorSemi, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
    bitwiseAux_testBit, BitVec.toNat_xor, Nat.testBit_xor]
  by_cases hi : i < 32
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha, hb]

private theorem shamt_mask32 (b : BitVec 8) :
    Word.wunsigned (b &&& Word.wrepr .u8 31) = ((b.toNat % 32 : Nat) : Int) := by
  have h : (b &&& Word.wrepr .u8 31).toNat = b.toNat % 32 := by
    have h31 : (Word.wrepr .u8 31).toNat = 31 := by decide
    simp only [BitVec.toNat_and, h31]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  unfold Word.wunsigned
  rw [h]

theorem sll32_eq (a : BitVec 32) (b : BitVec 8) :
    sll32 a.toNat b.toNat = (riscvSllSemi a b).toNat := by
  have hsh : b.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have h1 : riscvSllSemi a b = a <<< (b.toNat % 32) := by
    unfold riscvSllSemi
    rw [shamt_mask32]
    exact JasminRISCV.Equiv.wshl_eq_shiftLeft a hsh
  rw [h1]
  simp [sll32, Nat.mod_eq_of_lt a.isLt]

theorem srl32_eq (a : BitVec 32) (b : BitVec 8) :
    srl32 a.toNat b.toNat = (riscvSrlSemi a b).toNat := by
  have hsh : b.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have h1 : riscvSrlSemi a b = a.ushiftRight (b.toNat % 32) := by
    unfold riscvSrlSemi
    rw [shamt_mask32]
    exact JasminRISCV.Equiv.wshr_eq_ushiftRight a hsh
  rw [h1]
  simp [srl32, Nat.mod_eq_of_lt a.isLt]

theorem sra32_eq (a : BitVec 32) (b : BitVec 8) :
    sra32 a.toNat b.toNat = (riscvSraSemi a b).toNat := by
  have hsh : b.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have h1 : riscvSraSemi a b = a.sshiftRight (b.toNat % 32) := by
    unfold riscvSraSemi
    rw [shamt_mask32]
    exact JasminRISCV.Equiv.wsar_eq_sshiftRight a hsh
  rw [h1]
  have htoInt : (a.sshiftRight (b.toNat % 32)).toInt =
      Int.fdiv a.toInt (2 ^ (b.toNat % 32) : Nat) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    exact (Int.fdiv_eq_ediv_of_nonneg a.toInt (Int.natCast_nonneg _)).symm
  have ha_int := bv32_toInt_eq a
  have hshl_eq : Nat.shiftLeft 1 (32 - b.toNat % 32) = 2 ^ (32 - b.toNat % 32) := by
    rw [show Nat.shiftLeft 1 (32 - b.toNat % 32) = 1 <<< (32 - b.toNat % 32) from rfl,
      Nat.shiftLeft_eq, Nat.one_mul]
  have hshr_eq : Nat.shiftRight a.toNat (b.toNat % 32) = a.toNat / 2 ^ (b.toNat % 32) := by
    rw [show Nat.shiftRight a.toNat (b.toNat % 32) = a.toNat >>> (b.toNat % 32) from rfl,
      Nat.shiftRight_eq_div_pow]
  have hpow_mul : 2 ^ (32 - b.toNat % 32) * 2 ^ (b.toNat % 32) = 4294967296 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hpow_pos : (0 : Int) < (2 ^ (b.toNat % 32) : Nat) := by
    exact_mod_cast Nat.two_pow_pos (b.toNat % 32)
  have hbv_nat : (a.sshiftRight (b.toNat % 32)).toNat =
      ((a.sshiftRight (b.toNat % 32)).toInt % (4294967296 : Int)).toNat := by
    have := bv32_toInt_eq (a.sshiftRight (b.toNat % 32))
    have hlt := (a.sshiftRight (b.toNat % 32)).isLt
    split at this <;> omega
  rw [hbv_nat, htoInt]
  simp only [sra32, Nat.mod_eq_of_lt a.isLt, hshl_eq, hshr_eq]
  by_cases hneg : 2147483648 ≤ a.toNat
  · have ha_neg : a.toInt = (a.toNat : Int) - 4294967296 := by
      rw [ha_int, ite_eq_left_iff.mpr (fun h => absurd hneg h)]
    simp only [hneg, ↓reduceIte]
    rw [ha_neg]
    have hmulI : ((2 ^ (32 - b.toNat % 32) : Nat) : Int) * (2 ^ (b.toNat % 32) : Nat) =
        4294967296 := by rw [← Int.natCast_mul, hpow_mul]; rfl
    have hsub : ((a.toNat : Int) - 4294967296) =
        (a.toNat : Int) +
          (-(2 ^ (32 - b.toNat % 32) : Nat) : Int) * (2 ^ (b.toNat % 32) : Nat) := by
      rw [Int.neg_mul, hmulI]; omega
    have hdiv_nz : ((2 ^ (b.toNat % 32) : Nat) : Int) ≠ 0 := by omega
    rw [hsub, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),
      Int.add_mul_ediv_right _ _ hdiv_nz, ← Int.natCast_ediv]
    have hq_le : a.toNat / 2 ^ (b.toNat % 32) < 2 ^ (32 - b.toNat % 32) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hpow_mul]; exact a.isLt)
    have hpow_le : 2 ^ (32 - b.toNat % 32) ≤ 4294967296 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 - b.toNat % 32 ≤ 32))
        (by decide)
    have hmod_eq : ((a.toNat / 2 ^ (b.toNat % 32) : Nat) : Int) + -(2 ^ (32 - b.toNat % 32) : Nat) =
        (((a.toNat / 2 ^ (b.toNat % 32) + (4294967296 - 2 ^ (32 - b.toNat % 32)) : Nat) : Int)) -
          4294967296 := by omega
    rw [hmod_eq]
    omega
  · have ha_pos : a.toInt = (a.toNat : Int) := by
      rw [ha_int, ite_eq_right_iff.mpr (fun h => absurd h hneg)]
    simp only [hneg, ↓reduceIte]
    rw [ha_pos, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
    have hq_lt : a.toNat / 2 ^ (b.toNat % 32) < 4294967296 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt
    omega

theorem mul32_eq (a b : BitVec 32) :
    mul32 a.toNat b.toNat = (riscvMulSemi a b).toNat := by
  simp [mul32, riscvMulSemi, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem mulhu32_eq (a b : BitVec 32) :
    mulhu32 a.toNat b.toNat = (riscvMulhuSemi a b).toNat := by
  rw [JasminRISCV.Equiv.riscvMulhuSemi_eq]
  simp only [mulhu32, Kraken.RISCV.rvMulhu, BitVec.extractLsb', BitVec.toNat_setWidth,
    BitVec.toNat_mul, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  have ha : a.toNat < 2 ^ 64 := by have := a.isLt; omega
  have hb : b.toNat < 2 ^ 64 := by have := b.isLt; omega
  have hp : a.toNat * b.toNat < 2 ^ 64 := by
    have h1 := a.isLt; have h2 := b.isLt
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt h1 h2) (by decide)
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp,
    Nat.shiftRight_eq_div_pow]
  rfl

private theorem neg_fdiv_mod32 (p : Nat) :
    neg32 ((p + 4294967295) / 4294967296) =
      (BitVec.ofInt 32 (Int.fdiv (-(p : Int)) 4294967296)).toNat := by
  have hfdiv : Int.fdiv (-(p : Int)) 4294967296 =
      -((((p + 4294967295) / 4294967296 : Nat) : Int)) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    omega
  rw [BitVec.toNat_ofInt, hfdiv]
  simp only [neg32]
  omega

theorem mulh32_eq (a b : BitVec 32) :
    mulh32 a.toNat b.toNat = (riscvMulhSemi a b).toNat := by
  simp only [mulh32, riscvMulhSemi, Word.wmulhs, Word.highBits, Word.wrepr, Word.wsigned,
    WSize.bits, bv32_abs32_eq, bv32_isNeg_iff]
  have hmul_abs : a.toInt.natAbs * b.toInt.natAbs = (a.toInt * b.toInt).natAbs :=
    (Int.natAbs_mul a.toInt b.toInt).symm
  by_cases hsame : (decide (a.toInt < 0) == decide (b.toInt < 0)) = true
  · simp only [hsame, ↓reduceIte]
    have hnn : 0 ≤ a.toInt * b.toInt := by
      simp only [beq_iff_eq, decide_eq_decide] at hsame
      by_cases ha : a.toInt < 0
      · have hb : b.toInt < 0 := hsame.mp ha
        exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · have hb : ¬ (b.toInt < 0) := fun h => ha (hsame.mpr h)
        exact Int.mul_nonneg (by omega) (by omega)
    have hp : (a.toInt * b.toInt) = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
      rw [hmul_abs, Int.natAbs_of_nonneg hnn]
    rw [hp, BitVec.toNat_ofInt]
    have hfdiv : Int.fdiv ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) (2 ^ 32) =
        (((a.toInt.natAbs * b.toInt.natAbs) / 4294967296 : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
    rw [hfdiv]
    change _ = (((((a.toInt.natAbs * b.toInt.natAbs) / 4294967296 : Nat) : Int) %
      (4294967296 : Nat)).toNat)
    rw [← Int.natCast_emod]; rfl
  · simp only [Bool.eq_false_iff.mpr hsame, Bool.false_eq_true, ↓reduceIte]
    have hnp : a.toInt * b.toInt ≤ 0 := by
      simp only [beq_iff_eq, decide_eq_decide] at hsame
      by_cases ha : a.toInt < 0
      · have hb : ¬ (b.toInt < 0) := fun h => hsame ⟨fun _ => h, fun _ => ha⟩
        exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      · by_cases hb : b.toInt < 0
        · exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        · exact absurd ⟨fun h => absurd h ha, fun h => absurd h hb⟩ hsame
    have hp : (a.toInt * b.toInt) = -((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
      rw [hmul_abs]; omega
    rw [hp]
    exact neg_fdiv_mod32 _

theorem mulhsu32_eq (a b : BitVec 32) :
    mulhsu32 a.toNat b.toNat = (riscvMulhsuSemi a b).toNat := by
  simp only [mulhsu32, riscvMulhsuSemi, Word.wmulhsu, Word.highBits, Word.wrepr, Word.wsigned,
    Word.wunsigned, WSize.bits, bv32_abs32_eq, bv32_isNeg_iff, Nat.mod_eq_of_lt b.isLt]
  let k := a.toInt.natAbs
  by_cases ha : a.toInt < 0
  · simp only [ha, decide_true, ↓reduceIte]
    have hp : a.toInt * (b.toNat : Int) = -((k * b.toNat : Nat) : Int) := by
      have h1 : a.toInt = -(k : Int) := by omega
      rw [h1, Int.neg_mul, Int.natCast_mul]
    rw [hp]
    exact neg_fdiv_mod32 _
  · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hp : a.toInt * (b.toNat : Int) = ((k * b.toNat : Nat) : Int) := by
      have h1 : a.toInt = (k : Int) := by omega
      rw [h1, Int.natCast_mul]
    rw [hp, BitVec.toNat_ofInt]
    have hfdiv : Int.fdiv ((k * b.toNat : Nat) : Int) (2 ^ 32) =
        (((k * b.toNat) / 4294967296 : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega
    rw [hfdiv]
    change _ = (((((k * b.toNat) / 4294967296 : Nat) : Int) %
      (4294967296 : Nat)).toNat)
    rw [← Int.natCast_emod]; rfl

theorem div32_eq (a b : BitVec 32) :
    div32 a.toNat b.toNat = (riscvDivSemi a b).toNat := by
  simp only [div32, riscvDivSemi, Nat.mod_eq_of_lt b.isLt]
  by_cases hb0 : b = 0#32
  · subst hb0; simp
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    have hbi : b.toInt ≠ 0 := by intro h; apply hb0; exact BitVec.eq_of_toInt_eq (by simpa using h)
    simp only [hbnz, hbb, Bool.false_eq_true, ↓reduceIte, Word.wdivi, Word.wrepr, Word.wsigned,
      Word.zQuot, hbi, bv32_abs32_eq, bv32_isNeg_iff, BitVec.toNat_ofInt]
    have htdiv_abs : (Int.tdiv a.toInt b.toInt).natAbs = a.toInt.natAbs / b.toInt.natAbs :=
      Int.natAbs_tdiv a.toInt b.toInt
    by_cases hsame : (decide (a.toInt < 0) == decide (b.toInt < 0)) = true
    · simp only [hsame, ↓reduceIte]
      have hnn : 0 ≤ Int.tdiv a.toInt b.toInt := by
        simp only [beq_iff_eq, decide_eq_decide] at hsame
        by_cases ha : a.toInt < 0
        · have hb : b.toInt < 0 := hsame.mp ha
          have h1 : a.toInt = -(a.toInt.natAbs : Int) := by omega
          have h2 : b.toInt = -(b.toInt.natAbs : Int) := by omega
          rw [h1, h2, Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]
          exact Int.tdiv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        · have hb : ¬ (b.toInt < 0) := fun h => ha (hsame.mpr h)
          exact Int.tdiv_nonneg (by omega) (by omega)
      have hq : Int.tdiv a.toInt b.toInt = ((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) := by
        rw [← htdiv_abs, Int.natAbs_of_nonneg hnn]
      rw [hq]
      change _ = (((((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) % (4294967296 : Nat)).toNat))
      rw [← Int.natCast_emod]; rfl
    · simp only [Bool.eq_false_iff.mpr hsame, Bool.false_eq_true, ↓reduceIte]
      have hnp : Int.tdiv a.toInt b.toInt ≤ 0 := by
        simp only [beq_iff_eq, decide_eq_decide] at hsame
        by_cases ha : a.toInt < 0
        · have hb : ¬ (b.toInt < 0) := fun h => hsame ⟨fun _ => h, fun _ => ha⟩
          have h1 : a.toInt = -(a.toInt.natAbs : Int) := by omega
          rw [h1, Int.neg_tdiv]
          have := Int.tdiv_nonneg (Int.natCast_nonneg a.toInt.natAbs) (show 0 ≤ b.toInt by omega)
          omega
        · by_cases hb : b.toInt < 0
          · have h2 : b.toInt = -(b.toInt.natAbs : Int) := by omega
            rw [h2, Int.tdiv_neg]
            have := Int.tdiv_nonneg (show 0 ≤ a.toInt by omega) (Int.natCast_nonneg b.toInt.natAbs)
            omega
          · exact absurd ⟨fun h => absurd h ha, fun h => absurd h hb⟩ hsame
      have hq : Int.tdiv a.toInt b.toInt = -((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) := by
        rw [← htdiv_abs]; omega
      rw [hq]; simp only [neg32]; omega

theorem divu32_eq (a b : BitVec 32) :
    divu32 a.toNat b.toNat = (riscvDivuSemi a b).toNat := by
  rw [JasminRISCV.Equiv.riscvDivuSemi_eq]
  simp only [divu32, Kraken.RISCV.rvDivu, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  by_cases hb0 : b = 0#32
  · subst hb0; simp
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    simp [hbnz, hbb]

theorem rem32_eq (a b : BitVec 32) :
    rem32 a.toNat b.toNat = (riscvRemSemi a b).toNat := by
  simp only [rem32, riscvRemSemi, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  by_cases hb0 : b = 0#32
  · subst hb0
    simp [Word.wmodi, Word.wrepr, Word.wsigned, Word.zRem]
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbi : b.toInt ≠ 0 := by intro h; apply hb0; exact BitVec.eq_of_toInt_eq (by simpa using h)
    simp only [hbnz, Bool.false_eq_true, ↓reduceIte, Word.wmodi, Word.wrepr, Word.wsigned,
      Word.zRem, hbi, bv32_abs32_eq, bv32_isNeg_iff, BitVec.toNat_ofInt]
    have htmod_abs : (Int.tmod a.toInt b.toInt).natAbs = a.toInt.natAbs % b.toInt.natAbs :=
      Int.natAbs_tmod a.toInt b.toInt
    by_cases ha : a.toInt < 0
    · simp only [ha, decide_true, ↓reduceIte]
      have hnp : Int.tmod a.toInt b.toInt ≤ 0 := by
        have h1 : a.toInt = -(a.toInt.natAbs : Int) := by omega
        rw [h1, Int.neg_tmod]
        have := Int.tmod_nonneg b.toInt (Int.natCast_nonneg a.toInt.natAbs)
        omega
      have hr : Int.tmod a.toInt b.toInt = -((a.toInt.natAbs % b.toInt.natAbs : Nat) : Int) := by
        rw [← htmod_abs]; omega
      rw [hr]; simp only [neg32]; omega
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnn : 0 ≤ Int.tmod a.toInt b.toInt :=
        Int.tmod_nonneg b.toInt (by omega)
      have hr : Int.tmod a.toInt b.toInt = ((a.toInt.natAbs % b.toInt.natAbs : Nat) : Int) := by
        rw [← htmod_abs, Int.natAbs_of_nonneg hnn]
      rw [hr]
      change _ = ((((a.toInt.natAbs % b.toInt.natAbs : Nat) : Int) % (4294967296 : Nat)).toNat)
      rw [← Int.natCast_emod]; rfl

theorem remu32_eq (a b : BitVec 32) :
    remu32 a.toNat b.toNat = (riscvRemuSemi a b).toNat := by
  rw [JasminRISCV.Equiv.riscvRemuSemi_eq]
  simp only [remu32, Kraken.RISCV.rvRemu, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  by_cases hb0 : b = 0#32
  · subst hb0; simp
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#32) = false := beq_eq_false_iff_ne.mpr hb0
    simp [hbnz, hbb]

theorem evalCondKindNat_eq (ck : ConditionKind) (x y : BitVec 32) :
    evalCondKindNat ck x.toNat y.toNat = semCondKind ck x y := by
  cases ck with
  | eq =>
    simp only [evalCondKindNat, semCondKind, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
    by_cases h : x = y
    · subst h; simp
    · have hne : x.toNat ≠ y.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp [hne, beq_eq_false_iff_ne.mpr h]
  | ne =>
    simp only [evalCondKindNat, semCondKind, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
    by_cases h : x = y
    · subst h; simp
    · have hne : x.toNat ≠ y.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp [hne, bne_iff_ne.mpr h]
  | lt sg =>
    cases sg
    · exact slt32Bool_eq x y
    · exact sltu32Bool_eq x y
  | ge sg =>
    cases sg
    · simp only [evalCondKindNat, semCondKind, slt32Bool_eq]
      unfold Word.wlt Word.wle Word.wsigned
      by_cases h : x.toInt < y.toInt
      · simp [h, show ¬ (y.toInt ≤ x.toInt) by omega]
      · simp [h, show y.toInt ≤ x.toInt by omega]
    · simp only [evalCondKindNat, semCondKind, sltu32Bool_eq]
      unfold Word.wlt Word.wle Word.wunsigned
      by_cases h : (x.toNat : Int) < (y.toNat : Int)
      · simp [h, show ¬ ((y.toNat : Int) ≤ (x.toNat : Int)) by omega]
      · simp [h, show (y.toNat : Int) ≤ (x.toNat : Int) by omega]

theorem checkCAimmNat_eq (chk : RiscvCAimmCond) (w : BitVec 32) :
    checkCAimmNat chk w.toNat = riscvCheckCAimm chk .u32 w := by
  have hi := bv32_toInt_eq w
  have hlt := w.isLt
  cases chk with
  | bits12Signed =>
    simp only [checkCAimmNat, riscvCheckCAimm, Nat.mod_eq_of_lt hlt, decide_eq_decide]
    omega
  | bits5Unsigned =>
    simp only [checkCAimmNat, riscvCheckCAimm, Nat.mod_eq_of_lt hlt]
  | bits2Unsigned =>
    simp only [checkCAimmNat, riscvCheckCAimm, Nat.mod_eq_of_lt hlt]

theorem extendTo32_u8_eq (sg : Signedness) (v : BitVec 8) :
    extendTo32 sg .u8 v.toNat = (riscvExtendSemi sg .u32 .u8 v).toNat := by
  have hlt := v.isLt
  cases sg with
  | unsigned =>
    simp only [extendTo32, riscvExtendSemi, JasminRISCV.Equiv.zeroExtend_u32_of_u8,
      BitVec.toNat_setWidth, WSize.bits, Nat.mod_eq_of_lt hlt]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  | signed =>
    simp only [extendTo32, riscvExtendSemi, JasminRISCV.Equiv.signExtend_u32_of_u8,
      Nat.mod_eq_of_lt hlt, BitVec.toNat_signExtend, WSize.bits, BitVec.toNat_setWidth]
    have hmsb : v.msb = decide (128 ≤ v.toNat) := BitVec.msb_eq_decide v
    rw [hmsb]
    have hlt32 : v.toNat < 4294967296 := by omega
    by_cases h : 128 ≤ v.toNat <;> simp [h, Nat.mod_eq_of_lt hlt32]

theorem extendTo32_u16_eq (sg : Signedness) (v : BitVec 16) :
    extendTo32 sg .u16 v.toNat = (riscvExtendSemi sg .u32 .u16 v).toNat := by
  have hlt := v.isLt
  cases sg with
  | unsigned =>
    simp only [extendTo32, riscvExtendSemi, JasminRISCV.Equiv.zeroExtend_u32_of_u16,
      BitVec.toNat_setWidth, WSize.bits, Nat.mod_eq_of_lt hlt]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  | signed =>
    simp only [extendTo32, riscvExtendSemi, JasminRISCV.Equiv.signExtend_u32_of_u16,
      Nat.mod_eq_of_lt hlt, BitVec.toNat_signExtend, WSize.bits, BitVec.toNat_setWidth]
    have hmsb : v.msb = decide (32768 ≤ v.toNat) := BitVec.msb_eq_decide v
    rw [hmsb]
    have hlt32 : v.toNat < 4294967296 := by omega
    by_cases h : 32768 ≤ v.toNat <;> simp [h, Nat.mod_eq_of_lt hlt32]

theorem extendTo32_u32_eq (sg : Signedness) (v : BitVec 32) :
    extendTo32 sg .u32 v.toNat = (riscvExtendSemi sg .u32 .u32 v).toNat := by
  cases sg <;> simp [extendTo32, riscvExtendSemi, Nat.mod_eq_of_lt v.isLt]

theorem mod32_eq (a : BitVec 32) : mod32 a.toNat = a.toNat := by
  simp [mod32, Nat.mod_eq_of_lt a.isLt]

theorem sll32_u32_eq (a b : BitVec 32) :
    sll32 a.toNat b.toNat = (riscvSllSemi a (Word.zeroExtend .u8 b)).toNat := by
  have hmod : (Word.zeroExtend .u8 b).toNat % 32 = b.toNat % 32 := by
    rw [JasminRISCV.Equiv.zeroExtend_u8_of_u32]
    simp only [BitVec.toNat_setWidth, WSize.bits]; omega
  rw [← sll32_eq a (Word.zeroExtend .u8 b)]
  simp only [sll32, hmod]

theorem srl32_u32_eq (a b : BitVec 32) :
    srl32 a.toNat b.toNat = (riscvSrlSemi a (Word.zeroExtend .u8 b)).toNat := by
  have hmod : (Word.zeroExtend .u8 b).toNat % 32 = b.toNat % 32 := by
    rw [JasminRISCV.Equiv.zeroExtend_u8_of_u32]
    simp only [BitVec.toNat_setWidth, WSize.bits]; omega
  rw [← srl32_eq a (Word.zeroExtend .u8 b)]
  simp only [srl32, hmod]

theorem sra32_u32_eq (a b : BitVec 32) :
    sra32 a.toNat b.toNat = (riscvSraSemi a (Word.zeroExtend .u8 b)).toNat := by
  have hmod : (Word.zeroExtend .u8 b).toNat % 32 = b.toNat % 32 := by
    rw [JasminRISCV.Equiv.zeroExtend_u8_of_u32]
    simp only [BitVec.toNat_setWidth, WSize.bits]; omega
  rw [← sra32_eq a (Word.zeroExtend .u8 b)]
  simp only [sra32, hmod]

theorem checkCAimmNat_u8_eq (w : BitVec 8) :
    checkCAimmNat .bits2Unsigned w.toNat = riscvCheckCAimm .bits2Unsigned .u8 w := by
  have hlt : w.toNat < 4294967296 := by have := w.isLt; omega
  simp [checkCAimmNat, riscvCheckCAimm, Nat.mod_eq_of_lt hlt]

theorem isValidOpNat_eq (core : Riscv32Core) (op : RiscvOp) :
    isValidOpNat core.hasM core.hasZknd core.hasZkne op = (riscvInstrDesc core op).idValid := by
  cases op with
  | LOAD sg ws => cases sg <;> cases ws <;> rfl
  | STORE ws => cases ws <;> rfl
  | _ => rfl

private theorem zeroExtend_same {ws : WSize} (x : BitVec ws.bits) :
    Word.zeroExtend ws x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Word.zeroExtend, Word.wrepr, Word.wunsigned]

private theorem liftSemi2_u32_eq (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 32)
    (n : Nat) (hn : n = (f a b).toNat) :
    liftSemi2 .u32 .u32 .u32 f [.vword .u32 a, .vword .u32 b] =
      .ok [.vword .u32 (BitVec.ofNat 32 n)] := by
  have hof : BitVec.ofNat 32 (f a b).toNat = f a b := BitVec.eq_of_toNat_eq (by simp)
  rw [hn, hof]
  simp only [liftSemi2, toWord, truncateWord, WSize.cmp, zeroExtend_same, bind, Except.bind]
  rfl

private theorem liftSemi2_shift_eq (f : BitVec 32 → BitVec 8 → BitVec 32) (a b : BitVec 32)
    (n : Nat) (hn : n = (f a (Word.zeroExtend .u8 b)).toNat) :
    liftSemi2 .u32 .u8 .u32 f [.vword .u32 a, .vword .u32 b] =
      .ok [.vword .u32 (BitVec.ofNat 32 n)] := by
  have hof : BitVec.ofNat 32 (f a (Word.zeroExtend .u8 b)).toNat = f a (Word.zeroExtend .u8 b) :=
    BitVec.eq_of_toNat_eq (by simp)
  rw [hn, hof]
  simp only [liftSemi2, toWord, truncateWord, WSize.cmp, zeroExtend_same, bind, Except.bind]
  rfl

private theorem liftSemi1_u32_eq (f : BitVec 32 → BitVec 32) (a : BitVec 32)
    (n : Nat) (hn : n = (f a).toNat) :
    liftSemi1 .u32 .u32 f [.vword .u32 a] = .ok [.vword .u32 (BitVec.ofNat 32 n)] := by
  have hof : BitVec.ofNat 32 (f a).toNat = f a := BitVec.eq_of_toNat_eq (by simp)
  rw [hn, hof]
  simp only [liftSemi1, toWord, truncateWord, WSize.cmp, zeroExtend_same, bind, Except.bind]
  rfl

/-- Unified Lean 4 bridge theorem closing the link between `evalRiscvOpNat` (the exact function
exported to Rocq and proved equivalent to `UpstreamSpec` in `JasminRISCV/rocq/Equiv.v`) and
`JasminRISCV.riscvInstrDesc` (the exact descriptor semantics proved equivalent to `Kraken.RISCV`
in `JasminRISCV/KrakenBridge.lean`) for all 34 RV32IM + pseudo instructions. -/
theorem evalRiscvOpNat_eq_instrDesc (core : Riscv32Core) (op : RiscvOp) (a b : BitVec 32) :
    match evalRiscvOpNat op a.toNat b.toNat with
    | none =>
      op = .AES32DSI ∨ op = .AES32DSMI ∨ op = .AES32ESI ∨ op = .AES32ESMI
    | some n =>
      match op with
      | .MV | .LA | .LI | .NOT | .NEG =>
        (riscvInstrDesc core op).idSemi [.vword .u32 a] = .ok [.vword .u32 (BitVec.ofNat 32 n)]
      | .LOAD _ ws =>
        (riscvInstrDesc core op).idValid = true →
        (riscvInstrDesc core op).idSemi [.vword ws (a.setWidth ws.bits)] =
          .ok [.vword .u32 (BitVec.ofNat 32 n)]
      | .STORE ws =>
        (riscvInstrDesc core op).idValid = true →
        (riscvInstrDesc core op).idSemi [.vword ws (a.setWidth ws.bits)] =
          .ok [.vword ws (BitVec.ofNat ws.bits n)]
      | _ =>
        (riscvInstrDesc core op).idSemi [.vword .u32 a, .vword .u32 b] =
          .ok [.vword .u32 (BitVec.ofNat 32 n)] := by
  cases op with
  | ADD | ADDI => exact liftSemi2_u32_eq riscvAddSemi a b _ (add32_eq a b)
  | SUB => exact liftSemi2_u32_eq riscvSubSemi a b _ (sub32_eq a b)
  | SLT | SLTI => exact liftSemi2_u32_eq riscvSltSemi a b _ (slt32_eq a b)
  | SLTU | SLTIU => exact liftSemi2_u32_eq riscvSltuSemi a b _ (sltu32_eq a b)
  | AND | ANDI => exact liftSemi2_u32_eq riscvAndSemi a b _ (and32_eq a b)
  | OR | ORI => exact liftSemi2_u32_eq riscvOrSemi a b _ (or32_eq a b)
  | XOR | XORI => exact liftSemi2_u32_eq riscvXorSemi a b _ (xor32_eq a b)
  | SLL | SLLI => exact liftSemi2_shift_eq riscvSllSemi a b _ (sll32_u32_eq a b)
  | SRL | SRLI => exact liftSemi2_shift_eq riscvSrlSemi a b _ (srl32_u32_eq a b)
  | SRA | SRAI => exact liftSemi2_shift_eq riscvSraSemi a b _ (sra32_u32_eq a b)
  | MV | LA | LI => exact liftSemi1_u32_eq id a _ (mod32_eq a)
  | NOT => exact liftSemi1_u32_eq Word.wnot a _ (not32_eq a)
  | NEG => exact liftSemi1_u32_eq (fun w => -w) a _ (neg32_eq a)
  | LOAD sg ws =>
    intro hv
    have hof32 : ∀ x : BitVec 32, BitVec.ofNat 32 x.toNat = x := fun x =>
      BitVec.eq_of_toNat_eq (by simp)
    cases ws with
    | u8 =>
      have h1 : extendTo32 sg .u8 a.toNat = extendTo32 sg .u8 (a.setWidth 8).toNat := by
        simp [extendTo32, BitVec.toNat_setWidth]
      simp only [riscvInstrDesc, liftSemi1, toWord, truncateWord, WSize.cmp,
        zeroExtend_same, h1, extendTo32_u8_eq, hof32, bind, Except.bind]; rfl
    | u16 =>
      have h1 : extendTo32 sg .u16 a.toNat = extendTo32 sg .u16 (a.setWidth 16).toNat := by
        simp [extendTo32, BitVec.toNat_setWidth]
      simp only [riscvInstrDesc, liftSemi1, toWord, truncateWord, WSize.cmp,
        zeroExtend_same, h1, extendTo32_u16_eq, hof32, bind, Except.bind]; rfl
    | u32 =>
      simp only [riscvInstrDesc, liftSemi1, toWord, truncateWord, WSize.cmp,
        zeroExtend_same, extendTo32_u32_eq, hof32, bind, Except.bind]; rfl
    | u64 | u128 | u256 => cases sg <;> simp [riscvInstrDesc, WSize.le] at hv
  | STORE ws =>
    intro hv
    cases ws with
    | u8 =>
      simp only [riscvInstrDesc, liftSemi1, toWord, truncateWord, WSize.cmp,
        riscvExtendSemi, zeroExtend_same, extendTo32, WSize.bits, bind, Except.bind]
      change Except.ok [Value.vword .u8 _] = Except.ok [Value.vword .u8 _]
      congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    | u16 =>
      simp only [riscvInstrDesc, liftSemi1, toWord, truncateWord, WSize.cmp,
        riscvExtendSemi, zeroExtend_same, extendTo32, WSize.bits, bind, Except.bind]
      change Except.ok [Value.vword .u16 _] = Except.ok [Value.vword .u16 _]
      congr 3; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    | u32 =>
      simp only [riscvInstrDesc, liftSemi1, toWord, truncateWord, WSize.cmp,
        riscvExtendSemi, zeroExtend_same, extendTo32, WSize.bits, bind, Except.bind]
      change Except.ok [Value.vword .u32 _] = Except.ok [Value.vword .u32 _]
      congr 3; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt a.isLt]
    | u64 | u128 | u256 => simp [riscvInstrDesc, WSize.le] at hv
  | MUL => exact liftSemi2_u32_eq riscvMulSemi a b _ (mul32_eq a b)
  | MULH => exact liftSemi2_u32_eq riscvMulhSemi a b _ (mulh32_eq a b)
  | MULHU => exact liftSemi2_u32_eq riscvMulhuSemi a b _ (mulhu32_eq a b)
  | MULHSU => exact liftSemi2_u32_eq riscvMulhsuSemi a b _ (mulhsu32_eq a b)
  | DIV => exact liftSemi2_u32_eq riscvDivSemi a b _ (div32_eq a b)
  | DIVU => exact liftSemi2_u32_eq riscvDivuSemi a b _ (divu32_eq a b)
  | REM => exact liftSemi2_u32_eq riscvRemSemi a b _ (rem32_eq a b)
  | REMU => exact liftSemi2_u32_eq riscvRemuSemi a b _ (remu32_eq a b)
  | AES32DSI => left; rfl
  | AES32DSMI => right; left; rfl
  | AES32ESI => right; right; left; rfl
  | AES32ESMI => right; right; right; rfl

end JasminRISCV.RocqExport
