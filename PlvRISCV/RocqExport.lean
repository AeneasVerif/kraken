module

public import PlvRISCV.Execute

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `PlvRISCV` Rocq Back-Translation Export Surface (`lean4export` → `rocq-lean-import`)

Defines a `PSigma`-free pure `Nat`/`Bool`/`Option` computational mirror of MIT PLV `riscv-coq`
(`ExecuteI.v`, `ExecuteI64.v`, `ExecuteM.v`, `ExecuteM64.v`, `MkMachineWidth.v`) for **both**
RV32IM (`is64 = false`) and RV64IM (`is64 = true`), and proves in Lean 4 that every exported
operation is extensionally equal to `PlvRISCV.execute` (`PlvRISCV/Execute.lean`).

Crucially, `PlvRISCV.RocqExport` faithfully preserves `ExecuteM64.v`'s exact 64-bit div/rem
semantics for `Divw`, `Divuw`, `Remw`, `Remuw` (running 64-bit division/remainder before `s32`)
so the Rocq back-translation equivalence proof (`PlvRISCV/rocq/Equiv.v`) verifies exact
correspondence with upstream `mit-plv/riscv-coq`.
-/

@[expose] public section

namespace PlvRISCV.RocqExport

/-! ## `PSigma`-Free Pure `Nat` Export Definitions (RV32IM & RV64IM) -/

@[simp, reducible] def maxW (is64 : Bool) : Nat :=
  if is64 then 4294967296 * 4294967296 else 4294967296

@[simp, reducible] def halfW (is64 : Bool) : Nat :=
  if is64 then 2147483648 * 4294967296 else 2147483648

@[simp, reducible] def bitsW (is64 : Bool) : Nat :=
  if is64 then 64 else 32

def modW (is64 : Bool) (x : Nat) : Nat :=
  x % maxW is64

def isNegW (is64 : Bool) (x : Nat) : Bool :=
  decide (halfW is64 ≤ x % maxW is64)

def absW (is64 : Bool) (x : Nat) : Nat :=
  let u := x % maxW is64
  if halfW is64 ≤ u then maxW is64 - u else u

def negW (is64 : Bool) (x : Nat) : Nat :=
  (maxW is64 - x % maxW is64) % maxW is64

def addW (is64 : Bool) (a b : Nat) : Nat :=
  (a % maxW is64 + b % maxW is64) % maxW is64

def subW (is64 : Bool) (a b : Nat) : Nat :=
  (a % maxW is64 + (maxW is64 - b % maxW is64)) % maxW is64

def sltWBool (is64 : Bool) (a b : Nat) : Bool :=
  decide ((a % maxW is64 + halfW is64) % maxW is64 <
          (b % maxW is64 + halfW is64) % maxW is64)

def sltuWBool (is64 : Bool) (a b : Nat) : Bool :=
  decide (a % maxW is64 < b % maxW is64)

def sltW (is64 : Bool) (a b : Nat) : Nat :=
  if sltWBool is64 a b then 1 else 0

def sltuW (is64 : Bool) (a b : Nat) : Nat :=
  if sltuWBool is64 a b then 1 else 0

def bitwiseAux (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    (if f (decide (a % 2 = 1)) (decide (b % 2 = 1)) then 1 else 0) +
      2 * bitwiseAux f k (a / 2) (b / 2)

def andW (is64 : Bool) (a b : Nat) : Nat :=
  bitwiseAux Bool.and (bitsW is64) (a % maxW is64) (b % maxW is64)

def orW (is64 : Bool) (a b : Nat) : Nat :=
  bitwiseAux Bool.or (bitsW is64) (a % maxW is64) (b % maxW is64)

def xorW (is64 : Bool) (a b : Nat) : Nat :=
  bitwiseAux Bool.xor (bitsW is64) (a % maxW is64) (b % maxW is64)

/-- Unmasked shift left (`plvSll` / `Zmod.slu`), for `sh : Nat`. -/
def sllW (is64 : Bool) (a sh : Nat) : Nat :=
  if bitsW is64 ≤ sh then 0
  else (Nat.shiftLeft (a % maxW is64) sh) % maxW is64

/-- Unmasked logical shift right (`plvSrl` / `Zmod.sru`), for `sh : Nat`. -/
def srlW (is64 : Bool) (a sh : Nat) : Nat :=
  if bitsW is64 ≤ sh then 0
  else Nat.shiftRight (a % maxW is64) sh

/-- Unmasked arithmetic shift right (`plvSra` / `Zmod.srs`), for `sh : Nat`. -/
def sraW (is64 : Bool) (a sh : Nat) : Nat :=
  let ua := a % maxW is64
  if bitsW is64 ≤ sh then
    if halfW is64 ≤ ua then maxW is64 - 1 else 0
  else
    let q := Nat.shiftRight ua sh
    if halfW is64 ≤ ua then
      (q + (maxW is64 - Nat.shiftLeft 1 (bitsW is64 - sh))) % maxW is64
    else q

def mulW (is64 : Bool) (a b : Nat) : Nat :=
  ((a % maxW is64) * (b % maxW is64)) % maxW is64

def mulhuW (is64 : Bool) (a b : Nat) : Nat :=
  ((a % maxW is64) * (b % maxW is64) / maxW is64) % maxW is64

def mulhW (is64 : Bool) (a b : Nat) : Nat :=
  let p := absW is64 a * absW is64 b
  if isNegW is64 a == isNegW is64 b then (p / maxW is64) % maxW is64
  else negW is64 ((p + (maxW is64 - 1)) / maxW is64)

def mulhsuW (is64 : Bool) (a b : Nat) : Nat :=
  let p := absW is64 a * (b % maxW is64)
  if isNegW is64 a then negW is64 ((p + (maxW is64 - 1)) / maxW is64)
  else (p / maxW is64) % maxW is64

def divW (is64 : Bool) (a b : Nat) : Nat :=
  let ub := b % maxW is64
  if ub == 0 then maxW is64 - 1
  else
    let q := absW is64 a / absW is64 b
    if isNegW is64 a == isNegW is64 b then q % maxW is64 else negW is64 q

def divuW (is64 : Bool) (a b : Nat) : Nat :=
  let ub := b % maxW is64
  if ub == 0 then maxW is64 - 1 else (a % maxW is64) / ub

def remW (is64 : Bool) (a b : Nat) : Nat :=
  let ua := a % maxW is64
  let ub := b % maxW is64
  if ub == 0 then ua
  else
    let r := absW is64 a % absW is64 b
    if isNegW is64 a then negW is64 r else r % maxW is64

def remuW (is64 : Bool) (a b : Nat) : Nat :=
  let ua := a % maxW is64
  let ub := b % maxW is64
  if ub == 0 then ua else ua % ub

/-- Sign-extend low 32 bits to 64 bits (`s32` in `MkMachineWidth.v` for `w = 64`). -/
def s32Nat (x : Nat) : Nat :=
  let u := x % 4294967296
  if 2147483648 ≤ u then u + 4294967295 * 4294967296 else u

/-- Zero-extend low 32 bits to 64 bits (`u32` in `MkMachineWidth.v` for `w = 64`). -/
def u32Nat (x : Nat) : Nat :=
  x % 4294967296

/-- `Jalr` target address: `(x + imm) &&& lnot 1` (clears bit 0). -/
def jalrTargetW (is64 : Bool) (a b : Nat) : Nat :=
  let s := addW is64 a b
  s - s % 2

/-- Pure ALU / shift / multiply / divide / word-op instruction tag covering all 43
computational instructions in `ExecuteI.v`, `ExecuteI64.v`, `ExecuteM.v`, and `ExecuteM64.v`. -/
inductive PlvAluOp
  -- ExecuteI
  | Lui | Auipc
  | Addi | Slti | Sltiu | Xori | Ori | Andi | Slli | Srli | Srai
  | Add | Sub | Sll | Slt | Sltu | Xor | Srl | Sra | Or | And
  -- ExecuteI64 (RV64I 32-bit word ops)
  | Addiw | Slliw | Srliw | Sraiw | Addw | Subw | Sllw | Srlw | Sraw
  -- ExecuteM
  | Mul | Mulh | Mulhsu | Mulhu | Div | Divu | Rem | Remu
  -- ExecuteM64 (RV64M 32-bit word ops — preserves ExecuteM64.v's exact 64-bit div/rem + s32)
  | Mulw | Divw | Divuw | Remw | Remuw
  deriving DecidableEq, Repr

/-- Pure branch condition tag covering all 6 conditional branches in `ExecuteI.v`. -/
inductive PlvBranchOp
  | Beq | Bne | Blt | Bge | Bltu | Bgeu
  deriving DecidableEq, Repr

/-- Pure load extension tag covering all 7 loads in `ExecuteI.v` and `ExecuteI64.v`. -/
inductive PlvLoadOp
  | Lb | Lh | Lw | Lbu | Lhu | Lwu | Ld
  deriving DecidableEq, Repr

/-- Evaluate any `PlvAluOp` at width `is64` (`false` = RV32, `true` = RV64).
For `Lui`: `a` is the pre-shifted immediate; for `Auipc`: `a` is `pc`, `b` is pre-shifted imm;
for `Slli`/`Srli`/`Srai`/`Slliw`/`Srliw`/`Sraiw`: `b` is the non-negative shift amount;
for all other ops: `a` is `rs1` (or `imm`), `b` is `rs2` (or `imm`). -/
def evalPlvAluNat (is64 : Bool) (op : PlvAluOp) (a b : Nat) : Nat :=
  match op with
  | .Lui => modW is64 a
  | .Auipc => addW is64 b a
  | .Addi => addW is64 a b
  | .Slti => sltW is64 a b
  | .Sltiu => sltuW is64 a b
  | .Xori => xorW is64 a b
  | .Ori => orW is64 a b
  | .Andi => andW is64 a b
  | .Slli => sllW is64 a b
  | .Srli => srlW is64 a b
  | .Srai => sraW is64 a b
  | .Add => addW is64 a b
  | .Sub => subW is64 a b
  | .Sll => sllW is64 a (b % bitsW is64)
  | .Slt => sltW is64 a b
  | .Sltu => sltuW is64 a b
  | .Xor => xorW is64 a b
  | .Srl => srlW is64 a (b % bitsW is64)
  | .Sra => sraW is64 a (b % bitsW is64)
  | .Or => orW is64 a b
  | .And => andW is64 a b
  | .Addiw => s32Nat (addW true a b)
  | .Slliw => s32Nat (sllW true a b)
  | .Srliw => s32Nat (srlW true (u32Nat a) b)
  | .Sraiw => s32Nat (sraW true (s32Nat a) b)
  | .Addw => s32Nat (addW true a b)
  | .Subw => s32Nat (subW true a b)
  | .Sllw => s32Nat (sllW true a (b % 32))
  | .Srlw => s32Nat (srlW true (u32Nat a) (b % 32))
  | .Sraw => s32Nat (sraW true (s32Nat a) (b % 32))
  | .Mul => mulW is64 a b
  | .Mulh => mulhW is64 a b
  | .Mulhsu => mulhsuW is64 a b
  | .Mulhu => mulhuW is64 a b
  | .Div => divW is64 a b
  | .Divu => divuW is64 a b
  | .Rem => remW is64 a b
  | .Remu => remuW is64 a b
  | .Mulw => s32Nat (mulW true a b)
  | .Divw => s32Nat (divW true a b)
  | .Divuw => s32Nat (divuW true a b)
  | .Remw => s32Nat (remW true a b)
  | .Remuw => s32Nat (remuW true a b)

/-- Evaluate any `PlvBranchOp` condition at width `is64`. -/
def evalPlvBranchNat (is64 : Bool) (op : PlvBranchOp) (a b : Nat) : Bool :=
  match op with
  | .Beq => decide (a % maxW is64 = b % maxW is64)
  | .Bne => decide (a % maxW is64 ≠ b % maxW is64)
  | .Blt => sltWBool is64 a b
  | .Bge => !sltWBool is64 a b
  | .Bltu => sltuWBool is64 a b
  | .Bgeu => !sltuWBool is64 a b

/-- Evaluate load value sign/zero extension at width `is64`. -/
def evalPlvLoadExtNat (is64 : Bool) (op : PlvLoadOp) (v : Nat) : Nat :=
  match op with
  | .Lb =>
    let u := v % 256
    if 128 ≤ u then (u + (maxW is64 - 256)) % maxW is64 else u
  | .Lh =>
    let u := v % 65536
    if 32768 ≤ u then (u + (maxW is64 - 65536)) % maxW is64 else u
  | .Lw =>
    let u := v % 4294967296
    if is64 then s32Nat u else u
  | .Lbu => v % 256
  | .Lhu => v % 65536
  | .Lwu => v % 4294967296
  | .Ld => v % (4294967296 * 4294967296)

/-! ## Lean 4 Equivalence Proofs (`PlvRISCV.RocqExport` ↔ `PlvRISCV`) -/

private theorem bvW_toInt_eq (is64 : Bool) (x : BitVec (bitsW is64)) :
    x.toInt = if halfW is64 ≤ x.toNat then (x.toNat : Int) - (maxW is64 : Int)
      else (x.toNat : Int) := by
  cases is64
  · have hlt := x.isLt; rw [BitVec.toInt_eq_toNat_cond]
    simp only [halfW, maxW, bitsW, ↓reduceIte, Bool.false_eq_true] at hlt ⊢
    split <;> omega
  · have hlt := x.isLt; rw [BitVec.toInt_eq_toNat_cond]
    simp only [halfW, maxW, bitsW, ↓reduceIte] at hlt ⊢
    split <;> omega

private theorem bvW_isNeg_iff (is64 : Bool) (x : BitVec (bitsW is64)) :
    isNegW is64 x.toNat = decide (x.toInt < 0) := by
  have hi := bvW_toInt_eq is64 x
  have hlt : x.toNat < maxW is64 := by cases is64 <;> exact x.isLt
  simp only [isNegW, Nat.mod_eq_of_lt hlt]
  by_cases h : halfW is64 ≤ x.toNat
  · have hneg : x.toInt < 0 := by
      cases is64 <;> simp only [halfW, maxW, ↓reduceIte, Bool.false_eq_true] at h hi hlt ⊢ <;> omega
    simp [h, hneg]
  · have hpos : ¬ (x.toInt < 0) := by
      cases is64 <;> simp only [halfW, maxW, ↓reduceIte, Bool.false_eq_true] at h hi hlt ⊢ <;> omega
    simp [h, hpos]

private theorem bvW_absW_eq (is64 : Bool) (x : BitVec (bitsW is64)) :
    absW is64 x.toNat = x.toInt.natAbs := by
  have hi := bvW_toInt_eq is64 x
  have hlt : x.toNat < maxW is64 := by cases is64 <;> exact x.isLt
  simp only [absW, Nat.mod_eq_of_lt hlt]
  split <;> omega

private theorem modW_eq (is64 : Bool) (a : BitVec (bitsW is64)) :
    modW is64 a.toNat = a.toNat := by
  have hlt : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  simp [modW, Nat.mod_eq_of_lt hlt]

theorem addW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    addW is64 a.toNat b.toNat = (a + b).toNat := by
  cases is64 <;> simp [addW]

theorem subW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    subW is64 a.toNat b.toNat = (a - b).toNat := by
  cases is64 <;>
    (have ha := a.isLt; have hb := b.isLt;
     simp only [subW, maxW, bitsW, BitVec.toNat_sub, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢;
     omega)

theorem sltWBool_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    sltWBool is64 a.toNat b.toNat = a.slt b := by
  have ha := bvW_toInt_eq is64 a
  have hb := bvW_toInt_eq is64 b
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  unfold sltWBool
  rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB, BitVec.slt_eq_decide]
  by_cases h : a.toInt < b.toInt
  · have h' : (a.toNat + halfW is64) % maxW is64 < (b.toNat + halfW is64) % maxW is64 := by
      cases is64 <;>
        simp only [halfW, maxW, Bool.false_eq_true, ↓reduceIte] at ha hb hltA hltB ⊢ <;>
        split at ha <;> split at hb <;> omega
    simp [h, h']
  · have h' : ¬ ((a.toNat + halfW is64) % maxW is64 < (b.toNat + halfW is64) % maxW is64) := by
      cases is64 <;>
        simp only [halfW, maxW, Bool.false_eq_true, ↓reduceIte] at ha hb hltA hltB ⊢ <;>
        split at ha <;> split at hb <;> omega
    simp [h, h']

theorem sltuWBool_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    sltuWBool is64 a.toNat b.toNat = a.ult b := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  simp [sltuWBool, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB, BitVec.ult]

theorem sltW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    sltW is64 a.toNat b.toNat =
      (if a.slt b then zToReg (bitsW is64) 1 else 0#(bitsW is64)).toNat := by
  simp only [sltW, sltWBool_eq]
  cases a.slt b <;> cases is64 <;> rfl

theorem sltuW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    sltuW is64 a.toNat b.toNat =
      (if a.ult b then zToReg (bitsW is64) 1 else 0#(bitsW is64)).toNat := by
  simp only [sltuW, sltuWBool_eq]
  cases a.ult b <;> cases is64 <;> rfl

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

theorem andW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    andW is64 a.toNat b.toNat = (a &&& b).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andW, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB,
    bitwiseAux_testBit, BitVec.toNat_and, Nat.testBit_and]
  by_cases hi : i < bitsW is64
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha]

theorem orW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    orW is64 a.toNat b.toNat = (a ||| b).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orW, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB,
    bitwiseAux_testBit, BitVec.toNat_or, Nat.testBit_or]
  by_cases hi : i < bitsW is64
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha, hb]

theorem xorW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    xorW is64 a.toNat b.toNat = (a ^^^ b).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  apply Nat.eq_of_testBit_eq; intro i
  simp only [xorW, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB,
    bitwiseAux_testBit, BitVec.toNat_xor, Nat.testBit_xor]
  by_cases hi : i < bitsW is64
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have ha : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have hb : b.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ha, hb]

theorem sllW_eq (is64 : Bool) (a : BitVec (bitsW is64)) (sh : Nat) :
    sllW is64 a.toNat sh = (plvSll a (sh : Int)).toNat := by
  have hlt : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  simp only [sllW, plvSll, Int.toNat_natCast, Nat.mod_eq_of_lt hlt, BitVec.toNat_shiftLeft]
  by_cases hge : bitsW is64 ≤ sh
  · simp only [hge, ↓reduceIte]
    have hpow : 2 ^ bitsW is64 ∣ 2 ^ sh := Nat.pow_dvd_pow 2 hge
    rcases hpow with ⟨k, hk⟩
    have hshl : a.toNat <<< sh = a.toNat * 2 ^ sh := Nat.shiftLeft_eq a.toNat sh
    rw [hshl, hk, ← Nat.mul_assoc, Nat.mul_comm a.toNat, Nat.mul_assoc, Nat.mul_mod_right]
  · simp only [hge, ↓reduceIte]
    cases is64 <;> rfl

theorem srlW_eq (is64 : Bool) (a : BitVec (bitsW is64)) (sh : Nat) :
    srlW is64 a.toNat sh = (plvSrl a (sh : Int)).toNat := by
  have hlt : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  simp only [srlW, plvSrl, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
  by_cases hge : bitsW is64 ≤ sh
  · simp only [hge, ↓reduceIte]
    have hshr : (a.ushiftRight sh).toNat = a.toNat / 2 ^ sh := by
      simp [BitVec.ushiftRight, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ bitsW is64 ≤ 2 ^ sh := Nat.pow_le_pow_right (by decide) hge
    rw [hshr]
    exact (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le a.isLt hpow)).symm
  · simp [hge, BitVec.toNat_ushiftRight]

theorem sraW_eq (is64 : Bool) (a : BitVec (bitsW is64)) (sh : Nat) :
    sraW is64 a.toNat sh = (plvSra a (sh : Int)).toNat := by
  have hlt : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have ha_int := bvW_toInt_eq is64 a
  have htoInt : (a.sshiftRight sh).toInt = Int.fdiv a.toInt (2 ^ sh : Nat) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    exact (Int.fdiv_eq_ediv_of_nonneg a.toInt (Int.natCast_nonneg _)).symm
  have hbv_nat : (a.sshiftRight sh).toNat =
      ((a.sshiftRight sh).toInt % (maxW is64 : Int)).toNat := by
    have := bvW_toInt_eq is64 (a.sshiftRight sh)
    have hlt' : (a.sshiftRight sh).toNat < maxW is64 := by
      cases is64 <;> exact (a.sshiftRight sh).isLt
    cases is64 <;> simp only [halfW, maxW, Bool.false_eq_true, ↓reduceIte] at this hlt' ⊢ <;>
      split at this <;> omega
  simp only [sraW, plvSra, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]
  rw [hbv_nat, htoInt]
  by_cases hge : bitsW is64 ≤ sh
  · simp only [hge, ↓reduceIte]
    have hpow : maxW is64 ≤ 2 ^ sh := by
      cases is64 <;>
        exact Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    by_cases hneg : halfW is64 ≤ a.toNat
    · have ha_neg : a.toInt = (a.toNat : Int) - (maxW is64 : Int) := by
        rw [ha_int, ite_eq_left_iff.mpr (fun h => absurd hneg h)]
      simp only [hneg, ↓reduceIte]
      rw [ha_neg, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
      have hdiv_m1 : ((a.toNat : Int) - (maxW is64 : Int)) / (2 ^ sh : Nat) = -1 := by
        have hlo : -(2 ^ sh : Nat) ≤ (a.toNat : Int) - (maxW is64 : Int) := by omega
        have hhi : (a.toNat : Int) - (maxW is64 : Int) < 0 := by omega
        have hpos : (0 : Int) < (2 ^ sh : Nat) := by exact_mod_cast Nat.two_pow_pos sh
        have h1 : ((a.toNat : Int) - (maxW is64 : Int)) =
            ((a.toNat : Int) - (maxW is64 : Int) + (2 ^ sh : Nat)) + (-1) * (2 ^ sh : Nat) := by
          omega
        rw [h1, Int.add_mul_ediv_right _ _ (by omega)]
        have h2 : ((a.toNat : Int) - (maxW is64 : Int) + (2 ^ sh : Nat)) / (2 ^ sh : Nat) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) (by omega)
        omega
      rw [hdiv_m1]
      cases is64 <;> decide
    · have ha_pos : a.toInt = (a.toNat : Int) := by
        rw [ha_int, ite_eq_right_iff.mpr (fun h => absurd h hneg)]
      simp only [hneg, ↓reduceIte]
      rw [ha_pos, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
      have h0 : a.toNat / 2 ^ sh = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
      rw [h0]; rfl
  · simp only [hge, ↓reduceIte]
    have hshl_eq : Nat.shiftLeft 1 (bitsW is64 - sh) = 2 ^ (bitsW is64 - sh) := by
      rw [show Nat.shiftLeft 1 (bitsW is64 - sh) = 1 <<< (bitsW is64 - sh) from rfl,
        Nat.shiftLeft_eq, Nat.one_mul]
    have hshr_eq : Nat.shiftRight a.toNat sh = a.toNat / 2 ^ sh := by
      rw [show Nat.shiftRight a.toNat sh = a.toNat >>> sh from rfl, Nat.shiftRight_eq_div_pow]
    have hpow_mul : 2 ^ (bitsW is64 - sh) * 2 ^ sh = maxW is64 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      cases is64 <;> decide
    rw [hshl_eq, hshr_eq]
    by_cases hneg : halfW is64 ≤ a.toNat
    · have ha_neg : a.toInt = (a.toNat : Int) - (maxW is64 : Int) := by
        rw [ha_int, ite_eq_left_iff.mpr (fun h => absurd hneg h)]
      simp only [hneg, ↓reduceIte]
      rw [ha_neg]
      have hmulI : ((2 ^ (bitsW is64 - sh) : Nat) : Int) * (2 ^ sh : Nat) = (maxW is64 : Int) := by
        rw [← Int.natCast_mul, hpow_mul]
      have hsub : ((a.toNat : Int) - (maxW is64 : Int)) =
          (a.toNat : Int) + (-(2 ^ (bitsW is64 - sh) : Nat) : Int) * (2 ^ sh : Nat) := by
        rw [Int.neg_mul, hmulI]; omega
      have hdiv_nz : ((2 ^ sh : Nat) : Int) ≠ 0 := by
        have := Nat.two_pow_pos sh; omega
      rw [hsub, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _),
        Int.add_mul_ediv_right _ _ hdiv_nz, ← Int.natCast_ediv]
      have hq_le : a.toNat / 2 ^ sh < 2 ^ (bitsW is64 - sh) :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hpow_mul]; exact hlt)
      have hpow_le : 2 ^ (bitsW is64 - sh) ≤ maxW is64 := by
        cases is64
        · exact Nat.le_trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 32 sh)) (by decide)
        · exact Nat.le_trans
            (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 64 sh)) (by decide)
      have hmod_eq : ((a.toNat / 2 ^ sh : Nat) : Int) + -(2 ^ (bitsW is64 - sh) : Nat) =
          (((a.toNat / 2 ^ sh + (maxW is64 - 2 ^ (bitsW is64 - sh)) : Nat) : Int)) -
            (maxW is64 : Int) := by
        have : (maxW is64 - 2 ^ (bitsW is64 - sh) : Nat) =
            (maxW is64 : Int) - (2 ^ (bitsW is64 - sh) : Nat) := by omega
        omega
      rw [hmod_eq]
      have hltS : a.toNat / 2 ^ sh + (maxW is64 - 2 ^ (bitsW is64 - sh)) < maxW is64 := by omega
      have hsubM : (((a.toNat / 2 ^ sh + (maxW is64 - 2 ^ (bitsW is64 - sh)) : Nat) : Int) -
          (maxW is64 : Int)) % (maxW is64 : Int) =
          ((a.toNat / 2 ^ sh + (maxW is64 - 2 ^ (bitsW is64 - sh)) : Nat) : Int) := by
        rw [show ((a.toNat / 2 ^ sh + (maxW is64 - 2 ^ (bitsW is64 - sh)) : Nat) : Int) -
            (maxW is64 : Int) =
            ((a.toNat / 2 ^ sh + (maxW is64 - 2 ^ (bitsW is64 - sh)) : Nat) : Int) +
              (-1) * (maxW is64 : Int) by omega,
          Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hltS)]
      rw [hsubM, Int.toNat_natCast, Nat.mod_eq_of_lt hltS]
    · have ha_pos : a.toInt = (a.toNat : Int) := by
        rw [ha_int, ite_eq_right_iff.mpr (fun h => absurd h hneg)]
      simp only [hneg, ↓reduceIte]
      rw [ha_pos, Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
      have hq_lt : a.toNat / 2 ^ sh < maxW is64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hq_lt), Int.toNat_natCast]

theorem mulW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    mulW is64 a.toNat b.toNat = (a * b).toNat := by
  cases is64 <;> simp [mulW]

private theorem neg_ediv_eq (p m : Nat) (hm : 0 < m) :
    (-(p : Int)) / (m : Int) = -((((p + (m - 1)) / m : Nat) : Int)) := by
  let q := p / m
  let r := p % m
  have hdm : p = m * q + r := (Nat.div_add_mod p m).symm
  have hrm : r < m := Nat.mod_lt p hm
  by_cases hr : r = 0
  · have hp : -(p : Int) = (-(q : Int)) * (m : Int) := by
      rw [hdm, hr, Nat.add_zero, Int.natCast_mul, Int.mul_comm, Int.neg_mul]
    have hq : (p + (m - 1)) / m = q := by
      have h1 : p + (m - 1) = (m - 1) + q * m := by
        rw [hdm, hr, Nat.add_zero, Nat.mul_comm, Nat.add_comm]
      rw [h1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hp, Int.mul_ediv_cancel _ (by omega), hq]
  · have hp : -(p : Int) = ((m - r : Nat) : Int) + (-((q + 1 : Nat) : Int)) * (m : Int) := by
      have h1 : (m : Int) * (q : Int) + (r : Int) = (p : Int) := by exact_mod_cast hdm.symm
      have h2 : ((m - r : Nat) : Int) = (m : Int) - (r : Int) := by omega
      have h3 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
      rw [h2, h3, Int.neg_mul, Int.add_mul, Int.one_mul, Int.mul_comm (q : Int) (m : Int)]
      omega
    have hq : (p + (m - 1)) / m = q + 1 := by
      have h1 : p + (m - 1) = (r - 1) + (q + 1) * m := by
        have hpm : m * q + r + (m - 1) = (r - 1) + (q + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q m]; omega
        rw [← hdm] at hpm; exact hpm
      rw [h1, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hp, Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add, hq]

private theorem neg_emod_toNat (x m : Nat) (hm : 0 < m) :
    (m - x % m) % m = ((- (x : Int)) % (m : Int)).toNat := by
  let q := x / m
  let r := x % m
  have hdm : x = m * q + r := (Nat.div_add_mod x m).symm
  have hrm : r < m := Nat.mod_lt x hm
  by_cases hr : r = 0
  · have hx : -(x : Int) = (-(q : Int)) * (m : Int) := by
      rw [hdm, hr, Nat.add_zero, Int.natCast_mul, Int.mul_comm, Int.neg_mul]
    have hr' : x % m = 0 := hr
    rw [hr', Nat.sub_zero, Nat.mod_self, hx, Int.mul_emod_left]; rfl
  · have hx : -(x : Int) = ((m - r : Nat) : Int) + (-((q + 1 : Nat) : Int)) * (m : Int) := by
      have h1 : (m : Int) * (q : Int) + (r : Int) = (x : Int) := by exact_mod_cast hdm.symm
      have h2 : ((m - r : Nat) : Int) = (m : Int) - (r : Int) := by omega
      have h3 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by omega
      rw [h2, h3, Int.neg_mul, Int.add_mul, Int.one_mul, Int.mul_comm (q : Int) (m : Int)]
      omega
    rw [hx, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (by omega : m - r < m)),
      Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem neg_fdiv_modW (is64 : Bool) (p : Nat) :
    negW is64 ((p + (maxW is64 - 1)) / maxW is64) =
      (plvHighBits (bitsW is64) (-(p : Int))).toNat := by
  have hmax : ((2 : Int) ^ bitsW is64) = (maxW is64 : Int) := by cases is64 <;> decide
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  have hmpos : 0 < maxW is64 := by cases is64 <;> decide
  have hfdiv : Int.fdiv (-(p : Int)) (maxW is64 : Int) =
      -((((p + (maxW is64 - 1)) / maxW is64 : Nat) : Int)) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _)]
    exact neg_ediv_eq p (maxW is64) hmpos
  simp only [plvHighBits, hmax, BitVec.toNat_ofInt, hfdiv, negW, hmaxN]
  exact neg_emod_toNat _ (maxW is64) hmpos

theorem mulhuW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    mulhuW is64 a.toNat b.toNat =
      (plvHighBits (bitsW is64) (regToZUnsigned a * regToZUnsigned b)).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  have hmax : ((2 : Int) ^ bitsW is64) = (maxW is64 : Int) := by cases is64 <;> decide
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [mulhuW, plvHighBits, regToZUnsigned, hmax, Nat.mod_eq_of_lt hltA,
    Nat.mod_eq_of_lt hltB, BitVec.toNat_ofInt]
  have hfdiv : Int.fdiv ((a.toNat : Int) * (b.toNat : Int)) (maxW is64 : Int) =
      (((a.toNat * b.toNat) / maxW is64 : Nat) : Int) := by
    rw [← Int.natCast_mul, Int.fdiv_eq_ediv_of_nonneg _ (by cases is64 <;> decide),
      ← Int.natCast_ediv]
  rw [hfdiv, hmaxN]
  change _ = ((((a.toNat * b.toNat / maxW is64 : Nat) : Int) % (maxW is64 : Nat)).toNat)
  rw [← Int.natCast_emod]; rfl

theorem mulhW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    mulhW is64 a.toNat b.toNat =
      (plvHighBits (bitsW is64) (regToZSigned a * regToZSigned b)).toNat := by
  have hmax : ((2 : Int) ^ bitsW is64) = (maxW is64 : Int) := by cases is64 <;> decide
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [mulhW, regToZSigned, bvW_absW_eq, bvW_isNeg_iff]
  have hmul_abs : a.toInt.natAbs * b.toInt.natAbs = (a.toInt * b.toInt).natAbs :=
    (Int.natAbs_mul a.toInt b.toInt).symm
  by_cases hsame : (decide (a.toInt < 0) == decide (b.toInt < 0)) = true
  · simp only [hsame, ↓reduceIte]
    have hnn : 0 ≤ a.toInt * b.toInt := by
      simp only [beq_iff_eq, decide_eq_decide] at hsame
      by_cases ha : a.toInt < 0
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by have := hsame.mp ha; omega)
      · exact Int.mul_nonneg (by omega)
          (by have : ¬ (b.toInt < 0) := fun h => ha (hsame.mpr h); omega)
    have hp : a.toInt * b.toInt = ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
      rw [hmul_abs, Int.natAbs_of_nonneg hnn]
    rw [hp]; simp only [plvHighBits, hmax, BitVec.toNat_ofInt]
    have hfdiv : Int.fdiv ((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) (maxW is64 : Int) =
        (((a.toInt.natAbs * b.toInt.natAbs) / maxW is64 : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by cases is64 <;> decide), ← Int.natCast_ediv]
    rw [hfdiv, hmaxN]
    change _ = ((((a.toInt.natAbs * b.toInt.natAbs / maxW is64 : Nat) : Int) %
      (maxW is64 : Nat)).toNat)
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
    have hp : a.toInt * b.toInt = -((a.toInt.natAbs * b.toInt.natAbs : Nat) : Int) := by
      rw [hmul_abs]; omega
    rw [hp]
    exact neg_fdiv_modW is64 _

theorem mulhsuW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    mulhsuW is64 a.toNat b.toNat =
      (plvHighBits (bitsW is64) (regToZSigned a * regToZUnsigned b)).toNat := by
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  have hmax : ((2 : Int) ^ bitsW is64) = (maxW is64 : Int) := by cases is64 <;> decide
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [mulhsuW, regToZSigned, regToZUnsigned, bvW_absW_eq, bvW_isNeg_iff,
    Nat.mod_eq_of_lt hltB]
  let k := a.toInt.natAbs
  by_cases ha : a.toInt < 0
  · simp only [ha, decide_true, ↓reduceIte]
    have hp : a.toInt * (b.toNat : Int) = -((k * b.toNat : Nat) : Int) := by
      have h1 : a.toInt = -(k : Int) := by omega
      rw [h1, Int.neg_mul, Int.natCast_mul]
    rw [hp]
    exact neg_fdiv_modW is64 _
  · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hp : a.toInt * (b.toNat : Int) = ((k * b.toNat : Nat) : Int) := by
      have h1 : a.toInt = (k : Int) := by omega
      rw [h1, Int.natCast_mul]
    rw [hp]; simp only [plvHighBits, hmax, BitVec.toNat_ofInt]
    have hfdiv : Int.fdiv ((k * b.toNat : Nat) : Int) (maxW is64 : Int) =
        (((k * b.toNat) / maxW is64 : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by cases is64 <;> decide), ← Int.natCast_ediv]
    rw [hfdiv, hmaxN]
    change _ = ((((k * b.toNat / maxW is64 : Nat) : Int) % (maxW is64 : Nat)).toNat)
    rw [← Int.natCast_emod]; rfl

theorem divW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    divW is64 a.toNat b.toNat =
      (if (a == BitVec.intMin (bitsW is64)) && (b == -zToReg (bitsW is64) 1) then a
       else if b == 0#(bitsW is64) then -zToReg (bitsW is64) 1
       else plvSquot a b).toNat := by
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [divW, Nat.mod_eq_of_lt hltB]
  by_cases hb0 : b = 0#(bitsW is64)
  · subst hb0
    cases is64 <;> simp [maxW, bitsW, zToReg]
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#(bitsW is64)) = false := beq_eq_false_iff_ne.mpr hb0
    have hbi : b.toInt ≠ 0 := by intro h; apply hb0; exact BitVec.eq_of_toInt_eq (by simpa using h)
    by_cases hovf : a = BitVec.intMin (bitsW is64) ∧ b = -zToReg (bitsW is64) 1
    · rcases hovf with ⟨rfl, rfl⟩
      cases is64 <;> decide
    · have hovfb :
          ((a == BitVec.intMin (bitsW is64)) && (b == -zToReg (bitsW is64) 1)) = false := by
        cases h : (a == BitVec.intMin (bitsW is64)) && (b == -zToReg (bitsW is64) 1)
        · rfl
        · exfalso; apply hovf; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
      simp only [hbnz, hbb, hovfb, Bool.false_eq_true, ↓reduceIte, plvSquot, hbi,
        bvW_absW_eq, bvW_isNeg_iff, BitVec.toNat_ofInt, hmaxN]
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
          · exact Int.tdiv_nonneg (by omega)
              (by have : ¬ (b.toInt < 0) := fun h => ha (hsame.mpr h); omega)
        have hq : Int.tdiv a.toInt b.toInt = ((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) := by
          rw [← htdiv_abs, Int.natAbs_of_nonneg hnn]
        rw [hq]
        change _ = ((((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) % (maxW is64 : Nat)).toNat)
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
              have := Int.tdiv_nonneg (show 0 ≤ a.toInt by omega)
                (Int.natCast_nonneg b.toInt.natAbs)
              omega
            · exact absurd ⟨fun h => absurd h ha, fun h => absurd h hb⟩ hsame
        have hq : Int.tdiv a.toInt b.toInt = -((a.toInt.natAbs / b.toInt.natAbs : Nat) : Int) := by
          rw [← htdiv_abs]; omega
        rw [hq]; exact neg_emod_toNat _ (maxW is64) (by cases is64 <;> decide)

theorem divuW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    divuW is64 a.toNat b.toNat =
      (if b == 0#(bitsW is64) then BitVec.allOnes (bitsW is64) else plvUdiv a b).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [divuW, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
  by_cases hb0 : b = 0#(bitsW is64)
  · subst hb0; cases is64 <;> simp [bitsW]
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#(bitsW is64)) = false := beq_eq_false_iff_ne.mpr hb0
    have hbn : b.toNat ≠ 0 := by intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    simp only [hbnz, hbb, Bool.false_eq_true, ↓reduceIte, plvUdiv, hbn, BitVec.toNat_ofInt, hmaxN]
    have hltQ : a.toNat / b.toNat < maxW is64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hltA
    rw [← Int.natCast_ediv]
    change _ = ((((a.toNat / b.toNat : Nat) : Int) % (maxW is64 : Nat)).toNat)
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hltQ]; rfl

theorem remW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    remW is64 a.toNat b.toNat =
      (if (a == BitVec.intMin (bitsW is64)) && (b == -zToReg (bitsW is64) 1) then 0#(bitsW is64)
       else if b == 0#(bitsW is64) then a
       else plvSrem a b).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [remW, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
  by_cases hb0 : b = 0#(bitsW is64)
  · subst hb0; cases is64 <;> simp [bitsW, zToReg]
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#(bitsW is64)) = false := beq_eq_false_iff_ne.mpr hb0
    have hbi : b.toInt ≠ 0 := by intro h; apply hb0; exact BitVec.eq_of_toInt_eq (by simpa using h)
    by_cases hovf : a = BitVec.intMin (bitsW is64) ∧ b = -zToReg (bitsW is64) 1
    · rcases hovf with ⟨rfl, rfl⟩
      cases is64 <;> decide
    · have hovfb :
          ((a == BitVec.intMin (bitsW is64)) && (b == -zToReg (bitsW is64) 1)) = false := by
        cases h : (a == BitVec.intMin (bitsW is64)) && (b == -zToReg (bitsW is64) 1)
        · rfl
        · exfalso; apply hovf; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
      simp only [hbnz, hbb, hovfb, Bool.false_eq_true, ↓reduceIte, plvSrem, hbi,
        bvW_absW_eq, bvW_isNeg_iff, BitVec.toNat_ofInt, hmaxN]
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
        rw [hr]; exact neg_emod_toNat _ (maxW is64) (by cases is64 <;> decide)
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ Int.tmod a.toInt b.toInt := Int.tmod_nonneg b.toInt (by omega)
        have hr : Int.tmod a.toInt b.toInt = ((a.toInt.natAbs % b.toInt.natAbs : Nat) : Int) := by
          rw [← htmod_abs, Int.natAbs_of_nonneg hnn]
        rw [hr]
        change _ = ((((a.toInt.natAbs % b.toInt.natAbs : Nat) : Int) % (maxW is64 : Nat)).toNat)
        rw [← Int.natCast_emod]; rfl

theorem remuW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    remuW is64 a.toNat b.toNat = (if b == 0#(bitsW is64) then a else plvUmod a b).toNat := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  have hmaxN : (2 ^ bitsW is64 : Nat) = maxW is64 := by cases is64 <;> decide
  simp only [remuW, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
  by_cases hb0 : b = 0#(bitsW is64)
  · subst hb0; cases is64 <;> simp [bitsW]
  · have hbnz : (b.toNat == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    have hbb : (b == 0#(bitsW is64)) = false := beq_eq_false_iff_ne.mpr hb0
    have hbn : b.toNat ≠ 0 := by intro h; apply hb0; exact BitVec.eq_of_toNat_eq (by simpa using h)
    simp only [hbnz, hbb, Bool.false_eq_true, ↓reduceIte, plvUmod, hbn, BitVec.toNat_ofInt, hmaxN]
    have hltR : a.toNat % b.toNat < maxW is64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hltA
    rw [← Int.natCast_emod]
    change _ = ((((a.toNat % b.toNat : Nat) : Int) % (maxW is64 : Nat)).toNat)
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt hltR]; rfl

theorem s32Nat_eq (x : BitVec 64) :
    s32Nat x.toNat = (plvS32 x).toNat := by
  simp only [s32Nat, plvS32, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have hmsb : (x.setWidth 32).msb = decide (2147483648 ≤ x.toNat % 4294967296) := by
    rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_setWidth]
  rw [hmsb]
  have hlt : x.toNat % 4294967296 < 18446744073709551616 := by omega
  by_cases h : 2147483648 ≤ x.toNat % 4294967296 <;> simp [h, Nat.mod_eq_of_lt hlt]

theorem u32Nat_eq (x : BitVec 64) :
    u32Nat x.toNat = (plvU32 x).toNat := by
  simp only [u32Nat, plvU32, BitVec.toNat_setWidth]
  omega

theorem jalrTargetW_eq (is64 : Bool) (a b : BitVec (bitsW is64)) :
    jalrTargetW is64 a.toNat b.toNat = ((a + b) &&& plvLnot (zToReg (bitsW is64) 1)).toNat := by
  have hadd := addW_eq is64 a b
  have hmask : plvLnot (zToReg (bitsW is64) 1) = ~~~1#(bitsW is64) := by cases is64 <;> decide
  rw [jalrTargetW, hadd, hmask]
  have h1 : ∀ (x : BitVec (bitsW is64)),
      (x &&& ~~~1#(bitsW is64)).toNat = x.toNat - x.toNat % 2 := by
    intro x
    apply Nat.eq_of_testBit_eq; intro i
    rw [BitVec.toNat_and, Nat.testBit_and]
    cases i with
    | zero =>
      have h0 : (~~~1#(bitsW is64)).toNat.testBit 0 = false := by cases is64 <;> decide
      rw [h0, Bool.and_false, Nat.testBit_zero]
      have : (x.toNat - x.toNat % 2) % 2 = 0 := by omega
      simp [this]
    | succ i =>
      by_cases hi : i + 1 < bitsW is64
      · have hhi : (~~~1#(bitsW is64)).toNat.testBit (i + 1) = true := by
          have : (~~~1#(bitsW is64)).getLsbD (i + 1) = true := by simp [hi]
          simpa [BitVec.getLsbD] using this
        rw [hhi, Bool.and_true, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (x.toNat - x.toNat % 2) / 2 = x.toNat / 2 := by omega
        rw [hdiv]
      · have h0 : x.toNat.testBit (i + 1) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        have h1' : (x.toNat - x.toNat % 2).testBit (i + 1) = false :=
          Nat.testBit_lt_two_pow
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
              (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))))
        rw [h0, h1', Bool.false_and]
  exact (h1 (a + b)).symm

theorem evalPlvBranchNat_eq (is64 : Bool) (op : PlvBranchOp) (a b : BitVec (bitsW is64)) :
    evalPlvBranchNat is64 op a.toNat b.toNat =
      match op with
      | .Beq => a == b
      | .Bne => a != b
      | .Blt => a.slt b
      | .Bge => !a.slt b
      | .Bltu => a.ult b
      | .Bgeu => !a.ult b := by
  have hltA : a.toNat < maxW is64 := by cases is64 <;> exact a.isLt
  have hltB : b.toNat < maxW is64 := by cases is64 <;> exact b.isLt
  cases op with
  | Beq =>
    simp only [evalPlvBranchNat, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp [hne, beq_eq_false_iff_ne.mpr h]
  | Bne =>
    simp only [evalPlvBranchNat, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB]
    by_cases h : a = b
    · subst h; simp
    · have hne : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp [hne, bne_iff_ne.mpr h]
  | Blt => exact sltWBool_eq is64 a b
  | Bge => simp only [evalPlvBranchNat, sltWBool_eq]
  | Bltu => exact sltuWBool_eq is64 a b
  | Bgeu => simp only [evalPlvBranchNat, sltuWBool_eq]

/-- Unified Lean 4 bridge theorem linking `evalPlvAluNat false` (exported to Rocq) directly to
`PlvRISCV.execute` for all 29 RV32IM ALU/shift/mul/div/rem instructions. -/
theorem evalPlvAluNat_eq_execute32 (op : PlvAluOp) (rd rs1 rs2 : Int)
    (hrd : 0 < rd ∧ rd < 32) (hrs1 : rs1 ≠ 0) (hrs2 : rs2 ≠ 0)
    (a b : BitVec 32) (ps : PlvState 32)
    (ha : ps.regs rs1 = a) (hb : ps.regs rs2 = b) (hpc : ps.pc = a) :
    let mkInst : PlvAluOp → Option Instruction
      | .Lui => some (.IInstruction (.Lui rd a.toInt))
      | .Auipc => some (.IInstruction (.Auipc rd b.toInt))
      | .Addi => some (.IInstruction (.Addi rd rs1 b.toInt))
      | .Slti => some (.IInstruction (.Slti rd rs1 b.toInt))
      | .Sltiu => some (.IInstruction (.Sltiu rd rs1 b.toInt))
      | .Xori => some (.IInstruction (.Xori rd rs1 b.toInt))
      | .Ori => some (.IInstruction (.Ori rd rs1 b.toInt))
      | .Andi => some (.IInstruction (.Andi rd rs1 b.toInt))
      | .Slli => some (.IInstruction (.Slli rd rs1 (b.toNat : Int)))
      | .Srli => some (.IInstruction (.Srli rd rs1 (b.toNat : Int)))
      | .Srai => some (.IInstruction (.Srai rd rs1 (b.toNat : Int)))
      | .Add => some (.IInstruction (.Add rd rs1 rs2))
      | .Sub => some (.IInstruction (.Sub rd rs1 rs2))
      | .Sll => some (.IInstruction (.Sll rd rs1 rs2))
      | .Slt => some (.IInstruction (.Slt rd rs1 rs2))
      | .Sltu => some (.IInstruction (.Sltu rd rs1 rs2))
      | .Xor => some (.IInstruction (.Xor rd rs1 rs2))
      | .Srl => some (.IInstruction (.Srl rd rs1 rs2))
      | .Sra => some (.IInstruction (.Sra rd rs1 rs2))
      | .Or => some (.IInstruction (.Or rd rs1 rs2))
      | .And => some (.IInstruction (.And rd rs1 rs2))
      | .Mul => some (.MInstruction (.Mul rd rs1 rs2))
      | .Mulh => some (.MInstruction (.Mulh rd rs1 rs2))
      | .Mulhsu => some (.MInstruction (.Mulhsu rd rs1 rs2))
      | .Mulhu => some (.MInstruction (.Mulhu rd rs1 rs2))
      | .Div => some (.MInstruction (.Div rd rs1 rs2))
      | .Divu => some (.MInstruction (.Divu rd rs1 rs2))
      | .Rem => some (.MInstruction (.Rem rd rs1 rs2))
      | .Remu => some (.MInstruction (.Remu rd rs1 rs2))
      | _ => none
    match mkInst op with
    | none => True
    | some inst =>
      ∃ ps', execute inst ps = .ok ((), ps') ∧
        (ps'.regs rd).toNat = evalPlvAluNat false op a.toNat b.toNat := by
  have hcond : (0 < rd && rd < 32) = true := by simp [hrd.1, hrd.2]
  have hr1 : (rs1 == 0) = false := beq_eq_false_iff_ne.mpr hrs1
  have hr2 : (rs2 == 0) = false := beq_eq_false_iff_ne.mpr hrs2
  have hzA : zToReg 32 a.toInt = a := by simp [zToReg]
  have hzB : zToReg 32 b.toInt = b := by simp [zToReg]
  cases op <;> simp only [evalPlvAluNat] <;> try exact trivial
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp only [hr1, hr2, hcond, ha, hb, hpc, hzA, hzB, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, regToShamt]
  · exact (modW_eq false a).symm
  · exact (addW_eq false b a).symm
  · exact (addW_eq false a b).symm
  · exact (sltW_eq false a b).symm
  · exact (sltuW_eq false a b).symm
  · exact (xorW_eq false a b).symm
  · exact (orW_eq false a b).symm
  · exact (andW_eq false a b).symm
  · exact (sllW_eq false a b.toNat).symm
  · exact (srlW_eq false a b.toNat).symm
  · exact (sraW_eq false a b.toNat).symm
  · exact (addW_eq false a b).symm
  · exact (subW_eq false a b).symm
  · exact (sllW_eq false a (b.toNat % 32)).symm
  · exact (sltW_eq false a b).symm
  · exact (sltuW_eq false a b).symm
  · exact (xorW_eq false a b).symm
  · exact (srlW_eq false a (b.toNat % 32)).symm
  · exact (sraW_eq false a (b.toNat % 32)).symm
  · exact (orW_eq false a b).symm
  · exact (andW_eq false a b).symm
  · exact (mulW_eq false a b).symm
  · exact (mulhW_eq false a b).symm
  · exact (mulhsuW_eq false a b).symm
  · exact (mulhuW_eq false a b).symm
  · exact (divW_eq false a b).symm
  · exact (divuW_eq false a b).symm
  · exact (remW_eq false a b).symm
  · exact (remuW_eq false a b).symm

/-- Unified Lean 4 bridge theorem linking `evalPlvAluNat true` (exported to Rocq) directly to
`PlvRISCV.execute` for ALL 43 RV64IM ALU/shift/mul/div/rem/`*W` instructions (including
`ExecuteM64.v`'s `Mulw`/`Divw`/`Divuw`/`Remw`/`Remuw`). -/
theorem evalPlvAluNat_eq_execute64 (op : PlvAluOp) (rd rs1 rs2 : Int)
    (hrd : 0 < rd ∧ rd < 32) (hrs1 : rs1 ≠ 0) (hrs2 : rs2 ≠ 0)
    (a b : BitVec 64) (ps : PlvState 64)
    (ha : ps.regs rs1 = a) (hb : ps.regs rs2 = b) (hpc : ps.pc = a) :
    let mkInst : PlvAluOp → Instruction
      | .Lui => .IInstruction (.Lui rd a.toInt)
      | .Auipc => .IInstruction (.Auipc rd b.toInt)
      | .Addi => .IInstruction (.Addi rd rs1 b.toInt)
      | .Slti => .IInstruction (.Slti rd rs1 b.toInt)
      | .Sltiu => .IInstruction (.Sltiu rd rs1 b.toInt)
      | .Xori => .IInstruction (.Xori rd rs1 b.toInt)
      | .Ori => .IInstruction (.Ori rd rs1 b.toInt)
      | .Andi => .IInstruction (.Andi rd rs1 b.toInt)
      | .Slli => .IInstruction (.Slli rd rs1 (b.toNat : Int))
      | .Srli => .IInstruction (.Srli rd rs1 (b.toNat : Int))
      | .Srai => .IInstruction (.Srai rd rs1 (b.toNat : Int))
      | .Add => .IInstruction (.Add rd rs1 rs2)
      | .Sub => .IInstruction (.Sub rd rs1 rs2)
      | .Sll => .IInstruction (.Sll rd rs1 rs2)
      | .Slt => .IInstruction (.Slt rd rs1 rs2)
      | .Sltu => .IInstruction (.Sltu rd rs1 rs2)
      | .Xor => .IInstruction (.Xor rd rs1 rs2)
      | .Srl => .IInstruction (.Srl rd rs1 rs2)
      | .Sra => .IInstruction (.Sra rd rs1 rs2)
      | .Or => .IInstruction (.Or rd rs1 rs2)
      | .And => .IInstruction (.And rd rs1 rs2)
      | .Addiw => .I64Instruction (.Addiw rd rs1 b.toInt)
      | .Slliw => .I64Instruction (.Slliw rd rs1 (b.toNat : Int))
      | .Srliw => .I64Instruction (.Srliw rd rs1 (b.toNat : Int))
      | .Sraiw => .I64Instruction (.Sraiw rd rs1 (b.toNat : Int))
      | .Addw => .I64Instruction (.Addw rd rs1 rs2)
      | .Subw => .I64Instruction (.Subw rd rs1 rs2)
      | .Sllw => .I64Instruction (.Sllw rd rs1 rs2)
      | .Srlw => .I64Instruction (.Srlw rd rs1 rs2)
      | .Sraw => .I64Instruction (.Sraw rd rs1 rs2)
      | .Mul => .MInstruction (.Mul rd rs1 rs2)
      | .Mulh => .MInstruction (.Mulh rd rs1 rs2)
      | .Mulhsu => .MInstruction (.Mulhsu rd rs1 rs2)
      | .Mulhu => .MInstruction (.Mulhu rd rs1 rs2)
      | .Div => .MInstruction (.Div rd rs1 rs2)
      | .Divu => .MInstruction (.Divu rd rs1 rs2)
      | .Rem => .MInstruction (.Rem rd rs1 rs2)
      | .Remu => .MInstruction (.Remu rd rs1 rs2)
      | .Mulw => .M64Instruction (.Mulw rd rs1 rs2)
      | .Divw => .M64Instruction (.Divw rd rs1 rs2)
      | .Divuw => .M64Instruction (.Divuw rd rs1 rs2)
      | .Remw => .M64Instruction (.Remw rd rs1 rs2)
      | .Remuw => .M64Instruction (.Remuw rd rs1 rs2)
    ∃ ps', execute (mkInst op) ps = .ok ((), ps') ∧
      (ps'.regs rd).toNat = evalPlvAluNat true op a.toNat b.toNat := by
  have hcond : (0 < rd && rd < 32) = true := by simp [hrd.1, hrd.2]
  have hr1 : (rs1 == 0) = false := beq_eq_false_iff_ne.mpr hrs1
  have hr2 : (rs2 == 0) = false := beq_eq_false_iff_ne.mpr hrs2
  have hzA : zToReg 64 a.toInt = a := by simp [zToReg]
  have hzB : zToReg 64 b.toInt = b := by simp [zToReg]
  cases op <;> simp only [evalPlvAluNat] <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [hr1, hr2, hcond, ha, hb, hpc, hzA, hzB, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, regToShamt, regToShamt5]
  · exact (modW_eq true a).symm
  · exact (addW_eq true b a).symm
  · exact (addW_eq true a b).symm
  · exact (sltW_eq true a b).symm
  · exact (sltuW_eq true a b).symm
  · exact (xorW_eq true a b).symm
  · exact (orW_eq true a b).symm
  · exact (andW_eq true a b).symm
  · exact (sllW_eq true a b.toNat).symm
  · exact (srlW_eq true a b.toNat).symm
  · exact (sraW_eq true a b.toNat).symm
  · exact (addW_eq true a b).symm
  · exact (subW_eq true a b).symm
  · exact (sllW_eq true a (b.toNat % 64)).symm
  · exact (sltW_eq true a b).symm
  · exact (sltuW_eq true a b).symm
  · exact (xorW_eq true a b).symm
  · exact (srlW_eq true a (b.toNat % 64)).symm
  · exact (sraW_eq true a (b.toNat % 64)).symm
  · exact (orW_eq true a b).symm
  · exact (andW_eq true a b).symm
  · rw [addW_eq true a b, s32Nat_eq]
  · rw [sllW_eq true a b.toNat, s32Nat_eq]
  · rw [u32Nat_eq a, srlW_eq true (plvU32 a) b.toNat, s32Nat_eq]
  · rw [s32Nat_eq a, sraW_eq true (plvS32 a) b.toNat, s32Nat_eq]
  · rw [addW_eq true a b, s32Nat_eq]
  · rw [subW_eq true a b, s32Nat_eq]
  · rw [sllW_eq true a (b.toNat % 32), s32Nat_eq]
  · rw [u32Nat_eq a, srlW_eq true (plvU32 a) (b.toNat % 32), s32Nat_eq]
  · rw [s32Nat_eq a, sraW_eq true (plvS32 a) (b.toNat % 32), s32Nat_eq]
  · exact (mulW_eq true a b).symm
  · exact (mulhW_eq true a b).symm
  · exact (mulhsuW_eq true a b).symm
  · exact (mulhuW_eq true a b).symm
  · exact (divW_eq true a b).symm
  · exact (divuW_eq true a b).symm
  · exact (remW_eq true a b).symm
  · exact (remuW_eq true a b).symm
  · rw [mulW_eq true a b, s32Nat_eq]
  · rw [divW_eq true a b, s32Nat_eq]; rfl
  · rw [divuW_eq true a b, s32Nat_eq]; rfl
  · rw [remW_eq true a b, s32Nat_eq]; rfl
  · rw [remuW_eq true a b, s32Nat_eq]; rfl

/-- Standalone Lean 4 bridge theorem linking `evalPlvLoadExtNat` to `BitVec.signExtend` /
`BitVec.zeroExtend` for all 7 load ops (RV32I: 5 ops; RV64I: all 7 ops). -/
theorem evalPlvLoadExtNat_eq (is64 : Bool) (op : PlvLoadOp) (v : Nat) :
    match op with
    | .Lb => evalPlvLoadExtNat is64 .Lb v = ((BitVec.ofNat 8 v).signExtend (bitsW is64)).toNat
    | .Lh => evalPlvLoadExtNat is64 .Lh v = ((BitVec.ofNat 16 v).signExtend (bitsW is64)).toNat
    | .Lw => evalPlvLoadExtNat is64 .Lw v = ((BitVec.ofNat 32 v).signExtend (bitsW is64)).toNat
    | .Lbu => evalPlvLoadExtNat is64 .Lbu v = ((BitVec.ofNat 8 v).zeroExtend (bitsW is64)).toNat
    | .Lhu => evalPlvLoadExtNat is64 .Lhu v = ((BitVec.ofNat 16 v).zeroExtend (bitsW is64)).toNat
    | .Lwu => evalPlvLoadExtNat true .Lwu v = ((BitVec.ofNat 32 v).zeroExtend 64).toNat
    | .Ld => evalPlvLoadExtNat true .Ld v = ((BitVec.ofNat 64 v).signExtend 64).toNat := by
  cases op with
  | Lb =>
    simp only [evalPlvLoadExtNat, BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 8 v).msb = decide (128 ≤ v % 256) := by
      rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]
    rw [hmsb]
    cases is64 <;> simp only [maxW, bitsW, Bool.false_eq_true, ↓reduceIte] <;>
      by_cases h : 128 ≤ v % 256 <;> simp [h] <;> omega
  | Lh =>
    simp only [evalPlvLoadExtNat, BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 16 v).msb = decide (32768 ≤ v % 65536) := by
      rw [BitVec.msb_eq_decide]; simp [BitVec.toNat_ofNat]
    rw [hmsb]
    cases is64 <;> simp only [maxW, bitsW, Bool.false_eq_true, ↓reduceIte] <;>
      by_cases h : 32768 ≤ v % 65536 <;> simp [h] <;> omega
  | Lw =>
    cases is64
    · simp [evalPlvLoadExtNat, bitsW]
    · simp only [evalPlvLoadExtNat, ↓reduceIte, bitsW]
      have hs := s32Nat_eq (BitVec.ofNat 64 (v % 4294967296))
      simp only [BitVec.toNat_ofNat, plvS32] at hs
      have hmod : v % 4294967296 % 2 ^ 64 = v % 4294967296 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hs
      rw [hs]
      congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp
  | Lbu =>
    cases is64 <;>
      simp [evalPlvLoadExtNat, bitsW,
        Nat.mod_eq_of_lt (show v % 256 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show v % 256 < 2 ^ 64 by omega)]
  | Lhu =>
    cases is64 <;> simp [evalPlvLoadExtNat, bitsW,
      Nat.mod_eq_of_lt (show v % 65536 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show v % 65536 < 2 ^ 64 by omega)]
  | Lwu =>
    simp [evalPlvLoadExtNat, Nat.mod_eq_of_lt (show v % 4294967296 < 2 ^ 64 by omega)]
  | Ld =>
    simp [evalPlvLoadExtNat]

/-- Direct Lean 4 bridge theorem linking `evalPlvBranchNat` to `PlvRISCV.execute` for all 6
conditional branch instructions (`Beq`, `Bne`, `Blt`, `Bge`, `Bltu`, `Bgeu`) at width `is64`. -/
theorem evalPlvBranchNat_eq_execute (is64 : Bool) (op : PlvBranchOp) (rs1 rs2 imm : Int)
    (hrs1 : rs1 ≠ 0) (hrs2 : rs2 ≠ 0)
    (a b : BitVec (bitsW is64)) (ps : PlvState (bitsW is64))
    (ha : ps.regs rs1 = a) (hb : ps.regs rs2 = b)
    (halign : plvUmod (ps.pc + zToReg (bitsW is64) imm) (zToReg (bitsW is64) 4) =
      0#(bitsW is64)) :
    let mkInst : PlvBranchOp → Instruction
      | .Beq => .IInstruction (.Beq rs1 rs2 imm)
      | .Bne => .IInstruction (.Bne rs1 rs2 imm)
      | .Blt => .IInstruction (.Blt rs1 rs2 imm)
      | .Bge => .IInstruction (.Bge rs1 rs2 imm)
      | .Bltu => .IInstruction (.Bltu rs1 rs2 imm)
      | .Bgeu => .IInstruction (.Bgeu rs1 rs2 imm)
    ∃ ps', execute (mkInst op) ps = .ok ((), ps') ∧
      ps'.nextPc =
        if evalPlvBranchNat is64 op a.toNat b.toNat then ps.pc + zToReg (bitsW is64) imm
        else ps.nextPc := by
  have hr1 : (rs1 == 0) = false := beq_eq_false_iff_ne.mpr hrs1
  have hr2 : (rs2 == 0) = false := beq_eq_false_iff_ne.mpr hrs2
  have hbr := evalPlvBranchNat_eq is64 op a b
  cases op <;> simp only [hbr] <;>
    simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, PlvM.whenM,
      hr1, hr2, ha, hb, halign, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false] <;>
    (split <;> exact ⟨_, rfl, rfl⟩)

/-- Direct Lean 4 bridge theorem linking `jalrTargetW` to `PlvRISCV.execute` for `Jalr` at
width `is64` (checking both `nextPc` target computation and `rd := pc + 4` link write). -/
theorem jalrTargetW_eq_execute (is64 : Bool) (rd rs1 oimm12 : Int)
    (hrd : 0 < rd ∧ rd < 32) (hrs1 : rs1 ≠ 0)
    (a : BitVec (bitsW is64)) (ps : PlvState (bitsW is64))
    (ha : ps.regs rs1 = a)
    (halign : plvUmod ((a + zToReg (bitsW is64) oimm12) &&& plvLnot (zToReg (bitsW is64) 1))
      (zToReg (bitsW is64) 4) = 0#(bitsW is64)) :
    ∃ ps', execute (.IInstruction (.Jalr rd rs1 oimm12)) ps = .ok ((), ps') ∧
      ps'.nextPc.toNat = jalrTargetW is64 a.toNat (zToReg (bitsW is64) oimm12).toNat ∧
      ps'.regs rd = ps.pc + zToReg (bitsW is64) 4 := by
  have hcond : (0 < rd && rd < 32) = true := by simp [hrd.1, hrd.2]
  have hr1 : (rs1 == 0) = false := beq_eq_false_iff_ne.mpr hrs1
  have hjt := jalrTargetW_eq is64 a (zToReg (bitsW is64) oimm12)
  simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.getPC, PlvM.setRegister,
    PlvM.setPC, hr1, ha, halign, hcond, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  exact ⟨_, rfl, hjt.symm, by simp⟩

/-- Direct Lean 4 bridge theorem linking `evalPlvLoadExtNat` to `PlvRISCV.execute` for all 5
RV32I loads (`Lb`, `Lh`, `Lw`, `Lbu`, `Lhu`) and all 7 RV64I loads (adding `Lwu`, `Ld`). -/
theorem evalPlvLoadExtNat_eq_execute (is64 : Bool) (op : PlvLoadOp) (rd rs1 oimm12 : Int)
    (hrd : 0 < rd ∧ rd < 32) (hrs1 : rs1 ≠ 0)
    (a : BitVec (bitsW is64)) (ps : PlvState (bitsW is64)) (v : Nat)
    (ha : ps.regs rs1 = a)
    (htrans : ∀ (sz : Int),
      PlvM.translate .Load (zToReg (bitsW is64) sz) (a + zToReg (bitsW is64) oimm12) ps =
        .ok (a + zToReg (bitsW is64) oimm12, ps)) :
    let mkInst : PlvLoadOp → Option Instruction
      | .Lb => some (.IInstruction (.Lb rd rs1 oimm12))
      | .Lh => some (.IInstruction (.Lh rd rs1 oimm12))
      | .Lw => some (.IInstruction (.Lw rd rs1 oimm12))
      | .Lbu => some (.IInstruction (.Lbu rd rs1 oimm12))
      | .Lhu => some (.IInstruction (.Lhu rd rs1 oimm12))
      | .Lwu => if is64 then some (.I64Instruction (.Lwu rd rs1 oimm12)) else none
      | .Ld => if is64 then some (.I64Instruction (.Ld rd rs1 oimm12)) else none
    match mkInst op with
    | none => True
    | some inst =>
      (match op with
       | .Lb | .Lbu =>
         PlvM.loadBytes 1 (a + zToReg (bitsW is64) oimm12) ps = .ok (BitVec.ofNat 8 v, ps)
       | .Lh | .Lhu =>
         PlvM.loadBytes 2 (a + zToReg (bitsW is64) oimm12) ps = .ok (BitVec.ofNat 16 v, ps)
       | .Lw | .Lwu =>
         PlvM.loadBytes 4 (a + zToReg (bitsW is64) oimm12) ps = .ok (BitVec.ofNat 32 v, ps)
       | .Ld =>
         PlvM.loadBytes 8 (a + zToReg (bitsW is64) oimm12) ps = .ok (BitVec.ofNat 64 v, ps)) →
      ∃ ps', execute inst ps = .ok ((), ps') ∧
        (ps'.regs rd).toNat = evalPlvLoadExtNat is64 op v := by
  have hcond : (0 < rd && rd < 32) = true := by simp [hrd.1, hrd.2]
  have hr1 : (rs1 == 0) = false := beq_eq_false_iff_ne.mpr hrs1
  dsimp only
  cases op with
  | Lb =>
    intro hload; have htr := htrans 1
    simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
      hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq is64 .Lb v]⟩
  | Lh =>
    intro hload; have htr := htrans 2
    simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
      hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq is64 .Lh v]⟩
  | Lw =>
    intro hload; have htr := htrans 4
    simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
      hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq is64 .Lw v]⟩
  | Lbu =>
    intro hload; have htr := htrans 1
    simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
      hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq is64 .Lbu v]⟩
  | Lhu =>
    intro hload; have htr := htrans 2
    simp only [execute, executeI, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
      hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq is64 .Lhu v]⟩
  | Lwu =>
    cases is64
    · exact trivial
    · intro hload; have htr := htrans 4
      simp only [execute, executeI64, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
        hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq true .Lwu v]⟩
  | Ld =>
    cases is64
    · exact trivial
    · intro hload; have htr := htrans 8
      simp only [execute, executeI64, PlvM.bindM, PlvM.getRegister, PlvM.setRegister,
        hr1, ha, htr, hload, hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by simp [evalPlvLoadExtNat_eq true .Ld v]⟩

end PlvRISCV.RocqExport
