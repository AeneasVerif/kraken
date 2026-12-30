module

public import PlvRISCV.Syntax
public import Kraken.Mem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# MIT PLV `riscv-coq` Machine Width & State Monad (`Utility/MkMachineWidth.v`, `Spec/Machine.v`)

Faithful Lean 4 translation of `MachineWidth (bits width)` (for `width ∈ {32, 64}`) and
a concrete `PlvState` + `PlvM` state-exception monad instantiating `RiscvProgram` and
`RiscvMachine` (supporting both `DefaultRiscvState` unaligned accesses and
`translate_with_alignment_check`).
-/

@[expose] public section

namespace PlvRISCV

/-! ## `MachineWidth` Operations (`MkMachineWidth.v`) -/

/-- `Zmod.of_Z (2 ^ w) z` (`ZToReg` / `fromImm` in `MkMachineWidth.v`). -/
@[simp] def zToReg (w : Nat) (z : Int) : BitVec w :=
  BitVec.ofInt w z

/-- `Zmod.signed` (`regToZ_signed`). -/
@[simp] def regToZSigned {w : Nat} (x : BitVec w) : Int :=
  x.toInt

/-- `Zmod.unsigned` (`regToZ_unsigned`). -/
@[simp] def regToZUnsigned {w : Nat} (x : BitVec w) : Int :=
  (x.toNat : Int)

/-- `Zmod.squot` (`div` in `MkMachineWidth.v`: truncated-toward-zero division on signed `Z`). -/
@[simp] def plvSquot {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofInt w (if b.toInt = 0 then 0 else Int.tdiv a.toInt b.toInt)

/-- `Zmod.srem` (`rem` in `MkMachineWidth.v`: truncated-toward-zero remainder on signed `Z`). -/
@[simp] def plvSrem {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofInt w (if b.toInt = 0 then a.toInt else Int.tmod a.toInt b.toInt)

/-- `Zmod.udiv` (`divu` in `MkMachineWidth.v`). -/
@[simp] def plvUdiv {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofInt w (if b.toNat = 0 then 0 else (a.toNat : Int) / (b.toNat : Int))

/-- `Zmod.umod` (`remu` in `MkMachineWidth.v`). -/
@[simp] def plvUmod {w : Nat} (a b : BitVec w) : BitVec w :=
  BitVec.ofInt w (if b.toNat = 0 then 0 else (a.toNat : Int) % (b.toNat : Int))

/-- `s32` in `MkMachineWidth.v`: sign-extend low 32 bits to `w` bits. -/
@[simp] def plvS32 {w : Nat} (x : BitVec w) : BitVec w :=
  (x.setWidth 32).signExtend w

/-- `u32` in `MkMachineWidth.v`: zero-extend low 32 bits to `w` bits. -/
@[simp] def plvU32 {w : Nat} (x : BitVec w) : BitVec w :=
  (x.setWidth 32).zeroExtend w

/-- `Zmod.slu` (`sll` in `MkMachineWidth.v`, unmasked shift left). -/
@[simp] def plvSll {w : Nat} (x : BitVec w) (n : Int) : BitVec w :=
  x <<< n.toNat

/-- `Zmod.sru` (`srl` in `MkMachineWidth.v`, unmasked logical shift right). -/
@[simp] def plvSrl {w : Nat} (x : BitVec w) (n : Int) : BitVec w :=
  x.ushiftRight n.toNat

/-- `Zmod.srs` (`sra` in `MkMachineWidth.v`, unmasked arithmetic shift right). -/
@[simp] def plvSra {w : Nat} (x : BitVec w) (n : Int) : BitVec w :=
  x.sshiftRight n.toNat

/-- `regToShamt5` (`x mod 32`). -/
@[simp] def regToShamt5 {w : Nat} (x : BitVec w) : Int :=
  ((x.toNat % 32 : Nat) : Int)

/-- `regToShamt` (`x mod w`, for `w ∈ {32, 64}`). -/
@[simp] def regToShamt {w : Nat} (x : BitVec w) : Int :=
  ((x.toNat % w : Nat) : Int)

/-- `highBits` (`bitSlice z w (2 * w)` in `MkMachineWidth.v`). -/
@[simp] def plvHighBits (w : Nat) (z : Int) : BitVec w :=
  BitVec.ofInt w (Int.fdiv z ((2 : Int) ^ w))

/-- `lnot x := xor x maxUnsigned`. -/
@[simp] def plvLnot {w : Nat} (x : BitVec w) : BitVec w :=
  x ^^^ BitVec.allOnes w

/-! ## Concrete `PlvState` & `PlvM` Monad -/

/-- Outcome of a single instruction or trap in `PlvM`. -/
inductive PlvFault (w : Nat)
  | exception (isInterrupt : BitVec w) (code : BitVec w) (info : BitVec w)
  | unmappedMem (addr : BitVec w)
  deriving DecidableEq, Repr

/-- Architectural machine state for `mit-plv/riscv-coq` (`w ∈ {32, 64}`).
`regs 0` is always read as `0`, and writes to `r = 0` (or outside `1..31`) leave `regs` unchanged.
(In `Platform/Minimal.v`, out-of-range register indices `< 0` or `≥ 32` call `fail_hard`; decoded
instructions always carry indices in `0..31`.) -/
structure PlvState (w : Nat) where
  regs   : Int → BitVec w
  pc     : BitVec w
  nextPc : BitVec w
  mem    : Mem w
  strictAlign : Bool := false

/-- State + fault monad for executing `riscv-coq` instructions. -/
abbrev PlvM (w : Nat) (α : Type) := PlvState w → Except (PlvFault w) (α × PlvState w)

namespace PlvM

@[simp] def ret {w : Nat} {α : Type} (a : α) : PlvM w α :=
  fun s => .ok (a, s)

@[simp] def bindM {w : Nat} {α β : Type} (m : PlvM w α) (f : α → PlvM w β) : PlvM w β :=
  fun s => match m s with
    | .ok (a, s') => f a s'
    | .error e => .error e

@[simp] def whenM {w : Nat} (c : Bool) (m : PlvM w Unit) : PlvM w Unit :=
  if c then m else ret ()

@[simp] def getRegister {w : Nat} (r : Register) : PlvM w (BitVec w) :=
  fun s => .ok (if r == 0 then 0#w else s.regs r, s)

@[simp] def setRegister {w : Nat} (r : Register) (v : BitVec w) : PlvM w Unit :=
  fun s =>
    .ok ((), if 0 < r && r < 32 then
      { s with regs := fun r' => if r' == r then v else s.regs r' } else s)

@[simp] def getPC {w : Nat} : PlvM w (BitVec w) :=
  fun s => .ok (s.pc, s)

@[simp] def setPC {w : Nat} (v : BitVec w) : PlvM w Unit :=
  fun s => .ok ((), { s with nextPc := v })

@[simp] def raiseExceptionWithInfo {w : Nat} {α : Type}
    (isInt code info : BitVec w) : PlvM w α :=
  fun _ => .error (.exception isInt code info)

@[simp] def raiseException {w : Nat} {α : Type} (isInt code : BitVec w) : PlvM w α :=
  raiseExceptionWithInfo isInt code 0#w

@[simp] def translate {w : Nat} (_at : AccessType) (alignment addr : BitVec w) :
    PlvM w (BitVec w) :=
  fun s =>
    if s.strictAlign && plvUmod addr alignment != 0#w then
      .error (.exception 0#w (zToReg w 4) 0#w)
    else
      .ok (addr, s)

@[simp] def loadBytes {w : Nat} (bytes : Nat) (addr : BitVec w) : PlvM w (BitVec (8 * bytes)) :=
  fun s =>
    match Mem.loadInt s.mem addr bytes with
    | some i => .ok (BitVec.ofInt (8 * bytes) i, s)
    | none => .error (.unmappedMem addr)

@[simp] def storeBytes {w : Nat} (bytes : Nat) (addr : BitVec w) (v : BitVec (8 * bytes)) :
    PlvM w Unit :=
  fun s =>
    match Mem.loadInt s.mem addr bytes with
    | some _ => .ok ((), { s with mem := Mem.storeInt s.mem addr bytes v.toInt })
    | none => .error (.unmappedMem addr)

@[simp] def endCycleNormal {w : Nat} : PlvM w Unit :=
  fun s => .ok ((), { s with pc := s.nextPc, nextPc := s.nextPc + zToReg w 4 })

end PlvM

end PlvRISCV
