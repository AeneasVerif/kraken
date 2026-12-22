module

import Kraken.Attribute
public import Kraken.Layout
meta import Lean.Elab.Deriving.ToExpr

set_option genSizeOf false
set_option genSizeOfSpec false

public section

inductive Width | W8 | W16 | W32 | W64 deriving Repr, Hashable

instance : ToString Width where
  toString | .W8 => "w8" | .W16 => "w16" | .W32 => "w32" | .W64 => "w64"

namespace Width
@[expose, kstep, simp, reducible] def bits : Width → Nat
  | W8 => 8 | W16 => 16 | W32 => 32 | W64 => 64
@[expose, kstep, simp, reducible] def bytes : Width → Nat
  | W8 => 1 | W16 => 2 | W32 => 4 | W64 => 8
@[kstep] abbrev bytesv (w : Width) {n} : BitVec n := BitVec.ofNat n w.bytes
@[kstep] abbrev type (w : Width) : Type := BitVec w.bits
instance {w : Width} : Coe Bool w.type where coe := fun b : Bool => BitVec.ofNat _ b.toNat
end Width

unif_hint (w : Width) where
  w =?= Width.W8 |- Width.type w =?= BitVec 8

unif_hint (w : Width) where
  w =?= Width.W16 |- Width.type w =?= BitVec 16

unif_hint (w : Width) where
  w =?= Width.W32 |- Width.type w =?= BitVec 32

unif_hint (w : Width) where
  w =?= Width.W64 |- Width.type w =?= BitVec 64

inductive AvxWidth | W128 | W256 | W512 deriving Repr, Hashable

instance : ToString AvxWidth where
  toString |.W128 => "w128" | .W256 => "w256" | .W512 => "w512"

namespace AvxWidth
@[expose, simp, reducible] def bits : AvxWidth → Nat
  | W128 => 128 | W256 => 256 | W512 => 512
@[expose, simp, reducible] def bytes : AvxWidth → Nat
  | W128 => 16 | W256 => 32 | W512 => 64
@[expose, simp, reducible] def half (w : AvxWidth) : AvxWidth :=
  AvxWidth.casesOn (motive := fun _ => AvxWidth) w .W128 .W128 .W256
abbrev bytesv (w : AvxWidth) {n} : BitVec n := BitVec.ofNat n w.bytes
abbrev type (w : AvxWidth) : Type := BitVec w.bits
instance {w : AvxWidth} : Coe Bool w.type where coe := fun b : Bool => BitVec.ofNat _ b.toNat
end AvxWidth

unif_hint (w : AvxWidth) where
  w =?= AvxWidth.W128 |- AvxWidth.type w =?= BitVec 128

unif_hint (w : AvxWidth) where
  w =?= AvxWidth.W256 |- AvxWidth.type w =?= BitVec 256

unif_hint (w : AvxWidth) where
  w =?= AvxWidth.W512 |- AvxWidth.type w =?= BitVec 512

inductive RegMm
  | mm0  | mm1  | mm2  | mm3
  | mm4  | mm5  | mm6  | mm7
  | mm8  | mm9  | mm10 | mm11
  | mm12 | mm13 | mm14 | mm15
  | mm16 | mm17 | mm18 | mm19
  | mm20 | mm21 | mm22 | mm23
  | mm24 | mm25 | mm26 | mm27
  | mm28 | mm29 | mm30 | mm31
  deriving Repr, Hashable

inductive Reg64
  | rax | rbx | rcx | rdx
  | rsi | rdi | rsp | rbp
  | r8  | r9  | r10 | r11
  | r12 | r13 | r14 | r15
  deriving Repr, Hashable

inductive Reg : Width → Type
  | low (_ : Reg64) (w : Width) : Reg w
  | ah : Reg .W8 | bh : Reg .W8 | ch : Reg .W8| dh : Reg .W8
  deriving Repr, Hashable

inductive AvxReg : AvxWidth → Type
  | xmm (_ : RegMm) : AvxReg AvxWidth.W128
  | ymm (_ : RegMm) : AvxReg AvxWidth.W256
  | zmm (_ : RegMm) : AvxReg AvxWidth.W512
  deriving Repr, Hashable

@[expose] section
deriving instance DecidableEq for Width, AvxWidth, RegMm, Reg64, Reg, AvxReg
end

abbrev Label := String

inductive ConstExpr
  | label (_ : Label)
  | int64 (_ : Int64)
  | before_current_instruction | after_current_instruction
  | add (_ _ : ConstExpr) | sub (_ _ : ConstExpr)
  -- Careful adding operations here! Need to match overflow behavior of all
  -- assemblers we want compatibility with. We assume oversized literals error;
  -- clang and gcc seem to always use 64-bit arithmetic (MCValue has an int64).
  deriving Repr, Hashable
instance : Coe Label ConstExpr where coe := .label
instance : Coe Int64 ConstExpr where coe := .int64
attribute [coe] ConstExpr.label
attribute [coe] ConstExpr.int64

structure RegW where (w : Width) (reg : Reg w)
  deriving Repr, Hashable

structure AvxRegW where (w : AvxWidth) (reg : AvxReg w)
  deriving Repr, Hashable

-- For address expressions, the width of the register is determined only by the
-- instruction-wide address prefix. Concretely:
-- * movb $2 (%eax) denotes moving a single byte (operand width) into the memory
--   location at the 32-bit address stored in %eax (address width) -- note that
--   there is inference here!
-- * addr32 movb $2 (%rax) means the exact same thing, so the `addr32` prefix
--   acts as an instruction-wide override (at least for Clang; GCC rejects this)
--
-- Note that by doing so, we faithfully model two key things
-- * high byte registers cannot appear within memory operands:
--   test.S:1:11: error: invalid base+index expression
--   movb $2, (%ah)
-- * the operand encoding in the instruction encoding does not actually contain
--   a width -- it's all in the instruction-wide address size, modeled via the
--   `AddressSize` type class, below.
--
-- Implementation-wise, this means that our parser *will* have to do some amount
-- of type inference.
inductive RegOrRip where | reg (_ : Reg64) | rip : RegOrRip
  deriving Repr, Hashable
@[expose] section
deriving instance DecidableEq for RegOrRip
end

structure AddrIndex where
  reg : Reg64
  scale: Width
  deriving Repr, Hashable

structure AddrExpr where
  base : Option RegOrRip
  idx : Option AddrIndex
  disp : ConstExpr := .int64 0
  deriving Repr, Hashable

class AddressSize where address_size : Width
export AddressSize (address_size)

inductive RegOrMem w | reg (r : Reg w) | mem (_ : AddrExpr)
  deriving Repr, Hashable
instance {w} : Coe AddrExpr (RegOrMem w) where coe := RegOrMem.mem
attribute [coe] RegOrMem.mem
instance {w} : Coe (Reg w) (RegOrMem w) where coe := .reg
attribute [coe] RegOrMem.reg
abbrev Dst := RegOrMem

inductive AvxRegOrMem (w : AvxWidth) | avx (r : AvxReg w) | mem (_ : AddrExpr)
  deriving Repr, Hashable
instance {w} : Coe AddrExpr (AvxRegOrMem w) where coe := AvxRegOrMem.mem
attribute [coe] AvxRegOrMem.mem
instance {w} : Coe (AvxReg w) (AvxRegOrMem w) where coe := .avx
attribute [coe] AvxRegOrMem.avx
abbrev AvxDst := AvxRegOrMem

inductive Operand w | regOrMem (_ : RegOrMem w) | imm (v : ConstExpr)
  deriving Repr, Hashable
instance {w} : Coe (RegOrMem w) (Operand w) where coe := .regOrMem
attribute [coe] Operand.regOrMem
instance {w} : Coe ConstExpr (Operand w) where coe := Operand.imm
attribute [coe] Operand.imm
abbrev Operand.reg {w} (r : Reg w) : Operand w := regOrMem (.reg r)
abbrev Operand.mem {w} (m : AddrExpr) : Operand w := regOrMem (.mem m)

inductive CondCode | o | no | c | nc | z | nz | be | a | s | ns | p | np | l | ge | le | g
  deriving Repr, Hashable
@[expose] section
deriving instance DecidableEq for CondCode
end
abbrev CondCode.e := CondCode.z
abbrev CondCode.ne := CondCode.nz
abbrev CondCode.b := CondCode.c
abbrev CondCode.ae := CondCode.nc

inductive ShiftCountExpr | cl | imm8 (v : ConstExpr)
  deriving Repr, Hashable

inductive RelRegOrMem | rel (_ : ConstExpr) | reg (r : Reg .W64) | mem (_ : AddrExpr)
  deriving Repr, Hashable

inductive PrefetchLevel | t0 | t1 | t2 | nta
  deriving Repr, Hashable

@[expose] section
deriving instance DecidableEq for
  ConstExpr, RegW, AvxRegW, AddrIndex, AddrExpr, RegOrMem, AvxRegOrMem,
  Operand, ShiftCountExpr, RelRegOrMem, PrefetchLevel
deriving instance BEq for
  Width, AvxWidth, RegMm, Reg64, Reg, AvxReg, ConstExpr, RegOrRip, AddrIndex,
  AddrExpr, RegOrMem, AvxRegOrMem, Operand, CondCode, ShiftCountExpr,
  RelRegOrMem, PrefetchLevel
end

set_option genInjectivity false

inductive Operation (w : Width)
  -- Data movement
  | mov (_ : Dst w) (src : Operand w)
  | movsx {w'} (_ : Dst w) (src : RegOrMem w') -- {_ : w'.bits < w.bits ∧ w'.bits < 32}
  | movzx {w'} (_ : Dst w) (src : RegOrMem w') -- {_ : w'.bits < w.bits ∧ w'.bits < 32}
  | push (src : Operand w)
  | pop  (_ : Dst w)
  | setcc (_ : CondCode) (_ : Dst w) -- {_ : w = .W8}
  | cmovcc (_ : CondCode) (_ : Reg w) (src : RegOrMem w)
  -- String moves and stores, once or with a `rep` prefix
  | movs (rep : Bool)
  | stos (rep : Bool)
  -- Arithmetic
  | lea (_ : Reg w) (src : AddrExpr) -- {_ : 16 <= w.bits}
  | add  (_ : Dst w) (src : Operand w)
  | adc  (_ : Dst w) (src : Operand w)
  | adcx (_ : Reg w) (src : RegOrMem w) -- {_ : 32 <= w.bits}
  | adox (dst : Reg w) (src : RegOrMem w) -- {_ : 32 <= w.bits}
  | inc  (_ : RegOrMem w)
  | dec  (_ : RegOrMem w)
  | neg  (_ : RegOrMem w)
  | sub  (_ : Dst w) (src : Operand w)
  | sbb  (_ : Dst w) (src : Operand w)
  | cmp  (a : RegOrMem w) (b : Operand w)
  | mul  (src : RegOrMem w)
  | mulx (hi lo : Reg w) (src : RegOrMem w) -- {_ : 32 <= w.bits}
  -- imul1 and imul collectively describe variants of the same
  -- syntax level `imul` instruction, where imul1 is the 1-operand case
  | imul1 (src : RegOrMem w)
  | imul (_ : Option (Dst w)) (src1 : RegOrMem w) (src2 : Operand w)
  | div  (src : RegOrMem w)
  | idiv (src : RegOrMem w)
  | cwd -- {_ : 16 <= w.bits}
  -- Bitwise
  | test (a : RegOrMem w) (b : Operand w)
  | and  (_ : Dst w) (src : Operand w)
  | not  (_ : Dst w)
  | or   (_ : Dst w) (src : Operand w)
  | xor  (_ : Dst w) (src : Operand w)
  | shl  (_ : Dst w) (_ : ShiftCountExpr)
  | shr  (_ : Dst w) (_ : ShiftCountExpr)
  | sar  (_ : Dst w) (_ : ShiftCountExpr)
  | shld (_ : Dst w) (src : Reg w) (_ : ShiftCountExpr) -- {_ : 16 <= w.bits}
  | shrd (_ : Dst w) (src : Reg w) (_ : ShiftCountExpr) -- {_ : 16 <= w.bits}
  | rol  (_ : Dst w) (_ : ShiftCountExpr)
  | ror  (_ : Dst w) (_ : ShiftCountExpr)
  | rcl  (_ : Dst w) (_ : ShiftCountExpr)
  | rcr  (_ : Dst w) (_ : ShiftCountExpr)
  | bswap  (dst : Reg w) -- (_ : w = .W32 ∨ w = .W64)
  | tzcnt (_ : Reg w) (src : RegOrMem w)
  | lzcnt (_ : Reg w) (src : RegOrMem w)
  | bsr (_ : Reg w) (src : RegOrMem w)
  | popcnt (_ : Reg w) (src : RegOrMem w)
  | btc (_ : Dst w) (src : Operand w)
  | xchg (_ : Dst w) (src : Reg w)
  | rorx (_ : Reg w) (src : RegOrMem w) (imm : ConstExpr)
  | shlx (_ : Reg w) (src : RegOrMem w) (cnt : Reg w)
  | shrx (_ : Reg w) (src : RegOrMem w) (cnt : Reg w)
  | sarx (_ : Reg w) (src : RegOrMem w) (cnt : Reg w)
  -- Flag control
  | cld
  | std
  -- Control flow
  | jcc (cc : CondCode) (target : Label)
  | jmp (target : RelRegOrMem)
  | call (target : RelRegOrMem)
  | ret
  | nop (length : Nat)
  -- TODO: optiona third argument, with the caveat that `.align 16,,0` is valid
  -- syntax
  | nopalign (alignment : Nat) (pad : Option Nat)
  | prefetch (hint : PrefetchLevel) (src : AddrExpr)
  deriving Repr, Hashable

inductive OpField (w : Width) where
  | rm (_ : RegOrMem w) | op (_ : Operand w) | reg (_ : Reg w)
  | optRm (_ : Option (RegOrMem w))
  | rmW (w' : Width) (_ : RegOrMem w') | cc (_ : CondCode)
  | bool (_ : Bool) | addr (_ : AddrExpr)
  | shc (_ : ShiftCountExpr) | const (_ : ConstExpr)
  | lbl (_ : Label) | rel (_ : RelRegOrMem)
  | nat (_ : Nat) | optNat (_ : Option Nat) | prf (_ : PrefetchLevel)

@[expose] section
deriving instance DecidableEq for OpField
end

@[expose] def Operation.encode {w : Width} : Operation w → Nat × List (OpField w)
  | .mov a b => (0, [.rm a, .op b])
  | .movsx (w' := w') x0 x1 => (1, [.rm x0, .rmW w' x1])
  | .movzx (w' := w') x0 x1 => (2, [.rm x0, .rmW w' x1])
  | .push a => (3, [.op a])
  | .pop a => (4, [.rm a])
  | .setcc x0 x1 => (5, [.cc x0, .rm x1])
  | .cmovcc x0 x1 x2 => (6, [.cc x0, .reg x1, .rm x2])
  | .movs a => (7, [.bool a])
  | .stos a => (8, [.bool a])
  | .lea a b => (9, [.reg a, .addr b])
  | .add a b => (10, [.rm a, .op b])
  | .adc a b => (11, [.rm a, .op b])
  | .adcx a b => (12, [.reg a, .rm b])
  | .adox a b => (13, [.reg a, .rm b])
  | .inc a => (14, [.rm a])
  | .dec a => (15, [.rm a])
  | .neg a => (16, [.rm a])
  | .sub a b => (17, [.rm a, .op b])
  | .sbb a b => (18, [.rm a, .op b])
  | .cmp a b => (19, [.rm a, .op b])
  | .mul a => (20, [.rm a])
  | .mulx a b c => (21, [.reg a, .reg b, .rm c])
  | .imul1 a => (22, [.rm a])
  | .imul a b c => (23, [.optRm a, .rm b, .op c])
  | .div a => (24, [.rm a])
  | .idiv a => (25, [.rm a])
  | .test a b => (26, [.rm a, .op b])
  | .and a b => (27, [.rm a, .op b])
  | .not a => (28, [.rm a])
  | .or a b => (29, [.rm a, .op b])
  | .xor a b => (30, [.rm a, .op b])
  | .shl a b => (31, [.rm a, .shc b])
  | .shr a b => (32, [.rm a, .shc b])
  | .sar a b => (33, [.rm a, .shc b])
  | .shld a b c => (34, [.rm a, .reg b, .shc c])
  | .shrd a b c => (35, [.rm a, .reg b, .shc c])
  | .rol a b => (36, [.rm a, .shc b])
  | .ror a b => (37, [.rm a, .shc b])
  | .rcl a b => (38, [.rm a, .shc b])
  | .rcr a b => (39, [.rm a, .shc b])
  | .bswap a => (40, [.reg a])
  | .tzcnt a b => (41, [.reg a, .rm b])
  | .lzcnt a b => (42, [.reg a, .rm b])
  | .bsr a b => (43, [.reg a, .rm b])
  | .popcnt a b => (44, [.reg a, .rm b])
  | .btc a b => (45, [.rm a, .op b])
  | .xchg a b => (46, [.rm a, .reg b])
  | .rorx a b c => (47, [.reg a, .rm b, .const c])
  | .shlx a b c => (48, [.reg a, .rm b, .reg c])
  | .shrx a b c => (49, [.reg a, .rm b, .reg c])
  | .sarx a b c => (50, [.reg a, .rm b, .reg c])
  | .cld => (51, [])
  | .std => (52, [])
  | .jcc x0 x1 => (53, [.cc x0, .lbl x1])
  | .jmp a => (54, [.rel a])
  | .call a => (55, [.rel a])
  | .ret => (56, [])
  | .nop a => (57, [.nat a])
  | .nopalign a b => (58, [.nat a, .optNat b])
  | .prefetch a b => (59, [.prf a, .addr b])
  | .cwd => (60, [])

private noncomputable def Operation.decoders {w : Width} :
    List (List (OpField w) → Option (Operation w)) := [
  fun | [.rm a, .op b] => some (.mov a b) | _ => none,
  fun | [.rm a, .rmW _ b] => some (.movsx a b) | _ => none,
  fun | [.rm a, .rmW _ b] => some (.movzx a b) | _ => none,
  fun | [.op a] => some (.push a) | _ => none,
  fun | [.rm a] => some (.pop a) | _ => none,
  fun | [.cc x0, .rm x1] => some (.setcc x0 x1) | _ => none,
  fun | [.cc x0, .reg x1, .rm x2] => some (.cmovcc x0 x1 x2) | _ => none,
  fun | [.bool a] => some (.movs a) | _ => none,
  fun | [.bool a] => some (.stos a) | _ => none,
  fun | [.reg a, .addr b] => some (.lea a b) | _ => none,
  fun | [.rm a, .op b] => some (.add a b) | _ => none,
  fun | [.rm a, .op b] => some (.adc a b) | _ => none,
  fun | [.reg a, .rm b] => some (.adcx a b) | _ => none,
  fun | [.reg a, .rm b] => some (.adox a b) | _ => none,
  fun | [.rm a] => some (.inc a) | _ => none,
  fun | [.rm a] => some (.dec a) | _ => none,
  fun | [.rm a] => some (.neg a) | _ => none,
  fun | [.rm a, .op b] => some (.sub a b) | _ => none,
  fun | [.rm a, .op b] => some (.sbb a b) | _ => none,
  fun | [.rm a, .op b] => some (.cmp a b) | _ => none,
  fun | [.rm a] => some (.mul a) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.mulx a b c) | _ => none,
  fun | [.rm a] => some (.imul1 a) | _ => none,
  fun | [.optRm a, .rm b, .op c] => some (.imul a b c) | _ => none,
  fun | [.rm a] => some (.div a) | _ => none,
  fun | [.rm a] => some (.idiv a) | _ => none,
  fun | [.rm a, .op b] => some (.test a b) | _ => none,
  fun | [.rm a, .op b] => some (.and a b) | _ => none,
  fun | [.rm a] => some (.not a) | _ => none,
  fun | [.rm a, .op b] => some (.or a b) | _ => none,
  fun | [.rm a, .op b] => some (.xor a b) | _ => none,
  fun | [.rm a, .shc b] => some (.shl a b) | _ => none,
  fun | [.rm a, .shc b] => some (.shr a b) | _ => none,
  fun | [.rm a, .shc b] => some (.sar a b) | _ => none,
  fun | [.rm a, .reg b, .shc c] => some (.shld a b c) | _ => none,
  fun | [.rm a, .reg b, .shc c] => some (.shrd a b c) | _ => none,
  fun | [.rm a, .shc b] => some (.rol a b) | _ => none,
  fun | [.rm a, .shc b] => some (.ror a b) | _ => none,
  fun | [.rm a, .shc b] => some (.rcl a b) | _ => none,
  fun | [.rm a, .shc b] => some (.rcr a b) | _ => none,
  fun | [.reg a] => some (.bswap a) | _ => none,
  fun | [.reg a, .rm b] => some (.tzcnt a b) | _ => none,
  fun | [.reg a, .rm b] => some (.lzcnt a b) | _ => none,
  fun | [.reg a, .rm b] => some (.bsr a b) | _ => none,
  fun | [.reg a, .rm b] => some (.popcnt a b) | _ => none,
  fun | [.rm a, .op b] => some (.btc a b) | _ => none,
  fun | [.rm a, .reg b] => some (.xchg a b) | _ => none,
  fun | [.reg a, .rm b, .const c] => some (.rorx a b c) | _ => none,
  fun | [.reg a, .rm b, .reg c] => some (.shlx a b c) | _ => none,
  fun | [.reg a, .rm b, .reg c] => some (.shrx a b c) | _ => none,
  fun | [.reg a, .rm b, .reg c] => some (.sarx a b c) | _ => none,
  fun | [] => some (.cld) | _ => none,
  fun | [] => some (.std) | _ => none,
  fun | [.cc x0, .lbl x1] => some (.jcc x0 x1) | _ => none,
  fun | [.rel a] => some (.jmp a) | _ => none,
  fun | [.rel a] => some (.call a) | _ => none,
  fun | [] => some (.ret) | _ => none,
  fun | [.nat a] => some (.nop a) | _ => none,
  fun | [.nat a, .optNat b] => some (.nopalign a b) | _ => none,
  fun | [.prf a, .addr b] => some (.prefetch a b) | _ => none,
  fun | [] => some (.cwd) | _ => none
]

private noncomputable def Operation.decode {w : Width} (p : Nat × List (OpField w)) :
    Option (Operation w) :=
  match (Operation.decoders (w := w))[p.1]? with | some f => f p.2 | none => none

private theorem Operation.decode_encode {w : Width} (op : Operation w) :
    Operation.decode (Operation.encode op) = some op := by
  cases op <;> rfl

theorem Operation.encode_injective {w : Width} {a b : Operation w}
    (h : Operation.encode a = Operation.encode b) : a = b := by
  have h' := congrArg Operation.decode h
  rw [Operation.decode_encode, Operation.decode_encode] at h'
  exact Option.some.inj h'

@[expose] def Operation.decEq {w : Width} : DecidableEq (Operation w) := fun a b =>
  if h : Operation.encode a = Operation.encode b then
    isTrue (Operation.encode_injective h)
  else
    isFalse (fun hab => h (congrArg Operation.encode hab))

instance {w : Width} : DecidableEq (Operation w) := Operation.decEq

-- The non-v* variants take SSE registers only.
-- TODO: AVX512 extensions (write-masking, ...)
inductive AvxOperation (w : AvxWidth)
  | movups (_ : AvxDst w) (src : AvxRegOrMem w)
  | vmovups (_ : AvxDst w) (src : AvxRegOrMem w)
  | movaps (_ : AvxDst w) (src : AvxRegOrMem w)
  | vmovaps (_ : AvxDst w) (src : AvxRegOrMem w)
  | vmovdqa (_ : AvxDst w) (src : AvxRegOrMem w)
  | subps (_ : AvxDst w) (src : AvxRegOrMem w)
  | addps (_ : AvxDst w) (src : AvxRegOrMem w)
  -- SSE2, SSSE3, and SSE4.1 integer operations
  | movdqu (_ : AvxDst w) (src : AvxRegOrMem w)
  | movdqa (_ : AvxDst w) (src : AvxRegOrMem w)
  | paddd (_ : AvxDst w) (src : AvxRegOrMem w)
  | pshufb (_ : AvxDst w) (src : AvxRegOrMem w)
  | pshufd (_ : AvxDst w) (src : AvxRegOrMem w) (imm : ConstExpr)
  | palignr (_ : AvxDst w) (src : AvxRegOrMem w) (imm : ConstExpr)
  | pblendw (_ : AvxDst w) (src : AvxRegOrMem w) (imm : ConstExpr)
  -- VEX moves, which clear every bit above what they write
  | vmovdqu (_ : AvxDst w) (src : AvxRegOrMem w)
  -- `vmovd` when `n` is 32 bits, `vmovq` when it is 64
  | vmovIn (n : Width) (_ : AvxReg w) (src : RegOrMem n)
  | vmovOut (n : Width) (_ : Dst n) (src : AvxReg w)
  | vmovq (_ : AvxReg w) (src : AvxReg w)
  | vzeroupper
  -- SHA extensions
  | sha256rnds2 (_ : AvxDst .W128) (src : AvxRegOrMem .W128)  -- reads xmm0 implicitly
  | sha256msg1 (_ : AvxDst .W128) (src : AvxRegOrMem .W128)
  | sha256msg2 (_ : AvxDst .W128) (src : AvxRegOrMem .W128)
  -- AVX-512 integer operations, without write-masking
  | vmovdqu32 (_ : AvxDst w) (src : AvxRegOrMem w)
  | vmovdqa32 (_ : AvxDst w) (src : AvxRegOrMem w)
  | vpaddd (_ : AvxDst w) (src1 src2 : AvxRegOrMem w)
  | vprord (_ : AvxDst w) (src : AvxRegOrMem w) (imm : ConstExpr)
  | vpsrld (_ : AvxDst w) (src : AvxRegOrMem w) (imm : ConstExpr)
  | vpternlogd (_ : AvxDst w) (src2 src3 : AvxRegOrMem w) (imm : ConstExpr)
  | vpshufb (_ : AvxDst w) (src1 src2 : AvxRegOrMem w)
  | vshufps (_ : AvxDst w) (src1 src2 : AvxRegOrMem w) (imm : ConstExpr)
  | vpermi2q (_ : AvxDst w) (src1 src2 : AvxRegOrMem w)
  | vpermi2d (_ : AvxDst w) (src1 src2 : AvxRegOrMem w)
  | vinserti64x4 (_ : AvxDst w) (src1 : AvxRegOrMem w) (src2 : AvxRegOrMem .W256) (imm : ConstExpr)
  -- AVX / FMA3 scalar IEEE-754 binary64 (f64) operations (VEX128)
  | vaddsd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vsubsd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vmulsd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vdivsd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vsqrtsd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vfmadd231sd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vucomisd (src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vcvtsi2sd (n : Width) (dst src1 : AvxReg w) (src2 : RegOrMem n)
  | vcvttsd2si (n : Width) (dst : Reg n) (src : AvxRegOrMem w)
  -- AVX / AVX2 packed bitwise & shift operations (VEX128 / VEX256)
  | vpand (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vpxor (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vpcmpeqd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vpsrlq (dst src : AvxReg w) (imm : ConstExpr)
  | vpsllq (dst src : AvxReg w) (imm : ConstExpr)
  -- AVX / AVX2 / FMA3 packed IEEE-754 binary64 (f64) operations (VEX128 / VEX256)
  | vaddpd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vsubpd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vmulpd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vfmadd231pd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vbroadcastsd (dst : AvxReg w) (src : AvxRegOrMem .W128)
  | vcvtps2pd (dst : AvxReg w)
      (src : AvxRegOrMem (AvxWidth.casesOn (motive := fun _ => AvxWidth) w .W128 .W128 .W256))
  | vunpcklpd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vunpckhpd (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vinsertf128 (dst src1 : AvxReg w) (src2 : AvxRegOrMem .W128) (imm : ConstExpr)
  | vextractf128 (dst : AvxDst .W128) (src : AvxReg w) (imm : ConstExpr)
  -- AVX-512F 512-bit packed f64 & 64-bit bitwise operations (EVEX)
  | vmovupd (dst : AvxDst w) (src : AvxRegOrMem w)
  | vpandq (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vpxorq (dst src1 : AvxReg w) (src2 : AvxRegOrMem w)
  | vinsertf64x4 (dst src1 : AvxReg w) (src2 : AvxRegOrMem .W256) (imm : ConstExpr)
  | vextractf64x4 (dst : AvxDst .W256) (src : AvxReg w) (imm : ConstExpr)
  deriving Repr, Hashable

inductive AvxField (w : AvxWidth) where
  | rm (_ : AvxRegOrMem w) | reg (_ : AvxReg w) | const (_ : ConstExpr)
  | rm128 (_ : AvxRegOrMem .W128) | rm256 (_ : AvxRegOrMem .W256)
  | rmW (n : Width) (_ : RegOrMem n) | regW (n : Width) (_ : Reg n)

@[expose] section
deriving instance DecidableEq for AvxField
end

@[expose] def AvxOperation.encode {w : AvxWidth} : AvxOperation w → Nat × List (AvxField w)
  | .movups a b => (0, [.rm a, .rm b])
  | .vmovups a b => (1, [.rm a, .rm b])
  | .movaps a b => (2, [.rm a, .rm b])
  | .vmovaps a b => (3, [.rm a, .rm b])
  | .vmovdqa a b => (4, [.rm a, .rm b])
  | .subps a b => (5, [.rm a, .rm b])
  | .addps a b => (6, [.rm a, .rm b])
  | .movdqu a b => (7, [.rm a, .rm b])
  | .movdqa a b => (8, [.rm a, .rm b])
  | .paddd a b => (9, [.rm a, .rm b])
  | .pshufb a b => (10, [.rm a, .rm b])
  | .pshufd a b c => (11, [.rm a, .rm b, .const c])
  | .palignr a b c => (12, [.rm a, .rm b, .const c])
  | .pblendw a b c => (13, [.rm a, .rm b, .const c])
  | .vmovdqu a b => (14, [.rm a, .rm b])
  | .vmovIn n a b => (15, [.reg a, .rmW n b])
  | .vmovOut n a b => (16, [.rmW n a, .reg b])
  | .vmovq a b => (17, [.reg a, .reg b])
  | .vzeroupper => (18, [])
  | .sha256rnds2 a b => (19, [.rm128 a, .rm128 b])
  | .sha256msg1 a b => (20, [.rm128 a, .rm128 b])
  | .sha256msg2 a b => (21, [.rm128 a, .rm128 b])
  | .vmovdqu32 a b => (22, [.rm a, .rm b])
  | .vmovdqa32 a b => (23, [.rm a, .rm b])
  | .vpaddd a b c => (24, [.rm a, .rm b, .rm c])
  | .vprord a b c => (25, [.rm a, .rm b, .const c])
  | .vpsrld a b c => (26, [.rm a, .rm b, .const c])
  | .vpternlogd a b c d => (27, [.rm a, .rm b, .rm c, .const d])
  | .vpshufb a b c => (28, [.rm a, .rm b, .rm c])
  | .vshufps a b c d => (29, [.rm a, .rm b, .rm c, .const d])
  | .vpermi2q a b c => (30, [.rm a, .rm b, .rm c])
  | .vpermi2d a b c => (31, [.rm a, .rm b, .rm c])
  | .vinserti64x4 a b c d => (32, [.rm a, .rm b, .rm256 c, .const d])
  | .vaddsd a b c => (33, [.reg a, .reg b, .rm c])
  | .vsubsd a b c => (34, [.reg a, .reg b, .rm c])
  | .vmulsd a b c => (35, [.reg a, .reg b, .rm c])
  | .vdivsd a b c => (36, [.reg a, .reg b, .rm c])
  | .vsqrtsd a b c => (37, [.reg a, .reg b, .rm c])
  | .vfmadd231sd a b c => (38, [.reg a, .reg b, .rm c])
  | .vucomisd a b => (39, [.reg a, .rm b])
  | .vcvtsi2sd n a b c => (40, [.reg a, .reg b, .rmW n c])
  | .vcvttsd2si n a b => (41, [.regW n a, .rm b])
  | .vpand a b c => (42, [.reg a, .reg b, .rm c])
  | .vpxor a b c => (43, [.reg a, .reg b, .rm c])
  | .vpcmpeqd a b c => (44, [.reg a, .reg b, .rm c])
  | .vpsrlq a b c => (45, [.reg a, .reg b, .const c])
  | .vpsllq a b c => (46, [.reg a, .reg b, .const c])
  | .vaddpd a b c => (47, [.reg a, .reg b, .rm c])
  | .vsubpd a b c => (48, [.reg a, .reg b, .rm c])
  | .vmulpd a b c => (49, [.reg a, .reg b, .rm c])
  | .vfmadd231pd a b c => (50, [.reg a, .reg b, .rm c])
  | .vbroadcastsd a b => (51, [.reg a, .rm128 b])
  | .vunpcklpd a b c => (52, [.reg a, .reg b, .rm c])
  | .vunpckhpd a b c => (53, [.reg a, .reg b, .rm c])
  | .vinsertf128 a b c d => (54, [.reg a, .reg b, .rm128 c, .const d])
  | .vextractf128 a b c => (55, [.rm128 a, .reg b, .const c])
  | .vmovupd a b => (56, [.rm a, .rm b])
  | .vpandq a b c => (57, [.reg a, .reg b, .rm c])
  | .vpxorq a b c => (58, [.reg a, .reg b, .rm c])
  | .vinsertf64x4 a b c d => (59, [.reg a, .reg b, .rm256 c, .const d])
  | .vextractf64x4 a b c => (60, [.rm256 a, .reg b, .const c])
  | .vcvtps2pd a b => (61, [.reg a, match w, b with
    | .W128, b => .rm128 b | .W256, b => .rm128 b | .W512, b => .rm256 b])

private noncomputable def AvxOperation.decoders {w : AvxWidth} :
    List (List (AvxField w) → Option (AvxOperation w)) := [
  fun | [.rm a, .rm b] => some (.movups a b) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovups a b) | _ => none,
  fun | [.rm a, .rm b] => some (.movaps a b) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovaps a b) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovdqa a b) | _ => none,
  fun | [.rm a, .rm b] => some (.subps a b) | _ => none,
  fun | [.rm a, .rm b] => some (.addps a b) | _ => none,
  fun | [.rm a, .rm b] => some (.movdqu a b) | _ => none,
  fun | [.rm a, .rm b] => some (.movdqa a b) | _ => none,
  fun | [.rm a, .rm b] => some (.paddd a b) | _ => none,
  fun | [.rm a, .rm b] => some (.pshufb a b) | _ => none,
  fun | [.rm a, .rm b, .const c] => some (.pshufd a b c) | _ => none,
  fun | [.rm a, .rm b, .const c] => some (.palignr a b c) | _ => none,
  fun | [.rm a, .rm b, .const c] => some (.pblendw a b c) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovdqu a b) | _ => none,
  fun | [.reg a, .rmW n b] => some (.vmovIn n a b) | _ => none,
  fun | [.rmW n a, .reg b] => some (.vmovOut n a b) | _ => none,
  fun | [.reg a, .reg b] => some (.vmovq a b) | _ => none,
  fun | [] => some (.vzeroupper) | _ => none,
  fun | [.rm128 a, .rm128 b] => some (.sha256rnds2 a b) | _ => none,
  fun | [.rm128 a, .rm128 b] => some (.sha256msg1 a b) | _ => none,
  fun | [.rm128 a, .rm128 b] => some (.sha256msg2 a b) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovdqu32 a b) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovdqa32 a b) | _ => none,
  fun | [.rm a, .rm b, .rm c] => some (.vpaddd a b c) | _ => none,
  fun | [.rm a, .rm b, .const c] => some (.vprord a b c) | _ => none,
  fun | [.rm a, .rm b, .const c] => some (.vpsrld a b c) | _ => none,
  fun | [.rm a, .rm b, .rm c, .const d] => some (.vpternlogd a b c d) | _ => none,
  fun | [.rm a, .rm b, .rm c] => some (.vpshufb a b c) | _ => none,
  fun | [.rm a, .rm b, .rm c, .const d] => some (.vshufps a b c d) | _ => none,
  fun | [.rm a, .rm b, .rm c] => some (.vpermi2q a b c) | _ => none,
  fun | [.rm a, .rm b, .rm c] => some (.vpermi2d a b c) | _ => none,
  fun | [.rm a, .rm b, .rm256 c, .const d] => some (.vinserti64x4 a b c d) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vaddsd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vsubsd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vmulsd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vdivsd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vsqrtsd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vfmadd231sd a b c) | _ => none,
  fun | [.reg a, .rm b] => some (.vucomisd a b) | _ => none,
  fun | [.reg a, .reg b, .rmW n c] => some (.vcvtsi2sd n a b c) | _ => none,
  fun | [.regW n a, .rm b] => some (.vcvttsd2si n a b) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vpand a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vpxor a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vpcmpeqd a b c) | _ => none,
  fun | [.reg a, .reg b, .const c] => some (.vpsrlq a b c) | _ => none,
  fun | [.reg a, .reg b, .const c] => some (.vpsllq a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vaddpd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vsubpd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vmulpd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vfmadd231pd a b c) | _ => none,
  fun | [.reg a, .rm128 b] => some (.vbroadcastsd a b) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vunpcklpd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vunpckhpd a b c) | _ => none,
  fun | [.reg a, .reg b, .rm128 c, .const d] => some (.vinsertf128 a b c d) | _ => none,
  fun | [.rm128 a, .reg b, .const c] => some (.vextractf128 a b c) | _ => none,
  fun | [.rm a, .rm b] => some (.vmovupd a b) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vpandq a b c) | _ => none,
  fun | [.reg a, .reg b, .rm c] => some (.vpxorq a b c) | _ => none,
  fun | [.reg a, .reg b, .rm256 c, .const d] => some (.vinsertf64x4 a b c d) | _ => none,
  fun | [.rm256 a, .reg b, .const c] => some (.vextractf64x4 a b c) | _ => none,
  match w with
  | .W128 => fun | [.reg a, .rm128 b] => some (.vcvtps2pd a b) | _ => none
  | .W256 => fun | [.reg a, .rm128 b] => some (.vcvtps2pd a b) | _ => none
  | .W512 => fun | [.reg a, .rm256 b] => some (.vcvtps2pd a b) | _ => none
]

private noncomputable def AvxOperation.decode {w : AvxWidth} (p : Nat × List (AvxField w)) :
    Option (AvxOperation w) :=
  match (AvxOperation.decoders (w := w))[p.1]? with | some f => f p.2 | none => none

private theorem AvxOperation.decode_encode {w : AvxWidth} (op : AvxOperation w) :
    AvxOperation.decode (AvxOperation.encode op) = some op := by
  cases op <;> try rfl
  cases w <;> rfl

theorem AvxOperation.encode_injective {w : AvxWidth} {a b : AvxOperation w}
    (h : AvxOperation.encode a = AvxOperation.encode b) : a = b := by
  have h' := congrArg AvxOperation.decode h
  rw [AvxOperation.decode_encode, AvxOperation.decode_encode] at h'
  exact Option.some.inj h'

@[expose] def AvxOperation.decEq {w : AvxWidth} : DecidableEq (AvxOperation w) := fun a b =>
  if h : AvxOperation.encode a = AvxOperation.encode b then
    isTrue (AvxOperation.encode_injective h)
  else
    isFalse (fun hab => h (congrArg AvxOperation.encode hab))

instance {w : AvxWidth} : DecidableEq (AvxOperation w) := AvxOperation.decEq

inductive Instr
  | regular (address_size : Width) (operation_size : Width) (operation : Operation operation_size)
  | avx (address_size : Width) (operation_size : AvxWidth) (operation : AvxOperation operation_size)
  deriving Repr, Hashable

@[expose] section
deriving instance DecidableEq for Instr
end

instance [AddressSize] {w : Width} : CoeOut (Operation w) Instr where
  coe op := Instr.regular address_size w op

instance [AddressSize] {w : AvxWidth} : CoeOut (AvxOperation w) Instr where
  coe op := Instr.avx address_size w op

abbrev Directive := Kraken.Directive Instr ConstExpr

abbrev Program := List Directive

abbrev Executable := Kraken.Executable Instr ConstExpr

namespace Reg
@[match_pattern] abbrev rax := low .rax .W64
@[match_pattern] abbrev rbx := low .rbx .W64
@[match_pattern] abbrev rcx := low .rcx .W64
@[match_pattern] abbrev rdx := low .rdx .W64
@[match_pattern] abbrev rsi := low .rsi .W64
@[match_pattern] abbrev rdi := low .rdi .W64
@[match_pattern] abbrev rsp := low .rsp .W64
@[match_pattern] abbrev rbp := low .rbp .W64
@[match_pattern] abbrev r8  := low .r8  .W64
@[match_pattern] abbrev r9  := low .r9  .W64
@[match_pattern] abbrev r10 := low .r10 .W64
@[match_pattern] abbrev r11 := low .r11 .W64
@[match_pattern] abbrev r12 := low .r12 .W64
@[match_pattern] abbrev r13 := low .r13 .W64
@[match_pattern] abbrev r14 := low .r14 .W64
@[match_pattern] abbrev r15 := low .r15 .W64

@[match_pattern] abbrev eax  := low .rax .W32
@[match_pattern] abbrev ebx  := low .rbx .W32
@[match_pattern] abbrev ecx  := low .rcx .W32
@[match_pattern] abbrev edx  := low .rdx .W32
@[match_pattern] abbrev esi  := low .rsi .W32
@[match_pattern] abbrev edi  := low .rdi .W32
@[match_pattern] abbrev esp  := low .rsp .W32
@[match_pattern] abbrev ebp  := low .rbp .W32
@[match_pattern] abbrev r8d  := low .r8  .W32
@[match_pattern] abbrev r9d  := low .r9  .W32
@[match_pattern] abbrev r10d := low .r10 .W32
@[match_pattern] abbrev r11d := low .r11 .W32
@[match_pattern] abbrev r12d := low .r12 .W32
@[match_pattern] abbrev r13d := low .r13 .W32
@[match_pattern] abbrev r14d := low .r14 .W32
@[match_pattern] abbrev r15d := low .r15 .W32

@[match_pattern] abbrev ax   := low .rax .W16
@[match_pattern] abbrev bx   := low .rbx .W16
@[match_pattern] abbrev cx   := low .rcx .W16
@[match_pattern] abbrev dx   := low .rdx .W16
@[match_pattern] abbrev si   := low .rsi .W16
@[match_pattern] abbrev di   := low .rdi .W16
@[match_pattern] abbrev sp   := low .rsp .W16
@[match_pattern] abbrev bp   := low .rbp .W16
@[match_pattern] abbrev r8w  := low .r8  .W16
@[match_pattern] abbrev r9w  := low .r9  .W16
@[match_pattern] abbrev r10w := low .r10 .W16
@[match_pattern] abbrev r11w := low .r11 .W16
@[match_pattern] abbrev r12w := low .r12 .W16
@[match_pattern] abbrev r13w := low .r13 .W16
@[match_pattern] abbrev r14w := low .r14 .W16
@[match_pattern] abbrev r15w := low .r15 .W16

@[match_pattern] abbrev al   := low .rax .W8
@[match_pattern] abbrev bl   := low .rbx .W8
@[match_pattern] abbrev cl   := low .rcx .W8
@[match_pattern] abbrev dl   := low .rdx .W8
@[match_pattern] abbrev sil  := low .rsi .W8
@[match_pattern] abbrev dil  := low .rdi .W8
@[match_pattern] abbrev spl  := low .rsp .W8
@[match_pattern] abbrev bpl  := low .rbp .W8
@[match_pattern] abbrev r8b  := low .r8  .W8
@[match_pattern] abbrev r9b  := low .r9  .W8
@[match_pattern] abbrev r10b := low .r10 .W8
@[match_pattern] abbrev r11b := low .r11 .W8
@[match_pattern] abbrev r12b := low .r12 .W8
@[match_pattern] abbrev r13b := low .r13 .W8
@[match_pattern] abbrev r14b := low .r14 .W8
@[match_pattern] abbrev r15b := low .r15 .W8
end Reg

end

public meta section

deriving instance Lean.ToExpr for Width
deriving instance Lean.ToExpr for AvxWidth
deriving instance Lean.ToExpr for RegMm
deriving instance Lean.ToExpr for Reg64
deriving instance Lean.ToExpr for Reg
deriving instance Lean.ToExpr for AvxReg
deriving instance Lean.ToExpr for ConstExpr
deriving instance Lean.ToExpr for RegW
deriving instance Lean.ToExpr for AvxRegW
deriving instance Lean.ToExpr for RegOrRip
deriving instance Lean.ToExpr for AddrIndex
deriving instance Lean.ToExpr for AddrExpr
deriving instance Lean.ToExpr for RegOrMem
deriving instance Lean.ToExpr for AvxRegOrMem
deriving instance Lean.ToExpr for Operand
deriving instance Lean.ToExpr for CondCode
deriving instance Lean.ToExpr for ShiftCountExpr
deriving instance Lean.ToExpr for RelRegOrMem
deriving instance Lean.ToExpr for PrefetchLevel
deriving instance Lean.ToExpr for Operation
deriving instance Lean.ToExpr for AvxOperation
deriving instance Lean.ToExpr for Instr

end
