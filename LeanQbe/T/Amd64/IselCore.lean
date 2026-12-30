module

public import LeanQbe.T.Amd64.Base
public import LeanQbe.T.Amd64.IselZero
public import LeanQbe.T.CleanCode

/-!
# Typed x64 Scalar Instruction Selection

Implements `x64Gpr : GprIsa Reg64 RegMm CondCode Directive` over `LeanQbe.T.Amd64.Base` (`x64Mach`,
`x64Scratch := [.r10, .r11]`, `x64CondReads`, `x64NegCond`):

* `x64SupportsScalarOp`: kernel-`rfl`-safe 1-for-1 `Bool` gate covering:
  - `[8, 16, 32, 64]`: `copy/add/sub/mul/neg/and/or/xor/not`, `shl/lshr/ashr/rotl/rotr` (with
    BMI2 flag-free `shlx`/`shrx`/`sarx` and immediate `rorx` at `32`/`64`),
    `clz/cls/ctz/popcnt` (`lzcnt`/`tzcnt`/`popcnt` with `8`/`16`-to-`32` widening),
    `ofBool`, `udiv/sdiv/urem/srem`, `cmp` (both `.flag` and `.gpr`), `select` (`.flag`, `.gpr`,
    and `.imm`, branchless via `cmovcc`), `zext/sext/trunc/bitcast`, and `.bool`
    `copy/and/or/xor/not`.
  - `[16, 32, 64]`: `bswap` (`rolw $8`, `bswapl`, `bswapq`).
  - `[32, 64]`: `addc` (`.default` `adc`, `.adcx` `adcx`, `.adox` `adox`), `subb` (`sbb`),
    `umulw` (`.default` `mul`, `.mulxFast` `mulx`), `smulw` (`imul1`),
    `fshl`/`fshr` (`shld`/`shrd`).
* Supports `VariantHint.disp` (`lea disp(%rb), %rd`), `VariantHint.decInc` (`dec`/`inc` preserving
  `CF`), 2-address ALU fast paths, immediate shifts/ALU/cmp, and `[base]`/`[base+disp]`/`imm`
  `load`/`store`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

public section

namespace LeanQbe.T.Amd64

/-! ## 1. Width, register, immediate, and addressing helpers -/

/-- Supported scalar bit widths (`[8, 16, 32, 64]`). -/
@[expose] def x64BitWidths : List Nat := [8, 16, 32, 64]

/-- Supported multi-word/carry bit widths (`[32, 64]`). -/
@[expose] def x64WideWidths : List Nat := [32, 64]

/-- Dispatch a dependent family `F n` across supported Kraken widths `{8, 16, 32, 64}`. -/
@[expose] def withWidth {F : Nat → Type} {α : Type} (n : Nat) (x : F n)
    (k : (w : Width) → F w.bits → Option α) : Option α :=
  match n, x with
  | 8,  x => k .W8  x
  | 16, x => k .W16 x
  | 32, x => k .W32 x
  | 64, x => k .W64 x
  | _,  _ => none

/-- Dispatch a dependent family `F n` across wide widths `{32, 64}`. -/
@[expose] def withWideWidth {F : Nat → Type} {α : Type} (n : Nat) (x : F n)
    (k : (w : Width) → F w.bits → Option α) : Option α :=
  match n, x with
  | 32, x => k .W32 x
  | 64, x => k .W64 x
  | _,  _ => none

/-- Width-indexed register view of `r`. -/
@[expose] def regW (w : Width) (r : Reg64) : Reg w :=
  Width.casesOn (motive := fun w => Reg w) w (b8 r) (h16 r) (d r) (q r)

/-- `mov %rs, %rd` (64-bit) instruction. -/
abbrev movI (rd rs : Reg64) : Instr :=
  x64InsI .W64 (.mov (.reg (q rd)) (.reg (q rs)))

/-- `movl %rs32, %rd32` instruction (zero-extends to 64 bits). -/
abbrev movlI (rd rs : Reg64) : Instr :=
  x64InsI .W32 (.mov (.reg (d rd)) (.reg (d rs)))

/-- Register-to-register move (`movl` for `8`/`16`/`32`-bit 0-cycle rename, `movq` for `64`). -/
abbrev movWI (w : Width) (rd rs : Reg64) : Instr :=
  match w with
  | .W64 => movI rd rs
  | _    => movlI rd rs

/-- Zero-extending register-to-register move (`movzbl`/`movzwl`/`movl`/`movq`) instruction. -/
abbrev movzxWI (w : Width) (rd rs : Reg64) : Instr :=
  match w with
  | .W8  => x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rs)))
  | .W16 => x64InsI .W32 (.movzx (.reg (d rd)) (.reg (h16 rs)))
  | .W32 => movlI rd rs
  | .W64 => movI rd rs

/-- Width-indexed 64-bit-addressed directive wrapper. -/
@[expose] def insW (w : Width) (op : Operation w) : Directive := .instr (x64InsI w op)

/-- `mov %rs, %rd` (64-bit). -/
@[expose] def movD (rd rs : Reg64) : Directive := .instr (movI rd rs)

/-- `movl %rs32, %rd32` (zero-extends to 64 bits). -/
@[expose] def movlD (rd rs : Reg64) : Directive := .instr (movlI rd rs)

/-- `mov $c, %rd` (full 64-bit immediate, preserves all status flags). -/
@[expose] def moviD (rd : Reg64) (c : BitVec 64) : Directive := .instr (moviI rd c)

/-- Register-to-register move (`movl`/`movq`) matching `movWI`. -/
@[expose] def movW (w : Width) (rd rs : Reg64) : Directive := .instr (movWI w rd rs)

/-- Zero-extending register-to-register move (`movzbl`/`movzwl`/`movl`/`movq`). -/
@[expose] def movzxW (w : Width) (rd rs : Reg64) : Directive := .instr (movzxWI w rd rs)

/-- Whether `c` fits in a sign-extended 32-bit immediate. -/
@[expose] def fitsImm32 (c : BitVec 64) : Bool :=
  (c.truncate 32).signExtend 64 == c

/-- `Operand` encoding `c : BitVec w.bits` at width `w` (`w ≠ .W64` or `fitsImm32 c`). -/
@[expose] def immBitsOp (w : Width) (c : BitVec w.bits) : Operand w :=
  .imm (.int64 (Int64.ofBitVec (c.signExtend 64)))

/-- Load a scalar `.bits w.bits` `PArg` into `rd` at width `w`, preserving status flags. -/
@[expose] def argToBitsI (w : Width) (rd : Reg64)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) : Option Instr :=
  PArg.casesOn (motive := fun t _ => (Val t → Option Instr) → Option Instr) pa
    (fun rs _ => some (movWI w rd rs)) (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some (moviI rd (c.setWidth 64))

/-- `setcc cc %rd_b` instruction sequence (preserves status flags; leaves bits `8..63` intact). -/
@[expose] def setccOnlyIns (rd : Reg64) (cc : CondCode) : List Instr :=
  [x64InsI .W8 (.setcc cc (.reg (b8 rd)))]

/-- `setcc cc %rd_b` (preserves all status flags). -/
@[expose] def setccOnly (rd : Reg64) (cc : CondCode) : List Directive :=
  emitClean (setccOnlyIns rd cc)

/-- `setcc cc %rd_b; movzbl %rd_b, %rd_d` instruction sequence (preserves all status flags). -/
@[expose] def setccMoveIns (rd : Reg64) (cc : CondCode) : List Instr :=
  [x64InsI .W8 (.setcc cc (.reg (b8 rd))), x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rd)))]

/-- `setcc cc %rd_b; movzbl %rd_b, %rd_d` (preserves all status flags). -/
@[expose] def setccMove (rd : Reg64) (cc : CondCode) : List Directive :=
  emitClean (setccMoveIns rd cc)

/-- Materialize `.bool` `PArg` into low 8 bits of `rd` (`0#8` or `1#8`), preserving flags. -/
@[expose] def boolArgTo8I (rd : Reg64) (pa : PArg Reg64 RegMm CondCode .bool) : Option Instr :=
  PArg.casesOn (motive := fun t _ => (Val t → Option Instr) → Option Instr) pa
    (fun rs _ => some (x64InsI .W8 (.mov (.reg (b8 rd)) (.reg (b8 rs)))))
    (fun _ _ => none)
    (fun cc _ => some (x64InsI .W8 (.setcc cc (.reg (b8 rd)))))
    (fun b kk => kk b) fun b => some (moviI rd (BitVec.ofNat 64 b.toNat))

/-- SIB scaled-index memory operand without base `[ri * scale + off]`. -/
abbrev atIdx (ri : Reg64) (sc : AddrScale) (off : Int64) : AddrExpr :=
  { base := none, idx := some ⟨ri, scaleWidth sc⟩, disp := .int64 off }

/-- Lower `AddrArg Reg64` to prefix setup instructions, a Kraken `AddrExpr`, and a flag mask.
Uses `.r10` if needed (leaving `.r11` free for store values). -/
@[expose] def addrToExprIns (a : AddrArg Reg64) : List Instr × AddrExpr × FlagMask :=
  AddrArg.casesOn a
    (fun r off =>
      if off == 0 then ([], atReg r, maskNone)
      else if fitsImm32 off.toBitVec then ([], atDisp r off, maskNone)
      else ([moviI .r10 off.toBitVec, x64InsI .W64 (.lea (q .r10) (atSIB r .r10 .s1 0))],
            atReg .r10, maskNone))
    (fun rb ri sc off =>
      if fitsImm32 off.toBitVec then ([], atSIB rb ri sc off, maskNone)
      else ([moviI .r10 off.toBitVec, x64InsI .W64 (.lea (q .r10) (atSIB rb .r10 .s1 0))],
            atSIB .r10 ri sc 0, maskNone))
    (fun addr => ([moviI .r10 addr], atReg .r10, maskNone))

/-- Lower `AddrArg Reg64` to prefix setup directives, a Kraken `AddrExpr`, and a flag mask. -/
@[expose] def addrToExpr (a : AddrArg Reg64) : List Directive × AddrExpr × FlagMask :=
  (emitClean (addrToExprIns a).1, (addrToExprIns a).2)

/-! ## 2. Condition codes and primitive operation builders -/

/-- Map `LeanQbe.T.CmpOp` to Kraken `CondCode`. -/
@[expose] def condOf (o : CmpOp) : CondCode :=
  CmpOp.casesOn o .z .nz .c .be .a .nc .l .le .g .ge

/-- Binary ALU operation kind supported by `opBin`. -/
inductive AluBinKind | add | sub | and | or | xor | mul
  deriving DecidableEq

@[expose] def AluBinKind.isComm (k : AluBinKind) : Bool :=
  AluBinKind.casesOn k true false true true true true

@[expose] def AluBinKind.eval {n : Nat} (k : AluBinKind) (a b : BitVec n) : BitVec n :=
  AluBinKind.casesOn k (a + b) (a - b) (a &&& b) (a ||| b) (a ^^^ b) (a * b)

/-- Width-polymorphic two-address instruction `dst := dst op src`.
For `.mul` at `.W8`, emits `.W32` `imull` since x86-64 has no 2-operand `imulb`. -/
abbrev aluBinI (w : Width) (k : AluBinKind) (dst : Reg64) (src : Operand w) : Instr :=
  match k with
  | .add => x64InsI w (.add (.reg (regW w dst)) src)
  | .sub => x64InsI w (.sub (.reg (regW w dst)) src)
  | .and => x64InsI w (.and (.reg (regW w dst)) src)
  | .or  => x64InsI w (.or  (.reg (regW w dst)) src)
  | .xor => x64InsI w (.xor (.reg (regW w dst)) src)
  | .mul =>
    match w, src with
    | .W8, .regOrMem (.reg r) => x64InsI .W32 (.imul none (.reg (d dst)) (.reg (d r.base)))
    | .W8, .imm v => x64InsI .W32 (.imul none (.reg (d dst)) (.imm v))
    | _, _ => x64InsI w (.imul none (.reg (regW w dst)) src)

/-- Width-polymorphic two-address directive `dst := dst op src`. -/
@[expose] def aluBinIns (w : Width) (k : AluBinKind) (dst : Reg64) (src : Operand w) : Directive :=
  .instr (aluBinI w k dst src)

/-- Shift/rotate operation kind supported by `opShift`. -/
inductive ShiftKind | shl | lshr | ashr | rotl | rotr
  deriving DecidableEq

@[expose] def ShiftKind.toOp {w : Width} (sk : ShiftKind) :
    Dst w → ShiftCountExpr → Operation w :=
  ShiftKind.casesOn sk .shl .shr .sar .rol .ror

@[expose] def ShiftKind.isRot (sk : ShiftKind) : Bool :=
  ShiftKind.casesOn sk false false false true true

/-- BMI2 flag-free 3-operand variable shift constructor for `shl`/`lshr`/`ashr`. -/
@[expose] def ShiftKind.toBmi2Op? {w : Width} (sk : ShiftKind) :
    Option (Reg w → RegOrMem w → Reg w → Operation w) :=
  ShiftKind.casesOn sk (some .shlx) (some .shrx) (some .sarx) none none

/-- Pure `BitVec` shift/rotate semantics parameterized by shift count `k`. -/
@[expose] def ShiftKind.eval {n : Nat} (sk : ShiftKind) (x : BitVec n) (k : Nat) : BitVec n :=
  ShiftKind.casesOn sk (x <<< k) (x >>> k) (x.sshiftRight k) (x.rotateLeft k) (x.rotateRight k)

/-- Bit-counting operation kind supported by `opBitcnt`. -/
inductive BitcntKind | clz | cls | ctz | popcnt
  deriving DecidableEq

/-- Pure `BitVec` semantics of bit-counting operations. -/
@[expose] def BitcntKind.eval (w : Width) (bk : BitcntKind) (x : BitVec w.bits) : BitVec w.bits :=
  BitcntKind.casesOn bk x.clz
    ((if x.msb then (~~~x).clz else x.clz) - BitVec.ofNat w.bits 1)
    x.reverse.clz x.cpop

/-- Mask `ecx` to `0..7` or `0..15` for variable `8`/`16`-bit shifts (Kraken masks by `0x1f`). -/
@[expose] def shiftMaskRcxIns (w : Width) : List Instr :=
  Width.casesOn w
    [x64InsI .W32 (.and (.reg (d .rcx)) (.imm (.int64 7)))]
    [x64InsI .W32 (.and (.reg (d .rcx)) (.imm (.int64 15)))] [] []

/-- Mask `ecx` to `0..7` or `0..15` for variable `8`/`16`-bit shifts. -/
@[expose] def shiftMaskRcx (w : Width) : List Directive :=
  emitClean (shiftMaskRcxIns w)

/-! ## 3. Individual scalar operation lowering (`op*`) -/

/-- Lower `.copy (.bits w.bits)` into `rd`. -/
@[expose]
def opCopyBitsIns (w : Width) (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun rs _ => if rs == rd then some ([], maskNone) else some ([movWI w rd rs], maskNone))
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some ([moviI rd (c.setWidth 64)], maskNone)

/-- Lower `.copy .bool` into `pd`. -/
@[expose] def opCopyBoolIns (pa : PArg Reg64 RegMm CondCode .bool)
    (pd : PDst Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) :=
  PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
    (fun rd => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
        Option (List Instr × FlagMask)) pa
      (fun rs _ => if rs == rd then some ([], maskNone)
        else some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rs)))], maskNone))
      (fun _ _ => none) (fun cc _ => some (setccOnlyIns rd cc, maskNone)) (fun b kk => kk b)
      fun b => some ([moviI rd (BitVec.ofNat 64 b.toNat)], maskNone))
    (fun _ => none) (fun _ => none)

/-- In-place 8-bit boolean binary step `rd := rd op other`. -/
@[expose] def boolBinSelfIns (insFn : Dst .W8 → Operand .W8 → Operation .W8) (rd : Reg64)
    (other : PArg Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) :=
  let fb (o : PArg Reg64 RegMm CondCode .bool) :=
    boolArgTo8I .r10 o >>= fun d2 =>
      some ([d2, x64InsI .W8 (insFn (.reg (b8 rd)) (.reg (b8 .r10)))], maskAll)
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) other
    (fun rs _ => some ([x64InsI .W8 (insFn (.reg (b8 rd)) (.reg (b8 rs)))], maskAll))
    (fun v _ => fb (.vec v)) (fun cc _ => fb (.flag cc)) (fun b kk => kk b)
    fun b => fb (.imm b)

/-- Direct 8-bit boolean binary lowering `rd := first op second` (`rd ∉ args`). -/
@[expose] def boolBinDstIns (insFn : Dst .W8 → Operand .W8 → Operation .W8) (rd : Reg64)
    (first second : PArg Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) :=
  boolArgTo8I rd first >>= fun d1 =>
    let fb (o : PArg Reg64 RegMm CondCode .bool) :=
      boolArgTo8I .r10 o >>= fun d2 =>
        some ([d1, d2, x64InsI .W8 (insFn (.reg (b8 rd)) (.reg (b8 .r10)))], maskAll)
    PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
        Option (List Instr × FlagMask)) second
      (fun rs _ => some ([d1, x64InsI .W8 (insFn (.reg (b8 rd)) (.reg (b8 rs)))], maskAll))
      (fun v _ => fb (.vec v)) (fun cc _ => fb (.flag cc)) (fun b kk => kk b)
      fun b => fb (.imm b)

/-- Lower `.and`/`.or`/`.xor` on `.bool` into `pd` without redundant `.r11`/`movzx` roundtrips. -/
@[expose] def opBoolBinIns (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
    (pa pb : PArg Reg64 RegMm CondCode .bool) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask) :=
  let R := Option (List Instr × FlagMask)
  PDst.casesOn (motive := fun _ _ => R) pd (fun rd =>
    let onNonGprA (a : PArg Reg64 RegMm CondCode .bool) : R :=
      PArg.casesOn (motive := fun t _ => (Val t → R) → R) pb
        (fun rb _ => if rb == rd then boolBinSelfIns insFn rd a
          else boolBinDstIns insFn rd a (.gpr rb))
        (fun v _ => boolBinDstIns insFn rd a (.vec v))
        (fun cc _ => boolBinDstIns insFn rd a (.flag cc))
        (fun b kk => kk b) fun b => boolBinDstIns insFn rd a (.imm b)
    PArg.casesOn (motive := fun t _ => (Val t → R) → R) pa
      (fun ra _ => if ra == rd then boolBinSelfIns insFn rd pb else
        PArg.casesOn (motive := fun t _ => (Val t → R) → R) pb
          (fun rb _ => if rb == rd then boolBinSelfIns insFn rd (.gpr ra)
            else boolBinDstIns insFn rd (.gpr ra) (.gpr rb))
          (fun v _ => boolBinDstIns insFn rd (.vec v) (.gpr ra))
          (fun cc _ => boolBinDstIns insFn rd (.flag cc) (.gpr ra))
          (fun b kk => kk b) fun b => boolBinDstIns insFn rd (.imm b) (.gpr ra))
      (fun v _ => onNonGprA (.vec v)) (fun cc _ => onNonGprA (.flag cc)) (fun a kk => kk a) fun a =>
        PArg.casesOn (motive := fun t _ => (Val t → R) → R) pb
          (fun rb _ => if rb == rd then boolBinSelfIns insFn rd (.imm a)
            else boolBinDstIns insFn rd (.imm a) (.gpr rb))
          (fun v _ => boolBinDstIns insFn rd (.imm a) (.vec v))
          (fun cc _ => boolBinDstIns insFn rd (.imm a) (.flag cc))
          (fun b kk => kk b) fun b => some ([moviI rd (BitVec.ofNat 64 (op a b).toNat)], maskNone))
    (fun _ => none) (fun _ => none)

/-- Lower `.not .bool` into `pd` (zero-insn flag invert or direct byte xor without `movzx`). -/
@[expose] def opBoolNotIns (pa : PArg Reg64 RegMm CondCode .bool)
    (pd : PDst Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) :=
  PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
    (fun rd => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
        Option (List Instr × FlagMask)) pa
      (fun rs _ =>
        let xor1 := x64InsI .W8 (.xor (.reg (b8 rd)) (.imm (.int64 1)))
        if rs == rd then some ([xor1], maskAll)
        else some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rs))), xor1], maskAll))
      (fun _ _ => none) (fun cc _ => some (setccOnlyIns rd (x64NegCond cc), maskNone))
      (fun b kk => kk b) fun b => some ([moviI rd (BitVec.ofNat 64 (!b).toNat)], maskNone))
    (fun _ => none)
    (fun ccDst => PArg.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pa
      (fun _ => none) (fun _ => none)
      (fun ccSrc => if ccDst == x64NegCond ccSrc then some ([], maskNone) else none)
      (fun _ => none))

/-- Lower `.neg (.bits w.bits)` into `rd`. -/
@[expose] def opNegIns (w : Width) (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun rs _ =>
      let pre := if rs == rd then [] else [movWI w rd rs]
      some (pre ++ [x64InsI w (.neg (.reg (regW w rd)))], maskAll))
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some ([moviI rd ((-c).setWidth 64)], maskNone)

/-- Lower `.not (.bits w.bits)` into `rd` (`not` leaves all status flags intact). -/
@[expose] def opNotIns (w : Width) (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun rs _ =>
      let pre := if rs == rd then [] else [movWI w rd rs]
      some (pre ++ [x64InsI w (.not (.reg (regW w rd)))], maskNone))
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some ([moviI rd ((~~~c).setWidth 64)], maskNone)

/-- Non-destructive 3-address `lea` for `add`/`sub` reg+imm (`ra != rd`), using 32-bit `lea` for
8/16-bit widths (`W8`/`W16`) and `w` for `W32`/`W64`. -/
@[expose]
def opBinLeaImm? (w : Width) (k : AluBinKind) (ra : Reg64) (cb : BitVec w.bits) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if ra != rd && (k == .add || k == .sub) then
    let lw : Width := if w == .W64 then .W64 else .W32
    let off64 : BitVec 64 := (if k == .add then cb else -cb).signExtend 64
    if fitsImm32 off64 then
      some ([x64InsI lw (.lea (regW lw rd) (atDisp ra (Int64.ofBitVec off64)))], maskNone)
    else none
  else none

/-- Non-destructive 3-address `lea rd, [ra + rb*1]` for `add` (`ra != rd`, `rb != rd`)
at `W32`/`W64`, swapping index if `rb = .rsp`. -/
@[expose] def opBinLeaReg? (w : Width) (k : AluBinKind) (ra rb rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if k == .add && (w == .W32 || w == .W64) && ra != rd && rb != rd then
    if rb != .rsp then some ([x64InsI w (.lea (regW w rd) (atSIB ra rb .s1 0))], maskNone)
    else if ra != .rsp then some ([x64InsI w (.lea (regW w rd) (atSIB rb ra .s1 0))], maskNone)
    else none
  else none

/-- Lower constant multiplication by `{3, 5, 6, 9, 10, 12}` into 1-cycle `lea` (`+ add`/`shl`) at
`W32`/`W64` when `ra != .rsp` (`%rsp` is illegal as SIB index). -/
@[expose]
def opBinLeaMul? (w : Width) (k : AluBinKind) (ra : Reg64) (cb : BitVec w.bits) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if k == .mul && (w == .W32 || w == .W64) && ra != .rsp then
    if cb == 3#w.bits then
      some ([x64InsI w (.lea (regW w rd) (atSIB ra ra .s2 0))], maskNone)
    else if cb == 5#w.bits then
      some ([x64InsI w (.lea (regW w rd) (atSIB ra ra .s4 0))], maskNone)
    else if cb == 9#w.bits then
      some ([x64InsI w (.lea (regW w rd) (atSIB ra ra .s8 0))], maskNone)
    else if cb == 6#w.bits then
      some ([x64InsI w (.lea (regW w rd) (atSIB ra ra .s2 0)),
             aluBinI w .add rd (.reg (regW w rd))], maskAll)
    else if cb == 10#w.bits then
      some ([x64InsI w (.lea (regW w rd) (atSIB ra ra .s4 0)),
             aluBinI w .add rd (.reg (regW w rd))], maskAll)
    else if cb == 12#w.bits then
      some ([x64InsI w (.lea (regW w rd) (atSIB ra ra .s2 0)),
             x64InsI w (.shl (.reg (regW w rd)) (.imm8 (.int64 2)))], maskAll)
    else none
  else none

/-- Lower `.and` with `0xff`/`0xffff` (`W32`/`W64`) via flag-free `movzbl`/`movzwl`,
or `0xffffffff` (`W64`) via 2-byte flag-free `movl`. -/
@[expose] def opBinAndMask? (w : Width) (k : AluBinKind) (ra : Reg64) (cb : BitVec w.bits)
    (rd : Reg64) : Option (List Instr × FlagMask) :=
  if k == .and && (w == .W32 || w == .W64) then
    if cb == 0xff#w.bits then
      some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 ra)))], maskNone)
    else if cb == 0xffff#w.bits then
      some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (h16 ra)))], maskNone)
    else if w == .W64 && cb.setWidth 64 == 0xffffffff#64 then
      some ([movlI rd ra], maskNone)
    else none
  else none

/-- Lower binary ALU ops (`add`, `sub`, `and`, `or`, `xor`, `mul`) at `w`,
including `VariantHint.disp` (`lea`), `VariantHint.decInc` (`inc`/`dec` preserving `CF`),
and flag-free non-destructive 3-address `lea` for `add`/`sub` imm when `ra != rd`. -/
@[expose] def opBinIns (w : Width) (k : AluBinKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  let tryDisp : Option (List Instr × FlagMask) :=
    match vh with
    | .disp off =>
      if (w == .W32 || w == .W64) && fitsImm32 off.toBitVec then
        match k, pa, pb with
        | .add, .gpr rb, .imm cb =>
          if off.toBitVec.setWidth w.bits == cb then
            some ([x64InsI w (.lea (regW w rd) (atDisp rb off))], maskNone) else none
        | .add, .imm ca, .gpr rb =>
          if off.toBitVec.setWidth w.bits == ca then
            some ([x64InsI w (.lea (regW w rd) (atDisp rb off))], maskNone) else none
        | .sub, .gpr rb, .imm cb =>
          if (-off.toBitVec).setWidth w.bits == cb then
            some ([x64InsI w (.lea (regW w rd) (atDisp rb off))], maskNone) else none
        | _, _, _ => none
      else none
    | _ => none
  let tryDecInc : Option (List Instr × FlagMask) :=
    match vh with
    | .decInc =>
      match k, pa, pb with
      | .sub, .gpr ra, .imm cb =>
        if cb == 1#w.bits then
          some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.dec (.reg (regW w rd)))],
            maskDecInc)
        else if cb == -1#w.bits then
          some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.inc (.reg (regW w rd)))],
            maskDecInc)
        else none
      | .add, .gpr ra, .imm cb =>
        if cb == 1#w.bits then
          some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.inc (.reg (regW w rd)))],
            maskDecInc)
        else if cb == -1#w.bits then
          some ((if ra == rd then [] else [movWI w rd ra]) ++ [x64InsI w (.dec (.reg (regW w rd)))],
            maskDecInc)
        else none
      | .add, .imm ca, .gpr rb =>
        if ca == 1#w.bits then
          some ((if rb == rd then [] else [movWI w rd rb]) ++ [x64InsI w (.inc (.reg (regW w rd)))],
            maskDecInc)
        else none
      | _, _, _ => none
    | _ => none
  Option.casesOn tryDisp (Option.casesOn tryDecInc
    (let regImm (ra : Reg64) (cb : BitVec w.bits) : List Instr × FlagMask :=
      let pre := if ra == rd then [] else [movWI w rd ra]
      if w != .W64 || fitsImm32 (cb.setWidth 64) then
        (pre ++ [aluBinI w k rd (immBitsOp w cb)], maskAll)
      else ([moviI .r10 (cb.setWidth 64)] ++ pre ++ [aluBinI w k rd (.reg (regW w .r10))], maskAll)
     PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
         Option (List Instr × FlagMask)) pa
      (fun ra _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pb
        (fun rb _ =>
          if ra == rd then some ([aluBinI w k rd (.reg (regW w rb))], maskAll)
          else if k.isComm && rb == rd then some ([aluBinI w k rd (.reg (regW w ra))], maskAll)
          else if k == .sub && rb == rd then
            some ([x64InsI w (.neg (.reg (regW w rd))),
                   aluBinI w .add rd (.reg (regW w ra))], maskAll)
          else Option.casesOn (opBinLeaReg? w k ra rb rd)
            (if rb != rd then some ([movWI w rd ra, aluBinI w k rd (.reg (regW w rb))], maskAll)
             else some ([movWI w .r11 ra, aluBinI w k .r11 (.reg (regW w rb)),
                    movWI w rd .r11], maskAll)) some)
        (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
          some ((opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
            opBinAndMask? w k ra cb rd).getD (regImm ra cb)))
      (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
        PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
            Option (List Instr × FlagMask)) pb
          (fun rb _ =>
            if k == .sub && ca == 0 then
              let pre := if rb == rd then [] else [movWI w rd rb]
              some (pre ++ [x64InsI w (.neg (.reg (regW w rd)))], maskAll)
            else if k == .sub && ca == ~~~0#w.bits then
              let pre := if rb == rd then [] else [movWI w rd rb]
              some (pre ++ [x64InsI w (.not (.reg (regW w rd)))], maskNone)
            else if k.isComm then
              some ((opBinLeaImm? w k rb ca rd <|> opBinLeaMul? w k rb ca rd <|>
                opBinAndMask? w k rb ca rd).getD (regImm rb ca))
            else if rb != rd then
              some ([moviI rd (ca.setWidth 64), aluBinI w .sub rd (.reg (regW w rb))], maskAll)
            else
              some ([moviI .r11 (ca.setWidth 64), aluBinI w .sub .r11 (.reg (regW w rb)),
                     movWI w rd .r11], maskAll))
          (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb)
          fun cb => some ([moviI rd ((k.eval ca cb).setWidth 64)], maskNone))
    some) some

/-- Lower `.shl`/`.lshr`/`.ashr`/`.rotl`/`.rotr` on `.bits w.bits` into `rd`.
For 32/64-bit, uses BMI2 flag-free `shlx`/`shrx`/`sarx` on variable shifts and `rorx` on
non-zero immediate rotates (`maskNone`); 8/16-bit and variable rotates use `%cl` / legacy ops. -/
@[expose] def opShiftIns (w : Width) (sk : ShiftKind)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  let isWide := w == .W32 || w == .W64
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pb
    (fun rb _ =>
      if isWide && !sk.isRot then
        Option.casesOn (sk.toBmi2Op? (w := w)) none fun bmiOp =>
          PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
              Option (List Instr × FlagMask)) pa
            (fun ra _ => some ([x64InsI w (bmiOp (regW w rd) (.reg (regW w ra)) (regW w rb))],
              maskNone))
            (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca)
            fun ca => some ([moviI .r11 (ca.setWidth 64),
              x64InsI w (bmiOp (regW w rd) (.reg (regW w .r11)) (regW w rb))], maskNone)
      else argToBitsI w .r11 pa >>= fun d1 =>
        let mvRcx := if rb == .rcx then [] else [movWI w .rcx rb]
        let mask := shiftMaskRcxIns w
        let sh := x64InsI w (sk.toOp (.reg (regW w .r11)) .cl)
        let clob :=
          if w == .W8 || w == .W16 then maskAll else if sk.isRot then maskCF ||| maskOF else maskAll
        some ([d1, movI .r10 .rcx] ++ mvRcx ++ mask ++ [sh, movI .rcx .r10, movWI w rd .r11], clob))
    (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
      let cnt := cb.toNat % w.bits
      if cnt == 0 then opCopyBitsIns w pa rd
      else if isWide && sk.isRot then
        let rotCnt := if sk == .rotl then w.bits - cnt else cnt
        PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
            Option (List Instr × FlagMask)) pa
          (fun ra _ =>
            some ([x64InsI w (.rorx (regW w rd) (.reg (regW w ra)) (.int64 (Int64.ofNat rotCnt)))],
              maskNone))
          (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca)
          fun ca => some ([moviI rd ((sk.eval ca cnt).setWidth 64)], maskNone)
      else
        let fallback (a : PArg Reg64 RegMm CondCode (.bits w.bits)) :
            Option (List Instr × FlagMask) := do
          let setup ← match a with
            | .gpr ra => some (if ra == rd then [] else [movWI w rd ra])
            | .imm ca => some [moviI rd (ca.setWidth 64)]
            | .vec _ => none
          let clob := if sk.isRot then maskCF ||| maskOF else maskAll
          some (setup ++
            [x64InsI w (sk.toOp (.reg (regW w rd)) (.imm8 (.int64 (Int64.ofNat cnt))))], clob)
        if isWide && sk == .shl then
          PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
              Option (List Instr × FlagMask)) pa
            (fun ra _ => Option.casesOn (AddrScale.ofShift? cnt) (fallback (.gpr ra)) fun sc =>
              if ra != rd && ra != .rsp then
                some ([x64InsI w (.lea (regW w rd) (atIdx ra sc 0))], maskNone)
              else fallback (.gpr ra))
            (fun v _ => fallback (.vec v)) (fun _ _ => none) (fun ca kk => kk ca)
            fun ca => fallback (.imm ca)
        else fallback pa

/-- Lower `.clz`/`.cls`/`.ctz`/`.popcnt` on `.bits w.bits` into `rd` across `{8, 16, 32, 64}`.
Constant-folds `.imm` inputs with `maskNone`; lowers `.gpr` inputs via `lzcnt`/`tzcnt`/`popcnt`
(zero/sign-extending `8`/`16`-bit operands to `32` bits and adjusting counts) with `maskAll`. -/
@[expose] def opBitcntIns (w : Width) (bk : BitcntKind)
    (pa : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun ra _ =>
      let narrow := w == .W8 || w == .W16
      let insn : List Instr := BitcntKind.casesOn bk
        (if narrow then
          [movzxWI w rd ra, x64InsI .W32 (.lzcnt (d rd) (.reg (d rd))),
           aluBinI .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (32 - w.bits)))]
        else [x64InsI w (.lzcnt (regW w rd) (.reg (regW w ra)))])
        (if narrow then
          let movsx := Width.casesOn w
            (x64InsI .W32 (.movsx (.reg (d rd)) (.reg (b8 ra))))
            (x64InsI .W32 (.movsx (.reg (d rd)) (.reg (h16 ra))))
            (x64InsI .W32 (.movsx (.reg (d rd)) (.reg (h16 ra))))
            (x64InsI .W32 (.movsx (.reg (d rd)) (.reg (h16 ra))))
          [movsx, movlI .r11 rd, x64InsI .W32 (.sar (.reg (d .r11)) (.imm8 (.int64 31))),
           aluBinI .W32 .xor rd (.reg (d .r11)), x64InsI .W32 (.lzcnt (d rd) (.reg (d rd))),
           aluBinI .W32 .sub rd (immBitsOp .W32 (BitVec.ofNat 32 (33 - w.bits)))]
        else
          [movWI w .r11 ra,
           x64InsI w (.sar (.reg (regW w .r11)) (.imm8 (.int64 (Int64.ofNat (w.bits - 1))))),
           aluBinI w .xor .r11 (.reg (regW w ra)),
           x64InsI w (.lzcnt (regW w rd) (.reg (regW w .r11))),
           x64InsI w (.dec (.reg (regW w rd)))])
        (if narrow then
          [movzxWI w rd ra,
           aluBinI .W32 .or rd (immBitsOp .W32 (BitVec.ofNat 32 (1 <<< w.bits))),
           x64InsI .W32 (.tzcnt (d rd) (.reg (d rd)))]
        else [x64InsI w (.tzcnt (regW w rd) (.reg (regW w ra)))])
        (if narrow then [movzxWI w rd ra, x64InsI .W32 (.popcnt (d rd) (.reg (d rd)))]
         else [x64InsI w (.popcnt (regW w rd) (.reg (regW w ra)))])
      some (insn, maskAll))
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some ([moviI rd ((bk.eval w c).setWidth 64)], maskNone)

/-- Lower `.udiv`/`.sdiv`/`.urem`/`.srem` on `.bits w.bits` into `rd`.
Widths `8`/`16` are zero/sign-extended to `32` bits and run through 32-bit `divl`/`idivl`. -/
@[expose] def opDivIns (w : Width) (isSigned isRem : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if rd == .r10 || rd == .r11 then none
  else
    let extTo (t : Reg64) (p : PArg Reg64 RegMm CondCode (.bits w.bits)) : Option Instr :=
      PArg.casesOn (motive := fun t _ => (Val t → Option Instr) → Option Instr) p
        (fun r _ => some (Width.casesOn w
          (x64InsI .W32 (if isSigned then .movsx (.reg (d t)) (.reg (b8 r))
                         else .movzx (.reg (d t)) (.reg (b8 r))))
          (x64InsI .W32 (if isSigned then .movsx (.reg (d t)) (.reg (h16 r))
                         else .movzx (.reg (d t)) (.reg (h16 r))))
          (movlI t r) (movI t r)))
        (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
        fun c => some (moviI t (if isSigned then c.signExtend 64 else c.setWidth 64))
    extTo .r10 pa >>= fun da => extTo .r11 pb >>= fun db =>
      let core32 : List Instr :=
        if isSigned then
          [movlI .rdx .rax, x64InsI .W32 (.sar (.reg (d .rdx)) (.imm8 (.int64 31))),
           x64InsI .W32 (.idiv (.reg (d .r11)))]
        else
          [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))),
           x64InsI .W32 (.div (.reg (d .r11)))]
      let core64 : List Instr :=
        if isSigned then
          [movI .rdx .rax, x64InsI .W64 (.sar (.reg (q .rdx)) (.imm8 (.int64 63))),
           x64InsI .W64 (.idiv (.reg (q .r11)))]
        else
          [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))),
           x64InsI .W64 (.div (.reg (q .r11)))]
      let core : List Instr := Width.casesOn w core32 core32 core32 core64
      let res : Reg64 := if isRem then .rdx else .rax
      let mvRes (dst src : Reg64) : List Instr :=
        if dst == src then []
        else [if w == .W64 then movI dst src else movlI dst src]
      let seq :=
        if rd == .rax then
          [da, db, movI .rax .r10, movI .r10 .rdx] ++ core ++ mvRes .rax res ++ [movI .rdx .r10]
        else if rd == .rdx then
          [da, db, movI .rdx .rax, movI .rax .r10, movI .r10 .rdx] ++ core ++
            mvRes .rdx res ++ [movI .rax .r10]
        else
          [da, db, movI rd .rax, movI .rax .r10, movI .r10 .rdx] ++ core ++
            [movI .r11 res, movI .rdx .r10, movI .rax rd,
             if w == .W64 then movI rd .r11 else movlI rd .r11]
      some (seq, maskAll)

/-- Emit `test %rx, %rx` when `cy == 0`, else `cmp $cy, %rx` (using `%r10` for 64-bit non-imm32). -/
@[expose] def cmpRegImmIns (w : Width) (rx : Reg64) (cy : BitVec w.bits) : List Instr :=
  if cy == 0#w.bits then
    [x64InsI w (.test (.reg (regW w rx)) (.reg (regW w rx)))]
  else if w != .W64 || fitsImm32 (cy.setWidth 64) then
    [x64InsI w (.cmp (.reg (regW w rx)) (immBitsOp w cy))]
  else
    [moviI .r10 (cy.setWidth 64), x64InsI w (.cmp (.reg (regW w rx)) (.reg (regW w .r10)))]

/-- Emit `cmp`/`test` setting flags for `a - b` at width `w`. -/
@[expose] def cmpDirectIns (w : Width) (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) :
    Option (List Instr) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pa
    (fun rx _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) →
        Option (List Instr)) pb
      (fun ry _ => some [x64InsI w (.cmp (.reg (regW w rx)) (.reg (regW w ry)))])
      (fun _ _ => none) (fun _ _ => none) (fun cy kk => kk cy)
      fun cy => some (cmpRegImmIns w rx cy))
    (fun _ _ => none) (fun _ _ => none) (fun cx kk => kk cx) fun cx =>
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pb
        (fun ry _ => some [moviI .r10 (cx.setWidth 64),
          x64InsI w (.cmp (.reg (regW w .r10)) (.reg (regW w ry)))])
        (fun _ _ => none) (fun _ _ => none) (fun cy kk => kk cy) fun cy =>
          some [moviI .r11 (cx.setWidth 64), moviI .r10 (cy.setWidth 64),
                x64InsI w (.cmp (.reg (regW w .r11)) (.reg (regW w .r10)))]

/-- Lower `.cmp co (.bits w.bits)` into either `.gpr rd` or `.flag cc`. -/
@[expose] def opCmpIns (w : Width) (co : CmpOp)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask) :=
  PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
    (fun rd =>
      let fb (a b : PArg Reg64 RegMm CondCode (.bits w.bits)) :=
        cmpDirectIns w a b >>= fun c => some (c ++ setccOnlyIns rd (condOf co), maskAll)
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pa
        (fun rx _ => fb (.gpr rx) pb) (fun v _ => fb (.vec v) pb) (fun _ _ => none)
        (fun cx kk => kk cx) fun cx =>
          PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
              Option (List Instr × FlagMask)) pb
            (fun ry _ =>
              if w != .W64 || fitsImm32 (cx.setWidth 64) then
                some (cmpRegImmIns w ry cx ++ setccOnlyIns rd (condOf co.swap), maskAll)
              else
                some ([moviI .r10 (cx.setWidth 64),
                       x64InsI w (.cmp (.reg (regW w .r10)) (.reg (regW w ry)))] ++
                      setccOnlyIns rd (condOf co), maskAll))
            (fun v _ => fb (.imm cx) (.vec v)) (fun _ _ => none) (fun cy kk => kk cy)
            fun cy => some ([moviI rd (BitVec.ofNat 64 (co.evalBits cx cy).toNat)], maskNone))
    (fun _ => none)
    (fun cc =>
      let fb (a b : PArg Reg64 RegMm CondCode (.bits w.bits)) :=
        if cc == condOf co then cmpDirectIns w a b >>= fun c => some (c, maskAll)
        else if cc == condOf co.swap then cmpDirectIns w b a >>= fun c => some (c, maskAll)
        else none
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pa
        (fun rx _ => fb (.gpr rx) pb) (fun v _ => fb (.vec v) pb) (fun _ _ => none)
        (fun cx kk => kk cx) fun cx =>
          PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
              Option (List Instr × FlagMask)) pb
            (fun ry _ =>
              if cc == condOf co.swap && (w != .W64 || fitsImm32 (cx.setWidth 64)) then
                some (cmpRegImmIns w ry cx, maskAll)
              else if cc == condOf co then
                some ([moviI .r10 (cx.setWidth 64),
                       x64InsI w (.cmp (.reg (regW w .r10)) (.reg (regW w ry)))], maskAll)
              else if cc == condOf co.swap then
                some ([moviI .r10 (cx.setWidth 64),
                       x64InsI w (.cmp (.reg (regW w ry)) (.reg (regW w .r10)))], maskAll)
              else none)
            (fun v _ => fb (.imm cx) (.vec v)) (fun _ _ => none) (fun cy kk => kk cy)
            fun cy => fb (.imm cx) (.imm cy))

/-- Flag-driven bitmask/constant select helper (`ca, cb ∈ {-1, 0, 1}`) avoiding scratch `.r10`
loads (`sbb` for `CF`, `setcc + [movzx] + neg [+ or $1]` for general flags). Returns `none` when
neither bitmask pattern applies. -/
@[expose] def selectFlagMaskIns (w : Width) (cc : CondCode) (ca cb : BitVec w.bits) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  let cw : Width := if w == .W64 then .W64 else .W32
  let neg1 : BitVec w.bits := ~~~0#w.bits
  let emitMask (cc0 : CondCode) (orOne : Bool) : Option (List Instr × FlagMask) :=
    let orIns : List Instr :=
      if orOne then [x64InsI cw (.or (.reg (regW cw rd)) (immBitsOp cw 1#cw.bits))] else []
    let orIns8 : List Instr :=
      if orOne then [x64InsI .W8 (.or (.reg (b8 rd)) (immBitsOp .W8 1#8))] else []
    if cc0 == .c then
      some ([x64InsI cw (.sbb (.reg (regW cw rd)) (.reg (regW cw rd)))] ++ orIns, maskAll)
    else if w == .W8 then
      some ([x64InsI .W8 (.setcc cc0 (.reg (b8 rd))),
             x64InsI .W8 (.neg (.reg (b8 rd)))] ++ orIns8, maskAll)
    else if !orOne then
      some ([x64InsI .W8 (.setcc cc0 (.reg (b8 rd))),
             x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rd))),
             x64InsI cw (.neg (.reg (regW cw rd)))], maskAll)
    else none
  if ca == neg1 && cb == 0#w.bits then emitMask cc false
  else if ca == 0#w.bits && cb == neg1 then emitMask (x64NegCond cc) false
  else if ca == neg1 && cb == 1#w.bits then emitMask cc true
  else if ca == 1#w.bits && cb == neg1 then emitMask (x64NegCond cc) true
  else none

/-- GPR-boolean bitmask/constant select helper (`rc ∈ {0, 1}`, `ca, cb ∈ {-1, 0, 1}`), avoiding
`testb` + `cmovcc` + `.r10` scratch loads. Returns `none` for other constant pairs. -/
@[expose] def selectGprMaskIns (w : Width) (rc : Reg64) (ca cb : BitVec w.bits) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  let cw : Width := if w == .W64 then .W64 else .W32
  let neg1 : BitVec w.bits := ~~~0#w.bits
  let prep : List Instr :=
    if w == .W8 then (if rc == rd then [] else [movWI .W8 rd rc])
    else [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]
  let ew : Width := if w == .W8 then .W8 else cw
  if ca == cb then
    some ([moviI rd (ca.setWidth 64)], maskNone)
  else if ca == 1#w.bits && cb == 0#w.bits then
    some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))], maskNone)
  else if ca == 0#w.bits && cb == 1#w.bits then
    some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc))),
           x64InsI .W32 (.xor (.reg (d rd)) (immBitsOp .W32 1#32))], maskAll)
  else if ca == neg1 && cb == 0#w.bits then
    some (prep ++ [x64InsI ew (.neg (.reg (regW ew rd)))], maskAll)
  else if ca == 0#w.bits && cb == neg1 then
    some (prep ++ [x64InsI ew (.sub (.reg (regW ew rd)) (immBitsOp ew 1#ew.bits))], maskAll)
  else if ca == neg1 && cb == 1#w.bits then
    some (prep ++ [x64InsI ew (.neg (.reg (regW ew rd))),
                   x64InsI ew (.or (.reg (regW ew rd)) (immBitsOp ew 1#ew.bits))], maskAll)
  else if ca == 1#w.bits && cb == neg1 then
    some (prep ++ [x64InsI ew (.sub (.reg (regW ew rd)) (immBitsOp ew 1#ew.bits)),
                   x64InsI ew (.or (.reg (regW ew rd)) (immBitsOp ew 1#ew.bits))], maskAll)
  else none

/-- Flag-driven conditional select (`rd := if cc then pa else pb`).
Emits `.W32` `cmovcc` for widths `8, 16, 32` and `.W64` `cmovcc` for `64`, and uses
scratch-free `sbb` / `setcc + neg` idioms for `{-1, 0, 1}` bitmask selects (`maskAll`). -/
@[expose] def selectFlagSeqIns (w : Width) (cc : CondCode)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  let cw : Width := if w == .W64 then .W64 else .W32
  let cmov (cond : CondCode) (src : Reg64) : Instr :=
    x64InsI cw (.cmovcc cond (regW cw rd) (.reg (regW cw src)))
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun ra _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
        Option (List Instr × FlagMask)) pb
      (fun rb _ =>
        if ra == rb then some (if ra == rd then [] else [movWI cw rd ra], maskNone)
        else if rd == rb then some ([cmov cc ra], maskNone)
        else if rd == ra then some ([cmov (x64NegCond cc) rb], maskNone)
        else some ([movWI cw rd rb, cmov cc ra], maskNone))
      (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
        if rd == ra then some ([moviI .r10 (cb.setWidth 64), cmov (x64NegCond cc) .r10], maskNone)
        else some ([moviI rd (cb.setWidth 64), cmov cc ra], maskNone))
    (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pb
        (fun rb _ =>
          if rd == rb then some ([moviI .r10 (ca.setWidth 64), cmov cc .r10], maskNone)
          else some ([moviI rd (ca.setWidth 64), cmov (x64NegCond cc) rb], maskNone))
        (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
          if ca == cb then some ([moviI rd (ca.setWidth 64)], maskNone)
          else if ca == 1#w.bits && cb == 0#w.bits then some (setccMoveIns rd cc, maskNone)
          else if ca == 0#w.bits && cb == 1#w.bits then
            some (setccMoveIns rd (x64NegCond cc), maskNone)
          else Option.casesOn (selectFlagMaskIns w cc ca cb rd)
            (some ([moviI rd (cb.setWidth 64), moviI .r10 (ca.setWidth 64), cmov cc .r10],
              maskNone)) some

/-- Lower `.select (.bits w.bits)` (`cmovcc` / bitmask idioms, never branching). -/
@[expose] def opSelectIns (w : Width) (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pc
    (fun rc _ =>
      let fast? : Option (List Instr × FlagMask) :=
        PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
            Option (List Instr × FlagMask)) pa
          (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
            PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
                Option (List Instr × FlagMask)) pb
              (fun _ _ => none) (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb)
              fun cb => selectGprMaskIns w rc ca cb rd
      Option.casesOn fast?
        ((selectFlagSeqIns w .nz pa pb rd).map fun p =>
          (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: p.1, maskAll)) some)
    (fun _ _ => none) (fun cc _ => selectFlagSeqIns w cc pa pb rd) (fun b kk => kk b)
    fun b => opCopyBitsIns w (if b then pa else pb) rd

/-- Lower `.ofBool` (`n ∈ {8, 16, 32, 64}`) into `rd` (zero-extending from low 8 bits). -/
@[expose] def opOfBoolIns (pa : PArg Reg64 RegMm CondCode .bool) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun rs _ => some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rs)))], maskNone))
    (fun _ _ => none) (fun cc _ => some (setccMoveIns rd cc, maskNone)) (fun b kk => kk b)
    fun b => some ([moviI rd (BitVec.ofNat 64 b.toNat)], maskNone)

/-- Lower `.zext m n` (`m < n`, `m, n ∈ {8, 16, 32, 64}`) into `rd`. -/
@[expose] def opZextIns (m n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if !(x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) then none
  else PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun r _ => match m with
      | 8  => some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 r)))], maskNone)
      | 16 => some ([x64InsI .W32 (.movzx (.reg (d rd)) (.reg (h16 r)))], maskNone)
      | 32 => some ([movlI rd r], maskNone)
      | _  => none)
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some ([moviI rd (c.setWidth 64)], maskNone)

/-- Lower `.sext m n` (`m < n`, `m, n ∈ {8, 16, 32, 64}`) into `rd`. -/
@[expose] def opSextIns (m n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if !(x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (m + 1) n) then none
  else PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun r _ => match m, n with
      | 8,  64 => some ([x64InsI .W64 (.movsx (.reg (q rd)) (.reg (b8 r)))], maskNone)
      | 8,  _  => some ([x64InsI .W32 (.movsx (.reg (d rd)) (.reg (b8 r)))], maskNone)
      | 16, 64 => some ([x64InsI .W64 (.movsx (.reg (q rd)) (.reg (h16 r)))], maskNone)
      | 16, _  => some ([x64InsI .W32 (.movsx (.reg (d rd)) (.reg (h16 r)))], maskNone)
      | 32, 64 => some ([x64InsI .W64 (.movsx (.reg (q rd)) (.reg (d r)))], maskNone)
      | _,  _  => none)
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
    fun c => some ([moviI rd ((c.signExtend n).setWidth 64)], maskNone)

/-- Lower `.trunc m n` (`n < m`, `m, n ∈ {8, 16, 32, 64}`) into `rd`. -/
@[expose] def opTruncIns (m n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits m)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if !(x64BitWidths.contains m && x64BitWidths.contains n && Nat.ble (n + 1) m) then none
  else
    let res (w : Width) : Option (List Instr × FlagMask) :=
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pa
        (fun r _ => if r == rd then some ([], maskNone) else some ([movWI w rd r], maskNone))
        (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
        fun c => some ([moviI rd ((c.setWidth n).setWidth 64)], maskNone)
    match n with
    | 8  => res .W8
    | 16 => res .W16
    | 32 => res .W32
    | _  => none

/-- Lower `.bswap (.bits n)` (`n ∈ {16, 32, 64}`) into `rd`. -/
@[expose] def opBswapIns (n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits n)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  match n, pa with
  | 16, .imm c => some ([moviI rd ((bswapBits c).setWidth 64)], maskNone)
  | 16, .gpr r =>
    let pre := if r == rd then [] else [movWI .W16 rd r]
    some (pre ++ [x64InsI .W16 (.rol (.reg (h16 rd)) (.imm8 (.int64 8)))], maskCF ||| maskOF)
  | 32, .imm c => some ([moviI rd ((bswapBits c).setWidth 64)], maskNone)
  | 32, .gpr r =>
    let pre := if r == rd then [] else [movlI rd r]
    some (pre ++ [x64InsI .W32 (.bswap (d rd))], maskNone)
  | 64, .imm c => some ([moviI rd (bswapBits c)], maskNone)
  | 64, .gpr r =>
    let pre := if r == rd then [] else [movI rd r]
    some (pre ++ [x64InsI .W64 (.bswap (q rd))], maskNone)
  | _, _ => none

/-- Two-address carry/borrow core preserving `CF` (or `OF`) before the operation runs. -/
@[expose] def carryCoreIns (w : Width) (isComm : Bool)
    (mkReg : Reg64 → Reg64 → Instr) (mkImm : Reg64 → BitVec w.bits → Instr)
    (supportsImm : Bool) (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr) :=
  let regImm (ra : Reg64) (cb : BitVec w.bits) : List Instr :=
    let pre := if ra == rd then [] else [movWI w rd ra]
    if supportsImm && (w != .W64 || fitsImm32 (cb.setWidth 64)) then pre ++ [mkImm rd cb]
    else [moviI .r10 (cb.setWidth 64)] ++ pre ++ [mkReg rd .r10]
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pa
    (fun ra _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) →
        Option (List Instr)) pb
      (fun rb _ =>
        if ra == rd then some [mkReg rd rb]
        else if isComm && rb == rd then some [mkReg rd ra]
        else if rb != rd then some [movWI w rd ra, mkReg rd rb]
        else some [movWI w .r11 ra, mkReg .r11 rb, movWI w rd .r11])
      (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb => some (regImm ra cb))
    (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pb
        (fun rb _ =>
          if isComm then some (regImm rb ca)
          else some [moviI .r11 (ca.setWidth 64), mkReg .r11 rb, movWI w rd .r11])
        (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb)
        fun cb => some (moviI rd (ca.setWidth 64) :: regImm rd cb)

/-- Shared `adc -> add` / `sbb -> sub` rewriter when carry/borrow-in is `.imm false`. -/
@[expose] def mapAdcSbbI (isSbb : Bool) (ins : Instr) : Instr :=
  Instr.casesOn ins
    (fun aw w op =>
      let n1 {α : Type} (_ : α) : Option (Operation w) := none
      let n2 {α β : Type} (_ : α) (_ : β) : Option (Operation w) := none
      let n3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) : Option (Operation w) := none
      let mapped : Option (Operation w) :=
        @Operation.casesOn w (fun _ => Option (Operation w)) op
          n2 (fun {_} _ _ => none) (fun {_} _ _ => none) n1 n1 n2 n3 n1 n1 n2 n2
          (fun dst src => if isSbb then none else some (.add dst src))
          n2 n2 n1 n1 n1 n2 (fun dst src => if isSbb then some (.sub dst src) else none)
          n2 n1 n3 n1 n3 n1 n1 none n2 n2 n1 n2 n2 n2 n2 n2 n3 n3
          n2 n2 n2 n2 n1 n2 n2 n2 n2 n2 n2 n3 n3 n3 n3 none none n2 n1 n1 none n1 n2 n2
      Option.casesOn mapped (.regular aw w op) (.regular aw w))
    (fun aw w op => .avx aw w op)

/-- Rewrite `adc` instructions to plain `add` (used when `addc` carry-in is `.imm false`). -/
@[expose] def adcToAddI (ins : Instr) : Instr := mapAdcSbbI false ins

/-- Rewrite `sbb` instructions to plain `sub` (used when `subb` borrow-in is `.imm false`). -/
@[expose] def sbbToSubI (ins : Instr) : Instr := mapAdcSbbI true ins

/-- Lower `.addc w.bits` (`w ∈ {.W32, .W64}`), supporting `.default` (`add`/`adc`), `.adcx`,
and `.adox`. When `pc = .imm false`, emits plain `add` with zero flag-clear setup (`X3a`). -/
@[expose] def opAddcIns (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (pc : PArg Reg64 RegMm CondCode .bool)
    (dsum : PDst Reg64 RegMm CondCode (.bits w.bits)) (dc : PDst Reg64 RegMm CondCode .bool)
    (vh : VariantHint) : Option (List Instr × FlagMask) :=
  match dsum with
  | .gpr rd =>
    let distinctDst : Bool := match dc with | .gpr rc => rc != rd | _ => true
    if !distinctDst then none
    else
      let coutSeq (flagCc : CondCode) : Option (List Instr) :=
        match dc with
        | .flag cc => if cc == flagCc then some [] else none
        | .gpr rc  => some (setccMoveIns rc flagCc)
        | .vec _   => none
      let adcFallback : Option (List Instr × FlagMask) := do
        let setupCf ← match pc with
          | .flag .c   => some []
          | .flag cc   =>
            some [x64InsI .W8 (.setcc cc (.reg (b8 .r10))), x64InsI .W8 (.neg (.reg (b8 .r10)))]
          | .gpr rc    =>
            some [x64InsI .W8 (.mov (.reg (b8 .r10)) (.reg (b8 rc))),
                  x64InsI .W8 (.neg (.reg (b8 .r10)))]
          | .imm false => some []
          | .imm true  => some [moviI .r10 1, x64InsI .W8 (.neg (.reg (b8 .r10)))]
          | .vec _     => none
        let core ← carryCoreIns w true
          (fun dst src => x64InsI w (.adc (.reg (regW w dst)) (.reg (regW w src))))
          (fun dst imm => x64InsI w (.adc (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
        let core' := match pc with | .imm false => core.map adcToAddI | _ => core
        let tail ← coutSeq .c
        some (setupCf ++ core' ++ tail, maskAll)
      match vh with
      | .adcx =>
        match pc with
        | .flag .c => do
          let core ← carryCoreIns w true
            (fun dst src => x64InsI w (.adcx (regW w dst) (.reg (regW w src))))
            (fun dst _ => x64InsI w (.adcx (regW w dst) (.reg (regW w dst)))) false pa pb rd
          let tail ← coutSeq .c
          some (core ++ tail, maskCF)
        | _ => adcFallback
      | .adox =>
        match pc with
        | .flag .o => do
          let core ← carryCoreIns w true
            (fun dst src => x64InsI w (.adox (regW w dst) (.reg (regW w src))))
            (fun dst _ => x64InsI w (.adox (regW w dst) (.reg (regW w dst)))) false pa pb rd
          let tail ← coutSeq .o
          some (core ++ tail, maskOF)
        | _ => adcFallback
      | _ => adcFallback
  | .vec _ => none

/-- Lower `.subb w.bits` (`w ∈ {.W32, .W64}`) via `sub` (`pc = .imm false`, `X3a`) or `sbb`. -/
@[expose] def opSubbIns (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (pc : PArg Reg64 RegMm CondCode .bool)
    (ddiff : PDst Reg64 RegMm CondCode (.bits w.bits)) (db : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask) :=
  match ddiff with
  | .gpr rd =>
    let distinctDst : Bool := match db with | .gpr rb => rb != rd | _ => true
    if !distinctDst then none
    else do
      let setupCf ← match pc with
        | .flag .c   => some []
        | .flag cc   =>
          some [x64InsI .W8 (.setcc cc (.reg (b8 .r10))), x64InsI .W8 (.neg (.reg (b8 .r10)))]
        | .gpr rc    =>
          some [x64InsI .W8 (.mov (.reg (b8 .r10)) (.reg (b8 rc))),
                x64InsI .W8 (.neg (.reg (b8 .r10)))]
        | .imm false => some []
        | .imm true  => some [moviI .r10 1, x64InsI .W8 (.neg (.reg (b8 .r10)))]
        | .vec _     => none
      let core ← carryCoreIns w false
        (fun dst src => x64InsI w (.sbb (.reg (regW w dst)) (.reg (regW w src))))
        (fun dst imm => x64InsI w (.sbb (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
      let core' := match pc with | .imm false => core.map sbbToSubI | _ => core
      let tail ← match db with
        | .flag .c => some []
        | .flag _  => none
        | .gpr rb  => some (setccMoveIns rb .c)
        | .vec _   => none
      some (setupCf ++ core' ++ tail, maskAll)
  | .vec _ => none

/-- Lower unsigned `.umulw` (`w ∈ {.W32, .W64}`) with `.mulxFast` (`maskNone`, `X2`), coalescing
when either operand is already in `%rdx` (1–2 insns, zero `saveRdx`), avoiding `%r11` copies
for GPR sources, and skipping `%rdx` save/restore when `%rdx` is a destination. -/
@[expose] def opMulwFastIns (w : Width)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) (rlo rhi : Reg64) :
    Option (List Instr × FlagMask) :=
  let mulxOf (src : Reg64) : Instr :=
    x64InsI w (.mulx (regW w rhi) (regW w rlo) (.reg (regW w src)))
  let saveRdx := if rlo == .rdx || rhi == .rdx then [] else [movI .r10 .rdx]
  let restRdx := if rlo == .rdx || rhi == .rdx then [] else [movI .rdx .r10]
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
    (fun ra _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
        Option (List Instr × FlagMask)) pb
      (fun rb _ =>
        if ra == .rdx then some ([mulxOf rb], maskNone)
        else if rb == .rdx then some ([mulxOf ra], maskNone)
        else some (saveRdx ++ [movWI w .rdx rb, mulxOf ra] ++ restRdx, maskNone))
      (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
        if ra == .rdx then some ([moviI .r11 (cb.setWidth 64), mulxOf .r11], maskNone)
        else some (saveRdx ++ [moviI .rdx (cb.setWidth 64), mulxOf ra] ++ restRdx, maskNone))
    (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pb
        (fun rb _ =>
          if rb == .rdx then some ([moviI .r11 (ca.setWidth 64), mulxOf .r11], maskNone)
          else some (saveRdx ++ [moviI .rdx (ca.setWidth 64), mulxOf rb] ++ restRdx, maskNone))
        (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
          let lo64 := (ca * cb).setWidth 64
          let hi64 := (BitVec.ofNat w.bits (ca.toNat * cb.toNat / 2 ^ w.bits)).setWidth 64
          some ([moviI rlo lo64, moviI rhi hi64], maskNone)

/-- Lower `.umulw w.bits` / `.smulw w.bits` (`w ∈ {.W32, .W64}`), supporting `.mulxFast`. -/
@[expose] def opMulwIns (w : Width) (isSigned : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits))
    (dlo dhi : PDst Reg64 RegMm CondCode (.bits w.bits)) (vh : VariantHint) :
    Option (List Instr × FlagMask) :=
  PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dlo
    (fun rlo => PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) dhi
      (fun rhi =>
        if rlo == rhi then none
        else if !isSigned && vh == .mulxFast then opMulwFastIns w pa pb rlo rhi
        else argToBitsI w .r10 pa >>= fun da => argToBitsI w .r11 pb >>= fun db =>
          let mulDir := x64InsI w (if isSigned then .imul1 (.reg (regW w .r11))
                                               else .mul (.reg (regW w .r11)))
          let seq :=
            if rlo == .rax && rhi == .rdx then [da, db, movI .rax .r10, mulDir]
            else if rlo == .rdx && rhi == .rax then
              [da, db, movI .rax .r10, mulDir, movI .r10 .rax, movI .rax .rdx, movI .rdx .r10]
            else if rlo == .rax then
              [da, db, movI .rax .r10, movI .r10 .rdx, mulDir, movI rhi .rdx, movI .rdx .r10]
            else if rhi == .rdx then
              [da, db, movI rlo .rax, movI .rax .r10, mulDir,
               movI .r10 rlo, movI rlo .rax, movI .rax .r10]
            else if rlo == .rdx then
              [da, db, movI rhi .rax, movI .rax .r10, mulDir,
               movI .r10 rhi, movI rhi .rdx, movI .rdx .rax, movI .rax .r10]
            else if rhi == .rax then
              [da, db, movI rlo .rdx, movI .rax .r10, mulDir,
               movI .r10 rlo, movI rlo .rax, movI .rax .rdx, movI .rdx .r10]
            else
              [da, db, movI rlo .rax, movI rhi .rdx, movI .rax .r10, mulDir,
               movI .r10 rlo, movI rlo .rax, movI .rax .r10,
               movI .r10 rhi, movI rhi .rdx, movI .rdx .r10]
          some (seq, maskAll))
      (fun _ => none) (fun _ => none))
    (fun _ => none) (fun _ => none)

/-- Fast immediate-count `shrd`/`shld` sequence (`X4`): 1 insn when `dstArg == .gpr rd`,
2 insns when `srcArg != .gpr rd` (zero scratch clobbers), 3 insns via `.r11` when
`srcArg == .gpr rd` (preserving `.r10`), and 4-insn fallback for two-immediate inputs. -/
@[expose] def funnelImmSeq (w : Width) (isRight : Bool)
    (dstArg srcArg : PArg Reg64 RegMm CondCode (.bits w.bits))
    (dDst dSrc : Instr) (cnt : ShiftCountExpr) (rd : Reg64) : List Instr :=
  let mkSh (d s : Reg64) : Instr :=
    x64InsI w (if isRight then .shrd (.reg (regW w d)) (regW w s) cnt
                          else .shld (.reg (regW w d)) (regW w s) cnt)
  let fb := [dDst, dSrc, mkSh .r11 .r10, movWI w rd .r11]
  PArg.casesOn (motive := fun t _ => (Val t → List Instr) → List Instr) dstArg
    (fun rDst _ => PArg.casesOn (motive := fun t _ => (Val t → List Instr) → List Instr) srcArg
      (fun rSrc _ =>
        if rDst == rd then [mkSh rd rSrc]
        else if rSrc != rd then [movWI w rd rDst, mkSh rd rSrc]
        else [movWI w .r11 rDst, mkSh .r11 rSrc, movWI w rd .r11])
      (fun _ _ => fb) (fun _ _ => fb) (fun cSrc kk => kk cSrc) fun cSrc =>
        (if rDst == rd then [] else [movWI w rd rDst]) ++
          [moviI .r10 (cSrc.setWidth 64), mkSh rd .r10])
    (fun _ _ => fb) (fun _ _ => fb) (fun cDst kk => kk cDst) fun cDst =>
      PArg.casesOn (motive := fun _ _ => List Instr) srcArg
        (fun rSrc => if rSrc != rd then [moviI rd (cDst.setWidth 64), mkSh rd rSrc]
          else [moviI .r11 (cDst.setWidth 64), mkSh .r11 rSrc, movWI w rd .r11])
        (fun _ => fb) (fun _ => fb) (fun _ => fb)

/-- Lower `.fshl w.bits` / `.fshr w.bits` (`w ∈ {.W32, .W64}`) via `shld`/`shrd`.
Note `shld dst src` computes high bits of `(dst ++ src) <<< c`; `shrd dst src` computes low
bits of `(src ++ dst) >>> c`, so `fshr` passes `dst := lo`, `src := hi`. -/
@[expose] def opFunnelIns (w : Width) (isRight : Bool)
    (pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  let dstArg := if isRight then pb else pa
  let srcArg := if isRight then pa else pb
  let mkShift (cnt : ShiftCountExpr) : Instr :=
    x64InsI w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) cnt
                          else .shld (.reg (regW w .r11)) (regW w .r10) cnt)
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pc
    (fun rc _ => argToBitsI w .r11 dstArg >>= fun dDst => argToBitsI w .r10 srcArg >>= fun dSrc =>
      let sh := mkShift .cl
      if rd == .rcx then
        let mvRcx := if rc == .rcx then [] else [movI .rcx rc]
        some ([dDst, dSrc] ++ mvRcx ++ [sh, movWI w .rcx .r11], maskAll)
      else if rc == rd then
        some ([dDst, dSrc,
               x64InsI .W64 (.xor (.reg (q .rcx)) (.reg (q rd))),
               x64InsI .W64 (.xor (.reg (q rd)) (.reg (q .rcx))),
               x64InsI .W64 (.xor (.reg (q .rcx)) (.reg (q rd))),
               sh, movI .rcx rd, movWI w rd .r11], maskAll)
      else
        let mvRcx := if rc == .rcx then [] else [movI .rcx rc]
        some ([dDst, dSrc, movI rd .rcx] ++ mvRcx ++ [sh, movI .rcx rd, movWI w rd .r11], maskAll))
    (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c) fun c =>
      let cnt := c.toNat % w.bits
      if cnt == 0 then opCopyBitsIns w dstArg rd
      else argToBitsI w .r11 dstArg >>= fun dDst => argToBitsI w .r10 srcArg >>= fun dSrc =>
        let immCnt := ShiftCountExpr.imm8 (.int64 (Int64.ofNat cnt))
        some (funnelImmSeq w isRight dstArg srcArg dDst dSrc immCnt rd, maskAll)

/-! ## 4. Top-level `supportsScalarOp`, `op`, `load`, `store`, and `x64Gpr` -/

/-- Map IR `PrefetchHint` to Kraken x64 `PrefetchLevel`. -/
@[expose] def x64PrefetchLevel (h : PrefetchHint) : PrefetchLevel :=
  PrefetchHint.casesOn h .t0 .t1

/-- Pure `Bool` kernel-`rfl`-safe 1-for-1 scalar opcode predicate for `x64Gpr`. -/
@[expose] def x64SupportsScalarOp {sig rs : List Ty} (code : OpCode sig rs)
    (_args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  let bw (n : Nat) := x64BitWidths.contains n
  let ww (n : Nat) := x64WideWidths.contains n
  let bitsOk (t : Ty) := Ty.casesOn t false bw (fun _ => false) (fun _ _ => false)
  let boolOrBits (t : Ty) := Ty.casesOn t true bw (fun _ => false) (fun _ _ => false)
  let f1 {α : Type} (_ : α) := false
  let f2 {α β : Type} (_ : α) (_ : β) := false
  let f3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := false
  @OpCode.casesOn (fun _ _ _ => Bool) sig rs code
    boolOrBits bitsOk bitsOk bitsOk bitsOk boolOrBits boolOrBits boolOrBits boolOrBits f2
    bitsOk bitsOk bitsOk bitsOk bitsOk ww ww
    (fun t => Ty.casesOn t false (fun n => [16, 32, 64].contains n)
      (fun _ => false) (fun _ _ => false))
    bw bw f1 bw bw (fun _ t _ _ => bitsOk t) bitsOk (fun _ _ _ => false)
    (fun m n => bw m && bw n && Nat.ble (m + 1) n)
    (fun m n => bw m && bw n && Nat.ble (m + 1) n)
    (fun m n => bw m && bw n && Nat.ble (n + 1) m)
    bw ww ww ww ww bw bw bw bw f1 f1 f1 f1 f2 f2
    (fun s d _ => Ty.casesOn s false (fun m => Ty.casesOn d false
      (fun n => bw m && bw n) (fun _ => false) (fun _ _ => false))
      (fun _ => false) (fun _ _ => false))
    f2 f1 f2 f2 false false false f2 f1 f2 f3 f3 f2 f2
    f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => false) f2 f2 f2 f2 f2 f2
    (fun _ => true) boolOrBits

/-- Lower a scalar `OpCode` into an instruction list and its flag clobber mask. -/
@[expose] def x64OpIns {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (dsts : Tup (PDst Reg64 RegMm CondCode) rs)
    (vh : VariantHint) : Option (List Instr × FlagMask) :=
  let R := Option (List Instr × FlagMask)
  let gprD {t : Ty} (pd : PDst Reg64 RegMm CondCode t) (f : Reg64 → R) : R :=
    PDst.casesOn (motive := fun _ _ => R) pd f (fun _ => none) (fun _ => none)
  let bw1 (n : Nat) (pa : PArg Reg64 RegMm CondCode (.bits n))
      (f : (w : Width) → PArg Reg64 RegMm CondCode (.bits w.bits) → R) :=
    withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pa f
  let bw2 (n : Nat) (pa pb : PArg Reg64 RegMm CondCode (.bits n))
      (f : (w : Width) → PArg Reg64 RegMm CondCode (.bits w.bits) →
        PArg Reg64 RegMm CondCode (.bits w.bits) → R) :=
    withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w p => f w p.1 p.2
  let onCopy (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t] → Tup (PDst Reg64 RegMm CondCode) [t] →
      R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t
      (fun pas dsts => opCopyBoolIns pas.1 dsts.1)
      (fun n pas dsts => gprD dsts.1 fun rd => bw1 n pas.1 fun w pa' => opCopyBitsIns w pa' rd)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onBin (k : AluBinKind) (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t, t] →
      Tup (PDst Reg64 RegMm CondCode) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t, t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun rd =>
        bw2 n pas.1 pas.2.1 fun w a b => opBinIns w k a b rd vh)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onBoolOrBin (op : Bool → Bool → Bool) (insFn : Dst .W8 → Operand .W8 → Operation .W8)
      (k : AluBinKind) (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t, t] →
      Tup (PDst Reg64 RegMm CondCode) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t, t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t
      (fun pas dsts => opBoolBinIns op insFn pas.1 pas.2.1 dsts.1)
      (fun n pas dsts => gprD dsts.1 fun rd =>
        bw2 n pas.1 pas.2.1 fun w a b => opBinIns w k a b rd vh)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onShift (sk : ShiftKind) (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t, t] →
      Tup (PDst Reg64 RegMm CondCode) [t] → R :=
    Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t, t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun rd =>
        bw2 n pas.1 pas.2.1 fun w a b => opShiftIns w sk a b rd)
      (fun _ _ _ => none) (fun _ _ _ _ => none)
  let onBitcnt (bk : BitcntKind) (n : Nat) (pas : Tup (PArg Reg64 RegMm CondCode) [.bits n])
      (dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]) :=
    gprD dsts.1 fun rd => bw1 n pas.1 fun w pa' => opBitcntIns w bk pa' rd
  let onDiv (sgn rem : Bool) (n : Nat) (pas : Tup (PArg Reg64 RegMm CondCode) [.bits n, .bits n])
      (dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]) :=
    gprD dsts.1 fun rd => bw2 n pas.1 pas.2.1 fun w a b => opDivIns w sgn rem a b rd
  let onFunnel (isRight : Bool) (n : Nat)
      (pas : Tup (PArg Reg64 RegMm CondCode) [.bits n, .bits n, .bits n])
      (dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n]) :=
    gprD dsts.1 fun rd =>
      withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
          PArg Reg64 RegMm CondCode (.bits k) × PArg Reg64 RegMm CondCode (.bits k)) n
        (pas.1, pas.2.1, pas.2.2.1) fun w p => opFunnelIns w isRight p.1 p.2.1 p.2.2 rd
  let onMulw (sgn : Bool) (n : Nat) (pas : Tup (PArg Reg64 RegMm CondCode) [.bits n, .bits n])
      (dsts : Tup (PDst Reg64 RegMm CondCode) [.bits n, .bits n]) :=
    withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k) × PDst Reg64 RegMm CondCode (.bits k) ×
        PDst Reg64 RegMm CondCode (.bits k)) n (pas.1, pas.2.1, dsts.1, dsts.2.1)
      fun w p => opMulwIns w sgn p.1 p.2.1 p.2.2.1 p.2.2.2 vh
  let n0 {γ δ : Type} (_ : γ) (_ : δ) : R := none
  let n1 {α : Type} {γ δ : α → Type} (a : α) (_ : γ a) (_ : δ a) : R := none
  let n2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) (_ : γ a b) (_ : δ a b) : R := none
  let n3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε)
      (_ : γ a b c) (_ : δ a b c) : R := none
  @OpCode.casesOn (fun s r _ => Tup (PArg Reg64 RegMm CondCode) s →
      Tup (PDst Reg64 RegMm CondCode) r → R) sig rs code
    onCopy (onBin .add) (onBin .sub) (onBin .mul)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun rd => bw1 n pas.1 fun w pa' => opNegIns w pa' rd)
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (onBoolOrBin (· && ·) .and .and) (onBoolOrBin (· || ·) .or .or) (onBoolOrBin (· ^^ ·) .xor .xor)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t
      (fun pas dsts => opBoolNotIns pas.1 dsts.1)
      (fun n pas dsts => gprD dsts.1 fun rd => bw1 n pas.1 fun w pa' => opNotIns w pa' rd)
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    n2 (onShift .shl) (onShift .lshr) (onShift .ashr) (onShift .rotl) (onShift .rotr)
    (onFunnel false) (onFunnel true)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 (opBswapIns n pas.1))
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (onBitcnt .clz) (onBitcnt .cls) n1 (onBitcnt .ctz) (onBitcnt .popcnt)
    (fun co t m h => Ty.casesOn (motive := fun t => (h : m = t.mask) →
        Tup (PArg Reg64 RegMm CondCode) [t, t] → Tup (PDst Reg64 RegMm CondCode) [m] → R) t
      (fun _ _ _ => none)
      (fun n h pas dsts => bw2 n pas.1 pas.2.1 fun w a b =>
        opCmpIns w co a b (cast (congrArg (PDst Reg64 RegMm CondCode) h) dsts.1))
      (fun _ _ _ _ => none) (fun _ _ _ _ _ => none) h)
    (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [.bool, t, t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → R) t (fun _ _ => none)
      (fun n pas dsts => gprD dsts.1 fun rd => bw2 n pas.2.1 pas.2.2.1 fun w a b =>
        opSelectIns w pas.1 a b rd)
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    (fun _ _ _ => n0)
    (fun m n pas dsts => gprD dsts.1 (opZextIns m n pas.1))
    (fun m n pas dsts => gprD dsts.1 (opSextIns m n pas.1))
    (fun m n pas dsts => gprD dsts.1 (opTruncIns m n pas.1))
    (fun n pas dsts => gprD dsts.1 fun rd =>
      if x64BitWidths.contains n then opOfBoolIns pas.1 rd else none)
    (fun n pas dsts => withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k) × PDst Reg64 RegMm CondCode (.bits k)) n
      (pas.1, pas.2.1, dsts.1) fun w p => opAddcIns w p.1 p.2.1 pas.2.2.1 p.2.2 dsts.2.1 vh)
    (fun n pas dsts => withWideWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
        PArg Reg64 RegMm CondCode (.bits k) × PDst Reg64 RegMm CondCode (.bits k)) n
      (pas.1, pas.2.1, dsts.1) fun w p => opSubbIns w p.1 p.2.1 pas.2.2.1 p.2.2 dsts.2.1)
    (onMulw false) (onMulw true)
    (onDiv false false) (onDiv true false) (onDiv false true) (onDiv true true)
    n1 n1 n1 n1 n2 n2
    (fun t u _ => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
        Tup (PDst Reg64 RegMm CondCode) [u] → R) t (fun _ _ => none)
      (fun m pas dsts => Ty.casesOn (motive := fun u => Tup (PDst Reg64 RegMm CondCode) [u] → R) u
        (fun _ => none)
        (fun n dsts => gprD dsts.1 fun rd =>
          if x64BitWidths.contains n then bw1 m pas.1 fun w pa' => opCopyBitsIns w pa' rd else none)
        (fun _ _ => none) (fun _ _ _ => none) dsts)
      (fun _ _ _ => none) (fun _ _ _ _ => none))
    n2 n1 n2 n2 n0 n0 n0 n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0)
    n2 n2 n2 n2 n2 n2
    (fun hint pas _ =>
      let xh := x64PrefetchLevel hint
      PArg.casesOn (motive := fun t _ => (Val t → R) → R) pas.1
        (fun rs _ => some ([x64InsI .W64 (.prefetch xh (atReg rs))], maskNone))
        (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
        fun c => some ([moviI .r11 c, x64InsI .W64 (.prefetch xh (atReg .r11))], maskNone))
    onCopy pas dsts

/-- Lower a scalar `OpCode` into x64 directives and its flag clobber mask. -/
@[expose] def x64Op {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (vh : VariantHint) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64OpIns code pas dsts vh)

/-- Lower a scalar memory load of type `t` into `rd` (instruction list). -/
@[expose]
def x64LoadIns (t : Ty) (rd : Reg64) (a : AddrArg Reg64) : Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none else
  let pre := (addrToExprIns a).1
  let addr := (addrToExprIns a).2.1
  let clob := (addrToExprIns a).2.2
  match t with
  | .bool | .bits 8 =>
    some (pre ++ [x64InsI .W32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W8))], clob)
  | .bits 16 =>
    some (pre ++ [x64InsI .W32 (.movzx (.reg (d rd)) (.mem addr : RegOrMem .W16))], clob)
  | .bits 32 =>
    some (pre ++ [x64InsI .W32 (.mov (.reg (d rd)) (.mem addr))], clob)
  | .bits 64 =>
    some (pre ++ [x64InsI .W64 (.mov (.reg (q rd)) (.mem addr))], clob)
  | _ => none

/-- Lower a scalar memory load of type `t` into `rd`. -/
@[expose]
def x64Load (t : Ty) (rd : Reg64) (a : AddrArg Reg64) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64LoadIns t rd a)

/-- Lower a fused sign-extending load `rd := (load (.bits m) a).signExtend 64` (`movs{b,w,l}q`). -/
@[expose] def x64LoadSextIns (m n : Nat) (rd : Reg64) (a : AddrArg Reg64) :
    Option (List Instr × FlagMask) :=
  if !(x64AddrValid a && Nat.blt m n && Nat.ble n 64) then none else
  let pre := (addrToExprIns a).1
  let addr := (addrToExprIns a).2.1
  let clob := (addrToExprIns a).2.2
  match m with
  | 8 => some (pre ++ [x64InsI .W64 (.movsx (.reg (q rd)) (.mem addr : RegOrMem .W8))], clob)
  | 16 => some (pre ++ [x64InsI .W64 (.movsx (.reg (q rd)) (.mem addr : RegOrMem .W16))], clob)
  | 32 => some (pre ++ [x64InsI .W64 (.movsx (.reg (q rd)) (.mem addr : RegOrMem .W32))], clob)
  | _ => none

/-- Lower a fused sign-extending load (see `x64LoadSextIns`). -/
@[expose]
def x64LoadSext (m n : Nat) (rd : Reg64) (a : AddrArg Reg64) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64LoadSextIns m n rd a)

/-- Lower a scalar memory store of type `t` (instruction list). -/
@[expose] def x64StoreIns (t : Ty) (pa : PArg Reg64 RegMm CondCode t) (a : AddrArg Reg64) :
    Option (List Instr × FlagMask) :=
  Ty.casesOn (motive := fun t => PArg Reg64 RegMm CondCode t → Option (List Instr × FlagMask)) t
    (fun pa =>
      if !x64AddrValid a then none else
      let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
      let clob := (addrToExprIns a).2.2
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pa
        (fun r _ => some (pre ++ [x64InsI .W8 (.mov (.mem addr) (.reg (b8 r)))], clob))
        (fun _ _ => none)
        (fun cc _ => some (x64InsI .W8 (.setcc cc (.reg (b8 .r11))) ::
          pre ++ [x64InsI .W8 (.mov (.mem addr) (.reg (b8 .r11)))], clob))
        (fun b kk => kk b) fun b =>
          some (pre ++ [x64InsI .W8 (.mov (.mem addr) (.imm (.int64 (Int64.ofNat b.toNat))))],
            clob))
    (fun n pa =>
      if !x64AddrValid a then none else
      withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pa fun w pa' =>
        let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
        let clob := (addrToExprIns a).2.2
        PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
            Option (List Instr × FlagMask)) pa'
          (fun r _ => some (pre ++ [x64InsI w (.mov (.mem addr) (.reg (regW w r)))], clob))
          (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c) fun c =>
            if w != .W64 || fitsImm32 (c.setWidth 64) then
              some (pre ++ [x64InsI w (.mov (.mem addr) (immBitsOp w c))], clob)
            else some (pre ++ [moviI .r11 (c.setWidth 64),
              x64InsI .W64 (.mov (.mem addr) (.reg (q .r11)))], clob))
    (fun _ _ => none) (fun _ _ _ => none) pa

/-- Lower a scalar memory store of type `t`. -/
@[expose] def x64Store (t : Ty) (pa : PArg Reg64 RegMm CondCode t) (a : AddrArg Reg64) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64StoreIns t pa a)

/-- Whether `c` fits in an unsigned 8-bit immediate (`0..255`). -/
@[expose] def fitsUImm8 (c : BitVec 64) : Bool :=
  (c >>> 8) == 0#64

/-- Emit `test` setting flags for `a &&& b` at width `w`. -/
@[expose] def testDirectIns (w : Width) (pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)) :
    Option (List Instr) :=
  let regImm (rx : Reg64) (cy : BitVec w.bits) : List Instr :=
    if (w == .W32 || w == .W64) && fitsUImm8 (cy.setWidth 64) then
      [x64InsI .W8 (.test (.reg (b8 rx)) (immBitsOp .W8 (cy.setWidth 8)))]
    else if w != .W64 || fitsImm32 (cy.setWidth 64) then
      [x64InsI w (.test (.reg (regW w rx)) (immBitsOp w cy))]
    else if fitsUImm32 (cy.setWidth 64) then
      [x64InsI .W32 (.test (.reg (d rx)) (immBitsOp .W32 (cy.setWidth 32)))]
    else [moviI .r10 (cy.setWidth 64), x64InsI w (.test (.reg (regW w rx)) (.reg (regW w .r10)))]
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pa
    (fun rx _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) →
        Option (List Instr)) pb
      (fun ry _ => some [x64InsI w (.test (.reg (regW w rx)) (.reg (regW w ry)))])
      (fun _ _ => none) (fun _ _ => none) (fun cy kk => kk cy) fun cy => some (regImm rx cy))
    (fun _ _ => none) (fun _ _ => none) (fun cx kk => kk cx) fun cx =>
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pb
        (fun ry _ => some (regImm ry cx)) (fun _ _ => none) (fun _ _ => none) (fun cy kk => kk cy)
        fun cy => some [moviI .r11 (cx.setWidth 64), moviI .r10 (cy.setWidth 64),
          x64InsI w (.test (.reg (regW w .r11)) (.reg (regW w .r10)))]

/-- Lower fused `(pa &&& pb) ==/!= 0` bit-test (`neg = false` -> `== 0`, `true` -> `!= 0`). -/
@[expose] def x64TestOpIns (n : Nat) (neg : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask) :=
  withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
                          PArg Reg64 RegMm CondCode (.bits k)) n (pa, pb) fun w p =>
    let pa' := p.1; let pb' := p.2
    let wantCc : CondCode := if neg then .nz else .z
    PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
      (fun rd =>
        let fb (a b : PArg Reg64 RegMm CondCode (.bits w.bits)) :=
          testDirectIns w a b >>= fun t => some (t ++ setccOnlyIns rd wantCc, maskAll)
        PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
            Option (List Instr × FlagMask)) pa'
          (fun r _ => fb (.gpr r) pb') (fun v _ => fb (.vec v) pb') (fun _ _ => none)
          (fun cx kk => kk cx) fun cx =>
            PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
                Option (List Instr × FlagMask)) pb'
              (fun r _ => fb (.imm cx) (.gpr r)) (fun v _ => fb (.imm cx) (.vec v))
              (fun _ _ => none) (fun cy kk => kk cy) fun cy =>
                let res := (if neg then CmpOp.ne else CmpOp.eq).evalBits (cx &&& cy) 0#w.bits
                some ([moviI rd (BitVec.ofNat 64 res.toNat)], maskNone))
      (fun _ => none)
      (fun cc => if cc == wantCc then testDirectIns w pa' pb' >>= fun t => some (t, maskAll)
        else none)

/-- Lower fused `(pa &&& pb) ==/!= 0` bit-test into x64 directives. -/
@[expose] def x64TestOp (n : Nat) (neg : Bool)
    (pa pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64TestOpIns n neg pa pb pd)

/-- Emit `cmp` between memory operand `addr` and `pb` (`swapped = false` -> `[addr] - pb`,
`swapped = true` -> `pb - [addr]`). Uses `.r11` for immediates (leaving `.r10` for `addr`). -/
@[expose] def cmpMemCoreIns (w : Width) (addr : AddrExpr) (swapped : Bool)
    (pb : PArg Reg64 RegMm CondCode (.bits w.bits)) : Option (List Instr) :=
  PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr)) → Option (List Instr)) pb
    (fun ry _ =>
      if swapped then some [x64InsI w (.cmp (.reg (regW w ry)) (.regOrMem (.mem addr)))]
      else some [x64InsI w (.cmp (.mem addr) (.reg (regW w ry)))])
    (fun _ _ => none) (fun _ _ => none) (fun cy kk => kk cy) fun cy =>
      if swapped then
        some [moviI .r11 (cy.setWidth 64),
              x64InsI w (.cmp (.reg (regW w .r11)) (.regOrMem (.mem addr)))]
      else if w != .W64 || fitsImm32 (cy.setWidth 64) then
        some [x64InsI w (.cmp (.mem addr) (immBitsOp w cy))]
      else some [moviI .r11 (cy.setWidth 64), x64InsI w (.cmp (.mem addr) (.reg (regW w .r11)))]

/-- Lower fused `co.evalBits (load (.bits n) a) pb` via memory-operand `cmp{b,w,l,q}`. -/
@[expose] def x64CmpMemIns (co : CmpOp) (n : Nat) (a : AddrArg Reg64)
    (pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none else
  withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pb fun w pb' =>
    let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
    PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
      (fun rd => cmpMemCoreIns w addr false pb' >>= fun core =>
        some (pre ++ core ++ setccOnlyIns rd (condOf co), maskAll))
      (fun _ => none)
      (fun cc =>
        if cc == condOf co then cmpMemCoreIns w addr false pb' >>= fun core =>
          some (pre ++ core, maskAll)
        else if cc == condOf co.swap then cmpMemCoreIns w addr true pb' >>= fun core =>
          some (pre ++ core, maskAll)
        else none)

/-- Lower fused `co.evalBits (load (.bits n) a) pb` into x64 directives. -/
@[expose] def x64CmpMem (co : CmpOp) (n : Nat) (a : AddrArg Reg64)
    (pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64CmpMemIns co n a pb pd)

/-- Helper for `singleNonZeroByte?`: scans bytes `k - 1 .. 0` of `mask`. -/
@[expose] def singleNonZeroByteGo (mask : BitVec 64) :
    Nat → Option (Nat × BitVec 8) → Option (Nat × BitVec 8)
  | 0, found => found
  | k' + 1, found =>
    let b : BitVec 8 := (mask >>> (8 * k')).truncate 8
    if b == 0#8 then singleNonZeroByteGo mask k' found
    else Option.casesOn found (singleNonZeroByteGo mask k' (some (k', b))) (fun _ => none)

/-- If `mask` at width `w ∈ {.W16, .W32, .W64}` is non-zero in exactly one byte `k`,
return `(k, byte_k)` so `test{w,l,q} $mask, [addr]` narrows to `testb $byte_k, k[addr]`. -/
@[expose] def singleNonZeroByte? (w : Width) (mask : BitVec 64) : Option (Nat × BitVec 8) :=
  Width.casesOn w none (singleNonZeroByteGo mask 2 none)
    (singleNonZeroByteGo mask 4 none) (singleNonZeroByteGo mask 8 none)

/-- Add small byte offset `k` to an `AddrArg Reg64` when displacement stays `fitsImm32`
(keeping `.imm` forms as `none`). -/
@[expose] def addAddrByteOff? (a : AddrArg Reg64) (k : Nat) : Option (AddrArg Reg64) :=
  let dk : BitVec 64 := BitVec.ofNat 64 k
  AddrArg.casesOn a
    (fun r d => let d' := d.toBitVec + dk
      if fitsImm32 d' then some (.baseDisp r (Int64.ofBitVec d')) else none)
    (fun rb ri sc d => let d' := d.toBitVec + dk
      if fitsImm32 d' then some (.baseIdxDisp rb ri sc (Int64.ofBitVec d')) else none)
    (fun _ => none)

/-- Lower fused `(load (.bits n) a &&& pb) ==/!= 0` via memory-operand `test{b,w,l,q}`.
When `pb` is an immediate at `n ∈ {16, 32, 64}` with a single non-zero byte `b8` at offset `k`
and `addAddrByteOff? a k` stays `fitsImm32` and `x64AddrValid`, narrows to `testb $b8, k[a]`. -/
@[expose] def x64TestMemIns (n : Nat) (neg : Bool) (a : AddrArg Reg64)
    (pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none else
  withWidth (F := fun k => PArg Reg64 RegMm CondCode (.bits k)) n pb fun w pb' =>
    let narrow? : Option (List Instr) :=
      match pb' with
      | .imm cy =>
        (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
          (addAddrByteOff? a k).bind fun a' =>
            if x64AddrValid a' then
              let pre' := (addrToExprIns a').1; let addr' := (addrToExprIns a').2.1
              some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 b8))])
            else none
      | _ => none
    let emitted? : Option (List Instr) :=
      narrow? <|>
        let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
        let core? : Option (List Instr) :=
          match pb' with
          | .gpr ry => some [x64InsI w (.test (.mem addr) (.reg (regW w ry)))]
          | .imm cy =>
            if w != .W64 || fitsImm32 (cy.setWidth 64) then
              some [x64InsI w (.test (.mem addr) (immBitsOp w cy))]
            else if fitsUImm32 (cy.setWidth 64) then
              some [x64InsI .W32 (.test (.mem addr) (immBitsOp .W32 (cy.setWidth 32)))]
            else some [moviI .r11 (cy.setWidth 64),
              x64InsI w (.test (.mem addr) (.reg (regW w .r11)))]
          | .vec _ => none
        core?.map (pre ++ ·)
    let wantCc : CondCode := if neg then .nz else .z
    PDst.casesOn (motive := fun _ _ => Option (List Instr × FlagMask)) pd
      (fun rd => emitted? >>= fun ins => some (ins ++ setccOnlyIns rd wantCc, maskAll))
      (fun _ => none)
      (fun cc => if cc == wantCc then emitted? >>= fun ins => some (ins, maskAll) else none)

/-- Lower fused `(load (.bits n) a &&& pb) ==/!= 0` into x64 directives. -/
@[expose] def x64TestMem (n : Nat) (neg : Bool) (a : AddrArg Reg64)
    (pb : PArg Reg64 RegMm CondCode (.bits n)) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64TestMemIns n neg a pb pd)

/-- Lower fused `zext 32 64`-indexed `(load (.bits n) (rb + (zext 32 64 ri <<< sc) + disp) &&&
pb) ==/!= 0`. Explicitly zero-extends `ri` into `.r10` via `movl` rather than assuming `ri`
has zero upper 32 bits. -/
@[expose] def x64TestMemZextIdxIns (n : Nat) (neg : Bool) (rb ri : Reg64) (sc : AddrScale)
    (disp : Int64) (pb : PArg Reg64 RegMm CondCode (.bits n))
    (pd : PDst Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) :=
  if !fitsImm32 disp.toBitVec then none
  else
    (x64TestMemIns n neg (.baseIdxDisp rb .r10 sc disp) pb pd).map fun (ins, clob) =>
      (movWI .W32 .r10 ri :: ins, clob)

/-- Lower fused `zext 32 64`-indexed `(load (.bits n) ... &&& pb) ==/!= 0` into x64 directives. -/
@[expose] def x64TestMemZextIdx (n : Nat) (neg : Bool) (rb ri : Reg64) (sc : AddrScale)
    (disp : Int64) (pb : PArg Reg64 RegMm CondCode (.bits n))
    (pd : PDst Reg64 RegMm CondCode .bool) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64TestMemZextIdxIns n neg rb ri sc disp pb pd)

/-- Map scalar binary arithmetic/logic `OpCode` to `AluBinKind`. -/
@[expose] def x64AluMemKind? {n : Nat}
    (code : OpCode [.bits n, .bits n] [.bits n]) : Option AluBinKind :=
  let onB (k : AluBinKind) (t : Ty) :=
    Ty.casesOn t none (fun _ => some k) (fun _ => none) (fun _ _ => none)
  let n1 {α : Type} (_ : α) : Option AluBinKind := none
  let n2 {α β : Type} (_ : α) (_ : β) : Option AluBinKind := none
  let n3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) : Option AluBinKind := none
  @OpCode.casesOn (fun _ _ _ => Option AluBinKind) _ _ code
    n1 (onB .add) (onB .sub) (onB .mul) n1 (onB .and) (onB .or) (onB .xor) n1 n2
    n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => none) n1 (fun _ _ _ => none)
    n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => none)
    n2 n1 n2 n2 none none none n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1
    (fun _ _ _ _ => none) n2 n2 n2 n2 n2 n2 n1 n1

/-- Lower binary op with one memory operand into `rd` (`memRhs = false` => `op mem pb`). -/
@[expose] def x64AluMemIns (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n]) (memRhs : Bool)
    (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n)) (rd : Reg64) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none else
  Option.casesOn (x64AluMemKind? code) none fun k =>
    if !(memRhs || k.isComm) || (k == .mul && n == 8) then none else
    withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m)) n pb fun w pb' =>
      let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
      let alu := aluBinI w k rd (.regOrMem (.mem addr))
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pb'
        (fun rs _ =>
          if rs == rd then some (pre ++ [alu], maskAll)
          else if a.regs.contains rd then none
          else some ([movWI w rd rs] ++ pre ++ [alu], maskAll))
        (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
          if a.regs.contains rd then none
          else some ([moviI rd (cb.setWidth 64)] ++ pre ++ [alu], maskAll)

/-- Lower memory-operand binary ALU op into x64 directives. -/
@[expose] def x64AluMem (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n]) (memRhs : Bool)
    (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n)) (rd : Reg64) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64AluMemIns n code memRhs a pb rd)

/-- Lower `jnz` on low byte at `[a]` (`cmpb $0, [a]; jcc cc l`). -/
@[expose] def x64JnzMemIns (a : AddrArg Reg64) (inv : Bool) (l : Sym) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none else
  let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
  let cc : CondCode := if inv then .z else .nz
  some (pre ++ [x64InsI .W8 (.cmp (.mem addr) (immBitsOp .W8 0#8)),
                x64InsI .W64 (.jcc cc l)], maskAll)

/-- Lower memory-operand `jnz` into x64 directives. -/
@[expose]
def x64JnzMem (a : AddrArg Reg64) (inv : Bool) (l : Sym) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64JnzMemIns a inv l)

/-- Supported memory read-modify-write ALU kinds (`add`, `sub`, `and`, `or`, `xor`). -/
inductive RmwKind | add | sub | and | or | xor
  deriving DecidableEq

/-- Map `OpCode` to `RmwKind` for memory read-modify-write. -/
@[expose] def x64RmwKind? {n : Nat}
    (code : OpCode [.bits n, .bits n] [.bits n]) : Option RmwKind :=
  Option.casesOn (x64AluMemKind? code) none fun k =>
    AluBinKind.casesOn k (some .add) (some .sub) (some .and) (some .or) (some .xor) none

/-- Memory-destination ALU instruction `[addr] := [addr] op src`. -/
@[expose] def rmwMemI (w : Width) (k : RmwKind) (addr : AddrExpr) (src : Operand w) : Instr :=
  RmwKind.casesOn k
    (x64InsI w (.add (.mem addr) src)) (x64InsI w (.sub (.mem addr) src))
    (x64InsI w (.and (.mem addr) src)) (x64InsI w (.or  (.mem addr) src))
    (x64InsI w (.xor (.mem addr) src))

/-- Lower `[a] := code [a] pb` using `inc`/`dec` (for `±1`) or `add`/`sub`/`and`/`or`/`xor`. -/
@[expose] def x64RmwMemIns (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n])
    (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n)) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none else
  Option.casesOn (x64RmwKind? code) none fun k =>
    withWidth (F := fun m => PArg Reg64 RegMm CondCode (.bits m)) n pb fun w pb' =>
      let pre := (addrToExprIns a).1; let addr := (addrToExprIns a).2.1
      PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
          Option (List Instr × FlagMask)) pb'
        (fun ry _ => some (pre ++ [rmwMemI w k addr (.reg (regW w ry))], maskAll))
        (fun _ _ => none) (fun _ _ => none) (fun cy kk => kk cy) fun cy =>
          if (k == .add && cy == 1#w.bits) || (k == .sub && cy == -1#w.bits) then
            some (pre ++ [x64InsI w (.inc (.mem addr))], maskDecInc)
          else if (k == .sub && cy == 1#w.bits) || (k == .add && cy == -1#w.bits) then
            some (pre ++ [x64InsI w (.dec (.mem addr))], maskDecInc)
          else if w != .W64 || fitsImm32 (cy.setWidth 64) then
            some (pre ++ [rmwMemI w k addr (immBitsOp w cy)], maskAll)
          else some (pre ++ [moviI .r11 (cy.setWidth 64),
            rmwMemI w k addr (.reg (regW w .r11))], maskAll)

/-- Lower fused memory RMW into x64 directives. -/
@[expose] def x64RmwMem (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n])
    (a : AddrArg Reg64) (pb : PArg Reg64 RegMm CondCode (.bits n)) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64RmwMemIns n code a pb)

/-- Lower `rd := (base? + (idx <<< sc.shift) + disp)` via 3-op `leaq`/`leal` (`maskNone`),
guarding against `%rsp` as SIB index and `disp` outside signed 32-bit range. -/
@[expose] def x64LeaArithIns (w : Nat) (base? : Option Reg64) (idx : Reg64) (sc : AddrScale)
    (disp : Int64) (rd : Reg64) : Option (List Instr × FlagMask) :=
  if !fitsImm32 disp.toBitVec then none
  else
    let mk (wd : Width) : Option (List Instr × FlagMask) :=
      match base? with
      | some rb =>
        if idx != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atSIB rb idx sc disp))], maskNone)
        else if sc == .s1 && rb != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atSIB idx rb .s1 disp))], maskNone)
        else none
      | none =>
        if idx != .rsp then
          some ([x64InsI wd (.lea (regW wd rd) (atIdx idx sc disp))], maskNone)
        else none
    match w with
    | 32 => mk .W32
    | 64 => mk .W64
    | _  => none

/-- Lower `rd := (base? + (idx <<< sc.shift) + disp)` into x64 directives. -/
@[expose] def x64LeaArith (w : Nat) (base? : Option Reg64) (idx : Reg64) (sc : AddrScale)
    (disp : Int64) (rd : Reg64) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64LeaArithIns w base? idx sc disp rd)

/-- Helper for `x64ZeroUpper32Op` once return type `[.bits 32]` and GPR dest `rd` are fixed. -/
@[expose] def x64ZeroUpper32Bits32 {sig : List Ty} (code : OpCode sig [.bits 32])
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (rd : Reg64) : Bool :=
  let writesRd32 (p : PArg Reg64 RegMm CondCode (.bits 32)) : Bool :=
    match p with | .imm _ => true | .gpr rs => rs != rd | _ => false
  let writesRdN {n : Nat} (p : PArg Reg64 RegMm CondCode (.bits n)) : Bool :=
    match p with | .imm _ => true | .gpr rs => rs != rd | _ => false
  let onSh (t : Ty) (h : [t] = [.bits 32]) (p : Tup (PArg Reg64 RegMm CondCode) [t, t]) : Bool :=
    match ((List.cons.inj h).1 ▸ p.2.1 : PArg Reg64 RegMm CondCode (.bits 32)) with
    | .imm cb => cb.toNat % 32 != 0 | .gpr _ => true | _ => false
  let onFun (useSecond : Bool) (n : Nat) (_ : [Ty.bits n] = [Ty.bits 32])
      (p : Tup (PArg Reg64 RegMm CondCode) [.bits n, .bits n, .bits n]) : Bool :=
    PArg.casesOn (motive := fun t _ => (Val t → Bool) → Bool) p.2.2.1
      (fun _ _ => true) (fun _ _ => false) (fun _ _ => false) (fun cb kk => kk cb)
      fun cb => cb.toNat % 32 != 0 || writesRdN (if useSecond then p.2.1 else p.1)
  let t1 {α : Type} {p : α → Prop} {γ : α → Type} (a : α) (_ : p a) (_ : γ a) := true
  let f0 {p : Prop} {γ : Type} (_ : p) (_ : γ) := false
  let f1 {α : Type} {p : α → Prop} {γ : α → Type} (a : α) (_ : p a) (_ : γ a) := false
  let f2 {α β : Type} {p : α → β → Prop} {γ : α → β → Type} (a : α) (b : β)
      (_ : p a b) (_ : γ a b) := false
  let f3 {α β δ : Type} {p : α → β → δ → Prop} {γ : α → β → δ → Type} (a : α) (b : β) (c : δ)
      (_ : p a b c) (_ : γ a b c) := false
  @OpCode.casesOn (fun s r _ => r = [.bits 32] → Tup (PArg Reg64 RegMm CondCode) s → Bool)
    sig [.bits 32] code
    (fun _ h p => writesRd32 ((List.cons.inj h).1 ▸ p.1)) t1 t1 t1 t1 t1 t1 t1 t1 f2
    onSh onSh onSh onSh onSh (onFun false) (onFun true) t1 t1 t1 f1 t1 t1 (fun _ _ _ _ => f0)
    (fun _ h p =>
      let ht := (List.cons.inj h).1
      let pa : PArg Reg64 RegMm CondCode (.bits 32) := ht ▸ p.2.1
      let pb : PArg Reg64 RegMm CondCode (.bits 32) := ht ▸ p.2.2.1
      let onCond : Bool := PArg.casesOn (motive := fun _ _ => Bool) pa
        (fun ra => PArg.casesOn (motive := fun _ _ => Bool) pb
          (fun rb => !(ra == rb && ra == rd)) (fun _ => true) (fun _ => true) (fun _ => true))
        (fun _ => true) (fun _ => true) (fun _ => true)
      PArg.casesOn (motive := fun t _ => (Val t → Bool) → Bool) p.1
        (fun _ _ => onCond) (fun _ _ => false) (fun _ _ => onCond) (fun b kk => kk b)
        fun b => writesRd32 (if b then pa else pb))
    (fun _ _ _ => f0) (fun m _ _ _ => m == 8 || m == 16) (fun m _ _ _ => m == 8 || m == 16)
    (fun m _ _ p => m == 64 && writesRdN p.1) t1 f1 f1 f1 f1 t1 t1 t1 t1 f1 f1 f1 f1 f2 f2
    (fun src _ _ _ p => Ty.casesOn (motive := fun s => PArg Reg64 RegMm CondCode s → Bool) src
      (fun _ => false) (fun m pa => m == 32 && writesRdN pa)
      (fun _ _ => false) (fun _ _ _ => false) p.1)
    f2 f1 f2 f2 f0 f0 f0 f2 f1 f2 f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => f0)
    f2 f2 f2 f2 f2 f2 f1 (fun _ h p => writesRd32 ((List.cons.inj h).1 ▸ p.1)) rfl pas

/-- `true` when `x64Op` writes `[.bits 32]` to `.gpr rd` with bits `32..63` guaranteed zero. -/
@[expose] def x64ZeroUpper32Op {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (dsts : Tup (PDst Reg64 RegMm CondCode) rs) :
    Bool :=
  List.casesOn (motive := fun r => OpCode sig r → Tup (PDst Reg64 RegMm CondCode) r → Bool) rs
    (fun _ _ => false)
    (fun t tl => List.casesOn (motive := fun tl => OpCode sig (t :: tl) →
        Tup (PDst Reg64 RegMm CondCode) (t :: tl) → Bool) tl
      (fun code dsts => Ty.casesOn (motive := fun t => OpCode sig [t] →
          Tup (PDst Reg64 RegMm CondCode) [t] → Bool) t
        (fun _ _ => false)
        (fun w code dsts =>
          if hw : w = 32 then
            PDst.casesOn (motive := fun _ _ => Bool)
              (hw ▸ dsts.1 : PDst Reg64 RegMm CondCode (.bits 32))
              (fun rd => x64ZeroUpper32Bits32 (hw ▸ code) pas rd) (fun _ => false) (fun _ => false)
          else false)
        (fun _ _ _ => false) (fun _ _ _ _ => false) code dsts)
      (fun _ _ _ _ => false)) code dsts

/-- Polarity-aware GPR `jnz`: `testb %r, %r; jnz/jz sym`. -/
@[expose] def x64JnzGpr (r : Reg64) (inv : Bool) (l : Sym) : List Directive × FlagMask :=
  (emitClean [x64InsI .W8 (.test (.reg (b8 r)) (.reg (b8 r))),
              x64InsI .W64 (.jcc (if inv then .z else .nz) l)], maskAll)

/-- Width at which `(r &&& mask) ==/!= 0` is equivalent to testing `SF` via `test %r, %r`:
matches width sign bits (`8`/`16`/`32`/`64`) and bit 31 (`0x80000000`) within `64`-bit GPRs. -/
@[expose] def signTestWidth? (n : Nat) (mask : BitVec n) : Option Width :=
  withWidth (F := fun k => BitVec k) n mask fun w mask' =>
    if mask' == (1#w.bits <<< (w.bits - 1)) then some w
    else Width.casesOn (motive := fun w => BitVec w.bits → Option Width) w
      (fun _ => none) (fun _ => none) (fun _ => none)
      (fun m => if m == 0x80000000#64 then some .W32 else none) mask'

/-- Lower fused `(r &&& mask) ==/!= 0` sign-bit branch (`neg = true` -> `!= 0` -> `js`, `false` ->
`== 0` -> `jns`) via macro-fusable `test %r, %r; js/jns`. -/
@[expose] def x64TestJccIns (neg : Bool) (n : Nat) (r : Reg64) (mask : BitVec n) (l : Sym) :
    Option (List Instr × FlagMask) :=
  (signTestWidth? n mask).map fun tw =>
    let cc : CondCode := if neg then .s else .ns
    ([x64InsI tw (.test (.reg (regW tw r)) (.reg (regW tw r))),
      x64InsI .W64 (.jcc cc l)], maskAll)

/-- Lower fused sign-bit branch `(r &&& mask) ==/!= 0` into x64 directives. -/
@[expose] def x64TestJcc (neg : Bool) (n : Nat) (r : Reg64) (mask : BitVec n) (l : Sym) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64TestJccIns neg n r mask l)

/-- Condition code holding the `.bool` GPR result simultaneously in flags after `x64Op`. -/
@[expose] def x64BoolFlagOut {sig : List Ty} (code : OpCode sig [.bool])
    (pas : Tup (PArg Reg64 RegMm CondCode) sig) (pd : PDst Reg64 RegMm CondCode .bool) :
    Option CondCode :=
  PDst.casesOn (motive := fun _ _ => Option CondCode) pd
    (fun _ =>
      let onBin (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t, t] → Option CondCode :=
        Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t, t] → Option CondCode) t
          (fun p =>
            let notVec (q : PArg Reg64 RegMm CondCode .bool) :=
              PArg.casesOn (motive := fun _ _ => Option CondCode) q
                (fun _ => some .nz) (fun _ => none) (fun _ => some .nz) (fun _ => some .nz)
            PArg.casesOn (motive := fun _ _ => Option CondCode) p.1
              (fun _ => notVec p.2.1) (fun _ => none) (fun _ => notVec p.2.1)
              (fun _ => PArg.casesOn (motive := fun _ _ => Option CondCode) p.2.1
                (fun _ => some .nz) (fun _ => none) (fun _ => some .nz) (fun _ => none)))
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none)
      let n0 {γ : Type} (_ : γ) : Option CondCode := none
      let n1 {α : Type} {γ : α → Type} (a : α) (_ : γ a) : Option CondCode := none
      let n2 {α β : Type} {γ : α → β → Type} (a : α) (b : β) (_ : γ a b) : Option CondCode := none
      let n3 {α β δ : Type} {γ : α → β → δ → Type} (a : α) (b : β) (c : δ) (_ : γ a b c) :
          Option CondCode := none
      @OpCode.casesOn (fun s _ _ => Tup (PArg Reg64 RegMm CondCode) s → Option CondCode)
        sig [.bool] code
        (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
            Option CondCode) t
          (fun p => PArg.casesOn (motive := fun _ _ => Option CondCode) p.1
            (fun _ => none) (fun _ => none) some (fun _ => none))
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none))
        n1 n1 n1 n1 onBin onBin onBin
        (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
            Option CondCode) t
          (fun p => PArg.casesOn (motive := fun _ _ => Option CondCode) p.1
            (fun _ => some .nz) (fun _ => none) (fun cc => some (x64NegCond cc)) (fun _ => none))
          (fun _ _ => none) (fun _ _ => none) (fun _ _ _ => none))
        n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0) n1 (fun _ _ _ => n0) n2 n2 n2
        n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => n0) n2 n1 n2 n2 n0 n0 n0 n2 n1
        n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => n0) n2 n2 n2 n2 n2 n2 n1 n1 pas)
    (fun _ => none) (fun _ => none)

/-- Operand order (`true` -> `lhs - rhs`, `false` -> `rhs - lhs`) whose compare flags survive
`opCmpIns`. -/
@[expose] def x64CmpFlagsOut (co : CmpOp) (w : Nat)
    (pa pb : PArg Reg64 RegMm CondCode (.bits w))
    (pd : PDst Reg64 RegMm CondCode .bool) : Option Bool :=
  if !x64BitWidths.contains w then none
  else PDst.casesOn (motive := fun _ _ => Option Bool) pd
    (fun _ => PArg.casesOn (motive := fun t _ => (Val t → Option Bool) → Option Bool) pa
      (fun _ _ => PArg.casesOn (motive := fun _ _ => Option Bool) pb
        (fun _ => some true) (fun _ => none) (fun _ => none) (fun _ => some true))
      (fun _ _ => none) (fun _ _ => none) (fun cx kk => kk cx) fun cx =>
        PArg.casesOn (motive := fun _ _ => Option Bool) pb
          (fun _ => some (!(!(w == 64) || fitsImm32 (cx.setWidth 64))))
          (fun _ => none) (fun _ => none) (fun _ => none))
    (fun _ => none)
    (fun cc =>
      let std : Option Bool :=
        if cc == condOf co then some true else if cc == condOf co.swap then some false else none
      PArg.casesOn (motive := fun t _ => (Val t → Option Bool) → Option Bool) pa
        (fun _ _ => PArg.casesOn (motive := fun _ _ => Option Bool) pb
          (fun _ => std) (fun _ => none) (fun _ => none) (fun _ => std))
        (fun _ _ => none) (fun _ _ => none) (fun cx kk => kk cx) fun cx =>
          PArg.casesOn (motive := fun _ _ => Option Bool) pb
            (fun _ =>
              if cc == condOf co.swap && (!(w == 64) || fitsImm32 (cx.setWidth 64)) then some false
              else std)
            (fun _ => none) (fun _ => none) (fun _ => std))

/-- ALU ops into `.gpr` that leave zero-comparison flags when `clob ≠ maskNone`
(`some true` = `==`/`!=` only, `some false` = full signed/unsigned vs `0`). -/
@[expose] def x64AluZeroOut {sig : List Ty} (w : Nat) (code : OpCode sig [.bits w])
    (pd : PDst Reg64 RegMm CondCode (.bits w)) : Option Bool :=
  PDst.casesOn (motive := fun _ _ => Option Bool) pd
    (fun _ =>
      let onB (b : Bool) (t : Ty) :=
        Ty.casesOn t none (fun _ => some b) (fun _ => none) (fun _ _ => none)
      let n1 {α : Type} (_ : α) : Option Bool := none
      let n2 {α β : Type} (_ : α) (_ : β) : Option Bool := none
      let n3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) : Option Bool := none
      @OpCode.casesOn (fun _ _ _ => Option Bool) sig [.bits w] code
        n1 (onB true) (onB true) n1 (onB true) (onB false) (onB false) (onB false) n1 n2
        n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 (fun _ _ _ _ => none) n1 (fun _ _ _ => none)
        n2 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n1 n2 n2 (fun _ _ _ => none)
        n2 n1 n2 n2 none none none n2 n1 n2 n3 n3 n2 n2 n1 n1 n1 n1 n1 n1 n1 n1
        (fun _ _ _ _ => none) n2 n2 n2 n2 n2 n2 n1 n1)
    (fun _ => none) (fun _ => none)

/-- Operand order (`true` -> `[a] - pb`, `false` -> `pb - [a]`) of `x64CmpMem`. -/
@[expose] def x64CmpMemFlagsOut (co : CmpOp) (pd : PDst Reg64 RegMm CondCode .bool) : Option Bool :=
  PDst.casesOn (motive := fun _ _ => Option Bool) pd
    (fun _ => some true) (fun _ => none)
    (fun cc => if cc == condOf co then some true else if cc == condOf co.swap then some false
      else none)

/-- `true` when `pas` consists solely of `.imm` arguments. -/
@[expose] def x64HasAllImm : {sig : List Ty} → Tup (PArg Reg64 RegMm CondCode) sig → Bool
  | [], () => true
  | _ :: _, (p, pas) =>
    PArg.casesOn (motive := fun _ _ => Bool) p
      (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => x64HasAllImm pas)

/-- Canonical 64-bit `AbiGprHolds` guarantee on `x64Gpr.op` outputs. -/
@[expose] def x64ZeroExtOp {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) : Bool :=
  if x64ZeroUpper32Op code pas dsts then true
  else
    let gprD {t : Ty} (d : Tup (PDst Reg64 RegMm CondCode) [t]) (f : Reg64 → Bool) : Bool :=
      PDst.casesOn (motive := fun _ _ => Bool) d.1 f (fun _ => false) (fun _ => false)
    let onCopy (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → Bool :=
      Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
          Tup (PDst Reg64 RegMm CondCode) [t] → Bool) t
        (fun p d => gprD d fun rd => PArg.casesOn (motive := fun _ _ => Bool) p.1
          (fun r => r != rd) (fun _ => false) (fun _ => false) (fun _ => true))
        (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false)
    let onBool2 (t : Ty) : Tup (PArg Reg64 RegMm CondCode) [t, t] →
        Tup (PDst Reg64 RegMm CondCode) [t] → Bool :=
      Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t, t] →
          Tup (PDst Reg64 RegMm CondCode) [t] → Bool) t
        (fun p d => gprD d fun _ => x64HasAllImm p)
        (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false)
    let f0 {γ δ : Type} (_ : γ) (_ : δ) := false
    let f1 {α : Type} {γ δ : α → Type} (a : α) (_ : γ a) (_ : δ a) := false
    let f2 {α β : Type} {γ δ : α → β → Type} (a : α) (b : β) (_ : γ a b) (_ : δ a b) := false
    let f3 {α β ε : Type} {γ δ : α → β → ε → Type} (a : α) (b : β) (c : ε)
        (_ : γ a b c) (_ : δ a b c) := false
    @OpCode.casesOn (fun s r _ => Tup (PArg Reg64 RegMm CondCode) s →
        Tup (PDst Reg64 RegMm CondCode) r → Bool) sig rs code
      onCopy f1 f1 f1 f1 onBool2 onBool2 onBool2
      (fun t => Ty.casesOn (motive := fun t => Tup (PArg Reg64 RegMm CondCode) [t] →
          Tup (PDst Reg64 RegMm CondCode) [t] → Bool) t
        (fun p d => gprD d fun _ => x64HasAllImm p)
        (fun _ _ _ => false) (fun _ _ _ => false) (fun _ _ _ _ => false))
      f2 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => f0) f1 (fun _ _ _ => f0)
      (fun _ n _ d => gprD d fun _ => x64BitWidths.contains n) f2 f2
      (fun n _ d => gprD d fun _ => x64BitWidths.contains n)
      f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f1 f2 f2 (fun _ _ _ => f0) f2 f1 f2 f2 f0 f0 f0 f2 f1 f2
      f3 f3 f2 f2 f1 f1 f1 f1 f1 f1 f1 f1 (fun _ _ _ _ => f0) f2 f2 f2 f2 f2 f2 f1 onCopy pas dsts

/-- `true` when immediate `c64` at width `n` forces a scratch load in `code` on x86-64. -/
@[expose] def x64PreferRegImm {sig rs : List Ty} (code : OpCode sig rs) (n : Nat)
    (c64 : BitVec 64) : Bool :=
  let dflt := n == 64 && !fitsImm32 c64
  let d1 {α : Type} (_ : α) := dflt
  let d2 {α β : Type} (_ : α) (_ : β) := dflt
  let d3 {α β γ : Type} (_ : α) (_ : β) (_ : γ) := dflt
  let f1 {α : Type} (_ : α) := false
  let f2 {α β : Type} (_ : α) (_ : β) := false
  @OpCode.casesOn (fun _ _ _ => Bool) sig rs code
    f1 d1 d1 d1 f1
    (fun t => Ty.casesOn t dflt
      (fun _ => dflt && c64 != 0xff#64 && c64 != 0xffff#64 && c64 != 0xffffffff#64)
      (fun _ => dflt) (fun _ _ => dflt))
    d1 d1 f1 d2 f1 f1 f1 f1 f1 f1 f1 d1 d1 d1 d1 d1 d1
    (fun _ _ _ _ => dflt) d1 (fun _ _ _ => dflt) f2 f2 f2 d1
    d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d1 d2 d2 (fun _ _ _ => false)
    d2 d1 d2 d2 dflt dflt dflt d2 d1 d2 d3 d3 d2 d2 d1 d1 d1 d1 d1 d1 d1 d1
    (fun _ _ _ _ => dflt) d2 d2 d2 d2 d2 d2 d1 f1

/-- `true` when `x64Store` loads 64-bit immediate `c64` via scratch `.r11`. -/
@[expose] def x64PreferStoreRegImm (n : Nat) (c64 : BitVec 64) : Bool :=
  n == 64 && !fitsImm32 c64

end LeanQbe.T.Amd64
