module

public import LeanQbe.T.Amd64.Frame

/-!
# SysV x64 Vector Instruction Selection

Target-level `VecIsa` instantiation for System V AMD64 (`x64Vec`):
* Vector registers restricted to `mm0..mm15` so both legacy 128-bit SSE instructions (`pshufd`,
  `pshufb`, `palignr`, `pblendw`, `addps`, `subps`) and 128/256/512-bit VEX/EVEX instructions
  (`vmovdqu32`, `vpaddd`, `vprord`, `vpsrld`, `vpternlogd`) operate uniformly on the bank.
* `vecScratch := [.mm14, .mm15]`, `vecAllocatable := [.mm0 .. .mm13]`,
  `vecArgRegs := [.mm0 .. .mm7]`, `vecRetRegs := [.mm0, .mm1]`.
* `isAbiVec`: `128`-bit `i32`/`f32` vectors (`v4i32`, `v4f32`).
* `vecSlotWidth`: `some .w64` for `v2i32`/`v2f32` (`mkpair`/`unpair` bridges), `some .w128`/`.w256`/
  `.w512` for `128`/`256`/`512`-bit `i32`/`f32` vectors.
* Unaligned stack slots and memory accesses (`vmovdqu32` with `checkAlign = false`,
  `vmovIn`/`vmovOut`
  at `.W64`), with `movabs`/`lea` fallbacks for `≥ 2^31` slot offsets and non-imm32 displacements.
* Kernel-`rfl`-safe `supportsVecOp` matching `LegalTarget.x64` (`i32`/`f32` SIMD + `mkpair`/`unpair`
  bridges, no SHA-NI).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64

open Kraken.X64

/-! ## 1. Vector register bank, type predicates, and Kraken AVX wrappers -/

/-- Allocatable vector registers (`mm0..mm13`). -/
@[reducible] def x64VecAllocatable : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7,
   .mm8, .mm9, .mm10, .mm11, .mm12, .mm13]

/-- SysV AMD64 vector argument registers (`xmm0..xmm7`). -/
@[reducible] def x64VecArgRegs : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7]

/-- SysV AMD64 vector return registers (`xmm0`, `xmm1`). -/
@[reducible] def x64VecRetRegs : List RegMm := [.mm0, .mm1]

/-- True iff `t` is a balanced tree of `i32` lanes. -/
def x64IsI32Vec : Ty → Bool
  | .bits 32 => true
  | .pair a b => a == b && x64IsI32Vec a
  | _ => false

/-- True iff `t` is a balanced tree of `f32` lanes. -/
def x64IsF32Vec : Ty → Bool
  | .float .s => true
  | .pair a b => a == b && x64IsF32Vec a
  | _ => false

/-- True iff `t` is a balanced tree of `f64` lanes (`f64`, `v2f64`, `v4f64`, ...). -/
def x64IsF64Vec : Ty → Bool
  | .float .d => true
  | .pair a b => a == b && x64IsF64Vec a
  | _ => false

/-- Flat indexed classifier for scalar and packed `f64` vector types
(`f64`/`v2f64`/`v4f64`/`v8f64`),
preventing exponential dependent-matcher splitter bloat in `.olean` files. -/
inductive F64VecShape : Ty → Type
  | scalar : F64VecShape (.float .d)
  | v2 : F64VecShape (Ty.vec 1 f64)
  | v4 : F64VecShape (Ty.vec 2 f64)
  | v8 : F64VecShape (Ty.vec 3 f64)

/-- Total classifier returning `F64VecShape t` for `f64`, `v2f64`, `v4f64`, and `v8f64`. -/
def f64VecShape? : (t : Ty) → Option (F64VecShape t)
  | .float .d => some .scalar
  | .pair a b =>
    match f64VecShape? a, f64VecShape? b with
    | some .scalar, some .scalar => some .v2
    | some .v2, some .v2 => some .v4
    | some .v4, some .v4 => some .v8
    | _, _ => none
  | _ => none

/-- True iff `t` is a balanced `i32` or `f32` vector/leaf type. -/
@[reducible] def x64IsVecBits (t : Ty) : Bool :=
  x64IsI32Vec t || x64IsF32Vec t

/-- SysV `__m128i`/`__m128` ABI vector types (`v4i32`, `v4f32`) and scalar `f64` (`xmm0..xmm7`). -/
def x64IsAbiVec (t : Ty) : Bool :=
  t == f64 || (x64IsVecBits t && t.size == 128)

/-- Stack-slot width for scalar `f64`, packed `f64` AVX2/AVX-512 (`v2f64`/`v4f64`/`v8f64`),
packed `i32`/`f32` SIMD vectors, and 64-bit `v2i32`/`v2f32` bridges. -/
def x64VecSlotWidth (t : Ty) : Option SlotWidth :=
  match t with
  | .float .d => some .w64
  | _ =>
    if x64IsF64Vec t then
      match t.size with
      | 128 => some .w128
      | 256 => some .w256
      | 512 => some .w512
      | _ => none
    else if x64IsVecBits t then
      match t.size with
      | 64 => some .w64
      | 128 => some .w128
      | 256 => some .w256
      | 512 => some .w512
      | _ => none
    else none

/-- Kraken `AvxWidth` used for moves and EVEX instructions at `SlotWidth`. -/
@[reducible] def x64AwOf : SlotWidth → AvxWidth
  | .w64 | .w128 => .W128
  | .w256 => .W256
  | .w512 => .W512

/-- Kraken `AvxReg` view of `r` at `x64AwOf w`. -/
@[reducible] def x64AvxRegOf (w : SlotWidth) (r : RegMm) : AvxReg (x64AwOf w) :=
  match w with
  | .w64 | .w128 => .xmm r
  | .w256 => .ymm r
  | .w512 => .zmm r

/-- 64-bit-address AVX instruction constructor at width `x64AwOf w`. -/
abbrev x64AvxI (w : SlotWidth) (op : AvxOperation (x64AwOf w)) : Instr :=
  .avx .W64 (x64AwOf w) op

/-- 64-bit-address AVX directive wrapper at width `x64AwOf w`. -/
abbrev x64Avx (w : SlotWidth) (op : AvxOperation (x64AwOf w)) : Directive :=
  .instr (x64AvxI w op)

/-- 64-bit-address 128-bit AVX/SSE instruction constructor. -/
abbrev x64Avx128I (op : AvxOperation .W128) : Instr :=
  .avx .W64 .W128 op

/-- 64-bit-address 128-bit AVX/SSE directive wrapper. -/
abbrev x64Avx128 (op : AvxOperation .W128) : Directive :=
  .instr (x64Avx128I op)

/-- True iff `d` fits in a signed 32-bit x64 displacement (`-2^31 ≤ d < 2^31`). -/
def x64FitsDisp32 (d : Int64) : Bool :=
  (d.toBitVec.setWidth 32).signExtend 64 == d.toBitVec

/-- `[rb + r10]` indexed memory operand. -/
abbrev x64AtBaseR10 (rb : Reg64) : AddrExpr :=
  { base := some (.reg rb), idx := some ⟨.r10, .W8⟩ }

/-! ## 2. Vector moves, immediates, stack slots, and memory access -/

/-- Internal instruction stream for `x64Vmov` (`vmovq` at `.w64`, `movups` at `.w128`,
VEX `vmovups` at `.w256`, `vmovdqu32` at `.w512`). -/
def x64VmovIns (w : SlotWidth) (vd vs : RegMm) : List Instr :=
  match w with
  | .w64 => [x64Avx128I (.vmovq (.xmm vd) (.xmm vs))]
  | .w128 => [x64Avx128I (.vmovups (.avx (.xmm vd)) (.avx (.xmm vs)))]
  | .w256 => [x64AvxI .w256 (.vmovups (.avx (.ymm vd)) (.avx (.ymm vs)))]
  | .w512 => [x64AvxI .w512 (.vmovdqu32 (.avx (.zmm vd)) (.avx (.zmm vs)))]

/-- Vector register move (`movups` at `.w128` for universal SSE2 support, `vmovdqu32` otherwise). -/
def x64Vmov (w : SlotWidth) (vd vs : RegMm) : List Directive :=
  emitClean (x64VmovIns w vd vs)

/-- Internal instruction stream for `x64Movi64`. -/
def x64Movi64Ins (vd : RegMm) (lo : BitVec 64) : List Instr :=
  [x64MoviI .r10 lo, x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q .r10)))]

/-- Materialize 64-bit immediate `lo` into low 64 bits of `vd` (`movabs` + `vmovq`). -/
def x64Movi64 (vd : RegMm) (lo : BitVec 64) : List Directive :=
  emitClean (x64Movi64Ins vd lo)

/-- Internal instruction stream for `x64Movi128`. -/
def x64Movi128Ins (vd tmp : RegMm) (c : BitVec 512) : List Instr :=
  [ x64MoviI .r10 (c.extractLsb' 64 64)
  , x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q .r10)))
  , x64Avx128I (.pshufd (.avx (.xmm vd)) (.avx (.xmm vd)) (.int64 0x4e))
  , x64MoviI .r10 (c.extractLsb' 0 64)
  , x64Avx128I (.vmovIn .W64 (.xmm tmp) (.reg (q .r10)))
  , x64Avx128I (.vpternlog .W32 (.avx (.xmm vd)) (.avx (.xmm tmp)) (.avx (.xmm tmp)) (.int64 0xFE))
  ]

/-- Materialize low 128 bits of `c` into `vd` using `tmp` (`tmp ≠ vd`), zeroing bits `128..511`. -/
def x64Movi128 (vd tmp : RegMm) (c : BitVec 512) : List Directive :=
  emitClean (x64Movi128Ins vd tmp c)

/-- Splat a 64-bit value across all 4 lanes of a 256-bit bitvector. -/
@[reducible] def x64Splat256 (x : BitVec 64) : BitVec 256 :=
  (x.setWidth 256 <<< 192) ||| (x.setWidth 256 <<< 128) |||
    (x.setWidth 256 <<< 64) ||| x.setWidth 256

/-- Splat a 64-bit value across all 8 lanes of a 512-bit bitvector. -/
@[reducible] def x64Splat512 (x : BitVec 64) : BitVec 512 :=
  let w := x64Splat256 x
  (w.setWidth 512 <<< 256) ||| w.setWidth 512

/-- Pure-VEX128 128-bit immediate materialization into `vd` using `tmp` (`tmp ≠ vd`). -/
def x64Movi128VexIns (vd tmp : RegMm) (lo hi : BitVec 64) : List Instr :=
  x64Movi64Ins vd lo ++ x64Movi64Ins tmp hi ++
    [x64Avx128I (.vunpcklpd (.xmm vd) (.xmm vd) (.avx (.xmm tmp)))]

/-- Internal instruction stream for `x64VmoviWith`. -/
def x64VmoviWithIns (tmp : RegMm) (w : SlotWidth) (vd : RegMm) (c : BitVec 512) :
    Option (List Instr) :=
  match w with
  | .w64 => some (x64Movi64Ins vd (c.extractLsb' 0 64))
  | .w128 => some (x64Movi128Ins vd tmp c)
  | .w256 =>
    let lo := c.setWidth 256
    if lo == 0#256 then
      some [x64AvxI .w256 (.vpxor (.avx (.ymm vd)) (.avx (.ymm vd)) (.avx (.ymm vd)))]
    else if lo == BitVec.allOnes 256 then
      some [x64AvxI .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd)) (.avx (.ymm vd)))]
    else if lo == x64Splat256 0x7FFFFFFFFFFFFFFF#64 then
      some [ x64AvxI .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd)) (.avx (.ymm vd)))
           , x64AvxI .w256 (.vpsrl .W64 (.avx (.ymm vd)) (.avx (.ymm vd)) (.imm8 (.int64 1))) ]
    else if lo == x64Splat256 0x8000000000000000#64 then
      some [ x64AvxI .w256 (.vpcmpeq .W32 (.avx (.ymm vd)) (.avx (.ymm vd)) (.avx (.ymm vd)))
           , x64AvxI .w256 (.vpsll .W64 (.avx (.ymm vd)) (.avx (.ymm vd)) (.imm8 (.int64 63))) ]
    else
      let lane0 := lo.extractLsb' 0 64
      if lo == x64Splat256 lane0 then
        some (x64Movi64Ins vd lane0 ++
          [x64AvxI .w256 (.vbroadcastsd (.ymm vd) (.avx (.xmm vd)))])
      else none
  | .w512 =>
    let lo := c.setWidth 512
    let r : AvxRegOrMem .W512 := .avx (.zmm vd)
    if lo == 0#512 then
      some [x64AvxI .w512 (.vpternlog .W32 r r r (.int64 0x00))]
    else if lo == BitVec.allOnes 512 then
      some [x64AvxI .w512 (.vpternlog .W32 r r r (.int64 0xFF))]
    else if lo == x64Splat512 0x7FFFFFFFFFFFFFFF#64 then
      some [ x64AvxI .w512 (.vpternlog .W32 r r r (.int64 0xFF))
           , x64AvxI .w512 (.vpsrl .W64 (.avx (.zmm vd)) (.avx (.zmm vd)) (.imm8 (.int64 1))) ]
    else if lo == x64Splat512 0x8000000000000000#64 then
      some [ x64AvxI .w512 (.vpternlog .W32 r r r (.int64 0xFF))
           , x64AvxI .w512 (.vpsll .W64 (.avx (.zmm vd)) (.avx (.zmm vd)) (.imm8 (.int64 63))) ]
    else
      let lane0 := lo.extractLsb' 0 64
      if lo == x64Splat512 lane0 then
        some (x64Movi64Ins vd lane0 ++
          [x64AvxI .w512 (.vbroadcastsd (.zmm vd) (.avx (.xmm vd)))])
      else none

/-- Materialize a `w`-bit immediate into `vd`, using `tmp` (`tmp ≠ vd`) at `.w128`. -/
def x64VmoviWith (tmp : RegMm) (w : SlotWidth) (vd : RegMm) (c : BitVec 512) :
    Option (List Directive) :=
  emitCleanOpt (x64VmoviWithIns tmp w vd c)

/-- Internal instruction stream for `x64Vmovi`. -/
def x64VmoviIns (w : SlotWidth) (vd : RegMm) (c : BitVec 512) : Option (List Instr) :=
  x64VmoviWithIns .mm14 w vd c

/-- Standard vector immediate materialization using `.mm14` as helper scratch. -/
def x64Vmovi (w : SlotWidth) (vd : RegMm) (c : BitVec 512) : Option (List Directive) :=
  emitCleanOpt (x64VmoviIns w vd c)

/-- Internal instruction stream for `x64SlotAddr`. -/
def x64SlotAddrIns (i : Nat) : List Instr × AddrExpr :=
  let off := 8 * i
  if x64FitsImm31 off then ([], x64AtSp (Int64.ofNat off))
  else ([x64MoviI .r10 (BitVec.ofNat 64 off)], x64AtSpR10)

/-- Address setup for stack slot `i` (`[rsp + 8*i]`), falling back to `%r10` if `8 * i ≥ 2^31`. -/
def x64SlotAddr (i : Nat) : List Directive × AddrExpr :=
  (emitClean (x64SlotAddrIns i).1, (x64SlotAddrIns i).2)

/-- Unaligned vector memory `Instr` (`vmovIn`/`vmovOut` at `.w64`, SSE2 `movups` at `.w128`,
VEX `vmovups` at `.w256`, `vmovdqu32` at `.w512`). -/
@[reducible]
def x64VmemI (isLoad : Bool) (w : SlotWidth) (v : RegMm) (addr : AddrExpr) : Instr :=
  match w with
  | .w64 =>
    if isLoad then x64Avx128I (.vmovIn .W64 (.xmm v) (.mem addr))
    else x64Avx128I (.vmovOut .W64 (.mem addr) (.xmm v))
  | .w128 =>
    if isLoad then x64Avx128I (.vmovups (.avx (.xmm v)) (.mem addr))
    else x64Avx128I (.vmovups (.mem addr) (.avx (.xmm v)))
  | .w256 =>
    if isLoad then x64AvxI .w256 (.vmovups (.avx (.ymm v)) (.mem addr))
    else x64AvxI .w256 (.vmovups (.mem addr) (.avx (.ymm v)))
  | .w512 =>
    if isLoad then x64AvxI .w512 (.vmovdqu32 (.avx (.zmm v)) (.mem addr))
    else x64AvxI .w512 (.vmovdqu32 (.mem addr) (.avx (.zmm v)))

/-- Unaligned vector memory directive (`vmovIn`/`vmovOut` at `.w64`, `vmovdqu32` otherwise). -/
@[reducible]
def x64VmemDir (isLoad : Bool) (w : SlotWidth) (v : RegMm) (addr : AddrExpr) : Directive :=
  .instr (x64VmemI isLoad w v addr)

/-- Internal instruction stream for `x64VslotSt`. -/
def x64VslotStIns (w : SlotWidth) (i : Nat) (vs : RegMm) : List Instr :=
  let (pre, addr) := x64SlotAddrIns i
  pre ++ [x64VmemI false w vs addr]

/-- Store `w`-bit vector `vs` into stack slot `i` (unaligned safe, preserving flags). -/
def x64VslotSt (w : SlotWidth) (i : Nat) (vs : RegMm) : List Directive :=
  emitClean (x64VslotStIns w i vs)

/-- Internal instruction stream for `x64VslotLd`. -/
def x64VslotLdIns (w : SlotWidth) (vd : RegMm) (i : Nat) : List Instr :=
  let (pre, addr) := x64SlotAddrIns i
  pre ++ [x64VmemI true w vd addr]

/-- Load stack slot `i` into `w`-bit vector `vd` (unaligned safe, preserving flags). -/
def x64VslotLd (w : SlotWidth) (vd : RegMm) (i : Nat) : List Directive :=
  emitClean (x64VslotLdIns w vd i)

/-- Internal instruction stream for `x64AddrPrep`. -/
def x64AddrPrepIns : AddrArg Reg64 → List Instr × AddrExpr
  | .baseDisp rb disp =>
    if x64FitsDisp32 disp then ([], atDisp rb disp)
    else
      ([x64MoviI .r10 disp.toBitVec, insI (.lea (q .r10) (x64AtBaseR10 rb))], atReg .r10)
  | .baseIdxDisp rb ri sc disp =>
    if x64FitsDisp32 disp then ([], atSIB rb ri sc disp)
    else
      ([x64MoviI .r10 disp.toBitVec, insI (.lea (q .r10) (x64AtBaseR10 rb))],
        atSIB .r10 ri sc 0)
  | .imm c => ([x64MoviI .r10 c], atReg .r10)

/-- Address preparation for `AddrArg Reg64`, using `%r10` if `imm`/disp exceeds int32. -/
def x64AddrPrep (a : AddrArg Reg64) : List Directive × AddrExpr :=
  (emitClean (x64AddrPrepIns a).1, (x64AddrPrepIns a).2)

/-- Internal instruction stream for `x64Vload`. -/
def x64VloadIns (t : Ty) (vd : RegMm) (a : AddrArg Reg64) : Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none
  else (x64VecSlotWidth t).map fun w =>
    let (pre, addr) := x64AddrPrepIns a
    (pre ++ [x64VmemI true w vd addr], maskNone)

/-- Unaligned memory load into `vd` (`vmovIn .W64` for 64-bit, `vmovdqu32` for 128/256/512). -/
def x64Vload (t : Ty) (vd : RegMm) (a : AddrArg Reg64) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64VloadIns t vd a)

/-- Internal instruction stream for `x64Vstore`. -/
def x64VstoreIns (t : Ty) (vs : RegMm) (a : AddrArg Reg64) : Option (List Instr × FlagMask) :=
  if !x64AddrValid a then none
  else (x64VecSlotWidth t).map fun w =>
    let (pre, addr) := x64AddrPrepIns a
    (pre ++ [x64VmemI false w vs addr], maskNone)

/-- Unaligned memory store from `vs` (`vmovOut .W64` for 64-bit, `vmovdqu32` for 128/256/512). -/
def x64Vstore (t : Ty) (vs : RegMm) (a : AddrArg Reg64) : Option (List Directive × FlagMask) :=
  emitCleanPair (x64VstoreIns t vs a)

/-! ## 3. Vector opcode selection (`x64Vop` and `x64SupportsVecOp`) -/

/-- If `t` is an `i32` leaf/vector tree whose leaves share one `val.toNat % 32`, return it. -/
def x64UniformI32Splat? : (t : Ty) → Val t → Option Nat
  | .bits 32, x => some (x.toNat % 32)
  | .pair a b, (x, y) => do
    let cx ← x64UniformI32Splat? a x
    let cy ← x64UniformI32Splat? b y
    if cx == cy then some cx else none
  | _, _ => none

@[reducible] def x64IsPackedWidth (t : Ty) : Bool :=
  x64IsVecBits t && (t.size == 128 || t.size == 256 || t.size == 512)

@[reducible] def x64Is128Vec (t : Ty) : Bool :=
  x64IsVecBits t && t.size == 128

@[reducible] def x64IsBridgeSubVec (t : Ty) : Bool :=
  x64IsVecBits t && t.size == 64

@[reducible] def x64IsPackedF64 (t : Ty) : Bool :=
  x64IsF64Vec t && (t.size == 128 || t.size == 256 || t.size == 512)

@[reducible] def x64IsV4F64 (t : Ty) : Bool :=
  x64IsF64Vec t && t.size == 256

@[reducible] def x64IsV8F64 (t : Ty) : Bool :=
  x64IsF64Vec t && t.size == 512

/-- Kernel-`rfl`-safe predicate deciding supported SysV x64 SIMD and scalar/packed `f64` operations
(no SHA-NI). -/
def x64SupportsVecOp {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg (fun _ => Unit)) sig) : Bool :=
  match code, args with
  | .copy t, _ | .declassify t, _ => t == f64 || x64IsPackedF64 t || x64IsPackedWidth t
  | .add t, _ => x64IsI32Vec t && (t.size == 128 || t.size == 256 || t.size == 512)
  | .and t, _ | .xor t, _ => t == f64 || x64IsPackedF64 t || x64IsPackedWidth t
  | .or t, _ | .not t, _ | .ternlog t _, _ => x64IsPackedWidth t
  | .rotr t, (_, .imm c, ()) | .lshr t, (_, .imm c, ()) =>
    x64IsI32Vec t && (t.size == 128 || t.size == 256 || t.size == 512) &&
      (x64UniformI32Splat? t c).isSome
  | .shufd t _, _ | .shufb t, _ | .alignr t _, _ | .blendw t _, _ => x64Is128Vec t
  | .fadd t, _ | .fsub t, _ =>
    t == f64 || x64IsV4F64 t || x64IsV8F64 t || (x64IsF32Vec t && t.size == 128)
  | .fmul t, _ | .ffma t, _ | .fneg t, _ | .fabs t, _ =>
    t == f64 || x64IsV4F64 t || x64IsV8F64 t
  | .vfcvt s d, _ => (s == v4f32) && (d == v4f64)
  | .fdiv (.float .d), _ | .fsqrt (.float .d), _
  | .fcmp _ (.float .d) _ _, _ | .select (.float .d), _ => true
  | .bitcast (.float .d) (.bits 64) _, _ | .bitcast (.bits 64) (.float .d) _, _ => true
  | .sitofp n .d, _ | .uitofp n .d, _ | .fptosi .d n, _ | .fptoui .d n, _ =>
    n == 8 || n == 16 || n == 32 || n == 64
  | .mkpair (.bits 32) (.bits 32), _ => true
  | .unpair (.bits 32) (.bits 32), _ => true
  | .mkpair (.float .d) (.float .d), _ => true
  | .unpair (.float .d) (.float .d), _ => true
  | .mkpair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d)), _ => true
  | .unpair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d)), _ => true
  | .mkpair (.pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d)))
            (.pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d))), _ => true
  | .unpair (.pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d)))
            (.pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d))), _ => true
  | .mkpair a b, _ => a == b && x64IsBridgeSubVec a
  | .unpair a b, _ => a == b && x64IsBridgeSubVec a
  | _, _ => false

/-- Emit unary instruction reading `src` (register) and writing `vd` (preserving flags). -/
def x64EmitUnaryIns (w : SlotWidth) (t : Ty) (vd : RegMm)
    (pa : PArg Reg64 RegMm CondCode t) (emit : RegMm → RegMm → Instr) : Option (List Instr) :=
  match pa with
  | .vec va => some [emit vd va]
  | .imm ca => (x64VmoviIns w vd ((toBits t ca).setWidth 512)).map (· ++ [emit vd vd])
  | _ => none

/-- Emit 3-operand `vpaddd` (`dst, src1, src2`) handling any `.vec`/`.imm` combination cleanly. -/
def x64EmitVpadddIns (w : SlotWidth) (t : Ty) (vd : RegMm)
    (pa pb : PArg Reg64 RegMm CondCode t) : Option (List Instr) :=
  let mk (s1 s2 : RegMm) :=
    x64AvxI w
      (.vpadd .W32 (.avx (x64AvxRegOf w vd)) (.avx (x64AvxRegOf w s1)) (.avx (x64AvxRegOf w s2)))
  match pa, pb with
  | .vec va, .vec vb => some [mk va vb]
  | .vec va, .imm cb => (x64VmoviIns w .mm15 ((toBits t cb).setWidth 512)).map (· ++ [mk va .mm15])
  | .imm ca, .vec vb => (x64VmoviIns w .mm15 ((toBits t ca).setWidth 512)).map (· ++ [mk .mm15 vb])
  | .imm ca, .imm cb => do
    let p1 ← x64VmoviIns w vd ((toBits t ca).setWidth 512)
    let p2 ← x64VmoviIns w .mm15 ((toBits t cb).setWidth 512)
    some (p1 ++ p2 ++ [mk vd .mm15])
  | _, _ => none

/-- Emit a 2-operand in-place instruction (`dst ← op dst src`), staging inputs to prevent
clobbering when `pb = .vec vd` and handling `.imm` operands uniformly. -/
def x64EmitBinInPlaceIns (w : SlotWidth) (t : Ty) (vd : RegMm)
    (pa pb : PArg Reg64 RegMm CondCode t) (emit : RegMm → RegMm → Instr) : Option (List Instr) :=
  match pa, pb with
  | .vec va, .vec vb =>
    some (if va == vd then [emit vd vb]
      else if vb == vd then x64VmovIns w .mm15 vb ++ x64VmovIns w vd va ++ [emit vd .mm15]
      else x64VmovIns w vd va ++ [emit vd vb])
  | .vec va, .imm cb =>
    (x64VmoviIns w .mm15 ((toBits t cb).setWidth 512)).map fun p =>
      p ++ (if va == vd then [] else x64VmovIns w vd va) ++ [emit vd .mm15]
  | .imm ca, .vec vb =>
    (x64VmoviIns w vd ((toBits t ca).setWidth 512)).map fun p =>
      if vb == vd then x64VmovIns w .mm15 vb ++ p ++ [emit vd .mm15]
      else p ++ [emit vd vb]
  | .imm ca, .imm cb => do
    let p1 ← x64VmoviIns w vd ((toBits t ca).setWidth 512)
    let p2 ← x64VmoviIns w .mm15 ((toBits t cb).setWidth 512)
    some (p1 ++ p2 ++ [emit vd .mm15])
  | _, _ => none

/-- Helper: `vpternlogd` `Instr` at width `w` with immediate byte `imm`. -/
abbrev x64TernlogI (w : SlotWidth) (dst s2 s3 : RegMm) (imm : BitVec 8) : Instr :=
  x64AvxI w (.vpternlog .W32 (.avx (x64AvxRegOf w dst)) (.avx (x64AvxRegOf w s2))
    (.avx (x64AvxRegOf w s3)) (.int64 (Int64.ofNat imm.toNat)))

/-- Helper: `vpternlogd` directive at width `w` with immediate byte `imm`. -/
def x64TernlogD (w : SlotWidth) (dst s2 s3 : RegMm) (imm : BitVec 8) : Directive :=
  .instr (x64TernlogI w dst s2 s3 imm)

/-- Reduce a 3-input `ternlog` with one `.vec` and two fixed 512-bit constant operands into
`(x &&& keep) ^^^ flip` so only one scratch vector is ever needed. -/
def x64EmitTernlog1VecIns (w : SlotWidth) (vd rx : RegMm) (f0 f1 : BitVec 512) :
    Option (List Instr) := do
  let keep := f1 ^^^ f0
  let flip := f0
  let pk ← x64VmoviIns w .mm15 keep
  let pf ← x64VmoviIns w .mm15 flip
  let prep := if rx == vd then [] else x64VmovIns w vd rx
  some (prep ++ pk ++ [x64TernlogI w vd .mm15 .mm15 0xC0] ++ pf ++
    [x64TernlogI w vd .mm15 .mm15 0x3C])

/-- Emit 3-input `vpternlogd` for arbitrary `.vec`/`.imm` operands and aliasing. -/
def x64EmitTernlogIns (w : SlotWidth) (t : Ty) (vd : RegMm) (imm : BitVec 8)
    (pa pb pc : PArg Reg64 RegMm CondCode t) : Option (List Instr) :=
  let stageOneVec (va vb : RegMm) (pimm : List Instr) : List Instr :=
    if va == vd then pimm ++ [x64TernlogI w vd vb .mm14 imm]
    else if vb != vd then pimm ++ x64VmovIns w vd va ++ [x64TernlogI w vd vb .mm14 imm]
    else pimm ++ x64VmovIns w .mm15 vd ++ x64VmovIns w vd va ++
      [x64TernlogI w vd .mm15 .mm14 imm]
  match pa, pb, pc with
  | .vec va, .vec vb, .vec vc =>
    some (if va == vd then [x64TernlogI w vd vb vc imm]
      else if vb != vd && vc != vd then x64VmovIns w vd va ++ [x64TernlogI w vd vb vc imm]
      else x64VmovIns w .mm15 vd ++ x64VmovIns w vd va ++
        [x64TernlogI w vd (if vb == vd then .mm15 else vb)
          (if vc == vd then .mm15 else vc) imm])
  | .vec va, .vec vb, .imm cc =>
    (x64VmoviWithIns .mm15 w .mm14 ((toBits t cc).setWidth 512)).map (stageOneVec va vb)
  | .vec va, .imm cb, .vec vc =>
    (x64VmoviWithIns .mm15 w .mm14 ((toBits t cb).setWidth 512)).map fun p =>
      if va == vd then p ++ [x64TernlogI w vd .mm14 vc imm]
      else if vc != vd then p ++ x64VmovIns w vd va ++ [x64TernlogI w vd .mm14 vc imm]
      else p ++ x64VmovIns w .mm15 vd ++ x64VmovIns w vd va ++
        [x64TernlogI w vd .mm14 .mm15 imm]
  | .imm ca, .vec vb, .vec vc =>
    (x64VmoviIns w vd ((toBits t ca).setWidth 512)).map fun p =>
      if vb != vd && vc != vd then p ++ [x64TernlogI w vd vb vc imm]
      else x64VmovIns w .mm15 vd ++ p ++
        [x64TernlogI w vd (if vb == vd then .mm15 else vb)
          (if vc == vd then .mm15 else vc) imm]
  | .vec va, .imm cb, .imm cc =>
    let bvB := (toBits t cb).setWidth 512
    let bvC := (toBits t cc).setWidth 512
    x64EmitTernlog1VecIns w vd va (ternaryLogic 0#512 bvB bvC imm)
      (ternaryLogic (BitVec.allOnes 512) bvB bvC imm)
  | .imm ca, .vec vb, .imm cc =>
    let bvA := (toBits t ca).setWidth 512
    let bvC := (toBits t cc).setWidth 512
    x64EmitTernlog1VecIns w vd vb (ternaryLogic bvA 0#512 bvC imm)
      (ternaryLogic bvA (BitVec.allOnes 512) bvC imm)
  | .imm ca, .imm cb, .vec vc =>
    let bvA := (toBits t ca).setWidth 512
    let bvB := (toBits t cb).setWidth 512
    x64EmitTernlog1VecIns w vd vc (ternaryLogic bvA bvB 0#512 imm)
      (ternaryLogic bvA bvB (BitVec.allOnes 512) imm)
  | .imm ca, .imm cb, .imm cc =>
    let res := ternaryLogic (toBits t ca) (toBits t cb) (toBits t cc) imm
    x64VmoviIns w vd (res.setWidth 512)
  | _, _, _ => none

/-- Lower `i32` operand into 64-bit GPR `rd` zero-extended (`movl` / `movabs`). -/
def x64LoadI32ToGprIns (rd : Reg64) : PArg Reg64 RegMm CondCode i32 → Option (List Instr)
  | .gpr r => some [ins32I (.mov (.reg (d rd)) (.reg (d r)))]
  | .imm c => some [x64MoviI rd (c.setWidth 64)]
  | _ => none

/-- Lower 64-bit vector operand into `vd` via `vmovq`/`x64Movi64Ins`. -/
def x64LoadSubVec64Ins {t : Ty} (ht : t.size = 64) (vd : RegMm) :
    PArg Reg64 RegMm CondCode t → Option (List Instr)
  | .vec r => some [x64Avx128I (.vmovq (.xmm vd) (.xmm r))]
  | .imm c => some (x64Movi64Ins vd (BitVec.cast (by omega) (toBits t c)))
  | _ => none

/-- Stage an `f64` operand into XMM register `tmp` if immediate, or keep its register directly. -/
def x64StageF64Ins (tmp : RegMm) : PArg Reg64 RegMm CondCode f64 → Option (List Instr × RegMm)
  | .vec vr => some ([], vr)
  | .imm c => some (x64Movi64Ins tmp c, tmp)
  | _ => none

/-- Non-`f64` fallback for `x64EmitMkpairIns` (`i32 × i32 → v2i32` or `v2 × v2 → v4`). -/
def x64EmitMkpairFallbackIns {a b : Ty} (pas : Tup (PArg Reg64 RegMm CondCode) [a, b])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]) : Option (List Instr × FlagMask) :=
  match a, b, pas, dsts with
  | .bits 32, .bits 32, (pa, pb, ()), (.vec vd, ()) => do
    let la ← x64LoadI32ToGprIns .r10 pa
    let lb ← x64LoadI32ToGprIns .r11 pb
    some (la ++ lb ++
      [ insI (.shl (.reg (q .r11)) (.imm8 (.int64 32)))
      , insI (.or (.reg (q .r10)) (.reg (q .r11)))
      , x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q .r10)))
      ], maskAll)
  | a, b, (pa, pb, ()), (.vec vd, ()) =>
    if h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64 then do
      let hb : b.size = 64 := h.1 ▸ h.2.2
      let la ← x64LoadSubVec64Ins h.2.2 .mm14 pa
      let lb ← x64LoadSubVec64Ins hb vd pb
      some (la ++ lb ++
        [ x64Avx128I (.pshufd (.avx (.xmm vd)) (.avx (.xmm vd)) (.int64 0x4e))
        , x64TernlogI .w128 vd .mm14 .mm14 0xFE
        ], maskNone)
    else none
  | _, _, _, _ => none

/-- Emit `mkpair` bridge (`i32 × i32 → v2i32`, `f64 × f64 → v2f64`, `v2f64 × v2f64 → v4f64`,
`v4f64 × v4f64 → v8f64`, or `v2 × v2 → v4`). -/
def x64EmitMkpairIns {a b : Ty} (pas : Tup (PArg Reg64 RegMm CondCode) [a, b])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [.pair a b]) : Option (List Instr × FlagMask) :=
  match f64VecShape? a, f64VecShape? b, pas, dsts with
  | some .scalar, some .scalar, (pa, pb, ()), (.vec vd, ()) => do
    let (la, ra) ← x64StageF64Ins .mm14 pa
    let (lb, rb) ← x64StageF64Ins .mm15 pb
    some (la ++ lb ++ [x64Avx128I (.vunpcklpd (.xmm vd) (.xmm ra) (.avx (.xmm rb)))], maskNone)
  | some .v2, some .v2, (pa, pb, ()), (.vec vd, ()) => do
    let stage128 (tmp helper : RegMm) :
        PArg Reg64 RegMm CondCode (Ty.vec 1 f64) → Option (List Instr × RegMm)
      | .vec vr => some ([], vr)
      | .imm c => some (x64Movi128VexIns tmp helper c.1 c.2, tmp)
      | _ => none
    let (la, ra) ← stage128 .mm14 .mm15 pa
    let (lb, rb) ← match pb with
      | .vec vr => some ([], vr)
      | .imm c => some (x64Movi128VexIns .mm15 vd c.1 c.2, .mm15)
      | _ => none
    let (la', ra') := if rb == .mm15 && ra == vd then
      (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], .mm14)
    else (la, ra)
    some (la' ++ lb ++
      [x64AvxI .w256 (.vinsertf128 (.ymm vd) (.ymm ra') (.avx (.xmm rb)) (.int64 1))], maskNone)
  | some .v4, some .v4, (pa, pb, ()), (.vec vd, ()) => do
    let stage256 (tmp : RegMm) :
        PArg Reg64 RegMm CondCode (Ty.vec 2 f64) → Option (List Instr × RegMm)
      | .vec vr => some ([], vr)
      | .imm c =>
        (x64VmoviWithIns .mm14 .w256 tmp ((toBits (Ty.vec 2 f64) c).setWidth 512)).map (·, tmp)
      | _ => none
    let (la, ra) ← stage256 .mm14 pa
    let (lb, rb) ← stage256 .mm15 pb
    some (la ++ lb ++
      [x64AvxI .w512 (.vinsertf64x4 (.zmm vd) (.zmm ra) (.avx (.ymm rb)) (.int64 1))], maskNone)
  | _, _, pas, dsts => x64EmitMkpairFallbackIns pas dsts

/-- Non-`f64` fallback for `x64EmitUnpairIns` (`v2i32 → i32 × i32` or `v4 → v2 × v2`). -/
def x64EmitUnpairFallbackIns {a b : Ty} (pas : Tup (PArg Reg64 RegMm CondCode) [.pair a b])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [a, b]) : Option (List Instr × FlagMask) :=
  match a, b, pas, dsts with
  | .bits 32, .bits 32, (pa, ()), (.gpr d0, .gpr d1, ()) =>
    if d0 == d1 then none
    else
      let prep := match pa with
        | .vec vs => some [x64Avx128I (.vmovOut .W64 (.reg (q .r10)) (.xmm vs))]
        | .imm c => some [x64MoviI .r10 (toBits (.pair i32 i32) c)]
        | _ => none
      prep.map fun lp =>
        (lp ++
          [ ins32I (.mov (.reg (d d0)) (.reg (d .r10)))
          , insI (.shr (.reg (q .r10)) (.imm8 (.int64 32)))
          , ins32I (.mov (.reg (d d1)) (.reg (d .r10)))
          ], maskAll)
  | a, b, (pa, ()), (.vec v0, .vec v1, ()) =>
    if v0 == v1 then none
    else if h : a = b ∧ x64IsBridgeSubVec a ∧ a.size = 64 then
      match pa with
      | .vec vs =>
        some ([ x64Avx128I (.vunpckhpd (.xmm .mm14) (.xmm vs) (.avx (.xmm vs)))
              , x64Avx128I (.vmovq (.xmm v0) (.xmm vs))
              , x64Avx128I (.vmovq (.xmm v1) (.xmm .mm14))
              ], maskNone)
      | .imm c =>
        let hb : b.size = 64 := h.1 ▸ h.2.2
        some (x64Movi64Ins v0 (BitVec.cast h.2.2 (toBits a c.1)) ++
          x64Movi64Ins v1 (BitVec.cast hb (toBits b c.2)), maskNone)
      | _ => none
    else none
  | _, _, _, _ => none

/-- Emit `unpair` bridge (`v2i32 → i32 × i32`, `v2f64 → f64 × f64`, `v4f64 → v2f64 × v2f64`,
`v8f64 → v4f64 × v4f64`, or `v4 → v2 × v2`), requiring distinct outputs. -/
def x64EmitUnpairIns {a b : Ty} (pas : Tup (PArg Reg64 RegMm CondCode) [.pair a b])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [a, b]) : Option (List Instr × FlagMask) :=
  match f64VecShape? a, f64VecShape? b, pas, dsts with
  | some .scalar, some .scalar, (pa, ()), (.vec v0, .vec v1, ()) =>
    if v0 == v1 then none
    else match pa with
      | .vec vs =>
        some ([ x64Avx128I (.vunpckhpd (.xmm .mm14) (.xmm vs) (.avx (.xmm vs)))
              , x64Avx128I (.vmovq (.xmm v0) (.xmm vs))
              , x64Avx128I (.vmovq (.xmm v1) (.xmm .mm14))
              ], maskNone)
      | .imm c => some (x64Movi64Ins v0 c.1 ++ x64Movi64Ins v1 c.2, maskNone)
      | _ => none
  | some .v2, some .v2, (pa, ()), (.vec v0, .vec v1, ()) =>
    if v0 == v1 then none
    else match pa with
      | .vec vs =>
        some ([ x64AvxI .w256 (.vextractf128 (.avx (.xmm .mm14)) (.ymm vs) (.int64 1))
              , x64Avx128I (.vmovups (.avx (.xmm v0)) (.avx (.xmm vs)))
              , x64Avx128I (.vmovups (.avx (.xmm v1)) (.avx (.xmm .mm14)))
              ], maskNone)
      | .imm c =>
        some (x64Movi128VexIns v0 .mm14 c.1.1 c.1.2 ++
              x64Movi128VexIns v1 .mm14 c.2.1 c.2.2, maskNone)
      | _ => none
  | some .v4, some .v4, (pa, ()), (.vec v0, .vec v1, ()) =>
    if v0 == v1 then none
    else match pa with
      | .vec vs =>
        some ([ x64AvxI .w512 (.vextractf64x4 (.avx (.ymm .mm14)) (.zmm vs) (.int64 1))
              , x64AvxI .w256 (.vmovups (.avx (.ymm v0)) (.avx (.ymm vs)))
              , x64AvxI .w256 (.vmovups (.avx (.ymm v1)) (.avx (.ymm .mm14)))
              ], maskNone)
      | .imm c => do
        let l0 ← x64VmoviWithIns .mm14 .w256 v0 ((toBits (Ty.vec 2 f64) c.1).setWidth 512)
        let l1 ← x64VmoviWithIns .mm14 .w256 v1 ((toBits (Ty.vec 2 f64) c.2).setWidth 512)
        some (l0 ++ l1, maskNone)
      | _ => none
  | _, _, pas, dsts => x64EmitUnpairFallbackIns pas dsts

/-- Shared dispatcher for wide (`≥ 128`-bit) binary `vpternlogd` ops (`and`/`or`/`xor`). -/
def x64WideTernlogBinIns {t : Ty} (imm : BitVec 8)
    (pas : Tup (PArg Reg64 RegMm CondCode) [t, t])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [t]) : Option (List Instr × FlagMask) :=
  match x64VecSlotWidth t, pas, dsts with
  | some w, (pa, pb, ()), (.vec vd, ()) =>
    if w == .w64 then none
    else (x64EmitBinInPlaceIns w t vd pa pb (fun d s => x64TernlogI w d s s imm)).map (·, maskNone)
  | _, _, _ => none

/-- Shared dispatcher for wide uniform-splat `i32` shift/rotate ops (`rotr`/`lshr`). -/
def x64UniformShiftI32Ins {t : Ty} (pas : Tup (PArg Reg64 RegMm CondCode) [t, t])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [t])
    (mk : SlotWidth → Nat → RegMm → RegMm → Instr) : Option (List Instr × FlagMask) :=
  if !x64IsI32Vec t then none
  else match x64VecSlotWidth t, pas, dsts with
    | some w, (pa, .imm cb, ()), (.vec vd, ()) =>
      if w == .w64 then none
      else (x64UniformI32Splat? t cb).bind fun cnt =>
        (x64EmitUnaryIns w t vd pa (mk w cnt)).map (·, maskNone)
    | _, _, _ => none

/-- 8-bit x64 instruction constructor (64-bit address size). -/
abbrev ins8I (op : Operation .W8) : Instr := .regular .W64 .W8 op

/-- Load an `f64` operand's raw 64 bits into GPR `rd` (flag-preserving). -/
def x64LoadF64ToGprIns (rd : Reg64) : PArg Reg64 RegMm CondCode f64 → Option (List Instr)
  | .vec vr => some [x64Avx128I (.vmovOut .W64 (.reg (q rd)) (.xmm vr))]
  | .imm c => some [x64MoviI rd c]
  | _ => none

/-- Emit 3-operand VEX scalar `f64` binary instruction (`vaddsd`/`vsubsd`/`vmulsd`/`vdivsd`). -/
def x64EmitF64BinIns (vd : RegMm) (pa pb : PArg Reg64 RegMm CondCode f64)
    (mk : RegMm → RegMm → RegMm → Instr) : Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageF64Ins .mm14 pa
  let (lb, rb) ← x64StageF64Ins .mm15 pb
  some (la ++ lb ++ [mk vd ra rb], maskNone)

/-- Emit FMA3 scalar `f64` fused multiply-add (`vfmadd231sd`, `a * b + c`) with aliasing safety. -/
def x64EmitF64FmaIns (vd : RegMm) (pa pb pc : PArg Reg64 RegMm CondCode f64) :
    Option (List Instr × FlagMask) := do
  let (la, ra0) ← x64StageF64Ins .mm14 pa
  let (lb, rb0) ← x64StageF64Ins .mm15 pb
  match pc with
  | .vec vc =>
    if vc == vd then
      some (la ++ lb ++ [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra0) (.avx (.xmm rb0)))],
        maskNone)
    else
      let (sa, ra) :=
        if ra0 == vd then ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], .mm14) else ([], ra0)
      let (sb, rb) :=
        if rb0 == vd then ([x64Avx128I (.vmovq (.xmm .mm15) (.xmm vd))], .mm15) else ([], rb0)
      some (la ++ lb ++ sa ++ sb ++
        [ x64Avx128I (.vmovq (.xmm vd) (.xmm vc))
        , x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra) (.avx (.xmm rb)))
        ], maskNone)
  | .imm cc =>
    let (sa, ra) :=
      if ra0 == vd then ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], .mm14) else ([], ra0)
    let (sb, rb) :=
      if rb0 == vd then ([x64Avx128I (.vmovq (.xmm .mm15) (.xmm vd))], .mm15) else ([], rb0)
    some (la ++ lb ++ sa ++ sb ++ x64Movi64Ins vd cc ++
      [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra) (.avx (.xmm rb)))], maskNone)
  | _ => none

/-- Emit scalar `f64` sign-bit manipulation purely in XMM (`vpcmpeqd` + `vpsrlq`/`vpsllq` +
`vpand`/`vpxor`), with zero GPR roundtrips and zero flag clobbers. -/
def x64EmitF64BitUnaryIns (vd : RegMm) (pa : PArg Reg64 RegMm CondCode f64)
    (isAbs : Bool) : Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageF64Ins .mm14 pa
  let shiftOp := if isAbs
    then x64Avx128I (.vpsrl .W64 (.avx (.xmm .mm15)) (.avx (.xmm .mm15)) (.imm8 (.int64 1)))
    else x64Avx128I (.vpsll .W64 (.avx (.xmm .mm15)) (.avx (.xmm .mm15)) (.imm8 (.int64 63)))
  let bitOp := if isAbs
    then x64Avx128I (.vpand (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm .mm15)))
    else x64Avx128I (.vpxor (.avx (.xmm vd)) (.avx (.xmm ra)) (.avx (.xmm .mm15)))
  some (la ++
    [ x64Avx128I (.vpcmpeq .W32 (.avx (.xmm .mm15)) (.avx (.xmm .mm15)) (.avx (.xmm .mm15)))
    , shiftOp
    , bitOp
    ], maskNone)

/-- Stage a `v4f64` operand into YMM register `tmp` if immediate, or keep its register directly. -/
def x64StageV4F64Ins (tmp : RegMm) :
    PArg Reg64 RegMm CondCode (Ty.vec 2 f64) → Option (List Instr × RegMm)
  | .vec vr => some ([], vr)
  | .imm c =>
    (x64VmoviWithIns .mm14 .w256 tmp ((toBits (Ty.vec 2 f64) c).setWidth 512)).map (·, tmp)
  | _ => none

/-- Emit 3-operand VEX256 `v4f64` binary op (`vaddpd`/`vsubpd`/`vmulpd`/`vpand`/`vpxor`). -/
def x64EmitV4F64BinIns (vd : RegMm) (pa pb : PArg Reg64 RegMm CondCode (Ty.vec 2 f64))
    (mk : RegMm → RegMm → RegMm → Instr) : Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageV4F64Ins .mm14 pa
  let (lb, rb) ← x64StageV4F64Ins .mm15 pb
  some (la ++ lb ++ [mk vd ra rb], maskNone)

/-- Emit FMA3 VEX256 `v4f64` FMA (`vfmadd231pd`, `a * b + c`) with aliasing safety. -/
def x64EmitV4F64FmaIns (vd : RegMm) (pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 2 f64)) :
    Option (List Instr × FlagMask) := do
  let (la, ra0) ← x64StageV4F64Ins .mm14 pa
  let (lb, rb0) ← x64StageV4F64Ins .mm15 pb
  let vmov256 (d s : RegMm) := x64AvxI .w256 (.vmovups (.avx (.ymm d)) (.avx (.ymm s)))
  let fma (d s1 s2 : RegMm) := x64AvxI .w256 (.vfmadd231pd (.ymm d) (.ymm s1) (.avx (.ymm s2)))
  match pc with
  | .vec vc =>
    if vc == vd then some (la ++ lb ++ [fma vd ra0 rb0], maskNone)
    else
      let (sa, ra) := if ra0 == vd then ([vmov256 .mm14 vd], .mm14) else ([], ra0)
      let (sb, rb) := if rb0 == vd then ([vmov256 .mm15 vd], .mm15) else ([], rb0)
      some (la ++ lb ++ sa ++ sb ++ [vmov256 vd vc, fma vd ra rb], maskNone)
  | .imm cc =>
    let lc ← x64VmoviWithIns .mm14 .w256 vd ((toBits (Ty.vec 2 f64) cc).setWidth 512)
    let (sa, ra) := if ra0 == vd then ([vmov256 .mm14 vd], .mm14) else ([], ra0)
    let (sb, rb) := if rb0 == vd then ([vmov256 .mm15 vd], .mm15) else ([], rb0)
    some (la ++ lb ++ sa ++ sb ++ lc ++ [fma vd ra rb], maskNone)
  | _ => none

/-- Emit memory-operand FMA (`vfmadd231sd` for `f64`, `vfmadd231pd` for `v4f64`) with
`b` loaded directly from `addrB` (`vd := pa * load(addrB) + pc`). -/
def x64EmitFmaMemIns (t : Ty) (vd : RegMm) (pa : PArg Reg64 RegMm CondCode t)
    (addrB : AddrArg Reg64) (pc : PArg Reg64 RegMm CondCode t) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid addrB then none
  else
    let (pre, memAddr) := x64AddrPrepIns addrB
    match t, pa, pc with
    | .float .d, .vec ra, .vec vc =>
      if vc == vd then
        some (pre ++ [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra) (.mem memAddr))], maskNone)
      else
        let (sa, ra') :=
          if ra == vd then ([x64Avx128I (.vmovq (.xmm .mm14) (.xmm vd))], .mm14) else ([], ra)
        some (sa ++ [x64Avx128I (.vmovq (.xmm vd) (.xmm vc))] ++ pre ++
          [x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm ra') (.mem memAddr))], maskNone)
    | .pair (.pair (.float .d) (.float .d)) (.pair (.float .d) (.float .d)), .vec ra, .vec vc =>
      let vmov256 (d s : RegMm) := x64AvxI .w256 (.vmovups (.avx (.ymm d)) (.avx (.ymm s)))
      if vc == vd then
        some (pre ++ [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra) (.mem memAddr))], maskNone)
      else
        let (sa, ra') := if ra == vd then ([vmov256 .mm14 vd], .mm14) else ([], ra)
        some (sa ++ [vmov256 vd vc] ++ pre ++
          [x64AvxI .w256 (.vfmadd231pd (.ymm vd) (.ymm ra') (.mem memAddr))], maskNone)
    | _, _, _ => none

/-- Emit memory-operand FMA (`vfmadd231sd` / `vfmadd231pd`), returning directives + flag mask. -/
def x64EmitFmaMem (t : Ty) (vd : RegMm) (pa : PArg Reg64 RegMm CondCode t)
    (addrB : AddrArg Reg64) (pc : PArg Reg64 RegMm CondCode t) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64EmitFmaMemIns t vd pa addrB pc)

/-- Emit packed 4×`f32` → `v4f64` conversion (`vcvtps2pd ymm, xmm`) from register or immediate. -/
def x64EmitVfcvtIns (s d : Ty) (pas : Tup (PArg Reg64 RegMm CondCode) [s])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [d]) : Option (List Instr × FlagMask) :=
  if h : s = v4f32 ∧ d = v4f64 then
    let pas' : Tup (PArg Reg64 RegMm CondCode) [v4f32] := h.1 ▸ pas
    let dsts' : Tup (PDst Reg64 RegMm CondCode) [v4f64] := h.2 ▸ dsts
    match pas', dsts' with
    | (.vec vs, ()), (.vec vd, ()) =>
      some ([x64AvxI .w256 (.vcvtps2pd (.ymm vd) (.avx (.xmm vs)))], maskNone)
    | (.imm c, ()), (.vec vd, ()) =>
      let bits := toBits v4f32 c
      some (x64Movi128VexIns .mm14 .mm15 (bits.extractLsb' 0 64) (bits.extractLsb' 64 64) ++
        [x64AvxI .w256 (.vcvtps2pd (.ymm vd) (.avx (.xmm .mm14)))], maskNone)
    | _, _ => none
  else none

/-- Emit fused memory-operand `vcvtps2pd ymm, xmmword ptr [addr]` (`v4f32 → v4f64`). -/
def x64EmitVfcvtMemIns (s d : Ty) (vd : RegMm) (addr : AddrArg Reg64) :
    Option (List Instr × FlagMask) :=
  if !x64AddrValid addr then none
  else if s == v4f32 && d == v4f64 then
    let (pre, memAddr) := x64AddrPrepIns addr
    some (pre ++ [x64AvxI .w256 (.vcvtps2pd (.ymm vd) (.mem memAddr))], maskNone)
  else none

/-- Emit fused memory-operand `vcvtps2pd`, returning directives + flag mask. -/
def x64EmitVfcvtMem (s d : Ty) (vd : RegMm) (addr : AddrArg Reg64) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64EmitVfcvtMemIns s d vd addr)

/-- Emit VEX256 `v4f64` sign-bit manipulation purely in YMM (`vpcmpeqd` + `vpsrlq`/`vpsllq` +
`vpand`/`vpxor`), with zero GPR roundtrips and zero flag clobbers. -/
def x64EmitV4F64BitUnaryIns (vd : RegMm) (pa : PArg Reg64 RegMm CondCode (Ty.vec 2 f64))
    (isAbs : Bool) : Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageV4F64Ins .mm14 pa
  let shiftOp := if isAbs
    then x64AvxI .w256 (.vpsrl .W64 (.avx (.ymm .mm15)) (.avx (.ymm .mm15)) (.imm8 (.int64 1)))
    else x64AvxI .w256 (.vpsll .W64 (.avx (.ymm .mm15)) (.avx (.ymm .mm15)) (.imm8 (.int64 63)))
  let bitOp := if isAbs
    then x64AvxI .w256 (.vpand (.avx (.ymm vd)) (.avx (.ymm ra)) (.avx (.ymm .mm15)))
    else x64AvxI .w256 (.vpxor (.avx (.ymm vd)) (.avx (.ymm ra)) (.avx (.ymm .mm15)))
  some (la ++
    [ x64AvxI .w256 (.vpcmpeq .W32 (.avx (.ymm .mm15)) (.avx (.ymm .mm15)) (.avx (.ymm .mm15)))
    , shiftOp
    , bitOp
    ], maskNone)

/-- Stage a `v8f64` operand into ZMM register `tmp` if immediate, or keep its register directly. -/
def x64StageV8F64Ins (tmp : RegMm) :
    PArg Reg64 RegMm CondCode (Ty.vec 3 f64) → Option (List Instr × RegMm)
  | .vec vr => some ([], vr)
  | .imm c =>
    (x64VmoviWithIns .mm14 .w512 tmp ((toBits (Ty.vec 3 f64) c).setWidth 512)).map (·, tmp)
  | _ => none

/-- Emit 3-operand EVEX-512 `v8f64` binary instruction (`vaddpd`/`vsubpd`/`vmulpd`/`vpandq`/
`vpxorq`). -/
def x64EmitV8F64BinIns (vd : RegMm) (pa pb : PArg Reg64 RegMm CondCode (Ty.vec 3 f64))
    (mk : RegMm → RegMm → RegMm → Instr) : Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageV8F64Ins .mm14 pa
  let (lb, rb) ← x64StageV8F64Ins .mm15 pb
  some (la ++ lb ++ [mk vd ra rb], maskNone)

/-- Emit FMA3 EVEX-512 `v8f64` fused multiply-add (`vfmadd231pd`, `a * b + c`) with aliasing
safety. -/
def x64EmitV8F64FmaIns (vd : RegMm) (pa pb pc : PArg Reg64 RegMm CondCode (Ty.vec 3 f64)) :
    Option (List Instr × FlagMask) := do
  let (la, ra0) ← x64StageV8F64Ins .mm14 pa
  let (lb, rb0) ← x64StageV8F64Ins .mm15 pb
  let vmov512 (d s : RegMm) := x64AvxI .w512 (.vmovdqu32 (.avx (.zmm d)) (.avx (.zmm s)))
  let fma (d s1 s2 : RegMm) := x64AvxI .w512 (.vfmadd231pd (.zmm d) (.zmm s1) (.avx (.zmm s2)))
  match pc with
  | .vec vc =>
    if vc == vd then some (la ++ lb ++ [fma vd ra0 rb0], maskNone)
    else
      let (sa, ra) := if ra0 == vd then ([vmov512 .mm14 vd], .mm14) else ([], ra0)
      let (sb, rb) := if rb0 == vd then ([vmov512 .mm15 vd], .mm15) else ([], rb0)
      some (la ++ lb ++ sa ++ sb ++ [vmov512 vd vc, fma vd ra rb], maskNone)
  | .imm cc =>
    let lc ← x64VmoviWithIns .mm14 .w512 vd ((toBits (Ty.vec 3 f64) cc).setWidth 512)
    let (sa, ra) := if ra0 == vd then ([vmov512 .mm14 vd], .mm14) else ([], ra0)
    let (sb, rb) := if rb0 == vd then ([vmov512 .mm15 vd], .mm15) else ([], rb0)
    some (la ++ lb ++ sa ++ sb ++ lc ++ [fma vd ra rb], maskNone)
  | _ => none

/-- Emit EVEX-512 `v8f64` sign-bit manipulation purely in ZMM (`vpternlogd 0xFF` +
`vpsrlq`/`vpsllq` + `vpandq`/`vpxorq`), with zero GPR roundtrips and zero flag clobbers. -/
def x64EmitV8F64BitUnaryIns (vd : RegMm) (pa : PArg Reg64 RegMm CondCode (Ty.vec 3 f64))
    (isAbs : Bool) : Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageV8F64Ins .mm14 pa
  let shiftOp := if isAbs
    then x64AvxI .w512 (.vpsrl .W64 (.avx (.zmm .mm15)) (.avx (.zmm .mm15)) (.imm8 (.int64 1)))
    else x64AvxI .w512 (.vpsll .W64 (.avx (.zmm .mm15)) (.avx (.zmm .mm15)) (.imm8 (.int64 63)))
  let bitOp := if isAbs
    then x64AvxI .w512 (.vpandq (.zmm vd) (.zmm ra) (.avx (.zmm .mm15)))
    else x64AvxI .w512 (.vpxorq (.zmm vd) (.zmm ra) (.avx (.zmm .mm15)))
  some (la ++
    [ x64TernlogI .w512 .mm15 .mm15 .mm15 0xFF
    , shiftOp
    , bitOp
    ], maskNone)

/-- Emit pure-VEX/EVEX bitwise `and`/`xor` on `f64`, `v2f64`, `v4f64`, or `v8f64`. -/
def x64EmitF64VecBitBinIns {t : Ty} (isAnd : Bool)
    (pas : Tup (PArg Reg64 RegMm CondCode) [t, t])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [t]) : Option (List Instr × FlagMask) :=
  match f64VecShape? t, pas, dsts with
  | some .scalar, (pa, pb, ()), (.vec vd, ()) =>
    x64EmitF64BinIns vd pa pb fun d s1 s2 =>
      if isAnd then x64Avx128I (.vpand (.avx (.xmm d)) (.avx (.xmm s1)) (.avx (.xmm s2)))
      else x64Avx128I (.vpxor (.avx (.xmm d)) (.avx (.xmm s1)) (.avx (.xmm s2)))
  | some .v2, (pa, pb, ()), (.vec vd, ()) => do
    let (la, ra) ← match pa with
      | .vec vr => some ([], vr)
      | .imm c => some (x64Movi128VexIns .mm14 .mm15 c.1 c.2, .mm14)
      | _ => none
    let (lb, rb) ← match pb with
      | .vec vr => some ([], vr)
      | .imm c => some (x64Movi128VexIns .mm15 vd c.1 c.2, .mm15)
      | _ => none
    let (la', ra') := if rb == .mm15 && ra == vd then
      (la ++ [x64Avx128I (.vmovups (.avx (.xmm .mm14)) (.avx (.xmm vd)))], .mm14)
    else (la, ra)
    let op := if isAnd
      then x64Avx128I (.vpand (.avx (.xmm vd)) (.avx (.xmm ra')) (.avx (.xmm rb)))
      else x64Avx128I (.vpxor (.avx (.xmm vd)) (.avx (.xmm ra')) (.avx (.xmm rb)))
    some (la' ++ lb ++ [op], maskNone)
  | some .v4, (pa, pb, ()), (.vec vd, ()) =>
    x64EmitV4F64BinIns vd pa pb fun d s1 s2 =>
      if isAnd then x64AvxI .w256 (.vpand (.avx (.ymm d)) (.avx (.ymm s1)) (.avx (.ymm s2)))
      else x64AvxI .w256 (.vpxor (.avx (.ymm d)) (.avx (.ymm s1)) (.avx (.ymm s2)))
  | some .v8, (pa, pb, ()), (.vec vd, ()) =>
    x64EmitV8F64BinIns vd pa pb fun d s1 s2 =>
      if isAnd then x64AvxI .w512 (.vpandq (.zmm d) (.zmm s1) (.avx (.zmm s2)))
      else x64AvxI .w512 (.vpxorq (.zmm d) (.zmm s1) (.avx (.zmm s2)))
  | _, _, _ => none

/-- Emit branchless scalar `f64` IEEE-754 comparison via `vucomisd`. -/
def x64EmitF64CmpIns (o : FCmpOp) (pa pb : PArg Reg64 RegMm CondCode f64)
    (pd : PDst Reg64 RegMm CondCode .bool) : Option (List Instr × FlagMask) :=
  match pd with
  | .gpr rd =>
    match pa, pb with
    | .imm ca, .imm cb =>
      some ([x64MoviI rd (BitVec.ofNat 64 (fcmpLeaf o .d ca cb).toNat)], maskNone)
    | _, _ => do
      let (la, ra) ← x64StageF64Ins .mm14 pa
      let (lb, rb) ← x64StageF64Ins .mm15 pb
      let ucomi (s1 s2 : RegMm) := x64Avx128I (.vucomisd (.xmm s1) (.avx (.xmm s2)))
      let tail : List Instr := match o with
        | .gt  => [ucomi ra rb, ins8I (.setcc .a (.reg (b8 rd)))]
        | .ge  => [ucomi ra rb, ins8I (.setcc .nc (.reg (b8 rd)))]
        | .lt  => [ucomi rb ra, ins8I (.setcc .a (.reg (b8 rd)))]
        | .le  => [ucomi rb ra, ins8I (.setcc .nc (.reg (b8 rd)))]
        | .ord => [ucomi ra rb, ins8I (.setcc .np (.reg (b8 rd)))]
        | .uno => [ucomi ra rb, ins8I (.setcc .p (.reg (b8 rd)))]
        | .eq =>
          [ ucomi ra rb
          , ins8I (.setcc .z (.reg (b8 .r10)))
          , ins32I (.movzx (.reg (d .r10)) (.reg (b8 .r10)))
          , ins8I (.setcc .np (.reg (b8 .r11)))
          , ins32I (.movzx (.reg (d .r11)) (.reg (b8 .r11)))
          , insI (.and (.reg (q .r10)) (.reg (q .r11)))
          , insI (.mov (.reg (q rd)) (.reg (q .r10)))
          ]
        | .ne =>
          [ ucomi ra rb
          , ins8I (.setcc .nz (.reg (b8 .r10)))
          , ins32I (.movzx (.reg (d .r10)) (.reg (b8 .r10)))
          , ins8I (.setcc .p (.reg (b8 .r11)))
          , ins32I (.movzx (.reg (d .r11)) (.reg (b8 .r11)))
          , insI (.or (.reg (q .r10)) (.reg (q .r11)))
          , insI (.mov (.reg (q rd)) (.reg (q .r10)))
          ]
      some (la ++ lb ++ tail, maskAll)
  | .flag cc => do
    let (la, ra) ← x64StageF64Ins .mm14 pa
    let (lb, rb) ← x64StageF64Ins .mm15 pb
    match o, cc with
    | .gt, .a | .ge, .nc | .ord, .np | .uno, .p =>
      some (la ++ lb ++ [x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb)))], maskAll)
    | .lt, .a | .le, .nc =>
      some (la ++ lb ++ [x64Avx128I (.vucomisd (.xmm rb) (.avx (.xmm ra)))], maskAll)
    | _, _ => none
  | .vec _ => none

/-- Emit fused VEX `vucomisd` + `jp`/`jne` branch for `f64` `.ne` (`inv = false`) or inverted
`.eq` (`inv = true`): jumps to `l` iff unordered (`PF=1`) or not-equal (`ZF=0`). -/
def x64EmitF64CmpJccIns (o : FCmpOp) (f : Fmt)
    (pa pb : PArg Reg64 RegMm CondCode (.float f)) (inv : Bool) (l : Sym) :
    Option (List Instr × FlagMask) :=
  match f, pa, pb with
  | .d, .imm _, .imm _ => none
  | .d, pa, pb =>
    if (o == .ne && !inv) || (o == .eq && inv) then do
      let (la, ra) ← x64StageF64Ins .mm14 pa
      let (lb, rb) ← x64StageF64Ins .mm15 pb
      some (la ++ lb ++
        [ x64Avx128I (.vucomisd (.xmm ra) (.avx (.xmm rb)))
        , insI (.jcc .p l)
        , insI (.jcc .nz l)
        ], maskAll)
    else none
  | _, _, _ => none

/-- Emit fused VEX `vucomisd` + `jp`/`jne` branch, returning directives + flag mask. -/
def x64EmitF64CmpJcc (o : FCmpOp) (f : Fmt)
    (pa pb : PArg Reg64 RegMm CondCode (.float f)) (inv : Bool) (l : Sym) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64EmitF64CmpJccIns o f pa pb inv l)

/-- Emit branchless scalar `f64` select (`cmovcc` on GPR scratch + `vmovq`). -/
def x64EmitF64SelectIns (vd : RegMm) (pc : PArg Reg64 RegMm CondCode .bool)
    (pa pb : PArg Reg64 RegMm CondCode f64) : Option (List Instr × FlagMask) :=
  match pc with
  | .imm b =>
    match if b then pa else pb with
    | .vec vs => some ([x64Avx128I (.vmovq (.xmm vd) (.xmm vs))], maskNone)
    | .imm c => some (x64Movi64Ins vd c, maskNone)
    | _ => none
  | .flag cc => do
    let la ← x64LoadF64ToGprIns .r10 pa
    let lb ← x64LoadF64ToGprIns .r11 pb
    some (la ++ lb ++
      [ insI (.cmovcc cc (q .r11) (.reg (q .r10)))
      , x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q .r11)))
      ], maskNone)
  | .gpr rc => do
    let la ← x64LoadF64ToGprIns .r10 pa
    let lb ← x64LoadF64ToGprIns .r11 pb
    some (la ++ lb ++
      [ ins8I (.test (.reg (b8 rc)) (.reg (b8 rc)))
      , insI (.cmovcc .nz (q .r11) (.reg (q .r10)))
      , x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q .r11)))
      ], maskAll)
  | .vec _ => none

/-- Emit signed integer (`i8`/`i16`/`i32`/`i64`) to `f64` conversion via `vcvtsi2sd`. -/
def x64EmitSitofp64Ins (n : Nat) (vd : RegMm) (pa : PArg Reg64 RegMm CondCode (.bits n)) :
    Option (List Instr × FlagMask) :=
  match pa with
  | .imm c =>
    if n == 8 || n == 16 || n == 32 || n == 64 then
      some (x64Movi64Ins vd (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64 c.toInt)),
        maskNone)
    else none
  | .gpr rs =>
    match n with
    | 8 =>
      some ([ ins32I (.movsx (.reg (d .r10)) (.reg (b8 rs)))
            , x64Avx128I (.vcvtsi2sd .W32 (.xmm vd) (.xmm vd) (.reg (d .r10)))
            ], maskNone)
    | 16 =>
      some ([ ins32I (.movsx (.reg (d .r10)) (.reg (h16 rs)))
            , x64Avx128I (.vcvtsi2sd .W32 (.xmm vd) (.xmm vd) (.reg (d .r10)))
            ], maskNone)
    | 32 => some ([x64Avx128I (.vcvtsi2sd .W32 (.xmm vd) (.xmm vd) (.reg (d rs)))], maskNone)
    | 64 => some ([x64Avx128I (.vcvtsi2sd .W64 (.xmm vd) (.xmm vd) (.reg (q rs)))], maskNone)
    | _ => none
  | _ => none

/-- Emit unsigned integer (`i8`/`i16`/`i32`/`i64`) to `f64` conversion (branchless, exact RN-even
for all `u64` via `hi * 2^32 + lo` in `vfmadd231sd`). -/
def x64EmitUitofp64Ins (n : Nat) (vd : RegMm) (pa : PArg Reg64 RegMm CondCode (.bits n)) :
    Option (List Instr × FlagMask) :=
  match pa with
  | .imm c =>
    if n == 8 || n == 16 || n == 32 || n == 64 then
      some (x64Movi64Ins vd (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64 c.toNat)),
        maskNone)
    else none
  | .gpr rs =>
    match n with
    | 8 =>
      some ([ ins32I (.movzx (.reg (d .r10)) (.reg (b8 rs)))
            , x64Avx128I (.vcvtsi2sd .W64 (.xmm vd) (.xmm vd) (.reg (q .r10)))
            ], maskNone)
    | 16 =>
      some ([ ins32I (.movzx (.reg (d .r10)) (.reg (h16 rs)))
            , x64Avx128I (.vcvtsi2sd .W64 (.xmm vd) (.xmm vd) (.reg (q .r10)))
            ], maskNone)
    | 32 =>
      some ([ ins32I (.mov (.reg (d .r10)) (.reg (d rs)))
            , x64Avx128I (.vcvtsi2sd .W64 (.xmm vd) (.xmm vd) (.reg (q .r10)))
            ], maskNone)
    | 64 =>
      some ([ insI (.mov (.reg (q .r10)) (.reg (q rs)))
            , insI (.shr (.reg (q .r10)) (.imm8 (.int64 32)))
            , x64Avx128I (.vcvtsi2sd .W64 (.xmm .mm14) (.xmm .mm14) (.reg (q .r10)))
            , ins32I (.mov (.reg (d .r10)) (.reg (d rs)))
            , x64Avx128I (.vcvtsi2sd .W64 (.xmm vd) (.xmm vd) (.reg (q .r10)))
            ] ++ x64Movi64Ins .mm15 0x41F0000000000000#64 ++
            [ x64Avx128I (.vfmadd231sd (.xmm vd) (.xmm .mm14) (.avx (.xmm .mm15)))
            ], maskAll)
    | _ => none
  | _ => none

/-- Emit `f64` to signed integer (`i8`/`i16`/`i32`/`i64`) truncation via `vcvttsd2si`. -/
def x64EmitFptosi64Ins (n : Nat) (rd : Reg64) (pa : PArg Reg64 RegMm CondCode f64) :
    Option (List Instr × FlagMask) := do
  let (la, ra) ← x64StageF64Ins .mm14 pa
  match n with
  | 8 | 16 | 32 =>
    some (la ++ [x64Avx128I (.vcvttsd2si .W32 (d rd) (.avx (.xmm ra)))], maskNone)
  | 64 =>
    some (la ++ [x64Avx128I (.vcvttsd2si .W64 (q rd) (.avx (.xmm ra)))], maskNone)
  | _ => none

/-- Emit `f64` to unsigned integer (`i8`/`i16`/`i32`/`i64`) truncation (branchless for `u64`). -/
def x64EmitFptoui64Ins (n : Nat) (rd : Reg64) (pa : PArg Reg64 RegMm CondCode f64) :
    Option (List Instr × FlagMask) :=
  match n with
  | 8 | 16 | 32 => do
    let (la, ra) ← x64StageF64Ins .mm14 pa
    some (la ++ [x64Avx128I (.vcvttsd2si .W64 (q rd) (.avx (.xmm ra)))], maskNone)
  | 64 =>
    match pa with
    | .imm ca =>
      let z := match truncToInt (unpackFloat .d ca) with
        | some k => BitVec.ofInt 64 k
        | none => 0#64
      some ([x64MoviI rd z], maskNone)
    | .vec va =>
      some (x64Movi64Ins .mm14 0x43E0000000000000#64 ++
        [ x64Avx128I (.vsubsd (.xmm .mm15) (.xmm va) (.avx (.xmm .mm14)))
        , x64Avx128I (.vcvttsd2si .W64 (q .r10) (.avx (.xmm va)))
        , x64Avx128I (.vcvttsd2si .W64 (q .r11) (.avx (.xmm .mm15)))
        , x64MoviI rd 0x8000000000000000#64
        , insI (.xor (.reg (q .r11)) (.reg (q rd)))
        , x64Avx128I (.vucomisd (.xmm va) (.avx (.xmm .mm14)))
        , insI (.cmovcc .nc (q .r10) (.reg (q .r11)))
        , insI (.mov (.reg (q rd)) (.reg (q .r10)))
        ], maskAll)
    | _ => none
  | _ => none

/-- Emit scalar `f64 ↔ i64` bitcast (`vmovq` between XMM and GPR). -/
def x64EmitF64BitcastIns (t u : Ty) (pas : Tup (PArg Reg64 RegMm CondCode) [t])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [u]) : Option (List Instr × FlagMask) :=
  match t, u, pas, dsts with
  | .float .d, .bits 64, (pa, ()), (.gpr rd, ()) => (x64LoadF64ToGprIns rd pa).map (·, maskNone)
  | .bits 64, .float .d, (.gpr rs, ()), (.vec vd, ()) =>
    some ([x64Avx128I (.vmovIn .W64 (.xmm vd) (.reg (q rs)))], maskNone)
  | .bits 64, .float .d, (.imm c, ()), (.vec vd, ()) => some (x64Movi64Ins vd c, maskNone)
  | _, _, _, _ => none

/-- Shared dispatcher for 128-bit in-place binary ops (`shufb`/`alignr`/`blendw`/`fadd`/`fsub`). -/
def x64BinInPlace128Ins {t : Ty} (ok : Bool)
    (pas : Tup (PArg Reg64 RegMm CondCode) [t, t])
    (dsts : Tup (PDst Reg64 RegMm CondCode) [t])
    (emit : RegMm → RegMm → Instr) : Option (List Instr × FlagMask) :=
  if !ok then none
  else match pas, dsts with
    | (pa, pb, ()), (.vec vd, ()) => (x64EmitBinInPlaceIns .w128 t vd pa pb emit).map (·, maskNone)
    | _, _ => none

/-- Internal instruction stream for `x64Vop`. -/
def x64VopIns {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) : Option (List Instr × FlagMask) :=
  let withWide (t : Ty) (dsts : Tup (PDst Reg64 RegMm CondCode) [t])
      (f : SlotWidth → RegMm → Option (List Instr)) : Option (List Instr × FlagMask) :=
    match x64VecSlotWidth t, dsts with
    | some w, (.vec vd, ()) => if w == .w64 then none else (f w vd).map (·, maskNone)
    | _, _ => none
  match code with
  | .copy t | .declassify t =>
    match x64VecSlotWidth t, pas, dsts with
    | some w, (pa, ()), (.vec vd, ()) =>
      match pa with
      | .vec vs => some (x64VmovIns w vd vs, maskNone)
      | .imm c => (x64VmoviIns w vd ((toBits t c).setWidth 512)).map (·, maskNone)
      | _ => none
    | _, _, _ => none
  | .add t =>
    if !x64IsI32Vec t then none
    else match pas with
      | (pa, pb, ()) => withWide t dsts fun w vd => x64EmitVpadddIns w t vd pa pb
  | .and t =>
    if x64IsF64Vec t then x64EmitF64VecBitBinIns true pas dsts
    else x64WideTernlogBinIns 0xC0 pas dsts
  | .or t =>
    if x64IsF64Vec t then none
    else x64WideTernlogBinIns 0xFC pas dsts
  | .xor t =>
    if x64IsF64Vec t then x64EmitF64VecBitBinIns false pas dsts
    else x64WideTernlogBinIns 0x3C pas dsts
  | .not t =>
    if x64IsF64Vec t then none
    else match pas with
      | (pa, ()) => withWide t dsts fun w vd =>
        x64EmitUnaryIns w t vd pa (fun d s => x64TernlogI w d s s 0x33)
  | .ternlog t imm =>
    if x64IsF64Vec t then none
    else match pas with
      | (pa, pb, pc, ()) => withWide t dsts fun w vd => x64EmitTernlogIns w t vd imm pa pb pc
  | .rotr _ =>
    x64UniformShiftI32Ins pas dsts fun w cnt d s =>
      x64AvxI w
        (.vpror .W32 (.avx (x64AvxRegOf w d)) (.avx (x64AvxRegOf w s)) (.int64 (Int64.ofNat cnt)))
  | .lshr _ =>
    x64UniformShiftI32Ins pas dsts fun w cnt d s =>
      x64AvxI w
        (.vpsrl .W32 (.avx (x64AvxRegOf w d)) (.avx (x64AvxRegOf w s))
          (.imm8 (.int64 (Int64.ofNat cnt))))
  | .shufd t imm =>
    if !x64Is128Vec t then none
    else match pas, dsts with
      | (pa, ()), (.vec vd, ()) =>
        let emit d s :=
          x64Avx128I (.pshufd (.avx (.xmm d)) (.avx (.xmm s)) (.int64 (Int64.ofNat imm.toNat)))
        (x64EmitUnaryIns .w128 t vd pa emit).map (·, maskNone)
      | _, _ => none
  | .shufb t =>
    x64BinInPlace128Ins (x64Is128Vec t) pas dsts fun d s =>
      x64Avx128I (.pshufb (.avx (.xmm d)) (.avx (.xmm s)))
  | .alignr t imm =>
    x64BinInPlace128Ins (x64Is128Vec t) pas dsts fun d s =>
      x64Avx128I (.palignr (.avx (.xmm d)) (.avx (.xmm s)) (.int64 (Int64.ofNat imm.toNat)))
  | .blendw t imm =>
    x64BinInPlace128Ins (x64Is128Vec t) pas dsts fun d s =>
      x64Avx128I (.pblendw (.avx (.xmm d)) (.avx (.xmm s)) (.int64 (Int64.ofNat imm.toNat)))
  | .fadd t =>
    match f64VecShape? t, pas, dsts with
    | some .scalar, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitF64BinIns vd pa pb fun d s1 s2 =>
        x64Avx128I (.vaddsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))
    | some .v4, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitV4F64BinIns vd pa pb fun d s1 s2 =>
        x64AvxI .w256 (.vaddpd (.ymm d) (.ymm s1) (.avx (.ymm s2)))
    | some .v8, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitV8F64BinIns vd pa pb fun d s1 s2 =>
        x64AvxI .w512 (.vaddpd (.zmm d) (.zmm s1) (.avx (.zmm s2)))
    | _, _, _ =>
      x64BinInPlace128Ins (x64IsF32Vec t && t.size == 128) pas dsts fun d s =>
        x64Avx128I (.addps (.avx (.xmm d)) (.avx (.xmm s)))
  | .fsub t =>
    match f64VecShape? t, pas, dsts with
    | some .scalar, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitF64BinIns vd pa pb fun d s1 s2 =>
        x64Avx128I (.vsubsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))
    | some .v4, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitV4F64BinIns vd pa pb fun d s1 s2 =>
        x64AvxI .w256 (.vsubpd (.ymm d) (.ymm s1) (.avx (.ymm s2)))
    | some .v8, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitV8F64BinIns vd pa pb fun d s1 s2 =>
        x64AvxI .w512 (.vsubpd (.zmm d) (.zmm s1) (.avx (.zmm s2)))
    | _, _, _ =>
      x64BinInPlace128Ins (x64IsF32Vec t && t.size == 128) pas dsts fun d s =>
        x64Avx128I (.subps (.avx (.xmm d)) (.avx (.xmm s)))
  | .fmul t =>
    match f64VecShape? t, pas, dsts with
    | some .scalar, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitF64BinIns vd pa pb fun d s1 s2 =>
        x64Avx128I (.vmulsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))
    | some .v4, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitV4F64BinIns vd pa pb fun d s1 s2 =>
        x64AvxI .w256 (.vmulpd (.ymm d) (.ymm s1) (.avx (.ymm s2)))
    | some .v8, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitV8F64BinIns vd pa pb fun d s1 s2 =>
        x64AvxI .w512 (.vmulpd (.zmm d) (.zmm s1) (.avx (.zmm s2)))
    | _, _, _ => none
  | .fdiv t =>
    match t, pas, dsts with
    | .float .d, (pa, pb, ()), (.vec vd, ()) =>
      x64EmitF64BinIns vd pa pb fun d s1 s2 =>
        x64Avx128I (.vdivsd (.xmm d) (.xmm s1) (.avx (.xmm s2)))
    | _, _, _ => none
  | .ffma t =>
    match f64VecShape? t, pas, dsts with
    | some .scalar, (pa, pb, pc, ()), (.vec vd, ()) => x64EmitF64FmaIns vd pa pb pc
    | some .v4, (pa, pb, pc, ()), (.vec vd, ()) => x64EmitV4F64FmaIns vd pa pb pc
    | some .v8, (pa, pb, pc, ()), (.vec vd, ()) => x64EmitV8F64FmaIns vd pa pb pc
    | _, _, _ => none
  | .fsqrt t =>
    match t, pas, dsts with
    | .float .d, (pa, ()), (.vec vd, ()) => do
      let (la, ra) ← x64StageF64Ins .mm14 pa
      some (la ++ [x64Avx128I (.vsqrtsd (.xmm vd) (.xmm ra) (.avx (.xmm ra)))], maskNone)
    | _, _, _ => none
  | .fneg t =>
    match f64VecShape? t, pas, dsts with
    | some .scalar, (pa, ()), (.vec vd, ()) => x64EmitF64BitUnaryIns vd pa false
    | some .v4, (pa, ()), (.vec vd, ()) => x64EmitV4F64BitUnaryIns vd pa false
    | some .v8, (pa, ()), (.vec vd, ()) => x64EmitV8F64BitUnaryIns vd pa false
    | _, _, _ => none
  | .fabs t =>
    match f64VecShape? t, pas, dsts with
    | some .scalar, (pa, ()), (.vec vd, ()) => x64EmitF64BitUnaryIns vd pa true
    | some .v4, (pa, ()), (.vec vd, ()) => x64EmitV4F64BitUnaryIns vd pa true
    | some .v8, (pa, ()), (.vec vd, ()) => x64EmitV8F64BitUnaryIns vd pa true
    | _, _, _ => none
  | .fcmp o t m h =>
    match t, m, h, pas, dsts with
    | .float .d, .bool, rfl, (pa, pb, ()), (pd, ()) => x64EmitF64CmpIns o pa pb pd
    | _, _, _, _, _ => none
  | .select t =>
    match t, pas, dsts with
    | .float .d, (pc, pa, pb, ()), (.vec vd, ()) => x64EmitF64SelectIns vd pc pa pb
    | _, _, _ => none
  | .bitcast t u _ => x64EmitF64BitcastIns t u pas dsts
  | .sitofp n f =>
    match f, pas, dsts with
    | .d, (pa, ()), (.vec vd, ()) => x64EmitSitofp64Ins n vd pa
    | _, _, _ => none
  | .uitofp n f =>
    match f, pas, dsts with
    | .d, (pa, ()), (.vec vd, ()) => x64EmitUitofp64Ins n vd pa
    | _, _, _ => none
  | .fptosi f n =>
    match f, pas, dsts with
    | .d, (pa, ()), (.gpr rd, ()) => x64EmitFptosi64Ins n rd pa
    | _, _, _ => none
  | .fptoui f n =>
    match f, pas, dsts with
    | .d, (pa, ()), (.gpr rd, ()) => x64EmitFptoui64Ins n rd pa
    | _, _, _ => none
  | .vfcvt s d => x64EmitVfcvtIns s d pas dsts
  | .mkpair _ _ => x64EmitMkpairIns pas dsts
  | .unpair _ _ => x64EmitUnpairIns pas dsts
  | _ => none

/-- SysV x64 SIMD instruction selection for `OpCode`. -/
def x64Vop {sig rs : List Ty} (code : OpCode sig rs)
    (pas : Tup (PArg Reg64 RegMm CondCode) sig)
    (dsts : Tup (PDst Reg64 RegMm CondCode) rs) (_vh : VariantHint) :
    Option (List Directive × FlagMask) :=
  emitCleanPair (x64VopIns code pas dsts)

/-- SysV x64 `VecIsa` instance. -/
@[reducible] def x64Vec : VecIsa Reg64 RegMm CondCode Directive where
  vecScratch := x64VecScratch
  vecAllocatable := x64VecAllocatable
  vecArgRegs := x64VecArgRegs
  vecRetRegs := x64VecRetRegs
  isAbiVec := x64IsAbiVec
  vecSlotWidth := x64VecSlotWidth
  vmov := x64Vmov
  vmovi := x64Vmovi
  vslotSt := x64VslotSt
  vslotLd := x64VslotLd
  vop := x64Vop
  vload := x64Vload
  vstore := x64Vstore
  supportsVecOp := x64SupportsVecOp
  vffmaMem? := some x64EmitFmaMem
  vfcvtMem? := some x64EmitVfcvtMem
  fcmpJcc? := some x64EmitF64CmpJcc

end LeanQbe.T.Amd64
