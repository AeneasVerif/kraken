module

public import LeanQbe.T.Amd64.Isel
public import LeanQbe.T.Amd64.IselVec
public import LeanQbe.T.Amd64.Frame
public import LeanQbe.T.Amd64.BlockLayout
public import LeanQbe.T.Amd64.FoldLoadMulx
public import LeanQbe.T.Legal

/-!
# SysV x64 Pure `Isa` & `LegalTarget`

Provides `x64Isa : Isa` and `x64LegalTarget : LegalTarget` with zero `*Lemmas*` imports so
executables (`leanqbe`) and pure compilation consumers do not link verification proof objects.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64

open LeanQbe.T Kraken.X64

/-- True iff `x64Load`/`x64Store`/`x64Vload`/`x64Vstore` encodes `[base + disp]` in one
displacement operand without scratch materialization. -/
def x64SupportsAddrDisp (t : Ty) (d : BitVec 64) : Bool :=
  let okTy := match t with
    | .bool => true
    | .bits n => x64BitWidths.contains n
    | .pair _ _ => (x64VecSlotWidth t).isSome
    | .float _ => (x64VecSlotWidth t).isSome
  okTy && fitsImm32 d

/-- True iff `x64Load`/`x64Store`/`x64Vload`/`x64Vstore` encodes `[base + idx*scale + disp]`
in one SIB+disp operand without scratch materialization. -/
def x64SupportsAddrIdx (t : Ty) (_sc : AddrScale) (d : BitVec 64) : Bool :=
  x64SupportsAddrDisp t d

/-- True iff `x64CmpMem` / `x64TestMem` supports a scalar memory operand of type `t`. -/
def x64SupportsCmpMem : Ty → Bool
  | .bits n => x64BitWidths.contains n
  | _ => false

/-- Pure SysV x64 `Isa` (zero `*Lemmas*` imports). -/
@[reducible] def x64Isa : Isa where
  Reg := Reg64
  VReg := RegMm
  Cond := CondCode
  Directive := Directive
  gpr := x64Gpr
  vec := x64Vec
  frame := x64Frame
  supportsAddrDisp := x64SupportsAddrDisp
  supportsAddrIdx := x64SupportsAddrIdx
  supportsTestFuse := true
  supportsCmpMem := x64SupportsCmpMem
  supportsTestMem := x64SupportsCmpMem
  supportsAddrZextIdx := x64SupportsAddrIdx
  supportsCmpMemZextIdx := x64SupportsCmpMem
  addrZextGprZOnly := true
  postPair? := some (fun ds => foldLoadMulxDirs (x64LayoutDirs ds))

/-- x86-64 vector ISA feature profile controlling packed `f64` legalization width. -/
inductive X64FeatureProfile where
  | avx2
  | avx512
  deriving DecidableEq, Repr

/-- SysV x64 legalization capability record aligned with `x64Isa` (`[8, 16, 32, 64]` scalar,
`[128, 256, 512]` packed `[i32, f32]` SIMD, `[128, 256]` packed `f64` for `.avx2` or
`[128, 256, 512]` packed `f64` for `.avx512`, no SHA-NI). -/
def x64LegalTargetFor (prof : X64FeatureProfile) : LegalTarget :=
  let f64Widths : List Nat := match prof with
    | .avx2 => [128, 256]
    | .avx512 => [128, 256, 512]
  let f64ArithOk (t : Ty) : Bool :=
    x64IsF64Vec t && (t.size == 256 || (prof == .avx512 && t.size == 512))
  { LegalTarget.x64 [128, 256, 512] with
    oracle := ⟨fun t =>
      (PackOracle.g13 [128, 256, 512] [i32, f32]).keepPacked t ||
      (PackOracle.g13 f64Widths [f64]).keepPacked t⟩
    floatFmts := [.s, .d]
    vecIntOpSupported := fun {_ _} code t uniformImm =>
      if x64IsF64Vec t then
        match code with
        | .copy _ | .declassify _ | .and _ | .xor _ => true
        | _ => false
      else
        match code with
        | .copy _ | .declassify _ => true
        | .add _ => isI32Vec t
        | .and _ | .or _ | .xor _ | .not _ | .ternlog _ _ => true
        | .rotr _ | .lshr _ => isI32Vec t && uniformImm
        | .shufd _ _ | .shufb _ | .alignr _ _ | .blendw _ _ => t.size == 128
        | _ => false
    vecFloatOpSupported := fun {_ _} code t =>
      match code with
      | .fadd _ | .fsub _ => (isF32Vec t && t.size == 128) || f64ArithOk t
      | .fmul _ | .ffma _ | .fabs _ | .fneg _ => f64ArithOk t
      | .vfcvt s d => s == v4f32 && d == v4f64
      | _ => false }

/-- Baseline SysV x64 legalization target (AVX2/FMA3; zero EVEX on `f64` kernels). -/
abbrev x64LegalTarget : LegalTarget := x64LegalTargetFor .avx2

/-- AVX-512F SysV x64 legalization target (`v8f64` EVEX-512 enabled). -/
abbrev x64Avx512LegalTarget : LegalTarget := x64LegalTargetFor .avx512

theorem x64LegalTarget_valid : x64LegalTarget.valid = true := by
  decide

theorem x64Avx512LegalTarget_valid : x64Avx512LegalTarget.valid = true := by
  decide

end LeanQbe.T.Amd64
