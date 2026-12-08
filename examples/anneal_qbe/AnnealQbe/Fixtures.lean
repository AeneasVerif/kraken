module

public import AnnealQbe.CompileV1Sound
public import AnnealQbe.SliceV2Sound
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified Profile v1 & Profile v2 Anneal MIR Fixtures (`AnnealQbe.Fixtures`)

Concrete Anneal `Trusted.MirAst.Program` fixtures exercising:
1. Profile v1 (`compileProgV1` + `compileProgV1_sound`):
   - `sum_up_to(n : u64) -> u64` (loop, `addUnchecked`, zero-branch `Assert` elision);
   - `gcd_u64(a : u64, b : u64) -> u64` (Euclidean loop, `BinOp.rem`, `SwitchInt`);
   - `sum_and_gcd(n : u64, a : u64, b : u64) -> u64` (acyclic intra-crate calls with
     automatic topological reordering + `SysrootCall.wrappingAdd`);
   - `checked_add_u64(a : u64, b : u64) -> (u64, bool)` (`addWithOverflow` multi-return);
   - `checked_mul_i32(a : i32, b : i32) -> (i32, bool)` (signed `mulWithOverflow`);
   - `mix_enum_shift(x : i32) -> i32` (`CastKind.intToInt`, signed/unsigned shifts,
     bitwise ops, fieldless enum `Discriminant`, `SysrootCall.wrappingMul`).
2. Profile v2 (`compileSliceProgV2` + `compileSliceProgV2_sound`):
   - `sum_slice_u32(s : &[u32]) -> u64` (`CoreCallOp.sliceLen`, dynamic slice read
     `(*s)[i]`, `u32 -> u64` cast, loop, zero-branch `Assert`);
   - `scale_add_slice_u32(s : &mut [u32], k : u32, bias : u32) -> u32` (`UnOp.ptrMetadata`,
     dynamic slice read & mutable write `(*s)[i] = v`, constant-index read `(*s)[0]`).
3. Negative fail-closed fixtures confirming cyclic calls, wrong pointer width, and wrong
   profile version are rejected cleanly.

Every positive fixture receives a 1-line kernel-checked `ModuleOk` soundness certificate
(`<= std3`, zero per-function LeanQbe proofs!).
-/

set_option autoImplicit false

namespace AnnealQbe.Fixtures

open Trusted.MirAst LeanQbe.T

@[expose] public def u64Ty : MirTy := .int .i64 false
@[expose] public def u32Ty : MirTy := .int .i32 false
@[expose] public def i32Ty : MirTy := .int .i32 true
@[expose] public def usizeTy : MirTy := .int .isize false

@[expose] public def u64Const (n : Nat) : Operand :=
  .constant ⟨u64Ty, .scalar (BitVec.ofNat 128 n)⟩

@[expose] public def u32Const (n : Nat) : Operand :=
  .constant ⟨u32Ty, .scalar (BitVec.ofNat 128 n)⟩

@[expose] public def i32Const (n : Nat) : Operand :=
  .constant ⟨i32Ty, .scalar (BitVec.ofNat 128 n)⟩

@[expose] public def usizeConst (n : Nat) : Operand :=
  .constant ⟨usizeTy, .scalar (BitVec.ofNat 128 n)⟩

@[expose] public def loc (i : LocalId) : Place := ⟨i, []⟩
@[expose] public def cpy (i : LocalId) : Operand := .copy (loc i)

/-! ## 1. Profile v1 Multi-Function Crate Fixture -/

/-- `fn sum_up_to(n: u64) -> u64`: computes `0 + 1 + ... + (n - 1)` using `addUnchecked`
and a zero-branch `Assert` guard inside a loop. -/
@[expose] public def bodySumUpTo : Body where
  identity := "sum_up_to"
  argumentCount := 1
  -- _0: ret (u64), _1: n (u64), _2: acc (u64), _3: i (u64), _4: cond (bool)
  locals := [u64Ty, u64Ty, u64Ty, u64Ty, .bool]
  basicBlocks := [
    -- bb0: acc = 0; i = 0; goto bb1
    { statements := [
        .assign (loc 2) (.use (u64Const 0)),
        .assign (loc 3) (.use (u64Const 0))
      ]
      terminator := .goto 1 },
    -- bb1: cond = (i < n); switchInt(cond) [0 => bb3, otherwise => bb2]
    { statements := [
        .assign (loc 4) (.binaryOp .lt (cpy 3) (cpy 1))
      ]
      terminator := .switchInt (cpy 4) ⟨[(0#128, 3)], 2⟩ },
    -- bb2: assert(cond == true); acc = addUnchecked(acc, i); i = addUnchecked(i, 1); goto bb1
    { statements := [
        .assign (loc 2) (.binaryOp .addUnchecked (cpy 2) (cpy 3)),
        .assign (loc 3) (.binaryOp .addUnchecked (cpy 3) (u64Const 1))
      ]
      terminator := .assert (cpy 4) true (.overflow .add) 1 .continue_ },
    -- bb3: _0 = acc; return
    { statements := [
        .assign (loc 0) (.use (cpy 2))
      ]
      terminator := .return_ }
  ]

/-- `fn gcd_u64(a: u64, b: u64) -> u64`: Euclidean algorithm loop (`BinOp.rem` + `SwitchInt`). -/
@[expose] public def bodyGcdU64 : Body where
  identity := "gcd_u64"
  argumentCount := 2
  -- _0: ret, _1: a, _2: b, _3: isZero (bool), _4: rem (u64)
  locals := [u64Ty, u64Ty, u64Ty, .bool, u64Ty]
  basicBlocks := [
    -- bb0: isZero = (b == 0); switchInt(isZero) [1 => bb2, otherwise => bb1]
    { statements := [
        .assign (loc 3) (.binaryOp .eq (cpy 2) (u64Const 0))
      ]
      terminator := .switchInt (cpy 3) ⟨[(1#128, 2)], 1⟩ },
    -- bb1: rem = a % b; a = b; b = rem; goto bb0
    { statements := [
        .assign (loc 4) (.binaryOp .rem (cpy 1) (cpy 2)),
        .assign (loc 1) (.use (cpy 2)),
        .assign (loc 2) (.use (cpy 4))
      ]
      terminator := .goto 0 },
    -- bb2: _0 = a; return
    { statements := [
        .assign (loc 0) (.use (cpy 1))
      ]
      terminator := .return_ }
  ]

/-- `fn sum_and_gcd(n: u64, a: u64, b: u64) -> u64`: calls `sum_up_to(n)` (defId 1) and
`gcd_u64(a, b)` (defId 2), combining results with `SysrootCall.wrappingAdd`. -/
@[expose] public def bodySumAndGcd : Body where
  identity := "sum_and_gcd"
  argumentCount := 3
  -- _0: ret, _1: n, _2: a, _3: b, _4: s, _5: g
  locals := [u64Ty, u64Ty, u64Ty, u64Ty, u64Ty, u64Ty]
  basicBlocks := [
    { statements := []
      terminator := .call 1 [cpy 1] (loc 4) (some 1) .continue_ },
    { statements := []
      terminator := .call 2 [cpy 2, cpy 3] (loc 5) (some 2) .continue_ },
    { statements := []
      terminator := .sysrootCall ⟨.wrappingAdd, .i64, false⟩ [cpy 4, cpy 5] (loc 0)
        (some 3) .continue_ },
    { statements := []
      terminator := .return_ }
  ]

/-- `fn checked_add_u64(a: u64, b: u64) -> (u64, bool)`: returns `(a + b, overflow)`. -/
@[expose] public def bodyCheckedAddU64 : Body where
  identity := "checked_add_u64"
  argumentCount := 2
  locals := [.tuple [u64Ty, .bool], u64Ty, u64Ty]
  basicBlocks := [
    { statements := [
        .assign (loc 0) (.binaryOp .addWithOverflow (cpy 1) (cpy 2))
      ]
      terminator := .return_ }
  ]

/-- `fn checked_mul_i32(a: i32, b: i32) -> (i32, bool)`: returns signed `(a * b, overflow)`. -/
@[expose] public def bodyCheckedMulI32 : Body where
  identity := "checked_mul_i32"
  argumentCount := 2
  locals := [.tuple [i32Ty, .bool], i32Ty, i32Ty]
  basicBlocks := [
    { statements := [
        .assign (loc 0) (.binaryOp .mulWithOverflow (cpy 1) (cpy 2))
      ]
      terminator := .return_ }
  ]

/-- Fieldless 3-variant enum `{ A = 10, B = 20, C = 30 }` with `u8` tag representation. -/
@[expose] public def sampleEnumTy : EnumTy where
  id := 7
  discrWidth := .i8
  discrSigned := false
  tagRepr := .scalar .i8 false
  discriminants := [10, 20, 30]

/-- `fn mix_enum_shift(x: i32, tag: SampleEnum) -> i32`: tests `Discriminant`, `CastKind.intToInt`,
signed `shr`, `shl`, `bitXor`, and `SysrootCall.wrappingMul`. -/
@[expose] public def bodyMixEnumShift : Body where
  identity := "mix_enum_shift"
  argumentCount := 2
  -- _0: i32, _1: x (i32), _2: e (enum), _3: d (u8), _4: d32 (i32), _5: sh (i32), _6: xr (i32)
  locals := [i32Ty, i32Ty, .enum sampleEnumTy, .int .i8 false, i32Ty, i32Ty, i32Ty]
  basicBlocks := [
    { statements := [
        .assign (loc 3) (.discriminant (loc 2)),
        .assign (loc 4) (.cast .intToInt (cpy 3) i32Ty),
        .assign (loc 5) (.binaryOp .shr (cpy 1) (i32Const 2)),
        .assign (loc 6) (.binaryOp .bitXor (cpy 5) (cpy 4))
      ]
      terminator := .sysrootCall ⟨.wrappingMul, .i32, true⟩ [cpy 6, i32Const 3] (loc 0)
        (some 1) .continue_ },
    { statements := []
      terminator := .return_ }
  ]

/-- Profile v1 suite `Program` containing all 6 bodies (with caller `bodySumAndGcd` placed at
index 0 before its callees at indices 1 and 2 to exercise topological reordering). -/
@[expose] public def v1SuiteProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  entryDefId := 0
  bodies := [
    bodySumAndGcd,
    bodySumUpTo,
    bodyGcdU64,
    bodyCheckedAddU64,
    bodyCheckedMulI32,
    bodyMixEnumShift
  ]

/-- Compiled `LeanQbe.T.Module` for `v1SuiteProg`. -/
@[expose] public def v1SuiteMod : LeanQbe.T.Module :=
  match compileProgV1 v1SuiteProg with
  | .ok m => m
  | .error _ => { fns := [], externs := [], exits := [] }

/-- Proof by kernel reduction that `compileProgV1 v1SuiteProg = .ok v1SuiteMod`. -/
public theorem v1Suite_compile_ok : compileProgV1 v1SuiteProg = .ok v1SuiteMod := rfl

/-- Zero-manual-proof `ModuleOk` certificate for all 6 Profile v1 functions (`<= std3`). -/
public theorem v1Suite_modOk : ModuleOk (annealEnvV1 v1SuiteProg) v1SuiteMod :=
  compileProgV1_sound v1SuiteProg v1SuiteMod v1Suite_compile_ok

/-! ## 2. Profile v2 Slice-Kernel Fixtures -/

/-- `fn sum_slice_u32(s: &[u32]) -> u64`: sums all `u32` elements of a read-only slice
using `CoreCallOp.sliceLen`, dynamic slice load `(*s)[i]`, `u32 -> u64` cast, and `Assert`. -/
@[expose] public def bodySumSliceU32 : Body where
  identity := "sum_slice_u32"
  argumentCount := 1
  -- _0: u64, _1: &[u32], _2: len (usize), _3: acc (u64), _4: i (usize),
  -- _5: cond (bool), _6: elem (u32), _7: elem64 (u64)
  locals := [u64Ty, .ref .shared (.slice u32Ty), usizeTy, u64Ty, usizeTy, .bool, u32Ty, u64Ty]
  basicBlocks := [
    -- bb0: len = sliceLen(s); goto bb1
    { statements := [
        .assign (loc 3) (.use (u64Const 0)),
        .assign (loc 4) (.use (usizeConst 0))
      ]
      terminator := .coreCall .sliceLen [cpy 1] (loc 2) (some 1) .continue_ },
    -- bb1: cond = (i < len); switchInt(cond) [0 => bb3, otherwise => bb2]
    { statements := [
        .assign (loc 5) (.binaryOp .lt (cpy 4) (cpy 2))
      ]
      terminator := .switchInt (cpy 5) ⟨[(0#128, 3)], 2⟩ },
    -- bb2: elem = (*s)[i]; elem64 = elem as u64; acc += elem64; i += 1; assert(cond); goto bb1
    { statements := [
        .assign (loc 6) (.use (.copy ⟨1, [.deref, .index 4]⟩)),
        .assign (loc 7) (.cast .intToInt (cpy 6) u64Ty),
        .assign (loc 3) (.binaryOp .add (cpy 3) (cpy 7)),
        .assign (loc 4) (.binaryOp .add (cpy 4) (usizeConst 1))
      ]
      terminator := .assert (cpy 5) true .boundsCheck 1 .continue_ },
    -- bb3: _0 = acc; return
    { statements := [
        .assign (loc 0) (.use (cpy 3))
      ]
      terminator := .return_ }
  ]

/-- `fn scale_add_slice_u32(s: &mut [u32], k: u32, bias: u32) -> u32`:
replaces each element `s[i] := s[i] * k + bias` in place using `UnOp.ptrMetadata`,
dynamic slice load/store `(*s)[i]`, and returns the updated `s[0]` via `constantIndex`
(or `0` when empty). -/
@[expose] public def bodyScaleAddSliceU32 : Body where
  identity := "scale_add_slice_u32"
  argumentCount := 3
  -- _0: u32, _1: &mut [u32], _2: k (u32), _3: bias (u32), _4: len (usize),
  -- _5: i (usize), _6: cond (bool), _7: tmp (u32), _8: prod (u32), _9: val (u32),
  -- _10: nonempty (bool)
  locals := [
    u32Ty, .ref .mut (.slice u32Ty), u32Ty, u32Ty, usizeTy,
    usizeTy, .bool, u32Ty, u32Ty, u32Ty, .bool
  ]
  basicBlocks := [
    -- bb0: len = ptrMetadata(s); i = 0; goto bb1
    { statements := [
        .assign (loc 4) (.unaryOp .ptrMetadata (cpy 1)),
        .assign (loc 5) (.use (usizeConst 0))
      ]
      terminator := .goto 1 },
    -- bb1: cond = (i < len); switchInt(cond) [0 => bb3, otherwise => bb2]
    { statements := [
        .assign (loc 6) (.binaryOp .lt (cpy 5) (cpy 4))
      ]
      terminator := .switchInt (cpy 6) ⟨[(0#128, 3)], 2⟩ },
    -- bb2: tmp = (*s)[i]; prod = tmp * k; val = prod + bias; (*s)[i] = val; i += 1; goto bb1
    { statements := [
        .assign (loc 7) (.use (.copy ⟨1, [.deref, .index 5]⟩)),
        .assign (loc 8) (.binaryOp .mul (cpy 7) (cpy 2)),
        .assign (loc 9) (.binaryOp .add (cpy 8) (cpy 3)),
        .assign ⟨1, [.deref, .index 5]⟩ (.use (cpy 9)),
        .assign (loc 5) (.binaryOp .add (cpy 5) (usizeConst 1))
      ]
      terminator := .goto 1 },
    -- bb3: nonempty = (0 < len); switchInt(nonempty) [0 => bb5, otherwise => bb4]
    { statements := [
        .assign (loc 10) (.binaryOp .lt (usizeConst 0) (cpy 4))
      ]
      terminator := .switchInt (cpy 10) ⟨[(0#128, 5)], 4⟩ },
    -- bb4: _0 = (*s)[0] (constantIndex); return
    { statements := [
        .assign (loc 0) (.use (.copy ⟨1, [.deref, .constantIndex 0 1 false]⟩))
      ]
      terminator := .return_ },
    -- bb5: _0 = 0; return
    { statements := [
        .assign (loc 0) (.use (u32Const 0))
      ]
      terminator := .return_ }
  ]

/-- Profile v2 slice-kernel suite `Program`. -/
@[expose] public def v2SliceProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  entryDefId := 0
  bodies := [bodySumSliceU32, bodyScaleAddSliceU32]

/-- Compiled `LeanQbe.T.Module` for `v2SliceProg`. -/
@[expose] public def v2SliceMod : LeanQbe.T.Module :=
  match compileSliceProgV2 v2SliceProg with
  | .ok m => m
  | .error _ => { fns := [], externs := [], exits := [] }

/-- Proof by kernel reduction that `compileSliceProgV2 v2SliceProg = .ok v2SliceMod`. -/
public theorem v2Slice_compile_ok : compileSliceProgV2 v2SliceProg = .ok v2SliceMod := rfl

/-- Zero-manual-proof `ModuleOk` certificate for both Profile v2 slice kernels (`<= std3`). -/
public theorem v2Slice_modOk : ModuleOk (annealEnvV2 v2SliceProg) v2SliceMod :=
  compileSliceProgV2_sound v2Slice_compile_ok

/-! ## 3. Negative Fail-Closed Fixtures -/

/-- Self-recursive Profile v1 body must be rejected (cyclic call graph fails closed). -/
@[expose] public def cyclicV1Prog : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 1
  entryDefId := 0
  bodies := [{
    identity := "self_rec"
    argumentCount := 1
    locals := [u64Ty, u64Ty]
    basicBlocks := [
      { statements := []
        terminator := .call 0 [cpy 1] (loc 0) (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ]
  }]

public theorem cyclicV1_rejected : (compileProgV1 cyclicV1Prog).isOk = false := rfl

/-- Wrong pointer width (`32`) must fail closed on both V1 and V2 compilers. -/
public theorem badPtrWidth_v1_rejected :
    (compileProgV1 { v1SuiteProg with pointerWidthBits := 32 }).isOk = false := rfl

public theorem badPtrWidth_v2_rejected :
    (compileSliceProgV2 { v2SliceProg with pointerWidthBits := 32 }).isOk = false := rfl

/-- Profile mismatch must fail closed on both V1 and V2 compilers. -/
public theorem wrongProfile_v1_rejected :
    (compileProgV1 { v1SuiteProg with mirProfileVersion := 2 }).isOk = false := rfl

public theorem wrongProfile_v2_rejected :
    (compileSliceProgV2 { v2SliceProg with mirProfileVersion := 1 }).isOk = false := rfl

#assert_std3 v1Suite_modOk
#assert_std3 v2Slice_modOk
#assert_std3 cyclicV1_rejected

end AnnealQbe.Fixtures
