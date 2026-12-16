/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Notation
public import LeanQbe.T.Module
public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Examples.Native.LratBytes
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free 3-`ByteArray` Writable-Arena PHOAS Test Module (`ThreeBufMix`)

Minimal, `<= std3`, arch-free (`0` `Amd64`/`Arm64`, `0` `@[extern]`, `0` custom axioms)
multi-function PHOAS `LeanQbe.T.Module` exercising the canonical 3-`ByteArray` Mode-V ABI
`three_buf_mix(b0_ptr, b0_len, b1_ptr, b1_len, b2_ptr, b2_len) -> i64` where all 3 buffers are
mutated in place inside the writable arena.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Native.ThreeBufMix

open LeanQbe.T

/-- Helper computing `min(a, b)` in PHOAS QBE-IR (exercises inter-function calls in JIT). -/
@[expose] def minU64Fn : Fn := tqbe $min_u64(%a:l, %b:l) -> l {
  %lt =b cultl %a, %b
  jnz %lt, { ret %a }, { ret %b }
}

/-- Canonical 3-`ByteArray` writable-arena PHOAS QBE-IR function:
for `i ∈ [0, min(b0_len, b1_len, b2_len))`:
  `b0'[i] = b0[i] ^ 0x5A`,
  `b1'[i] = b1[i] + b0'[i] (mod 256)`,
  `b2'[i] = (b0'[i] ^ b1'[i]) + i (mod 256)`,
and returns `acc = Σ_i (b0'[i] + 3 * b1'[i] + 7 * b2'[i])` in `rax`. -/
@[expose] def threeBufMixFn : Fn :=
  tqbe $three_buf_mix(%p0:l, %n0:l, %p1:l, %n1:l, %p2:l, %n2:l) -> l {
    %m01:l = call $min_u64(%n0, %n1)
    %lim:l = call $min_u64(%m01, %n2)
    loop @lp(%i:l = 0, %acc:l = 0) {
      %done:b = cugel %i, %lim
      jnz %done, { ret %acc }, {
        %a0:l = add %p0, %i
        %a1:l = add %p1, %i
        %a2:l = add %p2, %i
        %v0:i8 = load %a0
        %v1:i8 = load %a1
        %x0:i8 = xor %v0, 90
        store %x0, %a0
        %x1:i8 = add %v1, %x0
        store %x1, %a1
        %t2:i8 = xor %x0, %x1
        %ib:i8 = trunc %i
        %x2:i8 = add %t2, %ib
        store %x2, %a2
        %u0:l = zext %x0
        %u1:l = zext %x1
        %u2:l = zext %x2
        %u1_3:l = mul %u1, 3
        %u2_7:l = mul %u2, 7
        %s0:l = add %u0, %u1_3
        %s1:l = add %s0, %u2_7
        %acc1:l = add %acc, %s1
        %i1:l = add %i, 1
        continue @lp(%i1, %acc1)
      }
    }
  }

/-- Callees-first `<= std3` PHOAS module for live 3-`ByteArray` silicon testing. -/
@[expose] def threeBufMod : Module :=
  ⟨[minU64Fn, threeBufMixFn], [], [], []⟩

#assert_std3 threeBufMod

/-- Negative fixture with an external function declaration (must fail closed in JIT). -/
@[expose] def externRejectMod : Module :=
  ⟨[minU64Fn], [⟨"host_ext", [i64], [i64]⟩], [], []⟩

/-- Pure Lean reference oracle matching `three_buf_mix` byte-for-byte. -/
def threeBufMixRef (b0 b1 b2 : ByteArray) : UInt64 × ByteArray × ByteArray × ByteArray := Id.run do
  let lim := min b0.size (min b1.size b2.size)
  let mut o0 := b0
  let mut o1 := b1
  let mut o2 := b2
  let mut acc : UInt64 := 0
  for i in [:lim] do
    let v0 := b0[i]!
    let v1 := b1[i]!
    let x0 : UInt8 := v0 ^^^ 0x5A
    let x1 : UInt8 := v1 + x0
    let x2 : UInt8 := (x0 ^^^ x1) + i.toUInt8
    o0 := o0.set! i x0
    o1 := o1.set! i x1
    o2 := o2.set! i x2
    acc := acc + x0.toUInt64 + 3 * x1.toUInt64 + 7 * x2.toUInt64
  pure (acc, o0, o1, o2)

/-- Real `<= std3` `Qbe3WpSingleton` witness for `lrat_check_bytes` with a 64 MiB
`zeroByteArray` scratch buffer (zero `sorry`, zero axioms). -/
theorem lratQbe3WpSingleton64M :
    LeanQbe.T.Native.Qbe3WpSingleton
      LeanQbe.T.Examples.LratBytes.lratBytesModule "lrat_check_bytes"
      (LeanQbe.T.Native.SizedBytes.mk 19
        5936190566935643506623957880416748114196766832).toByteArray
      (LeanQbe.T.Native.decodeByteArray 281492190135905)
      (LeanQbe.T.Native.zeroByteArray 67108864) :=
  LeanQbe.T.Native.qbe3WpSingleton_of_in2Scr1
    (P := LeanQbe.T.Examples.Native.LratBytes.lratProc 67108864)
    (w := 67108864) (outsSpec := #[])
    rfl (by decide) rfl
    (LeanQbe.T.Native.SizedBytes.mk 19
      5936190566935643506623957880416748114196766832).toByteArray
    (LeanQbe.T.Native.decodeByteArray 281492190135905)
    (by
      dsimp only [LeanQbe.T.Examples.Native.LratBytes.lratProc,
        LeanQbe.T.Examples.Native.LratBytes.lratDom, LeanQbe.T.Native.nativeArenaDom,
        LeanQbe.T.Native.NativeAbi.guardDom, LeanQbe.T.Examples.Native.LratBytes.lratAbi,
        LeanQbe.T.Native.NativeAbi.ofArgs]
      simp only [List.map_cons, List.map_nil, LeanQbe.T.Native.SizedBytes.toByteArray_data_toList,
        LeanQbe.T.Native.SizedBytes.toList_length, LeanQbe.T.Native.decodeByteArray_data_toList,
        LeanQbe.T.Native.decodeBytes_length]
      decide)
    (by
      simp only [LeanQbe.T.Native.sizedBytes_toByteArray_size,
        LeanQbe.T.Native.decodeByteArray_size]
      decide)

#assert_std3 lratQbe3WpSingleton64M

end LeanQbe.T.Examples.Native.ThreeBufMix

end
