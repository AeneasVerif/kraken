module

import LeanQbe.T.ZeroPeel
import LeanQbe.T.ZeroPeelLemmas
import LeanQbe.T.MainFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertFlat
import LeanQbe.T.MainCertInline
import LeanQbe.T.Arm64.Targ
import LeanQbe.T.Arm64.TargLemmas
import Kraken.AArch64.Print
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Examples.Kissat.Src.Sweep
import LeanQbe.T.FlatLemmas
import LeanQbe.T.PassFlatKit
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainCertSegElab
meta import Lean
import LeanQbe.T.MainHints
import LeanQbeTest.T.Common.StrUtil
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.MainCertInline
meta import LeanQbe.T.Arm64.Isa
meta import Kraken.AArch64.Print
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Examples.Kissat.Src.Internal
meta import LeanQbe.T.Examples.Kissat.Src.Walk
meta import LeanQbe.T.Examples.Kissat.Src.Sweep
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.StrUtil

/-!
# AAPCS64 Arm64 `ZeroPeel` Widening / Unrolling Parity & Execution (`ZeroPeelWidenArm64Test`)

Arm64 companion to `ZeroPeelWidenTest` (zero X64 / Amd64 imports):
1. Arch-isolation audit verifying zero `Kraken.X64` / `LeanQbe.T.Amd64` imports.
2. Arm64 wide-store (`str xzr` / `str x...`) and 4x unrolled (`add w..., #4`) codegen `#guard`
   checks across `u32Zero8`, `u32MultiFill2`, `k6Loop1Shape`, `kissat_zero_tables_part1`,
   `kissat_zero_tables_part2`, `kissat_rephase`, and `kissat_sweep_randomize_phases`.
3. Certified `armTarget` parity (`compile_linked_chunks! (flat := false)` vs `(flat := true)`
   `code = rfl`, `bounds = rfl`), Arm64 `compileFlatFn = compileFn`, and `#print axioms`.
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.ZeroPeelWidenArm64Test

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for m in env.allImportedModuleNames do
    if (`Kraken.X64).isPrefixOf m || (`LeanQbe.T.Amd64).isPrefixOf m then
      throwError s!"unexpected X64 import `{m}` in ZeroPeelWidenArm64Test"

open LeanQbeTest.T.Common.StrUtil (strContains countLinesContaining)

def countWideStores (asm : String) : Nat :=
  countLinesContaining asm "str x" + 2 * countLinesContaining asm "stp x"

def countZeroWideStores (asm : String) : Nat :=
  countLinesContaining asm "str xzr," + 2 * countLinesContaining asm "stp xzr, xzr,"


def compileArm64Asm (name : String) (as rs : List Ty) (body : Func as rs) :
    Except String String := do
  let tf := reifyFunc body
  let h := Fn.computeHints armIsa armLegalTarget ⟨name, as, rs, body⟩
  let ds ← compileFlatFn armIsa armLegalTarget h ⟨name, as, rs, tf⟩
  pure (Kraken.AArch64.print ds)

def u32Zero8 : Func [i64, i32] [i64] := fun _ _ (ptr, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.add i64) (.var ptr) (.var i64v)) fun (addr, ()) =>
         .store (t := .bits 8) (.imm 0#8) (.var addr)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var ptr, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

def u32MultiFill2 : Func [i64, i64, i32] [i64] := fun _ _ (p0, p1, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var p0) (.var off)) fun (a0, ()) =>
         .store (t := i32) (.imm 0#32) (.var a0)
           (.let_ (op2 (.add i64) (.var p1) (.var off)) fun (a1, ()) =>
            .store (t := i32) (.imm 0xffffffff#32) (.var a1)
              (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
               .jump loop (.var i', ()))))
        (.ret (.var p0, ())))
    (fun loop => .jump loop (.imm 0#32, ()))

def k6Loop1Shape : Func [i64, i64, i64, i64, i64, i64, i32] [i32] :=
  fun _ _ (a0, a1, a2, a3, a4, a5, n, ()) =>
    loop1 (ts := [i32])
      (fun loop (i, ()) =>
        .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
           .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var a0) (.var off)) fun (p0, ()) =>
           .store (t := i32) (.imm 0#32) (.var p0)
             (.let_ (op2 (.add i64) (.var a1) (.var off)) fun (p1, ()) =>
              .store (t := i32) (.imm 0xffffffff#32) (.var p1)
                (.let_ (op2 (.add i64) (.var a2) (.var off)) fun (p2, ()) =>
                 .store (t := i32) (.imm 0#32) (.var p2)
                   (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i1, ()) =>
                    .let_ (op2 (.add i64) (.var a3) (.var off)) fun (p3, ()) =>
                    .store (t := i32) (.var i1) (.var p3)
                      (.let_ (op2 (.sub i32) (.var i) (.imm 1#32)) fun (im1, ()) =>
                       .let_ (op2 (.add i64) (.var a4) (.var off)) fun (p4, ()) =>
                       .store (t := i32) (.var im1) (.var p4)
                         (.let_ (op2 (.add i64) (.var a5) (.var off)) fun (p5, ()) =>
                          .store (t := i32) (.var i) (.var p5)
                            (.jump loop (.var i1, ()))))))))
          (.ret (.var n, ())))
      (fun loop => .jump loop (.imm 0#32, ()))

#guard match compileArm64Asm "kissat_zero_tables_part1" [i64] []
    Examples.Kissat.Src.Internal.kissat_zero_tables_part1_body,
    compileArm64Asm "kissat_zero_tables_part2" [i64] []
    Examples.Kissat.Src.Internal.kissat_zero_tables_part2_body with
  | .ok optAsm1, .ok optAsm2 =>
    countLinesContaining optAsm1 "stp xzr, xzr," >= 8 &&
    countZeroWideStores optAsm1 + countZeroWideStores optAsm2 >= 19 &&
    countWideStores optAsm1 + countWideStores optAsm2 >= 21
  | _, _ => false

#guard match compileArm64Asm "u32_multi_fill2" [i64, i64, i32] [i64] u32MultiFill2 with
  | .ok optAsm =>
    countLinesContaining optAsm "stp xzr, xzr," == 2 &&
    countLinesContaining optAsm "stp x" == 4 &&
    countWideStores optAsm >= 8
  | .error _ => false

#guard match compileArm64Asm "kissat_rephase" [i64] []
    Examples.Kissat.Src.Walk.kissat_rephase_body with
  | .ok optAsm =>
    countZeroWideStores optAsm >= 2 &&
    countLinesContaining optAsm "stp x" >= 8 &&
    countWideStores optAsm >= 22
  | .error _ => false

#guard match compileArm64Asm "kissat_sweep_randomize_phases" [i64, i32] []
    Examples.Kissat.Src.Sweep.kissat_sweep_randomize_phases_body with
  | .ok optAsm => strContains optAsm "#4\n" || strContains optAsm "#2\n"
  | .error _ => false

def fnU32Zero8 : Fn := ⟨"u32_zero8", [i64, i32], [i64], u32Zero8⟩
def fnU32MultiFill2 : Fn := ⟨"u32_multi_fill2", [i64, i64, i32], [i64], u32MultiFill2⟩

def widenArm64SrcMod : Module where
  fns := [fnU32Zero8, fnU32MultiFill2]

inline_mod! widenArm64Mod widenArm64SrcMod {} (compile := false)

theorem widenArm64SrcMod_acyclic : widenArm64SrcMod.checkAcyclic = true := by t_kernel_rfl

theorem widenArm64SrcMod_wf : ∀ f ∈ widenArm64SrcMod.fns, f.Wf := by
  intro f hf
  simp only [widenArm64SrcMod, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> t_wf_reify

linked_seg_cert! widenArm64Leg
  armTarget armLayout armLegalTarget armLabelClean
  (widenArm64SrcMod.optInlinePolicy {}) (hints := live) (chunkSize := 2)

linked_seg_cert! widenArm64Flat
  armTarget armLayout armLegalTarget armLabelClean widenArm64Mod (hints := live) (chunkSize := 2)

theorem arm64_widen_code_eq : widenArm64Leg.code = widenArm64Flat.code := rfl
theorem arm64_widen_bounds_eq : widenArm64Leg.bounds = widenArm64Flat.bounds := rfl

noncomputable def widenArm64FlatCast :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      (widenArm64SrcMod.optInlinePolicy {}) [] [] 0 2048 :=
  widenArm64Flat.castModule widenArm64Mod.eq

theorem arm64_fill2_eq (h : armTarget.toIsa.Hints) :
    compileFlatFn armTarget.toIsa armLegalTarget h
        ⟨fnU32MultiFill2.name, fnU32MultiFill2.as, fnU32MultiFill2.rs,
          reifyFunc fnU32MultiFill2.body⟩ =
      compileFn armTarget.toIsa armLegalTarget h fnU32MultiFill2 :=
  compileFlatFn_eq_compileFn _ _ _ _ (PassFlatKit.reifyFunc_wfCheck (by t_wf_reify))

/-! ## PR #2 Regressions: Small-Fill `8× stp xzr, xzr`, `u32` Limit Hoist & Scatter Guard -/

private def padSwitch {V : Ty → Type} {L : List Ty → Type}
    (sel : V i64) : Nat → Expr V L [i64] → Expr V L [i64]
  | 0, mainE => mainE
  | n + 1, mainE =>
    .let_ (op2 (.eq i64) (.var sel) (.imm (BitVec.ofNat 64 (n + 100)))) fun (c, ()) =>
    .jnz (.var c) (.ret (.imm (BitVec.ofNat 64 (n + 1)), ())) (padSwitch sel n mainE)

/-- `ar_dzero` shape (`u32 i = 0 ..< 16`, `d[i] = 0#64`) inside a `> 36`-branch function
(`effConfig` suppresses `constUnrollSingle`, while `widenFillExt.trySmallConstFill` straight-line
unrolls it into `16 × i64` stores -> `8 × stp xzr, xzr,` on Arm64). -/
def paddedArDzero16 : Func [i64, i64] [i64] := fun _ _ (d, sel, ()) =>
  padSwitch sel 38
    (loop1 (ts := [i32])
      (fun loop (i, ()) =>
        .let_ (op2 (.ult i32) (.var i) (.imm 16#32)) fun (c, ()) =>
        .jnz (.var c)
          (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
           .let_ (op2 (.shl i64) (.var i64v) (.imm 3#64)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var d) (.var off)) fun (addr, ()) =>
           .store (t := i64) (.imm 0#64) (.var addr)
             (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
              .jump loop (.var i', ())))
          (.ret (.var d, ())))
      (fun loop => .jump loop (.imm 0#32, ())))

#guard (ZeroPeel.effConfig {} (reifyFunc paddedArDzero16)).constUnrollMaxTrip == 0
#guard ZeroPeel.zpLoops (reifyFunc (Func.zeroPeel paddedArDzero16)) == 0
#guard match compileArm64Asm "padded_ar_dzero16" [i64, i64] [i64] paddedArDzero16 with
  | .ok optAsm =>
    countLinesContaining optAsm "stp xzr, xzr," == 8 &&
    !strContains optAsm "uxtw #3"
  | .error _ => false

-- `u32` `limit = bound - stepK` hoist on Arm64: `u32_zero8` hoists `sub w..., w1, #64`
-- outside the wide loop (`countLinesContaining optAsm "sub " == 2` for `rem` and `limit`,
-- zero `sub` inside the inner wide loop `.Lu32_zero8.6`), with bottom-tested scalar tail.
#guard match compileArm64Asm "u32_zero8" [i64, i32] [i64] u32Zero8 with
  | .ok optAsm =>
    countLinesContaining optAsm "stp xzr, xzr," == 4 &&
    countLinesContaining optAsm "sub " == 2 &&
    strContains optAsm "#64\n" &&
    countLinesContaining optAsm "b.hi .Lu32_zero8.3" == 2
  | .error _ => false

/-- Indirect scatter-store loop (`n2l[l2n[i]] = 0xffffffff#32`, `cec_clear_local` shape): guarded
by `hasIndirectStore` on Arm64 (stays `<= 2` scalar stores instead of `5` from `4×` unroll). -/
def scatterClearRange : Func [i64, i64, i32, i32] [i64] := fun _ _ (n2l, l2n, lo, nv, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var nv)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (offI, ()) =>
         .let_ (op2 (.add i64) (.var l2n) (.var offI)) fun (pL2n, ()) =>
         .load i32 (.var pL2n) fun nd =>
         .let_ (op1 (.zext 32 64) (.var nd)) fun (nd64, ()) =>
         .let_ (op2 (.shl i64) (.var nd64) (.imm 2#64)) fun (offNd, ()) =>
         .let_ (op2 (.add i64) (.var n2l) (.var offNd)) fun (pN2l, ()) =>
         .store (t := i32) (.imm 0xffffffff#32) (.var pN2l)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var n2l, ())))
    (fun loop => .jump loop (.var lo, ()))

/-- Direct-store load+xor loop (`dst[i] = src[i] ^ 0x5a5a5a5a#32`): still `4×` unrolled (`≥ 5`
`str w` stores) on Arm64. -/
def directXorRange : Func [i64, i64, i32, i32] [i64] := fun _ _ (dst, src, lo, n, ()) =>
  loop1 (ts := [i32])
    (fun loop (i, ()) =>
      .let_ (op2 (.ult i32) (.var i) (.var n)) fun (c, ()) =>
      .jnz (.var c)
        (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
         .let_ (op2 (.shl i64) (.var i64v) (.imm 2#64)) fun (off, ()) =>
         .let_ (op2 (.add i64) (.var src) (.var off)) fun (ps, ()) =>
         .load i32 (.var ps) fun sv =>
         .let_ (op2 (.xor i32) (.var sv) (.imm 0x5a5a5a5a#32)) fun (xv, ()) =>
         .let_ (op2 (.add i64) (.var dst) (.var off)) fun (pd, ()) =>
         .store (t := i32) (.var xv) (.var pd)
           (.let_ (op2 (.add i32) (.var i) (.imm 1#32)) fun (i', ()) =>
            .jump loop (.var i', ())))
        (.ret (.var dst, ())))
    (fun loop => .jump loop (.var lo, ()))

#guard match compileArm64Asm "scatter_clear_range" [i64, i64, i32, i32] [i64]
    scatterClearRange with
  | .ok optAsm => countLinesContaining optAsm "str w" + countLinesContaining optAsm "stur w" <= 2
  | .error _ => false

#guard match compileArm64Asm "direct_xor_range" [i64, i64, i32, i32] [i64] directXorRange with
  | .ok optAsm => countLinesContaining optAsm "str w" + countLinesContaining optAsm "stur w" >= 5
  | .error _ => false

#assert_std3 arm64_widen_code_eq
#assert_std3 arm64_widen_bounds_eq
#assert_std3 arm64_fill2_eq
#assert_std3 widenArm64Leg
#assert_std3 widenArm64Flat
#assert_std3 widenArm64FlatCast

end LeanQbeTest.T.ZeroPeelWidenArm64Test
