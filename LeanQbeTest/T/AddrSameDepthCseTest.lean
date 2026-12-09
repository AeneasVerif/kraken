module

import LeanQbe.T.AddrRangeOptLemmas
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainLinkReuseCalls
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Driver
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.AddrRangeOpt
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign
meta import LeanQbeTest.T.Common.StrUtil

/-!
# M4-ADDR: Same-Depth Address Reassociation Tests (`AddrSameDepthCseTest`)

Verifies `AddrRangeOpt` same-depth address reassociation (`foldDisp = true`, AArch64 only):
1. `(base + d1) + (idx << 2)` and `(base + d2) + (idx << 2)` at `curD = 0`:
   - `foldDisp = false` (x86-64) leaves the expressions unchanged.
   - `foldDisp = true` (AArch64) reassociates both to `(base + (idx << 2)) + d1/d2` so GVN shares
     `base + (idx << 2)` in one GPR with zero `add x16` address-scratch instructions.
2. `base + ((idx + 1) << 2)` and `base + ((idx + 2) << 2)` at `curD = 0`:
   - `foldDisp = true` reassociates both to `(base + (idx << 2)) + 4/8` with zero `add x16`.
3. Chained arena-pointer base `(base + 128) + (n << 2)` used inside a loop does not leak `#128`
   into loop loads (`0` `add x16` inside the loop).
4. `addrRangeOptFlatWith` parity, `Func.addrRangeOptWith_wf`, `Func.addrRangeOptWith_spec`,
   and standard-axiom audit (`<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.AddrSameDepthCseTest

open LeanQbe.T

/-! ## 1. Same-Depth `(base + d1) + (idx << 2)` & `(base + d2) + (idx << 2)` -/

/-- Reads `*(i32*)((base + 708) + (idx << 2)) + *(i32*)((base + 756) + (idx << 2))`. -/
def sameDepthDispFn : Func [i64, i64] [i32] := fun _ _ (base, idx, ()) =>
  .let_ (op2 (.add i64) (.var base) (.imm 708)) fun (b1, ()) =>
  .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (sc1, ()) =>
  .let_ (op2 (.add i64) (.var b1) (.var sc1)) fun (p1, ()) =>
  .load i32 (.var p1) fun v1 =>
  .let_ (op2 (.add i64) (.var base) (.imm 756)) fun (b2, ()) =>
  .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (sc2, ()) =>
  .let_ (op2 (.add i64) (.var b2) (.var sc2)) fun (p2, ()) =>
  .load i32 (.var p2) fun v2 =>
  .let_ (op2 (.add i32) (.var v1) (.var v2)) fun (sum, ()) =>
  .ret (.var sum, ())

theorem sameDepthDispFn_wf : sameDepthDispFn.Wf := by t_wf_reify

theorem sameDepthDispFn_optFalse_wf : (Func.addrRangeOptWith false sameDepthDispFn).Wf :=
  Func.addrRangeOptWith_wf false sameDepthDispFn_wf

theorem sameDepthDispFn_optTrue_wf : (Func.addrRangeOptWith true sameDepthDispFn).Wf :=
  Func.addrRangeOptWith_wf true sameDepthDispFn_wf

/-- Soundness for `foldDisp = true` (AArch64 same-depth reassociation). -/
theorem sameDepthDispFn_optTrue_spec (Γ : Env) (base idx : BitVec 64) (m : Mem 64)
    (v1 v2 : BitVec 32)
    (h1 : loadVal m i32 ((base + 708#64) + (idx <<< 2)) = some v1)
    (h2 : loadVal m i32 ((base + 756#64) + (idx <<< 2)) = some v2) :
    Func.spec Γ (Func.addrRangeOptWith true sameDepthDispFn) (base, idx, ()) m
      (fun (r, ()) m' => r = v1 + v2 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.addrRangeOptWith_spec true sameDepthDispFn_wf
  dsimp only [Func.spec, Func.wp, sameDepthDispFn, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift2, Closed]
  simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  exact ⟨v1, h1, v2, h2, by simp⟩

/-- Count `.let_` bindings along the straight-line prefix of a `TFlat` expression. -/
def flatLetCount {rs : List Ty} : TFlat rs → Nat
  | .let_ _ k => 1 + flatLetCount k
  | .load _ _ k => flatLetCount k
  | .store _ _ k => flatLetCount k
  | _ => 0

-- `foldDisp = false` (x86-64) leaves `sameDepthDispFn` syntactically untouched.
theorem sameDepthDispFn_false_unchanged :
    let tf := toTFlat (sameDepthDispFn K KL (Tup.levels [i64, i64] 0)) 2 0
    addrRangeOptFlatWith false [i64, i64] tf = tf := by
  rfl

-- `foldDisp = true` (AArch64) matches `toTFlat ∘ Func.addrRangeOptWith true` and reassociates.
theorem sameDepthDispFn_true_parity :
    let tf := toTFlat (sameDepthDispFn K KL (Tup.levels [i64, i64] 0)) 2 0
    addrRangeOptFlatWith true [i64, i64] tf =
      toTFlat (Func.addrRangeOptWith true sameDepthDispFn K KL (Tup.levels [i64, i64] 0)) 2 0 := by
  rfl

theorem sameDepthDispFn_true_rewrites :
    let tf := toTFlat (sameDepthDispFn K KL (Tup.levels [i64, i64] 0)) 2 0
    flatLetCount (addrRangeOptFlatWith true [i64, i64] tf) ≠ flatLetCount tf := by
  decide

/-! ## 2. Same-Depth `base + ((idx + k) << 2)` -/

/-- Reads `*(i32*)(base + ((idx + 1) << 2)) + *(i32*)(base + ((idx + 2) << 2))`. -/
def sameDepthIdxOffFn : Func [i64, i64] [i32] := fun _ _ (base, idx, ()) =>
  .let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (i1, ()) =>
  .let_ (op2 (.shl i64) (.var i1) (.imm 2)) fun (sc1, ()) =>
  .let_ (op2 (.add i64) (.var base) (.var sc1)) fun (p1, ()) =>
  .load i32 (.var p1) fun v1 =>
  .let_ (op2 (.add i64) (.var idx) (.imm 2)) fun (i2, ()) =>
  .let_ (op2 (.shl i64) (.var i2) (.imm 2)) fun (sc2, ()) =>
  .let_ (op2 (.add i64) (.var base) (.var sc2)) fun (p2, ()) =>
  .load i32 (.var p2) fun v2 =>
  .let_ (op2 (.add i32) (.var v1) (.var v2)) fun (sum, ()) =>
  .ret (.var sum, ())

theorem sameDepthIdxOffFn_false_unchanged :
    let tf := toTFlat (sameDepthIdxOffFn K KL (Tup.levels [i64, i64] 0)) 2 0
    addrRangeOptFlatWith false [i64, i64] tf = tf := by
  rfl

theorem sameDepthIdxOffFn_true_parity :
    let tf := toTFlat (sameDepthIdxOffFn K KL (Tup.levels [i64, i64] 0)) 2 0
    addrRangeOptFlatWith true [i64, i64] tf =
      toTFlat (Func.addrRangeOptWith true sameDepthIdxOffFn K KL
        (Tup.levels [i64, i64] 0)) 2 0 := by
  rfl

theorem sameDepthIdxOffFn_true_rewrites :
    let tf := toTFlat (sameDepthIdxOffFn K KL (Tup.levels [i64, i64] 0)) 2 0
    flatLetCount (addrRangeOptFlatWith true [i64, i64] tf) ≠ flatLetCount tf := by
  decide

/-! ## 3. End-to-End AArch64 Codegen: Zero `add x16`, Shared Base+Idx GPR -/

meta def armCompile (f : Fn) : String :=
  match Driver.compileFns LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget [f] with
  | .ok ds => LeanQbe.T.Arm64.toAsmAligned ds
  | .error _ => ""

meta def countMatchingLines (s : String) (p : String → Bool) : Nat :=
  (s.splitOn "\n").foldl (fun acc ln => if p ln then acc + 1 else acc) 0

open LeanQbeTest.T.Common.StrUtil (strContains)

meta def isAddX16Line (ln : String) : Bool :=
  ln.startsWith "add x16,"

meta def isAddScaledNonX16Line (ln : String) : Bool :=
  ln.startsWith "add x" && !(ln.startsWith "add x16,") &&
    (strContains ln "lsl #2" || strContains ln "uxtw #2")

meta def armSameDepthDispFn : Fn :=
  ⟨"armSameDepthDisp", [i64, i64], [i32], fun _ _ (base, idx, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 708)) fun (b1, ()) =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (sc1, ()) =>
    .let_ (op2 (.add i64) (.var b1) (.var sc1)) fun (p1, ()) =>
    .load i32 (.var p1) fun v1 =>
    .let_ (op2 (.add i64) (.var base) (.imm 756)) fun (b2, ()) =>
    .let_ (op2 (.shl i64) (.var idx) (.imm 2)) fun (sc2, ()) =>
    .let_ (op2 (.add i64) (.var b2) (.var sc2)) fun (p2, ()) =>
    .load i32 (.var p2) fun v2 =>
    .let_ (op2 (.add i32) (.var v1) (.var v2)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

meta def armSameDepthIdxOffFn : Fn :=
  ⟨"armSameDepthIdxOff", [i64, i64], [i32], fun _ _ (base, idx, ()) =>
    .let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (i1, ()) =>
    .let_ (op2 (.shl i64) (.var i1) (.imm 2)) fun (sc1, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var sc1)) fun (p1, ()) =>
    .load i32 (.var p1) fun v1 =>
    .let_ (op2 (.add i64) (.var idx) (.imm 2)) fun (i2, ()) =>
    .let_ (op2 (.shl i64) (.var i2) (.imm 2)) fun (sc2, ()) =>
    .let_ (op2 (.add i64) (.var base) (.var sc2)) fun (p2, ()) =>
    .load i32 (.var p2) fun v2 =>
    .let_ (op2 (.add i32) (.var v1) (.var v2)) fun (sum, ()) =>
    .ret (.var sum, ())⟩

/-- Chained arena pointer `(base + 128) + (n << 2)` followed by a loop indexing the result.
Verifies `#128` is NOT propagated into the loop loads (`0` `add x16` inside the loop). -/
meta def armChainedArenaLoopFn : Fn :=
  ⟨"armChainedArenaLoop", [i64, i64, i64], [i64], fun _ _ (base, n, m, ()) =>
    .let_ (op2 (.add i64) (.var base) (.imm 128)) fun (b0, ()) =>
    .let_ (op2 (.shl i64) (.var n) (.imm 2)) fun (ns, ()) =>
    .let_ (op2 (.add i64) (.var b0) (.var ns)) fun (a1, ()) =>
    .let_ (op2 (.shl i64) (.var m) (.imm 2)) fun (ms, ()) =>
    .let_ (op2 (.add i64) (.var a1) (.var ms)) fun (a2, ()) =>
    loop1 (ts := [i64, i64])
      (fun lp (iv, acc, ()) =>
        .let_ (op2 (.cmp .eq i64) (.var iv) (.var n)) fun (done, ()) =>
        .jnz (.var done) (.ret (.var acc, ()))
          (.let_ (op2 (.shl i64) (.var iv) (.imm 2)) fun (off, ()) =>
           .let_ (op2 (.add i64) (.var a2) (.var off)) fun (ptr, ()) =>
           .load i32 (.var ptr) fun w =>
           .let_ (op1 (.zext 32 64) (.var w)) fun (w64, ()) =>
           .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
           .let_ (op2 (.add i64) (.var iv) (.imm 1)) fun (iv', ()) =>
           .jump lp (.var iv', .var acc', ())))
      (fun lp => .jump lp (.imm 0, .imm 0, ()))⟩

meta def dispAsm : String := armCompile armSameDepthDispFn
meta def idxOffAsm : String := armCompile armSameDepthIdxOffFn
meta def arenaAsm : String := armCompile armChainedArenaLoopFn

-- Both loads share one `add xR, x0, x1, lsl #2` with 0 `add x16` scratch instructions.
#guard dispAsm != ""
#guard countMatchingLines dispAsm isAddX16Line == 0
#guard countMatchingLines dispAsm isAddScaledNonX16Line == 1
#guard idxOffAsm != ""
#guard countMatchingLines idxOffAsm isAddX16Line == 0
#guard countMatchingLines idxOffAsm isAddScaledNonX16Line == 1
-- Prologue computes `a1 = (base + 128) + (n << 2)` via `add x0, x0, x1, lsl #2; add x0, x0, #128`
-- with 0 `add x16`; `#128` does NOT leak into `a2` or the loop, so the loop uses a single
-- scaled-index `ldr w_, [x_, x_, lsl #2]`.
#guard arenaAsm != ""
#guard countMatchingLines arenaAsm isAddX16Line == 0
#guard countMatchingLines arenaAsm
  (fun ln => strContains ln "ldr w" && strContains ln ", lsl #2]") == 1

/-! ## 4. Standard-Axiom Audit -/

#assert_std3 LeanQbe.T.Func.addrRangeOptWith_wf
#assert_std3 LeanQbe.T.Func.addrRangeOptWith_spec
#assert_std3 LeanQbe.T.AddrRangeOpt.denoteFunc_addrRangeOptFlatWith
#assert_std3 LeanQbe.T.Func.addrRangeOptWith_callsOk

end LeanQbeTest.T.AddrSameDepthCseTest
