module

import LeanQbe.T.OptLemmas
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.MainLinkReuseCalls
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Driver
import LeanQbe.T.Arm64.Isa
import LeanQbe.T.Arm64.PrintAlign
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Opt
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Flat
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.PrintAlign

/-!
# P1-RET: Constant-Return Trampoline Merging Tests (`MergeRetsConstTest`)

Verifies `Func.mergeRets` and `TFlat.mergeRets` constant-return trampoline deduplication:
1. Repeated all-immediate returns (`>= 2` sites) share one zero-arg trampoline block jumping to
   `exit_blk`, while single-use constants and variable returns still jump directly to `exit_blk`.
2. Multi-result constant tuples (`[i64, i32]`) merge identically; void functions (`rs = []`)
   are unaffected.
3. `mergeRetsFlat` agrees with `toTFlat ∘ Func.mergeRets` (`#guard` + `mergeRetsFlat_eq`).
4. Well-formedness (`Func.mergeRets_wf`), WP refinement (`Func.mergeRets_spec`), and end-to-end
   AArch64 codegen (`Driver.compileFns armIsa`) confirming shared `movz x0, #0` / `movz x0, #1`
   trampolines across 3 `return 0` and 2 `return 1` guard sites.
5. Standard-axiom audit (`#print axioms`, `<= std3`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.MergeRetsConstTest

open LeanQbe.T

/-! ## 1. Multi-guard early-return function with repeated & unique constants -/

/-- Three guards returning `0#64`, two guards returning `1#64`, one returning `2#64`,
and a fallthrough returning `x`. -/
def multiGuardRet : Func [i64, i64, i64, i64] [i64] := fun _ _ (a, b, c, x, ()) =>
  .let_ (op2 (.cmp .eq i64) (.var a) (.imm 0)) fun (c1, ()) =>
  .jnz (.var c1) (.ret (.imm 0, ()))
    (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 0)) fun (c2, ()) =>
     .jnz (.var c2) (.ret (.imm 0, ()))
       (.let_ (op2 (.cmp .eq i64) (.var c) (.imm 0)) fun (c3, ()) =>
        .jnz (.var c3) (.ret (.imm 0, ()))
          (.let_ (op2 (.cmp .eq i64) (.var a) (.imm 1)) fun (c4, ()) =>
           .jnz (.var c4) (.ret (.imm 1, ()))
             (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 1)) fun (c5, ()) =>
              .jnz (.var c5) (.ret (.imm 1, ()))
                (.let_ (op2 (.cmp .eq i64) (.var c) (.imm 2)) fun (c6, ()) =>
                 .jnz (.var c6) (.ret (.imm 2, ()))
                   (.ret (.var x, ())))))))

theorem multiGuardRet_wf : multiGuardRet.Wf := by t_wf_reify

theorem multiGuardRet_merge_wf : (Func.mergeRets multiGuardRet).Wf :=
  Func.mergeRets_wf multiGuardRet_wf

theorem multiGuardRet_merge_spec (Γ : Env) (a b c x : BitVec 64) (m : Mem 64) :
    Func.spec Γ (Func.mergeRets multiGuardRet) (a, b, c, x, ()) m
      (fun (r, ()) m' =>
        r = (if a == 0 then 0#64
             else if b == 0 then 0#64
             else if c == 0 then 0#64
             else if a == 1 then 1#64
             else if b == 1 then 1#64
             else if c == 2 then 2#64
             else x) ∧ m' = m)
      (fun _ _ _ _ => False) := by
  apply Func.mergeRets_spec multiGuardRet_wf
  dsimp only [Func.spec, Func.wp, multiGuardRet, wp, Op.wp, OpCode.wp, op2, vals, Arg.val,
    lift2, liftCmp, CmpOp.evalBits, Closed]
  simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

-- Flat `mergeRetsFlat` agrees with `toTFlat ∘ Func.mergeRets` on `multiGuardRet`.
theorem multiGuardRet_mergeFlat_eq :
    (reifyFunc multiGuardRet).mergeRets = reifyFunc (Func.mergeRets multiGuardRet) := by
  have hwf : (reifyFunc multiGuardRet).wfCheck [i64, i64, i64, i64] [] = true := by rfl
  have hden :
      denoteFunc (as := [i64, i64, i64, i64]) (reifyFunc multiGuardRet) = multiGuardRet := by
    t_kernel_rfl
  simpa [mergeRetsFlat, hden] using
    mergeRetsFlat_eq (as := [i64, i64, i64, i64]) (reifyFunc multiGuardRet) hwf

-- Only `0#64` (3 sites) and `1#64` (2 sites) get trampoline blocks; `2#64` (1 site) does not.
theorem multiGuardRet_merge_sig :
    (match (toTFlat (multiGuardRet K KL (Tup.levels [i64, i64, i64, i64] 0)) 4 0).mergeRets with
     | .group (sig := sig) _ _ => sig
     | _ => []) = [[i64], [], []] := by
  rfl

/-! ## 2. Multi-result tuple constant returns (`[i64, i32]`) & void function -/

/-- Multi-result function returning `(0#64, 0#32)` at two guard sites. -/
def pairConstRet : Func [i64, i64, i32] [i64, i32] := fun _ _ (a, b, w, ()) =>
  .let_ (op2 (.cmp .eq i64) (.var a) (.imm 0)) fun (c1, ()) =>
  .jnz (.var c1) (.ret (.imm 0, .imm 0, ()))
    (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 0)) fun (c2, ()) =>
     .jnz (.var c2) (.ret (.imm 0, .imm 0, ()))
       (.ret (.var a, .var w, ())))

theorem pairConstRet_wf : pairConstRet.Wf := by t_wf_reify

theorem pairConstRet_merge_wf : (Func.mergeRets pairConstRet).Wf :=
  Func.mergeRets_wf pairConstRet_wf

theorem pairConstRet_merge_sig :
    (match (toTFlat (pairConstRet K KL (Tup.levels [i64, i64, i32] 0)) 3 0).mergeRets with
     | .group (sig := sig) _ _ => sig
     | _ => []) = [[i64, i32], []] := by
  rfl

/-- Void function (`rs = []`): no constant trampolines added. -/
def voidMultiRet : Func [i64, i64] [] := fun _ _ (a, p, ()) =>
  .let_ (op2 (.cmp .eq i64) (.var a) (.imm 0)) fun (c1, ()) =>
  .jnz (.var c1) (.ret ())
    (.store (.var a) (.var p) (.ret ()))

theorem voidMultiRet_merge_sig :
    (match (toTFlat (voidMultiRet K KL (Tup.levels [i64, i64] 0)) 2 0).mergeRets with
     | .group (sig := sig) _ _ => sig
     | _ => []) = [[]] := by
  rfl

/-! ## 3. End-to-End AArch64 Codegen: Shared Trampoline Block -/

meta def armMultiGuardFn : Fn :=
  ⟨"armMultiGuard", [i64, i64, i64, i64, i64], [i64], fun _ _ (p, a, b, c, x, ()) =>
    .let_ (op2 (.cmp .eq i64) (.var a) (.imm 0)) fun (c1, ()) =>
    .jnz (.var c1) (.ret (.imm 0, ()))
      (.store (.var a) (.var p)
        (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 0)) fun (c2, ()) =>
         .jnz (.var c2) (.ret (.imm 0, ()))
           (.store (.var b) (.var p)
             (.let_ (op2 (.cmp .eq i64) (.var c) (.imm 0)) fun (c3, ()) =>
              .jnz (.var c3) (.ret (.imm 0, ()))
                (.store (.var c) (.var p)
                  (.let_ (op2 (.cmp .eq i64) (.var a) (.imm 1)) fun (c4, ()) =>
                   .jnz (.var c4) (.ret (.imm 1, ()))
                     (.store (.var x) (.var p)
                       (.let_ (op2 (.cmp .eq i64) (.var b) (.imm 1)) fun (c5, ()) =>
                        .jnz (.var c5) (.ret (.imm 1, ()))
                          (.store (.var c) (.var p) (.ret (.var x, ())))))))))))⟩

meta def countSubstrLines (s sub : String) : Nat :=
  (s.splitOn "\n").foldl (fun acc ln => if (ln.splitOn sub).length > 1 then acc + 1 else acc) 0

meta def armMultiGuardAsm : String :=
  match Driver.compileFns LeanQbe.T.Arm64.armIsa LeanQbe.T.Arm64.armLegalTarget
      [armMultiGuardFn] with
  | .ok ds => LeanQbe.T.Arm64.toAsmAligned ds
  | .error _ => ""

-- Three `return 0` sites share one `movz ..., #0`; two `return 1` sites share one `movz ..., #1`.
#guard armMultiGuardAsm != ""
#guard countSubstrLines armMultiGuardAsm "#0, lsl #0" == 1
#guard countSubstrLines armMultiGuardAsm "#1, lsl #0" == 1
#guard countSubstrLines armMultiGuardAsm ".LarmMultiGuard.1" >= 4
#guard countSubstrLines armMultiGuardAsm ".LarmMultiGuard.2" >= 3

/-! ## 4. Standard-Axiom Audit -/

#assert_std3 LeanQbe.T.Func.mergeRets_wf
#assert_std3 LeanQbe.T.Func.mergeRets_spec
#assert_std3 LeanQbe.T.TFlat.wfCheck_mergeRets
#assert_std3 LeanQbe.T.mergeRetsFlat_eq
#assert_std3 LeanQbe.T.Func.mergeRets_callsOk

end LeanQbeTest.T.MergeRetsConstTest
