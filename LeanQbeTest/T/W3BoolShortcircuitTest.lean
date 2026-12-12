/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

import LeanQbe.T.OptFlatBranchShortcircuit
import LeanQbe.T.OptFlatBranchShortcircuitLemmas
import LeanQbe.T.OptFlatBranch
import LeanQbe.T.OptFlatBranchLemmas
import LeanQbe.T.CondThreadOpt
import LeanQbe.T.CondThreadOptLemmas2
import LeanQbe.T.MainFlat
import LeanQbe.T.MainFlatLemmas
import LeanQbe.T.Driver
import LeanQbe.T.Amd64.Isa
import LeanQbe.T.Examples.LratBytesProg
import LeanQbe.T.Notation
meta import LeanQbe.T.OptFlatBranchShortcircuit
meta import LeanQbe.T.MainFlat
meta import LeanQbe.T.Driver
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Examples.LratBytesProg
meta import LeanQbe.T.Notation

/-!
# Unit, Lowering, & Axiom Tests for `W3-CMP-BOOL-SHORTCIRCUIT` (`W3BoolShortcircuitTest`)

Verifies `OptFlatBranch.boolShortcircuitFlat` and its integration into `condThreadPassFlat` /
`Func.condThreadPass`:
1. Short-circuiting of `jnz (or c1 c2) T F` and `jnz (and c1 c2) T F` (small arms inlined,
   non-trivial arms shared via 0-param `.group` join block with `c1`/`c2` sunk directly adjacent
   to their `.jnz`s), reverse operand ordering (`or c2 c1`), and nested 3-way `or` chains.
2. `isWsByte` (`b == 32 || (b - 9) <u 5`) + base-interfering `add p, 1` (`skipWsComments`-style)
   def sinking, plus preservation when the boolean `or` value remains live in a branch arm.
3. Dual-target (`LegalTarget.x64` & `LegalTarget.aarch64`) `midStageFlat` + `Amd64.x64Isa`
   lowering checks confirming:
   - `0` `.or .bool` / `.and .bool` predicates after `midStageFlat` on both `LegalTarget.x64`
     and `LegalTarget.aarch64`,
   - `0` `setcc` instructions on x86-64 for `isWsByte`, `and` predicates, `skipWsComments`-style
     loops, and LRAT `lb_parse_dimacs_body`.
4. `#guard_msgs in #print axioms` (`<= std3`) on every soundness and equivalence theorem.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.W3BoolShortcircuitTest

open LeanQbe.T
open LeanQbe.T.OptFlatBranch
open LeanQbe.T.Driver

/-! ## 1. `TFlat` Structural Counters & Direct `boolShortcircuitFlat` Tests -/

mutual
private def countBoolOrAndT : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ (ts := [.bool]) ⟨.or .bool, _⟩ k => 1 + countBoolOrAndT k
  | _, .let_ (ts := [.bool]) ⟨.and .bool, _⟩ k => 1 + countBoolOrAndT k
  | _, .let_ _ k | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _ => countBoolOrAndT k
  | _, .jnz _ t e => countBoolOrAndT t + countBoolOrAndT e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group bs k => countBoolOrAndB bs + countBoolOrAndT k
  | _, .roAddr _ k | _, .fnAddr _ k | _, .callTable _ _ _ _ k | _, .callInd _ _ _ k =>
      countBoolOrAndT k
  | _, .stackalloc _ _ _ body k => countBoolOrAndT body + countBoolOrAndT k

private def countBoolOrAndB : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, _, .nil => 0
  | _, _, .cons b bs => countBoolOrAndT b + countBoolOrAndB bs
end

mutual
private def countJnzT : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _ => countJnzT k
  | _, .jnz _ t e => 1 + countJnzT t + countJnzT e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group bs k => countJnzB bs + countJnzT k
  | _, .roAddr _ k | _, .fnAddr _ k | _, .callTable _ _ _ _ k | _, .callInd _ _ _ k => countJnzT k
  | _, .stackalloc _ _ _ body k => countJnzT body + countJnzT k

private def countJnzB : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, _, .nil => 0
  | _, _, .cons b bs => countJnzT b + countJnzB bs
end

mutual
private def countGroupsT : {rs : List Ty} → TFlat rs → Nat
  | _, .let_ _ k | _, .load _ _ k | _, .store _ _ k | _, .call _ _ _ k _ => countGroupsT k
  | _, .jnz _ t e => countGroupsT t + countGroupsT e
  | _, .jump _ _ | _, .ret _ | _, .exit _ _ | _, .hlt => 0
  | _, .group bs k => 1 + countGroupsB bs + countGroupsT k
  | _, .roAddr _ k | _, .fnAddr _ k | _, .callTable _ _ _ _ k | _, .callInd _ _ _ k =>
      countGroupsT k
  | _, .stackalloc _ _ _ body k => countGroupsT body + countGroupsT k

private def countGroupsB : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Nat
  | _, _, .nil => 0
  | _, _, .cons b bs => countGroupsT b + countGroupsB bs
end

/-- `jnz (or c1 c2) (ret 1) (ret 0)` with `isWsByte`-style `sub` between `c1` and `c2`. -/
private def wsOrFn : Fn :=
  tqbe $ws_or(%b:l) -> l {
    %sp =b ceql %b, 32
    %t =l sub %b, 9
    %ctl =b cultl %t, 5
    %ws =b or %sp, %ctl
    jnz %ws, { ret 1 }, { ret 0 }
  }

/-- `jnz (and c1 c2) (ret 1) (ret 0)` bounds check. -/
private def boundsAndFn : Fn :=
  tqbe $bounds_and(%x:l, %lo:l, %hi:l) -> l {
    %c1 =b cugel %x, %lo
    %c2 =b cultl %x, %hi
    %ok =b and %c1, %c2
    jnz %ok, { ret 1 }, { ret 0 }
  }

/-- Reverse-order `or c2 c1` (later-defined variable on LHS). -/
private def revOrFn : Fn :=
  tqbe $rev_or(%a:l, %b:l) -> l {
    %c1 =b ceql %a, 0
    %c2 =b ceql %b, 0
    %o =b or %c2, %c1
    jnz %o, { ret 7 }, { ret 9 }
  }

/-- Nested 3-way `or` chain (`(a == 1) || (a == 2) || (a == 3)`). -/
private def threeWayOrFn : Fn :=
  tqbe $three_way_or(%a:l) -> l {
    %c1 =b ceql %a, 1
    %c2 =b ceql %a, 2
    %o1 =b or %c1, %c2
    %c3 =b ceql %a, 3
    %o2 =b or %o1, %c3
    jnz %o2, { ret 1 }, { ret 0 }
  }

/-- Non-trivial `T` arm (`3` ops) shared via 0-param `.group` join block (no duplication!). -/
private def bigArmOrFn : Fn :=
  tqbe $big_arm_or(%x:l, %y:l) -> l {
    %c1 =b ceql %x, 10
    %c2 =b ceql %y, 20
    %o =b or %c1, %c2
    jnz %o, {
      %a =l add %x, %y
      %b =l mul %a, 3
      %r =l xor %b, 42
      ret %r
    }, { ret 0 }
  }

/-- Live `or` value used in branch arm (`ofBool %o`): must NOT drop `%o`. -/
private def liveOrFn : Fn :=
  tqbe $live_or(%x:l, %y:l) -> l {
    %c1 =b ceql %x, 1
    %c2 =b ceql %y, 2
    %o =b or %c1, %c2
    jnz %o, {
      %r =l ofBool %o
      ret %r
    }, { ret 0 }
  }

/-- `skipWsComments`-style loop with hoisted `%p1 = add %p, 1` interfering with `%p`. -/
private def skipWsLoopFn : Fn :=
  tqbe $skip_ws_loop(%cur:l, %cend:l) -> l {
    @done(%res:l) { ret %res }
    {
      @swc(%p:l) {
        %eof =b ceql %p, %cend
        jnz %eof, @done(%p), {
          %b8 =i8 load %p
          %b =l zext %b8
          %p1 =l add %p, 1
          %sp =b ceql %b, 32
          %t =l sub %b, 9
          %ctl =b cultl %t, 5
          %ws =b or %sp, %ctl
          jnz %ws, @swc(%p1), {
            %isc =b ceql %b, 99
            jnz %isc, @swc(%p1), @done(%p)
          }
        }
      }
      jmp @swc(%cur)
    }
  }

private def scBody (f : Fn) : TFlat f.rs :=
  boolShortcircuitFlat (reifyFunc f.body)

#guard
  let tf := scBody wsOrFn
  tf.wfCheck (pushTypes wsOrFn.as []) [] && countBoolOrAndT tf == 0 && countJnzT tf == 2

#guard
  let tf := scBody boundsAndFn
  tf.wfCheck (pushTypes boundsAndFn.as []) [] && countBoolOrAndT tf == 0 && countJnzT tf == 2

#guard
  let tf := scBody revOrFn
  tf.wfCheck (pushTypes revOrFn.as []) [] && countBoolOrAndT tf == 0 && countJnzT tf == 2

#guard
  let tf := scBody threeWayOrFn
  tf.wfCheck (pushTypes threeWayOrFn.as []) [] && countBoolOrAndT tf == 0 && countJnzT tf == 3

#guard
  let tf := scBody bigArmOrFn
  tf.wfCheck (pushTypes bigArmOrFn.as []) [] &&
    countBoolOrAndT tf == 0 && countJnzT tf == 2 && countGroupsT tf == 1

#guard
  let tf := scBody liveOrFn
  tf.wfCheck (pushTypes liveOrFn.as []) [] && countBoolOrAndT tf == 1 && countJnzT tf == 1

#guard
  let tf := scBody skipWsLoopFn
  tf.wfCheck (pushTypes skipWsLoopFn.as []) [] && countBoolOrAndT tf == 0

/-! ## 2. Dual-Target `midStageFlat` & `x86-64` Lowering Verification -/

private def countX64Setcc (ds : List Amd64.x64Isa.Directive) : Nat :=
  ds.foldl (fun acc d =>
    match d with
    | .instr (.regular _ _ (.setcc ..)) => acc + 1
    | _ => acc) 0

private def x64Compile (f : Fn) : Except String (List Amd64.x64Isa.Directive) :=
  compileFnFlat Amd64.x64Isa Amd64.x64LegalTarget f

/-- Branching `isWsByte` (`store` prevents `earlyOpt.ifOpt` diamond-to-`ofBool` collapse). -/
private def wsStoreFn : Fn :=
  tqbe $ws_store(%p:l, %b:l) -> l {
    %sp =b ceql %b, 32
    %t =l sub %b, 9
    %ctl =b cultl %t, 5
    %ws =b or %sp, %ctl
    jnz %ws, {
      store %b, %p
      ret 1
    }, { ret 0 }
  }

/-- Branching `and` bounds check with store side effect. -/
private def boundsStoreFn : Fn :=
  tqbe $bounds_store(%p:l, %x:l, %lo:l, %hi:l) -> l {
    %c1 =b cugel %x, %lo
    %c2 =b cultl %x, %hi
    %ok =b and %c1, %c2
    jnz %ok, {
      store %x, %p
      ret 1
    }, { ret 0 }
  }

/-- Branching 2-compare `or` (`(a == 1) || (b == 2)`). -/
private def ccmpOrFn : Fn :=
  tqbe $ccmp_or(%p:l, %a:l, %b:l) -> l {
    @hit() {
      store %a, %p
      ret 1
    }
    {
      %c1 =b ceql %a, 1
      %c2 =b ceql %b, 2
      %o =b or %c1, %c2
      jnz %o, @hit(), { ret 0 }
    }
  }

private def lbParseDimacsBodyFn : Fn :=
  ⟨"lb_parse_dimacs_body", [i64, i64], [i64], Examples.LratBytes.lbParseDimacsBody⟩

#guard
  let fns : List Fn := [wsStoreFn, boundsStoreFn, skipWsLoopFn, ccmpOrFn]
  fns.all fun f =>
    let ff := toFlatFn f
    let mx := midStageFlat LegalTarget.x64 (earlyOptFlat ff)
    let ma := midStageFlat LegalTarget.aarch64 (earlyOptFlat ff)
    mx.wfCheck && ma.wfCheck &&
      countBoolOrAndT mx.body == 0 && countBoolOrAndT ma.body == 0

#guard
  match x64Compile wsStoreFn, x64Compile boundsStoreFn,
        x64Compile skipWsLoopFn, x64Compile ccmpOrFn with
  | .ok d1, .ok d2, .ok d3, .ok d4 =>
    countX64Setcc d1 == 0 && countX64Setcc d2 == 0 &&
    countX64Setcc d3 == 0 && countX64Setcc d4 == 0
  | _, _, _, _ => false

-- Real `LratBytes` `lb_parse_dimacs_body`: `0` bool-`or`/`and` after `midStageFlat` on both
-- `LegalTarget.x64` and `LegalTarget.aarch64`, and `0` `setcc` on x86-64.
#guard
  let ff := toFlatFn lbParseDimacsBodyFn
  let mx := midStageFlat LegalTarget.x64 (earlyOptFlat ff)
  let ma := midStageFlat LegalTarget.aarch64 (earlyOptFlat ff)
  match x64Compile lbParseDimacsBodyFn with
  | .ok dx =>
    countBoolOrAndT mx.body == 0 && countBoolOrAndT ma.body == 0 && countX64Setcc dx == 0
  | _ => false

/-! ## 3. Kernel Axiom Audit (`<= std3`) -/

/--
info: 'LeanQbe.T.OptFlatBranch.boolShortcircuitFlat_wfCheck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.OptFlatBranch.boolShortcircuitFlat_wfCheck

/--
info: 'LeanQbe.T.OptFlatBranch.boolShortcircuitFlat_callsOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.OptFlatBranch.boolShortcircuitFlat_callsOk

/--
info: 'LeanQbe.T.OptFlatBranch.boolShortcircuitFlat_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.OptFlatBranch.boolShortcircuitFlat_spec

/--
info: 'LeanQbe.T.Func.boolShortcircuit_wf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Func.boolShortcircuit_wf

/--
info: 'LeanQbe.T.Func.boolShortcircuit_callsOk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Func.boolShortcircuit_callsOk

/--
info: 'LeanQbe.T.Func.boolShortcircuit_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Func.boolShortcircuit_spec

/--
info: 'LeanQbe.T.OptFlatBranch.condThreadPassFlat_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.OptFlatBranch.condThreadPassFlat_eq

end LeanQbeTest.T.W3BoolShortcircuitTest
