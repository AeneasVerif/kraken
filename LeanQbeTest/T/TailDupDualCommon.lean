/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.TailDupLemmas
public import LeanQbe.T.Spill
public import LeanQbe.T.Main
public import LeanQbeTest.T.KissatSrcCorpusCommon
public import LeanQbeTest.T.RegaTestKit
meta import LeanQbe.T.TailDup
meta import LeanQbe.T.Spill
meta import LeanQbe.T.Main
meta import LeanQbeTest.T.KissatSrcCorpusCommon
meta import LeanQbeTest.T.RegaTestKit

/-!
# Shared Arch-Free `TailDup` Fixtures & `Isa` Lowering Harness (`TailDupDualCommon`)

Architecture-neutral (`0` Amd64/Arm64/Kraken imports) `ar_mcmp(...) == 0` compare-join fixture,
`Kissat.Src` sample set, and generic `Isa` `Rega.lowerFn` + `checkAndBoundMid` helpers shared by
`TailDupX64Test` and `TailDupArm64Test`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.TailDupDualCommon

open LeanQbe.T
open LeanQbeTest.T.RegaTestKit
open LeanQbeTest.T.KissatSrcCorpusCommon

/-- Loop-backed `ar_mcmp(...) == 0` compare-join fixture for `TailDup` codegen checks. -/
@[expose] def tdMcmpCnegFn (name : Sym) : Fn :=
  ⟨name, [i64, i64, i32, i64], [i64],
    fun _ _ (pa, pb, len, acc, ()) =>
      .group (sig := [[i32]])
        (fun _ =>
          .cons (fun (r, ()) =>
            .let_ (op2 (.eq i32) (.var r) (.imm 0)) fun (isZ, ()) =>
            .jnz (.var isZ)
              (.let_ (op2 (.add i64) (.var acc) (.imm 11)) fun (t1, ()) =>
               .let_ (op2 (.mul i64) (.var t1) (.imm 3)) fun (t2, ()) =>
               .let_ (op2 (.xor i64) (.var t2) (.imm 5)) fun (t3, ()) =>
               .let_ (op2 (.add i64) (.var t3) (.imm 7)) fun (t4, ()) =>
               .ret (.var t4, ()))
              (.ret (.var acc, ()))) .nil)
        (fun (J, ()) =>
          .load i32 (.var pa) fun la =>
          .load i32 (.var pb) fun lb =>
          .let_ (op2 (.ne i32) (.var la) (.var lb)) fun (ne0, ()) =>
          .jnz (.var ne0)
            (.let_ (op2 (.ult i32) (.var la) (.var lb)) fun (lt0, ()) =>
             .let_ (op3 (.select i32) (.var lt0) (.imm (-1#32)) (.imm 1#32)) fun (s0, ()) =>
             .jump J (.var s0, ()))
            (loop1 (ts := [i32])
              (fun lp (i, ()) =>
                .let_ (op2 (.ule i32) (.var i) (.var len)) fun (ok, ()) =>
                .jnz (.var ok)
                  (.let_ (op1 (.zext 32 64) (.var i)) fun (i64v, ()) =>
                   .let_ (op2 (.shl i64) (.var i64v) (.imm 2)) fun (off, ()) =>
                   .let_ (op2 (.add i64) (.var pa) (.var off)) fun (pa_i, ()) =>
                   .let_ (op2 (.add i64) (.var pb) (.var off)) fun (pb_i, ()) =>
                   .load i32 (.var pa_i) fun ai =>
                   .load i32 (.var pb_i) fun bi =>
                   .let_ (op2 (.ne i32) (.var ai) (.var bi)) fun (nei, ()) =>
                   .jnz (.var nei)
                     (.let_ (op2 (.ult i32) (.var ai) (.var bi)) fun (lti, ()) =>
                      .let_ (op3 (.select i32) (.var lti) (.imm (-1#32)) (.imm 1#32))
                        fun (si, ()) =>
                      .jump J (.var si, ()))
                     (.let_ (op2 (.add i32) (.var i) (.imm 1)) fun (i', ()) =>
                      .jump lp (.var i', ())))
                  (.jump J (.imm 0#32, ())))
              (fun lp => .jump lp (.imm 1#32, ()))))⟩

meta def chkLegIsa (isa : Isa) (lt : LegalTarget) (raBytes : Nat)
    (targetChk : List Fn → Bool) (f : Fn) : Bool :=
  let lf := f.legal lt
  let h := Spill.hints isa lf
  match Rega.lowerFn isa h lf.ext lf, checkAndBoundMid isa raBytes [] 0 [] h lf with
  | .ok c, some b => b ≤ 2048 && targetChk [f] && !c.isEmpty
  | _, _ => false

meta def codeOfLegIsa (isa : Isa) (f : Fn) : List isa.Directive :=
  match Rega.lowerFn isa (Spill.hints isa f) f.ext f with
  | .ok c => c
  | .error _ => []

meta def fidSampleNames : List String :=
  ["kissat_skip_ws1", "kissat_reset_analyzed", "kissat_bubble_down"]

meta def fidSampleFns : List Fn :=
  srcCorpusFns.filter fun f => fidSampleNames.contains f.name

meta def lowersIsa (isa : Isa) (f : Fn) : Bool :=
  (Rega.lowerFn isa (Spill.hints isa f) f.ext f).isOk

meta def brCountIsa (isa : Isa) (isBr : isa.Directive → Bool) (f : Fn) : Nat :=
  match Rega.lowerFn isa (Spill.hints isa f) f.ext f with
  | .ok ds => countDirs isBr ds
  | .error _ => 0

meta def checkFidSampleIsa (isa : Isa) (lt : LegalTarget) (isBr : isa.Directive → Bool) : Bool :=
  fidSampleFns.all fun f =>
    let mf := f.mid lt
    let td := Fn.tailDup mf
    let td1 := Fn.tailDup mf { maxLatchInstrs := 1 }
    lowersIsa isa td && lowersIsa isa td1 && brCountIsa isa isBr td1 ≤ brCountIsa isa isBr mf

meta def printFidSampleIsa (archTag brLabel : String) (isa : Isa) (lt : LegalTarget)
    (isBr : isa.Directive → Bool) : IO Unit := do
  for f in fidSampleFns do
    let mf := f.mid lt
    let td := Fn.tailDup mf
    let c0 := brCountIsa isa isBr mf
    let c1 := brCountIsa isa isBr td
    IO.println s!"[{archTag}] {f.name}: {brLabel} {c0}->{c1}"

end LeanQbeTest.T.TailDupDualCommon
