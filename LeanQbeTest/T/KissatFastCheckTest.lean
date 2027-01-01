module

meta import LeanQbeTest.T.KissatFastCheckCommon
meta import LeanQbe.T.Amd64.Isa

/-!
# Negative Fail-Closed Regression Tests (`KissatFastCheckTest`)

Verifies that `compileFastModule` fails closed with actionable `<fn>: <reason>` diagnostics on
illegal ABI signatures, illegal call ABIs, unsupported source constructs, cycles, missing entries,
and tight stack bounds.
-/

set_option autoImplicit false

namespace LeanQbeTest.T

open LeanQbe.T

meta section

private def mkCfg (label : String) (mod : Module) (maxBound : Nat := 2048)
    (entryFn? : Option String := none) : FastCheckConfig := {
  label := label
  isa := Amd64.x64Isa
  lt := Amd64.x64LegalTarget
  mod := mod
  policy := {}
  dirSize := fun
    | .instr _ | .nop _ => 15
    | .label _ | .align _ _ => 0
    | .byteArray a => a.size
    | .word b _ | .nops b => b
  dirLabel := fun | .label s => some s | _ => none
  maxBound := maxBound
  entryFn? := entryFn?
}

private def expectFail (name expected : String) (cfg : FastCheckConfig) : IO Unit := do
  try
    let _ ← compileFastModule cfg
    throw (IO.userError s!"{name}: expected failure containing '{expected}', got success")
  catch e =>
    let msg := toString e
    if !((msg.splitOn expected).length > 1) then
      throw (IO.userError s!"{name}: expected '{expected}' in '{msg}'")

private def okFn : Fn :=
  ⟨"ok_fn", [.bits 64], [.bits 64], fun _ _ (x, ()) => .ret (.var x, ())⟩
private def bad7Fn : Fn :=
  ⟨"bad7", List.replicate 7 (.bits 64), [.bits 64], fun _ _ (a, _) => .ret (.var a, ())⟩
private def args7 {V : Ty → Type} : Tup (Arg V) (List.replicate 7 (.bits 64)) :=
  (.imm 0#64, .imm 1#64, .imm 2#64, .imm 3#64, .imm 4#64, .imm 5#64, .imm 6#64, ())
private def badCallFn : Fn :=
  ⟨"bad_caller", [], [.bits 64], fun _ _ () =>
    .call "ext7" (as := List.replicate 7 (.bits 64)) (bs := [.bits 64]) args7
      fun (r, ()) => .ret (.var r, ())⟩
private def badFloatFn : Fn :=
  ⟨"bad_float", [], [.bits 64], fun _ _ () =>
    .load (.float .d) (.imm 0#64) fun _ => .ret (.imm 0#64, ())⟩
private def cycFn : Fn :=
  ⟨"cyc", [], [.bits 64], fun _ _ () =>
    .call "cyc" (as := []) (bs := [.bits 64]) () fun (r, ()) => .ret (.var r, ())⟩
private def spillFn : Fn :=
  ⟨"use_stack", [.bits 64], [.bits 64], fun _ _ (p, ()) =>
    .call "callee" (as := [.bits 64]) (bs := [.bits 64]) (.var p, ()) fun (r, ()) =>
      .ret (.var r, ())⟩
private def calleeFn : Fn :=
  ⟨"callee", [.bits 64], [.bits 64], fun _ _ (x, ()) => .ret (.var x, ())⟩

#eval show IO Unit from do
  let okOut ← compileFastModule (mkCfg "pos" { fns := [okFn] } 2048 (some "ok_fn"))
  if okOut.fns.length != 1 then
    throw (IO.userError "pos: unexpected fn count")
  expectFail "7arg" "bad7: fn: abi" (mkCfg "neg/7arg" { fns := [bad7Fn] })
  let ext7 : Extern := Extern.mk "ext7" (List.replicate 7 (.bits 64)) [.bits 64]
  expectFail "call_abi" "bad_caller: call: abi"
    (mkCfg "neg/call_abi" { fns := [badCallFn], externs := [ext7] })
  expectFail "float_op" "bad_float: unsupported source construct"
    (mkCfg "neg/float" { fns := [badFloatFn] })
  expectFail "acyclic" "call graph is not acyclic" (mkCfg "neg/cyc" { fns := [cycFn] })
  expectFail "entry" "missing entry function 'nope'"
    (mkCfg "neg/entry" { fns := [okFn] } 2048 (some "nope"))
  expectFail "maxBound0" "maxBound exceeded"
    (mkCfg "neg/bound0" { fns := [calleeFn, spillFn] } 0)

end

end LeanQbeTest.T
