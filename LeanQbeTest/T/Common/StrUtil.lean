module

/-!
# Lightweight Pure-`Init` String & Subprocess Test Helpers (`Common.StrUtil`)

Zero-`LeanQbe`-dependency string inspection (`strContains`, `countSub`, `errContains`,
`countLinesContaining`) and checked subprocess execution (`runCmdIO`) shared across backend,
frontend, and differential test suites without pulling `LeanQbe.T.PrintCpp`.
-/

set_option autoImplicit false

public section

namespace LeanQbeTest.T.Common.StrUtil

/-- True iff `needle` occurs as a substring of `hay`. -/
@[expose] def strContains (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- Count non-overlapping occurrences of non-empty `needle` in `hay`. -/
@[expose] def countSub (hay needle : String) : Nat :=
  if needle.isEmpty then 0 else (hay.splitOn needle).length - 1

/-- True iff `res` is `.error e` whose formatted message contains `needle`. -/
@[expose] def errContains {ε α : Type} [ToString ε] (res : Except ε α) (needle : String) : Bool :=
  match res with
  | .ok _ => false
  | .error e => strContains (toString e) needle

/-- True iff `res` is an `.error`. -/
@[expose] def isErr {ε α : Type} : Except ε α → Bool
  | .ok _ => false
  | .error _ => true

/-- Throw `IO.userError` unless `got == exp`. -/
def assertEqIO {α : Type} [BEq α] [Repr α] (got exp : α) (msg : String) : IO Unit := do
  if got != exp then
    throw (IO.userError s!"{msg}: got {repr got}, expected {repr exp}")

/-- Count newline-separated lines of `s` that contain `sub`. -/
@[expose] def countLinesContaining (s sub : String) : Nat :=
  (s.splitOn "\n").foldl (fun acc ln => if strContains ln sub then acc + 1 else acc) 0

/-- Count newline-separated lines of `s` whose trimmed ASCII text equals `target`. -/
@[expose] def countLinesEq (s target : String) : Nat :=
  (s.splitOn "\n").foldl (fun acc ln => if ln.trimAscii.toString == target then acc + 1 else acc) 0

/-- Execute `cmd args`, returning `stdout` on exit code `0` or throwing an `IO.userError`. -/
def runCmdIO (cmd : String) (args : Array String) (label : String := cmd) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"{label} failed ({out.exitCode}):\n{out.stderr}\n{out.stdout}"
  return out.stdout

end LeanQbeTest.T.Common.StrUtil
