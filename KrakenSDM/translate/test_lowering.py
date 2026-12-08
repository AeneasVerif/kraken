"""Lowering tests: hand-written ISA functions (never text from Intel's spec) are translated, and
Lean evaluates the translations against expected values.

The parser tests in `test_translate.py` check the shape of the syntax tree; these check that the
Lean the translator emits computes what the ISA language means. Each case is an ISA function and
Lean `#guard` checks on it. Needs a built `KrakenSDM.Env` (`lake build KrakenSDM.Env`).

Run from this directory: `python3 -m unittest test_lowering`.
"""

from __future__ import annotations

import subprocess
import unittest
from pathlib import Path

import lean_emit
import sdm_data
from isa_ast import Loc

REPO = Path(__file__).resolve().parents[2]

# (name, ISA source, Lean checks). Monadic results are run from `σ0` by `ev`, which gives
# `some v` for a normal return and `none` for an exception or a spec failure.
CASES = [
    ("T_Repeat", """
function T_Repeat(n : Integer) -> Integer
begin
  var i := 0;
  var s := 0;
  repeat
    s := s + i;
    i := i + 1;
  until i >= n;
  return s;
end""", ["ev (T_Repeat 4) == some 6", "ev (T_Repeat 0) == some 0", "ev (T_Repeat 16) == some 120",
         "ev (T_Repeat 17) == none"]),

    ("T_Slice", """
function T_Slice(x : Bits(16)) -> Bits(8)
begin
  return x[11:4];
end""", ["T_Slice (Isa.bv 16 0xABCD) == Isa.bv 8 0xBC"]),

    ("T_SetSlice", """
function T_SetSlice(x : Bits(16)) -> Bits(16)
begin
  var y := x;
  y[7:4] := 0b1010;
  return y;
end""", ["T_SetSlice (Isa.bv 16 0xFFFF) == Isa.bv 16 0xFFAF",
         "T_SetSlice (Isa.bv 16 0x0000) == Isa.bv 16 0x00A0"]),

    ("T_Append", """
function T_Append(a : Bits(8), b : Bits(8)) -> Bits(16)
begin
  return a ++ b;
end""", ["T_Append (Isa.bv 8 0x12) (Isa.bv 8 0x34) == Isa.bv 16 0x1234"]),

    ("T_Wrap", """
function T_Wrap(implicit n : {0..}, x : Bits(n)) -> Bits(n)
begin
  return x + 1;
end""", ["T_Wrap (Isa.bv 8 0xFF) == Isa.bv 8 0x00", "T_Wrap (Isa.bv 4 0x7) == Isa.bv 4 0x8"]),

    ("T_Signed", """
function T_Signed(x : Bits(8)) -> Integer
begin
  return Signed(x) + Unsigned(x);
end""", ["T_Signed (Isa.bv 8 0xFF) == 254", "T_Signed (Isa.bv 8 0x7F) == 254"]),

    ("T_Extend", """
function T_Extend(x : Bits(8)) -> Bits(16)
begin
  return Sign_Extend(x, 16) ++ Zero_Extend(x, 16);
end""", ["T_Extend (Isa.bv 8 0x80) == Isa.bv 32 0xFF800080"]),

    ("T_Loop", """
function T_Loop(x : Bits(8)) -> Integer
begin
  var count := 0;
  var weight := 1;
  for i := 7 downto 0 do
    if x[i] == 0b1 then
      count := count + weight;
    endif;
    weight := weight * 2;
  endfor;
  return count;
end""", ["T_Loop (Isa.bv 8 0x01) == 128", "T_Loop (Isa.bv 8 0x80) == 1",
         "T_Loop (Isa.bv 8 0x00) == 0"]),

    ("T_Case", """
function T_Case(x : Bits(4)) -> Integer
begin
  case x of
    when 0b0000 => return 0;
    when 0b1xx1 => return 1;
    when 0b0001, 0b0010 => return 2;
    otherwise => return 3;
  endcase;
end""", ["T_Case (Isa.bv 4 0) == 0", "T_Case (Isa.bv 4 9) == 1", "T_Case (Isa.bv 4 15) == 1",
         "T_Case (Isa.bv 4 2) == 2", "T_Case (Isa.bv 4 4) == 3"]),

    ("T_IfExpr", """
function T_IfExpr(a : Integer, b : Integer) -> Integer
begin
  return if a < b then b - a else a - b;
end""", ["T_IfExpr 3 10 == 7", "T_IfExpr 10 3 == 7"]),

    ("T_Div", """
function T_Div(a : Integer, b : Integer) -> Integer
begin
  return a / b * 100 + a % b;
end""", ["ev (T_Div 7 2) == some 301", "ev (T_Div 7 0) == none", "ev (T_Div (-7) 2) == none"]),

    # A record update, and a parameterised type the environment supplies.
    ("T_With", """
function T_With(m : Boolean) -> Boolean
begin
  var u : UFloat(8, 32);
  let c := IEEE754Context(8, 32) with { flush_subnormals => m };
  return c.flush_subnormals and not UFloatIsNaN(u);
end""", ["ev (T_With true) == some true", "ev (T_With false) == some false"]),
]

PRELUDE = """
open KrakenSDM KrakenSDM.Spec

def σ0 : St :=
  { gpr := fun _ => 0, zmm := fun _ => 0, k := fun _ => 0, rflags := 2, rip := 0, cr0 := 0, cr3 := 0, cr4 := 0,
    efer := 0, xcr0 := 0, cpl := 3, cs := default, ds := default, ss := default, es := default,
    fs := default, gs := default, mem := ∅, code := ∅, nextIp := 0, branchTaken := false,
    defaultErrorCode := 0, cpuidLa57 := false, cpuidLam := false, cpuidLass := false, dr7 := 0, cpuidApxF := false, flat4G := false, cpuidSha := false, cpuidAdx := false, cpuidBmi2 := false, cpuidBmi1 := false, cpuidLzcnt := false, mxcsr := 0x1F80 }

def ev {α} (x : M α) : Option α :=
  match (x.run σ0).eval (fun w => 0) with
  | .ok (a, _) => some a
  | .error _ => none
"""


def translate() -> str:
    defs = tuple(sdm_data.Definition(n, "Function", (n,), sdm_data.Code(src.strip(), Loc(f"test:{n}", 1)))
                 for n, src, _ in CASES)
    r = lean_emit.Resolver(lean_emit.Globals(sdm_data.SpecData((), {}, defs)))
    for n, _, _ in CASES:
        r.need(n)
    while r.todo:
        r.add_global(r.todo.pop())
    r.compute_effects()
    # A script, not a module, so that `#guard` can evaluate the definitions.
    out = [lean_emit.HEADER.format(imports="import KrakenSDM.Env").replace("module\n", "", 1)
           .replace("@[expose] public section\n", "", 1)]
    for n, _, _ in CASES:
        out.extend(lean_emit.emit_unit(r, r.units[n], r.effectful[n]))
        out.append("")
    out.append("end KrakenSDM.Spec")
    out.append(PRELUDE)
    for _, _, checks in CASES:
        out.extend(f"#guard {c}" for c in checks)
    return "\n".join(out) + "\n"


class Lowering(unittest.TestCase):
    def test_translations_compute_the_expected_values(self) -> None:
        path = REPO / ".lake" / "test_lowering.lean"
        path.parent.mkdir(exist_ok=True)
        path.write_text(translate())
        p = subprocess.run(["lake", "env", "lean", str(path)], cwd=REPO, capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, msg=f"{path}:\n{p.stdout}{p.stderr}")


if __name__ == "__main__":
    unittest.main()
