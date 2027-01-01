/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BlockLayout

/-!
# SysV x86-64 `mov mem, r; mulx r, lo, hi` Peephole Fold (`Amd64/FoldLoadMulx`)

Pure post-lowering peephole pass folding adjacent `mov{l,q} mem, %r; mulx %r, %lo, %hi` into
`mulx mem, %lo, %hi` whenever `%r ≠ %rdx`, `%r ∈ {%lo, %hi}` (so `%r` is overwritten by `mulx`),
and `mem` is pure (`x64AddrPure`, excluding `%rip`-relative/symbolic displacements). Zero
`*Lemmas*` imports so executable drivers never link verification proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Amd64

open Kraken.X64

/-- Fold an adjacent `(mov{l,q} mem, %r, mulx %r, %lo, %hi)` pair into `mulx mem, %lo, %hi`. -/
def foldLoadMulxStep? : Directive → Directive → Option Directive
  | .instr (.regular .W64 w1 (.mov (.reg (.low r _)) (.regOrMem (.mem a)))),
    .instr (.regular .W64 w2 (.mulx (.low rhi _) (.low rlo _) (.reg (.low rs _)))) =>
    if w1 = w2 ∧ (w2 = .W32 ∨ w2 = .W64) ∧ r = rs ∧ r ≠ .rdx ∧
        (r = rlo ∨ r = rhi) ∧ x64AddrPure a then
      some (.instr (.regular .W64 w2 (.mulx (.low rhi w2) (.low rlo w2) (.mem a))))
    else none
  | _, _ => none

/-- Tail-recursive accumulator worker for `foldLoadMulxDirs`. -/
def foldLoadMulxDirsAux (acc : Array Directive) : List Directive → List Directive
  | [] => acc.toList
  | [d] => (acc.push d).toList
  | d1 :: d2 :: rest =>
    match foldLoadMulxStep? d1 d2 with
    | some dp => foldLoadMulxDirsAux (acc.push dp) rest
    | none => foldLoadMulxDirsAux (acc.push d1) (d2 :: rest)

/-- Fold adjacent dead-register `mov{l,q} mem, %r; mulx %r, %lo, %hi` pairs into
`mulx mem, %lo, %hi`. -/
def foldLoadMulxDirs (dirs : List Directive) : List Directive :=
  foldLoadMulxDirsAux #[] dirs

end LeanQbe.T.Amd64
