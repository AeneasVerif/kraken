/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Accel.SfiWrap

/-!
# Arch-Parametric JIT Frame Geometry & Layout Metrics (`Accel/JitCommon/Layout`)

Architecture-free (`0` `Amd64`/`Arm64` imports, `<= std3`) layout constants and unit-offset
arithmetic shared by both `JitA64` (fixed 4-byte words) and `JitX64` (variable-length bytes,
supporting position-dependent `STRADDLE_64B=NO` padding via `instrUnitsAt`):
1. Fixed status codes (`jitStatusOk = 0`, `jitStatusTrap = 1`, `jitStatusOutOfFuel = 2`),
   2048-byte call-frame geometry (`jitFrameHdrWords = 2`, `jitFrameWords = 256`), and canonical
   entry symbol (`jitEntrySym = "lqb0_jit_entry"`).
2. `JitLayoutMetrics` and generic `codeUnitsAux`, `fnUnitsAt`, `fnsUnitsAux`, `fnStartUnit`,
   `instrStartUnit`, `totalUnits`, plus monotonic/bounds lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Accel.JitCommon

open LeanQbe.T.Examples.LeanKernel.Accel

@[expose] public section

/-! ## 1. Shared Status Codes, Call-Frame Geometry, & Entry Symbol -/

abbrev jitStatusOk : BitVec 64 := 0#64
abbrev jitStatusTrap : BitVec 64 := 1#64
abbrev jitStatusOutOfFuel : BitVec 64 := 2#64

abbrev jitFrameWords : Nat := 256
abbrev jitFrameBytes : Nat := 2048
abbrev jitFrameLrSlot : Nat := 255
abbrev jitFrameLrOff : Nat := 2040
abbrev jitFrameHdrWords : Nat := 2
abbrev jitFrameHdrBytes : Nat := 16

abbrev jitEntrySym : String := "lqb0_jit_entry"

/-- Total 64-bit word count of the mutable frame-stack scratch buffer for `maxDepth`:
2 header words (`[0] = status`, `[1] = runtime fuel` / reserved) plus `(maxDepth + 1)` frames
of 256 words each. -/
def jitFrameBufWords (maxDepth : Nat) : Nat :=
  jitFrameHdrWords + (maxDepth + 1) * jitFrameWords

/-- Total byte length of the mutable frame-stack scratch buffer for `maxDepth`. -/
def jitFrameBufBytes (maxDepth : Nat) : Nat :=
  8 * jitFrameBufWords maxDepth

/-- Frame byte offset of virtual register `r` (masked to `0..255` so offset is unconditionally
in `[0, 2040]`, coinciding identically with `8 * r` for every `ModuleOk` register `r < 255`). -/
def slotOff (r : Nat) : Nat :=
  8 * (r % 256)

/-- Exact x86-64 ModRM displacement byte length (`0`, `1`, or `4`) for `[r15 + slotOff r]`. -/
def slotDispBytes (r : Nat) : Nat :=
  let idx := r % 256
  if idx == 0 then 0 else if idx ≤ 15 then 1 else 4

/-! ## 2. Parametric Layout Metrics (`JitLayoutMetrics`) -/

/-- Architecture-parametric sizing metrics for a single-pass `LQB0` JIT backend (`unitBytes = 4`
for AArch64 words or `unitBytes = 1` for x86-64 bytes; `instrUnitsAt cur ins` receives the
current unit offset so x86-64 can account for deterministic `STRADDLE_64B=NO` alignment padding). -/
structure JitLayoutMetrics where
  stubUnits : Nat
  fnPrologueUnits : FlatFn0 → Nat
  instrUnitsAt : Nat → Instr0 → Nat
  maxUnits : Nat
  unitBytes : Nat

/-- Advance unit offset `cur` across instruction list `code`. -/
def codeUnitsAux (M : JitLayoutMetrics) (cur : Nat) : List Instr0 → Nat
  | [] => cur
  | ins :: rest => codeUnitsAux M (cur + M.instrUnitsAt cur ins) rest

/-- Ending unit offset after emitting function `fn` starting at `cur`. -/
def fnEndUnit (M : JitLayoutMetrics) (cur : Nat) (fn : FlatFn0) : Nat :=
  codeUnitsAux M (cur + M.fnPrologueUnits fn) fn.code

/-- Advance unit offset `cur` across function list `fns`. -/
def fnsEndUnit (M : JitLayoutMetrics) (cur : Nat) : List FlatFn0 → Nat
  | [] => cur
  | fn :: rest => fnsEndUnit M (fnEndUnit M cur fn) rest

/-- Starting unit offset of function `fnIdx` inside `fns` starting at `cur`. -/
def fnStartUnitAux (M : JitLayoutMetrics) (cur : Nat) : List FlatFn0 → Nat → Nat
  | [], _ => cur
  | _, 0 => cur
  | fn :: rest, k + 1 => fnStartUnitAux M (fnEndUnit M cur fn) rest k

/-- Starting unit offset of function `fnIdx` inside module `m`. -/
def fnStartUnit (M : JitLayoutMetrics) (m : FlatMod0) (fnIdx : Nat) : Nat :=
  fnStartUnitAux M M.stubUnits m.fns fnIdx

/-- Starting unit offset of instruction `pc` inside `code` starting at `cur`. -/
def pcUnitAux (M : JitLayoutMetrics) (cur : Nat) : List Instr0 → Nat → Nat
  | [], _ => cur
  | _, 0 => cur
  | ins :: rest, k + 1 => pcUnitAux M (cur + M.instrUnitsAt cur ins) rest k

/-- Starting unit offset of instruction `(fnIdx, pc)` inside module `m`. -/
def instrStartUnit (M : JitLayoutMetrics) (m : FlatMod0) (fnIdx pc : Nat) : Nat :=
  match getFn? m.fns fnIdx with
  | none => fnStartUnit M m fnIdx
  | some fn => pcUnitAux M (fnStartUnit M m fnIdx + M.fnPrologueUnits fn) fn.code pc

/-- Total emitted units for module `m` (entry stub plus all functions). -/
def totalUnits (M : JitLayoutMetrics) (m : FlatMod0) : Nat :=
  fnsEndUnit M M.stubUnits m.fns

end

/-! ## 3. Generic Layout Monotonicity & Bounds Lemmas -/

public section

theorem jitFrameBufBytes_ge_16 (maxDepth : Nat) : 16 ≤ jitFrameBufBytes maxDepth := by
  unfold jitFrameBufBytes jitFrameBufWords
  dsimp only [jitFrameHdrWords, jitFrameWords]
  omega

theorem codeUnitsAux_ge (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (code : List Instr0), cur ≤ codeUnitsAux M cur code
  | _, [] => Nat.le_refl _
  | cur, ins :: rest =>
    Nat.le_trans (Nat.le_add_right cur _) (codeUnitsAux_ge M (cur + M.instrUnitsAt cur ins) rest)

theorem fnEndUnit_ge (M : JitLayoutMetrics) (cur : Nat) (fn : FlatFn0) :
    cur ≤ fnEndUnit M cur fn :=
  Nat.le_trans (Nat.le_add_right cur _) (codeUnitsAux_ge M _ fn.code)

theorem fnsEndUnit_ge (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (fns : List FlatFn0), cur ≤ fnsEndUnit M cur fns
  | _, [] => Nat.le_refl _
  | cur, fn :: rest =>
    Nat.le_trans (fnEndUnit_ge M cur fn) (fnsEndUnit_ge M (fnEndUnit M cur fn) rest)

theorem codeUnitsAux_append (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (xs ys : List Instr0),
      codeUnitsAux M cur (xs ++ ys) = codeUnitsAux M (codeUnitsAux M cur xs) ys
  | _, [], _ => rfl
  | cur, ins :: xs, ys => codeUnitsAux_append M (cur + M.instrUnitsAt cur ins) xs ys

theorem fnsEndUnit_append (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (xs ys : List FlatFn0),
      fnsEndUnit M cur (xs ++ ys) = fnsEndUnit M (fnsEndUnit M cur xs) ys
  | _, [], _ => rfl
  | cur, fn :: xs, ys => fnsEndUnit_append M (fnEndUnit M cur fn) xs ys

theorem pcUnitAux_le_codeUnitsAux (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (code : List Instr0) (pc : Nat),
      pcUnitAux M cur code pc ≤ codeUnitsAux M cur code
  | cur, [], 0 => Nat.le_refl cur
  | cur, [], _ + 1 => Nat.le_refl cur
  | cur, ins :: rest, 0 => codeUnitsAux_ge M cur (ins :: rest)
  | cur, ins :: rest, k + 1 =>
    pcUnitAux_le_codeUnitsAux M (cur + M.instrUnitsAt cur ins) rest k

theorem pcUnitAux_lt_codeUnitsAux_of_pos (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (code : List Instr0) (pc : Nat) (ins : Instr0),
      getInstr? code pc = some ins →
      0 < M.instrUnitsAt (pcUnitAux M cur code pc) ins →
      pcUnitAux M cur code pc + M.instrUnitsAt (pcUnitAux M cur code pc) ins ≤
        codeUnitsAux M cur code
  | _, [], _, _, h, _ => by cases h
  | cur, x :: rest, 0, ins, h, _ => by
    cases h
    exact codeUnitsAux_ge M (cur + M.instrUnitsAt cur x) rest
  | cur, x :: rest, k + 1, ins, h, hpos =>
    pcUnitAux_lt_codeUnitsAux_of_pos M (cur + M.instrUnitsAt cur x) rest k ins h hpos

theorem fnStartUnitAux_le_fnsEndUnit (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (fns : List FlatFn0) (fnIdx : Nat),
      fnStartUnitAux M cur fns fnIdx ≤ fnsEndUnit M cur fns
  | cur, [], 0 => Nat.le_refl cur
  | cur, [], _ + 1 => Nat.le_refl cur
  | cur, fn :: rest, 0 => fnsEndUnit_ge M cur (fn :: rest)
  | cur, fn :: rest, k + 1 =>
    fnStartUnitAux_le_fnsEndUnit M (fnEndUnit M cur fn) rest k

theorem fnEndUnit_le_fnsEndUnit_of_getFn (M : JitLayoutMetrics) :
    ∀ (cur : Nat) (fns : List FlatFn0) (fnIdx : Nat) (fn : FlatFn0),
      getFn? fns fnIdx = some fn →
      fnEndUnit M (fnStartUnitAux M cur fns fnIdx) fn ≤ fnsEndUnit M cur fns
  | _, [], _, _, h => by cases h
  | cur, f :: rest, 0, fn, h => by
    cases h
    exact fnsEndUnit_ge M (fnEndUnit M cur f) rest
  | cur, f :: rest, k + 1, fn, h =>
    fnEndUnit_le_fnsEndUnit_of_getFn M (fnEndUnit M cur f) rest k fn h

theorem fnStartUnit_le_totalUnits (M : JitLayoutMetrics) (m : FlatMod0) (fnIdx : Nat) :
    fnStartUnit M m fnIdx ≤ totalUnits M m :=
  fnStartUnitAux_le_fnsEndUnit M M.stubUnits m.fns fnIdx

theorem instrStartUnit_le_totalUnits (M : JitLayoutMetrics) (m : FlatMod0) (fnIdx pc : Nat) :
    instrStartUnit M m fnIdx pc ≤ totalUnits M m := by
  unfold instrStartUnit
  cases hfn : getFn? m.fns fnIdx with
  | none => exact fnStartUnit_le_totalUnits M m fnIdx
  | some fn =>
    have h1 := pcUnitAux_le_codeUnitsAux M (fnStartUnit M m fnIdx + M.fnPrologueUnits fn) fn.code pc
    have h2 := fnEndUnit_le_fnsEndUnit_of_getFn M M.stubUnits m.fns fnIdx fn hfn
    exact Nat.le_trans h1 h2

end

end LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
