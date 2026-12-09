/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64.Isa
import LeanQbe.T.FastInterp.RB64.Sem
import LeanQbe.T.FastInterp.RB64.Lower
import LeanQbe.T.FastInterp.RB64.Statements
import LeanQbe.T.FastInterp.RB64.LowerLemmas
import LeanQbeTest.T.Common.MemFixtures
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FastInterp.RB64.Isa
meta import LeanQbe.T.FastInterp.RB64.Sem
meta import LeanQbe.T.FastInterp.RB64.Lower
meta import LeanQbe.T.FastInterp.RB64.LowerLemmas
meta import LeanQbeTest.T.Common.MemFixtures
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64-PR1 Lowering Soundness, Shape, Parallel Equivalence & Axiom Tests

Validates:
1. Exact signature match of `RB64.lower_shape`, `RB64.lower_sound`, and `RB64.lowerPar_eq`
   against the frozen PR1 contracts in `RB64.Statements`.
2. Concrete parity across `W2`/`W2'`/`W2''`/`W3`/`W4` windows, `sraizw`, `sh` with non-zero
   displacement, signed branches (`blt`/`bge`), `bcall`/`bret`, `privOk = false` fallback,
   and `lowerPar` above the parallel threshold (`≥ 16` functions).
3. `<= std3` audit on all PR1 headlines and supporting `LowerLemmas*` theorems.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64LowerSoundTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbeTest.T.Common.MemFixtures

/-! ## 1. Frozen PR1 Contract Signature Verification -/

example : LowerShape := RB64.lower_shape
example : LowerSound := RB64.lower_sound
example : LowerParEq := RB64.lowerPar_eq

example {R : RB64.Prog} {P : FastInterp.Prog}
    (hwf : R.wf = true) (hcl : R.closed = true) (hl : RB64.lowerPar R 4 2 = .ok P)
    {entry : String} {args : List UInt64} {m m' : Mem 64} {res : List UInt64} {fuel : Nat}
    (hrun : RB64.run R fuel (RB64.init R entry args m) = .done res m') :
    FastInterp.Prog.wf P = true ∧
    FastInterp.Prog.closed P = true ∧
    ∃ steps, FastInterp.AVM.run P steps (FastInterp.AVM.init P entry args m) = .done res m' := by
  rw [RB64.lowerPar_eq] at hl
  have hsh := RB64.lower_shape hwf hl
  exact ⟨hsh.1, hsh.2.1 hcl, RB64.lower_sound hwf hcl hl hrun⟩

/-! ## 2. Concrete Lowering Parity (Windows, Scratch, Fallback, Calls & Parallel) -/

private def runRB64 (P : RB64.Prog) (entry : String) (args : List UInt64)
    (m : Mem 64 := emptyMem) (fuel : Nat := 10000) : Option (List UInt64) :=
  match RB64.run P fuel (RB64.init P entry args m) with
  | .done rs _ => some rs
  | _ => none

private def runFI (P : FastInterp.Prog) (entry : String) (args : List UInt64)
    (m : Mem 64 := emptyMem) (fuel : Nat := 10000) : Option (List UInt64) :=
  match FastInterp.AVM.run P fuel (FastInterp.AVM.init P entry args m) with
  | .done rs _ => some rs
  | _ => none

-- Exercises W2, W2', W2'', W3, W4, sraizw, sh(disp!=0), blt/bge, and bcall/bret.
#guard
  let fnHelper : RB64.FnInfo := {
    entry := 0, codeLen := 14, arity := 2, retCount := 1, numSlots := 8, privBase := 6
  }
  let fnMain : RB64.FnInfo := {
    entry := 14, codeLen := 17, arity := 2, retCount := 1, numSlots := 9, privBase := 7
  }
  let code : Array RB64.Instr := #[
    -- helper(a=0, b=1): priv slots 6, 7
    .sextb 2 0, .slti 2 2 10, .xori 2 2 1,               -- W2 (sge imm 8-bit)
    .sexth 3 0, .sexth 6 1, .slt 3 3 6, .xori 3 3 1,     -- W2' (sge reg 16-bit)
    .sextb 6 0, .sextb 7 1, .blt 6 7 12,                 -- W2'' (blt 8-bit -> pc 12)
    .add 0 2 3,
    .bret 0,
    .sub 0 3 2,                                          -- pc 12
    .bret 0,
    -- main(x=0, base=1): priv slots 7, 8
    .sltu 2 0 1, .xori 2 2 1,                            -- W3 (uge)
    .clz 3 0, .addi 3 3 (0 - 48),                        -- W4 (clz16)
    .ori 4 0 0x100, .ctz 4 4,                            -- W4 (ctz8)
    .rev8 5 0, .srli 5 5 32,                             -- W4 (bswap32)
    .sraizw 6 0 4,
    .sh 6 1 2,                                           -- non-zero disp sh (needsScratch)
    .lhu 6 1 2,
    .bcall 0 0 2,                                        -- call helper(slot0, slot1) -> slot2
    .add 0 2 3,
    .add 0 0 4,
    .add 0 0 5,
    .add 0 0 6,
    .bret 0
  ]
  let R : RB64.Prog := { code := code, fns := #[fnHelper, fnMain], fnNames := #["helper", "main"] }
  let m0 := seedMemRange 0x1000#64 16 0
  match RB64.lowerWithStats R with
  | .error _ => false
  | .ok (P, st) =>
    R.wf && R.closed && R.privOk && P.wf && P.closed &&
      st.w2 > 0 && st.w2p > 0 && st.w2pp > 0 && st.w3 > 0 && st.w4 > 0 &&
      runRB64 R "main" [0x80000080, 0x1000] m0 == runFI P "main" [0x80000080, 0x1000] m0 &&
      runRB64 R "main" [0x00000005, 0x1000] m0 == runFI P "main" [0x00000005, 0x1000] m0

-- Exercises window-free fallback (`privOk = false`) with `blt` and `sh` scratch allocation.
#guard
  let fn0 : RB64.FnInfo := {
    entry := 0, codeLen := 6, arity := 2, retCount := 1, numSlots := 3, privBase := 2
  }
  let R : RB64.Prog := {
    code := #[
      .movi 2 99,           -- touches slot 2 >= privBase outside window -> privOk = false
      .blt 0 1 4,
      .add 0 0 2,
      .bret 0,
      .sub 0 1 2,
      .bret 0
    ]
    fns := #[fn0]
    fnNames := #["fb"]
  }
  match RB64.lower R with
  | .error _ => false
  | .ok P =>
    R.wf && R.closed && !R.privOk && P.wf && P.closed &&
      runRB64 R "fb" [10, 20] == runFI P "fb" [10, 20] &&
      runRB64 R "fb" [30, 5] == runFI P "fb" [30, 5]

-- Exercises `lowerPar` above parallel threshold (`20` fns, `workers := 4`, `threshold := 16`).
#guard
  let nFns := 20
  let code : Array RB64.Instr := Id.run do
    let mut c : Array RB64.Instr := #[]
    for i in [0:nFns] do
      c := c.push (.addi 0 0 (UInt64.ofNat i))
      c := c.push (.bret 0)
    return c
  let fns : Array RB64.FnInfo := Array.ofFn fun i : Fin nFns =>
    RB64.FnInfo.ofSimple (UInt32.ofNat (2 * i.1)) 2 1 1 2
  let names : Array String := Array.ofFn fun i : Fin nFns => s!"f{i.1}"
  let R : RB64.Prog := { code := code, fns := fns, fnNames := names }
  R.wf && R.closed &&
    match RB64.lowerPar R 4 16, RB64.lower R with
    | .ok pPar, .ok pSer => pPar == pSer
    | _, _ => false

/-! ## 3. `<= std3` Axiom Audit on All PR1 Headlines & Supporting Lemmas -/

#assert_std3 LeanQbe.T.FastInterp.RB64.lower_shape
#assert_std3 LeanQbe.T.FastInterp.RB64.lower_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.lowerOne_wf
#assert_std3 LeanQbe.T.FastInterp.RB64.lowerOne_sim_nonCallRet
#assert_std3 LeanQbe.T.FastInterp.RB64.tryWindow_props
#assert_std3 LeanQbe.T.FastInterp.RB64.tryWindow_wf
#assert_std3 LeanQbe.T.FastInterp.RB64.tryWindow_sim
#assert_std3 LeanQbe.T.FastInterp.RB64.lowerSliceLoop_inv
#assert_std3 LeanQbe.T.FastInterp.RB64.ctz64_or_pow2_eq_evalCtz

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.RB64.lower_shape,
  ``LeanQbe.T.FastInterp.RB64.lower_sound,
  ``LeanQbe.T.FastInterp.RB64.lowerOne_wf,
  ``LeanQbe.T.FastInterp.RB64.lowerOne_sim_nonCallRet,
  ``LeanQbe.T.FastInterp.RB64.tryWindow_props,
  ``LeanQbe.T.FastInterp.RB64.tryWindow_wf,
  ``LeanQbe.T.FastInterp.RB64.tryWindow_sim,
  ``LeanQbe.T.FastInterp.RB64.lowerSliceLoop_inv,
  ``LeanQbe.T.FastInterp.RB64.ctz64_or_pow2_eq_evalCtz
]

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.RB64.lowerPar_eq,
  ``LeanQbe.T.FastInterp.RB64.lowerParWithStats_eq
]

end LeanQbeTest.T.FastInterp.RB64LowerSoundTest
