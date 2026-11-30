module

public import LeanQbe.T.Examples.Vibesat.Ref.XorF2
public import LeanQbe.T.Examples.Vibesat.Wasm.GuestBytes
public import LeanQbe.T.Examples.Vibesat.Src.Full
import LeanQbe.T.Examples.Vibesat.Proof.XorF2

/-!
# Vibesat GF(2) XOR Soundness & Wasm Pilot (`LeanQbe/Claims/Core/VibesatGf2.lean`)

## Plain-English Claim
1. `unsat_of_xorVars_nil` and `xorPackedRowSound_xor`: Bitwise XOR of two sound packed 64-bit GF(2)
   parity rows yields another sound packed row with respect to CNF `F`, and deriving an empty XOR
   row with parity `true` (`0 = 1` over GF(2)) witnesses `F.Unsat`.
2. `valid_wasm_semScc`: The decoded, normalized, and lowered valid XorGauss Wasm guest satisfies
   SFI sandbox safety (`Env.le (Env.restrict (WasmSandboxEnv wm i) ...) (Env.semScc mod Γext)`).
3. `host_wf`: Every function in `vibesatHostModule` satisfies `Fn.Wf`.

## Trusted Definitions (TCB)
* `CNF`, `CNF.Unsat`, `XorVarsSound`, `XorPackedRowSound`, `rowU64` (`Vibesat.Ref.XorF2`).
* `WModule`, `WasmSandboxEnv`, `validLoweredRes`, `Env.semScc` (`Vibesat.Wasm.GuestBytes`).
* `vibesatHostModule`, `Fn.Wf` (`Vibesat.Src.Full`, `LeanQbe.T.Wf`).

## Explicit Non-Claims / Known Gaps (at `03105688`)
* **C0 host WP refinement & `LinkedCert`s are WIP**: Host solver (`vibesatHostModule`) functional
  WP correctness, end-to-end equivalence between the Wasm XorGauss guest and `XorPackedRowSound`,
  and compiled x86-64/AArch64 `LinkedCert`s remain in progress and are NOT claimed here.
* **Wasm SFI safety != functional Wasm conformance**: `valid_wasm_semScc` proves SFI memory
  isolation (`WasmSandboxEnv`), not that the Wasm guest implements Gaussian elimination.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.VibesatGf2

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Wasm
open LeanQbe.T.Examples.Vibesat.Src.Full

public section

/-- An empty GF(2) XOR parity constraint (`0 = 1`) proves `F.Unsat`. -/
theorem unsat_of_xorVars_nil {F : CNF Nat} (h : XorVarsSound F [] true) : F.Unsat :=
  LeanQbe.T.Examples.Vibesat.Ref.unsat_of_xorVars_nil h

/-- Bitwise XOR of two sound packed GF(2) rows preserves `XorPackedRowSound`. -/
theorem xorPackedRowSound_xor {F : CNF Nat} {c2v scr1 scr2 scr' : List (BitVec 32)}
    {b1 b2 b' ncols words64 : Nat} (hw : words64 = (ncols + 64) / 64)
    (h1 : XorPackedRowSound F c2v scr1 b1 ncols)
    (h2 : XorPackedRowSound F c2v scr2 b2 ncols)
    (hxor : ∀ w < words64, rowU64 scr' b' w = rowU64 scr1 b1 w ^^^ rowU64 scr2 b2 w) :
    XorPackedRowSound F c2v scr' b' ncols :=
  LeanQbe.T.Examples.Vibesat.Ref.xorPackedRowSound_xor hw h1 h2 hxor

/-- Decoded/lowered valid XorGauss Wasm guest satisfies `Env.semScc` SFI containment. -/
theorem valid_wasm_semScc {wm : WModule} {mod : Module}
    (h : validLoweredRes = .ok (wm, mod)) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) (mod.fns.map Fn.sig))
      (Env.semScc mod Γext) :=
  valid_decodeNormalizeAndLowerWasm_semScc h Γext

/-- Structural `Fn.Wf` for every function in `vibesatHostModule`. -/
theorem host_wf : ∀ f ∈ vibesatHostModule.fns, f.Wf :=
  vibesatHostModule_wf

end

#print axioms LeanQbe.Claims.Core.VibesatGf2.unsat_of_xorVars_nil
#print axioms LeanQbe.Claims.Core.VibesatGf2.xorPackedRowSound_xor
#print axioms LeanQbe.Claims.Core.VibesatGf2.valid_wasm_semScc
#print axioms LeanQbe.Claims.Core.VibesatGf2.host_wf

end LeanQbe.Claims.Core.VibesatGf2
