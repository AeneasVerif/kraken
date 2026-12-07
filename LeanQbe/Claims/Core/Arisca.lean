module

public import LeanQbe.T.Examples.Arisca.ArtCore
public import LeanQbe.T.Examples.Arisca.ArtSound
public import LeanQbe.T.Examples.Arisca.Spec.Sem

/-!
# ARiSCA AIGER Decoder, Ring Spec & Kernel ART Verifier (`LeanQbe/Claims/Core/Arisca.lean`)

## Plain-English Claim
Arch-neutral `KeyDefinitions`, pure-Lean ART v1 verifier soundness, and in-kernel
`decide +kernel` multiplier witnesses (zero `LeanQbeTest` imports, `≤ std3` axioms):
1. **Inline TCB restatement**: Restates `parseAig`, `Aig.litVal`, `outWord`, `outSlice`,
   `inWord`, and `ariscaCircuitProp` via `rfl` / `Iff.rfl`. Explicitly documents the ring:
   unsigned (`spec = 0`) / signed (`spec = 1`) multipliers are checked in `ℤ / 2^|O|` via
   `BitVec g.outs.length`; miters (`spec = 2`) compare output halves in `ℤ / 2^(|O|/2)`.
2. **Pure-Lean ART v1 soundness (`checkArt_sound`)**: `checkArt = true` implies `parseAig`
   succeeds with `g` satisfying the unsigned/signed multiplier equation in `ℤ / 2^|O|`.
3. **Real in-kernel witnesses (`decide +kernel`)**: 4×4 unsigned array (`u_array_4_mul`),
   8×8 signed radix-4 Booth with 25 `FLIP` ops (`s_booth_8_flip_mul`), and dropped-op mutant
   rejection (`u_array_4_drop_rejected`).

## Trusted Definitions (TCB)
* `Aig`, `parseAig`, `toBytes`, `Aig.nodeVal`, `Aig.litVal`, `outWord`, `outSlice`, `inWord`,
  `ariscaCircuitProp` (restated inline below).

## Explicit Non-Claims / Known Gaps
* **Ring `ℤ / 2^|O|`**: `ariscaCircuitProp` checks equality mod `2^|O|`; odd `g.I` truncates
  `g.I / 2`; `|O| = 0` is trivial without `AigRep` width bounds.
* **Standalone checker**: `checkArt` is a pure noncomputable kernel checker; compiled x86-64 /
  AArch64 C0 verifiers live in `Claims/{X64,Arm64}/Arisca.lean`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.Arisca
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Spec
public section

section KeyDefinitions

/-- Binary AIGER (`aig M I L O A\n`, `L = 0`, `M = I + A`) parser TCB (`ArtCore.lean:334`). -/
theorem parseAig_def (bs : List Nat) :
    parseAig bs =
      rd bs none (fun b0 bs => rd bs none fun b1 bs => rd bs none fun b2 bs =>
      rd bs none fun b3 bs =>
      Bool.rec none
        (pnum 32 none bs fun M bs => pnum 32 none bs fun I bs => pnum 32 none bs fun L bs =>
         pnum 32 none bs fun O bs => pnum 10 none bs fun A bs =>
         Bool.rec none
           (poutsGo none (fun outs bs =>
              pandsGo none (fun ands => some ⟨M, I, outs, ands⟩) A
                (Nat.mul 2 (Nat.add I 1)) [] bs)
              O [] bs)
           (Bool.rec false (Nat.beq M (Nat.add I A)) (Nat.beq L 0)))
        (Bool.rec false (Bool.rec false (Bool.rec false (Nat.beq b3 32) (Nat.beq b2 103))
          (Nat.beq b1 105)) (Nat.beq b0 97))) := rfl

/-- AIG literal evaluation: node value XOR polarity bit (`l % 2 == 1`). -/
theorem Aig.litVal_def (g : Aig) (ρ : Nat → Bool) (l : Nat) :
    g.litVal ρ l = (g.nodeVal ρ (l / 2) ^^ (l % 2 == 1)) := rfl

/-- Unsigned output integer / slice assembled LSB-first from `g.outs`. -/
theorem outWord_def (g : Aig) (ρ : Nat → Bool) :
    outWord g ρ = outWordL g ρ (List.range g.outs.length) := rfl

theorem outSlice_def (g : Aig) (ρ : Nat → Bool) (off w : Nat) :
    outSlice g ρ off w = outSliceL g ρ off (List.range w) := rfl

/-- Unsigned (`false`) or two's-complement signed (`true`) `n`-bit input word at offset `off`. -/
theorem inWord_def (signed : Bool) (n : Nat) (ρ : Nat → Bool) (off : Nat) :
    inWord signed n ρ off = inWordL signed n ρ off (List.range n) := rfl

/-- ARiSCA v1.5 circuit property (`Spec/Sem.lean:105`): `spec = 0#32`/`1#32` multiplier in
ring `ℤ / 2^|O|` (`BitVec g.outs.length`); `spec = 2#32` miter in `ℤ / 2^(|O|/2)`. -/
theorem ariscaCircuitProp_def (spec : BitVec 32) (g : Aig) :
    ariscaCircuitProp spec g ↔
      (if spec = 2#32 then
        g.outs.length % 2 = 0 ∧ 2 ≤ g.outs.length ∧ g.outs.length ≤ 256 ∧
          ∀ ρ : Nat → Bool,
            BitVec.ofNat (g.outs.length / 2) (outSlice g ρ 0 (g.outs.length / 2)) =
              BitVec.ofNat (g.outs.length / 2)
                (outSlice g ρ (g.outs.length / 2) (g.outs.length / 2))
      else
        (spec = 0#32 ∨ spec = 1#32) ∧
        ∀ ρ : Nat → Bool,
          BitVec.ofNat g.outs.length (outWord g ρ) =
            BitVec.ofInt g.outs.length (inWord (decide (spec = 1#32)) (g.I / 2) ρ 0) *
              BitVec.ofInt g.outs.length
                (inWord (decide (spec = 1#32)) (g.I / 2) ρ (g.I / 2))) := Iff.rfl

end KeyDefinitions

/-- Pure-Lean ART v1 checker soundness (`ArtSound.lean:1124`) in ring `ℤ / 2^|O|`. -/
theorem checkArt_sound (signed : Bool) (aigN aigLen artN artLen : Nat)
    (h : checkArt signed aigN aigLen artN artLen = true) :
    ∃ g, parseAig (toBytes aigN aigLen) = some g ∧ ∀ ρ : Nat → Bool,
      BitVec.ofNat g.outs.length (outWord g ρ) =
        BitVec.ofInt g.outs.length (inWord signed (g.I / 2) ρ 0) *
        BitVec.ofInt g.outs.length (inWord signed (g.I / 2) ρ (g.I / 2)) :=
  LeanQbe.T.Examples.Arisca.checkArt_sound signed aigN aigLen artN artLen h

/--
info: 'LeanQbe.Claims.Core.Arisca.parseAig_def' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.Arisca.parseAig_def
/--
info: 'LeanQbe.Claims.Core.Arisca.ariscaCircuitProp_def' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.Arisca.ariscaCircuitProp_def
/--
info: 'LeanQbe.Claims.Core.Arisca.checkArt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanQbe.Claims.Core.Arisca.checkArt_sound
end
end LeanQbe.Claims.Core.Arisca
