# Verification of BoringSSL's `beeu_mod_inverse_vartime` (AArch64)

End-to-end functional correctness proof of BoringSSL's AArch64 binary extended Euclidean modular
inverse (`beeu_mod_inverse_vartime`) in Kraken.

## Provenance

The assembly in [`Program.lean`](Program.lean) is taken from BoringSSL's
`third_party/openssl/boringssl/src/gen/bcm/p256_beeu-armv8-asm-linux.S` (corresponding to the C
declaration `int beeu_mod_inverse_vartime(BN_ULONG out[4], const BN_ULONG a[4], const BN_ULONG n[4])`
in `crypto/fipsmodule/ec/p256-nistz.h`), stripped of assembler directives (`.globl`, `.type`,
`.size`, `.cfi_*`, `.align`) and `AARCH64_SIGN_LINK_REGISTER` / `AARCH64_VALIDATE_LINK_REGISTER`
PAC annotations.

## File Layout

| File | Role |
| --- | --- |
| [`Program.lean`](Program.lean) | Standalone AArch64 assembly (`beeu_mod_inverse_vartime`) and label lookup (`lbl`). |
| [`../P256Beeu.lean`](../P256Beeu.lean) | Top-level specification and theorem (`beeu_mod_inverse_vartime_correct`). Privately imports `Proof.lean` so internal helpers are not exposed. |
| [`Proof.lean`](Proof.lean) | Internal proof: multi-limb arithmetic, symbolic execution of basic blocks, inner/outer `tailrec_loop` proofs, epilogue, and stack/buffer bridges. |

## Top-Level Specification

`Examples.P256Beeu.beeu_mod_inverse_vartime_correct` in [`../P256Beeu.lean`](../P256Beeu.lean)
states an AAPCS64 `ProcSpec` for `beeu_mod_inverse_vartime` using only public Kraken definitions
(`AAPCS64.Call`, `AAPCS64.Ret`, `AAPCS64.RetU64`, `List.At`, `Int.ofBytes`, `Int.gcd`):

- **Preconditions**:
  - A valid `AAPCS64.Call 112` at entry (`sp` 16-byte aligned, return address `ra` in `x30`,
    and 112 bytes of reserved stack below `sp`).
  - Registers `x0`, `x1`, `x2` hold pointers `out_ptr`, `a_ptr`, `n_ptr` to disjoint 32-byte
    little-endian buffers `out_bs`, `a_bs`, `n_bs` (plus an arbitrary caller frame `R`).
  - `n = Int.ofBytes n_bs` is positive and odd, and `0 ≤ Int.ofBytes a_bs ≤ n`.
- **Postconditions**:
  - Execution terminates at `pc = ra` with `sp` and callee-saved registers `x19`–`x29` restored,
    the 112-byte stack reservation returned as `Reserve 112`, and `a_bs`, `n_bs`, and `R`
    preserved.
  - If `Int.gcd a n = 1`: returns `x0 = 1` and overwrites `out_ptr` with a 32-byte little-endian
    value `out = Int.ofBytes out_bs'` satisfying `0 < out ≤ n` and `(a * out) % n = 1 % n`
    (for `n > 1`, this implies `0 < out < n` and `(a * out) % n = 1`).
  - Otherwise (`Int.gcd a n ≠ 1`): returns `x0 = 0` and leaves `out_bs` unchanged.

## Proof Structure

`beeu_mod_inverse_vartime_correct` composes three phases from [`Proof.lean`](Proof.lean):

1. **Prologue (`beeu_prologue_correct`)**: allocates the 112-byte stack frame (`x29`, `x30`,
   `x19`–`x28`, `x0`, `x2`), loads 256-bit `a` and `n` into registers, and initializes
   `(B, A, X, Y) = (a, n, 1, 0)`.
2. **Main loop (`beeu_loop_correct`)**: verifies `.Lbeeu_loop` with `tailrec_loop` using measure
   `(B + A).toNat`. The invariant preserves `gcd(B, A) = gcd(a, n)`, the congruences
   `a·X ≡ B (mod n)` and `a·Y ≡ -A (mod n)`, and tracks cumulative right-shift counts `(σ, τ)`
   to prove that the 320-bit accumulators `X` and `Y` never overflow. The two inner
   shift-and-halve loops (`.Lbeeu_shift_loop_X`, `.Lbeeu_shift_loop_Y`) are proved via nested
   `tailrec_loop` applications.
3. **Reduction, store, and epilogue (`beeu_loop_end_to_return_correct`)**: branches on `A = 1`;
   on the coprime path, reduces `Y` modulo `n` via `.Lbeeu_reduction_loop` (`tailrec_loop`),
   computes `n - (Y % n)`, stores the 4 limbs to `out_ptr`, sets `x0 = 1`, restores `x19`–`x30`
   and `sp`, and returns via `ret`. On the non-coprime path, sets `x0 = 0`, restores the frame,
   and returns.

## Trusted Computing Base and Assumptions

Auditing the theorem requires trusting:

- The Lean 4 kernel and its standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Kraken's AArch64 semantics (`Kraken/AArch64/Semantics.lean`, `OmniSemantics.lean`), assembly
  parser (`Kraken/AArch64/Parser.lean`), memory/byte model (`Kraken/SeparationMem.lean`,
  `Kraken/ToBytes.lean`), and `ProcSpec` / `AAPCS64` definitions (`Kraken/AArch64/ProcSpec.lean`,
  `Kraken/AArch64/AAPCS64.lean`).
- `WellFormedLayout beeu_mod_inverse_vartime`: assumes the binary layout places instructions at
  valid addresses consistent with label resolution.
- Aspects not modeled in Kraken's AArch64/AAPCS64 model: PAC/BTI instructions (stripped from the
  source), SIMD/FP registers, platform register `x18`, and virtual memory/page faults.

## Building and Checking Axioms

```bash
# Build the top-level theorem (and its program/proof dependencies)
lake build Kraken.AArch64.Examples.P256Beeu

# Verify only standard Lean axioms are used
lake env lean --stdin <<'EOF'
import Kraken.AArch64.Examples.P256Beeu
#print axioms Examples.P256Beeu.beeu_mod_inverse_vartime_correct
EOF
```
