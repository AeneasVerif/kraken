# Kraken

Kraken is a Lean framework for verifying assembly programs, either hand-written
(`.S` files), or disassembled from compiler output (`.o` files). We currently
support x64, aarch64, and have plans for risc-v.

We emphasize careful design, well-audited semantics, and excellent proof
automation. Our work on prover performance and automation has led to numerous
improvements in upstream Lean, such as `SymM`, `grind hom`, and improvements in
`vcgen` as well.

The largest program we have processed to date is over 100,000 instructions, and
we continue to scale up.

Kraken is a joint project between the Lean FRO, Google, and INRIA.

## Contributing

If you'd like to help out, read [CONTRIBUTING.md](CONTRIBUTING.md) -- note that
pull requests are disabled by default.

## Why Kraken

You'd think writing semantics for an assembly language is easy. Think again.

Whether it's discrepancies between CPUs
([example](https://github.com/AeneasVerif/kraken/issues/252)), corner cases
([example](https://github.com/AeneasVerif/kraken/issues/302)), Intel SDM
providing contradictory or unclear
documentation
([example](https://github.com/intel/SDM/issues/131),
[example](https://github.com/AeneasVerif/kraken/pull/89) which apparently also
[confuses the NSA](https://github.com/NationalSecurityAgency/ghidra/issues/4282)),
getting confidence in one's CPU semantics is completely
nontrivial. We even found issues in QEMU
([1](https://gitlab.com/qemu-project/qemu/-/work_items/4687),
[2](https://gitlab.com/qemu-project/qemu/-/work_items/4688)), in ACL2's x86
semantics
([1](https://github.com/acl2/acl2/issues/2122),
[2](https://github.com/acl2/acl2/issues/2123)), and in SAIL
([1](https://github.com/rems-project/sail-x86-from-acl2/issues/9),
[2](https://github.com/rems-project/sail-x86-from-acl2/issues/8)).

To alleviate trust concerns, Kraken provides a high-quality semantics:
- intensive fuzzing and testing against the reference Intel SDE
- [soudness and completeness](https://github.com/AeneasVerif/kraken/pull/306)
  with regards to the machine-readable semantics [provided by
  Intel](https://intel.github.io/SDM/instruction/ADD.html)
- manual review to ensure the semantics are crafted in a style that is readable
  and maintainable.

Several projects use Kraken already. Public ones include:
- [con-agua](https://github.com/leanprover/con-agua), Lean's verified kernel
  checker in ASM -- produces a verified .S that has > 350,000 instructions,
  using the L intermediary language
- [verification of BoringSSL
  cryptography](https://github.com/AeneasVerif/kraken/pull/281)
- [verification of memory safety in
  FFmpeg](https://github.com/zrlk/kraken/blob/vcgen/Kraken/X64/Examples/FfScalarproductFloatFma3.lean)
- [verification of LeanVM](https://github.com/leanEthereum/leanVM/issues/881), a
  post-quantum zkVM.

## Design

The distinguishing features of Kraken are as follows.
- We verify code that is one level of abstraction above binary code, i.e.,
  before the assembly and linking steps. This means we do not make any concrete
  assumptions about program layouts, instruction sizes, or memory addresses --
  we can reason about a library in the abstract, without making assumptions
  about how it will be laid out in memory.
- We emphasize proof efficiency: we investigate agent-generated proofs and
  tweak automation to leverage e.g. `grind`, rather than have low-level manual
  proofs that break at the slightest change in input ASM.
- We evolve Lean to support better automation for program proof: `SymM` and `grind
  hom` are joint work between Google and the Lean FRO, and we are currently
  collaborating on connecting our semantics to `mvcgen`.
- Our semantics are carefully designed, by hand, to support both efficient
  testing and theorem proving.

## Status

Kraken is ready for experimental projects.

We are actively preparing Kraken for an alpha release. To that end, our
immediate goals are (as of Dec 2026):
- complete support for all x64 user-mode instructions
- connection to Sail and Intel SDM for increased confidence
- a new integrations/ directory to connect Kraken to Lean's vcgen
- reference examples that highlight our libraries for capturing ABI requirements
- support for reading/writing to bss/data segments.

We do not ensure that our parser agrees with any particular assembler's parser;
our priority is the correctness of assembly *printed* by Kraken.

## X64 model scope

The x64 model is intended for verifying software
that performs computations using common registers and memory.
Operating-system features are currently out of scope.
Concurrency is coming into scope
([tracking issue](https://github.com/AeneasVerif/kraken/issues/353)):
instructions that are atomic on hardware are to be atomic in the model
for memory the program does not own.
Weak-memory models are to consume Kraken's effects rather than be part of
the sequential semantics.

Included
- 64-bit mode, including 32-bit and smaller operations available in this mode
- All 64-bit registers and [partial-register access](https://en.wikipedia.org/wiki/X86#Structure)
- Status flags
- Memory access, including avoidance of faults
- ADX, BMI, BMI2, and similar extensions
- Assembler features: labels, arithmetic on immediates, rodata

Excluded
- Handling of most exceptions and faults
- Virtual memory
- Segment registers
- MSRs
- Other execution modes, such as 32-bit and 16-bit modes
- Mutable globals (bss and data)

### Incidental extensions to x64

Kraken models assembly rather than machine encodings and may accept unencodable
instructions, as long as every program that *does* assemble for real x64
hardware satisfies its proven specification. See
[GUIDELINES.md](GUIDELINES.md#semantics) for the design rules and examples, and
[CONTRIBUTING.md](CONTRIBUTING.md#reviewing-semantics) for the semantics review
checklist.

## Using the embedded syntax

One is able to embed X64 and AArch64 assemlby into Lean by using the 
`⸨prog| ... ⸩` syntax (braces typed as `\((`), which gets transformed by the
elaborator into the Lean model used internally by Kraken. To parameterize over
parts of our program, it is useful to use antiquotations `❰...❱` (braces typed
as `\h<`) to inject arbitrary values of our model into the syntax.


```lean
variable {w : Width} (r : Reg w)
def add_2  := ⸨prog| add $2, %❰r❱⸩ 
def add_2' := ⸨prog| inc %❰r❱; inc %❰r❱⸩
```
