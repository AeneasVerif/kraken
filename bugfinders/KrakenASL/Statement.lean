module

public import KrakenASL.Encodable
public import KrakenASL.Features
public import Kraken.AArch64.OmniSemantics

/-!
# What `KrakenASL` proves

Kraken gives each AArch64 instruction a meaning (`Instr.interp`). Arm publishes the architecture's
meaning as machine-readable pseudocode (ASL). `KrakenASL` translates Arm's ASL to Lean and proves
that the two agree, instruction by instruction. This file is the statement; it is meant to be read
by a person. Proofs are in `Proofs/`.

## The theorems, spelled out

`Proofs/Headline.lean` proves these two, in which every hypothesis is visible:

    theorem kraken_sound [Labels] (i : Instr) (hx : i.excluded = false)
        (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)       -- `i` occupies 4 bytes at `p`
        (e : Enc) (he : e ∈ encode i (·.interp! p))              -- `e` is `i`'s machine code there
        (s : MachineData) (σ : St)                               -- Kraken's state; the spec's state
        (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ)               -- environment; the states agree
        (hfeat : FeaturesOK e σ)                                 -- the processor can run `e`
        (post : MachineState → Prop)
        (hk : (Kraken.run i s p).All                             -- Kraken proves of `i`: it goes
          (fun st => Low st.pc.toBitVec ∧ post st)) :            --   on in user space, and `post`
        (Arm.run e σ).All                                        -- then every behaviour of the spec
          (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧          --   keeps the environment, and
            ∃ st', Rel st' σ' ∧ post st')                        --   agrees with a state in `post`;
          (fun _ => False)                                       --   none is a fault

    theorem kraken_complete [Labels] (i : Instr) (hx : i.excluded = false)
        (hp : imprecise i = false)
        ... the same setting, without `FeaturesOK` ...
        (hpre : CompletePre i s σ)                               -- see "Alignment" below
        (hs : (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False)) :
        (Kraken.run i s p).All (fun st => Low st.pc.toBitVec → post st)

`[Labels]` is Kraken's assignment of addresses to labels (`label?`); both theorems hold for every
one. `(·.interp! p)` is how the encoder values the instruction's constants: Kraken's own
`ConstExpr.interp!` at the placement `p`, under which a label is its address, a literal its value,
and `.` the address after the instruction (`p.upper`). So `e` is the machine code of `i` placed at
`p` in a program whose labels are those of `[Labels]`.

Soundness: whatever Kraken lets you prove about one execution of `i` that continues in user space
is true of every behaviour Arm's spec allows for `i`'s machine code, on every processor the spec
describes that implements the features `i`'s machine code needs (`FeaturesOK`; no instruction in
scope needs one yet), with every other set of features and every implementation-defined choice
(these are fields of the spec's state, `oracle_*`, and `σ` is arbitrary; a choice is therefore one
answer per question for the whole step, not one per use: `TRUST.md`), in the environment `Inv`,
with the modifications to the spec and the limits listed in "What is and is not claimed" below.
In particular the spec does not fault where Kraken proved something. Completeness is the converse:
Kraken leaves nothing undetermined, and reports no fault, where the spec determines the outcome and
execution continues in user space.

"Continues in user space" is `Low st.pc`: the next PC is below 2^55, so its top 9 bits are zero.
Both directions need it. With top-byte-ignore on, as Linux sets it, the spec continues a branch to
a tagged target (`BR`, `BLR`, `RET` through a register with a nonzero top byte) at the untagged
address, while Kraken's PC keeps the tag (`GAPS.md`, GAP-2; `ASL_FINDINGS.md`). An instruction
that falls through continues at `p.upper`, which the same condition covers.

`X.All post` reads "every outcome of `X` is a normal one satisfying `post`": for Kraken
(`Effects.All`) a fault or an unimplemented case satisfies nothing; for the spec (`Asl.Outcome.All`)
the second argument is what an ASL exception must satisfy (`False`: there is none), and a failure
of the model itself (a failed assertion, a function cut from the model) satisfies nothing.

## How the pieces are named

The two theorems above unfold these definitions, which the rest of the file gives in order:

- `Low`: a user-space address, at which an execution continues; `MemLow`: a memory all of whose
  bytes are at such addresses.
- `Inv`: the environment (a user process in AArch64 state, and those assumptions of `GAPS.md` that
  are clauses of `Inv`; the gaps that are not are listed in "What is and is not claimed").
- `Rel`: Kraken's state is the registers, flags, PC and memory of the spec's state, and Kraken's
  memory is in user space (`MemLow`).
- `FeaturesOK`: the processor implements the features the encoding's class needs (`Cls.requires`,
  `Features.lean`; none yet), a hypothesis of soundness about that encoding only.
- `CompletePre`: what completeness assumes of the state beyond the common setting, per instruction
  (today: `StackOK`, for a load or store through SP; see "Alignment" below).
- `SoundFor`, `CompleteFor`: the two statements for one encoding; `SoundWrtASL`, `CompleteWrtASL`:
  for every encoding and placement; `MatchesASL i`: both (completeness unless `imprecise i`).

and the headline theorems are

    theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i
    theorem scope_encoded : ScopeEncoded      -- what is in scope has an encoding: not vacuous
    theorem decode_covered : DecodeCovered    -- the word decodes only to classes proved for it
    theorem decode_unique_of_ne_nop : DecodeUniqueExceptNop  -- one class per word, but for NOP
    theorem witness_ok : Satisfiable          -- the hypotheses can be met
    theorem witness_tbi_ok : SatisfiableTBI   -- also with top-byte-ignore on, as on Linux
    theorem witness_linux_ok : SatisfiableLinux  -- also on a Linux host with VHE
    theorem witness_linux_guest_ok : SatisfiableLinuxGuest  -- and in a KVM guest
    theorem unpredictable_justified : UnpredictableJustified  -- Kraken runs, the spec may refuse
    theorem unpredictable_unsound [Labels] (i : Instr) (hu : i.unpredictable = true)
        (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode i (·.interp! p))
        (hp : p.upper = p.lower + 4) (hl : Low p.upper.toBitVec) :
        ¬ SoundFor i e p                      -- so Kraken is unsound on `unpredictable`
    theorem features_needed : FeaturesNeeded  -- each feature assumed is needed (none yet)
    theorem completePre_needed : CompletePreNeeded  -- completeness fails without `CompletePre`

## The environment, clause by clause

`Inv` (below) has three kinds of clause: (A) the kind of program, (B) how the OS configured the
processor, (C) the processor's implementation choices take values the spec allows. `GAPS.md` has more on
each.

| Clause | Kind | What it says | Evidence a real system meets it |
|---|---|---|---|
| `el0`, `aarch64`, `aa64` | A | a user process in AArch64 state (of `aa64`, only the FEAT_AA64EL0 conjunct is used by a proof, through `UsingAArch32` (the branches and the memory accesses); FEAT_AA64 and FEAT_AA64EL1 are kept to describe the processor fully, and follow from the architecture's rule that an exception level can use AArch64 only if the next higher one does) | what Kraken models |
| `legal`, `noStep` | A | not in an illegal state, not single-stepped (GAP-6); carried for honesty only: the step glue skips these checks, so no proof consumes the clauses, which are only re-established in the conclusion | a process not under a debugger |
| `addrTop` | A | the control registers agree with EL0 being AArch64: an address's top bit is 55 or 63 (top-byte-ignore on or off), not 31 (GAP-2) | every AArch64 process; on Linux 7.4-rc4 it is 55, as top-byte-ignore is on (`TCR_EL1.TBI0`, `arch/arm64/mm/proc.S:539`) |
| `noGcs` | B | no shadow stack (GAP-8) | Linux 7.4-rc4 enables it per thread, only on request (`prctl`; `gcs_set_el0_mode`) |
| `noAlignCheck` | B | misaligned accesses do not fault (GAP-9) | Linux 7.4-rc4 leaves `SCTLR_EL1.A` clear (`INIT_SCTLR_EL1_MMU_ON`) |
| `littleEndian` | B | user data is little-endian (GAP-11) | Linux 7.4-rc4 leaves `SCTLR_EL1.E0E` clear (`INIT_SCTLR_EL1_MMU_ON`) and sets it nowhere outside KVM |
| `noPointerCheck` | B | checked pointer arithmetic (FEAT_CPA2) is off, so an address is base plus offset (GAP-12) | Linux 7.4-rc4 never writes `SCTLR2_EL1`/`EL2` for the host; on a VHE host this also relies on firmware or reset values (GAP-12) |
| `noTagCheck` | B | MTE tag mismatches do not fault (GAP-13) | Linux 7.4-rc4 leaves `SCTLR_EL1.TCF0` zero unless the process opts in (`prctl`, `mte.c`) |
| `noSpe`, `noBrbe` | B | profiling and branch records are not enabled at EL0 (GAP-3) | Linux 7.4-rc4 enables them for EL0 only while perf profiles the process (`arm_spe_event_to_pmscr`, `branch_type_to_brbcr`) |
| `scaGranule` | C | the atomicity granule is 16 to 64 bytes, a multiple of 8 (GAPS.md, "Implementation choices") | at least 16 is the spec's own assertion; 64 and the multiple of 8 work around defects in the spec (`ASL_FINDINGS.md`, finding 1) |
| `devpage2` | C | the answer for a misaligned access split into bytes is one the spec allows (GAPS.md, "Implementation choices") | the spec's own assertion |
| `hcxEl2` | C | a processor with FEAT_HCX implements EL2 in AArch64 (GAPS.md, "Implementation choices") | a rule of Arm's feature model (`Features.json`) |

## What is and is not claimed

- **Scope.** The theorems quantify over the encodings of `i` (`encode`, `Encode.lean`), so they say
  nothing about an instruction the encoder does not encode. `Instr.inScope` lists the shapes it
  does (`RATCHET.md` has the table); `scope_encoded` proves that every one of them, with constants
  that fit, has an encoding. `Instr.excluded` and `imprecise`, below, list exceptions: `imprecise`
  is empty; `Instr.excluded` holds the branch, `ADR` and `ADRP` targets not in a form Kraken's
  parser produces, and the loads and stores the spec leaves CONSTRAINED UNPREDICTABLE
  (`Instr.unpredictable`).
- **The encoder is trusted** to give the machine code an assembler gives for the instruction as
  Kraken writes it. The proofs force each word to behave as Kraken says, and CI compares the words
  with GNU as and clang (`translate/check-encodings.py`); `TRUST.md` lists what else is trusted.
- **One instruction.** `Arm.run` is given the instruction; it does not fetch it from memory
  (`GAPS.md`, GAP-1). The conclusion re-establishes `Inv` and `Rel`, so steps compose, but no
  theorem here is about a whole program.
- **The environment** `Inv` leaves out configurations Kraken does not model (`GAPS.md`).
- **The spec is modified, and some limits are not clauses of `Inv`.** "The spec" above is Arm's ASL
  with hand-written replacements (`translate/asl/replacements.asl`, listed in `TRUST.md`): memory is
  Kraken's flat byte map (the replacement of `AArch64_MemSingle`: no address translation, a byte
  looked up by its full 64-bit address, an access through an address that is not `Low` is a model
  failure, an address Kraken does not map faults, and the replacement raises no other fault); the
  exception entry is replaced, so an exception ends the run without its
  routing or delivery being modelled; and there is no instruction fetch and no top-level loop
  (`Step.lean`). Some of what this leaves out is excluded by `Inv`; the following is not, and limits
  what the theorems say about a real processor (`GAPS.md`):
  - permissions and watchpoints (GAP-13): Kraken cannot represent read-only memory, so it proves
    that a store to a read-only page succeeds, where the processor faults;
  - fetch (GAP-1): instruction aborts, breakpoints, PC alignment faults and self-modifying code;
  - interrupts and asynchronous exceptions between instructions (GAP-5);
  - branch target identification (GAP-7): on a guarded page, an indirect branch to an instruction
    that is not a landing pad faults on hardware where the theorems say it runs;
  - the memory type (GAP-10): all memory is Normal memory, so the theorems cover a process whose
    data memory is Normal memory, not Device memory;
  - other agents writing memory (GAP-14): memory changes only through the instruction being run;
    another thread or core, DMA, or the kernel writing a shared mapping is outside the model.
- **User space.** Nothing is claimed about an execution that continues outside user space (`Low`),
  in particular after a branch to a tagged target, nor about a load or store through an address
  that is not `Low` (a tagged or kernel address). Kraken's memory has no top-byte-ignore: it looks
  a byte up by its full 64-bit address, and so does the replacement of the spec's memory access.
  So `Rel` requires every byte of Kraken's `dmem` to be at a `Low` address (`MemLow`): `dmem` holds
  no tagged alias of a byte, which Kraken would treat as a distinct byte (unsound with respect to
  hardware with top-byte-ignore on). And where such hardware succeeds through a tagged address,
  the model does not invent a fault: the replacement makes the access a model failure
  (`KrakenAddrCheck`), so it meets no theorem's conclusion. Kraken faults there (by `MemLow` the
  address is not mapped), so soundness holds; completeness says nothing, as its hypothesis about
  the spec fails. Kraken is imprecise there, and the theorems are silent (`GAPS.md`, GAP-2).
  `MemLow` is thus an obligation on Kraken's users too: Kraken places no constraint on `dmem`, so
  a verified program's memory preconditions must be at untagged user-space addresses, and programs
  that use tagged data pointers (HWASan, MTE heap tagging) are outside what can be verified today
  (Kraken issue #399).

## Alignment: two assumptions about how the OS configures the processor

Whether a misaligned memory access faults is not fixed by the architecture. The OS chooses it, with
bits of the system control register (`SCTLR_EL1`, or `SCTLR_EL2` when the OS runs at EL2 with VHE)
that a user process cannot change. Kraken builds in one choice, the one Linux makes (`SA0` set,
`A` clear: `INIT_SCTLR_EL1_MMU_ON` in Linux's `arch/arm64/include/asm/sysreg.h`), without saying
so. The theorems state it:

- **Data alignment (`A`), an assumption of both theorems** (`Inv.noAlignCheck`, `GAPS.md` GAP-9).
  With `A` set, a load or store to an address that is not a multiple of its size faults. Kraken
  never faults on such an access, so on a system with `A` set Kraken is **unsound**: it proves
  things about loads that do not complete. The theorems therefore assume alignment checking is off
  for user code. On a system that turns it on, they say nothing about loads and stores.
- **Stack alignment (`SA0`), an assumption of completeness only, for loads and stores through SP**
  (`StackOK`, assumed through `CompletePre` by an instruction with `Instr.spBase`). With `SA0` set,
  a load or store whose base register is SP faults if SP is not a multiple of 16. Kraken always
  faults in that case. Soundness needs no assumption: it holds whether `SA0` is set or not, and in
  fact forces Kraken's fault, because a Kraken that carried on would be unsound where `SA0` is set.
  Completeness (Kraken reports no fault the spec does not raise) needs: SP is 16-byte aligned, or
  `SA0` is set. Where neither holds, Kraken faults but the processor would carry on: Kraken is
  incomplete there (it rejects such a program), never wrong. `completePre_needed` proves the
  assumption is needed for every such instruction; no other instruction makes it.

Both are checked against how a real OS behaves only by reading Linux's source: QEMU's user mode
does not model `SA0`, and no test here runs with `A` set. `GAPS.md` and `TRUST.md` say more.
-/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL

export Kraken (Labels label? label!)
open Spec

/-- A one-bit ASL value. -/
def bit (b : Bool) : Asl.Bits := ⟨1, if b then 1 else 0⟩

/-- A 64-bit ASL value. -/
def bits64 (v : BitVec 64) : Asl.Bits := ⟨64, v⟩

/-- A user-space address: below 2^55, so its top 9 bits are zero. The spec's computation of a
branch's next PC (`AArch64_BranchAddr`) leaves such an address unchanged whether top-byte-ignore is
on or off. Linux user addresses are below 2^52. -/
def Low (a : BitVec 64) : Prop := a.toNat < 2 ^ 55

/-- **Assumption: Kraken's data memory is in user space.** Every byte `m` maps is at a `Low`
address, so its top 9 bits are zero: `m` holds no address with a tag in its top byte and no kernel
address. Kraken's memory, and the replacement of the spec's memory access, look a byte up by its
full 64-bit address, with no top-byte-ignore; under this an address and a tagged alias of it are
never two distinct mapped bytes. A real process's memory map meets it (Linux user addresses are
below 2^52). It is a field of `Rel` (`Rel.memLow`), so both theorems assume it of the state before
the instruction and soundness re-establishes it after (`GAPS.md`, GAP-2).

It is also an **obligation on Kraken's users**, not only a fact about the environment: Kraken
itself places no constraint on `dmem`, so a program verified with Kraken must state its memory
preconditions at untagged user-space addresses for these theorems to apply. Programs that use
tagged data pointers (HWASan, MTE heap tagging) are outside what can be verified today (Kraken issue
#399, which covers the data side too). The bound is 2^55, not 2^56, to reuse the branch side's
`Low` and to exclude the kernel half of the address space as well; addresses in [2^52, 2^55), which
no real process maps, are allowed, like the other limits of a model without translation
(`GAPS.md`, GAP-13). -/
def MemLow (m : DataMem) : Prop := ∀ a, a ∈ m → Low a

/-! ## The environment a Kraken program runs in

`Inv σ` is what holds of the processor throughout. Each clause is an environment assumption. None
of them is about the program, and no user-mode instruction in scope changes them. The features and
implementation-defined choices are otherwise unconstrained. The clauses are of three kinds (the
table in "The environment, clause by clause" at the top of this file lists them):

- **(A) The kind of program:** a user process (EL0) in AArch64 state.
- **(B) How the OS configured the processor:** choices a user process cannot change. Each cites
  the setting Linux 7.4-rc4 makes as evidence that real systems meet it; the statement does not assume
  Linux.
- **(C) The processor's implementation choices take values the spec allows:** the translated spec
  leaves each implementation choice free (an `oracle_*` field of the state); these clauses restrict
  two of them to the values Arm's spec asserts, or, where the spec itself is defective, to the values
  it can run with, and restrict the set of features implemented by a rule of Arm's feature model.

Several clauses are stated with the spec's own functions, as what they compute depends on the
configuration in ways (the translation regime of EL0, the extensions implemented) that a list of
register bits would have to restate. Each is required of every state with the same configuration
(`St.fixed`, below), so it is about the configuration, not the rest of the state.

The widths of the system registers are fixed by the type `St`: each register Arm declares `n` bits
wide (`SCR_EL3`, `HCRX_EL2`, `SCTLR_EL1`, `TCR_EL1`, ...) is a field of type `BitVec n`. The
theorems therefore quantify only over states where each such register has its declared width, and
the clauses constrain only the values of register bits (`bugfinders/KrakenASL/TRUST.md`, "Typed registers"). -/

/-- What no instruction in scope changes: the processor's configuration, which the clauses of `Inv`
read, so that a step keeps them. The control registers are those that the spec reads to decide
`AddrTopOK`, `NoGcs`, `NoAlignCheck`, `LittleEndian`, `NoPointerCheck`, `NoTagCheckFaults`, `NoSpe`,
`NoBrbe` and `StackAlignChecked` (`EDSCR` for whether the processor is halted in debug state; the
profiling and branch-record controls for `NoSpe` and `NoBrbe`); the implementation choices are
the features and those `ScaGranuleOK` and `Devpage2OK` constrain. -/
def _root_.KrakenASL.Spec.St.fixed (σ : St) :=
  (σ.PSTATE.EL, σ.PSTATE.nRW, σ.PSTATE.IL, σ.PSTATE.SS, σ.oracle_IsFeatureImplemented,
    (σ._SCR, σ._SCR_EL3, σ._HCR_EL2, σ._HCRX_EL2), (σ._TCR_EL1, σ._TCR_EL2, σ._TCR_EL3),
    σ._GCSCRE0_EL1, (σ._SCTLR_EL1, σ._SCTLR_EL2),
    (σ._MDCR_EL2, σ._MDCR_EL3, σ._PMBLIMITR_EL1, (σ._PMBSR_EL1, σ._PMBSR_EL2, σ._PMBSR_EL3),
      (σ._PMSCR_EL1, σ._PMSCR_EL2), (σ._BRBCR_EL1, σ._BRBCR_EL2, σ._BRBFCR_EL1)),
    (σ._SCTLR2_EL1, σ._SCTLR2_EL2, σ._EDSCR, σ.oracle_ImpDefInt, σ.oracle_ConstrainUnpredictable))

/-- **What soundness keeps besides Kraken's state: everything else.** The spec state with the parts
an instruction in scope may change erased: the parts `Rel` relates to Kraken's state (the general
registers `_R`, `SP_EL0`, the PC, the flags `PSTATE.{N,Z,C,V}` and the memory) and the spec's
bookkeeping of the step, which Kraken does not model and no clause reads: `krakenBranched` (the
step glue's record that the instruction branched, `Step.lean`), `Branchtypetaken` (the type of the
last branch, read only by the exception and debug code the model leaves out), `BTypeNext` (the
`BTYPE` the next instruction will run with, set by `BR` and `BLR`; GAP-7) and
`SPESamplePreviousBranchAddressValid` (cleared by a branch when FEAT_SPE is implemented; GAP-3).
Soundness says the step leaves this unchanged (`σ'.frame = σ.frame` in `SoundFor`), so in-scope
instructions change nothing else: in particular not the SIMD and floating-point registers (`_Z`),
the other stack pointers, the other `PSTATE` fields, or any control register. It is written as an
update of `σ`, so a field a new translation adds to `St` is in the frame unless it is erased here.
`St.fixed`'s fields are in it too, which `St.fixed` already constrains. State the spec has but the
translated slice does not (`FPCR`, `FPSR`, `TPIDR_EL0`, the exclusive monitor) is not a field of
`St`, so nothing is said of it (`GAPS.md`, GAP-16). -/
def _root_.KrakenASL.Spec.St.frame (σ : St) : St :=
  { σ with
    «_R» := St.init.«_R», «_SP_EL0» := St.init.«_SP_EL0», «_PC» := St.init.«_PC», mem := ∅,
    PSTATE := { σ.PSTATE with
      N := St.init.PSTATE.N, Z := St.init.PSTATE.Z, C := St.init.PSTATE.C, V := St.init.PSTATE.V },
    krakenBranched := false, Branchtypetaken := St.init.Branchtypetaken,
    BTypeNext := St.init.BTypeNext,
    SPESamplePreviousBranchAddressValid := St.init.SPESamplePreviousBranchAddressValid }

/-! ### (A) The kind of program -/

/-- EL0's addresses are AArch64 addresses: the spec's `AddrTop`, the top bit of an address, is 55
(top-byte-ignore on) or 63 (off) for every 64-bit address, instruction or data, in every state with
`σ`'s configuration. `AddrTop` is 31 exactly when EL0's translation regime is AArch32, so this is a
consistency condition rather than a choice of the OS: the control registers agree with EL0 being
AArch64 (`Inv.aarch64`), and it holds on every processor running an AArch64 process at EL0. It is
stated with the spec's function because which registers decide it depends on the configuration
(`GAPS.md`, GAP-2). On Linux the value is 55: Linux 7.4-rc4 turns top-byte-ignore on for EL0, for
instruction and data addresses alike (`TCR_EL1.TBI0` set, `TBID0` clear,
`arch/arm64/mm/proc.S:539`). The theorems do not assume it off: where it matters, at a branch, they
ask that execution continue at a `Low` address instead. -/
def AddrTopOK (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → ∀ (a : Asl.Bits) (instr : Bool), a.w = 64 →
    ∃ n, (n = 55 ∨ n = 63) ∧ (AddrTop a instr ⟨2, 0⟩).run σ' = .ok (n, σ')

/-! ### (B) How the OS configured the processor -/

/-- The Guarded Control Stack is not enabled at EL0 (`GCSPCREnabled`), in every state with `σ`'s
configuration: calls and returns do not push to or check a shadow stack in memory. -/
def NoGcs (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → (GCSPCREnabled ⟨2, 0⟩).run σ' = .ok (false, σ')

/-- **Assumption: the OS does not make misaligned data accesses fault** (see "Alignment" at the top
of this file). The spec's `AlignmentEnforced` (the `A` bit of the system control register of EL0's
translation regime) is false, in every state with `σ`'s configuration. Without it Kraken would be
unsound: Kraken lets a load or store use any address, but with `A` set an access that is not
aligned to its size faults. Linux leaves `A` clear for user processes. -/
def NoAlignCheck (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → AlignmentEnforced.run σ' = .ok (false, σ')

/-- **Assumption: data is little-endian.** The spec's `BigEndian` is false for ordinary loads and
stores at EL0 (the `E0E` bit of the system control register of EL0's translation regime is clear),
in every state with `σ`'s configuration. Kraken's memory is little-endian, so on a big-endian system
it would be unsound for every load and store wider than a byte. This is about the endianness of
user data (`E0E`), not of the kernel. Linux 7.4-rc4 leaves `E0E` clear (`INIT_SCTLR_EL1_MMU_ON` in
`arch/arm64/include/asm/sysreg.h`) and sets it nowhere outside KVM; its big-endian kernel support was
removed for 7.4 (commit 134b0fbc5c24). -/
def LittleEndian (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → (BigEndian .AccessType_GPR).run σ' = .ok (false, σ')

/-- **Assumption: checked pointer arithmetic is off at EL0.** The spec's `EffectiveCPTA` for EL0 is
0, in every state with `σ`'s configuration. With it on (FEAT_CPA2), an address computation that
changes an address's top byte replaces the result by a deliberately invalid ("poisoned") address,
which faults if used, rather than base plus offset (and a load or store with writeback writes it to
the base register); Kraken's address is always base plus offset. With it off, the implementation's
choice whether to make the same check when the spec splits a misaligned access into bytes
(`AddressIncrement`, `Unpredictable_CPACHECK`) makes no difference, so that choice needs no
assumption. Evidence: Linux 7.4-rc4 never writes `SCTLR2_EL1` or `SCTLR2_EL2` for the host (only
under `arch/arm64/kvm/`). On a host without VHE, EL0's `SCTLR2` controls also need
`HCRX_EL2.SCTLR2En`, which `el2_setup.h` does not set. On a VHE host they need only
`SCR_EL3.SCTLR2En`, so there the evidence is that firmware or reset leaves `SCTLR2_EL2` zero, which
is not checked here (GAP-12). -/
def NoPointerCheck (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → (EffectiveCPTA ⟨2, 0⟩).run σ' = .ok (⟨1, 0⟩, σ')

/-- **Assumption: MTE tag mismatches do not fault at EL0.** The OS selects what a tag mismatch
does with the `TCF0` field of EL0's system control register (`SCTLR_EL1`, or `SCTLR_EL2` on a VHE
host). This says that field selects no tag-check faults: the spec's `AArch64_EffectiveTCF` for EL0 is
`TCFType_Ignore` in every state with `σ`'s configuration. It is required for reads and for writes
separately because the asymmetric mode faults on reads only. Kraken never faults on a tag mismatch,
so it would be unsound for a process with synchronous, asynchronous or asymmetric tag checking.

The replacement of the spec's memory access enforces this: it keeps a stand-in for the spec's tag
check (`KrakenTagCheck` in `translate/asl/replacements.asl`), under which an access whose encoding
permits tag checking (`accdesc.tagchecked`) while this does not hold is a model failure. The
stand-in ignores everything else that decides whether an access is tag checked, so this clause is
the only assumption about MTE. Like `NoPointerCheck`, the clause also excludes a configuration
irrelevant to Linux: Secure EL0 under an AArch32 EL3, where the spec's function is not defined.

Evidence: Linux 7.4-rc4 enables MTE for EL0 (`SCTLR_EL1.ATA0`, `cpufeature.c`) but leaves `TCF0`
zero unless the process opts in with `prctl` (`mte.c`); on a VHE host it writes `SCTLR_EL2.TCF0`
through the `SCTLR_EL1` name. -/
def NoTagCheckFaults (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → ∀ read : Bool,
    (AArch64_EffectiveTCF ⟨2, 0⟩ read).run σ' = .ok (.TCFType_Ignore, σ')

/-- **Assumption: statistical profiling is not enabled at EL0.** The spec's
`StatisticalProfilingEnabled` (for the current exception level, EL0) is false, in every state with
`σ`'s configuration. The Statistical Profiling Extension may be implemented; with profiling enabled
a branch would record its target in a profiling sample, which is outside Kraken's state. With it
not enabled a taken branch only clears the spec's record that the previous branch's address is
valid (`SPESamplePreviousBranchAddressValid`, which `Rel` does not relate). Evidence: Linux 7.4-rc4
sets `PMSCR_EL1.E0SPE` only for a perf event that profiles user code
(`drivers/perf/arm_spe_pmu.c`, `arm_spe_event_to_pmscr`), so a process not being profiled meets
it (GAP-3). -/
def NoSpe (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → StatisticalProfilingEnabled.run σ' = .ok (false, σ')

/-- **Assumption: branch records are not enabled at EL0.** The spec's `BranchRecordAllowed` for EL0
is false, in every state with `σ`'s configuration. The Branch Record Buffer Extension may be
implemented; with records enabled a branch would be recorded in the buffer, which is outside
Kraken's state. With them not enabled a branch does nothing more. Evidence: Linux 7.4-rc4 sets
`BRBCR_ELx.E0BRE` only for a perf event that samples user branches (`drivers/perf/arm_brbe.c`,
`branch_type_to_brbcr`), so a process not being profiled meets it (GAP-3). -/
def NoBrbe (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → (BranchRecordAllowed ⟨2, 0⟩).run σ' = .ok (false, σ')

/-! ### (C) The processor's implementation choices take values the spec allows -/

/-- **The implementation's single-copy-atomicity granule is 16 to 64 bytes, a multiple of 8.**
The spec's implementation-defined "Aligned quantity for atomic access", read on every load and store
by a processor with FEAT_LSE2. At least 16 is the spec's own assertion. At most 64 **works around a
defect in Arm's spec** (`ASL_FINDINGS.md`, finding 1): `AllInAlignedQuantity` converts this byte
count to `AddressSize`, which is `integer{3..64}`, a dynamic error above 64, although the spec's
assertion allows up to 4096. Without the bound every load and store would be a model failure on
such a processor. A multiple of 8 **works around a second defect** (same finding): the spec's
single-copy-atomic read and write assert that the access lies in one granule, yet `Mem` makes an
8-byte such access whenever the address is 8-aligned, so with any other granule (20, say) an
aligned `LDR X` that straddles a granule boundary fails Arm's own assertion. Not read without
FEAT_LSE2. -/
def ScaGranuleOK (σ : St) : Prop :=
  16 ≤ σ.oracle_ImpDefInt "Aligned quantity for atomic access" ∧
    σ.oracle_ImpDefInt "Aligned quantity for atomic access" ≤ 64 ∧
    σ.oracle_ImpDefInt "Aligned quantity for atomic access" % 8 = 0

/-- **The implementation's answer for a misaligned access split into bytes is one the spec
allows.** The spec asks the implementation (`ConstrainUnpredictable`, `Unpredictable_DEVPAGE2`)
whether such an access may fault if it is to Device memory, on every misaligned access it splits
into bytes, and asserts that the answer is a fault or none: a processor obeys the architecture. The
answer is irrelevant to Kraken: all of Kraken's memory is Normal memory (`GAPS.md`, GAP-10), for
which the replacement of the spec's memory access ignores it. -/
def Devpage2OK (σ : St) : Prop :=
  σ.oracle_ConstrainUnpredictable .Unpredictable_DEVPAGE2 = .Constraint_FAULT ∨
    σ.oracle_ConstrainUnpredictable .Unpredictable_DEVPAGE2 = .Constraint_NONE

/-- **A processor with FEAT_HCX implements EL2 in AArch64.** A rule of Arm's feature model, the
constraint `(FEAT_AA64 && FEAT_HCX) ==> FEAT_AA64EL2` of FEAT_HCX in `Features.json` ("When
FEAT_AA64 and FEAT_HCX are implemented, FEAT_AA64EL2 is implemented."). The spec leaves the set of
features free (`oracle_IsFeatureImplemented`) and does not impose its feature model's rules. DSB
needs this one: with FEAT_XS, DSB at EL0 computes its nXS qualifier through `IsHCRXEL2Enabled`,
which, once it has checked FEAT_HCX, asks `ELUsingAArch32(EL2)` before checking that EL2 exists;
that query asserts `HaveEL(EL2)` (`ELStateUsingAArch32K`). Only this rule of Arm's feature model is
assumed; the theorems hold for every other combination of features, including ones the model
forbids. -/
def HcxEl2 (σ : St) : Prop :=
  σ.oracle_IsFeatureImplemented .FEAT_AA64 = true →
    σ.oracle_IsFeatureImplemented .FEAT_HCX = true →
    σ.oracle_IsFeatureImplemented .FEAT_AA64EL2 = true

structure Inv (σ : St) : Prop where
  -- (A) The kind of program.
  /-- User mode: EL0. -/
  el0 : σ.PSTATE.EL = ⟨2, 0⟩
  /-- AArch64 state. -/
  aarch64 : σ.PSTATE.nRW = ⟨1, 0⟩
  /-- The processor implements AArch64 at EL0 and EL1. Only the FEAT_AA64EL0 conjunct is used by a
  proof, through `UsingAArch32` (the branches and the memory accesses); FEAT_AA64 and FEAT_AA64EL1
  are kept so that the clause describes the processor fully, and follow from the architecture's
  rule that an exception level can use AArch64 only if the next higher one does. -/
  aa64 : σ.oracle_IsFeatureImplemented .FEAT_AA64 = true ∧
    σ.oracle_IsFeatureImplemented .FEAT_AA64EL0 = true ∧
    σ.oracle_IsFeatureImplemented .FEAT_AA64EL1 = true
  /-- The processor is not in an illegal state (`PSTATE.IL`). The step glue does not make the
  illegal-state check the architecture makes before each instruction, so it is assumed away
  (`GAPS.md`, GAP-6). -/
  legal : σ.PSTATE.IL = ⟨1, 0⟩
  /-- Software step is not active (`PSTATE.SS`). The step glue does not model the software-step
  state machine, so it is assumed away (`GAPS.md`, GAP-6). This clause and `legal` are carried for
  honesty: as the glue skips both checks, no proof consumes them; they are only re-established in
  the conclusion. -/
  noStep : σ.PSTATE.SS = ⟨1, 0⟩
  /-- The control registers agree with EL0 being AArch64: addresses are AArch64 addresses, with
  top-byte-ignore on or off (`AddrTopOK`, `GAPS.md`, GAP-2). -/
  addrTop : AddrTopOK σ
  -- (B) How the OS configured the processor.
  /-- No shadow stack: its memory and faults are outside Kraken's state (`NoGcs`, `GAPS.md`). -/
  noGcs : NoGcs σ
  /-- Misaligned data accesses do not fault (`NoAlignCheck`, `GAPS.md`, GAP-9). Needed for
  soundness of every load and store. -/
  noAlignCheck : NoAlignCheck σ
  /-- Data is little-endian (`LittleEndian`, `GAPS.md`, GAP-11). Needed for soundness of every load
  and store wider than a byte. -/
  littleEndian : LittleEndian σ
  /-- An address is base plus offset (`NoPointerCheck`, `GAPS.md`, GAP-12). -/
  noPointerCheck : NoPointerCheck σ
  /-- MTE tag mismatches do not fault at EL0 (`NoTagCheckFaults`, `GAPS.md`, GAP-13). Needed
  for soundness of every load and store. -/
  noTagCheck : NoTagCheckFaults σ
  /-- Statistical profiling and branch records are not enabled at EL0: their effects (profiling
  records, branch records) are outside Kraken's state (`NoSpe`, `NoBrbe`, `GAPS.md`, GAP-3). -/
  noSpe : NoSpe σ
  noBrbe : NoBrbe σ
  -- (C) The processor's implementation choices take values the spec allows.
  /-- The atomicity granule is 16 to 64 bytes, a multiple of 8 (`ScaGranuleOK`; defects in Arm's
  spec, `ASL_FINDINGS.md`, finding 1). -/
  scaGranule : ScaGranuleOK σ
  /-- The answer for a misaligned access split into bytes is allowed (`Devpage2OK`). -/
  devpage2 : Devpage2OK σ
  /-- A processor with FEAT_HCX implements EL2 in AArch64 (`HcxEl2`, a rule of Arm's feature
  model). -/
  hcxEl2 : HcxEl2 σ

/-! ## Related states

`Rel st σ` says the spec state `σ` looks like Kraken's state `st`. Kraken's registers, flags, PC
and memory are a part of the processor; the rest of the spec state is unconstrained (subject to
`Inv`). At EL0 the stack pointer is `SP_EL0`. -/

structure Rel (st : MachineState) (σ : St) : Prop where
  gpr : ∀ r : XReg, σ._R r.num = bits64 (st.data.regs.getXReg r).toBitVec
  sp : σ._SP_EL0 = bits64 st.data.regs.SP.toBitVec
  n : σ.PSTATE.N = bit st.data.status.n
  z : σ.PSTATE.Z = bit st.data.status.z
  c : σ.PSTATE.C = bit st.data.status.c
  v : σ.PSTATE.V = bit st.data.status.v
  pc : σ._PC = bits64 st.pc.toBitVec
  /-- Kraken's data memory is the spec's memory: the bytes Kraken maps, at their virtual addresses
  (the replacement of `AArch64_MemSingle` reads and writes this map; an address not in it takes a
  translation fault). It records no permissions: a mapped byte can be read and written, even where
  the processor would fault on a write (`GAPS.md`, GAP-13). Addresses are full 64-bit values, which
  is faithful because they are untagged user-space addresses (`memLow`). -/
  mem : σ.mem = st.data.dmem
  /-- Kraken's data memory is in user space (`MemLow`): no byte is at a tagged or kernel address,
  where hardware with top-byte-ignore would read an untagged byte (`GAPS.md`, GAP-2). The
  replacement of the spec's memory access makes an access through an address that is not `Low` a
  model failure (`KrakenAddrCheck`), so under this field an access that Kraken lets succeed, which
  is to mapped bytes, never reaches that failure. -/
  memLow : MemLow st.data.dmem

/-! ## Decoding

The spec runs an instruction class on a word (`step`), and checks the word against the class's
encodings in Arm's XML. That the class is one Arm's decode tables give the word, is the following,
which `Proofs/Decode.lean` proves: every encoding in the XML that matches a word the encoder
produces belongs to a class the encoder gives that instruction with that word. -/

/-- Every encoding in Arm's XML that matches a word of `encode i` is one of the classes of an
encoding that `encode i` gives with that word.

This replaces the earlier `DecodeUnique` (every matching encoding is one of `e`'s own class's),
which `NOP` cannot meet: its word is also an instance of the generic hint `HINT`, whose encoding
leaves the hint number free, and Arm's encoding index resolves the generic row to the specific
`NOP` row. Rather than trust a rule for which row wins, the encoder gives `NOP` both encodings
(`instr_nop` and `instr_hint` on the same word) and the theorems are proved for both, so whichever
class decodes the word, it is one proved. For every instruction except `NOP`,
`DecodeUniqueExceptNop` gives the earlier per-encoding uniqueness. A match honours Arm's
constraints on fields (`Encoding.matches`, with the exclusions read from the XML by
`translate/encodings.py`). -/
def DecodeCovered : Prop :=
  ∀ i val e, e ∈ encode i val → ∀ enc ∈ Encoding.all, enc.matches e.word →
    ∃ e' ∈ encode i val, e'.word = e.word ∧ enc.name ∈ e'.cls.encodings.map (·.name)

/-- For every instruction but `NOP`, its encoding's word has a single class: every encoding in
Arm's XML whose fixed bits the word has is one of the encoding's class's, without the exclusions
(the fixed bits alone, `mask` and `value`). So the exclusions matter only for `NOP` (whose word an
exclusion keeps out of the extended hints, `HINTE`). -/
def DecodeUniqueExceptNop : Prop :=
  ∀ i val e, e ∈ encode i val → (∀ w, i ≠ ⟨w, .NOP⟩) → ∀ enc ∈ Encoding.all,
    e.word &&& enc.mask = enc.value → enc.name ∈ e.cls.encodings.map (·.name)

/-! ## The theorem -/

/-- The processor of `σ` can run encoding `e`: it implements every feature `e`'s class needs
(`Cls.requires`, `Features.lean`). It reads only the features, which are part of `St.fixed`, so a
step that keeps `St.fixed` keeps it. No class in scope needs a feature, so today it holds of every
state. -/
def FeaturesOK (e : Enc) (σ : St) : Prop :=
  ∀ f ∈ e.cls.requires, σ.oracle_IsFeatureImplemented f = true

/-- One step of Kraken: `i` at `p`, falling through to `p.upper` or jumping. Defined here
(`KrakenASL.Kraken.run`), from Kraken's own `Instr.interp`; it is not a definition of Kraken's. -/
def Kraken.run [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp s p (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)

/-- The common starting point of soundness and completeness: Kraken runs `i` from data `s` at `p`,
a 4-byte instruction, and the spec runs from `σ`, in the environment (`Inv`), which looks like
Kraken's state (`Rel`, which also puts the PC at `p.lower`). -/
structure Setting (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  inv : Inv σ
  rel : Rel ⟨s, p.lower⟩ σ
  len : p.upper = p.lower + 4

/-- Soundness of Kraken's `i` with respect to one encoding `e`: whatever Kraken proves of
executions that continue in user space holds of the spec, on a processor that can run `e`
(`FeaturesOK`). If every outcome of `i` continues at a user-space address (`Low`) and satisfies
`post`, then every outcome the spec allows is fault-free and not a model failure, keeps `Inv`,
leaves `St.fixed` and `St.frame` alone, and is related to a state satisfying `post`.

The user-space condition is GAP-2. With top-byte-ignore on (as Linux sets it), the spec continues a
branch to a tagged target at the untagged address, while Kraken's PC keeps the tag, so without the
condition Kraken would prove false facts about the PC (Kraken issue #399). An instruction that
falls through continues at `p.upper`, which the same condition covers. -/
def SoundFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ (post : MachineState → Prop), Setting s p σ → FeaturesOK e σ →
    (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st) →
    (Arm.run e σ).All
      (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ σ'.frame = σ.frame ∧
          ∃ st', Rel st' σ' ∧ post st')
      (fun _ => False)

/-- Whatever Kraken proves about `i` holds of every behaviour Arm's spec allows, for any labels,
any address, and every encoding of `i` there. -/
def SoundWrtASL (i : Instr) : Prop :=
  ∀ (_ : Labels) (p : Std.Rco Int64) e, e ∈ encode i (·.interp! p) → SoundFor i e p

/-- The OS makes a load or store through a misaligned SP fault: the `SA0` bit of the system control
register that the spec's `CheckSPAlignment` reads at EL0 (`SCTLR_ELx`, the register of EL0's
translation regime) is set. Linux sets it. -/
def StackAlignChecked (σ : St) : Prop :=
  ∃ v : Asl.Bits, SCTLR_ELx.run σ = .ok (v, σ) ∧ v.v.getLsbD 4 = true

/-- **Assumption of completeness only: the stack is aligned, or the OS checks that it is** (see
"Alignment" at the top of this file). Kraken faults on every load or store whose base register is a
misaligned SP. The spec faults there only if `StackAlignChecked`; otherwise the access goes ahead.
So where SP is misaligned and the OS does not check, Kraken rejects what the processor runs, and
completeness cannot hold. Soundness needs no such assumption. -/
def StackOK (s : MachineData) (σ : St) : Prop :=
  s.regs.SP % 16 = 0 ∨ StackAlignChecked σ

/-- Whether `i` is a load or store whose base register is SP: the instructions for which Kraken
checks that SP is 16-byte aligned (`AddrExpr.checkSPAlignment`, `UnscaledAddrExpr.checkSPAlignment`
in Kraken's semantics). A literal load has no base register. -/
def _root_.Kraken.AArch64.Instr.spBase : Instr → Bool
  | ⟨_, .LDR _ (.addr a)⟩ | ⟨_, .LDRSW _ (.addr a)⟩ | ⟨_, .STR _ a⟩ | ⟨_, .LDP _ _ a⟩
  | ⟨_, .STP _ _ a⟩ | ⟨_, .LDPSW _ _ a⟩ | ⟨_, .LDRB _ a⟩ | ⟨_, .STRB _ a⟩ | ⟨_, .LDRSB _ a⟩
  | ⟨_, .LDRH _ a⟩ | ⟨_, .STRH _ a⟩ | ⟨_, .LDRSH _ a⟩ => isSP a.base
  | ⟨_, .LDUR _ a⟩ | ⟨_, .STUR _ a⟩ | ⟨_, .LDURB _ a⟩ | ⟨_, .STURB _ a⟩ | ⟨_, .LDURSB _ a⟩
  | ⟨_, .LDURH _ a⟩ | ⟨_, .STURH _ a⟩ | ⟨_, .LDURSH _ a⟩ | ⟨_, .LDURSW _ a⟩ => isSP a.base
  | _ => false
where
  isSP (b : RegOrSp .W64) : Bool :=
    match b.base with
    | .SP => true
    | _ => false

/-- **Assumptions of completeness, per instruction: everything completeness assumes of the state
beyond the common setting (`Setting`).** Kraken faults in some places where the processor may not,
because it does not model the configuration that decides; completeness cannot hold there, so for
each such instruction it assumes that the state is one where Kraken's fault agrees with the
processor. A processor feature that changed what an instruction does (rather than only whether it
decodes, which needs no assumption: see `CompleteFor`) would be assumed here too. Each instance
names its `GAPS.md` entry and the Kraken change that would remove it; `completePre_needed`
(`CompletePreNeeded`) proves each is needed, and `witness_ok` (`Satisfiable`) that all can be met
at once.

Today there is one instance: a load or store through SP (`Instr.spBase`) assumes `StackOK`
(`GAPS.md`, "Stack alignment"). Every other instruction assumes nothing. -/
def CompletePre (i : Instr) (s : MachineData) (σ : St) : Prop :=
  i.spBase = true → StackOK s σ

/-- The starting point of completeness for `i`: `Setting`, and `i`'s own assumption
(`CompletePre`). -/
structure CompleteSetting (i : Instr) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop
    extends Setting s p σ where
  pre : CompletePre i s σ

/-- Completeness of Kraken's `i` with respect to one encoding `e`, the converse of `SoundFor`: if
`post` holds of every Kraken state related to an outcome of the spec (and the spec neither faults
nor fails), then Kraken proves `post` of every outcome that continues in user space (`Low`), where
the state meets `i`'s own assumption (`CompletePre`).

It does not assume `FeaturesOK`, unlike `SoundFor` (and unlike KrakenSDM, whose completeness
assumes an instruction's features too). On a processor without a feature a class needs, the
class's decode raises, so the hypothesis about the spec is false and completeness holds with
nothing to assume: the proof of completeness for such a class shows that its features only gate
its decode. A feature that changed what a class does, rather than gating it, would have to be
assumed by completeness as well.

Unlike the x86-64 spec, which faults at a branch to a non-canonical address (so that there the
condition would be needed only for soundness), Arm's spec with top-byte-ignore on continues a
branch to a tagged target at the untagged address. Kraken's PC keeps the tag, so it is related to
no outcome of the spec, and the condition is needed here too (GAP-2). -/
def CompleteFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ (post : MachineState → Prop), CompleteSetting i s p σ →
    (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False) →
      (Kraken.run i s p).All (fun st => Low st.pc.toBitVec → post st)

/-- Kraken's `i` is as precise as Arm's spec, for every encoding of `i` and any labels. -/
def CompleteWrtASL (i : Instr) : Prop :=
  ∀ (_ : Labels) (p : Std.Rco Int64) e, e ∈ encode i (·.interp! p) → CompleteFor i e p

/-! ## Known imprecision

The ratchet: Kraken is sound for every covered instruction and complete for every covered
instruction except those listed here, each with a comment naming what Kraken leaves undefined that
the spec defines, and the Kraken change that would remove it. Divergence between real processors
and the spec is never a reason for an entry. -/

def imprecise : Instr → Bool
  | _ => false

def Imprecise (i : Instr) : Prop := imprecise i = true

/-! ## Excluded instructions

The headline `kraken_matches_asl` (`Proofs/Headline.lean`) holds for every instruction not listed
here. -/

/-- A branch or address target (`B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `ADR`, `ADRP`)
in a form Kraken's parser produces from text (`elabConst`, `Kraken/AArch64/Parser/Elab.lean`): a
literal (`b #8`, an offset to Kraken and to assemblers) or a label (`b L`, an address to both); and,
when `pgHi21` (for `ADRP`), the page of a label (`adrp x0, :pg_hi21:L`). The parser also builds
`:lo12:` and `:pg_hi21:` of a label for the other targets, which GNU as rejects or reads otherwise,
and never builds a sum or difference.

Every other target is excluded (`GAPS.md`, "Excluded instructions"; `ASL_FINDINGS.md`, finding 16;
Kraken issue: to be filed). Kraken reads such a target as an address
(`ConstExpr.evalBranchTarget`), and the encoder follows it (`branchOffset`), so the theorems hold of
it; but the word is not the one an assembler gives for Kraken's printed text. Assemblers read a
label-free expression as an offset
(`b (4 + 4)`: the instruction's address plus 8; to Kraken, the address 8), read a difference of
labels as an offset too when they can (GNU as: `b (M - L0)` with `M` 4 bytes after `L0` branches to
the instruction's address plus 4; Kraken: the address 4), and read `.` as the address of the
instruction, where Kraken's `.` is the address after it (`b (. + 8)`: the instruction plus 8 to GNU
as and clang, plus 12 to Kraken). A label plus a constant is an address to both, but the parser does
not produce it, so it is excluded too. -/
def _root_.Kraken.AArch64.ConstExpr.parserForm (pgHi21 : Bool) : ConstExpr → Bool
  | .int64 _ | .label _ => true
  | .pg_hi21 (.label _) => pgHi21
  | _ => false

/-- The base register `b` and the transfer register `r` have the same register number. Numbers are
compared across widths (`ldr w1, [x1], #4` overlaps), and SP as base never overlaps (the zero
register, number 31 too, is not SP). -/
def sameReg {w} (b : RegOrSp .W64) (r : RegOrZr w) : Bool :=
  match b.base, r.base with
  | .reg x, .reg y => x == y
  | _, _ => false

/-- Two transfer registers have the same register number, including both being the zero register. -/
def sameZr {w} (r1 r2 : RegOrZr w) : Bool := r1.base == r2.base

/-- Whether an address writes its base register back (pre- or post-indexed). -/
def _root_.Kraken.AArch64.AddrExpr.wback (a : AddrExpr) : Bool :=
  match a.off with
  | .imm ⟨_, some _⟩ => true
  | _ => false

/-- Loads and stores that Arm's spec leaves CONSTRAINED UNPREDICTABLE: a writeback form whose base
register (not SP) is also a transfer register, and a load pair whose two destinations are the same
register. The spec lets the implementation choose among several behaviours (for a load: no
writeback, an unknown base value, an Undefined Instruction exception, or no effect; for a store:
the original value stored, an unknown value stored, the exception, or no effect; for a load pair:
an unknown value, the exception, or no effect). Kraken gives one meaning, so it is unsound for them
(`GAPS.md`, "Excluded instructions"; Kraken issue #396). `unpredictable_justified` proves that, for
each of them that the encoder encodes, Kraken completes where an allowed choice makes the spec raise
the exception, so this list is no longer than it must be; every shape listed here is in
`Instr.inScope`. Kraken's parser rejects these shapes when the registers are concrete; a
program with antiquoted registers, or one built as a Lean term, can contain them. -/
def _root_.Kraken.AArch64.Instr.unpredictable : Instr → Bool
  | ⟨_, .LDR r (.addr a)⟩ | ⟨_, .STR r a⟩ | ⟨_, .LDRB r a⟩ | ⟨_, .STRB r a⟩ | ⟨_, .LDRSB r a⟩
  | ⟨_, .LDRH r a⟩ | ⟨_, .STRH r a⟩ | ⟨_, .LDRSH r a⟩ | ⟨_, .LDRSW r (.addr a)⟩ =>
    a.wback && sameReg a.base r
  | ⟨_, .STP r1 r2 a⟩ => a.wback && (sameReg a.base r1 || sameReg a.base r2)
  | ⟨_, .LDP r1 r2 a⟩ | ⟨_, .LDPSW r1 r2 a⟩ =>
    (a.wback && (sameReg a.base r1 || sameReg a.base r2)) || sameZr r1 r2
  | _ => false

/-- Instructions the encoder accepts for which no theorem is claimed, because Kraken is unsound for
them (`Instr.unpredictable`), or because the encoder's word for them is not what an assembler makes
of Kraken's text (the branch and address targets not in `ConstExpr.parserForm`). Each entry needs a
comment naming its `GAPS.md` entry and the Kraken issue that would remove it (Kraken issue #396 for
`Instr.unpredictable`; for the branch targets, "Kraken issue: to be filed"), and review by
a person. Removing an entry
makes the headline stronger, and the build then fails until that instruction's proof exists. -/
def _root_.Kraken.AArch64.Instr.excluded : Instr → Bool
  | ⟨_, .B t⟩ | ⟨_, .BL t⟩ | ⟨_, .B_cond _ t⟩ | ⟨_, .CBZ _ t⟩ | ⟨_, .CBNZ _ t⟩
  | ⟨_, .TBZ _ _ t⟩ | ⟨_, .TBNZ _ _ t⟩ | ⟨_, .ADR _ t⟩ => !t.parserForm false
  | ⟨_, .ADRP _ t⟩ => !t.parserForm true
  | i => i.unpredictable

/-- The per-instruction headline: Kraken's semantics of `i` agree with Arm's spec, up to `Rel` and
the listed imprecision.

This quantifies over the encodings of `i`, so for an instruction the encoder does not encode
(outside `Instr.inScope`, or with a constant that does not fit, `Instr.isEncodable`) it holds
vacuously. To know what is claimed, read `Instr.inScope` (`Encodable.lean`). -/
def MatchesASL (i : Instr) : Prop :=
  SoundWrtASL i ∧ (¬ Imprecise i → CompleteWrtASL i)

/-- The encoder covers its scope: `i` has an encoding exactly when it is in scope (`Instr.inScope`)
and its constants fit their fields (`Instr.isEncodable`). So `MatchesASL i` is not vacuous for such
an `i`. Proved in `Proofs/Headline.lean` (`scope_encoded`). -/
def ScopeEncoded : Prop :=
  ∀ (i : Instr) (val : ConstExpr → Int64), encode i val ≠ [] ↔ (i.inScope && i.isEncodable val) = true

/-- The hypotheses about states can be met: for every Kraken state whose memory is in user space
(`MemLow`, which `Rel` requires) and every 4-byte placement there is a spec state meeting every
hypothesis of `SoundFor` and `CompleteFor`, for every encoding and every instruction at once (one
processor runs a whole program): `Setting`, `FeaturesOK` of every encoding, and `CompletePre` of
every instruction, even where SP is misaligned: the witness checks stack alignment, as Linux does.
Proved in `Proofs/Headline.lean` (`witness_ok`). -/
def Satisfiable : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64), MemLow s.dmem → p.upper = p.lower + 4 →
    ∃ σ, (Setting s p σ ∧ ∀ i, CompletePre i s σ) ∧ ∀ e, FeaturesOK e σ

/-- The hypotheses can also be met with top-byte-ignore on, as on Linux: the spec state of
`Satisfiable` (for a Kraken state whose memory is in user space, `MemLow`) can be one whose
`AddrTop` is 55 for every user-space address (bit 55 clear), instruction or data, with
`TCR_EL1.TBI0` set as Linux sets it. So allowing top-byte-ignore
(`AddrTopOK`) does not leave the theorems vacuous for such processors. Proved in
`Proofs/Headline.lean` (`witness_tbi_ok`). -/
def SatisfiableTBI : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64), MemLow s.dmem → p.upper = p.lower + 4 →
    ∃ σ, ((Setting s p σ ∧ ∀ i, CompletePre i s σ) ∧ ∀ e, FeaturesOK e σ) ∧
      ∀ (a : Asl.Bits) (instr : Bool), a.w = 64 → a.v.getLsbD 55 = false →
        (AddrTop a instr ⟨2, 0⟩).run σ = .ok (55, σ)

/-! ### The hypotheses on a Linux host and in a KVM guest

`Satisfiable` and `SatisfiableTBI` use a bare processor (AArch64 at EL0 and EL1, nothing else).
The two statements below show that the clauses of `Inv` can also be met, jointly, on a processor
with EL2, EL3 and the features of a recent core, configured as Linux 7.4-rc4, its KVM and firmware
configure it: once on the host, with EL0 in EL2's host regime (VHE), and once in a guest, with EL0
in the EL1&0 regime. Each pins the configuration it claims; `Proofs/Headline.lean`
(`witnessLinux`) gives every register value with its source. Each implies `SatisfiableTBI`
(`satisfiableTBI_of_linux`, `satisfiableTBI_of_linuxGuest`). -/

/-! Bit positions, from Arm's register descriptions, of the register fields the two statements
below pin. -/
namespace Bit
/-- `HCR_EL2.E2H`: EL2 hosts an operating system (FEAT_VHE). -/
abbrev HCR_E2H : Nat := 34
/-- `HCR_EL2.TGE`: EL0 runs in EL2's translation regime (with `E2H`, as user space of the host). -/
abbrev HCR_TGE : Nat := 27
/-- `SCR_EL3.NS`: the exception levels below EL3 are in the Non-secure state. -/
abbrev SCR_NS : Nat := 0
/-- `SCTLR_ELx.SA0`: a load or store at EL0 through a misaligned SP faults. -/
abbrev SCTLR_SA0 : Nat := 4
/-- `SCTLR_ELx.A`: a misaligned data access faults. -/
abbrev SCTLR_A : Nat := 1
/-- `SCTLR_ELx.E0E`: data accesses at EL0 are big-endian. -/
abbrev SCTLR_E0E : Nat := 24
/-- `TCR_ELx.TBI0`: the top byte of a lower-range (user) address is ignored. -/
abbrev TCR_TBI0 : Nat := 37
end Bit

/-- The features both Linux statements require: AArch64 EL2 and EL3, Secure EL2, FEAT_VHE,
FEAT_LSE2, FEAT_MTE2, FEAT_HCX, FEAT_XS, FEAT_GCS, FEAT_SPE, FEAT_BRBE, FEAT_CPA2, FEAT_PAuth and
FEAT_SCTLR2. -/
def linuxRequiredFeatures : List Feature :=
  [.FEAT_AA64EL2, .FEAT_AA64EL3, .FEAT_SEL2, .FEAT_VHE, .FEAT_LSE2, .FEAT_MTE2, .FEAT_HCX, .FEAT_XS,
    .FEAT_GCS, .FEAT_SPE, .FEAT_BRBE, .FEAT_CPA2, .FEAT_PAuth, .FEAT_SCTLR2]

/-- The hypotheses can be met on a Linux host: for every Kraken state whose memory is in user space
(`MemLow`) and every 4-byte placement there is a spec state meeting every hypothesis, as in
`Satisfiable`, on a processor that implements `linuxRequiredFeatures`, with `HCR_EL2.E2H` and
`HCR_EL2.TGE` set (EL0 is user space of a VHE host) and `SCR_EL3.NS` set. EL0's system control
register is `SCTLR_EL2`, with `SA0` set and `A` and `E0E` clear, as Linux sets it.
`TCR_EL2.TBI0` is set, the atomicity granule is 16 bytes, and `AddrTop` is 55 for every
user-space address (bit 55 clear), instruction or data. Proved in `Proofs/Headline.lean`
(`witness_linux_ok`). -/
def SatisfiableLinux : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64), MemLow s.dmem → p.upper = p.lower + 4 →
    ∃ σ, ((Setting s p σ ∧ ∀ i, CompletePre i s σ) ∧ ∀ e, FeaturesOK e σ) ∧
      linuxRequiredFeatures.all σ.oracle_IsFeatureImplemented = true ∧
      σ._HCR_EL2.getLsbD Bit.HCR_E2H = true ∧ σ._HCR_EL2.getLsbD Bit.HCR_TGE = true ∧
      σ._SCR_EL3.getLsbD Bit.SCR_NS = true ∧
      SCTLR_ELx.run σ = .ok (⟨64, σ._SCTLR_EL2⟩, σ) ∧
      σ._SCTLR_EL2.getLsbD Bit.SCTLR_SA0 = true ∧ σ._SCTLR_EL2.getLsbD Bit.SCTLR_A = false ∧
      σ._SCTLR_EL2.getLsbD Bit.SCTLR_E0E = false ∧ σ._TCR_EL2.getLsbD Bit.TCR_TBI0 = true ∧
      σ.oracle_ImpDefInt "Aligned quantity for atomic access" = 16 ∧
      ∀ (a : Asl.Bits) (instr : Bool), a.w = 64 → a.v.getLsbD 55 = false →
        (AddrTop a instr ⟨2, 0⟩).run σ = .ok (55, σ)

/-- The hypotheses can be met in a KVM guest: as `SatisfiableLinux`, but with `HCR_EL2.TGE`
clear, as while a guest runs (EL0 is user space of the guest, in the EL1&0 regime). EL0's system
control register is `SCTLR_EL1`, with `SA0` set and `A` and `E0E` clear, and `TCR_EL1.TBI0` is
set, as the guest's Linux sets them. Proved in `Proofs/Headline.lean`
(`witness_linux_guest_ok`). -/
def SatisfiableLinuxGuest : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64), MemLow s.dmem → p.upper = p.lower + 4 →
    ∃ σ, ((Setting s p σ ∧ ∀ i, CompletePre i s σ) ∧ ∀ e, FeaturesOK e σ) ∧
      linuxRequiredFeatures.all σ.oracle_IsFeatureImplemented = true ∧
      σ._HCR_EL2.getLsbD Bit.HCR_TGE = false ∧ σ._SCR_EL3.getLsbD Bit.SCR_NS = true ∧
      SCTLR_ELx.run σ = .ok (⟨64, σ._SCTLR_EL1⟩, σ) ∧
      σ._SCTLR_EL1.getLsbD Bit.SCTLR_SA0 = true ∧ σ._SCTLR_EL1.getLsbD Bit.SCTLR_A = false ∧
      σ._SCTLR_EL1.getLsbD Bit.SCTLR_E0E = false ∧ σ._TCR_EL1.getLsbD Bit.TCR_TBI0 = true ∧
      σ.oracle_ImpDefInt "Aligned quantity for atomic access" = 16 ∧
      ∀ (a : Asl.Bits) (instr : Bool), a.w = 64 → a.v.getLsbD 55 = false →
        (AddrTop a instr ⟨2, 0⟩).run σ = .ok (55, σ)

/-- An Undefined Instruction exception: the spec reports one as an exception whose type is
`Exception_Uncategorized` (the exception class for instructions the processor does not execute). -/
def IsUndefined (x : Exn) : Prop :=
  ∃ k, x = .KrakenException k ∧ k.exc.exceptype = .Exception_Uncategorized

/-- Kraken is unsound for every instruction of `Instr.unpredictable` the encoder encodes: for every
encoding and placement there are a Kraken state and a spec state meeting every hypothesis of
`SoundFor` and `CompleteFor` (`CompleteSetting` of the instruction, `FeaturesOK`) from which Kraken runs on to the next
instruction (every outcome is a normal one, at `p.upper`), while every behaviour of the spec is an
Undefined Instruction exception. The Kraken state's memory is in user space (`MemLow`, part of
`CompleteSetting`). The spec state is the one of `witness_ok` with the implementation's choices for
these shapes (`Unpredictable_WBOVERLAPLD`, `Unpredictable_WBOVERLAPST`, `Unpredictable_LDPOVERLAP`)
set to the exception, which the spec's own assertion allows. So no theorem can be claimed for them.
Proved in `Proofs/Headline.lean` (`unpredictable_justified`, and `unpredictable_unsound`: `SoundFor`
fails at every user-space placement, where `p.upper` is `Low`). -/
def UnpredictableJustified : Prop :=
  ∀ (i : Instr), i.unpredictable = true → ∀ (_ : Labels) (p : Std.Rco Int64) e,
    e ∈ encode i (·.interp! p) → p.upper = p.lower + 4 →
      ∃ s σ, (CompleteSetting i s p σ ∧ FeaturesOK e σ) ∧
        (Kraken.run i s p).All (fun st => st.pc = p.upper) ∧
        (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x)

/-- Each feature an encoding's class needs is needed for soundness: for every encoding of an
instruction the headline covers, every user-space placement (the next instruction's address is
`Low`; elsewhere Kraken proves nothing of an instruction that falls through, so there is nothing
to contradict), and every feature `f` its class needs, there are a Kraken state and a spec state
meeting every other hypothesis of `SoundFor` (on a processor that implements every other feature
of the class but not `f`), from which Kraken runs on to a user-space address while every behaviour
of the spec is an Undefined Instruction exception. So the spec refuses the instruction there; a
spec run that fails for another reason (a cut, an assertion) does not count. So `Cls.requires`
assumes no feature soundness does not need, and an entry naming one fails the build. **Vacuous
while `Cls.requires` is empty**, as it is: no class in scope needs a feature. Proved in
`Proofs/Headline.lean` (`features_needed`; `features_needed_unsound` derives that `SoundFor`
fails without the feature). -/
def FeaturesNeeded : Prop :=
  ∀ (i : Instr), i.excluded = false → ∀ (_ : Labels) (p : Std.Rco Int64) e,
    e ∈ encode i (·.interp! p) → p.upper = p.lower + 4 → Low p.upper.toBitVec →
    ∀ f ∈ e.cls.requires,
      ∃ (s : MachineData) (σ : St), Setting s p σ ∧
        σ.oracle_IsFeatureImplemented f = false ∧
        (∀ g ∈ e.cls.requires, g ≠ f → σ.oracle_IsFeatureImplemented g = true) ∧
        (Kraken.run i s p).All (fun st => Low st.pc.toBitVec) ∧
        (Arm.run e σ).All (fun _ => False) (fun (x, _) => IsUndefined x)

/-- Completeness's per-instruction assumption is needed wherever it is made: for every instruction
the headline covers, every encoding and every placement where `CompletePre` can fail (today, the
instructions with `Instr.spBase`; for every other instruction it is `True`, and this says nothing),
there are a Kraken state and a spec state meeting every hypothesis of `CompleteFor` but
`CompletePre` (and `FeaturesOK`), from which every behaviour of the spec is a normal one, while
Kraken faults. So completeness without the assumption is false for each of them. It does not say
that completeness fails in every state outside `CompletePre`, which is not true (where the memory
is not mapped both fault). Proved in `Proofs/Headline.lean` (`completePre_needed`). -/
def CompletePreNeeded : Prop :=
  ∀ (i : Instr), i.excluded = false → ∀ (_ : Labels) (p : Std.Rco Int64) e,
    e ∈ encode i (·.interp! p) → p.upper = p.lower + 4 →
      (∃ s σ, Setting s p σ ∧ ¬ CompletePre i s σ) →
      ∃ s σ, Setting s p σ ∧ FeaturesOK e σ ∧ ¬ CompletePre i s σ ∧
        (Arm.run e σ).All (fun _ => True) (fun _ => False) ∧
        ¬ (Kraken.run i s p).All (fun _ => True)

end KrakenASL
