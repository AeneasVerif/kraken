module

public import KrakenASL.Encode
public import Kraken.AArch64.OmniSemantics

/-!
# What `KrakenASL` proves

Kraken gives each AArch64 instruction a meaning (`Instr.interp`). Arm publishes the architecture's
meaning as machine-readable pseudocode (ASL). `KrakenASL` translates Arm's ASL to Lean and proves
that the two agree, instruction by instruction. This file is the statement; it is meant to be read
by a person. Proofs are in `Proofs/`.

## The theorems, spelled out

`Proofs/Headline.lean` proves these two, in which every hypothesis is visible:

    theorem kraken_sound (i : Instr) (hx : i.excluded = false)
        (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)       -- `i` occupies 4 bytes at `p`
        (e : Enc) (he : e ∈ encode i (·.interp! p))              -- `e` is `i`'s machine code there
        (s : MachineData) (σ : St)                               -- Kraken's state; the spec's state
        (hinv : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ)               -- environment; the states agree
        (post : MachineState → Prop)
        (hk : (Kraken.run i s p).All post) :                     -- Kraken proves `post` of `i`
        (Arm.run e σ).All                                        -- then every behaviour of the spec
          (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧          --   keeps the environment, and
            ∃ st', Rel st' σ' ∧ post st')                        --   agrees with a state in `post`;
          (fun _ => False)                                       --   none is a fault

    theorem kraken_complete (i : Instr) (hx : i.excluded = false) (hp : imprecise i = false)
        ... the same setting ...
        (hstack : StackOK s σ)                                   -- see "Alignment" below
        (hs : (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False)) :
        (Kraken.run i s p).All post

Soundness: whatever Kraken lets you prove about one execution of `i` is true of every behaviour
Arm's spec allows for `i`'s machine code, on every processor the spec describes (every set of
features and every implementation-defined choice: these are fields of the spec's state, `oracle_*`,
and `σ` is arbitrary) in the environment `Inv`. In particular the spec does not fault where Kraken
proved something. Completeness is the converse: Kraken leaves nothing undetermined, and reports no
fault, where the spec determines the outcome.

`X.All post` reads "every outcome of `X` is a normal one satisfying `post`": for Kraken
(`Effects.All`) a fault or an unimplemented case satisfies nothing; for the spec (`Asl.Outcome.All`)
the second argument is what an ASL exception must satisfy (`False`: there is none), and a failure
of the model itself (a failed assertion, a function cut from the model) satisfies nothing.

## How the pieces are named

The two theorems above unfold these definitions, which the rest of the file gives in order:

- `Inv`: the environment (a user process in AArch64 state, and the assumptions of `GAPS.md`).
- `Rel`: Kraken's state is the registers, flags, PC and memory of the spec's state.
- `StackOK`: completeness's one extra hypothesis (see "Alignment" below).
- `SoundFor`, `CompleteFor`: the two statements for one encoding; `SoundWrtASL`, `CompleteWrtASL`:
  for every encoding and placement; `MatchesASL i`: both (completeness unless `imprecise i`).

and the headline theorems are

    theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i
    theorem scope_encoded : ScopeEncoded      -- what is in scope has an encoding: not vacuous
    theorem decode_unique : DecodeUnique      -- the encoding decodes to no other instruction
    theorem witness_ok : Satisfiable          -- the hypotheses can be met

## What is and is not claimed

- **Scope.** The theorems quantify over the encodings of `i` (`encode`, `Encode.lean`), so they say
  nothing about an instruction the encoder does not encode. `Instr.inScope` lists the shapes it
  does (`RATCHET.md` has the table); `scope_encoded` proves that every one of them, with constants
  that fit, has an encoding. `Instr.excluded` and `imprecise`, below, list exceptions: both are
  empty.
- **The encoder is trusted** to give the machine code an assembler gives for the instruction as
  Kraken writes it. The proofs force each word to behave as Kraken says, and CI compares the words
  with GNU as and clang (`translate/check-encodings.py`); `TRUST.md` lists what else is trusted.
- **One instruction.** `Arm.run` is given the instruction; it does not fetch it from memory
  (`GAPS.md`, GAP-1). The conclusion re-establishes `Inv` and `Rel`, so steps compose, but no
  theorem here is about a whole program.
- **The environment** `Inv` leaves out configurations Kraken does not model (`GAPS.md`).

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
- **Stack alignment (`SA0`), an assumption of completeness only** (`StackOK`). With `SA0` set, a
  load or store whose base register is SP faults if SP is not a multiple of 16. Kraken always
  faults in that case. Soundness needs no assumption: it holds whether `SA0` is set or not, and in
  fact forces Kraken's fault, because a Kraken that carried on would be unsound where `SA0` is set.
  Completeness (Kraken reports no fault the spec does not raise) needs: SP is 16-byte aligned, or
  `SA0` is set. Where neither holds, Kraken faults but the processor would carry on: Kraken is
  incomplete there (it rejects such a program), never wrong.

Both are checked against how a real OS behaves only by reading Linux's source: QEMU's user mode
does not model `SA0`, and no test here runs with `A` set. `GAPS.md` and `TRUST.md` say more.
-/

@[expose] public section

namespace KrakenASL

export Kraken (Labels label? label!)
open Spec

/-- A one-bit ASL value. -/
def bit (b : Bool) : Asl.Bits := ⟨1, if b then 1 else 0⟩

/-- A 64-bit ASL value. -/
def bits64 (v : BitVec 64) : Asl.Bits := ⟨64, v⟩

/-! ## The environment a Kraken program runs in

`Inv σ` is what holds of the processor throughout: a user process (EL0) in AArch64 state. Each
clause is an environment assumption. None of them is about the program, and no user-mode
instruction in scope changes them. The features and implementation-defined choices are otherwise
unconstrained.

Two clauses are stated with the spec's own functions, as what they compute depends on the
configuration in ways (the translation regime of EL0, the extensions implemented) that a list of
register bits would have to restate. Each is required of every state with the same configuration
(`St.fixed`, below), so it is about the configuration, not the rest of the state. -/

/-- What no instruction in scope changes: the processor's configuration, which the clauses of `Inv`
read, so that a step keeps them. The control registers are those that the spec reads to decide
`Untagged`, `NoGcs`, `NoAlignCheck` and `StackAlignChecked`. -/
def _root_.KrakenASL.Spec.St.fixed (σ : St) :=
  (σ.PSTATE.EL, σ.PSTATE.nRW, σ.PSTATE.IL, σ.PSTATE.SS, σ.oracle_IsFeatureImplemented,
    (σ._SCR, σ._SCR_EL3, σ._HCR_EL2, σ._HCRX_EL2), (σ._TCR_EL1, σ._TCR_EL2, σ._TCR_EL3),
    σ._GCSCRE0_EL1, (σ._SCTLR_EL1, σ._SCTLR_EL2))

/-- Addresses are untagged at EL0: the spec takes bit 63 as an address's top bit (`AddrTop`, which
gives 55 under top-byte-ignore and 31 for AArch32), for every 64-bit address, instruction or data,
in every state with `σ`'s configuration. So an address's top byte is part of it, as in Kraken. -/
def Untagged (σ : St) : Prop :=
  ∀ σ' : St, σ'.fixed = σ.fixed → ∀ (a : Asl.Bits) (instr : Bool), a.w = 64 →
    (AddrTop a instr ⟨2, 0⟩).run σ' = .ok (63, σ')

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

structure Inv (σ : St) : Prop where
  /-- User mode: EL0. -/
  el0 : σ.PSTATE.EL = ⟨2, 0⟩
  /-- AArch64 state. -/
  aarch64 : σ.PSTATE.nRW = ⟨1, 0⟩
  /-- The processor implements AArch64 at EL0 and EL1. -/
  aa64 : σ.oracle_IsFeatureImplemented .FEAT_AA64 = true ∧
    σ.oracle_IsFeatureImplemented .FEAT_AA64EL0 = true ∧
    σ.oracle_IsFeatureImplemented .FEAT_AA64EL1 = true
  /-- The Statistical Profiling Extension and Branch Record Buffer Extension are not implemented:
  their effects (profiling records, branch records) are outside Kraken's state (`GAPS.md`). -/
  noSpe : σ.oracle_IsFeatureImplemented .FEAT_SPE = false
  noBrbe : σ.oracle_IsFeatureImplemented .FEAT_BRBE = false
  /-- Addresses are untagged (`Untagged`, `GAPS.md`, GAP-2). -/
  untagged : Untagged σ
  /-- No shadow stack: its memory and faults are outside Kraken's state (`NoGcs`, `GAPS.md`). -/
  noGcs : NoGcs σ
  /-- Misaligned data accesses do not fault (`NoAlignCheck`, `GAPS.md`, GAP-9). Needed for
  soundness of every load and store. -/
  noAlignCheck : NoAlignCheck σ
  /-- The processor is not in an illegal state (`PSTATE.IL`). The step glue does not make the
  illegal-state check the architecture makes before each instruction, so it is assumed away
  (`GAPS.md`, GAP-6). -/
  legal : σ.PSTATE.IL = ⟨1, 0⟩
  /-- Software step is not active (`PSTATE.SS`). The step glue does not model the software-step
  state machine, so it is assumed away (`GAPS.md`, GAP-6). -/
  noStep : σ.PSTATE.SS = ⟨1, 0⟩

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
  /-- Kraken's data memory is the memory the process can access without a fault. -/
  mem : σ.mem = st.data.dmem

/-! ## Decoding

The spec runs an instruction class on a word (`step`), and checks the word against the class's
encodings in Arm's XML. That the class is the one Arm's decode tables give the word, is the
following, which `Proofs/Decode.lean` proves: no encoding in the XML of another instruction matches
a word the encoder produces. -/

/-- Every encoding in Arm's XML that matches a word of `encode` is one of its class's. -/
def DecodeUnique : Prop :=
  ∀ i val e, e ∈ encode i val → ∀ enc ∈ Encoding.all, enc.matches e.word →
    enc.name ∈ e.cls.encodings.map (·.name)

/-! ## The theorem -/

/-- One step of Kraken: `i` at `p`, falling through to `p.upper` or jumping. -/
def Kraken.run [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp s p (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)

/-- The common starting point of soundness and completeness: Kraken runs `i` from data `s` at `p`,
a 4-byte instruction, and the spec runs from `σ`, in the environment (`Inv`), which looks like
Kraken's state (`Rel`, which also puts the PC at `p.lower`). -/
structure Setting (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  inv : Inv σ
  rel : Rel ⟨s, p.lower⟩ σ
  len : p.upper = p.lower + 4

/-- Soundness of Kraken's `i` with respect to one encoding `e`: if every outcome of `i` satisfies
`post`, then every outcome the spec allows is fault-free and not a model failure, keeps `Inv`,
leaves `St.fixed` alone, and is related to a state satisfying `post`. -/
def SoundFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ (post : MachineState → Prop), Setting s p σ → (Kraken.run i s p).All post →
    (Arm.run e σ).All (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ ∃ st', Rel st' σ' ∧ post st')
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

/-- The starting point of completeness: `Setting`, and `StackOK`. -/
structure CompleteSetting (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop
    extends Setting s p σ where
  stack : StackOK s σ

/-- Completeness of Kraken's `i` with respect to one encoding `e`, the converse of `SoundFor`: if
`post` holds of every Kraken state related to an outcome of the spec (and the spec neither faults
nor fails), then Kraken proves `post`. -/
def CompleteFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ post, CompleteSetting s p σ →
    (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False) →
      (Kraken.run i s p).All post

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

/-- Instructions the encoder accepts for which no theorem is claimed, because Kraken is unsound for
them. Each entry needs a comment naming its `GAPS.md` entry and the Kraken issue that would remove
it, and review by a person. Removing an entry makes the headline stronger, and the build then fails
until that instruction's proof exists. -/
def _root_.Instr.excluded : Instr → Bool
  | _ => false

/-- The per-instruction headline: Kraken's semantics of `i` agree with Arm's spec, up to `Rel` and
the listed imprecision.

This quantifies over the encodings of `i`, so for an instruction the encoder does not encode
(outside `Instr.inScope`, or with a constant that does not fit, `Instr.isEncodable`) it holds
vacuously. To know what is claimed, read `Instr.inScope` (`Encode.lean`). -/
def MatchesASL (i : Instr) : Prop :=
  SoundWrtASL i ∧ (¬ Imprecise i → CompleteWrtASL i)

/-- The encoder covers its scope: `i` has an encoding exactly when it is in scope (`Instr.inScope`)
and its constants fit their fields (`Instr.isEncodable`). So `MatchesASL i` is not vacuous for such
an `i`. Proved in `Proofs/Headline.lean` (`scope_encoded`). -/
def ScopeEncoded : Prop :=
  ∀ (i : Instr) (val : ConstExpr → Int64), encode i val ≠ [] ↔ (i.inScope && i.isEncodable val) = true

/-- The hypotheses about states can be met: for every Kraken state and every 4-byte placement there
is a spec state meeting every hypothesis of `SoundFor` and `CompleteFor` (`CompleteSetting` includes
`Setting`), even where SP is misaligned: the witness checks stack alignment, as Linux does.
Proved in `Proofs/Headline.lean` (`witness_ok`). -/
def Satisfiable : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64), p.upper = p.lower + 4 → ∃ σ, CompleteSetting s p σ

end KrakenASL
