module

public import KrakenASL.Encode
public import Kraken.AArch64.OmniSemantics

/-!
# What `KrakenASL` proves

This file is the whole statement. The headline, proved in `Proofs/Headline.lean`, is

    theorem kraken_matches_asl (i : Instr) (h : i.excluded = false) : MatchesASL i
    theorem decode_unique : DecodeUnique
    theorem witness_ok : Satisfiable

`MatchesASL i` holds vacuously outside the encoder's scope, so read `Instr.inScope` (`Encode.lean`)
and the short list `Instr.excluded` below to know what is claimed.

Everything it mentions is defined here, in terms of Kraken's
semantics (`Instr.interp`, `Kraken.Effects.All`), the generated model of Arm's spec (`Arm.run`, over
`Cls.run`, translated from Arm's ASL), Arm's encodings (`Cls.encodings`, `Encoding.all`, from Arm's
XML) and the encoder (`encode`). It is meant to be read by a person; proofs live elsewhere.

`SoundWrtASL i` says: whatever Kraken proves about one execution of `i` holds of every behaviour
Arm's spec allows for `i`, started from a related state, on every processor the spec describes
(every set of features, every implementation-defined choice: these are fields of the spec's state,
`oracle_*`, that the theorems quantify over) in the environment `Inv`. The spec may not fault where
Kraken proved something, and every value Kraken determines the spec determines the same way.

Read it with `TRUST.md` (what is hand-written rather than translated) and `GAPS.md` (assumptions
that stand in for things Kraken does not model yet).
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
`Untagged` and `NoGcs`. -/
def _root_.KrakenASL.Spec.St.fixed (σ : St) :=
  (σ.PSTATE.EL, σ.PSTATE.nRW, σ.PSTATE.IL, σ.PSTATE.SS, σ.oracle_IsFeatureImplemented,
    (σ._SCR, σ._SCR_EL3, σ._HCR_EL2, σ._HCRX_EL2), (σ._TCR_EL1, σ._TCR_EL2, σ._TCR_EL3),
    σ._GCSCRE0_EL1)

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

/-- Completeness of Kraken's `i` with respect to one encoding `e`, the converse of `SoundFor`: if
`post` holds of every Kraken state related to an outcome of the spec (and the spec neither faults
nor fails), then Kraken proves `post`. -/
def CompleteFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ post, Setting s p σ →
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

/-- The theorems about `i` are not vacuous where `i` is encodable: for every Kraken state and every
4-byte placement there is a spec state meeting every hypothesis of `SoundFor` and `CompleteFor`.
Proved in `Proofs/Headline.lean` (`witness_ok`). -/
def Satisfiable : Prop :=
  ∀ (s : MachineData) (p : Std.Rco Int64), p.upper = p.lower + 4 → ∃ σ, Setting s p σ

end KrakenASL
