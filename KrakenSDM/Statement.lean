module

public import KrakenSDM.Encodable
public import KrakenSDM.Features
public import Kraken.X64.OmniSemantics

/-!
# What `KrakenSDM` proves

This file is the whole statement. The headline, proved in `Proofs/Headline.lean`, is

    theorem kraken_matches_sdm (i : Instr) (h : i.excluded = false) : MatchesSDM i ∧ Placeable i

and everything it mentions is defined here, in terms of Kraken's semantics (`Instr.interp`,
`Effects.All`), the generated model of Intel's spec (`Spec.step`, the forms), and the encoder
(`encode`), with the encoder's scope in `Encodable.lean` (`Instr.inScope`, `AddrExpr.inScope`,
`Instr.isEncodable`). It is meant to be read by a person; proofs live elsewhere.

The theorem is only as strong as that scope. `MatchesSDM i` quantifies over the encodings of `i`,
so for an instruction the encoder does not encode (outside `Instr.inScope`, or rejected by
`Instr.isEncodable`) it holds vacuously. Where the encoder does encode `i`, `Placeable i` gives an
encoding of a fixed length, so there the theorem says something. To know what is claimed, read
`Instr.inScope` and `AddrExpr.inScope`, the short list `Instr.excluded` below, and the index at
the top of `GAPS.md`.

`SoundWrtSDM i` says: whatever Kraken proves about one execution of `i`, holds of every behaviour
Intel's spec allows for `i`, started from a related state. The spec may not fault where Kraken
proved something, and every value Kraken determines the spec determines the same way. Kraken may
be more nondeterministic than the spec, never less.

Read it with `TRUST.md` (what is hand-written rather than translated) and `GAPS.md` (assumptions
that stand in for things Kraken does not model yet).
-/

@[expose] public section

namespace KrakenSDM

-- Kraken's labels (`Kraken/Layout.lean`), under their short names in this namespace.
export Kraken (Labels label? label!)

open Spec

/-- A Kraken register's slot in the spec's register file. -/
def _root_.Reg64.fin (r : Reg64) : Fin 32 := ⟨r.num, by cases r <;> decide⟩

/-- A Kraken vector register's slot in the spec's register file. -/
def _root_.RegMm.fin (r : RegMm) : Fin 32 :=
  ⟨r.num, by cases r <;> decide⟩

/-- Kraken's status flags as bits of `RFLAGS` (SDM Volume 1, section 3.4.3). -/
def flagsOf (r : BitVec 64) : StatusFlags :=
  ⟨r.getLsbD 0, r.getLsbD 2, r.getLsbD 4, r.getLsbD 6, r.getLsbD 7, r.getLsbD 11⟩

/-- An address below 2^47: canonical under both 4- and 5-level paging, and in the user half. -/
def Low (a : BitVec 64) : Prop := a.toNat < 2 ^ 47

/-! ## The environment a Kraken program runs in

`Inv σ F` is what holds of the processor throughout: 64-bit user mode with paging, the way an
operating system runs a process, on a processor with the features `F` (`Features.lean`) set up for
user code. Each clause is an environment assumption. None of them is about the program, and no
user-mode instruction in scope changes them. A clause about a feature holds only when `F` has it, so
that the theorem about an instruction assumes only the features it needs (`MatchesSDM`); `Inv σ` is
`Inv σ {}`, which assumes none. -/

/-- A 64-bit code segment: a code or data descriptor (S), executable, `L` set, `D` clear. -/
def Cs64 (c : Segment) : Prop :=
  ∃ d : BitVec 64, c.descriptor = ⟨64, d⟩ ∧ d.getLsbD 44 ∧ d.getLsbD 43 ∧ d.getLsbD 53 ∧ ¬d.getLsbD 54

structure Inv (σ : St) (F : Features := {}) : Prop where
  /-- Long mode is enabled and active (`IA32_EFER.LME`, `IA32_EFER.LMA`). -/
  longMode : σ.efer.getLsbD 8 ∧ σ.efer.getLsbD 10
  /-- Paging and protection are on (`CR0.PG`, `CR0.PE`, `CR4.PAE`). -/
  paging : σ.cr0.getLsbD 31 ∧ σ.cr0.getLsbD 0 ∧ σ.cr4.getLsbD 5
  /-- `CS` is a 64-bit code segment. -/
  cs64 : Cs64 σ.cs
  /-- User mode. -/
  user : σ.cpl = 3
  /-- `DS` and `SS` are ordinary 64-bit data segments, not `FS` or `GS` (GAP-2), and `SS` is the
  stack segment (the spec's stack accesses assert it). -/
  dataSegs : σ.ds.is_64bit_mode_data_segment = false ∧ σ.ss.is_64bit_mode_data_segment = false ∧
    σ.ss.is_stack
  /-- Alignment checking is off: Kraken does not model #AC (GAP-7). -/
  noAlignmentCheck : ¬σ.rflags.getLsbD 18
  /-- SSE is enabled by the operating system and the FPU state is current (GAP-4). -/
  sse : σ.cr4.getLsbD 9 ∧ ¬σ.cr0.getLsbD 2 ∧ ¬σ.cr0.getLsbD 3
  /-- No data breakpoint is enabled: the environment does not model them (`TRUST.md`, memory). -/
  noBreakpoints : σ.dr7 &&& 0xFF = 0
  /-- CET is off (`CR4.CET`): the environment does not model shadow stacks or indirect-branch
  tracking, which the spec's `call`, `ret` and `jmp` reach only with it set (GAP-5). -/
  noCet : ¬σ.cr4.getLsbD 23
  /-- With AVX-512, the operating system has enabled XSAVE-managed state (`CR4.OSXSAVE`) and, in
  `XCR0`, the x87, SSE, AVX, opmask, `ZMM_Hi256` and `Hi16_ZMM` components (bits 0, 1, 2, 5, 6 and
  7). VEX and EVEX forms raise #UD otherwise, and `Write_XMM` and `Write_YMM` clear a register's
  bits up to 511 only when these are set, as Kraken always does. -/
  avx512 : F.avx512 → σ.cr4.getLsbD 18 ∧ σ.xcr0 &&& 0xE7 = 0xE7
  /-- With SHA, the processor has the SHA extensions, which the spec's `sha256*` forms check
  (`CPUID(SHA)`). -/
  sha : F.sha → σ.cpuidSha = true
  /-- With ADX, the processor has the ADX extensions, which the spec's `adcx` and `adox` forms check
  (`CPUID(ADX)`). -/
  adx : F.adx → σ.cpuidAdx = true
  /-- With BMI2, the processor has the BMI2 extensions, which the spec's `mulx` forms check
  (`CPUID(BMI2)`). -/
  bmi2 : F.bmi2 → σ.cpuidBmi2 = true
  /-- With BMI1, the processor has the BMI1 extensions, which the spec's `tzcnt` forms check
  (`CPUID_BMI1`). -/
  bmi1 : F.bmi1 → σ.cpuidBmi1 = true
  /-- With LZCNT, the processor has `lzcnt`, which the spec's `lzcnt` forms check (`CPUID_LZCNT`). -/
  lzcnt : F.lzcnt → σ.cpuidLzcnt = true

/-- What no instruction in scope changes: the code, so that the next instruction is still `Placed`,
and the state the feature clauses of `Inv` read, so that a step keeps them. -/
def Spec.St.fixed (σ : St) := (σ.code, σ.cr4, σ.xcr0, σ.cpuidSha, σ.cpuidAdx, σ.cpuidBmi2, σ.cpuidBmi1,
  σ.cpuidLzcnt)

/-- The `MXCSR` Kraken's SSE semantics assume of state `s`: the default `0x1F80` (round to nearest
even, no flushing of denormals, every exception masked), since Kraken has no `MXCSR` (GAP-12). -/
def mxcsrOf (_ : MachineData) : BitVec 32 := 0x1F80

/-! ## Related states

`Rel st σ` says the spec state `σ` looks like Kraken's state `st`. Kraken's registers, flags and
memory are a part of the processor; the rest of the spec state is unconstrained (subject to
`Inv`). -/

structure Rel (st : MachineState) (σ : St) : Prop where
  gpr : ∀ r : Reg64, σ.gpr r.fin = st.data.regs.get64 r
  zmm : ∀ r : RegMm, σ.zmm r.fin = st.data.zmms.get512 r
  flags : flagsOf σ.rflags = st.data.status
  df : σ.rflags.getLsbD 10 = st.data.df
  pc : σ.rip = st.pc.toBitVec
  /-- Kraken's data memory is the memory the process can access without a fault. -/
  mem : σ.mem = st.data.dmem
  /-- Data memory lies below 2^47, so the spec's canonicality checks pass on it. -/
  memLow : ∀ a, a ∈ st.data.dmem → Low a
  /-- `MXCSR`'s control bits (`DAZ`, the exception masks, `RC`, `FTZ`: bits 6 to 15) are the ones
  Kraken's semantics assume. The status flags (bits 0 to 5) and bits 16 to 31 are unconstrained
  (GAP-12). -/
  mxcsr : σ.mxcsr.extractLsb' 6 10 = (mxcsrOf st.data).extractLsb' 6 10

/-! ## Instructions and encodings

Intel's spec is defined on bytes, Kraken on syntax. `encode i choice val` gives the bytes of one
encoding of `i` and the spec form that decodes them; `choice` ranges over the encodings the encoder knows. `val` gives the value of each
constant in `i`. The theorems take it to be Kraken's own evaluation (`ConstExpr.value`) under
Kraken's labels at the instruction's address, so the bytes hold exactly the numbers Kraken's
semantics computes with: a label anywhere a constant may appear is covered, and a `jcc` target is
the constant "label minus end of instruction" (`relTo`), as for `rip`-relative operands.

The theorem covers exactly the encodings `encode` produces, and that function is trusted
(`TRUST.md`). Instructions Kraken admits but no assembler accepts (two memory operands, an index
register `rsp`, `ah` next to `r8`) have no encoding, so the theorem holds for them vacuously.
`Instr.inScope` and `Instr.isEncodable` (`Encodable.lean`) say in Kraken's terms which
instructions are covered and which an assembler accepts, and `Proofs/Encodable.lean` proves that
the encoder produces an encoding exactly when both hold (`encodings_ne_nil_iff`). The headline
`kraken_matches_sdm` covers all of them except `Instr.excluded`. -/

/-- The bytes of `e` are the instruction at `p`, and lie below 2^47. -/
structure Placed (e : Enc) (p : Std.Rco Int64) (σ : St) : Prop where
  len : p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 e.bytes.length
  bytes : ∀ k (h : k < e.bytes.length),
    σ.code.get? (p.lower.toBitVec + BitVec.ofNat 64 k) = some e.bytes[k]
  low : p.lower.toBitVec.toNat + e.bytes.length ≤ 2 ^ 47

/-- The value of a constant under Kraken's labels, for an instruction at `p`: what Kraken's
`ConstExpr.interp!` computes (`Proofs/Value.lean` proves they agree), or `none` for an unresolved
label. There Kraken still computes, with an opaque `unresolvedLabel`, but nothing is claimed: the
encoder gives no encoding. -/
def _root_.ConstExpr.value [Labels] (p : Std.Rco Int64) : ConstExpr → Option Int64
  | .label l => label? l
  | .int64 i => some i
  | .before_current_instruction => some p.lower
  | .after_current_instruction => some p.upper
  | .add a b => do return (← a.value p) + (← b.value p)
  | .sub a b => do return (← a.value p) - (← b.value p)

/-- One step of Kraken: `i` at `p`, falling through to `p.upper` or jumping. -/
def Kraken.run [Labels] (i : Instr) (s : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp s p (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)

/-- Decoding the instruction at `RIP` as form `f`. The spec publishes the prefix half of decoding
(`Decode_Prefixes`, translated), not the opcode tables that choose a form, so the form is the
encoder's. The opcode byte and ModRM byte are read from the code and checked against `f`'s encoding
string (`FormName.encoding`, generated; for a `+r` opcode, all but the low three bits), and `mod` against whether the form takes a memory operand:
a mismatch is a model failure, so the theorems also prove that the encoder's bytes are an encoding
of its form. The mandatory prefix is a `66`, `F2` or `F3` prefix byte for a legacy form, and the
`pp` field for a VEX or EVEX form, whose vector length (`L`), `W` and `EVEX.z` are also checked
against the form where it fixes them. A VEX or EVEX prefix gives a VEX or EVEX map, so the map
check already tells legacy forms from VEX and EVEX ones. The operand size is `f`'s fixed one, if the
spec fixes it, else the prefixes', except that 32 is 64 for a form the SDM marks d64 or f64
(`FormEncoding.default64`). The stack address size is 64, as in any 64-bit mode. -/
def decodeForm (f : FormName) : M Decode := do
  let enc := f.encoding
  let (context, map, opcode_ip) ← Decode_Prefixes (← RIP)
  unless map == enc.map do Isa.fail "the opcode map is not the form's"
  if context.vex_prefix_present || context.evex_prefix_present then
    let some v := enc.vex | Isa.fail "a VEX or EVEX prefix on a legacy form"
    unless context.vex_pp.v.toNat == ppOf enc.mandatoryPrefix do
      Isa.fail "VEX.pp or EVEX.pp is not the form's mandatory prefix"
    if let some l := v.L then
      unless context.vex_LL.v.toNat == l do Isa.fail "the vector length is not the form's"
    if let some w := v.W then
      unless context.rex_w.v.toNat == w.toNat do Isa.fail "VEX.W or EVEX.W is not the form's"
    if let some z := v.z then
      unless context.evex_z.v.toNat == z.toNat do Isa.fail "EVEX.z is not the form's"
  else
    match enc.mandatoryPrefix with
    | some 0x66 => unless context.osz_prefix_present do Isa.fail "no mandatory 66 prefix"
    | some p => unless context.rep_prefix == p do Isa.fail "no mandatory F2/F3 prefix"
    | none => pure ()
  let opcode ← Mem_Fetch opcode_ip 8
  unless (if enc.plusR then opcode.v.toNat / 8 == enc.opcode / 8 else opcode.v.toNat == enc.opcode) do
    Isa.fail "the opcode is not the form's"
  let ip := opcode_ip + (1 : Int)
  let operand_size := enc.operandSize.getD
    (if enc.default64 && context.operand_size == 32 then 64 else context.operand_size)
  let address_size := context.address_size
  match enc.modrm with
  | none =>
    return { ip, context, mod := Isa.bv 2 0, reg := Isa.bv 3 0, rm := Isa.bv 3 0, opcode, operand_size,
             address_size, stack_address_size := 64 }
  | some digit =>
    let modrm ← Mem_Fetch ip 8
    let mod := Sliceable.slice modrm 6 2
    let reg := Sliceable.slice modrm 3 3
    unless (mod.v.toNat != 3) = enc.memory do Isa.fail "the ModRM mod field is not the form's operand kind"
    if let some n := digit then
      unless reg.v.toNat == n do Isa.fail "the ModRM reg field is not the form's /digit"
    return { ip := ip + (1 : Int), context, mod, reg,
             rm := Sliceable.slice modrm 0 3, opcode, operand_size, address_size,
             stack_address_size := 64 }

/-- One step of the spec: decode the instruction at `RIP` as `e`'s form and run the form, with the
resets and `RIP` update of the spec's `Step`. -/
def Sdm.run (e : Enc) (σ : St) : Outcome (Unit × St) :=
  (step (do e.form.run (← decodeForm e.form))).run σ

/-! ## The theorem -/

/-- The common starting point of soundness and completeness: Kraken runs `i` from data `s` at `p`,
the spec runs encoding `e` from `σ`, and `σ` is a processor with features `F` in the environment
(`Inv`) that looks like Kraken's state (`Rel`, which also puts `RIP` at `p.lower`), with `e`'s bytes
at `p`. -/
structure Setting (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) (F : Features := {}) : Prop where
  inv : Inv σ F
  rel : Rel ⟨s, p.lower⟩ σ
  placed : Placed e p σ

/-- Soundness of Kraken's `i` with respect to one encoding `e`, on a processor with features `F`:
whatever Kraken proves of executions that stay in user space holds of the spec. If every outcome of
`i` continues at a user-space address (`Low`, below 2^47) and satisfies `post`, then every outcome
the spec allows is fault-free, keeps `Inv`, leaves the code and the features' state alone
(`St.fixed`), and is related to a state satisfying `post`. The user-space condition is GAP-1: a
branch to a non-canonical address faults in the spec, at the branch, but not in Kraken. -/
def SoundFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) (F : Features := {}) : Prop :=
  ∀ s σ (post : MachineState → Prop), Setting e s p σ F → (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st) →
    (Sdm.run e σ).All fun (_, σ') => Inv σ' F ∧ σ'.fixed = σ.fixed ∧ ∃ st', Rel st' σ' ∧ post st'

/-- Whatever Kraken proves about `i` holds of every behaviour Intel's spec allows on a processor
with features `F`, for any labels, any address, and every encoding of `i` there. -/
def SoundWrtSDM (i : Instr) (F : Features := {}) : Prop :=
  ∀ (_ : Labels) (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.value p) = some e →
    SoundFor i e p F

/-- Completeness of Kraken's `i` with respect to one encoding `e`, the converse of `SoundFor`:
if `post` holds of every Kraken state related to an outcome of the spec (and the spec does not
fault), then Kraken proves `post`. So Kraken does not get stuck where the spec runs, and has no
behaviour the spec lacks: it leaves nothing undefined that the spec defines.

Caveats:

- `SoundFor`'s user-space condition is not assumed. Where Kraken leaves user space the spec faults,
  the hypothesis about the spec's outcomes is false, and the statement holds vacuously.
- Agreement on memory faults is partly by construction. `Rel` makes the spec's present memory
  equal to Kraken's `dmem`, so "the spec faults outside `dmem`" follows from how the model is set
  up, not from Intel's paging rules. A finer memory model (with paging) would not change this, since
  page tables stay outside Kraken's state.
- Completeness cannot hold for every instruction. Kraken leaves some values undefined that the
  spec defines, and has `unimplemented` paths. Such instructions get `SoundWrtSDM` only, and each
  is listed in `imprecise` with its reason. Where Kraken is less precise than the SDM because
  processors differ from it (`rep` at a 32-bit address size with a zero count), the spec model is
  amended by an errata override instead (`TRUST.md`, `RATCHET.md`). -/
def CompleteFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) (F : Features := {}) : Prop :=
  ∀ s σ post, Setting e s p σ F →
    (Sdm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') → (Kraken.run i s p).All post

/-- Kraken's `i` is as precise as Intel's spec, for every encoding of `i` and any labels (see the
caveats on `CompleteFor`). With `SoundWrtSDM i`, it says Kraken's semantics of `i` and the spec's
are the same up to `Rel`. -/
def CompleteWrtSDM (i : Instr) (F : Features := {}) : Prop :=
  ∀ (_ : Labels) (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.value p) = some e →
    CompleteFor i e p F

/-! ## Known imprecision

The ratchet of `RATCHET.md`. Kraken is sound for every covered instruction and complete for every
covered instruction except those listed here. Removing an entry makes `MatchesSDM` stronger, and
the build then fails until that instruction's completeness proof exists. -/

/-- Instructions for which Kraken is knowingly less precise than the spec model, so that
`CompleteWrtSDM` is not claimed. Each entry needs a comment naming what Kraken leaves undefined or
unimplemented that the spec defines, and the Kraken change that would remove it.

Divergence between real processors and the SDM is never a reason for an entry: that is handled by
an errata override in the spec model, recorded in `TRUST.md` with hardware evidence.

Computable, so that the differential test can treat unlisted imprecision as a failure. -/
-- `shl` and `shr` at 8 and 16 bits (every form, at any address size): with a masked count of at
-- least the operand size, Kraken leaves CF undefined, but the spec defines it (the last bit shifted
-- out), and so does hardware (Intel N200, i7-7700K and Zen 3 all had 0 mismatches against the spec
-- over 1128 cases). AeneasVerif/kraken#302. Temporary: remove these entries when Kraken defines CF
-- there.
def imprecise : Instr → Bool
  | .regular _ .W8 (.shl _ _) | .regular _ .W16 (.shl _ _) => true
  | .regular _ .W8 (.shr _ _) | .regular _ .W16 (.shr _ _) => true
  | _ => false

def Imprecise (i : Instr) : Prop := imprecise i = true

/-! ## Excluded instructions

The headline `kraken_matches_sdm` (`Proofs/Headline.lean`) holds for every instruction not listed
here. -/

/-- Instructions the encoder accepts for which no theorem is claimed, because Kraken is unsound for
them. Each entry needs a comment naming its `GAPS.md` entry and the Kraken issue that would remove
it, and review by a person. (While an instruction is being connected, its constructor may be listed
here on a working branch until its proof exists, `CONTRIBUTING.md`; such an entry does not land.) Removing an entry makes the headline stronger, and the build then fails
until that instruction's proof exists. -/
def _root_.Instr.excluded : Instr → Bool
  -- `rep movs` and `rep stos` at a 32-bit address size (`addr32`): with a zero count, processors
  -- differ in which registers they clear, and Kraken's one joint choice does not include the
  -- outcome of older Intel processors (RCX's upper half only). GAP-14, AeneasVerif/kraken#252.
  | .regular .W32 _ (.movs true) | .regular .W32 _ (.stos true) => true
  | _ => false

/-- The per-instruction headline: Kraken's semantics of `i` agree with Intel's spec, up to `Rel`
and the listed imprecision, on every processor with the features `i` needs (`Instr.features`):
an instruction that needs none, such as `add`, is covered on any processor in the environment. -/
def MatchesSDM (i : Instr) : Prop :=
  ∀ F : Features, i.features ≤ F → SoundWrtSDM i F ∧ (¬ Imprecise i → CompleteWrtSDM i F)

/-- `i`'s theorems are not vacuous. A constant's value can depend on where the instruction ends
(`after_current_instruction`, so every branch and `rip`-relative operand), which depends on the
encoding's length, so an encoding produced under `·.value p` need not have `p`'s length, and then
`Placed` cannot hold. `Placeable i` says there is a length `n` such that, wherever `i` starts and
whatever Kraken's labels, if `i` is encodable with its constants valued for an instruction of `n`
bytes there, it has an encoding of exactly `n` bytes. With `witness_ok`, that encoding gives a
state meeting every hypothesis of `SoundFor` and `CompleteFor`, with every feature. -/
def Placeable (i : Instr) : Prop :=
  ∃ n : Nat, ∀ (_ : Labels) (lower : Int64),
    (i.inScope && i.isEncodable (·.value ⟨lower, lower + Int64.ofNat n⟩)) = true →
      ∃ choice e, encode i choice (·.value ⟨lower, lower + Int64.ofNat n⟩) = some e ∧ e.bytes.length = n

end KrakenSDM
