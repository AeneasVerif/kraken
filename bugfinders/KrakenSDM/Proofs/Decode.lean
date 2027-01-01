module

public import KrakenSDM.Proofs.Memory

open Kraken.X64

/-!
# Decoding an encoder's bytes

`decodeForm` (in `Statement.lean`) runs the spec's prefix decoder on the instruction's bytes and
checks the opcode and ModRM bytes against the form's encoding string. For every encoding the encoder
produces, it returns `Enc.decodeA`, computed from the encoder's fields, and changes nothing
(`decodeForm_run`). Without an address-size prefix `67` that is `Enc.decode` (64-bit addresses); so for
an instruction with 64-bit addresses `Sdm.run` is `Sdm.runAt`, the form run on those fields, which is
what the per-form proofs use.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The `F2`/`F3` prefix that a mandatory prefix `p` of a form's encoding string is. -/
def RepPrefix.ofMandatory : Option Nat → Option RepPrefix
  | some 0xF2 => some .f2
  | some 0xF3 => some .f3
  | _ => none

/-- The value the spec's prefix decoder leaves in `rep_prefix` for `f`'s prefixes: the F2/F3 byte, or 0. -/
def Fields.repByte (f : Fields) : Int := match f.rep with | none => 0 | some r => (r.byte.toNat : Int)

/-- Whether `e` has a REX prefix. -/
def Enc.rex (e : Enc) : Bool := (e.fields.rex?.getD none).isSome

/-- The instruction context the spec's prefix decoder produces for `e`'s bytes (`decodeForm_run`). -/
def Enc.context (e : Enc) (ds : Segment) : Instruction_Context :=
  let b (n : Nat) (v : Nat) : Bits := Isa.bv n v
  let f := e.fields
  let rex := (f.rex?.getD none).isSome
  { segment := ds, seg_prefix_present := false, lock_prefix_present := false,
    osz_prefix_present := f.osz, asz_prefix_present := false, rex_prefix_present := rex,
    vex_prefix_present := false, evex_prefix_present := false,
    rep_prefix := f.repByte,
    rex2_prefix_present := false, no_track_prefix := false, mode := .IA32e_Mode, is_mode64 := true,
    rex_w := b 1 f.rexW.toNat, rex_r3 := b 1 f.rexR, rex_r4 := b 1 0, rex_x3 := b 1 f.rexX,
    rex_x4 := b 1 0, rex_b3 := b 1 f.rexB, rex_b4 := b 1 0, vvvv := b 4 0, evex_v4 := b 1 0,
    vex_LL := b 2 0, vex_pp := b 2 0, evex_z := b 1 0, evex_LLRC := b 2 0, evex_b := b 1 0,
    evex_aaa := b 3 0, evex_u := b 1 0, evex_dfv := b 4 0, evex_nd := b 1 0, evex_nf := b 1 0,
    evex_scc := b 4 0, operand_size := if f.rexW then 64 else if f.osz then 16 else 32,
    address_size := 64 }

/-- What `decodeForm` returns for `e`'s bytes at `pc` (`decodeForm_run`). -/
def Enc.decode (e : Enc) (pc : BitVec 64) (ds : Segment) : Decode :=
  let (mod, reg, rm) := e.fields.modrm.getD (0, 0, 0)
  { ip := ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩, context := e.context ds, mod := Isa.bv 2 mod,
    reg := Isa.bv 3 reg, rm := Isa.bv 3 rm, opcode := Isa.bv 8 (e.fields.opcode.getLast?.getD 0).toNat,
    operand_size := e.operandSize, address_size := 64, stack_address_size := 64 }

/-- The address size the spec's decoder computes for `e`'s prefixes in 64-bit mode: 32 with a `67`,
else 64. -/
def Enc.addressSize (e : Enc) : Int := if e.fields.asz then 32 else 64

/-- `Enc.context` with the address-size prefix and address size from `e`'s fields: what the spec's
prefix decoder produces for any of the encoder's encodings (`decodeForm_run`). Without a `67` it is
`Enc.context` (`Enc.decodeA_of_asz`). -/
def Enc.contextA (e : Enc) (ds : Segment) : Instruction_Context :=
  { e.context ds with asz_prefix_present := e.fields.asz, address_size := e.addressSize }

/-- What `decodeForm` returns for `e`'s bytes at `pc`, with or without a `67` (`decodeForm_run`). -/
def Enc.decodeA (e : Enc) (pc : BitVec 64) (ds : Segment) : Decode :=
  { e.decode pc ds with context := e.contextA ds, address_size := e.addressSize }

theorem Enc.decodeA_of_asz (e : Enc) (pc : BitVec 64) (ds : Segment) (h : e.fields.asz = false) :
    e.decodeA pc ds = e.decode pc ds := by
  simp [Enc.decodeA, Enc.contextA, Enc.addressSize, Enc.decode, Enc.context, h]

/-- The spec's step with the decoder's outputs given by `e`'s fields. -/
def Sdm.runAt (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decode pc σ.ds))).run σ

end KrakenSDM.Spec
