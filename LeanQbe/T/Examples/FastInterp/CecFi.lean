/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Ref.Wire
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# CEC v2 & Front-Door FastInterp Base-0 Thin Wrappers (`FastInterp.CecFi`)

Definitions only (`0` theorems, `0` edits to `Cec/Src/` or `Cec/Build/`, `0` `Proofs`/`Lemmas`/
`Native` imports; parametric over any linked CEC module so 523/544-fn modules are never unfolded):
- `cec_check_fi`: thin 6-argument base-0 C0 adapter checking `len1 >= 16` and `w - po <= n` for
  64-aligned `w = (po + 63) & ~63` (satisfying Cec's strict `(work & 7) == 0` test!), forwarding
  to `cec_check_bytes(p1 + 16, len1 - 16, p2, len2, w, n - (w - po))`.
- `cec_fd_check_fi`: thin 6-argument base-0 C0 adapter stripping the `16`-byte lead (`len1 < 16`
  returns `0`) and forwarding `(p1 + 16, len1 - 16, p2, len2, po, n)` to `cec_fd_check_bytes`
  (which already pads `work_ptr` to 8-byte alignment internally).
- Parametric module linking (`cecFiModOf`, `cecFdFiModOf`), input packers, and canonical base-0
  contracts (`CecFiPost`, `cecFiSpec`, `CecFiBase0Post`, `CecFdFiPostOf`, `cecFdFiSpecOf`) ready
  for `FI6`'s `Spec6At`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Thin 6-Argument Base-0 C0 Wrappers (`cec_check_fi`, `cec_fd_check_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! cecFi "
extern u64 cec_check_bytes(u64 prob_ptr, u64 prob_len, u64 hints_ptr, u64 hints_len,
                           u64 work_ptr, u64 work_cap);

u64 cec_check_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w - po > n) { return 0ULL; }
  return cec_check_bytes(p1 + 16ULL, len1 - 16ULL, p2, len2, w, n - (w - po));
}
"

fastinterp_c0! cecFdFi "
extern u64 cec_fd_check_bytes(u64 pack_ptr, u64 pack_len, u64 hints_ptr, u64 hints_len,
                              u64 work_ptr, u64 work_cap);

u64 cec_fd_check_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  return cec_fd_check_bytes(p1 + 16ULL, len1 - 16ULL, p2, len2, po, n);
}
"

/-! ## 2. Parametric Module Linking (`cecFiModOf`, `cecFdFiModOf`) & Input Packing -/

/-- Extern declaration for the 6-argument CEC v2 checker entry. -/
@[expose] public def cecCheckBytesExtern : Extern :=
  ⟨"cec_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `cec_check_fi`. -/
@[expose] public def cecFiWrapMod : Module :=
  fiEntryWrapMod cec_check_fi cecCheckBytesExtern

/-- Link `cec_check_fi` parametrically on top of any CEC module `M` (e.g. `cecPlanLinkedMod`
or `cecLinkedMod`), keeping `M.fns` opaque and untouched as a prefix. -/
@[expose] public def cecFiModOf (M : Module) : Module :=
  linkEntry M cec_check_fi cecCheckBytesExtern

/-- Extern declaration for the 6-argument CEC front-door entry. -/
@[expose] public def cecFdCheckBytesExtern : Extern :=
  ⟨"cec_fd_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `cec_fd_check_fi`. -/
@[expose] public def cecFdFiWrapMod : Module :=
  fiEntryWrapMod cec_fd_check_fi cecFdCheckBytesExtern

/-- Link `cec_fd_check_fi` parametrically on top of any CEC front-door module `M`
(e.g. `cecFdMod`). -/
@[expose] public def cecFdFiModOf (M : Module) : Module :=
  linkEntry M cec_fd_check_fi cecFdCheckBytesExtern

/-- Pack a `CEC2` problem `ByteArray` with the reserved `16`-byte zero `FiHdr`. -/
@[expose] public def cecFiInput1 (prob : ByteArray) : ByteArray :=
  mkFiInput1 0 0 prob

/-- Pack a `CEC2` problem byte list with the reserved `16`-byte zero `FiHdr`. -/
@[expose] public def cecFiInput1List (prob : List UInt8) : List UInt8 :=
  mkFiInput1List 0 0 prob

/-- Pack an `FDP1` pair-pack `ByteArray` with the reserved `16`-byte zero `FiHdr`. -/
@[expose] public def cecFdFiInput1 (pack : ByteArray) : ByteArray :=
  mkFiInput1 0 0 pack

/-- Pack an `FDP1` pair-pack byte list with the reserved `16`-byte zero `FiHdr`. -/
@[expose] public def cecFdFiInput1List (pack : List UInt8) : List UInt8 :=
  mkFiInput1List 0 0 pack

/-! ## 3. Canonical Base-0 Contracts & Environments (`cec_check_fi`) -/

/-- Return-code postcondition for `cec_check_fi`: `rc ∈ {20, 10, 0}`, `20 → MiterEquiv`,
`10 → MiterNonEquiv` on the payload `CEC2` problem (`FiHdr.payload bs1`). -/
@[expose] public def CecFiPost (bs1 : List UInt8) (r : BitVec 64) : Prop :=
  (r = 20#64 ∨ r = 10#64 ∨ r = 0#64) ∧
  (r = 20#64 → ∃ p : CecProb, parseCecProb (FiHdr.payload bs1) = some p ∧ MiterEquiv p.toMiter) ∧
  (r = 10#64 → ∃ p : CecProb, parseCecProb (FiHdr.payload bs1) = some p ∧ MiterNonEquiv p.toMiter)

/-- Frame-polymorphic base-0 contract for `cec_check_fi` at `p1 = 0`. -/
@[expose] public def cecFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      bs1.length < 2 ^ 64 ∧
      bs2.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', CecFiPost bs1 r →
        (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Canonical `FI6`-ready base-0 relational postcondition for `cec_check_fi`. -/
@[expose] public def CecFiBase0Post (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  CecFiPost bs1 r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Linked verification environment for `cecFiModOf M`. -/
@[expose] public def cecFiEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M Γ cec_check_fi cecCheckBytesExtern cecFiSpec

/-! ## 4. Canonical Base-0 Contracts & Environments (`cec_fd_check_fi`) -/

/-- Return-code postcondition for `cec_fd_check_fi` parameterized by semantic accept (`20#64`)
and counterexample (`10#64`) predicates on the payload `FDP1` pack (`FiHdr.payload bs1`). -/
@[expose] public def CecFdFiPostOf (Acc Sat : List UInt8 → Prop)
    (bs1 : List UInt8) (r : BitVec 64) : Prop :=
  (r = 20#64 ∨ r = 10#64 ∨ r = 0#64) ∧
  (r = 20#64 → Acc (FiHdr.payload bs1)) ∧
  (r = 10#64 → Sat (FiHdr.payload bs1))

/-- Frame-polymorphic base-0 contract for `cec_fd_check_fi` at `p1 = 0` with zero-filled scratch
(matching `cecFdCheckBytesSpec`). -/
@[expose] public def cecFdFiSpecOf (Acc Sat : List UInt8 → Prop) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      bs1.length < 2 ^ 64 ∧
      p2.toNat + bs2.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ bytes po (List.replicate n.toNat 0) ⋆ R) m ∧
      ∀ r m', CecFdFiPostOf Acc Sat bs1 r → Q (r, ()) m'

/-- Linked verification environment for `cecFdFiModOf M`. -/
@[expose] public def cecFdFiEnvOf (M : Module) (Γ : Env)
    (Acc Sat : List UInt8 → Prop) : Env :=
  linkEntryEnv M Γ cec_fd_check_fi cecFdCheckBytesExtern (cecFdFiSpecOf Acc Sat)

end LeanQbe.T.Examples.FastInterp
