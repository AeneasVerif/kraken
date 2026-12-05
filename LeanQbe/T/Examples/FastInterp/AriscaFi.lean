/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Examples.Arisca.Src.Module
public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Arisca FastInterp Base-0 Thin Wrapper (`FastInterp.AriscaFi`)

Definitions only (`0` theorems, `0` edits to `Arisca/Src/` or `Arisca/Build/`):
- `arisca_check_fi`: thin 6-argument base-0 C0 adapter checking `len1 >= 16` and `w - po <= n`
  for `w = (po + 63) & ~63`, and forwarding non-null pointers to
  `arisca_check_bytes(p1 + 16, len1 - 16, p2, len2, w, n - (w - po))`.
- `ariscaCheckBytesExtern`, `ariscaFiWrapMod`, `ariscaFiModOf`, `ariscaFiMod`: linked module via
  `linkEntry`.
- `ariscaCheckBytesRcSpec`, `ariscaRcEnvOf`, `AriscaFiPost`, `ariscaFiSpec`, `AriscaFiBase0Post`,
  `ariscaFiEnvOf`: canonical base-0 contracts (`rc ∈ {0, 20}`, `20 → ariscaCircuitProp`) ready for
  `FI6`'s `Spec6At`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header

/-! ## 1. Thin 6-Argument Base-0 C0 Wrapper (`arisca_check_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! ariscaFi "
extern u64 arisca_check_bytes(u64 aig_ptr, u64 aig_len, u64 art_ptr, u64 art_len,
                              u64 work_ptr, u64 work_len);

u64 arisca_check_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w - po > n) { return 0ULL; }
  return arisca_check_bytes(p1 + 16ULL, len1 - 16ULL, p2, len2, w, n - (w - po));
}
"

/-! ## 2. Module Linking (`ariscaFiMod`) & Input Packing -/

/-- Extern declaration for the 6-argument Arisca checker entry. -/
@[expose] public def ariscaCheckBytesExtern : Extern :=
  ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `arisca_check_fi`. -/
@[expose] public def ariscaFiWrapMod : Module :=
  fiEntryWrapMod arisca_check_fi ariscaCheckBytesExtern

/-- Link `arisca_check_fi` on top of any Arisca-compatible module `M`. -/
@[expose] public def ariscaFiModOf (M : Module) : Module :=
  linkEntry M arisca_check_fi ariscaCheckBytesExtern

/-- Closed `46`-function FastInterp module linking `arisca_check_fi` atop `ariscaModule`. -/
@[expose] public def ariscaFiMod : Module :=
  ariscaFiModOf ariscaModule

/-- Pack an AIGER binary buffer with the reserved `16`-byte zero `FiHdr` (`ByteArray`). -/
@[expose] public def ariscaFiInput1 (aig : ByteArray) : ByteArray :=
  mkFiInput1 0 0 aig

/-- Pack an AIGER binary byte list with the reserved `16`-byte zero `FiHdr`. -/
@[expose] public def ariscaFiInput1List (aig : List UInt8) : List UInt8 :=
  mkFiInput1List 0 0 aig

/-! ## 3. Canonical Base-0 Contracts & Environments -/

/-- Return-code-strengthened contract for `arisca_check_bytes` (`ret ∈ {0, 20}` and
`ret = 20 → ariscaCircuitProp`), matching `arisca_check_bytes_rc_wp`. -/
@[expose] public def ariscaCheckBytesRcSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ()) m Q _ =>
    ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      artLen.toNat = artBytes.length ∧
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      ∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 0#64 ∨ ret = 20#64) →
        (ret = 20#64 → ∃ g : Aig,
          parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
          region workPtr workLen.toNat ⋆ R) m' →
        Q (ret, ()) m'

/-- Strengthen any Arisca environment with `ariscaCheckBytesRcSpec` on `"arisca_check_bytes"`. -/
@[expose] public def ariscaRcEnvOf (baseEnv : Env) : Env :=
  fun f as bs xs m Q X =>
    baseEnv f as bs xs m Q X ∨
    (∃ (has : as = [i64, i64, i64, i64, i64, i64]) (hrs : bs = [i64]),
      f = "arisca_check_bytes" ∧
      ariscaCheckBytesRcSpec (has ▸ xs) m (fun r => Q (hrs ▸ r)) X)

/-- Postcondition for `arisca_check_fi`: `rc ∈ {0, 20}`, and `rc = 20` certifies the AIGER
payload (`FiHdr.payload bs1`) against ART certificate `bs2`. -/
@[expose] public def AriscaFiPost (bs1 bs2 : List UInt8) (r : BitVec 64) : Prop :=
  (r = 0#64 ∨ r = 20#64) ∧
  (r = 20#64 → ∃ g : Aig,
    parseAig (toNatBytes (FiHdr.payload bs1)) = some g ∧
    ariscaCircuitProp (BitVec.ofNat 32 (wordAt bs2 2)) g)

/-- Frame-polymorphic base-0 contract for `arisca_check_fi` at `p1 = 0`. -/
@[expose] public def ariscaFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      bs1.length < 2 ^ 64 ∧
      bs2.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', AriscaFiPost bs1 bs2 r →
        (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Canonical `FI6`-ready base-0 relational postcondition for `arisca_check_fi`. -/
@[expose] public def AriscaFiBase0Post (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  AriscaFiPost bs1 bs2 r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Linked verification environment for `ariscaFiModOf M` over `ariscaRcEnvOf Γ`. -/
@[expose] public def ariscaFiEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M (ariscaRcEnvOf Γ) arisca_check_fi ariscaCheckBytesExtern ariscaFiSpec

end LeanQbe.T.Examples.FastInterp
