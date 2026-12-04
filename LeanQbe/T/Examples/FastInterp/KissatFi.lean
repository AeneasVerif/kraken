/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import Std.Sat.CNF.Basic
public import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Kissat FastInterp Base-0 Thin Wrapper & Model Extraction (`FastInterp.KissatFi`)

Definitions only (`0` theorems, `0` edits to `Kissat/Src/` or `Kissat/Build/`):
- `kissat_solve_fi`: thin 6-argument base-0 C0 adapter unpacking `fuel = *(u64 *)p1`, checking
  `len1 >= 16` and `w - po <= n` for `w = (po + 63) & ~63`, and forwarding to
  `kissat_solve_bytes(p1 + 16, len1 - 16, w, n - (w - po), fuel)`.
- `kissatFiWrapMod`, `kissatFiModOfMod`, `kissatFiModOf`, `kissatFiModOfDual`: parametric
  linked modules working identically for 421-fn, plan-inlined, and future 460-fn Kissat.
- `KissatFiPost`, `KissatFiDualPost`, `kissatFiSpec`, `kissatFiDualSpec`, `KissatFiBase0Post`,
  `KissatFiBase0DualPost`, `kissatFiEnvOf`, `kissatFiDualEnvOf`: canonical contracts ready to
  instantiate `FI6`'s `Spec6At`.
- Pure-Lean workspace observation, SAT model extraction (`kissatFiExtractModel`,
  `kissatFiExtractModelBA`, `kissatFiObs`), and model re-checker (`kissatFiRecheckModel`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.Sat
open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Solver

/-! ## 1. Thin 6-Argument Base-0 C0 Wrapper (`kissat_solve_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! kissatFi "
extern u64 kissat_solve_bytes(u64 cnf_ptr, u64 cnf_len, u64 work_ptr,
                              u64 work_cap, u64 fuel);

u64 kissat_solve_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w - po > n) { return 0ULL; }
  u64 fuel = *(u64 *)p1;
  return kissat_solve_bytes(p1 + 16ULL, len1 - 16ULL, w, n - (w - po), fuel);
}
"

/-! ## 2. Parametric Module Linking (`kissatFiModOf`) -/

/-- Extern declaration for the 5-argument Kissat solver entry. -/
@[expose] public def kissatSolveBytesExtern : Extern :=
  ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `kissat_solve_fi`. -/
@[expose] public def kissatFiWrapMod : Module :=
  fiEntryWrapMod kissat_solve_fi kissatSolveBytesExtern

/-- Link `kissat_solve_fi` on top of any Kissat-compatible module `M` (421-fn, plan-inlined,
or future 460-fn). -/
@[expose] public def kissatFiModOfMod (M : Module) : Module :=
  linkEntry M kissat_solve_fi kissatSolveBytesExtern

/-- Link `kissat_solve_fi` on top of any `P : KissatUnsatPkg`. -/
@[expose] public def kissatFiModOf (P : KissatUnsatPkg) : Module :=
  kissatFiModOfMod P.mod

/-- Link `kissat_solve_fi` on top of any `P : KissatDualPkg`. -/
@[expose] public def kissatFiModOfDual (P : KissatDualPkg) : Module :=
  kissatFiModOf P.toKissatUnsatPkg

/-- Pack `(fuel, seed, cnf)` into the FastInterp primary input `ByteArray` (`hdr16 ++ cnf`). -/
@[expose] public def kissatFiInput1 (fuel : UInt64) (cnf : ByteArray)
    (seed : UInt64 := 0) : ByteArray :=
  mkFiInput1 fuel seed cnf

/-- Pack `(fuel, seed, cnf)` into the FastInterp primary input byte list (`hdr16 ++ cnf`). -/
@[expose] public def kissatFiInput1List (fuel : UInt64) (cnf : List UInt8)
    (seed : UInt64 := 0) : List UInt8 :=
  mkFiInput1List fuel seed cnf

/-! ## 3. Canonical Base-0 Contracts & Environments -/

/-- UNSAT-only + deterministic `UnitUnsatForced` postcondition for `kissat_solve_fi`. -/
@[expose] public def KissatFiPost (bs1 : List UInt8) (po n : BitVec 64) (r : BitVec 64) : Prop :=
  (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
  (r = 20#64 → ∃ cnf, parseDimacs (FiHdr.payload bs1) = some cnf ∧ cnf.Unsat) ∧
  (16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
    UnitUnsatForced (FiHdr.payload bs1) fiInnerInPtr (fiAlign64Bv po)
      (readU64LE bs1 0) (n.toNat - fiAlign64PadNat po.toNat) → r = 20#64)

/-- Dual SAT+UNSAT + deterministic `UnitUnsatForced` postcondition for `kissat_solve_fi`. -/
@[expose] public def KissatFiDualPost (bs1 : List UInt8) (po n : BitVec 64)
    (r : BitVec 64) : Prop :=
  KissatFiPost bs1 po n r ∧
  (r = 10#64 → ∃ cnf α, parseDimacs (FiHdr.payload bs1) = some cnf ∧ cnf.Sat α)

/-- Frame-polymorphic UNSAT contract for `kissat_solve_fi` at base-0 `p1 = 0`. -/
@[expose] public def kissatFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, po, n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', KissatFiPost bs1 po n r →
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Frame-polymorphic dual SAT+UNSAT contract for `kissat_solve_fi` at base-0 `p1 = 0`. -/
@[expose] public def kissatFiDualSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, po, n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', KissatFiDualPost bs1 po n r →
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Canonical `FI6`-ready base-0 relational postcondition (UNSAT + `UnitUnsatForced`). -/
@[expose] public def KissatFiBase0Post (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  KissatFiPost bs1 (fiPtrOut bs1.length bs2.length) (BitVec.ofNat 64 n) r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Canonical `FI6`-ready base-0 relational postcondition with dual SAT+UNSAT soundness. -/
@[expose] public def KissatFiBase0DualPost (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  KissatFiDualPost bs1 (fiPtrOut bs1.length bs2.length) (BitVec.ofNat 64 n) r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Linked verification environment for `kissatFiModOf P` (UNSAT package). -/
@[expose] public def kissatFiEnvOf (P : KissatUnsatPkg) : Env :=
  linkEntryEnv P.mod P.env kissat_solve_fi kissatSolveBytesExtern kissatFiSpec

/-- Linked verification environment for `kissatFiModOfDual P` (dual SAT+UNSAT package). -/
@[expose] public def kissatFiDualEnvOf (P : KissatDualPkg) : Env :=
  linkEntryEnv P.mod P.env kissat_solve_fi kissatSolveBytesExtern kissatFiDualSpec

/-! ## 4. Pure-Lean Workspace Observation, Model Extraction & Re-Check -/

/-- Drop the `[0, 63]`-byte alignment gap from the returned `out` buffer to obtain the inner
workspace slice starting at `fiInnerWorkPtr len1 len2`. -/
@[expose] public def kissatFiInnerWork (len1 len2 : Nat) (out : List UInt8) : List UInt8 :=
  out.drop (fiInnerWorkPad len1 len2)

/-- `ByteArray` counterpart of `kissatFiInnerWork`. -/
@[expose] public def kissatFiInnerWorkBA (len1 len2 : Nat) (out : ByteArray) : ByteArray :=
  out.extract (fiInnerWorkPad len1 len2) out.size

/-- Extract the `2 * mv` SAT model bytes from the returned `out` byte list. -/
@[expose] public def kissatFiExtractModel (len1 len2 : Nat) (out : List UInt8) : List UInt8 :=
  extractSolverModel (fiInnerWorkPtr len1 len2) (kissatFiInnerWork len1 len2 out)

/-- Extract the `2 * mv` SAT model bytes directly from the returned `out : ByteArray` without
copying the full workspace (`0` whole-buffer conversion). -/
@[expose] public def kissatFiExtractModelBA (len1 len2 : Nat) (out : ByteArray) : ByteArray :=
  let pad := fiInnerWorkPad len1 len2
  let workPtr := fiAlign64 (UInt64.ofNat (len1 + len2))
  let mv := (fiReadU64LEBA out (pad + 2304)).toNat
  let valsPtr := fiReadU64LEBA out (pad + 2368)
  let valsOff := (valsPtr - workPtr).toNat
  out.extract (pad + valsOff) (pad + valsOff + 2 * mv)

/-- Canonical caller-visible observation `(rc, model)` of a Kissat FastInterp run. -/
public structure KissatFiObs where
  rc : UInt64
  model : ByteArray
  deriving DecidableEq, Inhabited

/-- Compute `(rc, model)` from `(rc, out)` without copying `out`: extracts `2 * mv` model bytes
only when `rc == 10`. -/
@[expose] public def kissatFiObs (len1 len2 : Nat) (rc : UInt64) (out : ByteArray) : KissatFiObs :=
  if rc == 10 then ⟨rc, kissatFiExtractModelBA len1 len2 out⟩ else ⟨rc, ByteArray.empty⟩

/-- Byte-list counterpart of `kissatFiObs` for specification and Theorem B bridging. -/
@[expose] public def kissatFiObsList (len1 len2 : Nat) (rc : BitVec 64)
    (out : List UInt8) : BitVec 64 × List UInt8 :=
  if rc == 10#64 then (rc, kissatFiExtractModel len1 len2 out) else (rc, [])

/-- Boolean assignment induced by Kissat's `values[2 * (v - 1)]` signed-`i8` byte array
(positive `1..127` means `true`, matching `Kissat.Spec.Dimacs.i8BytePos`). -/
@[expose] public def kissatModelAssign (model : List UInt8) (v : Nat) : Bool :=
  if v == 0 then false
  else
    let b := model.getD (2 * (v - 1)) 0
    0 < b.toNat && b.toNat < 128

/-- Linear-time pure-Lean SAT model re-checker on extracted `model` bytes against DIMACS `cnf`. -/
@[expose] public def kissatFiRecheckModel (cnfBytes model : List UInt8) : Bool :=
  match parseDimacs cnfBytes with
  | none => false
  | some cnf => cnf.eval (kissatModelAssign model)

/-- `ByteArray` wrapper for `kissatFiRecheckModel`. -/
@[expose] public def kissatFiRecheckModelBA (cnf model : ByteArray) : Bool :=
  kissatFiRecheckModel cnf.toList model.toList

end LeanQbe.T.Examples.FastInterp
