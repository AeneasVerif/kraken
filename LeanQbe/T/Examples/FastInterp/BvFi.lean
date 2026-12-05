/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Examples.FastInterp.KissatFi
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Src.Header
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.Base
public import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Bitblast FastInterp Base-0 Thin Wrapper & Observation (`FastInterp.BvFi`)

Definitions only (`0` theorems, `0` edits to `Bitblast/Src/` or `Bitblast/Build/`, `0` `*Lemmas`/
`*Proofs`/`Native`/ISA imports; parametric over any closed Bitblast+Kissat module so 485-fn
`kbMod` / `kbPlanLinkedMod` is never unfolded):
- `bv_solve_fi`: thin 6-argument base-0 C0 adapter checking `len1 >= 16` and `w - po <= n` for
  64-aligned `w = (po + 63) & ~63`, decoding `fuel = *(u64 *)p1`, and forwarding strictly non-null
  `(p1 + 16, len1 - 16, w, n - (w - po), fuel)` to `bv_solve_bytes`.
- `bvSolveBytesExtern`, `bvFiWrapMod`, `bvFiModOf`: parametric single-entry wrapper linker via
  `linkEntry`.
- `BvFiPost`, `bvFiSpec`, `BvFiBase0Post`, `bvFiEnvOf`: canonical base-0 contracts (`rc = 20 →
  BVLogicalExpr.Unsat` and trivial-UNSAT liveness, matching `bvSolveBytesSpec`) ready for `FI6`'s
  `Spec6At`.
- Pure-Lean canonical observation helpers (`BvFiObs`, `bvFiWorkMagic`, `bvFiWorkMagicBA`,
  `bvFiObs`, `bvFiObsList`) distinguishing trivial-SAT (`bvTrivialSatMagic`) from Kissat SAT.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Spec

/-! ## 1. Thin 6-Argument Base-0 C0 Wrapper (`bv_solve_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! bvFi "
extern u64 bv_solve_bytes(u64 prog_ptr, u64 prog_len, u64 work_ptr,
                          u64 work_cap, u64 fuel);

u64 bv_solve_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w - po > n) { return 0ULL; }
  u64 fuel = *(u64 *)p1;
  return bv_solve_bytes(p1 + 16ULL, len1 - 16ULL, w, n - (w - po), fuel);
}
"

/-! ## 2. Parametric Module Linking (`bvFiModOf`) & Input Packing -/

/-- Extern declaration for the 5-argument Bitblast solver entry (`bv_solve_bytes`). -/
@[expose] public def bvSolveBytesExtern : Extern :=
  ⟨"bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `bv_solve_fi`. -/
@[expose] public def bvFiWrapMod : Module :=
  fiEntryWrapMod bv_solve_fi bvSolveBytesExtern

/-- Link `bv_solve_fi` parametrically on top of any Bitblast+Kissat module `M` (e.g.
`kbPlanLinkedMod pkg`, `kbMod`, or `bitblastLinkedModOfPkg P`), keeping `M.fns` untouched as a
prefix. -/
@[expose] public def bvFiModOf (M : Module) : Module :=
  linkEntry M bv_solve_fi bvSolveBytesExtern

/-- Pack `(fuel, seed, prog)` into the FastInterp primary input `ByteArray` (`hdr16 ++ prog`). -/
@[expose] public def bvFiInput1 (fuel : UInt64) (prog : ByteArray)
    (seed : UInt64 := 0) : ByteArray :=
  mkFiInput1 fuel seed prog

/-- Pack `(fuel, seed, prog)` into the FastInterp primary input byte list (`hdr16 ++ prog`). -/
@[expose] public def bvFiInput1List (fuel : UInt64) (prog : List UInt8)
    (seed : UInt64 := 0) : List UInt8 :=
  mkFiInput1List fuel seed prog

/-! ## 3. Canonical Base-0 Contracts & Environments -/

/-- UNSAT soundness + trivial-UNSAT liveness postcondition for `bv_solve_fi`, matching
`bvSolveBytesSpec` on the `FiHdr`-unpacked `BVP1` payload (`FiHdr.payload bs1`). -/
@[expose] public def BvFiPost (bs1 : List UInt8) (po n : BitVec 64) (r : BitVec 64) : Prop :=
  (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse (FiHdr.payload bs1) = some prog → prog.Unsat) ∧
  (16 ≤ bs1.length → fiAlign64PadNat po.toNat ≤ n.toNat →
    bvSolveTrivialUnsatCond fiInnerInPtr (FiHdr.payload bs1) (fiAlign64Bv po)
      (BitVec.ofNat 64 (n.toNat - fiAlign64PadNat po.toNat)) (readU64LE bs1 0) →
    r = 20#64)

/-- Frame-polymorphic UNSAT contract for `bv_solve_fi` at base-0 `p1 = 0`. -/
@[expose] public def bvFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, po, n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', BvFiPost bs1 po n r →
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Canonical `FI6`-ready base-0 relational postcondition for `bv_solve_fi` (UNSAT soundness,
trivial-UNSAT liveness, and restored 3-buffer footprint). -/
@[expose] public def BvFiBase0Post (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  BvFiPost bs1 (fiPtrOut bs1.length bs2.length) (BitVec.ofNat 64 n) r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Linked verification environment for `bvFiModOf M`. -/
@[expose] public def bvFiEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M Γ bv_solve_fi bvSolveBytesExtern bvFiSpec

/-! ## 4. Pure-Lean Canonical Workspace Observation (`(rc, magic, model)`) -/

/-- Read the leading `u64` word at `work_base` (`fiInnerWorkPad len1 len2`) from `out : List UInt8`
(`bvTrivialSatMagic` on trivial SAT, `0` before forwarding to Kissat). -/
@[expose] public def bvFiWorkMagic (len1 len2 : Nat) (out : List UInt8) : BitVec 64 :=
  readU64LE (kissatFiInnerWork len1 len2 out) 0

/-- `ByteArray` counterpart of `bvFiWorkMagic` (zero whole-buffer copy). -/
@[expose] public def bvFiWorkMagicBA (len1 len2 : Nat) (out : ByteArray) : UInt64 :=
  fiReadU64LEBA out (fiInnerWorkPad len1 len2)

/-- Canonical caller-visible observation `(rc, magic, model)` of a Bitblast FastInterp run:
- When `rc = 10` and `magic = bvTrivialSatMagic`, the formula simplified to constant `true`
  (no Kissat model bytes).
- When `rc = 10` and `magic ≠ bvTrivialSatMagic`, `model` holds Kissat's `2 * mv` model bytes.
- Otherwise `magic = 0` and `model` is empty. -/
public structure BvFiObs where
  rc : UInt64
  magic : UInt64
  model : ByteArray
  deriving DecidableEq, Inhabited

/-- Compute `(rc, magic, model)` from `(rc, out)` without copying the full workspace. -/
@[expose] public def bvFiObs (len1 len2 : Nat) (rc : UInt64) (out : ByteArray) : BvFiObs :=
  if rc == 10 then
    let magic := bvFiWorkMagicBA len1 len2 out
    if magic == UInt64.ofBitVec bvTrivialSatMagic then
      ⟨rc, magic, ByteArray.empty⟩
    else
      ⟨rc, magic, kissatFiExtractModelBA len1 len2 out⟩
  else
    ⟨rc, 0, ByteArray.empty⟩

/-- Byte-list counterpart of `bvFiObs` for specification and Theorem B bridging. -/
@[expose] public def bvFiObsList (len1 len2 : Nat) (rc : BitVec 64)
    (out : List UInt8) : BitVec 64 × BitVec 64 × List UInt8 :=
  if rc == 10#64 then
    let magic := bvFiWorkMagic len1 len2 out
    if magic == bvTrivialSatMagic then
      (rc, magic, [])
    else
      (rc, magic, kissatFiExtractModel len1 len2 out)
  else
    (rc, 0#64, [])

end LeanQbe.T.Examples.FastInterp
