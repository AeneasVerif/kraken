/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.Elab

/-!
# Bitblast+Arisca FastInterp Base-0 Thin Wrapper (`FastInterp.BvAriscaFi`)

Definitions only (`0` theorems, M1-clean, `0` edits to `Bitblast/` or `Arisca/`, `0` `*Lemmas`/
`*Proofs`/`Native`/`Kissat`/ISA imports; purely parametric over any closed Bitblast+Arisca module
so `baClosedMod pkg` is never unfolded):
- `bv_arisca_solve_fi`: thin 6-argument base-0 C0 adapter checking `len1 >= 16`, aligning
  `w = (po + 63) & ~63` (rejecting null/overflow `w == 0` or `w - po > n`), carving 64-byte-aligned
  disjoint Wasm linear memory `[w, w + wmem_cap)` and solver workspace
  `[w + wmem_cap, w + avail)` strictly inside `[po, po + n)` (using `FiHdr.p0` as optional explicit
  `wmem_cap`, or auto-carving 75% capped at `0xFFFF0000` when `p0 == 0`), and forwarding strictly
  non-null `(p1 + 16, len1 - 16, w, wmem_cap, w + wmem_cap, avail - wmem_cap)` to
  `bv_solve_bytes_arisca_native`.
- `bvSolveBytesAriscaNativeExtern`, `bvAriscaFiWrapMod`, `bvAriscaFiModOf`: parametric single-entry
  wrapper linker via `linkEntry`.
- Input packers (`bvAriscaFiInput1`, `bvAriscaFiInput1List`) and tiered `outlen` sizing helpers
  (`bvAriscaFiOutlen`, `bvAriscaFiOutlenPolicy`).
- `BvAriscaFiPost`, `bvAriscaFiSpec`, `BvAriscaFiBase0Post`, `bvAriscaFiEnvOf`: canonical base-0
  contracts (`rc = 20 → BVLogicalExpr.Unsat`, matching `Bitblast.Proofs.AriscaNative`) ready for
  `FI6`'s `Spec6At`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg

/-! ## 1. Thin 6-Argument Base-0 C0 Wrapper (`bv_arisca_solve_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! bvAriscaFi "
extern u64 bv_solve_bytes_arisca_native(u64 prog_ptr, u64 prog_len,
                                        u64 wmem_ptr, u64 wmem_cap,
                                        u64 work_ptr, u64 work_cap);

u64 bv_arisca_solve_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w == 0ULL) { return 0ULL; }
  if (w - po > n) { return 0ULL; }
  u64 avail = n - (w - po);
  u64 wmem_cap = *(u64 *)p1;
  if (wmem_cap == 0ULL) {
    wmem_cap = avail - (avail >> 2ULL);
    if (wmem_cap > 0xFFFF0000ULL) { wmem_cap = 0xFFFF0000ULL; }
  }
  wmem_cap = wmem_cap & (~63ULL);
  if (wmem_cap == 0ULL) { return 0ULL; }
  if (wmem_cap >= avail) { return 0ULL; }
  u64 work_ptr = w + wmem_cap;
  u64 work_cap = avail - wmem_cap;
  return bv_solve_bytes_arisca_native(p1 + 16ULL, len1 - 16ULL,
                                      w, wmem_cap, work_ptr, work_cap);
}
"

/-! ## 2. Parametric Module Linking (`bvAriscaFiModOf`), Input Packing & Sizing -/

/-- Extern declaration for the 6-argument Bitblast+Arisca closed native entry
(`bv_solve_bytes_arisca_native`). -/
@[expose] public def bvSolveBytesAriscaNativeExtern : Extern :=
  ⟨"bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `bv_arisca_solve_fi`. -/
@[expose] public def bvAriscaFiWrapMod : Module :=
  fiEntryWrapMod bv_arisca_solve_fi bvSolveBytesAriscaNativeExtern

/-- Link `bv_arisca_solve_fi` parametrically on top of any closed Bitblast+Arisca module `M`
(e.g. `baClosedMod pkg`), keeping `M.fns` opaque and untouched as a prefix. -/
@[expose] public def bvAriscaFiModOf (M : Module) : Module :=
  linkEntry M bv_arisca_solve_fi bvSolveBytesAriscaNativeExtern

/-- Pack a `BVP1` program `ByteArray` with `FiHdr`: `p0 = wmemCap` (`0` = auto-carve 75% capped at
`0xFFFF0000`; non-zero = explicit 64-byte-aligned Wasm linear memory budget), `p1 = reserved`. -/
@[expose] public def bvAriscaFiInput1 (prog : ByteArray)
    (wmemCap : UInt64 := 0) (reserved : UInt64 := 0) : ByteArray :=
  mkFiInput1 wmemCap reserved prog

/-- Pack a `BVP1` program byte list with `FiHdr` (`p0 = wmemCap`, `p1 = reserved`). -/
@[expose] public def bvAriscaFiInput1List (prog : List UInt8)
    (wmemCap : UInt64 := 0) (reserved : UInt64 := 0) : List UInt8 :=
  mkFiInput1List wmemCap reserved prog

/-- Tier-0 Wasm linear memory capacity (`2 MiB`, matching `Native.AriscaWasm.tier0WmemCap`). -/
@[expose] public def bvAriscaFiTier0WmemCap : Nat := 0x200000

/-- Tier-0 host workspace capacity (`64 KiB`, matching `Native.AriscaWasm.tier0WorkCap`). -/
@[expose] public def bvAriscaFiTier0WorkCap : Nat := 0x10000

/-- Tier-1 Wasm linear memory capacity (`64 MiB`, matching `Native.AriscaWasm.tier1WmemCap`). -/
@[expose] public def bvAriscaFiTier1WmemCap : Nat := 0x4000000

/-- Tier-1 host workspace capacity (`16 MiB`, matching `Native.AriscaWasm.tier1WorkCap`). -/
@[expose] public def bvAriscaFiTier1WorkCap : Nat := 0x1000000

/-- Output buffer size guaranteeing at least `wmemCap + workCap` bytes after up to `63` bytes of
64-byte alignment padding at `po`. -/
@[expose] public def bvAriscaFiOutlen (wmemCap workCap : Nat) : Nat :=
  wmemCap + workCap + 64

/-- Default input-scaled `outlen` policy for Bitblast+Arisca (`2.125 MiB .. 80 MiB`): auto-carves
`>= 1.5 MiB` Wasm memory and `>= 512 KiB` host workspace at tier 0, escalating to `80 MiB`. -/
@[expose] public def bvAriscaFiOutlenPolicy : FiOutlenPolicy :=
  { mul := 64, add := 64 * 1024, minBytes := 0x220000, maxBytes := 0x5000000 }

/-! ## 3. Canonical Base-0 Contracts & Environments -/

/-- UNSAT soundness postcondition for `bv_arisca_solve_fi`, matching `bvSolveBytesAriscaNativeSpec`
on the `FiHdr`-unpacked `BVP1` payload (`FiHdr.payload bs1`). -/
@[expose] public def BvAriscaFiPost (bs1 : List UInt8) (r : BitVec 64) : Prop :=
  r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse (FiHdr.payload bs1) = some prog → prog.Unsat

/-- Frame-polymorphic UNSAT contract for `bv_arisca_solve_fi` at base-0 `p1 = 0`. -/
@[expose] public def bvAriscaFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, _p2, _len2, po, n, ()) m Q _ =>
    ∃ (bs1 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      bs1.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', BvAriscaFiPost bs1 r →
        (bytes 0#64 bs1 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Canonical `FI6`-ready base-0 relational postcondition for `bv_arisca_solve_fi` (UNSAT
soundness and restored 3-buffer footprint). -/
@[expose] public def BvAriscaFiBase0Post (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  BvAriscaFiPost bs1 r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Linked verification environment for `bvAriscaFiModOf M`. -/
@[expose] public def bvAriscaFiEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M Γ bv_arisca_solve_fi bvSolveBytesAriscaNativeExtern bvAriscaFiSpec

end LeanQbe.T.Examples.FastInterp
