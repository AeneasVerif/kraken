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
# CEC v2 Hybrid + ARiSCA Wasm FastInterp Base-0 Thin Wrapper (`FastInterp.CecHybridFi`)

Definitions only (`0` theorems, M1-clean, `0` edits to `Cec/`/`Arisca/`/`Bitblast/`/`Kissat/`,
`0` `*Lemmas`/`*Proofs`/`Native`/ISA imports; purely parametric over any closed guest+host
hybrid module so the 587+310-fn modules are never unfolded):
- `cec_hyb_check_fi`: thin 6-argument base-0 C0 adapter checking `len1 >= 16`, aligning
  `w = (po + 63) & ~63` (rejecting null/overflow `w == 0`, `w - po > n`, `avail < 256`), carving
  disjoint 64-byte-aligned regions strictly inside `[po, po + n)`:
  - `[w, w + 48)`: in-place `CecHybDesc` (`work_ptr`, `work_cap`, `ar_work_ptr`, `ar_work_cap`,
    `wasm_fuel`, `reserved = 0`), with `[w + 48, w + 64)` padding;
  - `[w + 64, w + 88)`: in-place `WasmVmCtx` (`mem_base`, `mem_len`, `mem_cap`), with
    `[w + 88, w + 128)` padding;
  - `[w + 128, w + 128 + wmem_cap)`: Wasm linear memory (`FiHdr.p0` explicit budget, or auto-carve
    50% capped at `0xFFFF0000`, 64-byte aligned; `mem_len = wmem_cap & ~65535`);
  - `[work_ptr, work_ptr + work_cap)`: CEC host workspace (50% of remaining host bytes, 64-aligned,
    satisfying `cec_init_ctx`'s strict `(work & 7) == 0`);
  - `[ar_work_ptr, ar_work_ptr + ar_work_cap)`: ARiSCA checker workspace (remainder, 64-aligned);
  decoding `wasm_fuel` from `FiHdr.p1` (default `2000000000` when `p1 == 0`), and forwarding
  `(p1 + 16, len1 - 16, p2, len2, w + 64, w)` to `cec_check_bytes_hybrid`.
- `cecCheckBytesHybridExtern`, `cecHybFiWrapMod`, `cecHybClosedModOf`, `cecHybClosedEnvOf`,
  `cecHybFiModOf`, `cecHybFiClosedModOf`: parametric closed-module and entry linkers via
  `Module.link` / `linkEntry`.
- Input packers (`cecHybFiInput1`, `cecHybFiInput1List`) and tiered `outlen` sizing helpers.
- `CecHybFiPost`, `cecHybFiSpec`, `CecHybFiBase0Post`, `cecHybFiEnvOf`, `cecHybFiClosedEnvOf`:
  canonical base-0 contracts (`rc ∈ {20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`) ready
  for `FI6`'s `Spec6At`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.FastInterp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Cec.Ref

/-! ## 1. Thin 6-Argument Base-0 C0 Wrapper (`cec_hyb_check_fi`) -/

local elab "fastinterp_c0! " pfx:ident src:str : command =>
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (forceExpose := true) (emitModule := false)

fastinterp_c0! cecHybFi "
extern u64 cec_check_bytes_hybrid(u64 prob_ptr, u64 prob_len,
                                  u64 hints_ptr, u64 hints_len,
                                  u64 vm_ctx, u64 hd_ptr);

u64 cec_hyb_check_fi(u64 p1, u64 len1, u64 p2, u64 len2, u64 po, u64 n) {
  if (len1 < 16ULL) { return 0ULL; }
  u64 w = (po + 63ULL) & (~63ULL);
  if (w == 0ULL) { return 0ULL; }
  if (w - po > n) { return 0ULL; }
  u64 avail = n - (w - po);
  if (avail < 256ULL) { return 0ULL; }
  u64 rem = avail - 128ULL;
  u64 wmem_cap = *(u64 *)p1;
  if (wmem_cap == 0ULL) {
    wmem_cap = rem >> 1ULL;
    if (wmem_cap > 0xFFFF0000ULL) { wmem_cap = 0xFFFF0000ULL; }
  }
  wmem_cap = wmem_cap & (~63ULL);
  if (wmem_cap == 0ULL) { return 0ULL; }
  if (wmem_cap >= rem) { return 0ULL; }
  u64 host_rem = rem - wmem_cap;
  u64 work_cap = (host_rem >> 1ULL) & (~63ULL);
  if (work_cap == 0ULL) { return 0ULL; }
  if (work_cap >= host_rem) { return 0ULL; }
  u64 ar_work_cap = host_rem - work_cap;
  u64 wasm_fuel = *(u64 *)(p1 + 8ULL);
  if (wasm_fuel == 0ULL) { wasm_fuel = 2000000000ULL; }
  u64 vm_ctx = w + 64ULL;
  u64 wmem_ptr = w + 128ULL;
  u64 work_ptr = wmem_ptr + wmem_cap;
  u64 ar_work_ptr = work_ptr + work_cap;
  u64 mem_len = wmem_cap & (~65535ULL);
  *(u64 *)w = work_ptr;
  *(u64 *)(w + 8ULL) = work_cap;
  *(u64 *)(w + 16ULL) = ar_work_ptr;
  *(u64 *)(w + 24ULL) = ar_work_cap;
  *(u64 *)(w + 32ULL) = wasm_fuel;
  *(u64 *)(w + 40ULL) = 0ULL;
  *(u64 *)vm_ctx = wmem_ptr;
  *(u64 *)(vm_ctx + 8ULL) = mem_len;
  *(u64 *)(vm_ctx + 16ULL) = wmem_cap;
  return cec_check_bytes_hybrid(p1 + 16ULL, len1 - 16ULL, p2, len2, vm_ctx, w);
}
"

/-! ## 2. Parametric Closed-Module & Entry Linking, Input Packing & Sizing -/

/-- Extern declaration for the 6-argument hybrid CEC v2 entry (`cec_check_bytes_hybrid`). -/
@[expose] public def cecCheckBytesHybridExtern : Extern :=
  ⟨"cec_check_bytes_hybrid", [i64, i64, i64, i64, i64, i64], [i64]⟩

/-- Standalone 1-function wrapper module exposing `cec_hyb_check_fi`. -/
@[expose] public def cecHybFiWrapMod : Module :=
  fiEntryWrapMod cec_hyb_check_fi cecCheckBytesHybridExtern

/-- Closed hybrid module linking a lowered acyclic Wasm guest `guest` (exporting
`arisca_wasm_solve_aig`, `externs = []`) beneath a hybrid CEC host `host` (e.g.
`cecHybPlanLinkedMod` or `cecHybLinkedModOf K`), keeping both modules opaque. -/
@[expose] public def cecHybClosedModOf (guest host : Module) : Module :=
  guest.link host

/-- Signature-disjoint closed environment for `cecHybClosedModOf guest host`. -/
@[expose] public def cecHybClosedEnvOf (guest : Module) (Γguest : Env)
    (host : Module) (Γhost : Env) : Env :=
  Env.linkUnion guest Γguest host Γhost

/-- Link `cec_hyb_check_fi` parametrically on top of any closed hybrid CEC module `M`
(e.g. `cecHybClosedModOf pkg.topoMod cecHybPlanLinkedMod`), keeping `M.fns` untouched as a
prefix. -/
@[expose] public def cecHybFiModOf (M : Module) : Module :=
  linkEntry M cec_hyb_check_fi cecCheckBytesHybridExtern

/-- Link `guest`, `host`, and `cec_hyb_check_fi` into a closed FastInterp hybrid CEC module. -/
@[expose] public def cecHybFiClosedModOf (guest host : Module) : Module :=
  cecHybFiModOf (cecHybClosedModOf guest host)

/-- Default Wasm instruction fuel (`2,000,000,000`) used when `FiHdr.p1 == 0`. -/
@[expose] public def cecHybFiDefaultWasmFuel : UInt64 := 2000000000

/-- Pack a `CEC2` problem `ByteArray` with `FiHdr`: `p0 = wmemCap` (`0` = auto-carve 50% capped
at `0xFFFF0000`; non-zero = explicit 64-byte-aligned Wasm linear memory budget),
`p1 = wasmFuel` (`0` = default `2000000000`). -/
@[expose] public def cecHybFiInput1 (prob : ByteArray)
    (wmemCap : UInt64 := 0) (wasmFuel : UInt64 := 0) : ByteArray :=
  mkFiInput1 wmemCap wasmFuel prob

/-- Pack a `CEC2` problem byte list with `FiHdr` (`p0 = wmemCap`, `p1 = wasmFuel`). -/
@[expose] public def cecHybFiInput1List (prob : List UInt8)
    (wmemCap : UInt64 := 0) (wasmFuel : UInt64 := 0) : List UInt8 :=
  mkFiInput1List wmemCap wasmFuel prob

/-- Tier-0 Wasm linear memory capacity (`2 MiB`). -/
@[expose] public def cecHybFiTier0WmemCap : Nat := 0x200000

/-- Tier-0 CEC host workspace capacity (`1 MiB`). -/
@[expose] public def cecHybFiTier0WorkCap : Nat := 0x100000

/-- Tier-0 ARiSCA checker workspace capacity (`1 MiB`). -/
@[expose] public def cecHybFiTier0ArWorkCap : Nat := 0x100000

/-- Tier-1 Wasm linear memory capacity (`64 MiB`). -/
@[expose] public def cecHybFiTier1WmemCap : Nat := 0x4000000

/-- Tier-1 CEC host workspace capacity (`16 MiB`). -/
@[expose] public def cecHybFiTier1WorkCap : Nat := 0x1000000

/-- Tier-1 ARiSCA checker workspace capacity (`16 MiB`). -/
@[expose] public def cecHybFiTier1ArWorkCap : Nat := 0x1000000

/-- Output buffer size guaranteeing `wmemCap`, `>= workCap`, and `>= arWorkCap` bytes after up to
`63` bytes of alignment padding, `128` bytes of in-place `CecHybDesc` + `WasmVmCtx` headers, and
up to `64` bytes of 64-byte split rounding. -/
@[expose] public def cecHybFiOutlen (wmemCap workCap arWorkCap : Nat) : Nat :=
  wmemCap + 2 * max workCap arWorkCap + 256

/-- Default input-scaled `outlen` policy for hybrid CEC (`4.125 MiB .. 96 MiB`): auto-carves
`>= 2 MiB` page-aligned Wasm memory, `>= 1 MiB` CEC workspace, and `>= 1 MiB` ARiSCA workspace
at tier 0, escalating up to `96 MiB`. -/
@[expose] public def cecHybFiOutlenPolicy : FiOutlenPolicy :=
  { mul := 64, add := 128 * 1024, minBytes := 0x420000, maxBytes := 0x6000000 }

/-! ## 3. Canonical Base-0 Contracts & Environments -/

/-- Return-code postcondition for `cec_hyb_check_fi`: `rc ∈ {20, 10, 0}`, `20 → MiterEquiv`,
`10 → MiterNonEquiv` on the `FiHdr`-unpacked `CEC2` payload (`FiHdr.payload bs1`). -/
@[expose] public def CecHybFiPost (bs1 : List UInt8) (r : BitVec 64) : Prop :=
  (r = 20#64 ∨ r = 10#64 ∨ r = 0#64) ∧
  (r = 20#64 → ∃ p : CecProb, parseCecProb (FiHdr.payload bs1) = some p ∧ MiterEquiv p.toMiter) ∧
  (r = 10#64 → ∃ p : CecProb, parseCecProb (FiHdr.payload bs1) = some p ∧ MiterNonEquiv p.toMiter)

/-- Frame-polymorphic base-0 contract for `cec_hyb_check_fi` at `p1 = 0`. -/
@[expose] public def cecHybFiSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m Q _ =>
    ∃ (bs1 bs2 : List UInt8) (R : Mem 64 → Prop),
      p1 = 0#64 ∧
      len1 = BitVec.ofNat 64 bs1.length ∧
      len2 = BitVec.ofNat 64 bs2.length ∧
      bs1.length < 2 ^ 64 ∧
      bs2.length < 2 ^ 64 ∧
      po.toNat + n.toNat < 2 ^ 64 ∧
      (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m ∧
      ∀ r m', CecHybFiPost bs1 r →
        (bytes 0#64 bs1 ⋆ bytes p2 bs2 ⋆ region po n.toNat ⋆ R) m' → Q (r, ()) m'

/-- Canonical `FI6`-ready base-0 relational postcondition for `cec_hyb_check_fi`
(`rc ∈ {20, 10, 0}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`, and restored 3-buffer footprint). -/
@[expose] public def CecHybFiBase0Post (bs1 bs2 : List UInt8) (n : Nat)
    (r : BitVec 64) (m' : Mem 64) : Prop :=
  CecHybFiPost bs1 r ∧
  (bytes 0#64 bs1 ⋆ bytes (fiPtr2 bs1.length) bs2 ⋆
    region (fiPtrOut bs1.length bs2.length) n) m'

/-- Linked verification environment for `cecHybFiModOf M`. -/
@[expose] public def cecHybFiEnvOf (M : Module) (Γ : Env) : Env :=
  linkEntryEnv M Γ cec_hyb_check_fi cecCheckBytesHybridExtern cecHybFiSpec

/-- Linked verification environment for `cecHybFiClosedModOf guest host`. -/
@[expose] public def cecHybFiClosedEnvOf (guest : Module) (Γguest : Env)
    (host : Module) (Γhost : Env) : Env :=
  cecHybFiEnvOf (cecHybClosedModOf guest host) (cecHybClosedEnvOf guest Γguest host Γhost)

end LeanQbe.T.Examples.FastInterp
