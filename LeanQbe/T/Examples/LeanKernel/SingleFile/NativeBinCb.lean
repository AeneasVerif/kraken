/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.Native.Qbe3Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parametric `.data.rel.ro` Multi-Binary Dispatch Callback (`SingleFile/NativeBinCb`)

100% architecture-free (`0` ISA imports, `<= std3`, `0` `stackalloc`, `<= 6` args, `0` `.exit`,
`0` `UpstreamEnv`, **ZERO edits to `SingleFile/Kernel.lean`**) multi-binary native acceleration
dispatch callback for the single-file Lean 4.38.0 kernel:

1. **Arbitrary-`slab_ptr`, `rc`-Only Trigger (`evalNativeBinRc`):**
   `evalNativeBinRc mod fn b0 b1 workCap hwp :=`
   `(evalQbe3Wp mod fn b0 b1 (zeroByteArray workCap) hwp).1`
   returns ONLY `rc : UInt64` (`outs = #[]`), requiring NO fixed virtual address `0x1000000000`
   and NO `b2'` readback, so it executes safely inside ANY caller-supplied `slab_ptr`!
2. **Parametric Fixed-Stride `.data.rel.ro` Table (`LkSfNativeBinEntry`, `40` B/entry):**
   Instead of hardcoding any solver, each entry `(trigger_name_ptr, trigger_name_len, fn_ptr,
   max_work_cap, out_len)` registers one verified 6-arg `(p0, l0, p1, l1, p2, l2) → rc` binary
   (`bv_solve_bytes_buf`, `cec_check_bytes`, `arisca_check_bytes`, `bv_solve_bytes_arisca_native`,
   etc.). `mkNativeBinRodataDefs` emits the `.rodata` trigger-name byte strings and `.data.rel.ro`
   relocated table (`RodataItem.roPtr` + `RodataItem.fnPtr`) for ANY `entries` list!
3. **Verified C0/C++0 Callback (`lk_sf_native_bin_cb`, `16` small acyclic functions):**
   - Rejects null pointers, `env->upstream_env != 0`, and non-ground terms.
   - Matches `e = ((((Const trigName []) b0_lit) b1_lit) workCap_lit) hwp` against the
     `.data.rel.ro` table via `lk_sf_nb_ro_name_eq_dotted` (exact dotted-`Name` byte compare, `0`
     allocations) + `out_len == 0` + `fn_ptr != 0`.
   - Decodes compact `b0, b1` (`SizedBytes` `Nat`s) + `workCap`, enforcing
     `b0_len + b1_len + workCap ≤ qbe3MaxBytes` (`0x1000000000`) and `workCap ≤ max_work_cap`.
   - Proof-gates `hwp`: `lk_sf_check_expr_std3` + `lk_sf_verify_env_pinned` + empty-`lctx`
     non-reentrant (`hooks = NULL`) `lk_tc_check` & `lk_tc_is_def_eq` against the constructed
     `Qbe3WpSingleton` type.
   - Allocates `b0`, `b1`, and zeroed `work` (`workCap` bytes) from `c0_mheap_malloc(&rt->mh, ...)`,
     invokes `fn_ptr(b0_ptr, b0_len, b1_ptr, b1_len, work_ptr, workCap)` via verified `callInd`,
     frees `work`, `b1`, `b0` immediately via `c0_mheap_free` (`0` leaks on EVERY path!), and
     returns the compact `UInt64` literal `Expr` (`App UInt64.ofNat (NatLit rc)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.NativeBinCb leaked arch imports: {arch.toList}"

public section

/-! ## 1. Pure-Lean `evalNativeBinRc` Trigger & Parametric `.data.rel.ro` Descriptor -/

/-- `rc`-only (`outs = #[]`) native-binary evaluation trigger: defined directly as the first
projection of `evalQbe3Wp` on `(b0, b1, zeroByteArray workCap)`. Requires NO fixed virtual address
`0x1000000000` and NO `b2'` readback, so it executes safely inside ANY caller-supplied `slab_ptr`!
-/
@[expose] def evalNativeBinRc (mod : Module) (fn : Sym) (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray workCap)) : UInt64 :=
  (evalQbe3Wp mod fn b0 b1 (zeroByteArray workCap) hwp).1

/-- Definitional proof irrelevance of `evalNativeBinRc` (`rfl`). -/
theorem evalNativeBinRc_irrel (mod : Module) (fn : Sym) (b0 b1 : ByteArray) (workCap : Nat)
    (h₁ h₂ : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc mod fn b0 b1 workCap h₁ = evalNativeBinRc mod fn b0 b1 workCap h₂ :=
  rfl

/-- Exact definitional unfolding `evalNativeBinRc = (evalQbe3Wp ...).1`. -/
theorem evalNativeBinRc_eq_fst (mod : Module) (fn : Sym) (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton mod fn b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc mod fn b0 b1 workCap hwp =
      (evalQbe3Wp mod fn b0 b1 (zeroByteArray workCap) hwp).1 :=
  rfl

/-- Arch-free descriptor for one verified 6-arg `(p0, l0, p1, l1, p2, l2) → rc` native binary
registered in the parametric `.data.rel.ro` dispatch table (`opsDet = true`, `noStackAlloc = true`,
`externs = []`, `exits = []`). -/
structure VerifiedNativeBin where
  /-- Dotted Lean trigger name (e.g. `"LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"`). -/
  triggerName : String
  /-- Verified closed QBE unit (`externs = []`, `exits = []`, `opsDet = true`). -/
  unit : QbeUnit
  /-- Exported 6-arg `[i64, i64, i64, i64, i64, i64] → [i64]` entry symbol inside `unit.mod`. -/
  fn : Sym
  /-- Maximum allowed scratch capacity `workCap` in bytes (`≤ qbe3MaxBytes`). -/
  maxWorkCap : Nat
  /-- Output byte readback length (`0` for `rc`-only `evalNativeBinRc`). -/
  outLen : Nat := 0
  externs_nil : unit.mod.externs = []
  exits_nil : unit.mod.exits = []
  opsDet : unit.mod.opsDet = true
  fn_mem : ∃ body : Func qbe3Sig [i64], (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ unit.mod.fns
  trigName_nonempty : 0 < triggerName.utf8ByteSize
  maxWorkCap_le : maxWorkCap ≤ qbe3MaxBytes
  outLen_zero : outLen = 0

/-- Every `VerifiedNativeBin` has `unit.mod.noStackAlloc = true` (derived from `opsDet = true`). -/
theorem VerifiedNativeBin.noStackAlloc (b : VerifiedNativeBin) : b.unit.mod.noStackAlloc = true :=
  (ModuleNoStackAlloc.of_opsDet b.opsDet).noStackAlloc

/-- Convert a `NativeBinCb.VerifiedNativeBin` (with verified x86-64/AArch64 `stackBound`) into
`SingleFile/NativeBinSpec.VerifiedNativeBin` for zero-duplication Wave-C integration. -/
@[expose] def VerifiedNativeBin.toSpecBin (stackBound : Nat) (b : VerifiedNativeBin) :
    SingleFile.NativeBinSpec.VerifiedNativeBin where
  triggerName  := b.triggerName
  entrySym     := b.fn
  unit         := b.unit
  stackBound   := stackBound
  opsDet       := b.opsDet
  noStackAlloc := b.noStackAlloc
  externsNil   := b.externs_nil
  outLen       := b.outLen

/-- Lift any `SingleFile/NativeBinSpec.VerifiedNativeBin` with `exits = []`, non-empty trigger
name, `outLen = 0`, and entry membership into a `NativeBinCb.VerifiedNativeBin`. -/
@[expose] def VerifiedNativeBin.ofSpecBin (b : SingleFile.NativeBinSpec.VerifiedNativeBin)
    (maxWorkCap : Nat)
    (exits_nil : b.unit.mod.exits = [])
    (fn_mem : ∃ body : Func qbe3Sig [i64],
      (⟨b.entrySym, qbe3Sig, [i64], body⟩ : Fn) ∈ b.unit.mod.fns)
    (trigName_nonempty : 0 < b.triggerName.utf8ByteSize)
    (maxWorkCap_le : maxWorkCap ≤ qbe3MaxBytes)
    (outLen_zero : b.outLen = 0) : VerifiedNativeBin where
  triggerName       := b.triggerName
  unit              := b.unit
  fn                := b.entrySym
  maxWorkCap        := maxWorkCap
  outLen            := b.outLen
  externs_nil       := b.externsNil
  exits_nil         := exits_nil
  opsDet            := b.opsDet
  fn_mem            := fn_mem
  trigName_nonempty := trigName_nonempty
  maxWorkCap_le     := maxWorkCap_le
  outLen_zero       := outLen_zero

/-- Exact round-trip identity `(VerifiedNativeBin.ofSpecBin b ...).toSpecBin b.stackBound = b`. -/
theorem VerifiedNativeBin.toSpecBin_ofSpecBin (b : SingleFile.NativeBinSpec.VerifiedNativeBin)
    (maxWorkCap : Nat) (exits_nil : b.unit.mod.exits = [])
    (fn_mem : ∃ body : Func qbe3Sig [i64],
      (⟨b.entrySym, qbe3Sig, [i64], body⟩ : Fn) ∈ b.unit.mod.fns)
    (trigName_nonempty : 0 < b.triggerName.utf8ByteSize)
    (maxWorkCap_le : maxWorkCap ≤ qbe3MaxBytes)
    (outLen_zero : b.outLen = 0) :
    (VerifiedNativeBin.ofSpecBin b maxWorkCap exits_nil fn_mem trigName_nonempty
      maxWorkCap_le outLen_zero).toSpecBin b.stackBound = b := by
  cases b; rfl

/-- Definitional identity (`rfl`) unifying `NativeBinCb.evalNativeBinRc` and
`NativeBinSpec.evalNativeBinRc`. -/
theorem evalNativeBinRc_eq_spec (stackBound : Nat) (b : VerifiedNativeBin)
    (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton b.unit.mod b.fn b0 b1 (zeroByteArray workCap)) :
    evalNativeBinRc b.unit.mod b.fn b0 b1 workCap hwp =
      SingleFile.NativeBinSpec.evalNativeBinRc (b.toSpecBin stackBound) b0 b1 workCap hwp :=
  rfl

/-- Computable `.data.rel.ro` dispatch-table entry record (exact 40-byte ABI payload). -/
structure NativeBinTableEntry where
  /-- Local `.rodata` symbol holding `triggerName.toUTF8` bytes. -/
  roNameSym : Sym
  /-- Dotted Lean trigger name bytes (no trailing NUL). -/
  triggerName : String
  /-- Exported verified 6-arg native binary function symbol (`.fnPtr` relocation target). -/
  fnSym : Sym
  /-- Maximum allowed `workCap` in bytes (`u64`). -/
  maxWorkCap : Nat
  /-- Output byte readback length (`0` for `rc`-only `evalNativeBinRc`). -/
  outLen : Nat := 0
  deriving DecidableEq, Repr

/-- Extract the computable `.data.rel.ro` table entry from a `VerifiedNativeBin`. -/
@[expose] def VerifiedNativeBin.toTableEntry (roNameSym : Sym) (b : VerifiedNativeBin) :
    NativeBinTableEntry :=
  { roNameSym, triggerName := b.triggerName, fnSym := b.fn,
    maxWorkCap := b.maxWorkCap, outLen := b.outLen }

/-- Canonical fixed-stride byte size (`40` B) of `LkSfNativeBinEntry`. -/
@[expose] def lkSfNativeBinEntryStride : Nat := 40

/-- Emit the `.rodata` trigger-name string definitions followed by the 8-byte-aligned fixed-stride
(`40` B/entry) `.data.rel.ro` dispatch table `tableSym` with `.roPtr` (trigger name) and `.fnPtr`
(verified binary code pointer) relocations for ANY `entries : List NativeBinTableEntry`! -/
@[expose] def mkNativeBinRodataDefs (tableSym : Sym) (entries : List NativeBinTableEntry) :
    List RodataDef :=
  let strDefs : List RodataDef := entries.map fun e =>
    RodataDef.ofBytes e.roNameSym e.triggerName.toUTF8 (align := 1) (isGlobal := false)
  let tblItems : List RodataItem := entries.flatMap fun e =>
    [ .roPtr e.roNameSym 0
    , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize)).toArray)
    , .fnPtr e.fnSym
    , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap)).toArray)
    , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.outLen)).toArray) ]
  strDefs ++ [{ name := tableSym, align := 8, items := tblItems, isGlobal := true }]

private theorem listByteSize_append (xs ys : List RodataItem) :
    RodataItem.listByteSize (xs ++ ys) =
      RodataItem.listByteSize xs + RodataItem.listByteSize ys := by
  induction xs with
  | nil =>
    change RodataItem.listByteSize ys = 0 + RodataItem.listByteSize ys
    exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change x.byteSize + RodataItem.listByteSize (xs ++ ys) =
      (x.byteSize + RodataItem.listByteSize xs) + RodataItem.listByteSize ys
    rw [ih, Nat.add_assoc]

/-- Each entry in `mkNativeBinRodataDefs` contributes exactly `40` bytes
(`lkSfNativeBinEntryStride`). -/
theorem mkNativeBinRodataDefs_tableByteSize (entries : List NativeBinTableEntry) :
    RodataItem.listByteSize
      (entries.flatMap fun e =>
        [ .roPtr e.roNameSym 0
        , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize)).toArray)
        , .fnPtr e.fnSym
        , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap)).toArray)
        , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.outLen)).toArray) ]) =
      entries.length * lkSfNativeBinEntryStride := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, listByteSize_append, ih, List.length_cons,
      lkSfNativeBinEntryStride]
    have h1 : RodataItem.listByteSize
        [ .roPtr e.roNameSym 0
        , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize)).toArray)
        , .fnPtr e.fnSym
        , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap)).toArray)
        , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.outLen)).toArray) ] = 40 := by
      change 8 +
          ((ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize)).toArray).size +
          (8 + ((ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap)).toArray).size +
          ((ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.outLen)).toArray).size + 0)))) = 40
      simp [u64ToLeBytes, ByteArray.size]
    rw [h1]; omega

/-! ## 2. C++0 ABI Header (`lk_sf_native_bin.hpp`) & Parametric `lk_sf_native_bin_cb` -/

cpp0_header! "lk_sf_native_bin.hpp" "
#ifndef LK_SF_NATIVE_BIN_HPP
#define LK_SF_NATIVE_BIN_HPP

#include \"lk_single_file.hpp\"

/* Exact mirrors of LeanQbe.T.Native.qbe3MaxBytes (64 GiB) and table safety cap. */
#define LK_NB_QBE3_MAX_BYTES    0x1000000000ULL
#define LK_NB_MAX_TABLE_ENTRIES 1024ULL
#define LK_NB_NAME_STR_TAG      1u

/* Verified 6-arg (p0, l0, p1, l1, p2, l2) -> rc native binary function pointer. */
using LkSfNativeBinFn = u64 (*)(u64, u64, u64, u64, u64, u64);

/* Fixed-stride 40-byte `.data.rel.ro` dispatch-table entry. */
struct LkSfNativeBinEntry {
  u8             *trigger_name_ptr;
  u64             trigger_name_len;
  LkSfNativeBinFn fn_ptr;
  u64             max_work_cap;
  u64             out_len;
};

static_assert(sizeof(LkSfNativeBinEntry) == 40ULL, \"LkSfNativeBinEntry must be 40 bytes\");
static_assert(offsetof(LkSfNativeBinEntry, trigger_name_ptr) == 0ULL, \"trigger_name_ptr off\");
static_assert(offsetof(LkSfNativeBinEntry, trigger_name_len) == 8ULL, \"trigger_name_len off\");
static_assert(offsetof(LkSfNativeBinEntry, fn_ptr) == 16ULL, \"fn_ptr off\");
static_assert(offsetof(LkSfNativeBinEntry, max_work_cap) == 24ULL, \"max_work_cap off\");
static_assert(offsetof(LkSfNativeBinEntry, out_len) == 32ULL, \"out_len off\");

/* Decoded ground `evalNativeBinRc` trigger buffer (`56` B, heap-allocated, `0` stackalloc). */
struct LkSfNativeBinTrig {
  u64 entry_idx;
  u64 b0_nat;
  u64 b1_nat;
  u64 b0_len;
  u64 b1_len;
  u64 work_cap;
  u64 proof_expr;
};

static_assert(sizeof(LkSfNativeBinTrig) == 56ULL, \"LkSfNativeBinTrig must be 56 bytes\");
static_assert(offsetof(LkSfNativeBinTrig, entry_idx) == 0ULL, \"entry_idx off\");
static_assert(offsetof(LkSfNativeBinTrig, b0_nat) == 8ULL, \"b0_nat off\");
static_assert(offsetof(LkSfNativeBinTrig, b1_nat) == 16ULL, \"b1_nat off\");
static_assert(offsetof(LkSfNativeBinTrig, b0_len) == 24ULL, \"b0_len off\");
static_assert(offsetof(LkSfNativeBinTrig, b1_len) == 32ULL, \"b1_len off\");
static_assert(offsetof(LkSfNativeBinTrig, work_cap) == 40ULL, \"work_cap off\");
static_assert(offsetof(LkSfNativeBinTrig, proof_expr) == 48ULL, \"proof_expr off\");

/* Heap-allocated parametric multi-binary dispatch context (`104` B, `0` stackalloc). */
struct LkSfNativeBinCtx {
  LkTcState          *tc_st;
  LkSfPinEntry       *pins;
  u64                 num_pins;
  LkSfNativeBinEntry *table;
  u64                 num_entries;
  LkSfNativeBinTrig  *trig_buf;
  u64                *sing_heads;
  u64                 sized_to_ba_head;
  u64                 zero_ba_head;
  u64                 uint64_of_nat_head;
  u64                 max_rec_depth;
  u64                 fuel;
  u64                 _reserved;
};

static_assert(sizeof(LkSfNativeBinCtx) == 104ULL, \"LkSfNativeBinCtx must be 104 bytes\");
static_assert(offsetof(LkSfNativeBinCtx, tc_st) == 0ULL, \"tc_st off\");
static_assert(offsetof(LkSfNativeBinCtx, pins) == 8ULL, \"pins off\");
static_assert(offsetof(LkSfNativeBinCtx, num_pins) == 16ULL, \"num_pins off\");
static_assert(offsetof(LkSfNativeBinCtx, table) == 24ULL, \"table off\");
static_assert(offsetof(LkSfNativeBinCtx, num_entries) == 32ULL, \"num_entries off\");
static_assert(offsetof(LkSfNativeBinCtx, trig_buf) == 40ULL, \"trig_buf off\");
static_assert(offsetof(LkSfNativeBinCtx, sing_heads) == 48ULL, \"sing_heads off\");
static_assert(offsetof(LkSfNativeBinCtx, sized_to_ba_head) == 56ULL, \"sized_to_ba_head off\");
static_assert(offsetof(LkSfNativeBinCtx, zero_ba_head) == 64ULL, \"zero_ba_head off\");
static_assert(offsetof(LkSfNativeBinCtx, uint64_of_nat_head) == 72ULL, \"uint64_of_nat_head off\");
static_assert(offsetof(LkSfNativeBinCtx, max_rec_depth) == 80ULL, \"max_rec_depth off\");
static_assert(offsetof(LkSfNativeBinCtx, fuel) == 88ULL, \"fuel off\");

extern \"C\" {
  void lk_sf_sync_ctx_env(LkTcState *st, LkEnv *env);
  u32 lk_ro_is_ptr(u64 o);
  u32 lk_ro_obj_tag(u64 o);
  u64 lk_ro_ctor_get(u64 o, u32 i);
  u32 lk_ro_expr_is_ground(u64 o);
  u32 lk_ro_extract_nat_lit(u64 expr_o, u64 *out_nat);
  u32 lk_ro_nat_to_u64(u64 o, u64 *out);
  u32 lk_ro_sized_bytes_len(u64 o, u64 *out_len);
  u32 lk_ro_sized_bytes_copy(u64 o, u8 *dst, u64 cap, u64 *out_len);
}

#endif
"

lk_cpp0! lkSfNativeBinSrc "
#include \"lk_sf_native_bin.hpp\"

/* Strictly read-only comparison of Lean String `s_o` (m_size includes trailing NUL) against
   raw UTF-8 slice `ptr[0..len)`. Returns `1u` on exact match, `0u` otherwise (`0` stackalloc). */
extern \"C\" u32 lk_sf_nb_ro_str_eq_slice(u64 s_o, u8 *ptr, u64 len) {
  if (len == 0xFFFFFFFFFFFFFFFFULL) {
    return 0u;
  }
  if (lk_ro_is_ptr(s_o) == 0u || lk_ro_obj_tag(s_o) != LK_TAG_STRING) {
    return 0u;
  }
  u64 m_sz = *(u64 *)(s_o + 8ULL);
  if (m_sz != len + 1ULL) {
    return 0u;
  }
  u8 *d = (u8 *)(s_o + 32ULL);
  u64 i = 0ULL;
  while (i < len) {
    if (d[i] != ptr[i]) {
      return 0u;
    }
    i = i + 1ULL;
  }
  return (d[len] == 0u) ? 1u : 0u;
}

/* Scan backward in `s[0..pos)` to find the start index of the last `.`-delimited segment. */
extern \"C\" u64 lk_sf_nb_find_seg_start(u8 *s, u64 pos) {
  u64 cur = pos;
  while (cur > 0ULL) {
    if (s[cur - 1ULL] == 46u) {
      return cur;
    }
    cur = cur - 1ULL;
  }
  return 0ULL;
}

/* Strictly read-only comparison of Lean `Name` (`Name.anonymous` / `Name.str`) against dotted
   ASCII/UTF-8 byte slice `s[0..len)` (bounded `<= 64` components, `0` alloc, `0` stackalloc). */
extern \"C\" u32 lk_sf_nb_ro_name_eq_dotted(u64 nm, u8 *s, u64 len) {
  if ((u64)s == 0ULL || len == 0ULL) {
    return 0u;
  }
  u64 pos = len;
  u32 depth = 0u;
  while (depth < 64u) {
    if (lk_ro_is_ptr(nm) == 0u || lk_ro_obj_tag(nm) != LK_NB_NAME_STR_TAG) {
      return 0u;
    }
    u64 seg_start = lk_sf_nb_find_seg_start(s, pos);
    u64 seg_len = pos - seg_start;
    if (seg_len == 0ULL) {
      return 0u;
    }
    u64 seg_obj = lk_ro_ctor_get(nm, 1u);
    if (lk_sf_nb_ro_str_eq_slice(seg_obj, s + seg_start, seg_len) == 0u) {
      return 0u;
    }
    u64 pre = lk_ro_ctor_get(nm, 0u);
    if (seg_start == 0ULL) {
      return (pre == LK_NAME_ANON) ? 1u : 0u;
    }
    pos = seg_start - 1ULL;
    if (pos == 0ULL) {
      return 0u;
    }
    nm = pre;
    depth = depth + 1u;
  }
  return 0u;
}

/* Linear scan over fixed-stride `.data.rel.ro` dispatch table `tbl[0..num_entries)`.
   Matches `head_name` against `(trigger_name_ptr, trigger_name_len)` and enforces non-null
   `fn_ptr` and `out_len == 0` (`rc`-only `evalNativeBinRc`). Returns index or `num_entries`. */
extern \"C\" u64 lk_sf_nb_table_find(
    LkSfNativeBinEntry *tbl, u64 num_entries, u64 head_name) {
  u64 i = 0ULL;
  while (i < num_entries) {
    LkSfNativeBinEntry *ent = &tbl[i];
    if (ent->fn_ptr != nullptr && ent->out_len == 0ULL &&
        lk_sf_nb_ro_name_eq_dotted(
          head_name, ent->trigger_name_ptr, ent->trigger_name_len) != 0u) {
      return i;
    }
    i = i + 1ULL;
  }
  return num_entries;
}

/* Zero-fill `dst[0..len)` (`0` stackalloc). */
extern \"C\" void lk_sf_nb_zero_bytes(u8 *dst, u64 len) {
  u64 i = 0ULL;
  while (i < len) {
    dst[i] = 0u;
    i = i + 1ULL;
  }
}

/* Decode and bounds-check compact `(b0_nat, b1_nat, work_cap, proof_expr)` arguments into `*out`:
   enforces `work_cap <= max_wcap`, overflow-safe `b0_len + b1_len + work_cap <= qbe3MaxBytes`,
   and groundness of `a_hwp`. Returns `1u` on success, `0u` otherwise. */
extern \"C\" u32 lk_sf_nb_extract_args(
    u64 a_b0, u64 a_b1, u64 a_wcap, u64 a_hwp, u64 max_wcap, LkSfNativeBinTrig *out) {
  if (lk_ro_extract_nat_lit(a_b0, &out->b0_nat) == 0u) {
    return 0u;
  }
  if (lk_ro_extract_nat_lit(a_b1, &out->b1_nat) == 0u) {
    return 0u;
  }
  if (lk_ro_extract_nat_lit(a_wcap, &out->work_cap) == 0u) {
    return 0u;
  }
  u64 wcap_nat = out->work_cap;
  out->work_cap = 0ULL;
  if (lk_ro_nat_to_u64(wcap_nat, &out->work_cap) == 0u) {
    return 0u;
  }
  if (out->work_cap > max_wcap) {
    return 0u;
  }
  if (lk_ro_sized_bytes_len(out->b0_nat, &out->b0_len) == 0u) {
    return 0u;
  }
  if (lk_ro_sized_bytes_len(out->b1_nat, &out->b1_len) == 0u) {
    return 0u;
  }
  u64 l0 = out->b0_len;
  u64 l1 = out->b1_len;
  u64 wc = out->work_cap;
  if (l0 > LK_NB_QBE3_MAX_BYTES || l1 > LK_NB_QBE3_MAX_BYTES - l0 ||
      wc > LK_NB_QBE3_MAX_BYTES - l0 - l1) {
    return 0u;
  }
  if (lk_ro_is_ptr(a_hwp) == 0u || lk_ro_expr_is_ground(a_hwp) == 0u) {
    return 0u;
  }
  out->proof_expr = a_hwp;
  return 1u;
}

/* Recognize ground 4-arg application `((((Const trigName []) a_b0) a_b1) a_wcap) a_hwp`
   headed by a registered `.data.rel.ro` entry in `tbl[0..num_entries)`. Returns `1u` on hit. */
extern \"C\" u32 lk_sf_nb_recognize_trigger(
    u64 e, LkSfNativeBinEntry *tbl, u64 num_entries, LkSfNativeBinTrig *out) {
  if (lk_ro_is_ptr(e) == 0u || lk_ro_obj_tag(e) != LK_EXPR_APP ||
      lk_ro_expr_is_ground(e) == 0u) {
    return 0u;
  }
  u64 a_hwp = lk_ro_ctor_get(e, 1u);
  u64 e1 = lk_ro_ctor_get(e, 0u);
  if (lk_ro_is_ptr(e1) == 0u || lk_ro_obj_tag(e1) != LK_EXPR_APP) {
    return 0u;
  }
  u64 a_wcap = lk_ro_ctor_get(e1, 1u);
  u64 e2 = lk_ro_ctor_get(e1, 0u);
  if (lk_ro_is_ptr(e2) == 0u || lk_ro_obj_tag(e2) != LK_EXPR_APP) {
    return 0u;
  }
  u64 a_b1 = lk_ro_ctor_get(e2, 1u);
  u64 e3 = lk_ro_ctor_get(e2, 0u);
  if (lk_ro_is_ptr(e3) == 0u || lk_ro_obj_tag(e3) != LK_EXPR_APP) {
    return 0u;
  }
  u64 a_b0 = lk_ro_ctor_get(e3, 1u);
  u64 head = lk_ro_ctor_get(e3, 0u);
  if (lk_ro_is_ptr(head) == 0u || lk_ro_obj_tag(head) != LK_EXPR_CONST ||
      lk_ro_ctor_get(head, 1u) != LK_LIST_NIL) {
    return 0u;
  }
  u64 head_name = lk_ro_ctor_get(head, 0u);
  u64 idx = lk_sf_nb_table_find(tbl, num_entries, head_name);
  if (idx >= num_entries) {
    return 0u;
  }
  out->entry_idx = idx;
  return lk_sf_nb_extract_args(a_b0, a_b1, a_wcap, a_hwp, tbl[idx].max_work_cap, out);
}

/* Build `App head (NatLit nat_obj)` from borrowed `head` and borrowed `nat_obj` (zero leaks). */
extern \"C\" u64 lk_sf_nb_mk_app_borrowed_nat(LkRuntime *rt, u64 head, u64 nat_obj) {
  lk_inc(nat_obj);
  u64 lit = lk_cpp0_mk_nat_lit_expr(rt, nat_obj);
  if (lit == 0ULL) {
    return 0ULL;
  }
  lk_inc(head);
  return lk_expr_mk_app(rt, head, lit);
}

/* Build compact `UInt64` literal `Expr` (`App u64_of_nat_head (NatLit rc)`), zero leaks on OOM. */
extern \"C\" u64 lk_sf_nb_mk_u64_expr(LkRuntime *rt, u64 u64_of_nat_head, u64 rc) {
  u64 rc_nat = lk_nat_from_u64(rt, rc);
  if (rc_nat == 0ULL) {
    return 0ULL;
  }
  u64 rc_lit = lk_cpp0_mk_nat_lit_expr(rt, rc_nat);
  if (rc_lit == 0ULL) {
    return 0ULL;
  }
  lk_inc(u64_of_nat_head);
  return lk_expr_mk_app(rt, u64_of_nat_head, rc_lit);
}

/* Construct expected `Qbe3WpSingleton bin.mod bin.fn (natToByteArray b0) (natToByteArray b1)
   (zeroByteArray workCap)` type `Expr` with RAII zero-leak OOM cleanup across every step. */
extern \"C\" u64 lk_sf_nb_mk_expected_type(
    LkRuntime *rt, LkSfNativeBinCtx *nctx, LkSfNativeBinTrig *trig) {
  u64 sing_head = nctx->sing_heads[trig->entry_idx];
  if (sing_head == 0ULL) {
    return 0ULL;
  }
  u64 e_b0 = lk_sf_nb_mk_app_borrowed_nat(rt, nctx->sized_to_ba_head, trig->b0_nat);
  if (e_b0 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_b0(rt, e_b0);
  u64 e_b1 = lk_sf_nb_mk_app_borrowed_nat(rt, nctx->sized_to_ba_head, trig->b1_nat);
  if (e_b1 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_b1(rt, e_b1);
  u64 e_b2 = lk_sf_nb_mk_u64_expr(rt, nctx->zero_ba_head, trig->work_cap);
  if (e_b2 == 0ULL) {
    return 0ULL;
  }
  lean::scoped_obj_ref own_b2(rt, e_b2);
  lk_inc(sing_head);
  u64 a1 = lk_expr_mk_app(rt, sing_head, own_b0.steal());
  if (a1 == 0ULL) {
    return 0ULL;
  }
  u64 a2 = lk_expr_mk_app(rt, a1, own_b1.steal());
  if (a2 == 0ULL) {
    return 0ULL;
  }
  return lk_expr_mk_app(rt, a2, own_b2.steal());
}

/* Typecheck & def-eq check `trig->proof_expr : Qbe3WpSingleton ...` on `wctx->env` with empty
   `lctx` and `hooks = NULL` (non-reentrant). Returns `1u` on match, `0u` otherwise. */
extern \"C\" u32 lk_sf_nb_check_proof(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx) {
  LkEnv *env = wctx->env;
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  u64 exp_ty = lk_sf_nb_mk_expected_type(rt, nctx, trig);
  if (exp_ty == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  lean::scoped_obj_ref own_exp(rt, exp_ty);
  if (lk_env_const_proof_fastpath(
        rt, (BiPool *)0ULL, env, trig->proof_expr, own_exp.raw()) != 0u) {
    return 1u;
  }
  LkTcState *tc_st = nctx->tc_st;
  lk_sf_sync_ctx_env(tc_st, env);
  u64 tc_raw = c0_mheap_malloc(&rt->mh, 120ULL);
  if (tc_raw == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0u;
  }
  LkTypeChecker *tc = (LkTypeChecker *)tc_raw;
  lk_tc_init(tc, tc_st, LK_SAFETY_SAFE, nctx->max_rec_depth, nctx->fuel,
             (lean::AccelHooks *)0ULL);
  u64 inf_ty = lk_tc_check(tc, trig->proof_expr, lk_list_nil());
  u32 chk_err = tc->diag.err;
  if (inf_ty == 0ULL || chk_err != LK_ERR_OK) {
    if (inf_ty != 0ULL) { lk_dec(rt, inf_ty); }
    lk_tc_destroy(tc);
    c0_mheap_free(&rt->mh, tc_raw);
    if (chk_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  u32 deq = lk_tc_is_def_eq(tc, inf_ty, own_exp.raw());
  u32 deq_err = tc->diag.err;
  lk_dec(rt, inf_ty);
  lk_tc_destroy(tc);
  c0_mheap_free(&rt->mh, tc_raw);
  if (deq != LK_TC_TRUE || deq_err != LK_ERR_OK) {
    if (deq_err == LK_ERR_OOM) { wctx->last_err = LK_WHNF_ERR_OOM; }
    return 0u;
  }
  return 1u;
}

/* Allocate a fresh heap buffer in `rt->mh` and copy `SizedBytes` `sb_nat` into it (`0` leak). */
extern \"C\" u64 lk_sf_nb_alloc_copy_buf(LkRuntime *rt, u64 sb_nat, u64 *len_slot) {
  u64 blen = *len_slot;
  u64 cap = (blen > 0ULL) ? blen : 1ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap);
  if (raw == 0ULL) {
    return 0ULL;
  }
  if (lk_ro_sized_bytes_copy(sb_nat, (u8 *)raw, cap, len_slot) == 0u || *len_slot != blen) {
    c0_mheap_free(&rt->mh, raw);
    return 0ULL;
  }
  return raw;
}

/* Allocate and zero-initialize `work_cap` bytes inside `rt->mh`. */
extern \"C\" u64 lk_sf_nb_alloc_zero_work(LkRuntime *rt, u64 work_cap) {
  u64 cap = (work_cap > 0ULL) ? work_cap : 1ULL;
  u64 raw = c0_mheap_malloc(&rt->mh, cap);
  if (raw == 0ULL) {
    return 0ULL;
  }
  lk_sf_nb_zero_bytes((u8 *)raw, work_cap);
  return raw;
}

/* Post-proof-gate native binary runner: allocates `b0`, `b1`, and zeroed `work` from `rt->mh`,
   invokes `entry->fn_ptr(b0, l0, b1, l1, work, work_cap)` via verified `callInd`, frees `work`,
   `b1`, `b0` immediately (`0` leaks!), and returns compact `UInt64` literal `Expr` for `rc`. */
extern \"C\" u64 lk_sf_nb_run_bin(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx) {
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  LkSfNativeBinEntry *ent = &nctx->table[trig->entry_idx];
  u64 b0_len = trig->b0_len;
  u64 b1_len = trig->b1_len;
  u64 wcap = trig->work_cap;
  u64 b0_raw = lk_sf_nb_alloc_copy_buf(rt, trig->b0_nat, &trig->b0_len);
  if (b0_raw == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 b1_raw = lk_sf_nb_alloc_copy_buf(rt, trig->b1_nat, &trig->b1_len);
  if (b1_raw == 0ULL) {
    c0_mheap_free(&rt->mh, b0_raw);
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  u64 work_raw = lk_sf_nb_alloc_zero_work(rt, wcap);
  if (work_raw == 0ULL) {
    c0_mheap_free(&rt->mh, b1_raw);
    c0_mheap_free(&rt->mh, b0_raw);
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  LkSfNativeBinFn fn_ptr = ent->fn_ptr;
  u64 rc = fn_ptr(b0_raw, b0_len, b1_raw, b1_len, work_raw, wcap);
  c0_mheap_free(&rt->mh, work_raw);
  c0_mheap_free(&rt->mh, b1_raw);
  c0_mheap_free(&rt->mh, b0_raw);
  u64 out_e = lk_sf_nb_mk_u64_expr(rt, nctx->uint64_of_nat_head, rc);
  if (out_e == 0ULL) {
    wctx->last_err = LK_WHNF_ERR_OOM;
    return 0ULL;
  }
  return out_e;
}

/* Proof-gate stage: `lk_sf_check_expr_std3` -> `lk_sf_verify_env_pinned` ->
   `lk_sf_nb_check_proof` -> `lk_sf_nb_run_bin`. */
extern \"C\" u64 lk_sf_nb_cb_gates(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfNativeBinCtx *nctx) {
  LkEnv *env = wctx->env;
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) {
    return 0ULL;
  }
  if (lk_sf_verify_env_pinned(rt, env, nctx->pins, nctx->num_pins) == 0u) {
    return 0ULL;
  }
  if (lk_sf_nb_check_proof(rt, wctx, nctx) == 0u) {
    return 0ULL;
  }
  return lk_sf_nb_run_bin(rt, wctx, nctx);
}

/* Parametric `.data.rel.ro` multi-binary dispatch hook (`AccelReduceCb`, `0` stackalloc,
   arbitrary `slab_ptr`, `rc`-only `evalNativeBinRc`, `0` leaks on every path). */
extern \"C\" u64 lk_sf_native_bin_cb(
    LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) {
    return 0ULL;
  }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) {
    return 0ULL;
  }
  LkSfNativeBinCtx *nctx = (LkSfNativeBinCtx *)cb_ctx;
  if ((u64)nctx->tc_st == 0ULL || (u64)nctx->pins == 0ULL || nctx->num_pins == 0ULL ||
      (u64)nctx->table == 0ULL || nctx->num_entries == 0ULL ||
      nctx->num_entries > LK_NB_MAX_TABLE_ENTRIES ||
      (u64)nctx->trig_buf == 0ULL || (u64)nctx->sing_heads == 0ULL ||
      nctx->sized_to_ba_head == 0ULL || nctx->zero_ba_head == 0ULL ||
      nctx->uint64_of_nat_head == 0ULL) {
    return 0ULL;
  }
  LkSfNativeBinTrig *trig = nctx->trig_buf;
  if (lk_sf_nb_recognize_trigger(e, nctx->table, nctx->num_entries, trig) == 0u) {
    return 0ULL;
  }
  if (nctx->sing_heads[trig->entry_idx] == 0ULL) {
    return 0ULL;
  }
  return lk_sf_nb_cb_gates(rt, wctx, nctx);
}
"

/-! ## 3. Acyclic Module Packaging (`lkSfNativeBinMod`, `0` ISA Imports, `<= std3`) -/

/-- All 16 compiled C0/C++0 functions implementing parametric `.data.rel.ro` multi-binary dispatch.
-/
@[expose] def lkSfNativeBin_fns : List Fn :=
  lkSfNativeBinSrc_fns

/-- Exact external callees of `lkSfNativeBin_fns` resolved strictly from Pass-1 `L1 + L1b + L2 +
lk_sf_sync_ctx_env` (materialized literal list). -/
@[expose] def lkSfNativeBinExterns : List Extern :=
  by_elab
    return mkSfExternListExpr
      (collectUsedExterns lkSfNativeBin_fns
        (lkSfRtCoreEnv_fns ++ lkSfAccHook_fns ++ lkSfTcEngine_fns ++ [lk_sf_sync_ctx_env]))

/-- Acyclic `DirectCertGen` module for `lk_sf_native_bin_cb` (no hardcoded binaries). -/
@[expose] def lkSfNativeBinMod : LeanQbe.T.Module :=
  { fns := lkSfNativeBin_fns, externs := lkSfNativeBinExterns, exits := [] }

/-- Parametric module attaching ANY `.data.rel.ro` dispatch table `entries` at `tableSym`. -/
@[expose] def lkSfNativeBinModWithRodata (tableSym : Sym)
    (entries : List NativeBinTableEntry) : LeanQbe.T.Module :=
  { lkSfNativeBinMod with rodata := mkNativeBinRodataDefs tableSym entries }

theorem lkSfNativeBin_fns_wf : ∀ f ∈ lkSfNativeBin_fns, f.Wf :=
  lkSfNativeBinSrc_fns_wf

theorem lkSfNativeBinMod_checkAcyclic : lkSfNativeBinMod.checkAcyclicTrie = true := by
  t_kernel_rfl

theorem lkSfNativeBin_fns_nodup : (lkSfNativeBin_fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfNativeBin_fns.map Fn.name) = true)

theorem lk_sf_native_bin_cb_mem_mod : lk_sf_native_bin_cb ∈ lkSfNativeBinMod.fns := by
  dsimp only [lkSfNativeBinMod, lkSfNativeBin_fns, lkSfNativeBinSrc_fns]
  repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

end

/-! ## 4. Compile-Time Structural, Zero-Collision & `<= std3` Guards -/

#guard lkSfNativeBin_fns.length == 16
#guard lkSfNativeBin_fns.all Fn.noStackAlloc
#guard lkSfNativeBin_fns.all (fun f => f.as.length <= 6)
#guard lkSfNativeBinMod.exits == []
#guard lkSfNativeBinMod.checkAcyclicTrie == true
#guard (lkSfNativeBin_fns.map Fn.name).eraseDups.length == lkSfNativeBin_fns.length
-- Strictly disjoint from all 899 existing `lkSfFullMod` symbols!
#guard lkSfNativeBin_fns.all (fun f => !(lkSfFullMod.fns.map Fn.name).contains f.name)
-- Every external callee is in Pass-1 `L1 + L1b + L2 + lk_sf_sync_ctx_env`!
#guard lkSfNativeBinExterns.all (fun e =>
  lkSfRtLiveNames.contains e.name ||
  (lkSfAccHook_fns.map Fn.name).contains e.name ||
  (lkSfTcEngine_fns.map Fn.name).contains e.name ||
  e.name == "lk_sf_sync_ctx_env")

private theorem lkSfNativeBinCb_std3_bundle : True := by
  let _ := @evalNativeBinRc
  let _ := @evalNativeBinRc_irrel
  let _ := @evalNativeBinRc_eq_fst
  let _ := @VerifiedNativeBin
  let _ := @VerifiedNativeBin.noStackAlloc
  let _ := @VerifiedNativeBin.toSpecBin
  let _ := @VerifiedNativeBin.ofSpecBin
  let _ := @VerifiedNativeBin.toSpecBin_ofSpecBin
  let _ := @evalNativeBinRc_eq_spec
  let _ := @NativeBinTableEntry
  let _ := @VerifiedNativeBin.toTableEntry
  let _ := @lkSfNativeBinEntryStride
  let _ := @mkNativeBinRodataDefs
  let _ := @mkNativeBinRodataDefs_tableByteSize
  let _ := @lkSfNativeBin_fns
  let _ := @lkSfNativeBinExterns
  let _ := @lkSfNativeBinMod
  let _ := @lkSfNativeBinModWithRodata
  let _ := @lkSfNativeBin_fns_wf
  let _ := @lkSfNativeBinMod_checkAcyclic
  let _ := @lkSfNativeBin_fns_nodup
  let _ := @lk_sf_native_bin_cb_mem_mod
  trivial

#assert_std3 lkSfNativeBinCb_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
