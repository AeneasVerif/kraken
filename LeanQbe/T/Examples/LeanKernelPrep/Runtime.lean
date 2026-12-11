/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Frontend.C0.Cpp.Lower
import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.Cpp.Lower
meta import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Verified C0++ Lean Kernel Runtime Substrate (`Examples/LeanKernelPrep/Runtime`)

Idiomatic C0++ runtime header and verified primitives matching Lean 4 `src/kernel/`
(`namespace lean`, `extern "C"`, `enum class KernelErr`, `LeanObjHdr` matching `LcnfC0Rt` /
`lean_object` 8-byte header layout, `Std/Alloc`-compatible `SlabArena` object allocator,
`Diagnostics`, and 2-field SROA RAII `ScopedDiagnostics` guard):

* `cpp0_header! "lean_kernel_rt.hpp"`: shared runtime types, constants, and RAII guard.
* `cpp0_decl_and_record_bytes!` (`rt_mod`): `lean__LeanObjHdr` (8 B), `lean__Diagnostics` (16 B),
  `lean__SlabArena` (24 B), `SlabArena::init`, `SlabArena::alloc_obj`, and `extern "C"` shims.
* FrameCalc spatial predicates (`ObjHdrAt`, `DiagAt`, `SlabArenaAt`) and opaque WP step theorems
  (`slab_init_wp`, `slab_alloc_obj_wp`, `scoped_diag_smoke_wp`), strictly `<= std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernelPrep.Runtime

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.C0.Cpp
open scoped LeanQbe.T.FC

public section

cpp0_header! "lean_kernel_rt.hpp" "
#ifndef LEAN_KERNEL_RT_HPP
#define LEAN_KERNEL_RT_HPP

namespace lean {

static constexpr u64 ERR_SENTINEL_HI = 0xFFFF000000000000ULL;

// Inline scalar Expr tags (packed into bits 1..3 when bit 0 == 1, matching lean_box convention).
static constexpr u64 SCALAR_TAG_BVAR = 0ULL;
static constexpr u64 SCALAR_TAG_FVAR = 1ULL;
static constexpr u64 SCALAR_TAG_MVAR = 2ULL;
static constexpr u64 SCALAR_TAG_SORT = 3ULL;

// Boxed ExprNode constructor tags (stored in LeanObjHdr.m_tag <= 244, matching LcnfC0Rt).
static constexpr u8 NODE_TAG_CONST  = 4u;
static constexpr u8 NODE_TAG_APP    = 5u;
static constexpr u8 NODE_TAG_LAM    = 6u;
static constexpr u8 NODE_TAG_FORALL = 7u;
static constexpr u8 NODE_TAG_LET    = 8u;

// ConstantInfo declaration kinds (stored in ConstEntry.m_tag <= 244).
static constexpr u8 CONST_KIND_AXIOM  = 0u;
static constexpr u8 CONST_KIND_DEF    = 1u;
static constexpr u8 CONST_KIND_THM    = 2u;
static constexpr u8 CONST_KIND_OPAQUE = 3u;

// Universe Level kind tags (packed in low 4 bits of 8-byte Level handle).
static constexpr u64 LEVEL_KIND_ZERO  = 0ULL;
static constexpr u64 LEVEL_KIND_PARAM = 1ULL;

enum class KernelErr : u32 {
  OK = 0,
  UNKNOWN_CONST = 1,
  ALREADY_DECLARED = 2,
  HAS_METAVARS = 3,
  HAS_FREE_VARS = 4,
  TYPE_MISMATCH = 5,
  APP_FN_EXPECTED = 6,
  SORT_EXPECTED = 7,
  OUT_OF_FUEL = 8,
  INVALID_NODE = 9,
  OUT_OF_MEMORY = 10
};

// Exact 8-byte lean_object header matching LeanQbe/T/LeanLCNF/LcnfC0Rt.lean:
//   @0..3 m_rc    (0 = persistent, 1 = exclusive, >1 = shared)
//   @4..5 m_cs_sz (constructor byte size, e.g. 32 for ExprNode / ConstEntry)
//   @6    m_other (number of child object/handle fields)
//   @7    m_tag   (constructor tag <= 244)
struct LeanObjHdr {
  u32 m_rc;
  u16 m_cs_sz;
  u8  m_other;
  u8  m_tag;
};

struct Diagnostics {
  u32 enabled;
  u32 checks;
  u64 last_err;
};

struct SlabArena {
  u64 base;
  u64 cur;
  u64 lim;
};

class ScopedDiagnostics {
private:
  Diagnostics * m_diag;
  u32 m_old;
public:
  inline ScopedDiagnostics(Diagnostics * d, u32 new_val) : m_diag(d), m_old(d->enabled) {
    m_diag->enabled = new_val;
  }
  inline ~ScopedDiagnostics() {
    m_diag->enabled = m_old;
  }
};

} // namespace lean

#endif
"

cpp0_decl_and_record_bytes! (wf := true, prune_inline := true) rt_mod
    [lean__LeanObjHdr, lean__Diagnostics, lean__SlabArena] "
#include \"lean_kernel_rt.hpp\"

namespace lean {

// Initialize a contiguous slab arena (e.g., carved from Std/Alloc c0_malloc or caller scratch).
void slab_init(SlabArena & arena, u64 base, u64 byte_len) {
  arena.base = base;
  arena.cur = base;
  arena.lim = base + byte_len;
}

// Allocate an 8-byte-aligned object from SlabArena and write its LeanObjHdr (LcnfC0Rt layout).
expected<u64, KernelErr> slab_alloc_obj(SlabArena & arena, u16 cs_sz, u8 other, u8 tag) {
  u64 sz = static_cast<u64>(cs_sz);
  if (sz < 8ULL || (sz & 7ULL) != 0ULL) {
    return expected<u64, KernelErr>::err(KernelErr::OUT_OF_MEMORY);
  }
  u64 cur = arena.cur;
  u64 lim = arena.lim;
  if (lim < cur || sz > lim - cur) {
    return expected<u64, KernelErr>::err(KernelErr::OUT_OF_MEMORY);
  }
  LeanObjHdr * hdr = reinterpret_cast<LeanObjHdr *>(cur);
  hdr->m_rc = 1u;
  hdr->m_cs_sz = cs_sz;
  hdr->m_other = other;
  hdr->m_tag = tag;
  arena.cur = cur + sz;
  return expected<u64, KernelErr>::ok(cur);
}

// RAII ScopedDiagnostics smoke helper exercising both normal and TRY-error return paths.
expected<u64, KernelErr> scoped_diag_check_tag(Diagnostics & diag, u8 tag, u64 val) {
  ScopedDiagnostics guard(&diag, 1u);
  if (tag == 2u) {
    diag.last_err = static_cast<u64>(KernelErr::HAS_METAVARS);
    return expected<u64, KernelErr>::err(KernelErr::HAS_METAVARS);
  }
  diag.checks = diag.checks + 1u;
  return expected<u64, KernelErr>::ok(val);
}

extern \"C\" u64 lean_rt_slab_alloc_entry(SlabArena * arena, u64 cs_sz, u64 other, u64 tag) {
  auto res = slab_alloc_obj(*arena, static_cast<u16>(cs_sz),
                            static_cast<u8>(other), static_cast<u8>(tag));
  if (res.is_ok()) {
    return res.value_unchecked();
  }
  return ERR_SENTINEL_HI | static_cast<u64>(res.error_unchecked());
}

} // namespace lean
"

/-! ## Spatial Predicates & Record Bijections -/

/-- Exact spatial footprint for an 8-byte `lean_object` header (`LeanObjHdr`). -/
@[expose] def ObjHdrAt (p : BitVec 64) (h : lean__LeanObjHdr) : Mem 64 → Prop :=
  Eq (h.At p)

/-- Exact spatial footprint for kernel `Diagnostics` (`16` bytes). -/
@[expose] def DiagAt (p : BitVec 64) (d : lean__Diagnostics) : Mem 64 → Prop :=
  Eq (d.At p)

/-- Spatial footprint for a `SlabArena` header paired with its remaining free tail `[cur, lim)`. -/
@[expose] def SlabArenaAt (p : BitVec 64) (a : lean__SlabArena) : Mem 64 → Prop :=
  Eq (a.At p) ⋆ region a.cur (a.lim.toNat - a.cur.toNat)

end

public theorem leanObjHdr_len (h : lean__LeanObjHdr) : h.toBytes.length = 8 :=
  lean__LeanObjHdr.toBytes_length h

public theorem diag_len (d : lean__Diagnostics) : d.toBytes.length = 16 :=
  lean__Diagnostics.toBytes_length d

public theorem slabArena_len (a : lean__SlabArena) : a.toBytes.length = 24 :=
  lean__SlabArena.toBytes_length a

public theorem leanObjHdr_bij (h : lean__LeanObjHdr) :
    lean__LeanObjHdr.fromBytes h.toBytes = h :=
  lean__LeanObjHdr.fromBytes_toBytes h

public theorem diag_bij (d : lean__Diagnostics) :
    lean__Diagnostics.fromBytes d.toBytes = d :=
  lean__Diagnostics.fromBytes_toBytes d

public theorem slabArena_bij (a : lean__SlabArena) :
    lean__SlabArena.fromBytes a.toBytes = a :=
  lean__SlabArena.fromBytes_toBytes a

public theorem rt_mod_acyclic : rt_mod_module.checkAcyclic = true := by t_kernel_rfl

/-- FrameCalc WP proof for `lean__slab_init`: initializes a `SlabArena` over `[base, base+len)`. -/
public theorem slab_init_wp (Γ : Env) (X : XPost)
    (pArena base byteLen : BitVec 64) (a0 : lean__SlabArena)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hNoWrap : base.toNat + byteLen.toNat < 2 ^ 64)
    (hm : (Eq (a0.At pArena) ⋆ region base byteLen.toNat ⋆ R) m) :
    Func.wp Γ lean__slab_init_body (pArena, base, byteLen, ()) m
      (fun _ m' =>
        let a1 : lean__SlabArena := { base := base, cur := base, lim := base + byteLen }
        (SlabArenaAt pArena a1 ⋆ R) m') X := by
  dsimp only [Func.wp, lean__slab_init_body]
  sym =>
    fsteps
    tactic =>
      have hdiff : (base + byteLen).toNat - base.toNat = byteLen.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt hNoWrap]; omega
      unfold SlabArenaAt
      simp only [hdiff]
      framecalc

private theorem region_split_obj (cur : BitVec 64) (sz rem : Nat)
    (hfit : sz + rem ≤ 2 ^ 64) :
    region cur (sz + rem) = (region cur sz ⋆ region (cur + BitVec.ofNat 64 sz) rem) :=
  region_split hfit

private def SlabTail (cur lim : BitVec 64) : Mem 64 → Prop :=
  region cur (lim.toNat - cur.toNat)

private theorem bv16_and7_iff (x : BitVec 16) :
    (BitVec.setWidth 64 x &&& 7#64) = 0#64 ↔ x.toNat % 8 = 0 := by
  have hx : x.toNat < 2 ^ 16 := x.isLt
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
    rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod _ 3] at h1
    simpa using h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod _ 3]
    simpa using h

private theorem slabTail_materialize (pArena : BitVec 64) (a : lean__SlabArena)
    (csSz : BitVec 16) (R : Mem 64 → Prop) (m : Mem 64)
    (hle : a.cur.toNat ≤ a.lim.toNat) (h8 : 8 ≤ csSz.toNat)
    (hfit : csSz.toNat ≤ a.lim.toNat - a.cur.toNat)
    (hm : (Eq (a.At pArena) ⋆ SlabTail a.cur a.lim ⋆ R) m) :
    ∃ h0 : lean__LeanObjHdr,
      (Eq (a.At pArena) ⋆ Eq (h0.At a.cur) ⋆
        region (a.cur + 8#64) (csSz.toNat - 8) ⋆
        region (a.cur + BitVec.ofNat 64 csSz.toNat)
          (a.lim.toNat - a.cur.toNat - csSz.toNat) ⋆ R) m := by
  have hEndLt : a.lim.toNat < 2 ^ 64 := a.lim.isLt
  have hremEq : a.lim.toNat - a.cur.toNat =
      csSz.toNat + (a.lim.toNat - a.cur.toNat - csSz.toNat) := by omega
  have hszEq : csSz.toNat = 8 + (csSz.toNat - 8) := by omega
  have h1 : (region a.cur 8 ⋆
      (Eq (a.At pArena) ⋆ region (a.cur + 8#64) (csSz.toNat - 8) ⋆
        region (a.cur + BitVec.ofNat 64 csSz.toNat)
          (a.lim.toNat - a.cur.toNat - csSz.toNat) ⋆ R)) m := by
    unfold SlabTail at hm
    rw [hremEq, region_split_obj a.cur csSz.toNat _ (by omega)] at hm
    rw [hszEq, region_split_obj a.cur 8 (csSz.toNat - 8) (by omega)] at hm
    framecalc
  obtain ⟨bs, hblen, hbs⟩ := region_sep_elim h1
  refine ⟨lean__LeanObjHdr.fromBytes bs, ?_⟩
  have hAt : (lean__LeanObjHdr.fromBytes bs).At a.cur = bs.At a.cur := by
    unfold lean__LeanObjHdr.At
    rw [lean__LeanObjHdr.toBytes_fromBytes bs hblen]
  rw [← hAt] at hbs
  framecalc

/-- FrameCalc WP proof for `lean__slab_alloc_obj`: allocates an 8B-aligned object with exact
`LcnfC0Rt`-compatible `LeanObjHdr` (`m_rc = 1`, `m_cs_sz`, `m_other`, `m_tag`), or returns
`KernelErr::OUT_OF_MEMORY` (`10`) leaving `SlabArenaAt` untouched. -/
public theorem slab_alloc_obj_wp (Γ : Env) (X : XPost)
    (pArena : BitVec 64) (a : lean__SlabArena)
    (csSz : BitVec 16) (other tag : BitVec 8)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hle : a.cur.toNat ≤ a.lim.toNat)
    (hm : (SlabArenaAt pArena a ⋆ R) m) :
    Func.wp Γ lean__slab_alloc_obj_body (pArena, csSz, other, tag, ()) m
      (fun r m' =>
        let sz : Nat := csSz.toNat
        if 8 ≤ sz ∧ sz % 8 = 0 ∧ sz ≤ a.lim.toNat - a.cur.toNat then
          let hdr : lean__LeanObjHdr :=
            { m_rc := 1#32, m_cs_sz := csSz, m_other := other, m_tag := tag }
          let a' : lean__SlabArena := { a with cur := a.cur + BitVec.ofNat 64 sz }
          r.1 = true ∧ r.2.1 = a.cur ∧ r.2.2.1 = 0#32 ∧
          (SlabArenaAt pArena a' ⋆ ObjHdrAt a.cur hdr ⋆
            region (a.cur + 8#64) (sz - 8) ⋆ R) m'
        else
          r.1 = false ∧ r.2.1 = 0#64 ∧ r.2.2.1 = 10#32 ∧
          (SlabArenaAt pArena a ⋆ R) m') X := by
  have hm0 : (Eq (a.At pArena) ⋆ SlabTail a.cur a.lim ⋆ R) m := by
    unfold SlabArenaAt at hm; unfold SlabTail; framecalc
  clear hm
  dsimp only [Func.wp, lean__slab_alloc_obj_body]
  sym =>
    fsteps
    · tactic =>
        have hsz : csSz.toNat < 8 := by bv_omega
        have hc : ¬ (8 ≤ csSz.toNat ∧ csSz.toNat % 8 = 0 ∧
            csSz.toNat ≤ a.lim.toNat - a.cur.toNat) := by omega
        simp [hc]
        unfold SlabArenaAt; unfold SlabTail at hm0; framecalc
    · tactic =>
        have hne : ¬ (BitVec.setWidth 64 csSz &&& 7#64) = 0#64 := by assumption
        have hmod : csSz.toNat % 8 ≠ 0 := fun h0 => hne ((bv16_and7_iff csSz).mpr h0)
        have hc : ¬ (8 ≤ csSz.toNat ∧ csSz.toNat % 8 = 0 ∧
            csSz.toNat ≤ a.lim.toNat - a.cur.toNat) := by omega
        simp [hc]
        unfold SlabArenaAt; unfold SlabTail at hm0; framecalc
    · tactic =>
        have hlt : (2 ^ 64 - a.cur.toNat + a.lim.toNat) % 2 ^ 64 < csSz.toNat % 2 ^ 64 := by
          assumption
        have hlimLt : a.lim.toNat < 2 ^ 64 := a.lim.isLt
        have hszLt : csSz.toNat < 2 ^ 64 := by omega
        have hsz : a.lim.toNat - a.cur.toNat < csSz.toNat := by omega
        have hc : ¬ (8 ≤ csSz.toNat ∧ csSz.toNat % 8 = 0 ∧
            csSz.toNat ≤ a.lim.toNat - a.cur.toNat) := by omega
        simp [hc]
        unfold SlabArenaAt; unfold SlabTail at hm0; framecalc
    · tactic =>
        have hsz8 : 8 ≤ csSz.toNat := by bv_omega
        have hand0 : (BitVec.setWidth 64 csSz &&& 7#64) = 0#64 := by assumption
        have hmod0 : csSz.toNat % 8 = 0 := (bv16_and7_iff csSz).mp hand0
        have hnlt : ¬ (2 ^ 64 - a.cur.toNat + a.lim.toNat) % 2 ^ 64 < csSz.toNat % 2 ^ 64 := by
          assumption
        have hlimLt : a.lim.toNat < 2 ^ 64 := a.lim.isLt
        have hszLt : csSz.toNat < 2 ^ 64 := by omega
        have hszLe : csSz.toNat ≤ a.lim.toNat - a.cur.toNat := by omega
        obtain ⟨h0, hmHdr⟩ := slabTail_materialize pArena a csSz R m hle hsz8 hszLe hm0
        clear hm0
        sym =>
          fsteps
          tactic =>
            have hcond : 8 ≤ csSz.toNat ∧ csSz.toNat % 8 = 0 ∧
                csSz.toNat ≤ a.lim.toNat - a.cur.toNat := ⟨hsz8, hmod0, hszLe⟩
            have hzxEq : BitVec.setWidth 64 csSz = BitVec.ofNat 64 csSz.toNat := by bv_omega
            have hCurAdd :
                (a.cur + BitVec.ofNat 64 csSz.toNat).toNat = a.cur.toNat + csSz.toNat := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            have hRem' : a.lim.toNat - (a.cur + BitVec.ofNat 64 csSz.toNat).toNat =
                a.lim.toNat - a.cur.toNat - csSz.toNat := by omega
            simp [hcond]
            unfold SlabArenaAt ObjHdrAt
            rw [hzxEq] at *
            dsimp only
            rw [hRem']
            framecalc

/-- FrameCalc WP proof for `lean__scoped_diag_check_tag`: demonstrates exact `ScopedDiagnostics`
RAII restoration of `diag.enabled` on both normal and `HAS_METAVARS` error return paths. -/
public theorem scoped_diag_smoke_wp (Γ : Env) (X : XPost)
    (pDiag : BitVec 64) (diag : lean__Diagnostics) (tag : BitVec 8) (val : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (DiagAt pDiag diag ⋆ R) m) :
    Func.wp Γ lean__scoped_diag_check_tag_body (pDiag, tag, val, ()) m
      (fun r m' =>
        if tag = 2#8 then
          let diag' : lean__Diagnostics := { diag with last_err := 3#64 }
          diag'.enabled = diag.enabled ∧ r.1 = false ∧ r.2.1 = 0#64 ∧ r.2.2.1 = 3#32 ∧
          (DiagAt pDiag diag' ⋆ R) m'
        else
          let diag' : lean__Diagnostics := { diag with checks := diag.checks + 1#32 }
          diag'.enabled = diag.enabled ∧ r.1 = true ∧ r.2.1 = val ∧ r.2.2.1 = 0#32 ∧
          (DiagAt pDiag diag' ⋆ R) m') X := by
  have hm0 : (Eq (diag.At pDiag) ⋆ R) m := hm
  clear hm
  dsimp only [Func.wp, lean__scoped_diag_check_tag_body]
  sym =>
    fsteps
    · tactic =>
        have h2 : tag = 2#8 := by bv_omega
        simp [h2]
        unfold DiagAt; framecalc
    · tactic =>
        have hne : tag ≠ 2#8 := by bv_omega
        simp [hne]
        unfold DiagAt; framecalc

end LeanQbe.T.Examples.LeanKernelPrep.Runtime
