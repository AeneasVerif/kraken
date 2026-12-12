/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Std.Alloc.Src.Header
public import LeanQbe.T.Std.Alloc.Growable.Src.Header
public import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
meta import LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Std.Alloc.Src.HeaderElab

/-!
# Verified `lean_object`-Compatible RC Header Primitives (`Std/Alloc/Growable/Src/RcObj.lean`)

Pure Extended C0 reference-counted object header layer (`<= 4` args, acyclic, `0` externs, `0`
exits, `0` syscalls, UBSan-clean C99) layered over `C0MultiHeap` and matching
`Logic.Rep.RcOwned.LeanObjHdr` byte-for-byte (`+0: m_rc (u32)`, `+4: m_cs_sz (u16)`,
`+6: m_other (u8)`, `+7: m_tag (u8)`):
- `c0_rc_alloc_ctor(mh, tag, num_objs, scalar_sz) -> p`: allocates `8 + 8*num_objs + scalar_sz`
  bytes in `mh`, initializes `m_rc = 1` (exclusive), `m_cs_sz`, `m_other = num_objs & 0xFF`,
  `m_tag = tag & 0xFF`
- `c0_rc_inc(p)`: increments `m_rc` (no-op on NULL, tagged scalars `(p & 1) != 0`, or persistent
  `m_rc == 0`)
- `c0_rc_is_exclusive(p) -> u32`: returns `1u` iff heap pointer with `m_rc == 1` (FBIP / COW)
- `c0_rc_free_leaf(mh, p)`: clears header and releases `p` back to `mh`
- `c0_rc_dec(mh, p) -> u32`: decrements `m_rc` or frees via `c0_rc_free_leaf` when `m_rc == 1`
  (returning `1u` iff freed, `0u` otherwise).

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Growable.Src.RcObj

open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src
open LeanQbe.T.Std.Alloc.Growable.Src
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap

@[expose] public section

c0_alloc_c0! c0_rc "
#include \"c0_alloc_internal.h\"
#include \"c0_growable_alloc.h\"

extern u64 c0_mheap_malloc(C0MultiHeap *mh, u64 sz);
extern void c0_mheap_free(C0MultiHeap *mh, u64 p);

u64 c0_rc_alloc_ctor(C0MultiHeap *mh, u32 tag, u32 num_objs, u32 scalar_sz) {
  u64 payload = ((u64)num_objs) * 8ULL + (u64)scalar_sz;
  u64 total = 8ULL + payload;
  u64 p = c0_mheap_malloc(mh, total);
  if (p == 0ULL) {
    return 0ULL;
  }
  u64 cs = 0ULL;
  if (total < 65536ULL) {
    cs = total;
  }
  u64 hdr = 1ULL | (cs << 32ULL) | (((u64)(num_objs & 255u)) << 48ULL) |
            (((u64)(tag & 255u)) << 56ULL);
  *(u64 *)p = hdr;
  return p;
}

void c0_rc_inc(u64 p) {
  if (p == 0ULL || (p & C0_RC_SCALAR_MASK) != 0ULL) {
    return;
  }
  u64 hdr = *(u64 *)p;
  u64 rc = hdr & 0xFFFFFFFFULL;
  if (rc == 0ULL) {
    return;
  }
  u64 new_rc = (rc + 1ULL) & 0xFFFFFFFFULL;
  *(u64 *)p = (hdr & 0xFFFFFFFF00000000ULL) | new_rc;
}

u32 c0_rc_is_exclusive(u64 p) {
  if (p == 0ULL || (p & C0_RC_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 hdr = *(u64 *)p;
  if ((hdr & 0xFFFFFFFFULL) == 1ULL) {
    return 1u;
  }
  return 0u;
}

void c0_rc_free_leaf(C0MultiHeap *mh, u64 p) {
  if (p == 0ULL || (p & C0_RC_SCALAR_MASK) != 0ULL) {
    return;
  }
  *(u64 *)p = 0ULL;
  c0_mheap_free(mh, p);
}

u32 c0_rc_dec(C0MultiHeap *mh, u64 p) {
  if (p == 0ULL || (p & C0_RC_SCALAR_MASK) != 0ULL) {
    return 0u;
  }
  u64 hdr = *(u64 *)p;
  u64 rc = hdr & 0xFFFFFFFFULL;
  if (rc == 0ULL) {
    return 0u;
  }
  if (rc == 1ULL) {
    c0_rc_free_leaf(mh, p);
    return 1u;
  }
  u64 new_rc = (rc - 1ULL) & 0xFFFFFFFFULL;
  *(u64 *)p = (hdr & 0xFFFFFFFF00000000ULL) | new_rc;
  return 0u;
}
"

/-- Closed acyclic `LeanQbe.T.Module` combining `C0Alloc` + `C0MultiHeap` + `C0RcObj` (`40` fns). -/
def c0GrowableMod : LeanQbe.T.Module :=
  { fns := c0MultiHeapMod.fns ++ c0_rc_fns, externs := [], exits := [] }

end

#guard c0_rc_fns.length == 5
#guard c0GrowableMod.fns.length == 40
#guard (c0GrowableMod.fns.map Fn.name).eraseDups.length == 40
#guard c0GrowableMod.checkAcyclic == true
#guard c0GrowableMod.exits.isEmpty
#guard c0GrowableMod.externs.isEmpty
#guard c0GrowableMod.fns.all (fun f => f.as.length <= 4)

public section

theorem c0GrowableMod_fns : c0GrowableMod.fns = c0MultiHeapMod.fns ++ c0_rc_fns := rfl

theorem c0GrowableMod_externs : c0GrowableMod.externs = [] := rfl

theorem c0GrowableMod_noExit : c0GrowableMod.exits = [] := rfl

theorem c0GrowableMod_checkAcyclic : c0GrowableMod.checkAcyclic = true := by
  c0_alloc_kernel_rfl

theorem c0GrowableMod_wf : ∀ f ∈ c0GrowableMod.fns, f.Wf := by
  intro f hf
  simp only [c0GrowableMod, List.mem_append] at hf
  rcases hf with hm | hr
  · exact c0MultiHeapMod_wf f hm
  · exact fns_wf f hr

end

end LeanQbe.T.Std.Alloc.Growable.Src.RcObj
