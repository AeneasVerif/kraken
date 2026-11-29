/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Arisca.Src.Header
import LeanQbe.T.Examples.Arisca.Src.HeaderElab
meta import LeanQbe.T.Examples.Arisca.Src.Header
meta import LeanQbe.T.Examples.Arisca.Src.Module

/-!
# Track-1B C0 Host Wrapper for 0-WASI `arisca_certgen_cpp` (`Arisca.WasmFull.Module`)

Defines the TOCTOU-free C0 host wrapper (`arisca_full_solve_and_check_aig` +
`arisca_full_solve_and_check_bytes`) on top of unmodified `ariscaModule` (`47` fns total):
1. Host owns `ArAigDesc` / `ArBytesDesc` + `u64 *aig` + `u32 *olit` strictly OUTSIDE `wasm_mem`.
2. Copies `"AIG0"` (`0x30474941`) descriptor + `aig` + `olit` unidirectionally into
   `wasm_mem[0x110000 .. art_off)` (`> __heap_base`, preserving `Normalize` slots `[1016..1024)`,
   `.data`, and the `1 MiB` C++ shadow stack).
3. Calls external `T/Wasm`-lowered `arisca_wasm_solve_aig`
   (`vm_ctx, fuel, 0x110000, art_off, max_art`).
4. Rejects (`0ULL`) on trap/OOF (`status != 0`), invalid/OOB ART length, or mismatched `spec`
   header (`art_w[2] != spec`), supporting `spec ∈ {0, 1, 2}` (`UnsignedMul`, `SignedMul`, `Miter`).
5. Calls verified `arisca_check_aig` using UNTOUCHED host `aig` + `olit` and read-only
   `wasm_mem[art_off .. art_off + art_len)`, returning `20ULL` iff accepted.

Strictly data-pure (`0` `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module

@[expose] public section

c0_header! "arisca_full.h" "
#define AR_WASM_IN_BASE 0x110000ULL
#define AR_AIG0_MAGIC   0x30474941u
#define AR_MAX_ART_CAP  0x2000000ULL

typedef struct {
  u64 *aig;
  u32 *olit;
  u32 M;
  u32 I;
  u32 A;
  u32 O;
} ArAigDesc;

_Static_assert(sizeof(ArAigDesc) == 32, \"ArAigDesc must be 32 bytes\");
_Static_assert(offsetof(ArAigDesc, aig) == 0, \"ArAigDesc.aig offset\");
_Static_assert(offsetof(ArAigDesc, olit) == 8, \"ArAigDesc.olit offset\");
_Static_assert(offsetof(ArAigDesc, M) == 16, \"ArAigDesc.M offset\");
_Static_assert(offsetof(ArAigDesc, I) == 20, \"ArAigDesc.I offset\");
_Static_assert(offsetof(ArAigDesc, A) == 24, \"ArAigDesc.A offset\");
_Static_assert(offsetof(ArAigDesc, O) == 28, \"ArAigDesc.O offset\");

typedef struct {
  const u8 *aig;
  u64 aig_len;
  u64 spec;
} ArBytesDesc;

_Static_assert(sizeof(ArBytesDesc) == 24, \"ArBytesDesc must be 24 bytes\");
_Static_assert(offsetof(ArBytesDesc, aig) == 0, \"ArBytesDesc.aig offset\");
_Static_assert(offsetof(ArBytesDesc, aig_len) == 8, \"ArBytesDesc.aig_len offset\");
_Static_assert(offsetof(ArBytesDesc, spec) == 16, \"ArBytesDesc.spec offset\");

typedef C0_RET3(u32, u64, u32) ar_wasm_ret;
"

arisca_c0! arisca_wasm_full "
#include \"arisca_internal.h\"
#include \"arisca_full.h\"

extern u32 ar_rd32(const u8 *p);
extern bool ar_parse_aig(ArCtx *cx, const u8 *b, u64 n);
extern bool arisca_check_aig(ArCtx *cx, u8 *art, u64 art_len);
extern ar_wasm_ret arisca_wasm_solve_aig(u64 vm_ctx, u64 fuel,
                                         u32 aig_off, u32 art_off, u32 max_art);

u64 arisca_full_solve_and_check_aig(u64 desc_ptr, u64 spec, u64 vm_ctx, u64 fuel,
                                    u64 work_ptr, u64 work_len) {
  if (desc_ptr == 0ULL || vm_ctx == 0ULL || work_ptr == 0ULL) { return AR_REJECT; }
  if (spec > 2ULL) { return AR_REJECT; }
  if (work_len > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return AR_REJECT; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_len < pad + sizeof(ArCtx)) { return AR_REJECT; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_len - pad;

  const ArAigDesc *desc = (const ArAigDesc *)desc_ptr;
  u64 host_aig_ptr = (u64)(desc->aig);
  u64 host_olit_ptr = (u64)(desc->olit);
  u32 M = desc->M;
  u32 I = desc->I;
  u32 A = desc->A;
  u32 O = desc->O;

  if (M > 0x3FFFFFF0u) { return AR_REJECT; }
  if ((u64)I + (u64)A != (u64)M) { return AR_REJECT; }
  if (spec == 2ULL) {
    if (O < 2u || (O & 1u) != 0u || (O >> 1) > 128u) { return AR_REJECT; }
  } else {
    if ((I & 1u) != 0u || I < 2u) { return AR_REJECT; }
    if (O < 1u || O > 128u) { return AR_REJECT; }
  }
  if (host_aig_ptr == 0ULL || host_olit_ptr == 0ULL) { return AR_REJECT; }

  u64 aig_words = (u64)M + 1ULL;
  u64 aig_bytes = 8ULL * aig_words;
  u64 olit_bytes = 4ULL * (u64)O;
  u64 top0 = sizeof(ArCtx) + aig_bytes + olit_bytes;
  if (avail < top0) { return AR_REJECT; }

  u64 *vm = (u64 *)vm_ctx;
  u64 mem_base = vm[0];
  u64 mem_len = vm[1];
  u64 mem_cap = vm[2];
  if (mem_base == 0ULL || mem_len > mem_cap || mem_cap > 0xFFFFFFFFULL) {
    return AR_REJECT;
  }
  if (mem_cap > 0xFFFFFFFFFFFFFFFFULL - mem_base) { return AR_REJECT; }

  u64 in_base = AR_WASM_IN_BASE;
  if (mem_len <= in_base) { return AR_REJECT; }
  u64 aig_off = in_base + 32ULL;
  u64 olit_off = aig_off + aig_bytes;
  u64 in_end = olit_off + olit_bytes;
  u64 art_off = (in_end + 7ULL) & ~7ULL;
  if (art_off > mem_len || mem_len - art_off < 128ULL) { return AR_REJECT; }
  u64 rem_wasm = mem_len - art_off;
  u64 max_art = (rem_wasm >> 2) & ~7ULL;
  if (max_art > AR_MAX_ART_CAP) { max_art = AR_MAX_ART_CAP; }
  if (max_art < 40ULL) { return AR_REJECT; }

  /* 1. Unidirectionally copy AIG0 descriptor + host AIG into wasm_mem[0x110000 .. art_off). */
  u32 *wm_hdr = (u32 *)(mem_base + in_base);
  wm_hdr[0] = AR_AIG0_MAGIC;
  wm_hdr[1] = (u32)spec;
  wm_hdr[2] = I;
  wm_hdr[3] = A;
  wm_hdr[4] = O;
  wm_hdr[5] = (u32)aig_off;
  wm_hdr[6] = (u32)olit_off;
  wm_hdr[7] = 0u;

  u64 *wm_aig = (u64 *)(mem_base + aig_off);
  const u64 *h_aig = (const u64 *)host_aig_ptr;
  u64 ki = 0ULL;
  while (ki < aig_words) {
    wm_aig[ki] = h_aig[ki];
    ki = ki + 1ULL;
  }
  u32 *wm_olit = (u32 *)(mem_base + olit_off);
  const u32 *h_olit = (const u32 *)host_olit_ptr;
  u32 kj = 0u;
  while (kj < O) {
    wm_olit[kj] = h_olit[kj];
    kj = kj + 1u;
  }

  /* 2. Execute sandboxed Wasm heuristic guest. */
  u32 status = 0u;
  u64 rem_fuel = 0ULL;
  u32 art_len = 0u;
  C0_TIE3(status, rem_fuel, art_len,
          arisca_wasm_solve_aig(vm_ctx, fuel, (u32)in_base, (u32)art_off, (u32)max_art));

  u64 mem_len2 = vm[1];
  if (mem_len2 > mem_cap) { return AR_REJECT; }
  if (status != 0u || art_len < 40u || (u64)art_len > max_art) {
    return AR_REJECT;
  }
  if ((u64)art_len > mem_len2 - art_off) { return AR_REJECT; }

  /* Enforce requested spec word (word[2] == spec) before verified check. */
  u32 spec_w = ar_rd32((const u8 *)(mem_base + art_off + 8ULL));
  if (spec_w != (u32)spec) { return AR_REJECT; }

  /* 3. Populate fresh ArCtx using UNTOUCHED host AIG + read-only wasm_mem[art_off..]. */
  u8 *zp = (u8 *)work_base;
  u64 zi = 0ULL;
  while (zi < sizeof(ArCtx)) {
    zp[zi] = (u8)0;
    zi = zi + 1ULL;
  }
  ArCtx *cx = (ArCtx *)work_base;
  cx->w = zp;
  cx->wlen = avail;
  cx->aig = (u64 *)(work_base + sizeof(ArCtx));
  cx->olit = (u32 *)(work_base + sizeof(ArCtx) + aig_bytes);
  cx->top = top0;
  cx->M = M;
  cx->I = I;
  cx->A = A;
  cx->O = O;

  ki = 0ULL;
  while (ki < aig_words) {
    cx->aig[ki] = h_aig[ki];
    ki = ki + 1ULL;
  }
  kj = 0u;
  while (kj < O) {
    cx->olit[kj] = h_olit[kj];
    kj = kj + 1u;
  }

  if (arisca_check_aig(cx, (u8 *)(mem_base + art_off), (u64)art_len)) {
    return AR_ACCEPT;
  }
  return AR_REJECT;
}

u64 arisca_full_solve_and_check_bytes(u64 bytes_desc_ptr, u64 vm_ctx, u64 fuel,
                                      u64 work_ptr, u64 work_len) {
  if (bytes_desc_ptr == 0ULL || vm_ctx == 0ULL || work_ptr == 0ULL) { return AR_REJECT; }
  if (work_len > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return AR_REJECT; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_len < pad + sizeof(ArCtx)) { return AR_REJECT; }
  u64 work_base = work_ptr + pad;
  u64 avail = work_len - pad;

  const ArBytesDesc *bdesc = (const ArBytesDesc *)bytes_desc_ptr;
  u64 aig_ptr = (u64)(bdesc->aig);
  u64 aig_len = bdesc->aig_len;
  u64 spec = bdesc->spec;
  if (aig_ptr == 0ULL || spec > 2ULL) { return AR_REJECT; }
  if (aig_len > 0xFFFFFFFFFFFFFFFFULL - aig_ptr) { return AR_REJECT; }

  u8 *zp = (u8 *)work_base;
  u64 zi = 0ULL;
  while (zi < sizeof(ArCtx)) {
    zp[zi] = (u8)0;
    zi = zi + 1ULL;
  }
  ArCtx *cx = (ArCtx *)work_base;
  cx->w = zp;
  cx->wlen = avail;
  cx->top = sizeof(ArCtx);
  if (!ar_parse_aig(cx, (const u8 *)aig_ptr, aig_len)) {
    return AR_REJECT;
  }
  u64 d_off = (cx->top + 7ULL) & ~7ULL;
  if (d_off > avail || avail - d_off < sizeof(ArAigDesc)) {
    return AR_REJECT;
  }
  ArAigDesc *desc = (ArAigDesc *)(work_base + d_off);
  desc->aig = cx->aig;
  desc->olit = cx->olit;
  desc->M = cx->M;
  desc->I = cx->I;
  desc->A = cx->A;
  desc->O = cx->O;
  return arisca_full_solve_and_check_aig(
    (u64)desc, spec, vm_ctx, fuel, work_base + d_off + sizeof(ArAigDesc),
    avail - (d_off + sizeof(ArAigDesc)));
}
"

/-- Ordered live functions of the Track-1B host wrapper (`2` fns). -/
def fullHostFns : List Fn := arisca_wasm_full_fns

/-- External Wasm guest signature lowered by `T/Wasm` (`5` params, `3` returns). -/
def wasmGuestExtern : Extern :=
  ⟨"arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]⟩

/-- Combined host + verified ARiSCA checker module (`47` fns, `1` Wasm extern, `0` exits). -/
def hostAriscaFullMod : LeanQbe.T.Module :=
  { fns := ariscaModule.fns ++ fullHostFns
    externs := [wasmGuestExtern]
    exits := [] }

end

#guard hostAriscaFullMod.fns.length == 47
#guard (hostAriscaFullMod.fns.map Fn.name).eraseDups.length == 47
#guard hostAriscaFullMod.checkAcyclic == true
#guard hostAriscaFullMod.exits.isEmpty
#guard hostAriscaFullMod.fns.all (fun f => f.as.length <= 6)

public section

theorem arisca_full_solve_and_check_aig_wf :
    Func.Wf arisca_full_solve_and_check_aig_body := by
  arisca_wf_reify

theorem arisca_full_solve_and_check_bytes_wf :
    Func.Wf arisca_full_solve_and_check_bytes_body := by
  arisca_wf_reify

theorem fullHostFns_wf : ∀ f ∈ fullHostFns, f.Wf := by
  intro f hf
  simp only [fullHostFns, arisca_wasm_full_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact arisca_full_solve_and_check_aig_wf
  · exact arisca_full_solve_and_check_bytes_wf

theorem hostAriscaFullMod_wf : ∀ f ∈ hostAriscaFullMod.fns, f.Wf := by
  intro f hf
  rcases List.mem_append.mp hf with h | h
  · exact ariscaModule_wf f h
  · exact fullHostFns_wf f h

theorem hostAriscaFullMod_checkAcyclic : hostAriscaFullMod.checkAcyclic = true := by
  arisca_kernel_rfl

end

end LeanQbe.T.Examples.Arisca.WasmFull
