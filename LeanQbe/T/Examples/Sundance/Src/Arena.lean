/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Sundance.Src.Header
import LeanQbe.T.Frontend.C0.Cpp.Elab

/-!
# Sundance Hash-Consed 16B `TermArena`, `StrPool` & `CPC1` Serializer (`Sundance/Src/Arena.lean`)

Implements in pure acyclic `C0++` (zero recursion, `C0Alloc`-backed dyadic pages via
`sd_pages_alloc`/`sd_pages_realloc`/`sd_pages_free`):
- `StrPool`: `O(1)` open-addressed FxHash string interner with dynamic rehashing.
- `TermArena`: frozen 16-byte `SortRec[]`, `SymRec[]`, `NodeRec[]`, flat `u32 pool[]`,
  `u64 lits[]`, `asserts[]`, `lemmas[]`, `dt_words[]`, and power-of-2 FxHash hash-consing
  for both sorts and DAG nodes (zero pool/lit bloat on hash-cons hits; strict topological
  `child < self` enforced on every constructor).
- `NodeOp` constructors (`mk_const0`, `mk_unary`, `mk_binary`, `mk_pooled`, `mk_node`,
  `mk_sym_ref`, `mk_sym_app`, `mk_int_lit`, `mk_int_u64`, `mk_real_lit`, `mk_bv_lit`,
  `mk_not`, `mk_eq`, `mk_ite`, `add_assert`, `add_dt_word`, `mark_prob_end`).
- `serialize_prob_bytes`: zero-translation `CPC1` binary `PROB` serializer with exact
  8-byte aligned sections and zero-padded odd `u32` trailers.

Strictly data-pure (`private import` of `C0.Cpp.Elab` per M3; `0` Proof/Spec/Arch imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Src.Arena

open LeanQbe.T
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Sundance.Src.Header

@[expose] public section

cpp0_header! "sundance_arena.hpp" "
#ifndef SUNDANCE_ARENA_HPP
#define SUNDANCE_ARENA_HPP

#include \"sundance_types.hpp\"

namespace sundance {

static constexpr u64 FX_SEED = 0x517CC1B727220A95ULL;
static constexpr u64 FX_MULT = 0x9E3779B97F4A7C15ULL;

static inline u64 fx_mix64(u64 h, u64 v) {
  u64 x = (h ^ v) * FX_MULT;
  return x ^ (x >> 32);
}

static inline u64 gcd_u64(u64 a, u64 b) {
  while (b != 0ULL) {
    u64 r = a % b;
    a = b;
    b = r;
  }
  return a;
}

static inline u32 read_u32_le(const u8 *p) {
  return static_cast<u32>(p[0]) |
         (static_cast<u32>(p[1]) << 8) |
         (static_cast<u32>(p[2]) << 16) |
         (static_cast<u32>(p[3]) << 24);
}

static inline void write_u32_le(u8 *p, u32 v) {
  p[0] = static_cast<u8>(v & 0xFFu);
  p[1] = static_cast<u8>((v >> 8) & 0xFFu);
  p[2] = static_cast<u8>((v >> 16) & 0xFFu);
  p[3] = static_cast<u8>((v >> 24) & 0xFFu);
}

static inline u64 read_u64_le(const u8 *p) {
  u64 lo = static_cast<u64>(read_u32_le(p));
  u64 hi = static_cast<u64>(read_u32_le(p + 4));
  return lo | (hi << 32);
}

static inline u64 write_u64_le(u8 *p, u64 v) {
  write_u32_le(p, static_cast<u32>(v & 0xFFFFFFFFULL));
  write_u32_le(p + 4, static_cast<u32>(v >> 32));
  return v;
}

static inline u32 next_pow2_cap(u32 cap, u32 need) {
  u32 nc = (cap == 0u) ? 64u : cap;
  while (nc < need) { nc = nc * 2u; }
  return nc;
}

static inline u64 grow_pages(C0Heap *h, u64 ptr, u32 *cap, u32 need, u64 elem_sz) {
  if (need <= *cap) { return ptr; }
  u32 nc = next_pow2_cap(*cap, need);
  u64 np = sd_pages_realloc(h, ptr, static_cast<u64>(*cap) * elem_sz,
                            static_cast<u64>(nc) * elem_sz);
  if (np == 0ULL) { return 0ULL; }
  *cap = nc;
  return np;
}

expected<void, FeErr> str_pool_init(StrPool &sp, PageBump *bump);
optional<u32> str_pool_find(StrPool const &sp, const u8 *p, u32 len);
expected<u32, FeErr> str_pool_intern(StrPool &sp, const u8 *p, u32 len);

expected<void, FeErr> arena_init(TermArena &a, PageBump *bump, StrPool *strs);
expected<u32, FeErr> arena_intern_sort(TermArena &a, SortKind kind, u32 p0, u32 p1);
expected<u32, FeErr> arena_add_sym(TermArena &a, SymKind kind, u32 name_str,
                                   u32 ret_sort, span<const u32> arg_sorts);
expected<u32, FeErr> arena_mk_const0(TermArena &a, NodeOp op, u32 sort_id);
expected<u32, FeErr> arena_mk_unary(TermArena &a, NodeOp op, u32 c0, u32 sort_id);
expected<u32, FeErr> arena_mk_binary(TermArena &a, NodeOp op, u32 c0, u32 c1, u32 sort_id);
expected<u32, FeErr> arena_mk_pooled(TermArena &a, NodeOp op,
                                     span<const u32> children, u32 sort_id);
expected<u32, FeErr> arena_mk_node(TermArena &a, NodeOp op,
                                   span<const u32> args, u32 sort_id);
expected<u32, FeErr> arena_mk_sym_ref(TermArena &a, u32 sym_id);
expected<u32, FeErr> arena_mk_sym_app(TermArena &a, u32 sym_id, span<const u32> args);
expected<u32, FeErr> arena_mk_int_lit(TermArena &a, bool is_neg, span<const u64> limbs);
expected<u32, FeErr> arena_mk_int_u64(TermArena &a, u64 mag, bool is_neg);
expected<u32, FeErr> arena_mk_real_lit(TermArena &a, bool is_neg, u64 num, u64 den);
expected<u32, FeErr> arena_mk_bv_lit(TermArena &a, u32 width, span<const u64> limbs);
expected<u32, FeErr> arena_mk_str_lit(TermArena &a, const u8 *bytes, u32 len);
expected<u32, FeErr> arena_mk_not(TermArena &a, u32 t);
expected<u32, FeErr> arena_mk_eq(TermArena &a, u32 lhs, u32 rhs);
expected<u32, FeErr> arena_mk_ite(TermArena &a, u32 cond, u32 thn, u32 els);
expected<void, FeErr> arena_add_assert(TermArena &a, u32 tid);
expected<void, FeErr> arena_add_dt_word(TermArena &a, u32 w);
expected<void, FeErr> arena_rebuild_indexes(TermArena &a);
void arena_mark_prob_end(TermArena &a);
expected<u32, FeErr> arena_subst_dag(TermArena &a, u32 root,
                                     const u32 *param_syms, const u32 *arg_tids, u32 n_params);
expected<u64, FeErr> arena_serialize_prob(TermArena const &a, u8 *out_buf, u64 out_cap);

} // namespace sundance

#endif
"

cpp0_decl! (wf := true, prune_inline := true) sd_arena "
#include \"sundance_arena.hpp\"

namespace sundance {

static inline void zero_u32_buf(u32 *p, u32 n) {
  u32 i = 0u;
  while (i < n) {
    p[i] = 0u;
    i = i + 1u;
  }
}

static inline u64 hash_bytes(const u8 *p, u32 len) {
  u64 h = FX_SEED ^ static_cast<u64>(len);
  u32 i = 0u;
  while (i < len) {
    h = fx_mix64(h, static_cast<u64>(p[i]));
    i = i + 1u;
  }
  return h;
}

static inline bool bytes_equal(const u8 *a, const u8 *b, u32 len) {
  u32 i = 0u;
  while (i < len) {
    if (a[i] != b[i]) {
      return false;
    }
    i = i + 1u;
  }
  return true;
}

static inline u64 hash_sort_key(u32 kind, u32 p0, u32 p1) {
  u64 h = fx_mix64(FX_SEED, (static_cast<u64>(kind) << 32) | static_cast<u64>(p0));
  return fx_mix64(h, static_cast<u64>(p1));
}

static inline u64 hash_inline_key(u32 a0, u32 a1, u32 op_ar, u32 sort_id) {
  u64 lo = static_cast<u64>(a0) | (static_cast<u64>(a1) << 32);
  u64 hi = static_cast<u64>(op_ar) | (static_cast<u64>(sort_id) << 32);
  return fx_mix64(fx_mix64(FX_SEED, lo), hi);
}

static inline u64 hash_u32_slice(u32 op_ar, u32 sort_id, const u32 *words, u32 n) {
  u64 h = fx_mix64(FX_SEED, static_cast<u64>(op_ar) | (static_cast<u64>(sort_id) << 32));
  h = fx_mix64(h, static_cast<u64>(n));
  u32 i = 0u;
  while (i < n) {
    h = fx_mix64(h, static_cast<u64>(words[i]));
    i = i + 1u;
  }
  return h;
}

static inline u64 hash_sym_app_key(u32 op_ar, u32 sort_id, u32 sym_id,
                                   const u32 *args, u32 n_args) {
  u64 h = fx_mix64(FX_SEED, static_cast<u64>(op_ar) | (static_cast<u64>(sort_id) << 32));
  h = fx_mix64(h, static_cast<u64>(n_args + 1u));
  h = fx_mix64(h, static_cast<u64>(sym_id));
  u32 i = 0u;
  while (i < n_args) {
    h = fx_mix64(h, static_cast<u64>(args[i]));
    i = i + 1u;
  }
  return h;
}

static inline u64 hash_u64_slice(u32 op_ar, u32 sort_id, const u64 *limbs, u32 n) {
  u64 h = fx_mix64(FX_SEED, static_cast<u64>(op_ar) | (static_cast<u64>(sort_id) << 32));
  h = fx_mix64(h, static_cast<u64>(n));
  u32 i = 0u;
  while (i < n) {
    h = fx_mix64(h, limbs[i]);
    i = i + 1u;
  }
  return h;
}

static inline u64 hash_node_rec(TermArena const &a, NodeRec const &r) {
  ArityCode ar = node_arity(r);
  if (ar == ArityCode::POOLED || ar == ArityCode::SYM_APP) {
    return hash_u32_slice(r.op_ar, r.sort_id, a.pool + r.a0, r.a1);
  }
  if (ar == ArityCode::LITERAL) {
    return hash_u64_slice(r.op_ar, r.sort_id, a.lits + r.a0, r.a1);
  }
  return hash_inline_key(r.a0, r.a1, r.op_ar, r.sort_id);
}

static inline bool u32_slice_eq(const u32 *x, const u32 *y, u32 n) {
  u32 i = 0u;
  while (i < n) {
    if (x[i] != y[i]) {
      return false;
    }
    i = i + 1u;
  }
  return true;
}

static inline bool u64_slice_eq(const u64 *x, const u64 *y, u32 n) {
  u32 i = 0u;
  while (i < n) {
    if (x[i] != y[i]) {
      return false;
    }
    i = i + 1u;
  }
  return true;
}

/* ========================= StrPool ========================= */

expected<void, FeErr> str_pool_init(StrPool &sp, PageBump *bump) {
  if (bump == nullptr || bump->heap == nullptr) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  sp.bump = bump;
  sp.cap_bytes = 4096u;
  sp.cap_strs = 1024u;
  sp.ht_cap = 1024u;
  sp.ht_mask = 1023u;
  sp.len_bytes = 0u;
  sp.n_strs = 0u;
  u64 pb = sd_pages_alloc(bump->heap, static_cast<u64>(sp.cap_bytes));
  u64 po = sd_pages_alloc(bump->heap, static_cast<u64>(sp.cap_strs) * 4ULL);
  u64 pl = sd_pages_alloc(bump->heap, static_cast<u64>(sp.cap_strs) * 4ULL);
  u64 ph = sd_pages_alloc(bump->heap, static_cast<u64>(sp.ht_cap) * 4ULL);
  if (pb == 0ULL || po == 0ULL || pl == 0ULL || ph == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  sp.bytes = reinterpret_cast<u8 *>(pb);
  sp.id_off = reinterpret_cast<u32 *>(po);
  sp.id_len = reinterpret_cast<u32 *>(pl);
  sp.ht_slots = reinterpret_cast<u32 *>(ph);
  zero_u32_buf(sp.ht_slots, sp.ht_cap);
  return expected<void, FeErr>::ok();
}

static expected<void, FeErr> str_pool_rehash(StrPool &sp, u32 new_cap) {
  u64 ph = sd_pages_alloc(sp.bump->heap, static_cast<u64>(new_cap) * 4ULL);
  if (ph == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  u32 *ns = reinterpret_cast<u32 *>(ph);
  zero_u32_buf(ns, new_cap);
  u32 mask = new_cap - 1u;
  u32 id = 0u;
  while (id < sp.n_strs) {
    u64 h = hash_bytes(sp.bytes + sp.id_off[id], sp.id_len[id]);
    u32 idx = static_cast<u32>(h) & mask;
    while (ns[idx] != 0u) {
      idx = (idx + 1u) & mask;
    }
    ns[idx] = id + 1u;
    id = id + 1u;
  }
  sd_pages_free(sp.bump->heap, reinterpret_cast<u64>(sp.ht_slots),
                static_cast<u64>(sp.ht_cap) * 4ULL);
  sp.ht_slots = ns;
  sp.ht_cap = new_cap;
  sp.ht_mask = mask;
  return expected<void, FeErr>::ok();
}

optional<u32> str_pool_find(StrPool const &sp, const u8 *p, u32 len) {
  u64 h = hash_bytes(p, len);
  u32 idx = static_cast<u32>(h) & sp.ht_mask;
  while (true) {
    u32 slot = sp.ht_slots[idx];
    if (slot == 0u) {
      return std::nullopt;
    }
    u32 id = slot - 1u;
    if (sp.id_len[id] == len && bytes_equal(sp.bytes + sp.id_off[id], p, len)) {
      return optional<u32>::some(id);
    }
    idx = (idx + 1u) & sp.ht_mask;
  }
}

expected<u32, FeErr> str_pool_intern(StrPool &sp, const u8 *p, u32 len) {
  auto found = str_pool_find(sp, p, len);
  if (found.has_value()) {
    return expected<u32, FeErr>::ok(found.value_unchecked());
  }
  if ((sp.n_strs + 1u) * 10u >= sp.ht_cap * 7u) {
    TRY_VOID(str_pool_rehash(sp, sp.ht_cap * 2u));
  }
  if (sp.n_strs >= sp.cap_strs) {
    u32 nc = sp.cap_strs * 2u;
    u64 po = sd_pages_realloc(sp.bump->heap, reinterpret_cast<u64>(sp.id_off),
                              static_cast<u64>(sp.cap_strs) * 4ULL,
                              static_cast<u64>(nc) * 4ULL);
    if (po == 0ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    sp.id_off = reinterpret_cast<u32 *>(po);
    u64 pl = sd_pages_realloc(sp.bump->heap, reinterpret_cast<u64>(sp.id_len),
                              static_cast<u64>(sp.cap_strs) * 4ULL,
                              static_cast<u64>(nc) * 4ULL);
    if (pl == 0ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    sp.id_len = reinterpret_cast<u32 *>(pl);
    sp.cap_strs = nc;
  }
  u64 need_b = static_cast<u64>(sp.len_bytes) + static_cast<u64>(len) + 1ULL;
  if (need_b > static_cast<u64>(sp.cap_bytes)) {
    u64 nc = static_cast<u64>(sp.cap_bytes);
    while (nc < need_b) {
      nc = nc * 2ULL;
    }
    if (nc > 0x40000000ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    u64 pb = sd_pages_realloc(sp.bump->heap, reinterpret_cast<u64>(sp.bytes),
                              static_cast<u64>(sp.cap_bytes), nc);
    if (pb == 0ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    sp.bytes = reinterpret_cast<u8 *>(pb);
    sp.cap_bytes = static_cast<u32>(nc);
  }
  u32 id = sp.n_strs;
  u32 off = sp.len_bytes;
  u32 i = 0u;
  while (i < len) {
    sp.bytes[off + i] = p[i];
    i = i + 1u;
  }
  sp.bytes[off + len] = static_cast<u8>(0u);
  sp.id_off[id] = off;
  sp.id_len[id] = len;
  sp.len_bytes = off + len + 1u;
  sp.n_strs = id + 1u;
  u64 h = hash_bytes(p, len);
  u32 idx = static_cast<u32>(h) & sp.ht_mask;
  while (sp.ht_slots[idx] != 0u) {
    idx = (idx + 1u) & sp.ht_mask;
  }
  sp.ht_slots[idx] = id + 1u;
  return expected<u32, FeErr>::ok(id);
}

/* ========================= TermArena Growth ========================= */

static expected<void, FeErr> arena_rehash_sorts(TermArena &a, u32 new_cap) {
  u64 ph = sd_pages_alloc(a.bump->heap, static_cast<u64>(new_cap) * 4ULL);
  if (ph == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  u32 *ns = reinterpret_cast<u32 *>(ph);
  zero_u32_buf(ns, new_cap);
  u32 mask = new_cap - 1u;
  u32 i = 0u;
  while (i < a.n_sorts) {
    u64 h = hash_sort_key(a.sorts[i].kind, a.sorts[i].a, a.sorts[i].b);
    u32 idx = static_cast<u32>(h) & mask;
    while (ns[idx] != 0u) {
      idx = (idx + 1u) & mask;
    }
    ns[idx] = i + 1u;
    i = i + 1u;
  }
  sd_pages_free(a.bump->heap, reinterpret_cast<u64>(a.sort_slots),
                static_cast<u64>(a.sort_ht_cap) * 4ULL);
  a.sort_slots = ns;
  a.sort_ht_cap = new_cap;
  a.sort_ht_mask = mask;
  return expected<void, FeErr>::ok();
}

static expected<void, FeErr> arena_rehash_nodes(TermArena &a, u32 new_cap) {
  u64 ph = sd_pages_alloc(a.bump->heap, static_cast<u64>(new_cap) * 4ULL);
  if (ph == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  u32 *ns = reinterpret_cast<u32 *>(ph);
  zero_u32_buf(ns, new_cap);
  u32 mask = new_cap - 1u;
  u32 i = 0u;
  while (i < a.n_nodes) {
    u64 h = hash_node_rec(a, a.nodes[i]);
    u32 idx = static_cast<u32>(h) & mask;
    while (ns[idx] != 0u) {
      idx = (idx + 1u) & mask;
    }
    ns[idx] = i + 1u;
    i = i + 1u;
  }
  sd_pages_free(a.bump->heap, reinterpret_cast<u64>(a.hc_slots),
                static_cast<u64>(a.hc_cap) * 4ULL);
  a.hc_slots = ns;
  a.hc_cap = new_cap;
  a.hc_mask = mask;
  return expected<void, FeErr>::ok();
}

static expected<void, FeErr> arena_ensure_pool(TermArena &a, u32 extra) {
  u64 need = static_cast<u64>(a.n_pool) + static_cast<u64>(extra);
  if (need <= static_cast<u64>(a.cap_pool)) {
    return expected<void, FeErr>::ok();
  }
  u64 nc = static_cast<u64>(a.cap_pool);
  while (nc < need) {
    nc = nc * 2ULL;
  }
  u64 p = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.pool),
                           static_cast<u64>(a.cap_pool) * 4ULL, nc * 4ULL);
  if (p == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  a.pool = reinterpret_cast<u32 *>(p);
  a.cap_pool = static_cast<u32>(nc);
  return expected<void, FeErr>::ok();
}

static expected<void, FeErr> arena_ensure_lits(TermArena &a, u32 extra) {
  u64 need = static_cast<u64>(a.n_lits) + static_cast<u64>(extra);
  if (need <= static_cast<u64>(a.cap_lits)) {
    return expected<void, FeErr>::ok();
  }
  u64 nc = static_cast<u64>(a.cap_lits);
  while (nc < need) {
    nc = nc * 2ULL;
  }
  u64 p = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.lits),
                           static_cast<u64>(a.cap_lits) * 8ULL, nc * 8ULL);
  if (p == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  a.lits = reinterpret_cast<u64 *>(p);
  a.cap_lits = static_cast<u32>(nc);
  return expected<void, FeErr>::ok();
}

static expected<void, FeErr> arena_ensure_node_slot(TermArena &a) {
  if ((a.n_nodes + 1u) * 10u >= a.hc_cap * 7u) {
    TRY_VOID(arena_rehash_nodes(a, a.hc_cap * 2u));
  }
  if (a.n_nodes < a.cap_nodes) {
    return expected<void, FeErr>::ok();
  }
  u32 nc = a.cap_nodes * 2u;
  u64 p = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.nodes),
                           static_cast<u64>(a.cap_nodes) * 16ULL,
                           static_cast<u64>(nc) * 16ULL);
  if (p == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  a.nodes = reinterpret_cast<NodeRec *>(p);
  a.cap_nodes = nc;
  return expected<void, FeErr>::ok();
}

/* ========================= TermArena Core API ========================= */

expected<u32, FeErr> arena_intern_sort(TermArena &a, SortKind kind, u32 p0, u32 p1) {
  u32 k = static_cast<u32>(kind);
  if (kind == SortKind::BV) {
    if (p0 == 0u || p0 >= CPC_MAX_BV_WIDTH || p1 != 0u) {
      return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
    }
  } else if (kind == SortKind::ARRAY) {
    if (p0 >= a.n_sorts || p1 >= a.n_sorts) {
      return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
    }
  } else if (kind == SortKind::SEQ) {
    if (p0 >= a.n_sorts || p1 != 0u) {
      return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
    }
  }
  u64 h = hash_sort_key(k, p0, p1);
  u32 idx = static_cast<u32>(h) & a.sort_ht_mask;
  while (true) {
    u32 slot = a.sort_slots[idx];
    if (slot == 0u) {
      break;
    }
    u32 sid = slot - 1u;
    if (a.sorts[sid].kind == k && a.sorts[sid].a == p0 && a.sorts[sid].b == p1) {
      return expected<u32, FeErr>::ok(sid);
    }
    idx = (idx + 1u) & a.sort_ht_mask;
  }
  if ((a.n_sorts + 1u) * 10u >= a.sort_ht_cap * 7u) {
    TRY_VOID(arena_rehash_sorts(a, a.sort_ht_cap * 2u));
  }
  if (a.n_sorts >= a.cap_sorts) {
    u32 nc = a.cap_sorts * 2u;
    u64 p = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.sorts),
                             static_cast<u64>(a.cap_sorts) * 16ULL,
                             static_cast<u64>(nc) * 16ULL);
    if (p == 0ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    a.sorts = reinterpret_cast<SortRec *>(p);
    a.cap_sorts = nc;
  }
  u32 sid = a.n_sorts;
  a.sorts[sid].self = sid;
  a.sorts[sid].kind = k;
  a.sorts[sid].a = p0;
  a.sorts[sid].b = p1;
  a.n_sorts = sid + 1u;
  u32 ins = static_cast<u32>(h) & a.sort_ht_mask;
  while (a.sort_slots[ins] != 0u) {
    ins = (ins + 1u) & a.sort_ht_mask;
  }
  a.sort_slots[ins] = sid + 1u;
  return expected<u32, FeErr>::ok(sid);
}

expected<u32, FeErr> arena_add_sym(TermArena &a, SymKind kind, u32 name_str,
                                   u32 ret_sort, span<const u32> arg_sorts) {
  if (ret_sort >= a.n_sorts || arg_sorts.size() >= 0x01000000ULL) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 arity = static_cast<u32>(arg_sorts.size());
  u32 i = 0u;
  while (i < arity) {
    if (arg_sorts[static_cast<u64>(i)] >= a.n_sorts) {
      return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
    }
    i = i + 1u;
  }
  if (a.n_syms >= a.cap_syms) {
    u32 nc = a.cap_syms * 2u;
    u64 ps = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.syms),
                              static_cast<u64>(a.cap_syms) * 16ULL,
                              static_cast<u64>(nc) * 16ULL);
    if (ps == 0ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    a.syms = reinterpret_cast<SymRec *>(ps);
    u64 pn = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.sym_names),
                              static_cast<u64>(a.cap_syms) * 4ULL,
                              static_cast<u64>(nc) * 4ULL);
    if (pn == 0ULL) {
      return expected<u32, FeErr>::err(FeErr::OOM);
    }
    a.sym_names = reinterpret_cast<u32 *>(pn);
    a.cap_syms = nc;
  }
  u32 poff = 0u;
  if (arity > 0u) {
    TRY_VOID(arena_ensure_pool(a, arity));
    poff = a.n_pool;
    i = 0u;
    while (i < arity) {
      a.pool[poff + i] = arg_sorts[static_cast<u64>(i)];
      i = i + 1u;
    }
    a.n_pool = poff + arity;
  }
  u32 sid = a.n_syms;
  a.syms[sid].self = sid;
  a.syms[sid].kind_arity = pack_sym_w1(kind, arity);
  a.syms[sid].ret_sort = ret_sort;
  a.syms[sid].pool_off = poff;
  a.sym_names[sid] = name_str;
  a.n_syms = sid + 1u;
  return expected<u32, FeErr>::ok(sid);
}

static expected<u32, FeErr> intern_inline_node(TermArena &a, NodeOp op, ArityCode ar,
                                               u32 a0, u32 a1, u32 sort_id) {
  if (sort_id >= a.n_sorts) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 op_ar = pack_node_w2(op, ar);
  u64 h = hash_inline_key(a0, a1, op_ar, sort_id);
  u32 idx = static_cast<u32>(h) & a.hc_mask;
  while (true) {
    u32 slot = a.hc_slots[idx];
    if (slot == 0u) {
      break;
    }
    u32 tid = slot - 1u;
    if (a.nodes[tid].a0 == a0 && a.nodes[tid].a1 == a1 &&
        a.nodes[tid].op_ar == op_ar && a.nodes[tid].sort_id == sort_id) {
      return expected<u32, FeErr>::ok(tid);
    }
    idx = (idx + 1u) & a.hc_mask;
  }
  TRY_VOID(arena_ensure_node_slot(a));
  u32 tid = a.n_nodes;
  a.nodes[tid].a0 = a0;
  a.nodes[tid].a1 = a1;
  a.nodes[tid].op_ar = op_ar;
  a.nodes[tid].sort_id = sort_id;
  a.n_nodes = tid + 1u;
  u32 ins = static_cast<u32>(h) & a.hc_mask;
  while (a.hc_slots[ins] != 0u) {
    ins = (ins + 1u) & a.hc_mask;
  }
  a.hc_slots[ins] = tid + 1u;
  return expected<u32, FeErr>::ok(tid);
}

expected<u32, FeErr> arena_mk_const0(TermArena &a, NodeOp op, u32 sort_id) {
  return intern_inline_node(a, op, ArityCode::INLINE0, 0u, 0u, sort_id);
}

expected<void, FeErr> arena_init(TermArena &a, PageBump *bump, StrPool *strs) {
  if (bump == nullptr || bump->heap == nullptr || strs == nullptr) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  a.bump = bump;
  a.strs = strs;
  a.cap_sorts = 256u;
  a.cap_syms = 256u;
  a.cap_nodes = 512u;
  a.cap_pool = 1024u;
  a.cap_lits = 512u;
  a.cap_asserts = 1024u;
  a.cap_lemmas = 1024u;
  a.cap_dt = 1024u;
  a.hc_cap = 1024u;
  a.hc_mask = 1023u;
  a.sort_ht_cap = 1024u;
  a.sort_ht_mask = 1023u;
  a.n_sorts = 0u;
  a.n_syms = 0u;
  a.n_nodes = 0u;
  a.n_pool = 0u;
  a.n_lits = 0u;
  a.n_asserts = 0u;
  a.n_lemmas = 0u;
  a.n_dt = 0u;
  a.next_usort_ord = 0u;
  a.next_dt_ord = 0u;
  a.prob_sorts_mark = CPC_NONE_ID;
  a.prob_syms_mark = CPC_NONE_ID;
  a.prob_nodes_mark = CPC_NONE_ID;
  a.prob_pool_mark = CPC_NONE_ID;
  a.prob_lits_mark = CPC_NONE_ID;
  a.reserved0 = 0u;
  a.reserved1 = 0u;

  u64 p_sorts = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_sorts) * 16ULL);
  u64 p_syms  = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_syms) * 16ULL);
  u64 p_snm   = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_syms) * 4ULL);
  u64 p_nodes = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_nodes) * 16ULL);
  u64 p_pool  = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_pool) * 4ULL);
  u64 p_lits  = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_lits) * 8ULL);
  u64 p_asrt  = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_asserts) * 4ULL);
  u64 p_lem   = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_lemmas) * 4ULL);
  u64 p_dt    = sd_pages_alloc(bump->heap, static_cast<u64>(a.cap_dt) * 4ULL);
  u64 p_hc    = sd_pages_alloc(bump->heap, static_cast<u64>(a.hc_cap) * 4ULL);
  u64 p_sht   = sd_pages_alloc(bump->heap, static_cast<u64>(a.sort_ht_cap) * 4ULL);
  if (p_sorts == 0ULL || p_syms == 0ULL || p_snm == 0ULL || p_nodes == 0ULL ||
      p_pool == 0ULL || p_lits == 0ULL || p_asrt == 0ULL || p_lem == 0ULL ||
      p_dt == 0ULL || p_hc == 0ULL || p_sht == 0ULL) {
    return expected<void, FeErr>::err(FeErr::OOM);
  }
  a.sorts = reinterpret_cast<SortRec *>(p_sorts);
  a.syms = reinterpret_cast<SymRec *>(p_syms);
  a.sym_names = reinterpret_cast<u32 *>(p_snm);
  a.nodes = reinterpret_cast<NodeRec *>(p_nodes);
  a.pool = reinterpret_cast<u32 *>(p_pool);
  a.lits = reinterpret_cast<u64 *>(p_lits);
  a.asserts = reinterpret_cast<u32 *>(p_asrt);
  a.lemmas = reinterpret_cast<u32 *>(p_lem);
  a.dt_words = reinterpret_cast<u32 *>(p_dt);
  a.hc_slots = reinterpret_cast<u32 *>(p_hc);
  a.sort_slots = reinterpret_cast<u32 *>(p_sht);
  zero_u32_buf(a.hc_slots, a.hc_cap);
  zero_u32_buf(a.sort_slots, a.sort_ht_cap);

  TRY(auto sb, arena_intern_sort(a, SortKind::BOOL, 0u, 0u));
  TRY(auto si, arena_intern_sort(a, SortKind::INT, 0u, 0u));
  TRY(auto sr, arena_intern_sort(a, SortKind::REAL, 0u, 0u));
  a.sid_bool = sb;
  a.sid_int = si;
  a.sid_real = sr;
  TRY(auto tt, arena_mk_const0(a, NodeOp::BOOL_TRUE, sb));
  TRY(auto tf, arena_mk_const0(a, NodeOp::BOOL_FALSE, sb));
  a.tid_true = tt;
  a.tid_false = tf;
  return expected<void, FeErr>::ok();
}

expected<u32, FeErr> arena_mk_unary(TermArena &a, NodeOp op, u32 c0, u32 sort_id) {
  if (c0 >= a.n_nodes) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  return intern_inline_node(a, op, ArityCode::INLINE1, c0, 0u, sort_id);
}

expected<u32, FeErr> arena_mk_binary(TermArena &a, NodeOp op, u32 c0, u32 c1, u32 sort_id) {
  if (c0 >= a.n_nodes || c1 >= a.n_nodes) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  return intern_inline_node(a, op, ArityCode::INLINE2, c0, c1, sort_id);
}

expected<u32, FeErr> arena_mk_pooled(TermArena &a, NodeOp op,
                                     span<const u32> children, u32 sort_id) {
  if (sort_id >= a.n_sorts) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 cnt = static_cast<u32>(children.size());
  u32 i = 0u;
  while (i < cnt) {
    if (children[static_cast<u64>(i)] >= a.n_nodes) {
      return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
    }
    i = i + 1u;
  }
  u32 op_ar = pack_node_w2(op, ArityCode::POOLED);
  u64 h = hash_u32_slice(op_ar, sort_id, children.data(), cnt);
  u32 idx = static_cast<u32>(h) & a.hc_mask;
  while (true) {
    u32 slot = a.hc_slots[idx];
    if (slot == 0u) {
      break;
    }
    u32 tid = slot - 1u;
    if (a.nodes[tid].op_ar == op_ar && a.nodes[tid].sort_id == sort_id &&
        a.nodes[tid].a1 == cnt &&
        u32_slice_eq(a.pool + a.nodes[tid].a0, children.data(), cnt)) {
      return expected<u32, FeErr>::ok(tid);
    }
    idx = (idx + 1u) & a.hc_mask;
  }
  TRY_VOID(arena_ensure_pool(a, cnt));
  TRY_VOID(arena_ensure_node_slot(a));
  u32 poff = a.n_pool;
  i = 0u;
  while (i < cnt) {
    a.pool[poff + i] = children[static_cast<u64>(i)];
    i = i + 1u;
  }
  a.n_pool = poff + cnt;
  u32 tid = a.n_nodes;
  a.nodes[tid].a0 = poff;
  a.nodes[tid].a1 = cnt;
  a.nodes[tid].op_ar = op_ar;
  a.nodes[tid].sort_id = sort_id;
  a.n_nodes = tid + 1u;
  u32 ins = static_cast<u32>(h) & a.hc_mask;
  while (a.hc_slots[ins] != 0u) {
    ins = (ins + 1u) & a.hc_mask;
  }
  a.hc_slots[ins] = tid + 1u;
  return expected<u32, FeErr>::ok(tid);
}

expected<u32, FeErr> arena_mk_node(TermArena &a, NodeOp op,
                                   span<const u32> args, u32 sort_id) {
  u64 n = args.size();
  if (n == 0ULL) {
    return arena_mk_const0(a, op, sort_id);
  }
  if (n == 1ULL) {
    return arena_mk_unary(a, op, args[0ULL], sort_id);
  }
  if (n == 2ULL) {
    return arena_mk_binary(a, op, args[0ULL], args[1ULL], sort_id);
  }
  return arena_mk_pooled(a, op, args, sort_id);
}

expected<u32, FeErr> arena_mk_sym_ref(TermArena &a, u32 sym_id) {
  if (sym_id >= a.n_syms) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  return intern_inline_node(a, NodeOp::SYM_REF, ArityCode::SYM_REF,
                            sym_id, 0u, a.syms[sym_id].ret_sort);
}

expected<u32, FeErr> arena_mk_sym_app(TermArena &a, u32 sym_id, span<const u32> args) {
  if (sym_id >= a.n_syms) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 n_args = static_cast<u32>(args.size());
  if (n_args == 0u) {
    return arena_mk_sym_ref(a, sym_id);
  }
  u32 i = 0u;
  while (i < n_args) {
    if (args[static_cast<u64>(i)] >= a.n_nodes) {
      return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
    }
    i = i + 1u;
  }
  u32 sort_id = a.syms[sym_id].ret_sort;
  u32 op_ar = pack_node_w2(NodeOp::SYM_APP, ArityCode::SYM_APP);
  u32 cnt = n_args + 1u;
  u64 h = hash_sym_app_key(op_ar, sort_id, sym_id, args.data(), n_args);
  u32 idx = static_cast<u32>(h) & a.hc_mask;
  while (true) {
    u32 slot = a.hc_slots[idx];
    if (slot == 0u) {
      break;
    }
    u32 tid = slot - 1u;
    if (a.nodes[tid].op_ar == op_ar && a.nodes[tid].sort_id == sort_id &&
        a.nodes[tid].a1 == cnt && a.pool[a.nodes[tid].a0] == sym_id &&
        u32_slice_eq(a.pool + a.nodes[tid].a0 + 1u, args.data(), n_args)) {
      return expected<u32, FeErr>::ok(tid);
    }
    idx = (idx + 1u) & a.hc_mask;
  }
  TRY_VOID(arena_ensure_pool(a, cnt));
  TRY_VOID(arena_ensure_node_slot(a));
  u32 poff = a.n_pool;
  a.pool[poff] = sym_id;
  i = 0u;
  while (i < n_args) {
    a.pool[poff + 1u + i] = args[static_cast<u64>(i)];
    i = i + 1u;
  }
  a.n_pool = poff + cnt;
  u32 tid = a.n_nodes;
  a.nodes[tid].a0 = poff;
  a.nodes[tid].a1 = cnt;
  a.nodes[tid].op_ar = op_ar;
  a.nodes[tid].sort_id = sort_id;
  a.n_nodes = tid + 1u;
  u32 ins = static_cast<u32>(h) & a.hc_mask;
  while (a.hc_slots[ins] != 0u) {
    ins = (ins + 1u) & a.hc_mask;
  }
  a.hc_slots[ins] = tid + 1u;
  return expected<u32, FeErr>::ok(tid);
}

static expected<u32, FeErr> intern_lit_node(TermArena &a, NodeOp op, u32 sort_id,
                                            const u64 *limbs, u32 n_limbs) {
  if (sort_id >= a.n_sorts) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 op_ar = pack_node_w2(op, ArityCode::LITERAL);
  u64 h = hash_u64_slice(op_ar, sort_id, limbs, n_limbs);
  u32 idx = static_cast<u32>(h) & a.hc_mask;
  while (true) {
    u32 slot = a.hc_slots[idx];
    if (slot == 0u) {
      break;
    }
    u32 tid = slot - 1u;
    if (a.nodes[tid].op_ar == op_ar && a.nodes[tid].sort_id == sort_id &&
        a.nodes[tid].a1 == n_limbs &&
        u64_slice_eq(a.lits + a.nodes[tid].a0, limbs, n_limbs)) {
      return expected<u32, FeErr>::ok(tid);
    }
    idx = (idx + 1u) & a.hc_mask;
  }
  TRY_VOID(arena_ensure_lits(a, n_limbs));
  TRY_VOID(arena_ensure_node_slot(a));
  u32 loff = a.n_lits;
  u32 i = 0u;
  while (i < n_limbs) {
    a.lits[loff + i] = limbs[i];
    i = i + 1u;
  }
  a.n_lits = loff + n_limbs;
  u32 tid = a.n_nodes;
  a.nodes[tid].a0 = loff;
  a.nodes[tid].a1 = n_limbs;
  a.nodes[tid].op_ar = op_ar;
  a.nodes[tid].sort_id = sort_id;
  a.n_nodes = tid + 1u;
  u32 ins = static_cast<u32>(h) & a.hc_mask;
  while (a.hc_slots[ins] != 0u) {
    ins = (ins + 1u) & a.hc_mask;
  }
  a.hc_slots[ins] = tid + 1u;
  return expected<u32, FeErr>::ok(tid);
}

expected<u32, FeErr> arena_mk_int_lit(TermArena &a, bool is_neg, span<const u64> limbs) {
  u32 n = static_cast<u32>(limbs.size());
  while (n > 0u && limbs[static_cast<u64>(n - 1u)] == 0ULL) {
    n = n - 1u;
  }
  NodeOp op = (is_neg && n > 0u) ? NodeOp::INT_NEG : NodeOp::INT_POS;
  return intern_lit_node(a, op, a.sid_int, limbs.data(), n);
}

expected<u32, FeErr> arena_mk_int_u64(TermArena &a, u64 mag, bool is_neg) {
  if (mag == 0ULL) {
    return intern_lit_node(a, NodeOp::INT_POS, a.sid_int, nullptr, 0u);
  }
  TRY_VOID(arena_ensure_lits(a, 1u));
  u32 tmp_off = a.n_lits;
  a.lits[tmp_off] = mag;
  NodeOp op = is_neg ? NodeOp::INT_NEG : NodeOp::INT_POS;
  return intern_lit_node(a, op, a.sid_int, a.lits + tmp_off, 1u);
}

expected<u32, FeErr> arena_mk_real_lit(TermArena &a, bool is_neg, u64 num, u64 den) {
  if (den == 0ULL) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  if (num == 0ULL) {
    return intern_lit_node(a, NodeOp::REAL_LIT, a.sid_real, nullptr, 0u);
  }
  u64 g = gcd_u64(num, den);
  u64 p = num / g;
  u64 q = den / g;
  TRY_VOID(arena_ensure_lits(a, 3u));
  u32 tmp_off = a.n_lits;
  a.lits[tmp_off] = (is_neg ? 1ULL : 0ULL) | 2ULL;
  a.lits[tmp_off + 1u] = p;
  a.lits[tmp_off + 2u] = q;
  return intern_lit_node(a, NodeOp::REAL_LIT, a.sid_real, a.lits + tmp_off, 3u);
}

expected<u32, FeErr> arena_mk_bv_lit(TermArena &a, u32 width, span<const u64> limbs) {
  if (width == 0u || width >= CPC_MAX_BV_WIDTH) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 want = (width + 63u) / 64u;
  if (static_cast<u32>(limbs.size()) != want) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  TRY(auto bv_sid, arena_intern_sort(a, SortKind::BV, width, 0u));
  TRY_VOID(arena_ensure_lits(a, want));
  u32 tmp_off = a.n_lits;
  u32 i = 0u;
  while (i < want) {
    a.lits[tmp_off + i] = limbs[static_cast<u64>(i)];
    i = i + 1u;
  }
  u32 rem = width & 63u;
  if (rem != 0u) {
    u64 mask = (1ULL << static_cast<u64>(rem)) - 1ULL;
    a.lits[tmp_off + want - 1u] = a.lits[tmp_off + want - 1u] & mask;
  }
  return intern_lit_node(a, NodeOp::BV_LIT, bv_sid, a.lits + tmp_off, want);
}

expected<u32, FeErr> arena_mk_str_lit(TermArena &a, const u8 *bytes, u32 len) {
  TRY(auto ch_sid, arena_intern_sort(a, SortKind::CHAR, 0u, 0u));
  TRY(auto str_sid, arena_intern_sort(a, SortKind::SEQ, ch_sid, 0u));
  if (len == 0u) {
    return intern_lit_node(a, NodeOp::STR_LIT, str_sid, nullptr, 0u);
  }
  TRY_VOID(arena_ensure_lits(a, len));
  u32 tmp_off = a.n_lits;
  u32 i = 0u;
  while (i < len) {
    a.lits[tmp_off + i] = static_cast<u64>(bytes[i]);
    i = i + 1u;
  }
  return intern_lit_node(a, NodeOp::STR_LIT, str_sid, a.lits + tmp_off, len);
}

expected<u32, FeErr> arena_mk_not(TermArena &a, u32 t) {
  return arena_mk_unary(a, NodeOp::NOT, t, a.sid_bool);
}

expected<u32, FeErr> arena_mk_eq(TermArena &a, u32 lhs, u32 rhs) {
  return arena_mk_binary(a, NodeOp::EQ, lhs, rhs, a.sid_bool);
}

expected<u32, FeErr> arena_mk_ite(TermArena &a, u32 cond, u32 thn, u32 els) {
  if (cond >= a.n_nodes || thn >= a.n_nodes || els >= a.n_nodes) {
    return expected<u32, FeErr>::err(FeErr::TYPE_ERR);
  }
  u32 sid = a.nodes[thn].sort_id;
  TRY_VOID(arena_ensure_pool(a, 3u));
  u32 tmp_off = a.n_pool;
  a.pool[tmp_off] = cond;
  a.pool[tmp_off + 1u] = thn;
  a.pool[tmp_off + 2u] = els;
  span<const u32> sp(a.pool + tmp_off, 3ULL);
  return arena_mk_pooled(a, NodeOp::ITE, sp, sid);
}

expected<void, FeErr> arena_add_assert(TermArena &a, u32 tid) {
  if (tid >= a.n_nodes || a.nodes[tid].sort_id != a.sid_bool) {
    return expected<void, FeErr>::err(FeErr::TYPE_ERR);
  }
  if (a.n_asserts >= a.cap_asserts) {
    u32 nc = a.cap_asserts * 2u;
    u64 p = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.asserts),
                             static_cast<u64>(a.cap_asserts) * 4ULL,
                             static_cast<u64>(nc) * 4ULL);
    if (p == 0ULL) {
      return expected<void, FeErr>::err(FeErr::OOM);
    }
    a.asserts = reinterpret_cast<u32 *>(p);
    a.cap_asserts = nc;
  }
  a.asserts[a.n_asserts] = tid;
  a.n_asserts = a.n_asserts + 1u;
  return expected<void, FeErr>::ok();
}

expected<void, FeErr> arena_add_dt_word(TermArena &a, u32 w) {
  if (a.n_dt >= a.cap_dt) {
    u32 nc = a.cap_dt * 2u;
    u64 p = sd_pages_realloc(a.bump->heap, reinterpret_cast<u64>(a.dt_words),
                             static_cast<u64>(a.cap_dt) * 4ULL,
                             static_cast<u64>(nc) * 4ULL);
    if (p == 0ULL) {
      return expected<void, FeErr>::err(FeErr::OOM);
    }
    a.dt_words = reinterpret_cast<u32 *>(p);
    a.cap_dt = nc;
  }
  a.dt_words[a.n_dt] = w;
  a.n_dt = a.n_dt + 1u;
  return expected<void, FeErr>::ok();
}

expected<void, FeErr> arena_rebuild_indexes(TermArena &a) {
  u32 sc = 1024u;
  while (sc < a.n_sorts * 2u + 16u) {
    sc = sc * 2u;
  }
  TRY_VOID(arena_rehash_sorts(a, sc));
  u32 nc = 1024u;
  while (nc < a.n_nodes * 2u + 16u) {
    nc = nc * 2u;
  }
  TRY_VOID(arena_rehash_nodes(a, nc));
  return expected<void, FeErr>::ok();
}

void arena_mark_prob_end(TermArena &a) {
  a.prob_sorts_mark = a.n_sorts;
  a.prob_syms_mark = a.n_syms;
  a.prob_nodes_mark = a.n_nodes;
  a.prob_pool_mark = a.n_pool;
  a.prob_lits_mark = a.n_lits;
}

/* ========================= Iterative DAG Substitution ========================= */

expected<u32, FeErr> arena_subst_dag(TermArena &a, u32 root,
                                     const u32 *param_syms, const u32 *arg_tids, u32 n_params) {
  if (root >= a.n_nodes) { return expected<u32, FeErr>::err(FeErr::TYPE_ERR); }
  if (n_params == 0u) { return expected<u32, FeErr>::ok(root); }
  u32 n_orig = a.n_nodes;
  u64 memo_b = static_cast<u64>(n_orig) * 4ULL;
  u64 p_memo = sd_pages_alloc(a.bump->heap, memo_b);
  u32 stk_cap = (n_orig < 256u) ? 512u : (n_orig * 2u + 64u);
  u64 p_stk = sd_pages_alloc(a.bump->heap, static_cast<u64>(stk_cap) * 4ULL);
  u32 tmp_cap = 256u;
  u64 p_tmp = sd_pages_alloc(a.bump->heap, static_cast<u64>(tmp_cap) * 4ULL);
  if (p_memo == 0ULL || p_stk == 0ULL || p_tmp == 0ULL) {
    if (p_memo != 0ULL) { sd_pages_free(a.bump->heap, p_memo, memo_b); }
    if (p_stk != 0ULL) { sd_pages_free(a.bump->heap, p_stk, static_cast<u64>(stk_cap) * 4ULL); }
    if (p_tmp != 0ULL) { sd_pages_free(a.bump->heap, p_tmp, static_cast<u64>(tmp_cap) * 4ULL); }
    return expected<u32, FeErr>::err(FeErr::OOM);
  }
  u32 *memo = reinterpret_cast<u32 *>(p_memo);
  u32 *stk = reinterpret_cast<u32 *>(p_stk);
  u32 *tmp = reinterpret_cast<u32 *>(p_tmp);
  u32 i = 0u;
  while (i < n_orig) { memo[i] = CPC_NONE_ID; i = i + 1u; }
  u32 sp = 1u;
  stk[0] = (root << 1);
  FeErr err = FeErr::OK;

  while (sp > 0u && err == FeErr::OK) {
    sp = sp - 1u;
    u32 item = stk[sp];
    u32 tid = item >> 1;
    u32 phase = item & 1u;
    if (memo[tid] != CPC_NONE_ID) { continue; }
    u32 a0 = a.nodes[tid].a0;
    u32 a1 = a.nodes[tid].a1;
    u32 op_ar = a.nodes[tid].op_ar;
    u32 sid = a.nodes[tid].sort_id;
    ArityCode ar = static_cast<ArityCode>(op_ar >> 16);
    NodeOp op = static_cast<NodeOp>(op_ar & 0xFFFFu);
    if (phase == 0u) {
      if (ar == ArityCode::SYM_REF) {
        u32 res = tid;
        u32 k = 0u;
        while (k < n_params) {
          if (a0 == param_syms[k]) { res = arg_tids[k]; break; }
          k = k + 1u;
        }
        memo[tid] = res;
        continue;
      }
      if (ar == ArityCode::INLINE0 || ar == ArityCode::LITERAL) { memo[tid] = tid; continue; }
      u32 need = (ar == ArityCode::INLINE1) ? 2u :
                 ((ar == ArityCode::INLINE2) ? 3u : (1u + a1));
      if (sp + need > stk_cap) {
        u32 nc = next_pow2_cap(stk_cap, sp + need);
        u64 ns = sd_pages_realloc(a.bump->heap, p_stk, static_cast<u64>(stk_cap) * 4ULL,
                                  static_cast<u64>(nc) * 4ULL);
        if (ns == 0ULL) { err = FeErr::OOM; break; }
        p_stk = ns; stk = reinterpret_cast<u32 *>(p_stk); stk_cap = nc;
      }
      stk[sp] = (tid << 1) | 1u; sp = sp + 1u;
      if (ar == ArityCode::INLINE1) {
        if (memo[a0] == CPC_NONE_ID) { stk[sp] = (a0 << 1); sp = sp + 1u; }
      } else if (ar == ArityCode::INLINE2) {
        if (memo[a1] == CPC_NONE_ID) { stk[sp] = (a1 << 1); sp = sp + 1u; }
        if (memo[a0] == CPC_NONE_ID) { stk[sp] = (a0 << 1); sp = sp + 1u; }
      } else {
        u32 lo = (ar == ArityCode::SYM_APP) ? 1u : 0u;
        u32 j = a1;
        while (j > lo) {
          j = j - 1u;
          u32 c = a.pool[a0 + j];
          if (memo[c] == CPC_NONE_ID) { stk[sp] = (c << 1); sp = sp + 1u; }
        }
      }
    } else if (ar == ArityCode::INLINE1) {
      u32 c0 = memo[a0];
      if (c0 == a0) { memo[tid] = tid; }
      else {
        auto mr = arena_mk_unary(a, op, c0, sid);
        if (!mr.is_ok()) { err = mr.error_unchecked(); break; }
        memo[tid] = mr.value_unchecked();
      }
    } else if (ar == ArityCode::INLINE2) {
      u32 c0 = memo[a0]; u32 c1 = memo[a1];
      if (c0 == a0 && c1 == a1) { memo[tid] = tid; }
      else {
        auto mr = arena_mk_binary(a, op, c0, c1, sid);
        if (!mr.is_ok()) { err = mr.error_unchecked(); break; }
        memo[tid] = mr.value_unchecked();
      }
    } else if (ar == ArityCode::POOLED || ar == ArityCode::SYM_APP) {
      u32 lo = (ar == ArityCode::SYM_APP) ? 1u : 0u;
      u32 cnt = a1 - lo;
      if (cnt > tmp_cap) {
        u32 nc = next_pow2_cap(tmp_cap, cnt);
        u64 nt = sd_pages_realloc(a.bump->heap, p_tmp, static_cast<u64>(tmp_cap) * 4ULL,
                                  static_cast<u64>(nc) * 4ULL);
        if (nt == 0ULL) { err = FeErr::OOM; break; }
        p_tmp = nt; tmp = reinterpret_cast<u32 *>(p_tmp); tmp_cap = nc;
      }
      bool chg = false;
      u32 j = 0u;
      while (j < cnt) {
        u32 oc = a.pool[a0 + lo + j];
        u32 nc = memo[oc];
        if (nc != oc) { chg = true; }
        tmp[j] = nc; j = j + 1u;
      }
      if (!chg) { memo[tid] = tid; }
      else {
        span<const u32> cs(tmp, static_cast<u64>(cnt));
        auto mr = (ar == ArityCode::SYM_APP)
          ? arena_mk_sym_app(a, a.pool[a0], cs)
          : arena_mk_pooled(a, op, cs, sid);
        if (!mr.is_ok()) { err = mr.error_unchecked(); break; }
        memo[tid] = mr.value_unchecked();
      }
    } else {
      memo[tid] = tid;
    }
  }
  u32 out_tid = memo[root];
  sd_pages_free(a.bump->heap, p_memo, memo_b);
  sd_pages_free(a.bump->heap, p_stk, static_cast<u64>(stk_cap) * 4ULL);
  sd_pages_free(a.bump->heap, p_tmp, static_cast<u64>(tmp_cap) * 4ULL);
  if (err != FeErr::OK) { return expected<u32, FeErr>::err(err); }
  return expected<u32, FeErr>::ok(out_tid);
}

/* ========================= CPC1 PROB Serializer ========================= */

static inline u64 write_u32_sec(u8 *dst, u64 off, const u32 *src, u32 cnt) {
  u32 i = 0u;
  while (i < cnt) {
    write_u32_le(dst + off, src[i]);
    off = off + 4ULL;
    i = i + 1u;
  }
  if ((cnt & 1u) != 0u) {
    write_u32_le(dst + off, 0u);
    off = off + 4ULL;
  }
  return off;
}

expected<u64, FeErr> arena_serialize_prob(TermArena const &a, u8 *out_buf, u64 out_cap) {
  u32 ns  = (a.prob_sorts_mark != CPC_NONE_ID) ? a.prob_sorts_mark : a.n_sorts;
  u32 nsy = (a.prob_syms_mark != CPC_NONE_ID) ? a.prob_syms_mark : a.n_syms;
  u32 nn  = (a.prob_nodes_mark != CPC_NONE_ID) ? a.prob_nodes_mark : a.n_nodes;
  u32 np  = (a.prob_pool_mark != CPC_NONE_ID) ? a.prob_pool_mark : a.n_pool;
  u32 nl  = (a.prob_lits_mark != CPC_NONE_ID) ? a.prob_lits_mark : a.n_lits;
  u32 na  = a.n_asserts;
  u32 nlm = a.n_lemmas;
  u32 ndt = a.n_dt;

  u64 total = 64ULL
    + static_cast<u64>(ns) * 16ULL
    + static_cast<u64>(nsy) * 16ULL
    + static_cast<u64>(nn) * 16ULL
    + align8_u64(static_cast<u64>(np) * 4ULL)
    + static_cast<u64>(nl) * 8ULL
    + align8_u64(static_cast<u64>(na) * 4ULL)
    + align8_u64(static_cast<u64>(nlm) * 4ULL)
    + align8_u64(static_cast<u64>(ndt) * 4ULL);

  if (out_buf == nullptr || total > out_cap || total > 0xFFFFFFFFULL) {
    return expected<u64, FeErr>::err(FeErr::BUF_TOO_SMALL);
  }

  write_u32_le(out_buf + 0ULL,  CPC_PROB_MAGIC);
  write_u32_le(out_buf + 4ULL,  CPC_WIRE_VERSION);
  write_u32_le(out_buf + 8ULL,  ns);
  write_u32_le(out_buf + 12ULL, nsy);
  write_u32_le(out_buf + 16ULL, nn);
  write_u32_le(out_buf + 20ULL, np);
  write_u32_le(out_buf + 24ULL, nl);
  write_u32_le(out_buf + 28ULL, na);
  write_u32_le(out_buf + 32ULL, nlm);
  write_u32_le(out_buf + 36ULL, ndt);
  write_u32_le(out_buf + 40ULL, static_cast<u32>(total));
  write_u32_le(out_buf + 44ULL, 0u);
  write_u32_le(out_buf + 48ULL, 0u);
  write_u32_le(out_buf + 52ULL, 0u);
  write_u32_le(out_buf + 56ULL, 0u);
  write_u32_le(out_buf + 60ULL, 0u);

  u64 off = 64ULL;
  u32 i = 0u;
  while (i < ns) {
    write_u32_le(out_buf + off + 0ULL,  a.sorts[i].self);
    write_u32_le(out_buf + off + 4ULL,  a.sorts[i].kind);
    write_u32_le(out_buf + off + 8ULL,  a.sorts[i].a);
    write_u32_le(out_buf + off + 12ULL, a.sorts[i].b);
    off = off + 16ULL;
    i = i + 1u;
  }
  i = 0u;
  while (i < nsy) {
    write_u32_le(out_buf + off + 0ULL,  a.syms[i].self);
    write_u32_le(out_buf + off + 4ULL,  a.syms[i].kind_arity);
    write_u32_le(out_buf + off + 8ULL,  a.syms[i].ret_sort);
    write_u32_le(out_buf + off + 12ULL, a.syms[i].pool_off);
    off = off + 16ULL;
    i = i + 1u;
  }
  i = 0u;
  while (i < nn) {
    write_u32_le(out_buf + off + 0ULL,  a.nodes[i].a0);
    write_u32_le(out_buf + off + 4ULL,  a.nodes[i].a1);
    write_u32_le(out_buf + off + 8ULL,  a.nodes[i].op_ar);
    write_u32_le(out_buf + off + 12ULL, a.nodes[i].sort_id);
    off = off + 16ULL;
    i = i + 1u;
  }
  off = write_u32_sec(out_buf, off, a.pool, np);
  i = 0u;
  while (i < nl) {
    write_u64_le(out_buf + off, a.lits[i]);
    off = off + 8ULL;
    i = i + 1u;
  }
  off = write_u32_sec(out_buf, off, a.asserts, na);
  off = write_u32_sec(out_buf, off, a.lemmas, nlm);
  off = write_u32_sec(out_buf, off, a.dt_words, ndt);
  return expected<u64, FeErr>::ok(off);
}

} // namespace sundance
"

end

#guard sd_arena_fns.length > 0
#guard (sd_arena_fns.map Fn.name).eraseDups.length == sd_arena_fns.length

end LeanQbe.T.Examples.Sundance.Src.Arena
