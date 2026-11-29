// Shared Day-0 C++20 Safe-Buffers XorGauss engine & VIN1/VXG1 ABI contract.
// Compiled identically into:
//   (1) 0-WASI wasm32-unknown-unknown guest (xorgauss_wasm_guest.cpp), and
//   (2) native host clang++ -O2 baseline binary for early Go/No-Go benchmarks.
#pragma once

#include <stddef.h>
#include <stdint.h>

#include "wasm_span.hpp"

#ifdef __wasm__
#define VG_NOINLINE [[gnu::noinline]]
#define VG_INLINE [[gnu::always_inline]] inline
#else
#define VG_NOINLINE
#define VG_INLINE inline
#endif

namespace vg {

inline constexpr uint32_t kVinMagic = 0x314E4956u;  // 'VIN1' LE
inline constexpr uint32_t kVxgMagic = 0x31475856u;  // 'VXG1' LE
inline constexpr uint16_t kAbiVersion = 1u;
inline constexpr uint32_t kMinInOff = 16384u;       // Protects [0..16383] slots/stack/.data

inline constexpr uint8_t kBaseUnit = 1u;
inline constexpr uint8_t kBaseBinXor = 2u;
inline constexpr uint8_t kBaseClauseXor = 3u;

inline constexpr uint16_t kVxgFlagUnsat = 1u;
inline constexpr uint32_t kActivationMinXors = 16u;
inline constexpr uint32_t kMaxClauseLen = 16u;
inline constexpr uint32_t kMaxEmit34Clauses = 64u;
inline constexpr uint32_t kInvalidIdx = 0xFFFFFFFFu;

struct VinHdr {
  uint32_t magic;
  uint16_t ver;
  uint16_t flags;
  uint32_t n_vars;
  uint32_t n_clauses;
  uint32_t n_bins;
  uint32_t vals_off;
  uint32_t clauses_off;
  uint32_t bins_off;
};
static_assert(sizeof(VinHdr) == 32);

struct WitnessHdr {
  uint32_t magic;
  uint16_t ver;
  uint16_t flags;
  uint32_t n_base;
  uint32_t n_cev;
  uint32_t n_bev;
  uint32_t n_steps;
  uint32_t total_bytes;
  uint32_t reserved;
};
static_assert(sizeof(WitnessHdr) == 32);

struct BaseXorRec {
  uint8_t kind;
  uint8_t k;
  uint8_t rhs;
  uint8_t pad;
  uint32_t ev_off;
  uint32_t ev_cnt;
  Array<uint32_t, 5u> vars;
};
static_assert(sizeof(BaseXorRec) == 32);

struct ClauseEvRec {
  uint32_t cref;
  uint32_t base_idx;
  uint16_t mask_idx;
  uint16_t flags;
};
static_assert(sizeof(ClauseEvRec) == 12);

struct BinEvRec {
  uint32_t base_idx;
  uint16_t mask_idx;
  uint16_t flags;
  uint32_t lit0;
  uint32_t lit1;
};
static_assert(sizeof(BinEvRec) == 16);

struct DerivStepHdr {
  uint32_t row_id;
  uint16_t n_srcs;
  uint8_t out_k;
  uint8_t rhs;
  uint8_t emit_flag;
  Array<uint8_t, 3u> pad;
};
static_assert(sizeof(DerivStepHdr) == 12);

namespace detail {

constexpr uint32_t align_up(uint32_t x, uint32_t a) noexcept {
  return (x + (a - 1u)) & ~(a - 1u);
}

constexpr uint32_t next_pow2(uint32_t x) noexcept {
  uint32_t p = 1u;
  while (p < x && p < 0x40000000u) p <<= 1u;
  return p;
}

constexpr uint32_t expected_parity_mask(uint32_t k, uint8_t rhs) noexcept {
  const uint32_t r = static_cast<uint32_t>(rhs & 1u);
  if (k == 2u) return r ? 0x9u : 0x6u;
  if (k == 3u) return r ? 0x69u : 0x96u;
  if (k == 4u) return r ? 0x9669u : 0x6996u;
  if (k == 5u) return r ? 0x69969669u : 0x96696996u;
  return 0u;
}

inline uint32_t hash_vars(uint8_t k, const Array<uint32_t, 5u>& vars) noexcept {
  uint32_t h = 2166136261u ^ static_cast<uint32_t>(k);
  for (uint32_t i = 0u; i < k; ++i) {
    h ^= vars[i] + 0x9e3779b9u;
    h *= 16777619u;
  }
  return h ^ (h >> 16);
}

class BumpAlloc {
 public:
  BumpAlloc(MemView mem, uint32_t start, uint32_t end) noexcept
      : mem_(mem), cur_(align_up(start, 16u)), end_(end) {}

  template <typename T>
  VG_INLINE Span<T> alloc(uint32_t count) noexcept {
    if (count == 0u) return Span<T>{};
    const uint32_t al = static_cast<uint32_t>(alignof(T) < 4u ? 4u : alignof(T));
    const uint32_t off = align_up(cur_, al);
    const uint32_t elem_sz = static_cast<uint32_t>(sizeof(T));
    if (off < cur_ || off > end_ || count > (end_ - off) / elem_sz) {
      return Span<T>{};
    }
    cur_ = off + count * elem_sz;
    return mem_.mut_span<T>(off, count);
  }

  uint32_t save() const noexcept { return cur_; }
  void restore(uint32_t mark) noexcept { cur_ = mark; }

 private:
  MemView mem_;
  uint32_t cur_;
  uint32_t end_;
};

struct TupleSlot {
  Array<uint32_t, 5u> vars;
  uint32_t ev_mask;
  uint32_t base_idx;
  uint8_t k;
  uint8_t used;
  uint16_t pad;
};

struct OccRec {
  uint32_t cref;
  uint32_t slot_idx;
  uint16_t mask_idx;
  uint16_t pad;
};

struct BinSlot {
  uint32_t v0;
  uint32_t v1;
  uint8_t ev_mask;
  uint8_t used;
  uint16_t pad;
};

struct CoreCtx {
  MemView mem;
  uint32_t in_off;
  uint32_t out_off;
  uint32_t out_max;
  VinHdr hdr;
  Span<const int8_t> vals;
  Span<TupleSlot> tup_tab;
  Span<uint32_t> tup_used;
  Span<OccRec> occ_pool;
  Span<BinSlot> bin_tab;
  Span<const BaseXorRec> base_rows;
  Span<uint32_t> uf_par;
  Span<uint32_t> var_to_local;
  Span<uint32_t> comp_head;
  Span<uint32_t> row_next;
  Span<uint32_t> comp_rows;
  Span<uint32_t> comp_vars;
  uint32_t tup_cap;
  uint32_t tup_used_cnt;
  uint32_t bin_cap;
  uint32_t occ_cnt;
  uint32_t n_base_cls;
  uint32_t n_base_bin;
  uint32_t n_cev;
  uint32_t out_cursor;
  uint32_t step_idx;
  uint32_t emit34_cnt;
  bool unsat;
};

struct RrefMat {
  Span<uint64_t> mat_v;
  Span<uint64_t> mat_p;
  Span<uint8_t> row_rhs;
  uint32_t n_rows;
  uint32_t n_cols;
  uint32_t nw_v;
  uint32_t nw_p;
  uint32_t rank;
};

inline uint32_t write_empty_witness(MemView mem, uint32_t out_off) noexcept {
  auto hdrs = mem.mut_span<WitnessHdr>(out_off, 1u);
  if (hdrs.empty()) return 0u;
  hdrs[0] = WitnessHdr{kVxgMagic, kAbiVersion, 0u, 0u, 0u, 0u, 0u, 32u, 0u};
  return 32u;
}

VG_INLINE uint32_t uf_find(Span<uint32_t> parent, uint32_t x) noexcept {
  uint32_t r = x;
  while (parent[r] != r) r = parent[r];
  while (parent[x] != r) {
    const uint32_t nxt = parent[x];
    parent[x] = r;
    x = nxt;
  }
  return r;
}

VG_INLINE uint32_t lookup_tuple(const CoreCtx& ctx, uint8_t k,
                             const Array<uint32_t, 5u>& vars) noexcept {
  const uint32_t cap_mask = ctx.tup_cap - 1u;
  uint32_t idx = hash_vars(k, vars) & cap_mask;
  for (uint32_t probe = 0u; probe <= cap_mask; ++probe) {
    const TupleSlot& s = ctx.tup_tab[idx];
    if (!s.used) return kInvalidIdx;
    if (s.k == k) {
      bool eq = true;
      for (uint32_t i = 0u; i < k; ++i) {
        if (s.vars[i] != vars[i]) { eq = false; break; }
      }
      if (eq) return idx;
    }
    idx = (idx + 1u) & cap_mask;
  }
  return kInvalidIdx;
}

struct NormClauseOut {
  Array<uint32_t, 5u> vars;
  uint16_t mask;
  uint8_t k;
};

VG_INLINE bool normalize_clause(Span<const uint32_t> lits,
                             Span<const int8_t> vals,
                             NormClauseOut& out) noexcept {
  Array<uint32_t, 5u> tmp = {{0u, 0u, 0u, 0u, 0u}};
  uint32_t cnt = 0u;
  const uint32_t sz = lits.size();
  for (uint32_t i = 0u; i < sz; ++i) {
    const uint32_t lit = lits[i];
    if (lit >= vals.size()) return false;
    const int8_t v = vals[lit];
    if (v > 0) return false;
    if (v < 0) continue;
    if (cnt >= 5u) return false;
    tmp[cnt++] = lit;
  }
  if (cnt < 2u) return false;
  for (uint32_t i = 1u; i < cnt; ++i) {
    const uint32_t key = tmp[i];
    uint32_t j = i;
    while (j > 0u && (tmp[j - 1u] >> 1) > (key >> 1)) {
      tmp[j] = tmp[j - 1u];
      --j;
    }
    tmp[j] = key;
  }
  uint32_t w = 0u;
  for (uint32_t i = 0u; i < cnt; ++i) {
    if (w > 0u && (tmp[i] >> 1) == (tmp[w - 1u] >> 1)) {
      if (tmp[i] != tmp[w - 1u]) return false;
      continue;
    }
    tmp[w++] = tmp[i];
  }
  if (w < 2u || w > 5u) return false;
  uint16_t mask = 0u;
  for (uint32_t i = 0u; i < w; ++i) {
    out.vars[i] = tmp[i] >> 1;
    mask |= static_cast<uint16_t>((tmp[i] & 1u) << i);
  }
  for (uint32_t i = w; i < 5u; ++i) out.vars[i] = 0u;
  out.k = static_cast<uint8_t>(w);
  out.mask = mask;
  return true;
}

VG_NOINLINE inline bool collect_clauses_phase(CoreCtx& ctx) noexcept {
  auto cwords = ctx.mem.span<uint32_t>(
      ctx.hdr.clauses_off, (ctx.hdr.bins_off - ctx.hdr.clauses_off) >> 2);
  const Span<const int8_t> vals = ctx.vals;
  const Span<TupleSlot> tup_tab = ctx.tup_tab;
  const Span<uint32_t> tup_used = ctx.tup_used;
  const Span<OccRec> occ_pool = ctx.occ_pool;
  const uint32_t cap_mask = ctx.tup_cap - 1u;
  const uint32_t n_clauses = ctx.hdr.n_clauses;
  uint32_t occ_cnt = ctx.occ_cnt;
  uint32_t tup_used_cnt = 0u;
  for (uint32_t i = 0u; i < tup_tab.size(); ++i) tup_tab[i].used = 0u;
  uint32_t cpos = 0u;
  uint32_t prev_cref = 0u;
  bool has_prev = false;
  NormClauseOut norm{};
  for (uint32_t ci = 0u; ci < n_clauses; ++ci) {
    if (cpos + 2u > cwords.size()) return false;
    const uint32_t cref = cwords[cpos];
    const uint32_t sz = cwords[cpos + 1u];
    cpos += 2u;
    if (sz > cwords.size() - cpos) return false;
    if (has_prev && cref <= prev_cref) return false;
    prev_cref = cref;
    has_prev = true;
    auto clits = cwords.subspan(cpos, sz);
    cpos += sz;
    if (sz < 2u || sz > kMaxClauseLen) continue;
    if (!normalize_clause(clits, vals, norm)) continue;
    uint32_t idx = hash_vars(norm.k, norm.vars) & cap_mask;
    uint32_t sidx = kInvalidIdx;
    for (uint32_t probe = 0u; probe <= cap_mask; ++probe) {
      TupleSlot& s = tup_tab[idx];
      if (!s.used) {
        s.used = 1u;
        s.k = norm.k;
        s.ev_mask = 0u;
        s.base_idx = kInvalidIdx;
        for (uint32_t i = 0u; i < 5u; ++i) {
          s.vars[i] = (i < norm.k) ? norm.vars[i] : 0u;
        }
        tup_used[tup_used_cnt++] = idx;
        sidx = idx;
        break;
      }
      if (s.k == norm.k) {
        bool eq = true;
        for (uint32_t i = 0u; i < norm.k; ++i) {
          if (s.vars[i] != norm.vars[i]) { eq = false; break; }
        }
        if (eq) { sidx = idx; break; }
      }
      idx = (idx + 1u) & cap_mask;
    }
    if (sidx == kInvalidIdx) continue;
    TupleSlot& ts = tup_tab[sidx];
    const uint32_t mbit = 1u << norm.mask;
    if ((ts.ev_mask & mbit) != 0u) continue;
    ts.ev_mask |= mbit;
    occ_pool[occ_cnt++] = OccRec{cref, sidx, norm.mask, 0u};
  }
  ctx.occ_cnt = occ_cnt;
  ctx.tup_used_cnt = tup_used_cnt;
  return true;
}

VG_NOINLINE inline bool collect_bins_phase(CoreCtx& ctx) noexcept {
  auto bin_lits = ctx.mem.span<uint32_t>(ctx.hdr.bins_off, ctx.hdr.n_bins * 2u);
  if (ctx.hdr.n_bins > 0u && bin_lits.empty()) return false;
  for (uint32_t i = 0u; i < ctx.bin_tab.size(); ++i) ctx.bin_tab[i].used = 0u;
  const uint32_t mask = ctx.bin_cap - 1u;
  for (uint32_t bi = 0u; bi < ctx.hdr.n_bins; ++bi) {
    const uint32_t l0 = bin_lits[2u * bi];
    const uint32_t l1 = bin_lits[2u * bi + 1u];
    if (l0 >= ctx.vals.size() || l1 >= ctx.vals.size()) continue;
    if (ctx.vals[l0] != 0 || ctx.vals[l1] != 0) continue;
    const uint32_t v0 = l0 >> 1;
    const uint32_t v1 = l1 >> 1;
    if (v0 >= v1) continue;
    const Array<uint32_t, 5u> vars = {{v0, v1, 0u, 0u, 0u}};
    uint32_t idx = hash_vars(2u, vars) & mask;
    uint32_t sidx = kInvalidIdx;
    for (uint32_t probe = 0u; probe <= mask; ++probe) {
      BinSlot& s = ctx.bin_tab[idx];
      if (!s.used) {
        s.used = 1u;
        s.v0 = v0;
        s.v1 = v1;
        s.ev_mask = 0u;
        sidx = idx;
        break;
      }
      if (s.v0 == v0 && s.v1 == v1) { sidx = idx; break; }
      idx = (idx + 1u) & mask;
    }
    if (sidx == kInvalidIdx) continue;
    const uint16_t midx = static_cast<uint16_t>((l0 & 1u) | ((l1 & 1u) << 1));
    ctx.bin_tab[sidx].ev_mask |= static_cast<uint8_t>(1u << midx);
  }
  return true;
}

VG_NOINLINE inline bool emit_base_phase(CoreCtx& ctx) noexcept {
  const Span<TupleSlot> tup_tab = ctx.tup_tab;
  const Span<const uint32_t> tup_used = ctx.tup_used.as_const();
  const uint32_t tup_used_cnt = ctx.tup_used_cnt;
  for (uint32_t u = 0u; u < tup_used_cnt; ++u) {
    TupleSlot& ts = tup_tab[tup_used[u]];
    if (ts.ev_mask == expected_parity_mask(ts.k, 0u) ||
        ts.ev_mask == expected_parity_mask(ts.k, 1u)) {
      ts.base_idx = ctx.n_base_cls++;
      ctx.n_cev += (1u << (ts.k - 1u));
    }
  }
  const Span<BinSlot> bin_tab = ctx.bin_tab;
  for (uint32_t i = 0u; i < ctx.bin_cap; ++i) {
    BinSlot& bs = bin_tab[i];
    if (!bs.used) continue;
    if (bs.ev_mask != 0x9u && bs.ev_mask != 0x6u) continue;
    const Array<uint32_t, 5u> vs2 = {{bs.v0, bs.v1, 0u, 0u, 0u}};
    const uint32_t dup =
        ctx.hdr.n_clauses > 0u ? lookup_tuple(ctx, 2u, vs2) : kInvalidIdx;
    if (dup != kInvalidIdx && tup_tab[dup].base_idx != kInvalidIdx) {
      bs.used = 2u;
      continue;
    }
    ++ctx.n_base_bin;
  }
  const uint32_t n_base = ctx.n_base_cls + ctx.n_base_bin;
  if (n_base < kActivationMinXors) return false;
  const uint32_t n_bev = ctx.n_base_bin * 2u;
  const uint32_t base_off = ctx.out_off + 32u;
  const uint32_t cev_off = base_off + n_base * 32u;
  const uint32_t bev_off = cev_off + ctx.n_cev * 12u;
  const uint32_t steps_off = bev_off + n_bev * 16u;
  if (steps_off > ctx.out_off + ctx.out_max) return false;

  auto out_base = ctx.mem.mut_span<BaseXorRec>(base_off, n_base);
  auto out_cev = ctx.mem.mut_span<ClauseEvRec>(cev_off, ctx.n_cev);
  auto out_bev = ctx.mem.mut_span<BinEvRec>(bev_off, n_bev);

  for (uint32_t u = 0u; u < tup_used_cnt; ++u) {
    const TupleSlot& ts = tup_tab[tup_used[u]];
    if (ts.base_idx == kInvalidIdx) continue;
    const uint8_t rhs =
        (ts.ev_mask == expected_parity_mask(ts.k, 1u)) ? 1u : 0u;
    out_base[ts.base_idx] = BaseXorRec{kBaseClauseXor, ts.k, rhs, 0u, 0u,
                                       1u << (ts.k - 1u), ts.vars};
  }
  const Span<const OccRec> occ_pool = ctx.occ_pool.as_const();
  uint32_t cev_pos = 0u;
  for (uint32_t i = 0u; i < ctx.occ_cnt; ++i) {
    const OccRec& occ = occ_pool[i];
    const uint32_t bidx = tup_tab[occ.slot_idx].base_idx;
    if (bidx == kInvalidIdx) continue;
    out_cev[cev_pos++] = ClauseEvRec{occ.cref, bidx, occ.mask_idx, 0u};
  }
  uint32_t bidx_cur = ctx.n_base_cls;
  uint32_t bev_pos = 0u;
  for (uint32_t i = 0u; i < ctx.bin_cap; ++i) {
    const BinSlot& bs = ctx.bin_tab[i];
    if (bs.used != 1u || (bs.ev_mask != 0x9u && bs.ev_mask != 0x6u)) continue;
    const uint8_t rhs = (bs.ev_mask == 0x9u) ? 1u : 0u;
    out_base[bidx_cur] = BaseXorRec{kBaseBinXor, 2u, rhs, 0u, bev_pos, 2u,
                                    {{bs.v0, bs.v1, 0u, 0u, 0u}}};
    out_bev[bev_pos++] =
        BinEvRec{bidx_cur, static_cast<uint16_t>(rhs ? 0u : 2u), 0u,
                 bs.v0 << 1, (bs.v1 << 1) | (rhs ? 0u : 1u)};
    out_bev[bev_pos++] =
        BinEvRec{bidx_cur, static_cast<uint16_t>(rhs ? 3u : 1u), 0u,
                 (bs.v0 << 1) | 1u, (bs.v1 << 1) | (rhs ? 1u : 0u)};
    ++bidx_cur;
  }
  ctx.base_rows = out_base.as_const();
  ctx.out_cursor = steps_off;
  return true;
}

VG_NOINLINE inline void rref_eliminate(RrefMat& m) noexcept {
  const Span<uint64_t> mat_v = m.mat_v;
  const Span<uint64_t> mat_p = m.mat_p;
  const Span<uint8_t> row_rhs = m.row_rhs;
  const uint32_t n_rows = m.n_rows;
  const uint32_t n_cols = m.n_cols;
  const uint32_t nw_v = m.nw_v;
  const uint32_t nw_p = m.nw_p;
  if (nw_v == 1u && nw_p == 1u) {
    uint32_t rank = 0u;
    for (uint32_t col = 0u; col < n_cols && rank < n_rows; ++col) {
      const uint64_t cb = 1ULL << (col & 63u);
      uint32_t piv = rank;
      while (piv < n_rows && (mat_v[piv] & cb) == 0ULL) ++piv;
      if (piv == n_rows) continue;
      if (piv != rank) {
        const uint64_t tv = mat_v[rank]; mat_v[rank] = mat_v[piv]; mat_v[piv] = tv;
        const uint64_t tp = mat_p[rank]; mat_p[rank] = mat_p[piv]; mat_p[piv] = tp;
        const uint8_t tr = row_rhs[rank]; row_rhs[rank] = row_rhs[piv]; row_rhs[piv] = tr;
      }
      const uint64_t pv = mat_v[rank];
      const uint64_t pp = mat_p[rank];
      const uint8_t pr = row_rhs[rank];
      for (uint32_t r = 0u; r < n_rows; ++r) {
        if (r != rank && (mat_v[r] & cb) != 0ULL) {
          mat_v[r] ^= pv;
          mat_p[r] ^= pp;
          row_rhs[r] ^= pr;
        }
      }
      ++rank;
    }
    m.rank = rank;
    return;
  }
  uint32_t rank = 0u;
  for (uint32_t col = 0u; col < n_cols && rank < n_rows; ++col) {
    const uint32_t cw = col >> 6;
    const uint64_t cb = 1ULL << (col & 63u);
    uint32_t piv = rank;
    while (piv < n_rows && (mat_v[piv * nw_v + cw] & cb) == 0ULL) ++piv;
    if (piv == n_rows) continue;
    if (piv != rank) {
      const uint32_t va = rank * nw_v;
      const uint32_t vb = piv * nw_v;
      for (uint32_t w = 0u; w < nw_v; ++w) {
        const uint64_t t = mat_v[va + w];
        mat_v[va + w] = mat_v[vb + w];
        mat_v[vb + w] = t;
      }
      const uint32_t pa = rank * nw_p;
      const uint32_t pb = piv * nw_p;
      for (uint32_t w = 0u; w < nw_p; ++w) {
        const uint64_t t = mat_p[pa + w];
        mat_p[pa + w] = mat_p[pb + w];
        mat_p[pb + w] = t;
      }
      const uint8_t tr = row_rhs[rank];
      row_rhs[rank] = row_rhs[piv];
      row_rhs[piv] = tr;
    }
    const uint32_t vs = rank * nw_v;
    const uint32_t ps = rank * nw_p;
    for (uint32_t r = 0u; r < n_rows; ++r) {
      if (r != rank && (mat_v[r * nw_v + cw] & cb) != 0ULL) {
        const uint32_t vd = r * nw_v;
        uint32_t w = cw;
        for (; w + 3u < nw_v; w += 4u) {
          mat_v[vd + w] ^= mat_v[vs + w];
          mat_v[vd + w + 1u] ^= mat_v[vs + w + 1u];
          mat_v[vd + w + 2u] ^= mat_v[vs + w + 2u];
          mat_v[vd + w + 3u] ^= mat_v[vs + w + 3u];
        }
        for (; w < nw_v; ++w) mat_v[vd + w] ^= mat_v[vs + w];
        const uint32_t pd = r * nw_p;
        uint32_t pw = 0u;
        for (; pw + 3u < nw_p; pw += 4u) {
          mat_p[pd + pw] ^= mat_p[ps + pw];
          mat_p[pd + pw + 1u] ^= mat_p[ps + pw + 1u];
          mat_p[pd + pw + 2u] ^= mat_p[ps + pw + 2u];
          mat_p[pd + pw + 3u] ^= mat_p[ps + pw + 3u];
        }
        for (; pw < nw_p; ++pw) mat_p[pd + pw] ^= mat_p[ps + pw];
        row_rhs[r] ^= row_rhs[rank];
      }
    }
    ++rank;
  }
  m.rank = rank;
}

struct StepEmitArgs {
  uint32_t row_idx;
  uint8_t out_k;
  uint8_t rhs;
  Array<uint32_t, 4u> ov;
};

VG_INLINE bool append_deriv_step(CoreCtx& ctx, const RrefMat& m,
                              const StepEmitArgs& args) noexcept {
  auto rp = m.mat_p.subspan(args.row_idx * m.nw_p, m.nw_p).as_const();
  uint32_t n_srcs = 0u;
  for (uint32_t w = 0u; w < rp.size(); ++w) {
    n_srcs += static_cast<uint32_t>(__builtin_popcountll(rp[w]));
  }
  if (n_srcs == 0u || n_srcs > 65535u) return false;
  const uint32_t step_bytes = 12u + 4u * (n_srcs + args.out_k);
  const uint32_t out_end = ctx.out_off + ctx.out_max;
  if (ctx.out_cursor > out_end || step_bytes > out_end - ctx.out_cursor) return false;
  auto sh = ctx.mem.mut_span<DerivStepHdr>(ctx.out_cursor, 1u);
  auto payload =
      ctx.mem.mut_span<uint32_t>(ctx.out_cursor + 12u, n_srcs + args.out_k);
  if (sh.empty() || payload.empty()) return false;
  const uint8_t emit_flag = (args.out_k > 0u) ? 1u : 0u;
  sh[0] = DerivStepHdr{ctx.base_rows.size() + ctx.step_idx,
                       static_cast<uint16_t>(n_srcs), args.out_k, args.rhs,
                       emit_flag, {{0u, 0u, 0u}}};
  uint32_t pos = 0u;
  for (uint32_t w = 0u; w < rp.size(); ++w) {
    uint64_t bits = rp[w];
    while (bits != 0ULL) {
      const uint32_t b = static_cast<uint32_t>(__builtin_ctzll(bits));
      payload[pos++] = ctx.comp_rows[(w << 6) + b];
      bits &= (bits - 1ULL);
    }
  }
  for (uint32_t i = 0u; i < args.out_k; ++i) payload[pos++] = args.ov[i];
  ctx.out_cursor += step_bytes;
  ++ctx.step_idx;
  return true;
}

VG_INLINE void extract_comp_steps(CoreCtx& ctx, const RrefMat& m) noexcept {
  for (uint32_t r = m.rank; r < m.n_rows; ++r) {
    if (m.row_rhs[r] == 1u) {
      StepEmitArgs sa{r, 0u, 1u, {{0u, 0u, 0u, 0u}}};
      if (append_deriv_step(ctx, m, sa)) ctx.unsat = true;
      return;
    }
  }
  for (uint32_t r = 0u; r < m.rank; ++r) {
    uint32_t pop_v = 0u;
    for (uint32_t w = 0u; w < m.nw_v; ++w) {
      pop_v += static_cast<uint32_t>(__builtin_popcountll(m.mat_v[r * m.nw_v + w]));
      if (pop_v > 4u) break;
    }
    if (pop_v == 0u || pop_v > 4u) continue;
    if (pop_v >= 3u && ctx.emit34_cnt >= kMaxEmit34Clauses) continue;
    uint32_t pop_p = 0u;
    for (uint32_t w = 0u; w < m.nw_p; ++w) {
      pop_p += static_cast<uint32_t>(__builtin_popcountll(m.mat_p[r * m.nw_p + w]));
      if (pop_p > 1u) break;
    }
    if (pop_p == 1u && pop_v >= 3u) continue;
    StepEmitArgs sa{r, 0u, m.row_rhs[r], {{0u, 0u, 0u, 0u}}};
    uint32_t k_pos = 0u;
    for (uint32_t w = 0u; w < m.nw_v; ++w) {
      uint64_t bits = m.mat_v[r * m.nw_v + w];
      while (bits != 0ULL) {
        const uint32_t b = static_cast<uint32_t>(__builtin_ctzll(bits));
        sa.ov[k_pos++] = ctx.comp_vars[(w << 6) + b];
        bits &= (bits - 1ULL);
      }
    }
    sa.out_k = static_cast<uint8_t>(k_pos);
    if (!append_deriv_step(ctx, m, sa)) break;
    if (k_pos >= 3u) ++ctx.emit34_cnt;
  }
}

VG_INLINE void pack_comp_matrix(const CoreCtx& ctx, RrefMat& m) noexcept {
  for (uint32_t i = 0u; i < m.n_rows * m.nw_v; ++i) m.mat_v[i] = 0ULL;
  for (uint32_t i = 0u; i < m.n_rows * m.nw_p; ++i) m.mat_p[i] = 0ULL;
  for (uint32_t r = 0u; r < m.n_rows; ++r) {
    const BaseXorRec& br = ctx.base_rows[ctx.comp_rows[r]];
    m.row_rhs[r] = br.rhs;
    m.mat_p[r * m.nw_p + (r >> 6)] |= (1ULL << (r & 63u));
    for (uint32_t t = 0u; t < br.k; ++t) {
      const uint32_t lc = ctx.var_to_local[br.vars[t]];
      m.mat_v[r * m.nw_v + (lc >> 6)] |= (1ULL << (lc & 63u));
    }
  }
}

VG_NOINLINE inline void solve_component(CoreCtx& ctx, BumpAlloc& alloc,
                                        uint32_t n_rows,
                                        uint32_t n_cols) noexcept {
  if (n_rows == 0u || n_cols == 0u) return;
  const uint32_t nw_v = (n_cols + 63u) >> 6;
  const uint32_t nw_p = (n_rows + 63u) >> 6;
  const uint32_t mark = alloc.save();
  RrefMat m{alloc.alloc<uint64_t>(n_rows * nw_v),
            alloc.alloc<uint64_t>(n_rows * nw_p),
            alloc.alloc<uint8_t>(n_rows),
            n_rows, n_cols, nw_v, nw_p, 0u};
  if (m.mat_v.empty() || m.mat_p.empty() || m.row_rhs.empty()) {
    alloc.restore(mark);
    return;
  }
  pack_comp_matrix(ctx, m);
  rref_eliminate(m);
  extract_comp_steps(ctx, m);
  alloc.restore(mark);
}

VG_INLINE void sort_comp_vars(CoreCtx& ctx, uint32_t cv_cnt) noexcept {
  const Span<uint32_t> comp_vars = ctx.comp_vars;
  const Span<uint32_t> var_to_local = ctx.var_to_local;
  for (uint32_t gap = cv_cnt >> 1; gap > 0u; gap >>= 1) {
    for (uint32_t i = gap; i < cv_cnt; ++i) {
      const uint32_t key = comp_vars[i];
      uint32_t j = i;
      while (j >= gap && comp_vars[j - gap] > key) {
        comp_vars[j] = comp_vars[j - gap];
        j -= gap;
      }
      comp_vars[j] = key;
    }
  }
  for (uint32_t i = 0u; i < cv_cnt; ++i) {
    var_to_local[comp_vars[i]] = i;
  }
}

VG_NOINLINE uint64_t gather_component(CoreCtx& ctx, uint32_t root) noexcept {
  uint32_t cr_cnt = 0u;
  uint32_t cv_cnt = 0u;
  for (uint32_t cur = ctx.comp_head[root]; cur != kInvalidIdx;
       cur = ctx.row_next[cur]) {
    ctx.comp_rows[cr_cnt++] = cur;
    const BaseXorRec& br = ctx.base_rows[cur];
    for (uint32_t t = 0u; t < br.k; ++t) {
      const uint32_t bv = br.vars[t];
      if (ctx.var_to_local[bv] == kInvalidIdx) {
        ctx.var_to_local[bv] = 1u;
        ctx.comp_vars[cv_cnt++] = bv;
      }
    }
  }
  for (uint32_t lo = 0u, hi = cr_cnt; lo + 1u < hi; ++lo) {
    --hi;
    const uint32_t t = ctx.comp_rows[lo];
    ctx.comp_rows[lo] = ctx.comp_rows[hi];
    ctx.comp_rows[hi] = t;
  }
  sort_comp_vars(ctx, cv_cnt);
  return (static_cast<uint64_t>(cr_cnt) << 32) | static_cast<uint64_t>(cv_cnt);
}

VG_NOINLINE bool build_uf_components(CoreCtx& ctx, BumpAlloc& alloc) noexcept {
  const uint32_t n_base = ctx.base_rows.size();
  ctx.uf_par = alloc.alloc<uint32_t>(ctx.hdr.n_vars);
  ctx.var_to_local = alloc.alloc<uint32_t>(ctx.hdr.n_vars);
  ctx.comp_head = alloc.alloc<uint32_t>(ctx.hdr.n_vars);
  ctx.row_next = alloc.alloc<uint32_t>(n_base);
  ctx.comp_rows = alloc.alloc<uint32_t>(n_base);
  ctx.comp_vars = alloc.alloc<uint32_t>(ctx.hdr.n_vars);
  if (ctx.uf_par.empty() || ctx.var_to_local.empty() || ctx.comp_head.empty() ||
      ctx.row_next.empty() || ctx.comp_rows.empty() || ctx.comp_vars.empty()) {
    return false;
  }
  for (uint32_t v = 0u; v < ctx.hdr.n_vars; ++v) {
    ctx.uf_par[v] = v;
    ctx.var_to_local[v] = kInvalidIdx;
    ctx.comp_head[v] = kInvalidIdx;
  }
  for (uint32_t b = 0u; b < n_base; ++b) {
    const BaseXorRec& br = ctx.base_rows[b];
    for (uint32_t t = 1u; t < br.k; ++t) {
      const uint32_t ra = uf_find(ctx.uf_par, br.vars[0]);
      const uint32_t rb = uf_find(ctx.uf_par, br.vars[t]);
      if (ra != rb) ctx.uf_par[rb] = ra;
    }
  }
  for (uint32_t b = 0u; b < n_base; ++b) {
    const uint32_t r = uf_find(ctx.uf_par, ctx.base_rows[b].vars[0]);
    ctx.row_next[b] = ctx.comp_head[r];
    ctx.comp_head[r] = b;
  }
  return true;
}

VG_NOINLINE inline void run_components_phase(CoreCtx& ctx,
                                             BumpAlloc& alloc) noexcept {
  if (!build_uf_components(ctx, alloc)) return;
  for (uint32_t v = 0u; v < ctx.hdr.n_vars && !ctx.unsat; ++v) {
    if (ctx.comp_head[v] == kInvalidIdx) continue;
    const uint64_t counts = gather_component(ctx, v);
    const uint32_t cr_cnt = static_cast<uint32_t>(counts >> 32);
    const uint32_t cv_cnt = static_cast<uint32_t>(counts & 0xFFFFFFFFu);
    solve_component(ctx, alloc, cr_cnt, cv_cnt);
    for (uint32_t i = 0u; i < cv_cnt; ++i) {
      ctx.var_to_local[ctx.comp_vars[i]] = kInvalidIdx;
    }
  }
}

}  // namespace detail

inline uint32_t xorgauss_solve_core(MemView mem, uint32_t in_off,
                                    uint32_t out_off,
                                    uint32_t out_max) noexcept {
  using namespace detail;
  const uint32_t mem_bytes = mem.bytes();
  if (in_off < kMinInOff || (in_off & 7u) != 0u) return 0u;
  if (out_off < in_off || (out_off & 7u) != 0u) return 0u;
  if (out_off > mem_bytes || out_max > mem_bytes - out_off) return 0u;
  if (out_max < static_cast<uint32_t>(sizeof(WitnessHdr))) return 0u;
  if (out_off - in_off < 32u) return write_empty_witness(mem, out_off);
  auto inh = mem.span<VinHdr>(in_off, 1u);
  if (inh.empty()) return write_empty_witness(mem, out_off);
  const VinHdr hdr = inh[0];
  if (hdr.magic != kVinMagic || hdr.ver != kAbiVersion ||
      hdr.n_vars == 0u || hdr.n_vars > 2000000u ||
      hdr.vals_off < in_off + 32u || hdr.vals_off > out_off ||
      hdr.clauses_off > out_off || hdr.bins_off > out_off ||
      hdr.clauses_off < hdr.vals_off + hdr.n_vars * 2u ||
      hdr.bins_off < hdr.clauses_off || hdr.n_clauses + hdr.n_bins < 4u) {
    return write_empty_witness(mem, out_off);
  }
  auto vals = mem.span<int8_t>(hdr.vals_off, hdr.n_vars * 2u);
  if (vals.empty()) return write_empty_witness(mem, out_off);

  BumpAlloc alloc(mem, out_off + out_max, mem_bytes);
  const uint32_t tup_cap = next_pow2(hdr.n_clauses < 32u ? 64u : hdr.n_clauses * 2u);
  const uint32_t bin_cap = next_pow2(hdr.n_bins < 16u ? 32u : hdr.n_bins * 2u);
  CoreCtx ctx{};
  ctx.mem = mem;
  ctx.in_off = in_off;
  ctx.out_off = out_off;
  ctx.out_max = out_max;
  ctx.hdr = hdr;
  ctx.vals = vals;
  ctx.tup_cap = tup_cap;
  ctx.bin_cap = bin_cap;
  ctx.tup_tab = alloc.alloc<TupleSlot>(tup_cap);
  ctx.tup_used = alloc.alloc<uint32_t>(hdr.n_clauses);
  ctx.occ_pool = alloc.alloc<OccRec>(hdr.n_clauses);
  ctx.bin_tab = alloc.alloc<BinSlot>(bin_cap);
  if ((hdr.n_clauses > 0u &&
       (ctx.tup_tab.empty() || ctx.tup_used.empty() || ctx.occ_pool.empty())) ||
      (hdr.n_bins > 0u && ctx.bin_tab.empty())) {
    return write_empty_witness(mem, out_off);
  }
  if (!collect_clauses_phase(ctx) || !collect_bins_phase(ctx) ||
      !emit_base_phase(ctx)) {
    return write_empty_witness(mem, out_off);
  }
  run_components_phase(ctx, alloc);
  const uint32_t total = ctx.out_cursor - out_off;
  auto w_hdr = mem.mut_span<WitnessHdr>(out_off, 1u);
  w_hdr[0] = WitnessHdr{kVxgMagic, kAbiVersion,
                        static_cast<uint16_t>(ctx.unsat ? kVxgFlagUnsat : 0u),
                        ctx.n_base_cls + ctx.n_base_bin, ctx.n_cev,
                        ctx.n_base_bin * 2u, ctx.step_idx, total, 0u};
  return total;
}

}  // namespace vg
