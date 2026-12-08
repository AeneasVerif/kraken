// Freestanding, 100% iterative/acyclic C++20 IC3/PDR inductive-invariant synthesizer
// for binary AIGER 1.9 sequential circuits. Compiles cleanly to pure 5-section core
// wasm32-unknown-unknown (`[1, 3, 5, 7, 10]`: 0 imports, 0 globals, 0 tables, 0 data,
// 0 floats/SIMD, callee-first acyclic call graph, <= 4 params per fn) and emits
// canonical `INV1` wire bytes verified by LeanQbe's C0 `aiger_indinv_check_bytes`.

using u8  = unsigned char;
using u16 = unsigned short;
using u32 = unsigned int;
using i32 = int;

namespace pdr {

static constexpr u32 INV1_MAGIC       = 0x31564E49u;
static constexpr u32 INV1_VERSION     = 1u;

static constexpr u32 MAX_AIG_M        = 1024u;
static constexpr u32 MAX_LATCHES      = 128u;
static constexpr u32 MAX_CONS         = 64u;
static constexpr u32 MAX_BAD          = 64u;

static constexpr u32 MAX_FRAMES       = 64u;
static constexpr u32 MAX_VARS         = 2048u;
static constexpr u32 MAX_LITS_VAR     = 2u * MAX_VARS;
static constexpr u32 MAX_CLAUSES      = 12288u;
static constexpr u32 MAX_CL_LITS      = 49152u;
static constexpr u32 MAX_WATCH        = 24576u;

static constexpr u32 MAX_PDR_CL       = 1024u;
static constexpr u32 MAX_PDR_LITS     = 16384u;
static constexpr u32 MAX_OBLIG        = 512u;
static constexpr u32 MAX_OB_LITS      = 8192u;

static constexpr u16 NO_CLAUSE        = 0xFFFFu;
static constexpr u16 NIL_WATCH        = 0xFFFFu;
static constexpr u16 INVALID_LIT      = 0xFFFFu;
static constexpr u16 FRAME_DEAD       = 0xFFFFu;

static constexpr u32 MAX_SOLVE_CONFL  = 8000u;
static constexpr u32 MAX_TOTAL_CONFL  = 60000u;
static constexpr u32 MAX_PDR_STEPS    = 4096u;

struct PdrCtx {
  // Parsed AIGER 1.9 circuit
  u32 M, I, L, O, A, B, C, J, F;
  u32 n_bad;
  u32 prop;
  u32 parse_pos;
  u32 parse_val;
  u32 bt_lvl;
  u32 pop_len;
  u32 pop_lvl;
  u32 and_rhs0[MAX_AIG_M];
  u32 and_rhs1[MAX_AIG_M];
  u32 latch_next[MAX_LATCHES];
  u8  latch_rst[MAX_LATCHES];   // 0 = zero, 1 = one, 2 = undef
  u32 cons[MAX_CONS];
  u32 bad[MAX_BAD];
  u8  tern_val[MAX_AIG_M + 1u]; // 0 = false, 1 = true, 2 = X

  // Embedded iterative CDCL SAT solver
  u32 nvars;
  u32 base_vars;                // M + 1 (vars 0..M)
  u32 act_init;                 // M + 1
  u32 act_frame_base;           // M + 2 (frame f >= 1 uses M + 1 + f)
  u32 first_temp_var;           // M + 1 + MAX_FRAMES
  u32 nclauses;
  u32 cl_pool_used;
  u32 watch_used;
  u32 trail_sz;
  u32 qhead;
  u32 cur_dl;
  u32 seen_stamp;
  u32 total_confl;
  u32 step_budget;
  u32 last_sel_var;
  u8  unsat_root;

  u8  assign[MAX_VARS];         // 0 = undef, 1 = true, 2 = false
  u8  phase[MAX_VARS];          // 0 = pos, 1 = neg
  u16 level[MAX_VARS];
  u16 reason[MAX_VARS];
  u16 trail[MAX_VARS];
  u16 trail_lim[MAX_VARS];
  u32 seen[MAX_VARS];
  u32 activity[MAX_VARS];
  u16 watch_head[MAX_LITS_VAR];

  u32 cl_off[MAX_CLAUSES];
  u16 cl_len[MAX_CLAUSES];
  u16 cl_lits[MAX_CL_LITS];
  u16 w_cl[MAX_WATCH];
  u16 w_next[MAX_WATCH];

  u16 learnt[MAX_VARS];
  u16 tmp_cl[MAX_LATCHES + 8u];
  u16 tmp_aux[MAX_LATCHES + 8u];
  u16 assumps[MAX_LATCHES + 8u];
  u16 core[MAX_LATCHES + 8u];
  u32 core_len;

  // PDR clause database (clauses over 0-based latch literals 2*j + pol)
  u32 pdr_ncl;
  u32 pdr_lit_used;
  u32 pdr_cl_off[MAX_PDR_CL];
  u16 pdr_cl_len[MAX_PDR_CL];
  u16 pdr_cl_lvl[MAX_PDR_CL];   // 1..MAX_FRAMES-1, or FRAME_DEAD
  u16 pdr_cl_lits[MAX_PDR_LITS];

  // PDR proof obligation queue (cubes over 0-based latch literals 2*j + pol)
  u32 ob_cnt;
  u32 ob_lit_used;
  u32 ob_off[MAX_OBLIG];
  u16 ob_len[MAX_OBLIG];
  u16 ob_lvl[MAX_OBLIG];
  u16 ob_lits[MAX_OB_LITS];

  // Scratch cubes (0-based latch literals)
  u16 cube_a[MAX_LATCHES];
  u16 cube_b[MAX_LATCHES];
  u16 cube_c[MAX_LATCHES];
  u16 cube_d[MAX_LATCHES];
};

static inline __attribute__((always_inline)) void wr32_le(u8* dst, u32 off, u32 v) {
  dst[off]      = static_cast<u8>(v & 0xFFu);
  dst[off + 1u] = static_cast<u8>((v >> 8u) & 0xFFu);
  dst[off + 2u] = static_cast<u8>((v >> 16u) & 0xFFu);
  dst[off + 3u] = static_cast<u8>((v >> 24u) & 0xFFu);
}

static inline __attribute__((always_inline)) bool lit_blocks_init(const PdrCtx* cx, u16 lit) {
  u32 j = lit >> 1u;
  u32 pol = lit & 1u;
  u8 rst = cx->latch_rst[j];
  return (rst == 0u && pol == 0u) || (rst == 1u && pol == 1u);
}

static inline __attribute__((always_inline)) i32 sat_lit_val(const PdrCtx* cx, u16 lit) {
  u8 a = cx->assign[lit >> 1u];
  if (a == 0u) return 0;
  bool vtrue = (a == 1u);
  bool lpos = ((lit & 1u) == 0u);
  return (vtrue == lpos) ? 1 : -1;
}

static inline __attribute__((always_inline)) bool sat_enqueue(PdrCtx* cx, u16 lit, u16 rsn) {
  u32 v = lit >> 1u;
  u8 a = cx->assign[v];
  u8 want = ((lit & 1u) == 0u) ? 1u : 2u;
  if (a != 0u) return a == want;
  cx->assign[v] = want;
  cx->level[v] = static_cast<u16>(cx->cur_dl);
  cx->reason[v] = rsn;
  cx->trail[cx->trail_sz++] = lit;
  return true;
}

static inline __attribute__((always_inline)) void sat_attach_watch(PdrCtx* cx, u16 lit, u16 ci) {
  u16 wn = static_cast<u16>(cx->watch_used++);
  cx->w_cl[wn] = ci;
  cx->w_next[wn] = cx->watch_head[lit];
  cx->watch_head[lit] = wn;
}

static inline __attribute__((always_inline)) u8 tern_lit(const PdrCtx* cx, u32 aig_lit) {
  u8 v = cx->tern_val[aig_lit >> 1u];
  if (v == 2u) return 2u;
  return static_cast<u8>(v ^ static_cast<u8>(aig_lit & 1u));
}

static inline __attribute__((always_inline)) bool in_core(const PdrCtx* cx, u16 sat_lit) {
  for (u32 i = 0u; i < cx->core_len; ++i) {
    if (cx->core[i] == sat_lit) return true;
  }
  return false;
}

}  // namespace pdr

using pdr::PdrCtx;

// === Strictly callee-first exported Wasm functions (<= 4 params, 0 globals, 0 recursion) ===

extern "C" {

// 0. Parse unsigned ASCII decimal integer
u32 pdr_parse_dec(PdrCtx* cx, const u8* buf, u32 len) {
  u32 p = cx->parse_pos;
  u32 v = 0u;
  u32 nd = 0u;
  while (p < len) {
    u8 c = buf[p];
    if (c < 48u || c > 57u) break;
    if (nd >= 10u) return 0u;
    u32 d = static_cast<u32>(c - 48u);
    if (v > 429496729u || (v == 429496729u && d > 5u)) return 0u;
    v = v * 10u + d;
    ++nd;
    ++p;
  }
  if (nd == 0u) return 0u;
  cx->parse_pos = p;
  cx->parse_val = v;
  return 1u;
}

// 1. Parse unsigned 32-bit LEB128 varint
u32 pdr_parse_varint(PdrCtx* cx, const u8* buf, u32 len) {
  u32 p = cx->parse_pos;
  u32 x = 0u;
  for (u32 i = 0u; i < 5u; ++i) {
    if (p >= len) return 0u;
    u8 c = buf[p++];
    u32 shift = 7u * i;
    if (i == 4u && (c & 0xF0u) != 0u) return 0u;
    x |= static_cast<u32>(c & 0x7Fu) << shift;
    if ((c & 0x80u) == 0u) {
      cx->parse_pos = p;
      cx->parse_val = x;
      return 1u;
    }
  }
  return 0u;
}

// 2. Parse a single literal line `<lit>\n` bounded by `2*M + 1`
u32 pdr_parse_lit_line(PdrCtx* cx, const u8* buf, u32 len) {
  if (!pdr_parse_dec(cx, buf, len)) return 0u;
  if (cx->parse_val > 2u * cx->M + 1u) return 0u;
  if (cx->parse_pos >= len || buf[cx->parse_pos] != 10u) return 0u;
  ++cx->parse_pos;
  return 1u;
}

// 3. Parse AIGER 1.9 header + latch lines
u32 pdr_parse_hdr_latches(PdrCtx* cx, const u8* buf, u32 len, u32 prop) {
  if (len < 14u) return 0u;
  if (buf[0] != 97u || buf[1] != 105u || buf[2] != 103u || buf[3] != 32u) return 0u;
  cx->parse_pos = 4u;
  if (!pdr_parse_dec(cx, buf, len)) return 0u;
  u32 M = cx->parse_val;
  if (cx->parse_pos >= len || buf[cx->parse_pos++] != 32u) return 0u;
  if (!pdr_parse_dec(cx, buf, len)) return 0u;
  u32 I = cx->parse_val;
  if (cx->parse_pos >= len || buf[cx->parse_pos++] != 32u) return 0u;
  if (!pdr_parse_dec(cx, buf, len)) return 0u;
  u32 L = cx->parse_val;
  if (cx->parse_pos >= len || buf[cx->parse_pos++] != 32u) return 0u;
  if (!pdr_parse_dec(cx, buf, len)) return 0u;
  u32 O = cx->parse_val;
  if (cx->parse_pos >= len || buf[cx->parse_pos++] != 32u) return 0u;
  if (!pdr_parse_dec(cx, buf, len)) return 0u;
  u32 A = cx->parse_val;

  u32 B = 0u, C = 0u, J = 0u, F = 0u;
  if (cx->parse_pos < len && buf[cx->parse_pos] == 32u) {
    ++cx->parse_pos;
    if (!pdr_parse_dec(cx, buf, len)) return 0u;
    B = cx->parse_val;
    if (cx->parse_pos < len && buf[cx->parse_pos] == 32u) {
      ++cx->parse_pos;
      if (!pdr_parse_dec(cx, buf, len)) return 0u;
      C = cx->parse_val;
      if (cx->parse_pos < len && buf[cx->parse_pos] == 32u) {
        ++cx->parse_pos;
        if (!pdr_parse_dec(cx, buf, len)) return 0u;
        J = cx->parse_val;
        if (cx->parse_pos < len && buf[cx->parse_pos] == 32u) {
          ++cx->parse_pos;
          if (!pdr_parse_dec(cx, buf, len)) return 0u;
          F = cx->parse_val;
        }
      }
    }
  }
  if (cx->parse_pos >= len || buf[cx->parse_pos++] != 10u) return 0u;
  if (M > pdr::MAX_AIG_M || I + L + A != M) return 0u;
  if (L > pdr::MAX_LATCHES || C > pdr::MAX_CONS) return 0u;
  cx->M = M; cx->I = I; cx->L = L; cx->O = O; cx->A = A;
  cx->B = B; cx->C = C; cx->J = J; cx->F = F;
  cx->prop = prop;

  u32 max_lit = 2u * M + 1u;
  for (u32 j = 0u; j < L; ++j) {
    if (!pdr_parse_dec(cx, buf, len) || cx->parse_val > max_lit) return 0u;
    u32 nxt = cx->parse_val;
    u8 rst = 0u;
    if (cx->parse_pos >= len) return 0u;
    if (buf[cx->parse_pos] == 10u) {
      ++cx->parse_pos;
    } else if (buf[cx->parse_pos] == 32u) {
      ++cx->parse_pos;
      if (!pdr_parse_dec(cx, buf, len)) return 0u;
      u32 rv = cx->parse_val;
      if (cx->parse_pos >= len || buf[cx->parse_pos++] != 10u) return 0u;
      if (rv == 0u) rst = 0u;
      else if (rv == 1u) rst = 1u;
      else if (rv == 2u * (I + 1u + j)) rst = 2u;
      else return 0u;
    } else {
      return 0u;
    }
    cx->latch_next[j] = nxt;
    cx->latch_rst[j] = rst;
  }
  return 1u;
}

// 4. Parse outputs, bad, constraints, justice/fairness, and binary AND gates
u32 pdr_parse_props_ands(PdrCtx* cx, const u8* buf, u32 len) {
  u32 B = cx->B;
  cx->n_bad = (B == 0u) ? cx->O : B;
  for (u32 j = 0u; j < cx->O; ++j) {
    if (!pdr_parse_lit_line(cx, buf, len)) return 0u;
    if (B == 0u && j < pdr::MAX_BAD) cx->bad[j] = cx->parse_val;
  }
  for (u32 j = 0u; j < B; ++j) {
    if (!pdr_parse_lit_line(cx, buf, len)) return 0u;
    if (j < pdr::MAX_BAD) cx->bad[j] = cx->parse_val;
  }
  if (cx->prop >= cx->n_bad || cx->prop >= pdr::MAX_BAD) return 0u;
  for (u32 j = 0u; j < cx->C; ++j) {
    if (!pdr_parse_lit_line(cx, buf, len)) return 0u;
    cx->cons[j] = cx->parse_val;
  }
  u32 total_j = 0u;
  for (u32 j = 0u; j < cx->J; ++j) {
    if (!pdr_parse_dec(cx, buf, len)) return 0u;
    u32 jsz = cx->parse_val;
    if (cx->parse_pos >= len || buf[cx->parse_pos++] != 10u) return 0u;
    if (jsz > 1000000u || total_j > 1000000u) return 0u;
    total_j += jsz;
  }
  for (u32 j = 0u; j < total_j; ++j) {
    if (!pdr_parse_lit_line(cx, buf, len)) return 0u;
  }
  for (u32 j = 0u; j < cx->F; ++j) {
    if (!pdr_parse_lit_line(cx, buf, len)) return 0u;
  }
  for (u32 k = 0u; k < cx->A; ++k) {
    u32 lhs = 2u * (cx->I + cx->L + 1u + k);
    if (!pdr_parse_varint(cx, buf, len)) return 0u;
    u32 d0 = cx->parse_val;
    if (!pdr_parse_varint(cx, buf, len)) return 0u;
    u32 d1 = cx->parse_val;
    if (d0 > lhs) return 0u;
    u32 r0 = lhs - d0;
    if (d1 > r0) return 0u;
    cx->and_rhs0[k] = r0;
    cx->and_rhs1[k] = r0 - d1;
  }
  return 1u;
}

// 5. Sort u16 array in-place (insertion sort)
void pdr_sort_u16(u16* arr, u32 n) {
  for (u32 i = 1u; i < n; ++i) {
    u16 key = arr[i];
    u32 j = i;
    while (j > 0u && arr[j - 1u] > key) {
      arr[j] = arr[j - 1u];
      --j;
    }
    arr[j] = key;
  }
}

// 6. Check whether cube blocks Init (at least one literal contradicts latch reset)
u32 pdr_cube_blocks_init(const PdrCtx* cx, const u16* cube, u32 len) {
  for (u32 i = 0u; i < len; ++i) {
    if (pdr::lit_blocks_init(cx, cube[i])) return 1u;
  }
  return 0u;
}

// 7. Sorted subset test sub[0..sub_len) <= sup[0..sup_len)
u32 pdr_sorted_subset(const u16* sub, u32 sub_len, const u16* sup, u32 sup_len) {
  if (sub_len > sup_len) return 0u;
  u32 i = 0u, j = 0u;
  while (i < sub_len && j < sup_len) {
    if (sub[i] == sup[j]) { ++i; ++j; }
    else if (sub[i] > sup[j]) { ++j; }
    else { return 0u; }
  }
  return (i == sub_len) ? 1u : 0u;
}

// 8. Backtrack SAT trail to target decision level
void pdr_sat_backtrack(PdrCtx* cx, u32 target_dl) {
  if (cx->cur_dl <= target_dl) return;
  u32 lim = cx->trail_lim[target_dl];
  while (cx->trail_sz > lim) {
    u16 lit = cx->trail[--cx->trail_sz];
    u32 v = lit >> 1u;
    cx->phase[v] = static_cast<u8>(lit & 1u);
    cx->assign[v] = 0u;
    cx->reason[v] = pdr::NO_CLAUSE;
  }
  cx->qhead = cx->trail_sz;
  cx->cur_dl = target_dl;
}

// 9. 2-watched-literal Boolean Constraint Propagation (returns conflict clause or NO_CLAUSE)
u32 pdr_sat_propagate(PdrCtx* cx) {
  while (cx->qhead < cx->trail_sz) {
    u16 p = cx->trail[cx->qhead++];
    u16 neg_p = static_cast<u16>(p ^ 1u);
    u16* pp = &cx->watch_head[neg_p];
    while (*pp != pdr::NIL_WATCH) {
      u16 wn = *pp;
      u16 ci = cx->w_cl[wn];
      u16* cl = &cx->cl_lits[cx->cl_off[ci]];
      u32 len = cx->cl_len[ci];
      if (cl[0] == neg_p) {
        u16 t = cl[0]; cl[0] = cl[1]; cl[1] = t;
      }
      if (pdr::sat_lit_val(cx, cl[0]) == 1) {
        pp = &cx->w_next[wn];
        continue;
      }
      u32 moved = 0u;
      for (u32 k = 2u; k < len; ++k) {
        if (pdr::sat_lit_val(cx, cl[k]) != -1) {
          u16 t = cl[1]; cl[1] = cl[k]; cl[k] = t;
          *pp = cx->w_next[wn];
          cx->w_next[wn] = cx->watch_head[cl[1]];
          cx->watch_head[cl[1]] = wn;
          moved = 1u;
          break;
        }
      }
      if (moved) continue;
      pp = &cx->w_next[wn];
      if (pdr::sat_lit_val(cx, cl[0]) == -1) {
        cx->qhead = cx->trail_sz;
        return ci;
      }
      pdr::sat_enqueue(cx, cl[0], ci);
    }
  }
  return pdr::NO_CLAUSE;
}

// 10. Append normalized >= 2-literal clause and attach two watches
u32 pdr_sat_add_clause_raw(PdrCtx* cx, const u16* lits, u32 len) {
  if (cx->nclauses >= pdr::MAX_CLAUSES || cx->cl_pool_used + len > pdr::MAX_CL_LITS ||
      cx->watch_used + 2u > pdr::MAX_WATCH) {
    return pdr::NO_CLAUSE;
  }
  u16 ci = static_cast<u16>(cx->nclauses++);
  u32 off = cx->cl_pool_used;
  cx->cl_off[ci] = off;
  cx->cl_len[ci] = static_cast<u16>(len);
  for (u32 i = 0u; i < len; ++i) cx->cl_lits[off + i] = lits[i];
  cx->cl_pool_used += len;
  pdr::sat_attach_watch(cx, lits[0], ci);
  pdr::sat_attach_watch(cx, lits[1], ci);
  return ci;
}

// 11. Simplify against level 0, deduplicate, and add clause to SAT DB
void pdr_sat_add_clause(PdrCtx* cx, const u16* in_lits, u32 in_len) {
  if (cx->unsat_root) return;
  pdr_sat_backtrack(cx, 0u);
  u16* buf = cx->tmp_cl;
  u32 out = 0u;
  for (u32 i = 0u; i < in_len; ++i) {
    u16 lit = in_lits[i];
    i32 v = pdr::sat_lit_val(cx, lit);
    if (v == 1) return;
    if (v == -1) continue;
    u32 dup = 0u;
    for (u32 j = 0u; j < out; ++j) {
      if (buf[j] == lit) { dup = 1u; break; }
      if (buf[j] == static_cast<u16>(lit ^ 1u)) return;
    }
    if (!dup && out < pdr::MAX_LATCHES + 6u) buf[out++] = lit;
  }
  if (out == 0u) { cx->unsat_root = 1u; return; }
  if (out == 1u) {
    if (!pdr::sat_enqueue(cx, buf[0], pdr::NO_CLAUSE) ||
        pdr_sat_propagate(cx) != pdr::NO_CLAUSE) {
      cx->unsat_root = 1u;
    }
    return;
  }
  pdr_sat_add_clause_raw(cx, buf, out);
}

// 12. Encode PDR clause `pdr_ci` into SAT solver guarded by frame activation `lvl`
void pdr_sat_add_frame_clause(PdrCtx* cx, u32 pdr_ci, u32 lvl) {
  u32 off = cx->pdr_cl_off[pdr_ci];
  u32 len = cx->pdr_cl_len[pdr_ci];
  u32 l_base = cx->I + 1u;
  u16* cl = cx->tmp_aux;
  cl[0] = static_cast<u16>(2u * (cx->act_frame_base + lvl - 1u) + 1u);
  for (u32 i = 0u; i < len; ++i) {
    u16 ll = cx->pdr_cl_lits[off + i];
    cl[i + 1u] = static_cast<u16>(2u * (l_base + (ll >> 1u)) + (ll & 1u));
  }
  pdr_sat_add_clause(cx, cl, len + 1u);
}

// 13. Reset SAT arrays and emit Tseitin + constraint clauses
void pdr_sat_init_tseitin(PdrCtx* cx) {
  cx->base_vars = cx->M + 1u;
  cx->act_init = cx->M + 1u;
  cx->act_frame_base = cx->M + 2u;
  cx->first_temp_var = cx->M + 1u + pdr::MAX_FRAMES;
  cx->nvars = cx->first_temp_var;
  cx->nclauses = 0u;
  cx->cl_pool_used = 0u;
  cx->watch_used = 0u;
  cx->trail_sz = 0u;
  cx->qhead = 0u;
  cx->cur_dl = 0u;
  cx->seen_stamp = 1u;
  cx->last_sel_var = 0u;
  cx->unsat_root = 0u;

  for (u32 v = 0u; v < pdr::MAX_VARS; ++v) {
    cx->assign[v] = 0u;
    cx->phase[v] = 1u;
    cx->level[v] = 0u;
    cx->reason[v] = pdr::NO_CLAUSE;
    cx->seen[v] = 0u;
    cx->activity[v] = 0u;
  }
  for (u32 l = 0u; l < pdr::MAX_LITS_VAR; ++l) {
    cx->watch_head[l] = pdr::NIL_WATCH;
  }
  pdr::sat_enqueue(cx, 1u, pdr::NO_CLAUSE);

  u32 and_base = cx->I + cx->L + 1u;
  u16* cbuf = cx->tmp_aux;
  for (u32 k = 0u; k < cx->A; ++k) {
    u16 lhs = static_cast<u16>(2u * (and_base + k));
    u16 r0 = static_cast<u16>(cx->and_rhs0[k]);
    u16 r1 = static_cast<u16>(cx->and_rhs1[k]);
    cbuf[0] = static_cast<u16>(lhs ^ 1u); cbuf[1] = r0;
    pdr_sat_add_clause(cx, cbuf, 2u);
    cbuf[0] = static_cast<u16>(lhs ^ 1u); cbuf[1] = r1;
    pdr_sat_add_clause(cx, cbuf, 2u);
    cbuf[0] = lhs; cbuf[1] = static_cast<u16>(r0 ^ 1u); cbuf[2] = static_cast<u16>(r1 ^ 1u);
    pdr_sat_add_clause(cx, cbuf, 3u);
  }
  for (u32 c = 0u; c < cx->C; ++c) {
    cbuf[0] = static_cast<u16>(cx->cons[c]);
    pdr_sat_add_clause(cx, cbuf, 1u);
  }
}

// 14. Initialize Init + monotone frame activation clauses
void pdr_sat_init_base(PdrCtx* cx) {
  pdr_sat_init_tseitin(cx);
  u32 l_base = cx->I + 1u;
  u16* cbuf = cx->tmp_aux;
  u16 neg_init = static_cast<u16>(2u * cx->act_init + 1u);
  for (u32 j = 0u; j < cx->L; ++j) {
    u8 rst = cx->latch_rst[j];
    if (rst == 0u) {
      cbuf[0] = neg_init; cbuf[1] = static_cast<u16>(2u * (l_base + j) + 1u);
      pdr_sat_add_clause(cx, cbuf, 2u);
    } else if (rst == 1u) {
      cbuf[0] = neg_init; cbuf[1] = static_cast<u16>(2u * (l_base + j));
      pdr_sat_add_clause(cx, cbuf, 2u);
    }
  }
  for (u32 f = 1u; f + 1u < pdr::MAX_FRAMES; ++f) {
    u32 vf = cx->act_frame_base + f - 1u;
    cbuf[0] = static_cast<u16>(2u * vf + 1u);
    cbuf[1] = static_cast<u16>(2u * (vf + 1u));
    pdr_sat_add_clause(cx, cbuf, 2u);
  }
}

// 15. Rebuild SAT solver from base + active PDR frame clauses when pools approach capacity
void pdr_sat_ensure_room(PdrCtx* cx) {
  if (cx->nvars + 4u < pdr::MAX_VARS && cx->nclauses + 512u < pdr::MAX_CLAUSES &&
      cx->cl_pool_used + 1024u < pdr::MAX_CL_LITS && cx->watch_used + 1024u < pdr::MAX_WATCH) {
    return;
  }
  pdr_sat_init_base(cx);
  for (u32 i = 0u; i < cx->pdr_ncl; ++i) {
    u16 lvl = cx->pdr_cl_lvl[i];
    if (lvl != pdr::FRAME_DEAD) pdr_sat_add_frame_clause(cx, i, lvl);
  }
}

// 16. Permanently disable last temporary selector literal
void pdr_disable_last_sel(PdrCtx* cx) {
  if (cx->last_sel_var != 0u) {
    u16* cbuf = cx->tmp_aux;
    cbuf[0] = static_cast<u16>(2u * cx->last_sel_var + 1u);
    cx->last_sel_var = 0u;
    pdr_sat_add_clause(cx, cbuf, 1u);
  }
}

// 17. Iterative 1-UIP conflict analysis
u32 pdr_sat_analyze_conflict(PdrCtx* cx, u32 confl_in) {
  u16 confl_ci = static_cast<u16>(confl_in);
  u32 stamp = ++cx->seen_stamp;
  u32 learnt_len = 1u;
  u32 path_c = 0u;
  u16 p = pdr::INVALID_LIT;
  u32 idx = cx->trail_sz;

  while (true) {
    u16* cl = &cx->cl_lits[cx->cl_off[confl_ci]];
    u32 cl_n = cx->cl_len[confl_ci];
    for (u32 i = 0u; i < cl_n; ++i) {
      u16 q = cl[i];
      if (q == p) continue;
      u32 v = q >> 1u;
      if (cx->seen[v] != stamp && cx->level[v] > 0u) {
        cx->seen[v] = stamp;
        cx->activity[v] += 1u;
        if (cx->level[v] >= cx->cur_dl) ++path_c;
        else cx->learnt[learnt_len++] = q;
      }
    }
    while (idx > 0u) {
      --idx;
      if (cx->seen[cx->trail[idx] >> 1u] == stamp) break;
    }
    p = cx->trail[idx];
    confl_ci = cx->reason[p >> 1u];
    --path_c;
    if (path_c == 0u || confl_ci == pdr::NO_CLAUSE) break;
  }

  cx->learnt[0] = static_cast<u16>(p ^ 1u);
  u32 bt_lvl = 0u;
  if (learnt_len > 1u) {
    u32 max_i = 1u;
    bt_lvl = cx->level[cx->learnt[1] >> 1u];
    for (u32 i = 2u; i < learnt_len; ++i) {
      u32 lv = cx->level[cx->learnt[i] >> 1u];
      if (lv > bt_lvl) { bt_lvl = lv; max_i = i; }
    }
    u16 tmp = cx->learnt[1];
    cx->learnt[1] = cx->learnt[max_i];
    cx->learnt[max_i] = tmp;
  }
  cx->bt_lvl = bt_lvl;
  return learnt_len;
}

// 18. Extract UNSAT assumption core into cx->core[0..core_len)
void pdr_sat_analyze_final(PdrCtx* cx, u32 bad_in) {
  u16 bad_assump = static_cast<u16>(bad_in);
  cx->core_len = 0u;
  cx->core[cx->core_len++] = bad_assump;
  if (cx->cur_dl == 0u) return;

  u32 stamp = ++cx->seen_stamp;
  cx->seen[bad_assump >> 1u] = stamp;
  u32 lim0 = cx->trail_lim[0];
  for (u32 i = cx->trail_sz; i > lim0; --i) {
    u16 lit = cx->trail[i - 1u];
    u32 v = lit >> 1u;
    if (cx->seen[v] != stamp) continue;
    u16 rsn = cx->reason[v];
    if (rsn == pdr::NO_CLAUSE) {
      if (cx->core_len < pdr::MAX_LATCHES + 6u) cx->core[cx->core_len++] = lit;
    } else {
      u16* cl = &cx->cl_lits[cx->cl_off[rsn]];
      u32 cl_n = cx->cl_len[rsn];
      for (u32 j = 0u; j < cl_n; ++j) {
        u32 qv = cl[j] >> 1u;
        if (cx->level[qv] > 0u) cx->seen[qv] = stamp;
      }
    }
  }
}

// 19. Pick next unassigned circuit variable (0 if all assigned)
u32 pdr_sat_pick_var(const PdrCtx* cx) {
  u32 best_v = 0u;
  u32 best_act = 0u;
  u32 pi_l_end = cx->I + cx->L;
  for (u32 v = 1u; v <= pi_l_end; ++v) {
    if (cx->assign[v] == 0u) {
      u32 act = cx->activity[v] + 1u;
      if (act > best_act) { best_act = act; best_v = v; }
    }
  }
  if (best_v == 0u) {
    for (u32 v = pi_l_end + 1u; v <= cx->M; ++v) {
      if (cx->assign[v] == 0u) return v;
    }
  }
  return best_v;
}

// 20. Incremental assumption-based CDCL solve (1=SAT, 0=UNSAT, -1=budget)
i32 pdr_sat_solve(PdrCtx* cx, u32 n_assumps) {
  pdr_sat_backtrack(cx, 0u);
  if (cx->unsat_root) { cx->core_len = 0u; return 0; }
  u32 local_confl = 0u;
  while (true) {
    u32 confl = pdr_sat_propagate(cx);
    if (confl != pdr::NO_CLAUSE) {
      ++local_confl;
      ++cx->total_confl;
      if (cx->cur_dl == 0u) { cx->unsat_root = 1u; cx->core_len = 0u; return 0; }
      if (local_confl > pdr::MAX_SOLVE_CONFL || cx->total_confl > pdr::MAX_TOTAL_CONFL) {
        pdr_sat_backtrack(cx, 0u);
        return -1;
      }
      u32 l_len = pdr_sat_analyze_conflict(cx, confl);
      pdr_sat_backtrack(cx, cx->bt_lvl);
      if (l_len == 1u) {
        pdr::sat_enqueue(cx, cx->learnt[0], pdr::NO_CLAUSE);
      } else {
        u32 new_ci = pdr_sat_add_clause_raw(cx, cx->learnt, l_len);
        if (new_ci == pdr::NO_CLAUSE) { pdr_sat_backtrack(cx, 0u); return -1; }
        pdr::sat_enqueue(cx, cx->learnt[0], static_cast<u16>(new_ci));
      }
      continue;
    }
    if (cx->cur_dl < n_assumps) {
      u16 a = cx->assumps[cx->cur_dl];
      i32 val = pdr::sat_lit_val(cx, a);
      if (val == 1) {
        cx->trail_lim[cx->cur_dl++] = static_cast<u16>(cx->trail_sz);
      } else if (val == -1) {
        pdr_sat_analyze_final(cx, a);
        pdr_sat_backtrack(cx, 0u);
        return 0;
      } else {
        cx->trail_lim[cx->cur_dl++] = static_cast<u16>(cx->trail_sz);
        pdr::sat_enqueue(cx, a, pdr::NO_CLAUSE);
      }
      continue;
    }
    u32 v = pdr_sat_pick_var(cx);
    if (v == 0u) return 1;
    cx->trail_lim[cx->cur_dl++] = static_cast<u16>(cx->trail_sz);
    pdr::sat_enqueue(cx, static_cast<u16>(2u * v + cx->phase[v]), pdr::NO_CLAUSE);
  }
}

// 21. Ternary (3-valued) simulation of AND gates + target check
u32 pdr_tern_eval_check(PdrCtx* cx, const u16* tgt, u32 tgt_len) {
  cx->tern_val[0] = 0u;
  u32 and_base = cx->I + cx->L + 1u;
  for (u32 k = 0u; k < cx->A; ++k) {
    u8 v0 = pdr::tern_lit(cx, cx->and_rhs0[k]);
    u8 v1 = pdr::tern_lit(cx, cx->and_rhs1[k]);
    u8 res = 2u;
    if (v0 == 0u || v1 == 0u) res = 0u;
    else if (v0 == 1u && v1 == 1u) res = 1u;
    cx->tern_val[and_base + k] = res;
  }
  for (u32 c = 0u; c < cx->C; ++c) {
    if (pdr::tern_lit(cx, cx->cons[c]) != 1u) return 0u;
  }
  if (tgt == nullptr) {
    return (pdr::tern_lit(cx, cx->bad[cx->prop]) == 1u) ? 1u : 0u;
  }
  for (u32 i = 0u; i < tgt_len; ++i) {
    u32 l = tgt[i];
    if (pdr::tern_lit(cx, cx->latch_next[l >> 1u] ^ (l & 1u)) != 1u) return 0u;
  }
  return 1u;
}

// 22. Extract generalized predecessor / CTI cube via ternary simulation
u32 pdr_extract_predecessor(PdrCtx* cx, const u16* tgt, u32 tgt_len, u16* out_cube) {
  cx->tern_val[0] = 0u;
  for (u32 i = 0u; i < cx->I; ++i) {
    cx->tern_val[1u + i] = (cx->assign[1u + i] == 1u) ? 1u : 0u;
  }
  u32 l_base = cx->I + 1u;
  for (u32 j = 0u; j < cx->L; ++j) {
    cx->tern_val[l_base + j] = (cx->assign[l_base + j] == 1u) ? 1u : 0u;
  }
  for (u32 j = 0u; j < cx->L; ++j) {
    u8 saved = cx->tern_val[l_base + j];
    cx->tern_val[l_base + j] = 2u;
    if (!pdr_tern_eval_check(cx, tgt, tgt_len)) cx->tern_val[l_base + j] = saved;
  }
  u32 out_len = 0u;
  for (u32 j = 0u; j < cx->L; ++j) {
    u8 v = cx->tern_val[l_base + j];
    if (v != 2u) out_cube[out_len++] = static_cast<u16>(2u * j + (v == 1u ? 0u : 1u));
  }
  return out_len;
}

// 23. Relative-induction SAT query: F[lvl] & (not cube if lvl > 0) & Cons & T & cube'
i32 pdr_solve_relative(PdrCtx* cx, u32 lvl, const u16* cube, u32 len) {
  pdr_sat_ensure_room(cx);
  u32 na = 0u;
  if (lvl == 0u) {
    cx->assumps[na++] = static_cast<u16>(2u * cx->act_init);
  } else {
    cx->assumps[na++] = static_cast<u16>(2u * (cx->act_frame_base + lvl - 1u));
  }
  u32 sel_var = 0u;
  if (lvl > 0u && len > 0u) {
    sel_var = cx->nvars++;
    u32 l_base = cx->I + 1u;
    u16* blk = cx->tmp_aux;
    blk[0] = static_cast<u16>(2u * sel_var + 1u);
    for (u32 i = 0u; i < len; ++i) {
      u16 ll = cube[i];
      blk[i + 1u] = static_cast<u16>(2u * (l_base + (ll >> 1u)) + ((ll & 1u) ^ 1u));
    }
    pdr_sat_add_clause(cx, blk, len + 1u);
    cx->assumps[na++] = static_cast<u16>(2u * sel_var);
  }
  cx->last_sel_var = sel_var;
  for (u32 i = 0u; i < len; ++i) {
    u32 ll = cube[i];
    cx->assumps[na++] = static_cast<u16>(cx->latch_next[ll >> 1u] ^ (ll & 1u));
  }
  i32 res = pdr_sat_solve(cx, na);
  if (res != 1) pdr_disable_last_sel(cx);
  return res;
}

// 24. Shrink cube from UNSAT core while preserving Init blocking
u32 pdr_shrink_from_core(const PdrCtx* cx, const u16* cube, u32 len, u16* out) {
  u32 n = 0u;
  for (u32 i = 0u; i < len; ++i) {
    u32 ll = cube[i];
    u16 nxt = static_cast<u16>(cx->latch_next[ll >> 1u] ^ (ll & 1u));
    if (pdr::in_core(cx, nxt)) out[n++] = static_cast<u16>(ll);
  }
  if (!pdr_cube_blocks_init(cx, out, n)) {
    for (u32 i = 0u; i < len; ++i) {
      u16 ll = cube[i];
      if (pdr::lit_blocks_init(cx, ll)) { out[n++] = ll; break; }
    }
  }
  pdr_sort_u16(out, n);
  return n;
}

// 25. Iterative MIC inductive generalization relative to F[lvl]
u32 pdr_generalize_cube(PdrCtx* cx, u32 lvl, u16* cube, u32 len) {
  u32 n = pdr_shrink_from_core(cx, cube, len, cx->cube_c);
  for (u32 i = 0u; i < n; ++i) cube[i] = cx->cube_c[i];
  u32 idx = 0u;
  while (idx < n && n > 1u) {
    u32 cand_n = 0u;
    for (u32 i = 0u; i < n; ++i) {
      if (i != idx) cx->cube_d[cand_n++] = cube[i];
    }
    if (!pdr_cube_blocks_init(cx, cx->cube_d, cand_n)) { ++idx; continue; }
    i32 r = pdr_solve_relative(cx, lvl, cx->cube_d, cand_n);
    if (r == 0) {
      n = pdr_shrink_from_core(cx, cx->cube_d, cand_n, cx->cube_c);
      for (u32 i = 0u; i < n; ++i) cube[i] = cx->cube_c[i];
      if (idx > n) idx = n;
    } else {
      if (r == 1) pdr_disable_last_sel(cx);
      ++idx;
    }
  }
  return n;
}

// 26. Syntactic check whether cube is already blocked by F[lvl..]
u32 pdr_is_cube_blocked(const PdrCtx* cx, const u16* cube, u32 len, u32 lvl) {
  for (u32 ci = 0u; ci < cx->pdr_ncl; ++ci) {
    u16 cl_lvl = cx->pdr_cl_lvl[ci];
    if (cl_lvl == pdr::FRAME_DEAD || cl_lvl < lvl) continue;
    u32 cl_len = cx->pdr_cl_len[ci];
    if (cl_len > len) continue;
    const u16* cl = &cx->pdr_cl_lits[cx->pdr_cl_off[ci]];
    u32 all_neg = 1u;
    for (u32 j = 0u; j < cl_len; ++j) {
      u16 need = static_cast<u16>(cl[j] ^ 1u);
      u32 found = 0u;
      for (u32 k = 0u; k < len; ++k) {
        if (cube[k] == need) { found = 1u; break; }
      }
      if (!found) { all_neg = 0u; break; }
    }
    if (all_neg) return 1u;
  }
  return 0u;
}

// 27. Add clause `not cube` to PDR DB at level `lvl` with subsumption cleanup
u32 pdr_add_blocked_cube(PdrCtx* cx, const u16* cube, u32 len, u32 lvl) {
  u16* cl = cx->cube_d;
  for (u32 i = 0u; i < len; ++i) cl[i] = static_cast<u16>(cube[i] ^ 1u);
  pdr_sort_u16(cl, len);
  for (u32 i = 0u; i < cx->pdr_ncl; ++i) {
    u16 elvl = cx->pdr_cl_lvl[i];
    if (elvl == pdr::FRAME_DEAD) continue;
    const u16* ecl = &cx->pdr_cl_lits[cx->pdr_cl_off[i]];
    u32 elen = cx->pdr_cl_len[i];
    if (elvl >= lvl && pdr_sorted_subset(ecl, elen, cl, len)) return 1u;
    if (elvl <= lvl && pdr_sorted_subset(cl, len, ecl, elen)) cx->pdr_cl_lvl[i] = pdr::FRAME_DEAD;
  }
  if (cx->pdr_ncl >= pdr::MAX_PDR_CL || cx->pdr_lit_used + len > pdr::MAX_PDR_LITS) return 0u;
  u32 ci = cx->pdr_ncl++;
  cx->pdr_cl_off[ci] = cx->pdr_lit_used;
  cx->pdr_cl_len[ci] = static_cast<u16>(len);
  cx->pdr_cl_lvl[ci] = static_cast<u16>(lvl);
  for (u32 i = 0u; i < len; ++i) cx->pdr_cl_lits[cx->pdr_lit_used++] = cl[i];
  pdr_sat_add_frame_clause(cx, ci, lvl);
  return 1u;
}

// 28. Push proof obligation (cube, lvl)
u32 pdr_ob_push(PdrCtx* cx, const u16* cube, u32 len, u32 lvl) {
  if (cx->ob_cnt >= pdr::MAX_OBLIG || cx->ob_lit_used + len > pdr::MAX_OB_LITS) return 0u;
  u32 id = cx->ob_cnt++;
  cx->ob_off[id] = cx->ob_lit_used;
  cx->ob_len[id] = static_cast<u16>(len);
  cx->ob_lvl[id] = static_cast<u16>(lvl);
  for (u32 i = 0u; i < len; ++i) cx->ob_lits[cx->ob_lit_used++] = cube[i];
  return 1u;
}

// 29. Pop lowest-frame proof obligation into out_cube (meta in cx->pop_len/pop_lvl)
u32 pdr_ob_pop_min(PdrCtx* cx, u16* out_cube) {
  if (cx->ob_cnt == 0u) return 0u;
  u32 best = 0u;
  for (u32 i = 1u; i < cx->ob_cnt; ++i) {
    if (cx->ob_lvl[i] < cx->ob_lvl[best]) best = i;
  }
  u32 off = cx->ob_off[best];
  u32 len = cx->ob_len[best];
  cx->pop_lvl = cx->ob_lvl[best];
  cx->pop_len = len;
  for (u32 i = 0u; i < len; ++i) out_cube[i] = cx->ob_lits[off + i];
  u32 last = --cx->ob_cnt;
  if (best != last) {
    cx->ob_off[best] = cx->ob_off[last];
    cx->ob_len[best] = cx->ob_len[last];
    cx->ob_lvl[best] = cx->ob_lvl[last];
  }
  if (cx->ob_cnt == 0u) cx->ob_lit_used = 0u;
  return 1u;
}

// 30. Iteratively block all queued obligations up to frontier k (1=blocked, 0=CEX, -1=budget)
i32 pdr_block_obligations(PdrCtx* cx, u32 k) {
  while (cx->ob_cnt > 0u) {
    if (cx->step_budget == 0u) return -1;
    --cx->step_budget;
    pdr_ob_pop_min(cx, cx->cube_a);
    u32 s_len = cx->pop_len;
    u32 lvl = cx->pop_lvl;
    if (lvl == 0u) return 0;
    if (pdr_is_cube_blocked(cx, cx->cube_a, s_len, lvl)) continue;

    i32 r = pdr_solve_relative(cx, lvl - 1u, cx->cube_a, s_len);
    if (r < 0) return -1;
    if (r == 0) {
      u32 g_len = s_len;
      for (u32 i = 0u; i < s_len; ++i) cx->cube_b[i] = cx->cube_a[i];
      g_len = pdr_generalize_cube(cx, lvl - 1u, cx->cube_b, g_len);
      u32 m = lvl;
      while (m < k) {
        i32 rp = pdr_solve_relative(cx, m, cx->cube_b, g_len);
        if (rp == 0) { ++m; }
        else { if (rp == 1) pdr_disable_last_sel(cx); break; }
      }
      if (!pdr_add_blocked_cube(cx, cx->cube_b, g_len, m)) return -1;
      if (m < k && !pdr_ob_push(cx, cx->cube_a, s_len, m + 1u)) return -1;
    } else {
      if (lvl == 1u) { pdr_disable_last_sel(cx); return 0; }
      u32 t_len = pdr_extract_predecessor(cx, cx->cube_a, s_len, cx->cube_b);
      pdr_disable_last_sel(cx);
      if (!pdr_cube_blocks_init(cx, cx->cube_b, t_len)) return 0;
      if (!pdr_ob_push(cx, cx->cube_a, s_len, lvl)) return -1;
      if (!pdr_ob_push(cx, cx->cube_b, t_len, lvl - 1u)) return -1;
    }
  }
  return 1;
}

// 31. Propagate clauses across frames 1..k; returns fixpoint level > 0, 0 if none, 0xFFFF on error
u32 pdr_propagate_frames(PdrCtx* cx, u32 k) {
  for (u32 i = 1u; i <= k; ++i) {
    u32 remain = 0u;
    for (u32 ci = 0u; ci < cx->pdr_ncl; ++ci) {
      if (cx->pdr_cl_lvl[ci] != i) continue;
      u32 cl_len = cx->pdr_cl_len[ci];
      const u16* cl = &cx->pdr_cl_lits[cx->pdr_cl_off[ci]];
      for (u32 j = 0u; j < cl_len; ++j) cx->cube_a[j] = static_cast<u16>(cl[j] ^ 1u);
      pdr_sat_ensure_room(cx);
      u32 na = 0u;
      cx->assumps[na++] = static_cast<u16>(2u * (cx->act_frame_base + i - 1u));
      for (u32 j = 0u; j < cl_len; ++j) {
        u32 ll = cx->cube_a[j];
        cx->assumps[na++] = static_cast<u16>(cx->latch_next[ll >> 1u] ^ (ll & 1u));
      }
      i32 rp = pdr_sat_solve(cx, na);
      if (rp < 0) return 0xFFFFu;
      if (rp == 0) {
        cx->pdr_cl_lvl[ci] = static_cast<u16>(i + 1u);
        pdr_sat_add_frame_clause(cx, ci, i + 1u);
      } else {
        ++remain;
      }
    }
    if (remain == 0u) return i + 1u;
  }
  return 0u;
}

// 32. Emit INV1 wire bytes for all live PDR clauses at level >= min_lvl (subsumption-cleaned)
u32 pdr_emit_inv1(PdrCtx* cx, u32 min_lvl, u8* out, u32 max_inv) {
  for (u32 i = 0u; i < cx->pdr_ncl; ++i) {
    u16 li = cx->pdr_cl_lvl[i];
    if (li == pdr::FRAME_DEAD || li < min_lvl) continue;
    const u16* ci = &cx->pdr_cl_lits[cx->pdr_cl_off[i]];
    u32 len_i = cx->pdr_cl_len[i];
    for (u32 j = 0u; j < cx->pdr_ncl; ++j) {
      if (j == i) continue;
      u16 lj = cx->pdr_cl_lvl[j];
      if (lj == pdr::FRAME_DEAD || lj < min_lvl) continue;
      const u16* cj = &cx->pdr_cl_lits[cx->pdr_cl_off[j]];
      u32 len_j = cx->pdr_cl_len[j];
      if ((len_j < len_i || (len_j == len_i && j < i)) &&
          pdr_sorted_subset(cj, len_j, ci, len_i)) {
        cx->pdr_cl_lvl[i] = pdr::FRAME_DEAD;
        break;
      }
    }
  }
  u32 n_cl = 0u, total_lits = 0u;
  for (u32 i = 0u; i < cx->pdr_ncl; ++i) {
    u16 lvl = cx->pdr_cl_lvl[i];
    if (lvl != pdr::FRAME_DEAD && lvl >= min_lvl) {
      ++n_cl;
      total_lits += cx->pdr_cl_len[i];
    }
  }
  u32 bytes_needed = 16u + 4u * n_cl + 4u * total_lits;
  if (bytes_needed > max_inv) return 0u;
  pdr::wr32_le(out, 0u, pdr::INV1_MAGIC);
  pdr::wr32_le(out, 4u, pdr::INV1_VERSION);
  pdr::wr32_le(out, 8u, cx->prop);
  pdr::wr32_le(out, 12u, n_cl);
  u32 pos = 16u;
  for (u32 i = 0u; i < cx->pdr_ncl; ++i) {
    u16 lvl = cx->pdr_cl_lvl[i];
    if (lvl == pdr::FRAME_DEAD || lvl < min_lvl) continue;
    u32 len = cx->pdr_cl_len[i];
    const u16* cl = &cx->pdr_cl_lits[cx->pdr_cl_off[i]];
    pdr::wr32_le(out, pos, len);
    pos += 4u;
    for (u32 j = 0u; j < len; ++j) {
      pdr::wr32_le(out, pos, static_cast<u32>(cl[j]));
      pos += 4u;
    }
  }
  return pos;
}

// 33. Top-level iterative IC3/PDR loop
u32 pdr_run_pdr(PdrCtx* cx, u8* inv_out, u32 max_inv) {
  cx->pdr_ncl = 0u;
  cx->pdr_lit_used = 0u;
  cx->ob_cnt = 0u;
  cx->ob_lit_used = 0u;
  cx->total_confl = 0u;
  cx->step_budget = pdr::MAX_PDR_STEPS;

  pdr_sat_init_base(cx);
  if (cx->unsat_root) return pdr_emit_inv1(cx, 1u, inv_out, max_inv);
  u16 bad_lit = static_cast<u16>(cx->bad[cx->prop]);
  if (bad_lit == 0u) return pdr_emit_inv1(cx, 1u, inv_out, max_inv);

  cx->assumps[0] = static_cast<u16>(2u * cx->act_init);
  cx->assumps[1] = bad_lit;
  if (pdr_sat_solve(cx, 2u) != 0) return 0u;

  for (u32 k = 1u; k + 1u < pdr::MAX_FRAMES; ++k) {
    while (true) {
      if (cx->step_budget == 0u) return 0u;
      --cx->step_budget;
      pdr_sat_ensure_room(cx);
      cx->assumps[0] = static_cast<u16>(2u * (cx->act_frame_base + k - 1u));
      cx->assumps[1] = bad_lit;
      i32 rb = pdr_sat_solve(cx, 2u);
      if (rb < 0) return 0u;
      if (rb == 0) break;
      u32 s0_len = pdr_extract_predecessor(cx, nullptr, 0u, cx->cube_a);
      if (!pdr_cube_blocks_init(cx, cx->cube_a, s0_len)) return 0u;
      cx->ob_cnt = 0u;
      cx->ob_lit_used = 0u;
      if (!pdr_ob_push(cx, cx->cube_a, s0_len, k)) return 0u;
      if (pdr_block_obligations(cx, k) != 1) return 0u;
    }
    u32 fix = pdr_propagate_frames(cx, k);
    if (fix == 0xFFFFu) return 0u;
    if (fix > 0u) return pdr_emit_inv1(cx, fix, inv_out, max_inv);
  }
  return 0u;
}

#ifdef PDR_NATIVE_HOST
u32 pdr_native_solve(const u8* aig_buf, u32 aig_len,
                     u8* inv_out, u32 max_inv, PdrCtx* cx) {
  u32 prop = max_inv >> 24u;
  u32 cap = max_inv & 0x00FFFFFFu;
  if (!pdr_parse_hdr_latches(cx, aig_buf, aig_len, prop)) return 0u;
  if (!pdr_parse_props_ands(cx, aig_buf, aig_len)) return 0u;
  return pdr_run_pdr(cx, inv_out, cap);
}
#else
// 34. Exported Wasm32 entrypoint: synthesize INV1 inductive invariant for raw AIGER 1.9 bytes
u32 pdr_wasm_solve(u32 aig_off, u32 aig_len, u32 inv_off, u32 max_inv) {
  u32 mem_bytes = static_cast<u32>(__builtin_wasm_memory_size(0)) << 16u;
  u32 prop = max_inv >> 24u;
  u32 cap = max_inv & 0x00FFFFFFu;
  if (aig_off > mem_bytes || aig_len > mem_bytes - aig_off) return 0u;
  if (inv_off > mem_bytes || cap > mem_bytes - inv_off) return 0u;
  u32 work_off = (inv_off + cap + 15u) & ~15u;
  u32 ctx_sz = static_cast<u32>(sizeof(PdrCtx));
  if (work_off < inv_off || work_off > mem_bytes || ctx_sz > mem_bytes - work_off) {
    return 0u;
  }
  const u8* aig_ptr = reinterpret_cast<const u8*>(aig_off);
  u8* inv_ptr = reinterpret_cast<u8*>(inv_off);
  PdrCtx* cx = reinterpret_cast<PdrCtx*>(work_off);
  if (!pdr_parse_hdr_latches(cx, aig_ptr, aig_len, prop)) return 0u;
  if (!pdr_parse_props_ands(cx, aig_ptr, aig_len)) return 0u;
  return pdr_run_pdr(cx, inv_ptr, cap);
}
#endif

}  // extern "C"
