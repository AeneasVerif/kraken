/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Bitblast.Src.Header
public import LeanQbe.T.Examples.Bitblast.Src.Validate
import LeanQbe.T.Examples.Bitblast.Src.HeaderElab
meta import LeanQbe.T.Examples.Bitblast.Src.Header

/-!
# Direct C0 `BVP1` Word-Level Algebraic/Bitwise Rewriter & KnownBits Pass (`Rewrite.Program`)

Implements `bvp1_rewrite_bytes(in_ptr, in_len, out_ptr, out_cap, work_ptr, work_cap) -> u64`
in pure acyclic C0 (`<= 6` GPR args everywhere, `0` externs):
1. Structural `BVP1` validation (`rw_validate`).
2. Bottom-up DAG rewriting with 1-slot structural hash-consing and commutative canonicalization.
3. Sound 64-bit KnownBits `(known0, known1)` abstract interpretation (`const`, `not`, `and`, `or`,
   `xor`, exact monotone-carry `add`, `extract`, `append`, `mul` trailing zeros) with automatic
   constant folding, bit-mask absorption, and `eq`/`ult`/`getLsbD` refutation/folding.
4. `75+` Bitwuzla/Boolector rewrite rules: algebraic/bitwise identities & annihilators, double
   not/negation, `x - x -> 0`, constant reassociation, pow2 `mul`/`udiv`/`umod` zero-gate
   `append`/`extract` strength reduction, constant-shift elimination, `extract`/`append` pushdown,
   truncating `extract(0, len, mul)`, equality cancellation (`+`, `^`, `~`), odd-constant
   64-bit Newton-Raphson modular-inverse cancellation (`c * x == d`, `c * x == c * y`), and full
   boolean/`ite` simplification.
5. Backward-reachability DCE compaction (`rw_dce_pack`) eliminating dead nodes before bitblasting.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Rewrite.Program

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src

@[expose] public section

bitblast_c0! bvp1_rw "
#include \"bitblast_internal.h\"

#define RW_ERR          0xFFFFFFFFu
#define RW_ST_IN_PTR    0ULL
#define RW_ST_IN_NVARS  1ULL
#define RW_ST_IN_NNODES 2ULL
#define RW_ST_IN_NCW    3ULL
#define RW_ST_IN_ROOT   4ULL
#define RW_ST_OUT_CW    5ULL
#define RW_ST_OUT_ND    6ULL
#define RW_ST_OK0       7ULL
#define RW_ST_OK1       8ULL
#define RW_ST_HT        9ULL
#define RW_ST_MAP       10ULL
#define RW_ST_OUT_NC    11ULL
#define RW_ST_OUT_NCCAP 12ULL
#define RW_ST_OUT_NN    13ULL
#define RW_ST_OUT_NNCAP 14ULL
#define RW_ST_HT_MASK   15ULL

extern bool bv_validate(u64 prog_ptr, u64 prog_len);

u32 rw_rd32(u64 ptr, u64 idx) {
  u8 *p = (u8 *)(ptr + (idx << 2));
  u32 b0 = (u32)p[0];
  u32 b1 = (u32)p[1];
  u32 b2 = (u32)p[2];
  u32 b3 = (u32)p[3];
  return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
}

void rw_wr32(u64 ptr, u64 idx, u32 v) {
  u8 *p = (u8 *)(ptr + (idx << 2));
  p[0] = (u8)(v & 255u);
  p[1] = (u8)((v >> 8) & 255u);
  p[2] = (u8)((v >> 16) & 255u);
  p[3] = (u8)((v >> 24) & 255u);
}

u64 rw_mask64(u32 w) {
  if (w == 0u) { return 0ULL; }
  if (w >= 64u) { return 0xFFFFFFFFFFFFFFFFULL; }
  return (1ULL << (u64)w) - 1ULL;
}

u64 rw_mod_inv64(u64 a) {
  u64 inv = 1ULL;
  inv = inv * (2ULL - a * inv);
  inv = inv * (2ULL - a * inv);
  inv = inv * (2ULL - a * inv);
  inv = inv * (2ULL - a * inv);
  inv = inv * (2ULL - a * inv);
  inv = inv * (2ULL - a * inv);
  return inv;
}

bool rw_is_pow2(u64 x) {
  return x != 0ULL && (x & (x - 1ULL)) == 0ULL;
}

u32 rw_ctz64(u64 x) {
  if (x == 0ULL) { return 64u; }
  u32 c = 0u;
  while ((x & 1ULL) == 0ULL) {
    x = x >> 1;
    c = c + 1u;
  }
  return c;
}

u64 rw_rotl64(u64 x, u32 w, u32 n) {
  if (w == 0u) { return 0ULL; }
  u64 m = rw_mask64(w);
  u64 v = x & m;
  u32 r = n % w;
  if (r == 0u) { return v; }
  return ((v << (u64)r) | (v >> (u64)(w - r))) & m;
}

u64 rw_rotr64(u64 x, u32 w, u32 n) {
  if (w == 0u) { return 0ULL; }
  u64 m = rw_mask64(w);
  u64 v = x & m;
  u32 r = n % w;
  if (r == 0u) { return v; }
  return ((v >> (u64)r) | (v << (u64)(w - r))) & m;
}

u64 rw_ashr64(u64 x, u32 w, u64 s) {
  if (w == 0u) { return 0ULL; }
  u64 m = rw_mask64(w);
  u64 v = x & m;
  u64 sign = (v >> (u64)(w - 1u)) & 1ULL;
  if (s >= (u64)w) { return (sign != 0ULL) ? m : 0ULL; }
  u64 res = v >> s;
  if (sign != 0ULL && s > 0ULL) { res = res | ((m << ((u64)w - s)) & m); }
  return res;
}

u64 rw_rev64(u64 x, u32 w) {
  u64 v = x & rw_mask64(w);
  u64 r = 0ULL;
  u32 i = 0u;
  while (i < w) {
    if (((v >> (u64)i) & 1ULL) != 0ULL) { r = r | (1ULL << (u64)(w - 1u - i)); }
    i = i + 1u;
  }
  return r;
}

u64 rw_clz64(u64 x, u32 w) {
  if (w == 0u) { return 0ULL; }
  u64 m = rw_mask64(w);
  u64 v = x & m;
  u64 c = 0ULL;
  u32 bit = w;
  while (bit > 0u) {
    bit = bit - 1u;
    if (((v >> (u64)bit) & 1ULL) != 0ULL) { return c & m; }
    c = c + 1ULL;
  }
  return c & m;
}

u64 rw_cpop64(u64 x, u32 w) {
  u64 m = rw_mask64(w);
  u64 v = x & m;
  u64 c = 0ULL;
  u32 i = 0u;
  while (i < w) {
    c = c + ((v >> (u64)i) & 1ULL);
    i = i + 1u;
  }
  return c & m;
}

u64 rw_kb_add_k0(u32 w, u64 k0a, u64 k1a, u64 k0b, u64 k1b) {
  u64 m = rw_mask64(w);
  u64 minA = k1a & m;
  u64 minB = k1b & m;
  u64 maxA = (~k0a) & m;
  u64 maxB = (~k0b) & m;
  u64 cMin = ((minA ^ minB) ^ (minA + minB)) & m;
  u64 cMax = ((maxA ^ maxB) ^ (maxA + maxB)) & m;
  u64 ck0 = (~cMax) & m;
  u64 ck1 = cMin;
  u64 x0 = ((k0a & k0b) | (k1a & k1b)) & m;
  u64 x1 = ((k0a & k1b) | (k1a & k0b)) & m;
  return ((x0 & ck0) | (x1 & ck1)) & m;
}

u64 rw_kb_add_k1(u32 w, u64 k0a, u64 k1a, u64 k0b, u64 k1b) {
  u64 m = rw_mask64(w);
  u64 minA = k1a & m;
  u64 minB = k1b & m;
  u64 maxA = (~k0a) & m;
  u64 maxB = (~k0b) & m;
  u64 cMin = ((minA ^ minB) ^ (minA + minB)) & m;
  u64 cMax = ((maxA ^ maxB) ^ (maxA + maxB)) & m;
  u64 ck0 = (~cMax) & m;
  u64 ck1 = cMin;
  u64 x0 = ((k0a & k0b) | (k1a & k1b)) & m;
  u64 x1 = ((k0a & k1b) | (k1a & k0b)) & m;
  return ((x0 & ck1) | (x1 & ck0)) & m;
}

bool rw_is_const(u64 *st, u32 idx, u32 w) {
  if (w > 64u) { return false; }
  u64 m = rw_mask64(w);
  u64 k0 = ((u64 *)st[RW_ST_OK0])[idx];
  u64 k1 = ((u64 *)st[RW_ST_OK1])[idx];
  return ((k0 | k1) & m) == m;
}

u32 rw_emit_raw(u64 *st, u32 op, u32 w, u32 a, u32 b, u32 c) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 nn = st[RW_ST_OUT_NN];
  u64 hmask = st[RW_ST_HT_MASK];
  u64 slot = 0ULL;
  if (hmask > 0ULL) {
    u64 hv = ((u64)op * 2654435761ULL) ^ ((u64)w * 2246822519ULL) ^
             ((u64)a * 3266489917ULL) ^ ((u64)b * 668265263ULL) ^
             ((u64)c * 374761393ULL);
    slot = hv & hmask;
    u32 *ht = (u32 *)st[RW_ST_HT];
    u32 ent = ht[slot];
    if (ent > 0u) {
      u64 hidx = (u64)(ent - 1u);
      if (hidx < nn) {
        u64 hb = hidx * 5ULL;
        if (nd[hb] == op && nd[hb + 1ULL] == w && nd[hb + 2ULL] == a &&
            nd[hb + 3ULL] == b && nd[hb + 4ULL] == c) {
          return (u32)hidx;
        }
      }
    }
  }
  if (nn >= st[RW_ST_OUT_NNCAP]) { return RW_ERR; }
  u64 base = nn * 5ULL;
  nd[base] = op;
  nd[base + 1ULL] = w;
  nd[base + 2ULL] = a;
  nd[base + 3ULL] = b;
  nd[base + 4ULL] = c;
  ((u64 *)st[RW_ST_OK0])[nn] = 0ULL;
  ((u64 *)st[RW_ST_OK1])[nn] = 0ULL;
  st[RW_ST_OUT_NN] = nn + 1ULL;
  if (hmask > 0ULL) {
    ((u32 *)st[RW_ST_HT])[slot] = (u32)(nn + 1ULL);
  }
  return (u32)nn;
}

u32 rw_emit_const64(u64 *st, u32 w, u64 val) {
  if (w > 64u) { return RW_ERR; }
  u64 m = rw_mask64(w);
  u64 v = val & m;
  u64 nw = ((u64)w + 31ULL) >> 5;
  u64 nc = st[RW_ST_OUT_NC];
  if (nc + nw > st[RW_ST_OUT_NCCAP]) { return RW_ERR; }
  u32 *cw = (u32 *)st[RW_ST_OUT_CW];
  if (nw >= 1ULL) { cw[nc] = (u32)(v & 0xFFFFFFFFULL); }
  if (nw >= 2ULL) { cw[nc + 1ULL] = (u32)(v >> 32); }
  st[RW_ST_OUT_NC] = nc + nw;
  u32 idx = rw_emit_raw(st, BV_OP_CONST, w, (u32)nc, 0u, 0u);
  if (idx == RW_ERR) { return RW_ERR; }
  ((u64 *)st[RW_ST_OK0])[idx] = (~v) & m;
  ((u64 *)st[RW_ST_OK1])[idx] = v;
  return idx;
}

u32 rw_emit_bconst(u64 *st, u32 bv) {
  return rw_emit_raw(st, BV_OP_BCONST, 1u, bv & 1u, 0u, 0u);
}

u32 rw_finish_bv(u64 *st, u32 idx, u32 w, u64 k0, u64 k1) {
  if (idx == RW_ERR) { return RW_ERR; }
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    u64 *ok0 = (u64 *)st[RW_ST_OK0];
    u64 *ok1 = (u64 *)st[RW_ST_OK1];
    u64 z = (ok0[idx] | k0) & m;
    u64 o = (ok1[idx] | k1) & m;
    if (((z | o) & m) == m) {
      return rw_emit_const64(st, w, o);
    }
    ok0[idx] = z;
    ok1[idx] = o;
  }
  return idx;
}

bool rw_is_neg_of(u64 *st, u32 u, u32 x, u32 w) {
  if (w > 64u) { return false; }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ub = (u64)u * 5ULL;
  if (nd[ub] != BV_OP_ADD) { return false; }
  u32 ua = nd[ub + 2ULL];
  u32 ubb = nd[ub + 3ULL];
  u64 m = rw_mask64(w);
  u64 one = 1ULL & m;
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  if (nd[(u64)ua * 5ULL] == BV_OP_NOT && nd[(u64)ua * 5ULL + 2ULL] == x &&
      rw_is_const(st, ubb, w) && (ok1[ubb] & m) == one) {
    return true;
  }
  if (nd[(u64)ubb * 5ULL] == BV_OP_NOT && nd[(u64)ubb * 5ULL + 2ULL] == x &&
      rw_is_const(st, ua, w) && (ok1[ua] & m) == one) {
    return true;
  }
  return false;
}

u32 rw_opt_not(u64 *st, u32 w, u32 a) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  if (nd[(u64)a * 5ULL] == BV_OP_NOT) { return nd[(u64)a * 5ULL + 2ULL]; }
  u64 k0 = 0ULL;
  u64 k1 = 0ULL;
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    k0 = ((u64 *)st[RW_ST_OK1])[a] & m;
    k1 = ((u64 *)st[RW_ST_OK0])[a] & m;
    if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
  }
  u32 idx = rw_emit_raw(st, BV_OP_NOT, w, a, 0u, 0u);
  return rw_finish_bv(st, idx, w, k0, k1);
}

u32 rw_opt_and(u64 *st, u32 w, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  if (a == b) { return a; }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  u64 bb = (u64)b * 5ULL;
  if (w <= 64u) {
    if ((nd[ab] == BV_OP_NOT && nd[ab + 2ULL] == b) ||
        (nd[bb] == BV_OP_NOT && nd[bb + 2ULL] == a)) {
      return rw_emit_const64(st, w, 0ULL);
    }
  }
  if (nd[bb] == BV_OP_OR && (nd[bb + 2ULL] == a || nd[bb + 3ULL] == a)) { return a; }
  if (nd[ab] == BV_OP_OR && (nd[ab + 2ULL] == b || nd[ab + 3ULL] == b)) { return b; }
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  u64 k0 = 0ULL;
  u64 k1 = 0ULL;
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    k0 = (ok0[a] | ok0[b]) & m;
    k1 = (ok1[a] & ok1[b]) & m;
    if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
    if (rw_is_const(st, b, w)) {
      u64 cb = ok1[b] & m;
      if (((cb | ok0[a]) & m) == m) { return a; }
      if (nd[ab] == BV_OP_AND && rw_is_const(st, nd[ab + 3ULL], w)) {
        u64 c1 = ok1[nd[ab + 3ULL]] & m;
        u32 nc = rw_emit_const64(st, w, c1 & cb);
        if (nc == RW_ERR) { return RW_ERR; }
        u32 x = nd[ab + 2ULL];
        u32 idx = rw_emit_raw(st, BV_OP_AND, w, x, nc, 0u);
        return rw_finish_bv(st, idx, w, k0, k1);
      }
    }
    if (rw_is_const(st, a, w)) {
      u64 ca = ok1[a] & m;
      if (((ca | ok0[b]) & m) == m) { return b; }
    }
  }
  u32 idx = rw_emit_raw(st, BV_OP_AND, w, a, b, 0u);
  return rw_finish_bv(st, idx, w, k0, k1);
}

u32 rw_opt_or(u64 *st, u32 w, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  if (a == b) { return a; }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  u64 bb = (u64)b * 5ULL;
  if (w <= 64u) {
    if ((nd[ab] == BV_OP_NOT && nd[ab + 2ULL] == b) ||
        (nd[bb] == BV_OP_NOT && nd[bb + 2ULL] == a)) {
      return rw_emit_const64(st, w, rw_mask64(w));
    }
  }
  if (nd[bb] == BV_OP_AND && (nd[bb + 2ULL] == a || nd[bb + 3ULL] == a)) { return a; }
  if (nd[ab] == BV_OP_AND && (nd[ab + 2ULL] == b || nd[ab + 3ULL] == b)) { return b; }
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  u64 k0 = 0ULL;
  u64 k1 = 0ULL;
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    k0 = (ok0[a] & ok0[b]) & m;
    k1 = (ok1[a] | ok1[b]) & m;
    if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
    if (rw_is_const(st, b, w)) {
      u64 cb = ok1[b] & m;
      if (((cb & (~ok1[a])) & m) == 0ULL) { return a; }
      if (nd[ab] == BV_OP_OR && rw_is_const(st, nd[ab + 3ULL], w)) {
        u64 c1 = ok1[nd[ab + 3ULL]] & m;
        u32 nc = rw_emit_const64(st, w, c1 | cb);
        if (nc == RW_ERR) { return RW_ERR; }
        u32 x = nd[ab + 2ULL];
        u32 idx = rw_emit_raw(st, BV_OP_OR, w, x, nc, 0u);
        return rw_finish_bv(st, idx, w, k0, k1);
      }
    }
    if (rw_is_const(st, a, w)) {
      u64 ca = ok1[a] & m;
      if (((ca & (~ok1[b])) & m) == 0ULL) { return b; }
    }
  }
  u32 idx = rw_emit_raw(st, BV_OP_OR, w, a, b, 0u);
  return rw_finish_bv(st, idx, w, k0, k1);
}

u32 rw_opt_xor(u64 *st, u32 w, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  if (w <= 64u && a == b) { return rw_emit_const64(st, w, 0ULL); }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  u64 bb = (u64)b * 5ULL;
  if (w <= 64u) {
    if ((nd[ab] == BV_OP_NOT && nd[ab + 2ULL] == b) ||
        (nd[bb] == BV_OP_NOT && nd[bb + 2ULL] == a)) {
      return rw_emit_const64(st, w, rw_mask64(w));
    }
  }
  if (nd[ab] == BV_OP_XOR) {
    if (nd[ab + 2ULL] == b) { return nd[ab + 3ULL]; }
    if (nd[ab + 3ULL] == b) { return nd[ab + 2ULL]; }
  }
  if (nd[bb] == BV_OP_XOR) {
    if (nd[bb + 2ULL] == a) { return nd[bb + 3ULL]; }
    if (nd[bb + 3ULL] == a) { return nd[bb + 2ULL]; }
  }
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  u64 k0 = 0ULL;
  u64 k1 = 0ULL;
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    k0 = ((ok0[a] & ok0[b]) | (ok1[a] & ok1[b])) & m;
    k1 = ((ok0[a] & ok1[b]) | (ok1[a] & ok0[b])) & m;
    if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
    if (rw_is_const(st, b, w)) {
      u64 cb = ok1[b] & m;
      if (cb == 0ULL) { return a; }
      if (cb == m) { return rw_opt_not(st, w, a); }
    }
    if (rw_is_const(st, a, w)) {
      u64 ca = ok1[a] & m;
      if (ca == 0ULL) { return b; }
      if (ca == m) { return rw_opt_not(st, w, b); }
    }
  }
  u32 idx = rw_emit_raw(st, BV_OP_XOR, w, a, b, 0u);
  return rw_finish_bv(st, idx, w, k0, k1);
}

u32 rw_opt_add(u64 *st, u32 w, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  u64 bb = (u64)b * 5ULL;
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  u64 k0 = 0ULL;
  u64 k1 = 0ULL;
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    k0 = rw_kb_add_k0(w, ok0[a], ok1[a], ok0[b], ok1[b]);
    k1 = rw_kb_add_k1(w, ok0[a], ok1[a], ok0[b], ok1[b]);
    if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
    if (rw_is_const(st, a, w) && (ok1[a] & m) == 0ULL) { return b; }
    if (rw_is_const(st, b, w) && (ok1[b] & m) == 0ULL) { return a; }
    if ((nd[ab] == BV_OP_NOT && nd[ab + 2ULL] == b) ||
        (nd[bb] == BV_OP_NOT && nd[bb + 2ULL] == a)) {
      return rw_emit_const64(st, w, m);
    }
    if (rw_is_neg_of(st, a, b, w) || rw_is_neg_of(st, b, a, w)) {
      return rw_emit_const64(st, w, 0ULL);
    }
    /* Double negation: (~(~x + 1)) + 1 -> x */
    u64 one = 1ULL & m;
    if (nd[ab] == BV_OP_NOT && rw_is_const(st, b, w) && (ok1[b] & m) == one) {
      u32 inner = nd[ab + 2ULL];
      if (nd[(u64)inner * 5ULL] == BV_OP_ADD) {
        u32 ia = nd[(u64)inner * 5ULL + 2ULL];
        u32 ib = nd[(u64)inner * 5ULL + 3ULL];
        if (nd[(u64)ia * 5ULL] == BV_OP_NOT && rw_is_const(st, ib, w) && (ok1[ib] & m) == one) {
          return nd[(u64)ia * 5ULL + 2ULL];
        }
        if (nd[(u64)ib * 5ULL] == BV_OP_NOT && rw_is_const(st, ia, w) && (ok1[ia] & m) == one) {
          return nd[(u64)ib * 5ULL + 2ULL];
        }
      }
    }
    if (nd[bb] == BV_OP_NOT && rw_is_const(st, a, w) && (ok1[a] & m) == one) {
      u32 inner = nd[bb + 2ULL];
      if (nd[(u64)inner * 5ULL] == BV_OP_ADD) {
        u32 ia = nd[(u64)inner * 5ULL + 2ULL];
        u32 ib = nd[(u64)inner * 5ULL + 3ULL];
        if (nd[(u64)ia * 5ULL] == BV_OP_NOT && rw_is_const(st, ib, w) && (ok1[ib] & m) == one) {
          return nd[(u64)ia * 5ULL + 2ULL];
        }
        if (nd[(u64)ib * 5ULL] == BV_OP_NOT && rw_is_const(st, ia, w) && (ok1[ia] & m) == one) {
          return nd[(u64)ib * 5ULL + 2ULL];
        }
      }
    }
  }
  u32 idx = rw_emit_raw(st, BV_OP_ADD, w, a, b, 0u);
  return rw_finish_bv(st, idx, w, k0, k1);
}

u32 rw_opt_mul(u64 *st, u32 w, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  u64 k0 = 0ULL;
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    bool ac = rw_is_const(st, a, w);
    bool bc = rw_is_const(st, b, w);
    if (ac && bc) {
      return rw_emit_const64(st, w, ((ok1[a] & m) * (ok1[b] & m)) & m);
    }
    if (ac) { u32 t = a; a = b; b = t; bc = true; }
    if (bc) {
      u64 cb = ok1[b] & m;
      if (cb == 0ULL) { return rw_emit_const64(st, w, 0ULL); }
      if (cb == 1ULL) { return a; }
      if (cb == m && w >= 2u) {
        u32 na = rw_opt_not(st, w, a);
        u32 c1 = rw_emit_const64(st, w, 1ULL);
        if (na == RW_ERR || c1 == RW_ERR) { return RW_ERR; }
        return rw_opt_add(st, w, na, c1);
      }
      if (rw_is_pow2(cb)) {
        u32 k = rw_ctz64(cb);
        if (k > 0u && k < w) {
          u32 hi = rw_emit_raw(st, BV_OP_EXTRACT, w - k, 0u, a, 0u);
          u32 lo = rw_emit_const64(st, k, 0ULL);
          if (hi == RW_ERR || lo == RW_ERR) { return RW_ERR; }
          u32 idx = rw_emit_raw(st, BV_OP_APPEND, w, hi, lo, 0u);
          return rw_finish_bv(st, idx, w, rw_mask64(k), 0ULL);
        }
      }
    }
    u32 tza = rw_ctz64((~ok0[a]) & m);
    u32 tzb = rw_ctz64((~ok0[b]) & m);
    u32 tz = tza + tzb;
    if (tz > w) { tz = w; }
    if (tz > 0u) { k0 = rw_mask64(tz); }
  }
  u32 idx = rw_emit_raw(st, BV_OP_MUL, w, a, b, 0u);
  return rw_finish_bv(st, idx, w, k0, 0ULL);
}

u32 rw_opt_divmod(u64 *st, u32 op, u32 w, u32 a, u32 b) {
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    bool ac = rw_is_const(st, a, w);
    bool bc = rw_is_const(st, b, w);
    if (ac && bc) {
      u64 va = ok1[a] & m;
      u64 vb = ok1[b] & m;
      if (op == BV_OP_UDIV) { return rw_emit_const64(st, w, (vb == 0ULL) ? 0ULL : (va / vb)); }
      return rw_emit_const64(st, w, (vb == 0ULL) ? va : (va % vb));
    }
    if (ac && (ok1[a] & m) == 0ULL) { return rw_emit_const64(st, w, 0ULL); }
    if (op == BV_OP_UMOD && a == b) { return rw_emit_const64(st, w, 0ULL); }
    if (bc) {
      u64 cb = ok1[b] & m;
      if (cb == 0ULL) {
        return (op == BV_OP_UDIV) ? rw_emit_const64(st, w, 0ULL) : a;
      }
      if (cb == 1ULL) {
        return (op == BV_OP_UDIV) ? a : rw_emit_const64(st, w, 0ULL);
      }
      if (rw_is_pow2(cb)) {
        u32 k = rw_ctz64(cb);
        if (k > 0u && k < w) {
          if (op == BV_OP_UDIV) {
            u32 hi = rw_emit_const64(st, k, 0ULL);
            u32 lo = rw_emit_raw(st, BV_OP_EXTRACT, w - k, k, a, 0u);
            if (hi == RW_ERR || lo == RW_ERR) { return RW_ERR; }
            u32 idx = rw_emit_raw(st, BV_OP_APPEND, w, hi, lo, 0u);
            return rw_finish_bv(st, idx, w, (~rw_mask64(w - k)) & m, 0ULL);
          } else {
            u32 hi = rw_emit_const64(st, w - k, 0ULL);
            u32 lo = rw_emit_raw(st, BV_OP_EXTRACT, k, 0u, a, 0u);
            if (hi == RW_ERR || lo == RW_ERR) { return RW_ERR; }
            u32 idx = rw_emit_raw(st, BV_OP_APPEND, w, hi, lo, 0u);
            return rw_finish_bv(st, idx, w, (~rw_mask64(k)) & m, 0ULL);
          }
        }
      }
    }
  }
  return rw_emit_raw(st, op, w, a, b, 0u);
}

u32 rw_opt_shift_un(u64 *st, u32 op, u32 w, u32 a, u32 b) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  if (op == BV_OP_REVERSE && nd[(u64)a * 5ULL] == BV_OP_REVERSE) {
    return nd[(u64)a * 5ULL + 2ULL];
  }
  if ((op == BV_OP_ROTL || op == BV_OP_ROTR) && (w == 0u || (b % w) == 0u)) { return a; }
  if (op == BV_OP_ASHRC && b == 0u) { return a; }
  if (w <= 64u) {
    u64 m = rw_mask64(w);
    bool ac = rw_is_const(st, a, w);
    if (op <= BV_OP_CPOP && ac) {
      u64 va = ok1[a] & m;
      if (op == BV_OP_ROTL) { return rw_emit_const64(st, w, rw_rotl64(va, w, b)); }
      if (op == BV_OP_ROTR) { return rw_emit_const64(st, w, rw_rotr64(va, w, b)); }
      if (op == BV_OP_ASHRC) { return rw_emit_const64(st, w, rw_ashr64(va, w, (u64)b)); }
      if (op == BV_OP_REVERSE) { return rw_emit_const64(st, w, rw_rev64(va, w)); }
      if (op == BV_OP_CLZ) { return rw_emit_const64(st, w, rw_clz64(va, w)); }
      if (op == BV_OP_CPOP) { return rw_emit_const64(st, w, rw_cpop64(va, w)); }
    }
    if (op == BV_OP_SHL || op == BV_OP_USHR || op == BV_OP_ASHR) {
      u32 bw = nd[(u64)b * 5ULL + 1ULL];
      bool bc = (bw <= 64u) && rw_is_const(st, b, bw);
      if (ac && (ok1[a] & m) == 0ULL) { return rw_emit_const64(st, w, 0ULL); }
      if (op == BV_OP_ASHR && ac && (ok1[a] & m) == m) { return rw_emit_const64(st, w, m); }
      if (bc) {
        u64 s = ok1[b] & rw_mask64(bw);
        if (s == 0ULL) { return a; }
        if (ac) {
          u64 va = ok1[a] & m;
          if (op == BV_OP_SHL) {
            return rw_emit_const64(st, w, (s >= (u64)w) ? 0ULL : ((va << s) & m));
          }
          if (op == BV_OP_USHR) {
            return rw_emit_const64(st, w, (s >= (u64)w) ? 0ULL : ((va >> s) & m));
          }
          return rw_emit_const64(st, w, rw_ashr64(va, w, s));
        }
        if (op == BV_OP_SHL) {
          if (s >= (u64)w) { return rw_emit_const64(st, w, 0ULL); }
          u32 k = (u32)s;
          u32 hi = rw_emit_raw(st, BV_OP_EXTRACT, w - k, 0u, a, 0u);
          u32 lo = rw_emit_const64(st, k, 0ULL);
          if (hi == RW_ERR || lo == RW_ERR) { return RW_ERR; }
          u32 idx = rw_emit_raw(st, BV_OP_APPEND, w, hi, lo, 0u);
          return rw_finish_bv(st, idx, w, rw_mask64(k), 0ULL);
        }
        if (op == BV_OP_USHR) {
          if (s >= (u64)w) { return rw_emit_const64(st, w, 0ULL); }
          u32 k = (u32)s;
          u32 hi = rw_emit_const64(st, k, 0ULL);
          u32 lo = rw_emit_raw(st, BV_OP_EXTRACT, w - k, k, a, 0u);
          if (hi == RW_ERR || lo == RW_ERR) { return RW_ERR; }
          u32 idx = rw_emit_raw(st, BV_OP_APPEND, w, hi, lo, 0u);
          return rw_finish_bv(st, idx, w, (~rw_mask64(w - k)) & m, 0ULL);
        }
      }
    }
  }
  return rw_emit_raw(st, op, w, a, b, 0u);
}

u32 rw_opt_slice(u64 *st, u32 op, u32 w, u32 a, u32 b) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  if (op == BV_OP_EXTRACT) {
    u64 bb = (u64)b * 5ULL;
    u32 bop = nd[bb];
    u32 bw = nd[bb + 1ULL];
    if (a == 0u && w == bw) { return b; }
    if (a >= bw && w <= 64u) { return rw_emit_const64(st, w, 0ULL); }
    if (bop == BV_OP_EXTRACT && ((u64)a + (u64)w) <= (u64)bw) {
      u64 ns = (u64)a + (u64)nd[bb + 2ULL];
      if (ns < 0x100000000ULL) {
        a = (u32)ns;
        b = nd[bb + 3ULL];
        bb = (u64)b * 5ULL;
        bop = nd[bb];
        bw = nd[bb + 1ULL];
      }
    }
    if (bop == BV_OP_APPEND) {
      u32 hi = nd[bb + 2ULL];
      u32 lo = nd[bb + 3ULL];
      u32 low = nd[(u64)lo * 5ULL + 1ULL];
      if (((u64)a + (u64)w) <= (u64)low) {
        if (a == 0u && w == low) { return lo; }
        b = lo;
        bw = low;
      } else if (a >= low) {
        u32 ns = a - low;
        u32 hiw = nd[(u64)hi * 5ULL + 1ULL];
        if (ns == 0u && w == hiw) { return hi; }
        a = ns;
        b = hi;
        bw = hiw;
      }
    }
    if (a == 0u && w < bw && nd[(u64)b * 5ULL] == BV_OP_MUL) {
      u32 mx = nd[(u64)b * 5ULL + 2ULL];
      u32 my = nd[(u64)b * 5ULL + 3ULL];
      u32 ex = rw_emit_raw(st, BV_OP_EXTRACT, w, 0u, mx, 0u);
      u32 ey = rw_emit_raw(st, BV_OP_EXTRACT, w, 0u, my, 0u);
      if (ex == RW_ERR || ey == RW_ERR) { return RW_ERR; }
      return rw_opt_mul(st, w, ex, ey);
    }
    u64 k0 = 0ULL;
    u64 k1 = 0ULL;
    if (w <= 64u && bw <= 64u) {
      u64 m = rw_mask64(w);
      if (a >= bw) {
        return rw_emit_const64(st, w, 0ULL);
      }
      u64 bz = (a < 64u) ? (ok0[b] >> (u64)a) : 0ULL;
      u64 bo = (a < 64u) ? (ok1[b] >> (u64)a) : 0ULL;
      u32 avail = bw - a;
      if (avail < w) {
        u64 am = rw_mask64(avail);
        bz = bz | (~am);
        bo = bo & am;
      }
      k0 = bz & m;
      k1 = bo & m;
      if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
    }
    u32 idx = rw_emit_raw(st, BV_OP_EXTRACT, w, a, b, 0u);
    return rw_finish_bv(st, idx, w, k0, k1);
  }
  if (op == BV_OP_APPEND) {
    u32 aw = nd[(u64)a * 5ULL + 1ULL];
    u32 bw = nd[(u64)b * 5ULL + 1ULL];
    if (aw == 0u) { return b; }
    if (bw == 0u) { return a; }
    u64 k0 = 0ULL;
    u64 k1 = 0ULL;
    if (w <= 64u) {
      u64 m = rw_mask64(w);
      u64 ml = rw_mask64(bw);
      u64 mh = rw_mask64(aw);
      u64 hz = (bw < 64u) ? ((ok0[a] & mh) << (u64)bw) : 0ULL;
      u64 ho = (bw < 64u) ? ((ok1[a] & mh) << (u64)bw) : 0ULL;
      k0 = (hz | (ok0[b] & ml)) & m;
      k1 = (ho | (ok1[b] & ml)) & m;
      if (((k0 | k1) & m) == m) { return rw_emit_const64(st, w, k1); }
    }
    u32 idx = rw_emit_raw(st, BV_OP_APPEND, w, a, b, 0u);
    return rw_finish_bv(st, idx, w, k0, k1);
  }
  /* BV_OP_REPLICATE */
  if (b == 0u) { return rw_emit_const64(st, 0u, 0ULL); }
  if (b == 1u) { return a; }
  return rw_emit_raw(st, BV_OP_REPLICATE, w, a, b, 0u);
}

u32 rw_opt_eq(u64 *st, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  if (a == b) { return rw_emit_bconst(st, 1u); }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  u64 bb = (u64)b * 5ULL;
  u32 ew = nd[ab + 1ULL];
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  if (ew <= 64u) {
    u64 m = rw_mask64(ew);
    if ((((ok0[a] & ok1[b]) | (ok1[a] & ok0[b])) & m) != 0ULL) {
      return rw_emit_bconst(st, 0u);
    }
    if (rw_is_const(st, a, ew) && rw_is_const(st, b, ew)) {
      return rw_emit_bconst(st, ((ok1[a] & m) == (ok1[b] & m)) ? 1u : 0u);
    }
  }
  if (nd[ab] == BV_OP_NOT && nd[bb] == BV_OP_NOT) {
    u32 x = nd[ab + 2ULL];
    u32 y = nd[bb + 2ULL];
    if (x == y) { return rw_emit_bconst(st, 1u); }
    if (x > y) { u32 t = x; x = y; y = t; }
    return rw_emit_raw(st, BV_OP_EQ, 1u, x, y, 0u);
  }
  if ((nd[ab] == BV_OP_ADD && nd[bb] == BV_OP_ADD) ||
      (nd[ab] == BV_OP_XOR && nd[bb] == BV_OP_XOR)) {
    u32 a0 = nd[ab + 2ULL]; u32 a1 = nd[ab + 3ULL];
    u32 b0 = nd[bb + 2ULL]; u32 b1 = nd[bb + 3ULL];
    u32 x = RW_ERR; u32 y = RW_ERR;
    if (a0 == b0) { x = a1; y = b1; }
    else if (a0 == b1) { x = a1; y = b0; }
    else if (a1 == b0) { x = a0; y = b1; }
    else if (a1 == b1) { x = a0; y = b0; }
    if (x != RW_ERR) {
      if (x == y) { return rw_emit_bconst(st, 1u); }
      if (x > y) { u32 t = x; x = y; y = t; }
      return rw_emit_raw(st, BV_OP_EQ, 1u, x, y, 0u);
    }
  }
  if (ew <= 64u) {
    u64 m = rw_mask64(ew);
    /* (x + c1 == c2) -> (x == c2 - c1), (x ^ c1 == c2) -> (x == c2 ^ c1),
       (c_odd * x == c2) -> (x == c_odd^-1 * c2) */
    bool ac = rw_is_const(st, a, ew);
    bool bc = rw_is_const(st, b, ew);
    if (ac != bc) {
      u32 lhs = ac ? b : a;
      u64 c2 = ok1[ac ? a : b] & m;
      u64 lb = (u64)lhs * 5ULL;
      u32 lop = nd[lb];
      if (lop == BV_OP_ADD || lop == BV_OP_XOR || lop == BV_OP_MUL) {
        u32 l0 = nd[lb + 2ULL]; u32 l1 = nd[lb + 3ULL];
        bool l0c = rw_is_const(st, l0, ew);
        bool l1c = rw_is_const(st, l1, ew);
        if (l0c || l1c) {
          u32 x = l0c ? l1 : l0;
          u64 c1 = ok1[l0c ? l0 : l1] & m;
          if (lop == BV_OP_ADD) {
            u32 rhs = rw_emit_const64(st, ew, (c2 - c1) & m);
            if (rhs == RW_ERR) { return RW_ERR; }
            if (x > rhs) { u32 t = x; x = rhs; rhs = t; }
            return rw_emit_raw(st, BV_OP_EQ, 1u, x, rhs, 0u);
          }
          if (lop == BV_OP_XOR) {
            u32 rhs = rw_emit_const64(st, ew, (c2 ^ c1) & m);
            if (rhs == RW_ERR) { return RW_ERR; }
            if (x > rhs) { u32 t = x; x = rhs; rhs = t; }
            return rw_emit_raw(st, BV_OP_EQ, 1u, x, rhs, 0u);
          }
          if (lop == BV_OP_MUL && (c1 & 1ULL) == 1ULL) {
            u64 inv = rw_mod_inv64(c1);
            u32 rhs = rw_emit_const64(st, ew, (inv * c2) & m);
            if (rhs == RW_ERR) { return RW_ERR; }
            if (x > rhs) { u32 t = x; x = rhs; rhs = t; }
            return rw_emit_raw(st, BV_OP_EQ, 1u, x, rhs, 0u);
          }
        }
      }
    }
    /* Odd-const multiplier cancellation: (c * x == c * y) -> (x == y) */
    if (nd[ab] == BV_OP_MUL && nd[bb] == BV_OP_MUL) {
      u32 a0 = nd[ab + 2ULL]; u32 a1 = nd[ab + 3ULL];
      u32 b0 = nd[bb + 2ULL]; u32 b1 = nd[bb + 3ULL];
      u32 cm = RW_ERR; u32 x = RW_ERR; u32 y = RW_ERR;
      if (a0 == b0 && rw_is_const(st, a0, ew)) { cm = a0; x = a1; y = b1; }
      else if (a0 == b1 && rw_is_const(st, a0, ew)) { cm = a0; x = a1; y = b0; }
      else if (a1 == b0 && rw_is_const(st, a1, ew)) { cm = a1; x = a0; y = b1; }
      else if (a1 == b1 && rw_is_const(st, a1, ew)) { cm = a1; x = a0; y = b0; }
      if (cm != RW_ERR && ((ok1[cm] & m) & 1ULL) == 1ULL) {
        if (x == y) { return rw_emit_bconst(st, 1u); }
        if (x > y) { u32 t = x; x = y; y = t; }
        return rw_emit_raw(st, BV_OP_EQ, 1u, x, y, 0u);
      }
    }
  }
  return rw_emit_raw(st, BV_OP_EQ, 1u, a, b, 0u);
}

u32 rw_opt_ult_lsb(u64 *st, u32 op, u32 a, u32 b) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u32 aw = nd[(u64)a * 5ULL + 1ULL];
  u64 *ok0 = (u64 *)st[RW_ST_OK0];
  u64 *ok1 = (u64 *)st[RW_ST_OK1];
  if (op == BV_OP_ULT) {
    if (a == b) { return rw_emit_bconst(st, 0u); }
    if (aw <= 64u) {
      u64 m = rw_mask64(aw);
      u64 minA = ok1[a] & m;
      u64 maxA = (~ok0[a]) & m;
      u64 minB = ok1[b] & m;
      u64 maxB = (~ok0[b]) & m;
      if (maxA < minB) { return rw_emit_bconst(st, 1u); }
      if (minA >= maxB) { return rw_emit_bconst(st, 0u); }
      if (rw_is_const(st, a, aw) && minA == 0ULL) {
        u32 eq0 = rw_opt_eq(st, b, a);
        if (eq0 == RW_ERR) { return RW_ERR; }
        return rw_emit_raw(st, BV_OP_BNOT, 1u, eq0, 0u, 0u);
      }
    }
    return rw_emit_raw(st, BV_OP_ULT, 1u, a, b, 0u);
  }
  /* BV_OP_GETLSBD */
  if (b >= aw) { return rw_emit_bconst(st, 0u); }
  if (aw <= 64u) {
    if (((ok0[a] >> (u64)b) & 1ULL) != 0ULL) { return rw_emit_bconst(st, 0u); }
    if (((ok1[a] >> (u64)b) & 1ULL) != 0ULL) { return rw_emit_bconst(st, 1u); }
  }
  return rw_emit_raw(st, BV_OP_GETLSBD, 1u, a, b, 0u);
}

u32 rw_opt_bnot(u64 *st, u32 a) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  if (nd[ab] == BV_OP_BCONST) { return rw_emit_bconst(st, 1u - (nd[ab + 2ULL] & 1u)); }
  if (nd[ab] == BV_OP_BNOT) { return nd[ab + 2ULL]; }
  return rw_emit_raw(st, BV_OP_BNOT, 1u, a, 0u, 0u);
}

u32 rw_opt_gate(u64 *st, u32 op, u32 a, u32 b) {
  if (a > b) { u32 t = a; a = b; b = t; }
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 ab = (u64)a * 5ULL;
  u64 bb = (u64)b * 5ULL;
  bool a_is_c = (nd[ab] == BV_OP_BCONST);
  bool b_is_c = (nd[bb] == BV_OP_BCONST);
  bool comp = (nd[ab] == BV_OP_BNOT && nd[ab + 2ULL] == b) ||
              (nd[bb] == BV_OP_BNOT && nd[bb + 2ULL] == a);
  if (op == BV_OP_GATE_AND) {
    if (a == b) { return a; }
    if (comp) { return rw_emit_bconst(st, 0u); }
    if (a_is_c) { return (nd[ab + 2ULL] == 0u) ? a : b; }
    if (b_is_c) { return (nd[bb + 2ULL] == 0u) ? b : a; }
  } else if (op == BV_OP_GATE_OR) {
    if (a == b) { return a; }
    if (comp) { return rw_emit_bconst(st, 1u); }
    if (a_is_c) { return (nd[ab + 2ULL] == 1u) ? a : b; }
    if (b_is_c) { return (nd[bb + 2ULL] == 1u) ? b : a; }
  } else if (op == BV_OP_GATE_XOR) {
    if (a == b) { return rw_emit_bconst(st, 0u); }
    if (comp) { return rw_emit_bconst(st, 1u); }
    if (a_is_c) { return (nd[ab + 2ULL] == 0u) ? b : rw_opt_bnot(st, b); }
    if (b_is_c) { return (nd[bb + 2ULL] == 0u) ? a : rw_opt_bnot(st, a); }
  } else {
    /* BV_OP_GATE_BEQ */
    if (a == b) { return rw_emit_bconst(st, 1u); }
    if (comp) { return rw_emit_bconst(st, 0u); }
    if (a_is_c) { return (nd[ab + 2ULL] == 1u) ? b : rw_opt_bnot(st, b); }
    if (b_is_c) { return (nd[bb + 2ULL] == 1u) ? a : rw_opt_bnot(st, a); }
  }
  return rw_emit_raw(st, op, 1u, a, b, 0u);
}

u32 rw_opt_ite(u64 *st, u32 d, u32 l, u32 r) {
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  if (nd[(u64)d * 5ULL] == BV_OP_BNOT) {
    d = nd[(u64)d * 5ULL + 2ULL];
    u32 t = l; l = r; r = t;
  }
  if (nd[(u64)d * 5ULL] == BV_OP_BCONST) {
    return (nd[(u64)d * 5ULL + 2ULL] != 0u) ? l : r;
  }
  if (l == r) { return l; }
  bool lc = (nd[(u64)l * 5ULL] == BV_OP_BCONST);
  bool rc = (nd[(u64)r * 5ULL] == BV_OP_BCONST);
  if (lc && rc) {
    if (nd[(u64)l * 5ULL + 2ULL] == nd[(u64)r * 5ULL + 2ULL]) { return l; }
    return (nd[(u64)l * 5ULL + 2ULL] != 0u) ? d : rw_opt_bnot(st, d);
  }
  if (lc) {
    if (nd[(u64)l * 5ULL + 2ULL] != 0u) { return rw_opt_gate(st, BV_OP_GATE_OR, d, r); }
    u32 nd_d = rw_opt_bnot(st, d);
    if (nd_d == RW_ERR) { return RW_ERR; }
    return rw_opt_gate(st, BV_OP_GATE_AND, nd_d, r);
  }
  if (rc) {
    if (nd[(u64)r * 5ULL + 2ULL] == 0u) { return rw_opt_gate(st, BV_OP_GATE_AND, d, l); }
    u32 nd_d = rw_opt_bnot(st, d);
    if (nd_d == RW_ERR) { return RW_ERR; }
    return rw_opt_gate(st, BV_OP_GATE_OR, nd_d, l);
  }
  return rw_emit_raw(st, BV_OP_ITE, 1u, d, l, r);
}

u32 rw_step_node(u64 *st, u32 i) {
  u64 in_ptr = st[RW_ST_IN_PTR];
  u64 nv = st[RW_ST_IN_NVARS];
  u64 ncw = st[RW_ST_IN_NCW];
  u64 cw_off = BV_CWORDS_OFF(nv);
  u64 nd_off = BV_NODES_OFF(nv, ncw);
  u64 base = nd_off + (u64)i * 5ULL;
  u32 op = rw_rd32(in_ptr, base);
  u32 w = rw_rd32(in_ptr, base + 1ULL);
  u32 a = rw_rd32(in_ptr, base + 2ULL);
  u32 b = rw_rd32(in_ptr, base + 3ULL);
  u32 c = rw_rd32(in_ptr, base + 4ULL);
  u32 *mp = (u32 *)st[RW_ST_MAP];
  if (op == BV_OP_VAR) { return rw_emit_raw(st, BV_OP_VAR, w, a, 0u, 0u); }
  if (op == BV_OP_CONST) {
    if (w <= 64u) {
      u64 nw = ((u64)w + 31ULL) >> 5;
      u64 v = 0ULL;
      if (nw >= 1ULL) { v = (u64)rw_rd32(in_ptr, cw_off + (u64)a); }
      if (nw >= 2ULL) { v = v | ((u64)rw_rd32(in_ptr, cw_off + (u64)a + 1ULL) << 32); }
      return rw_emit_const64(st, w, v);
    }
    u64 nw = ((u64)w + 31ULL) >> 5;
    u64 nc = st[RW_ST_OUT_NC];
    if (nc + nw > st[RW_ST_OUT_NCCAP]) { return RW_ERR; }
    u32 *ocw = (u32 *)st[RW_ST_OUT_CW];
    u64 k = 0ULL;
    while (k < nw) {
      ocw[nc + k] = rw_rd32(in_ptr, cw_off + (u64)a + k);
      k = k + 1ULL;
    }
    st[RW_ST_OUT_NC] = nc + nw;
    return rw_emit_raw(st, BV_OP_CONST, w, (u32)nc, 0u, 0u);
  }
  if (op == BV_OP_EXTRACT) { return rw_opt_slice(st, BV_OP_EXTRACT, w, a, mp[b]); }
  if (op == BV_OP_AND) { return rw_opt_and(st, w, mp[a], mp[b]); }
  if (op == BV_OP_OR) { return rw_opt_or(st, w, mp[a], mp[b]); }
  if (op == BV_OP_XOR) { return rw_opt_xor(st, w, mp[a], mp[b]); }
  if (op == BV_OP_ADD) { return rw_opt_add(st, w, mp[a], mp[b]); }
  if (op == BV_OP_MUL) { return rw_opt_mul(st, w, mp[a], mp[b]); }
  if (op == BV_OP_UDIV || op == BV_OP_UMOD) { return rw_opt_divmod(st, op, w, mp[a], mp[b]); }
  if (op == BV_OP_NOT) { return rw_opt_not(st, w, mp[a]); }
  if (op <= BV_OP_CPOP) { return rw_opt_shift_un(st, op, w, mp[a], b); }
  if (op == BV_OP_APPEND) { return rw_opt_slice(st, BV_OP_APPEND, w, mp[a], mp[b]); }
  if (op == BV_OP_REPLICATE) { return rw_opt_slice(st, BV_OP_REPLICATE, w, mp[a], b); }
  if (op <= BV_OP_ASHR) { return rw_opt_shift_un(st, op, w, mp[a], mp[b]); }
  if (op == BV_OP_EQ) { return rw_opt_eq(st, mp[a], mp[b]); }
  if (op == BV_OP_ULT) { return rw_opt_ult_lsb(st, BV_OP_ULT, mp[a], mp[b]); }
  if (op == BV_OP_GETLSBD) { return rw_opt_ult_lsb(st, BV_OP_GETLSBD, mp[a], b); }
  if (op == BV_OP_BCONST) { return rw_emit_bconst(st, a); }
  if (op == BV_OP_BNOT) { return rw_opt_bnot(st, mp[a]); }
  if (op <= BV_OP_GATE_OR) { return rw_opt_gate(st, op, mp[a], mp[b]); }
  return rw_opt_ite(st, mp[a], mp[b], mp[c]);
}

u64 rw_dce_pack(u64 *st, u64 out_ptr, u64 out_cap, u32 out_root) {
  u64 nn = st[RW_ST_OUT_NN];
  if (nn == 0ULL || (u64)out_root >= nn) { return 0ULL; }
  /* Reuse ok0[0..nn) as reach[] and ok1[0..nn) as remap[] after rewriting completes. */
  u64 *reach = (u64 *)st[RW_ST_OK0];
  u64 *remap = (u64 *)st[RW_ST_OK1];
  u32 *nd = (u32 *)st[RW_ST_OUT_ND];
  u64 i = 0ULL;
  while (i < nn) {
    reach[i] = 0ULL;
    remap[i] = 0ULL;
    i = i + 1ULL;
  }
  reach[out_root] = 1ULL;
  u64 r = nn;
  while (r > 0ULL) {
    r = r - 1ULL;
    if (reach[r] != 0ULL) {
      u64 rb = r * 5ULL;
      u32 op = nd[rb];
      u32 a = nd[rb + 2ULL];
      u32 b = nd[rb + 3ULL];
      u32 c = nd[rb + 4ULL];
      if (op == BV_OP_EXTRACT) {
        reach[b] = 1ULL;
      } else if ((op >= BV_OP_AND && op <= BV_OP_UMOD) ||
                 op == BV_OP_APPEND ||
                 (op >= BV_OP_SHL && op <= BV_OP_ULT) ||
                 (op >= BV_OP_GATE_AND && op <= BV_OP_GATE_OR)) {
        reach[a] = 1ULL;
        reach[b] = 1ULL;
      } else if ((op >= BV_OP_NOT && op <= BV_OP_CPOP) ||
                 op == BV_OP_REPLICATE || op == BV_OP_GETLSBD || op == BV_OP_BNOT) {
        reach[a] = 1ULL;
      } else if (op == BV_OP_ITE) {
        reach[a] = 1ULL;
        reach[b] = 1ULL;
        reach[c] = 1ULL;
      }
    }
  }
  u64 live = 0ULL;
  i = 0ULL;
  while (i < nn) {
    if (reach[i] != 0ULL) {
      remap[i] = live;
      live = live + 1ULL;
    }
    i = i + 1ULL;
  }
  u64 nv = st[RW_ST_IN_NVARS];
  u64 nc = st[RW_ST_OUT_NC];
  u64 tot_words = 8ULL + (nv << 1) + nc + live * 5ULL;
  u64 tot_bytes = tot_words << 2;
  if (tot_bytes > out_cap || out_ptr == 0ULL || tot_bytes > 0xFFFFFFFFFFFFFFFFULL - out_ptr) {
    return 0ULL;
  }
  rw_wr32(out_ptr, 0ULL, BV_MAGIC);
  rw_wr32(out_ptr, 1ULL, BV_VERSION);
  rw_wr32(out_ptr, 2ULL, (u32)nv);
  rw_wr32(out_ptr, 3ULL, (u32)live);
  rw_wr32(out_ptr, 4ULL, (u32)nc);
  rw_wr32(out_ptr, 5ULL, (u32)remap[out_root]);
  rw_wr32(out_ptr, 6ULL, 0u);
  rw_wr32(out_ptr, 7ULL, 0u);
  u64 in_ptr = st[RW_ST_IN_PTR];
  u64 k = 0ULL;
  while (k < (nv << 1)) {
    rw_wr32(out_ptr, 8ULL + k, rw_rd32(in_ptr, 8ULL + k));
    k = k + 1ULL;
  }
  u32 *ocw = (u32 *)st[RW_ST_OUT_CW];
  u64 cw_off = 8ULL + (nv << 1);
  k = 0ULL;
  while (k < nc) {
    rw_wr32(out_ptr, cw_off + k, ocw[k]);
    k = k + 1ULL;
  }
  u64 nd_off = cw_off + nc;
  i = 0ULL;
  while (i < nn) {
    if (reach[i] != 0ULL) {
      u64 sb = i * 5ULL;
      u32 op = nd[sb];
      u32 w = nd[sb + 1ULL];
      u32 a = nd[sb + 2ULL];
      u32 b = nd[sb + 3ULL];
      u32 c = nd[sb + 4ULL];
      if (op == BV_OP_EXTRACT) {
        b = (u32)remap[b];
      } else if ((op >= BV_OP_AND && op <= BV_OP_UMOD) ||
                 op == BV_OP_APPEND ||
                 (op >= BV_OP_SHL && op <= BV_OP_ULT) ||
                 (op >= BV_OP_GATE_AND && op <= BV_OP_GATE_OR)) {
        a = (u32)remap[a];
        b = (u32)remap[b];
      } else if ((op >= BV_OP_NOT && op <= BV_OP_CPOP) ||
                 op == BV_OP_REPLICATE || op == BV_OP_GETLSBD || op == BV_OP_BNOT) {
        a = (u32)remap[a];
      } else if (op == BV_OP_ITE) {
        a = (u32)remap[a];
        b = (u32)remap[b];
        c = (u32)remap[c];
      }
      u64 db = nd_off + remap[i] * 5ULL;
      rw_wr32(out_ptr, db, op);
      rw_wr32(out_ptr, db + 1ULL, w);
      rw_wr32(out_ptr, db + 2ULL, a);
      rw_wr32(out_ptr, db + 3ULL, b);
      rw_wr32(out_ptr, db + 4ULL, c);
    }
    i = i + 1ULL;
  }
  return tot_bytes;
}

u64 bvp1_rewrite_bytes(u64 in_ptr, u64 in_len, u64 out_ptr, u64 out_cap,
                       u64 work_ptr, u64 work_cap) {
  if (!bv_validate(in_ptr, in_len)) { return 0ULL; }
  if (out_ptr == 0ULL || work_ptr == 0ULL) { return 0ULL; }
  if (work_cap > 0xFFFFFFFFFFFFFFFFULL - work_ptr) { return 0ULL; }
  u64 pad = (8ULL - (work_ptr & 7ULL)) & 7ULL;
  if (work_cap < pad + 128ULL) { return 0ULL; }
  u64 wb = work_ptr + pad;
  u64 avail = work_cap - pad;
  u32 n_vars = rw_rd32(in_ptr, 2ULL);
  u32 n_nodes = rw_rd32(in_ptr, 3ULL);
  u32 n_cwords = rw_rd32(in_ptr, 4ULL);
  u32 in_root = rw_rd32(in_ptr, 5ULL);
  /* Budget: nd_cap = 4 * n_nodes + 32, cw_cap = n_cwords + 4 * n_nodes + 32, ht = 4096. */
  u64 nd_cap = (u64)n_nodes * 4ULL + 32ULL;
  u64 cw_cap = (u64)n_cwords + (u64)n_nodes * 4ULL + 32ULL;
  if (nd_cap >= 0x0FFFFFFFULL || cw_cap >= 0x0FFFFFFFULL) { return 0ULL; }
  u64 ht_slots = 4096ULL;
  u64 cw_bytes = ((cw_cap << 2) + 7ULL) & ~7ULL;
  u64 nd_bytes = ((nd_cap * 20ULL) + 7ULL) & ~7ULL;
  u64 kb_bytes = nd_cap << 3;
  u64 ht_bytes = ht_slots << 2;
  u64 mp_bytes = (((u64)n_nodes << 2) + 7ULL) & ~7ULL;
  u64 need = 128ULL + cw_bytes + nd_bytes + kb_bytes + kb_bytes + ht_bytes + mp_bytes;
  if (need > avail) { return 0ULL; }
  u64 *st = (u64 *)wb;
  u64 p = wb + 128ULL;
  st[RW_ST_IN_PTR] = in_ptr;
  st[RW_ST_IN_NVARS] = (u64)n_vars;
  st[RW_ST_IN_NNODES] = (u64)n_nodes;
  st[RW_ST_IN_NCW] = (u64)n_cwords;
  st[RW_ST_IN_ROOT] = (u64)in_root;
  st[RW_ST_OUT_CW] = p; p = p + cw_bytes;
  st[RW_ST_OUT_ND] = p; p = p + nd_bytes;
  st[RW_ST_OK0] = p; p = p + kb_bytes;
  st[RW_ST_OK1] = p; p = p + kb_bytes;
  st[RW_ST_HT] = p; p = p + ht_bytes;
  st[RW_ST_MAP] = p;
  st[RW_ST_OUT_NC] = 0ULL;
  st[RW_ST_OUT_NCCAP] = cw_cap;
  st[RW_ST_OUT_NN] = 0ULL;
  st[RW_ST_OUT_NNCAP] = nd_cap;
  st[RW_ST_HT_MASK] = ht_slots - 1ULL;
  u32 *ht = (u32 *)st[RW_ST_HT];
  u64 hi = 0ULL;
  while (hi < ht_slots) { ht[hi] = 0u; hi = hi + 1ULL; }
  u32 *mp = (u32 *)st[RW_ST_MAP];
  u32 i = 0u;
  while (i < n_nodes) {
    u32 res = rw_step_node(st, i);
    if (res == RW_ERR) { return 0ULL; }
    mp[i] = res;
    i = i + 1u;
  }
  return rw_dce_pack(st, out_ptr, out_cap, mp[in_root]);
}
"

/-- Closed verified module for `bvp1_rewrite_bytes` (`0` externs, `0` exits). -/
def rwModule : LeanQbe.T.Module :=
  { fns := Validate.fns ++ fns, externs := [], exits := [] }

end

public section

private theorem append_wf {xs ys : List Fn}
    (hx : ∀ f ∈ xs, f.Wf) (hy : ∀ f ∈ ys, f.Wf) :
    ∀ f ∈ xs ++ ys, f.Wf := fun f hf =>
  (List.mem_append.mp hf).elim (hx f) (hy f)

theorem rwModule_wf : ∀ f ∈ rwModule.fns, f.Wf :=
  append_wf Validate.fns_wf fns_wf

end

end LeanQbe.T.Examples.Bitblast.Rewrite.Program
