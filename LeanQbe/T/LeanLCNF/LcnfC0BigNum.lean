module

public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Module
public import LeanQbe.T.Wf
meta import LeanQbe.T.Frontend.C0

/-!
# Pure C0 `Nat` & `Int` (`MPZ` / `BigNum`) Runtime (`Milestone R1`)

Self-contained, acyclic pure C0 implementation of Lean runtime `Nat` and `Int` arithmetic
(`lcnf_nat_alloc`, `lcnf_nat_slow`, `lcnf_int_op`) aligned byte-for-byte with R0's
`LcnfC0Rt` (`sizeof = 33672`, extended with trailing `LcnfC0BigNumRt` `{ base; scratch; scratch_cap;
}`)
and `lcnf_alloc` / `lcnf_dec_ref_cold` / `lcnf_panic`.

Design invariants:
- Zero `__uint128_t`, zero `malloc`/`calloc`/`free`, zero stack arrays, zero recursion.
- All temporary limb buffers reside in `rt->scratch` (`u64[rt->scratch_cap]`) with explicit bounds
  checks.
- Strictly acyclic helper decomposition (`checkAcyclic = true`), `Func.Wf` via `t_wf_reify`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T

local syntax (name := rtR1C0Cmd) "rt_r1_c0! " ident str : command

private meta def elabRtR1C0 : Lean.Elab.Command.CommandElab := fun stx => do
  let pfx : Lean.Ident := ⟨stx[1]⟩
  let src : Lean.TSyntax `str := ⟨stx[2]⟩
  if !(LeanQbe.T.Frontend.C0.getC0Headers (← Lean.getEnv)).contains "lcnf_c0_rt.h" then
    let hdrPath ← LeanQbe.T.Frontend.C0.resolveRepoFilePath "LeanQbe/T/LeanLCNF/c0/lcnf_c0_rt.h"
    let hdr ← IO.FS.readFile hdrPath
    Lean.modifyEnv fun env => LeanQbe.T.Frontend.C0.c0HeaderExt.addEntry env ("lcnf_c0_rt.h", hdr)
  LeanQbe.T.Frontend.C0.elabC0Module (some pfx.getId) src.getString
    (exits := ["lcnf_panic"]) (forceExpose := true) (emitWf := true)

attribute [local command_elab rtR1C0Cmd] elabRtR1C0

@[expose] public section

def LcnfC0BaseRt.sizeof : Nat := 33672

structure LcnfC0BigNumRt where
  base_s_large_free : BitVec 64
  base_s_ba_empty : BitVec 64
  base_s_cur : BitVec 64
  base_s_end : BitVec 64
  base_s_work : BitVec 64
  base_s_work_cap : BitVec 64
  base_s_chunks : BitVec 64
  base_s_nchunks : BitVec 64
  base_s_chunks_cap : BitVec 64
  base_s_st_allocs : BitVec 64
  base_s_st_frees : BitVec 64
  base_s_st_live : BitVec 64
  base_s_st_peak_live : BitVec 64
  base_s_st_persistent : BitVec 64
  base_s_st_reused : BitVec 64
  base_s_st_cold_decs : BitVec 64
  base_s_st_bytes : BitVec 64
  scratch : BitVec 64
  scratch_cap : BitVec 64

def LcnfC0BigNumRt.sizeof : Nat := 33688

def LcnfC0BigNumRt.At (p : BitVec 64) (s : LcnfC0BigNumRt) :
    Std.ExtHashMap (BitVec 64) UInt8 → Prop :=
  LeanQbe.T.cell (t := .bits 64) (p + 33536) s.base_s_large_free ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33544) s.base_s_ba_empty ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33552) s.base_s_cur ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33560) s.base_s_end ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33568) s.base_s_work ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33576) s.base_s_work_cap ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33584) s.base_s_chunks ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33592) s.base_s_nchunks ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33600) s.base_s_chunks_cap ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33608) s.base_s_st_allocs ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33616) s.base_s_st_frees ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33624) s.base_s_st_live ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33632) s.base_s_st_peak_live ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33640) s.base_s_st_persistent ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33648) s.base_s_st_reused ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33656) s.base_s_st_cold_decs ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33664) s.base_s_st_bytes ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33672) s.scratch ⋆
    LeanQbe.T.cell (t := .bits 64) (p + 33680) s.scratch_cap

/-! ## Pure C0 `Nat` & `Int` Kernel (`rt_r1_c0!`) -/

rt_r1_c0! rtR1 "
#include \"lcnf_c0_rt.h\"

extern void lcnf_panic(u64 rt, u64 code);
extern u64 lcnf_alloc(u64 rt, u64 sz);
extern void lcnf_dec_ref_cold(u64 rt, u64 o);

static inline u64 rt_scratch(u64 rt) {
  return ((LcnfC0BigNumRt *)rt)->scratch;
}

static inline u64 rt_scratch_cap(u64 rt) {
  return ((LcnfC0BigNumRt *)rt)->scratch_cap;
}

u64 lcnf_nat_alloc(u64 rt, u64 nlimbs) {
  if (nlimbs == 0ULL) {
    nlimbs = 1ULL;
  }
  if (nlimbs > 0x01fffffdULL) {
    lcnf_panic(rt, 1ULL);
    return 0ULL;
  }
  u64 sz = 16ULL + 8ULL * nlimbs;
  u64 cs = (sz < 65536ULL) ? sz : 0ULL;
  u64 p = lcnf_alloc(rt, sz);
  *(u64 *)p = 1ULL | (cs << 32) | (250ULL << 56);
  *(u64 *)(p + 8ULL) = nlimbs | (nlimbs << 32);
  u64 i = 0ULL;
  while (i < nlimbs) {
    ((u64 *)p)[2ULL + i] = 0ULL;
    i = i + 1ULL;
  }
  return p;
}

void bn_dec_nat(u64 rt, u64 a) {
  if ((a & 1ULL) == 0ULL) {
    u64 hdr = *(u64 *)a;
    i64 rc = (i64)(i32)(u32)hdr;
    if (rc > 1) {
      *(u64 *)a = (hdr & 0xffffffff00000000ULL) | (u64)(u32)(rc - 1);
    } else if (rc == 1) {
      lcnf_dec_ref_cold(rt, a);
    }
  }
}

u64 bn_require_scratch(u64 rt, u64 need) {
  u64 scr = rt_scratch(rt);
  u64 cap = rt_scratch_cap(rt);
  if (scr == 0ULL || need > cap) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  return scr;
}

u64 bn_trim(u64 buf, u64 n) {
  while (n > 0ULL) {
    if (((u64 *)buf)[n - 1ULL] != 0ULL) {
      break;
    }
    n = n - 1ULL;
  }
  return n;
}

void bn_copy(u64 dst, u64 src, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    ((u64 *)dst)[i] = ((u64 *)src)[i];
    i = i + 1ULL;
  }
}

void bn_zero(u64 dst, u64 n) {
  u64 i = 0ULL;
  while (i < n) {
    ((u64 *)dst)[i] = 0ULL;
    i = i + 1ULL;
  }
}

u64 bn_nat_from_limbs(u64 rt, u64 buf, u64 n) {
  n = bn_trim(buf, n);
  if (n == 0ULL) {
    return 1ULL;
  }
  if (n == 1ULL) {
    u64 v = ((u64 *)buf)[0ULL];
    if (v < (1ULL << 63)) {
      return (v << 1) | 1ULL;
    }
  }
  u64 p = lcnf_nat_alloc(rt, n);
  bn_copy(p + 16ULL, buf, n);
  return p;
}

u64 bn_int_from_limbs(u64 rt, u64 neg, u64 buf, u64 n) {
  n = bn_trim(buf, n);
  if (n == 0ULL) {
    return 1ULL;
  }
  if (n == 1ULL) {
    u64 v = ((u64 *)buf)[0ULL];
    if (neg == 0ULL) {
      if (v < (1ULL << 62)) {
        return (v << 1) | 1ULL;
      }
    } else {
      if (v <= (1ULL << 62)) {
        u64 u = 0ULL - v;
        return (u << 1) | 1ULL;
      }
    }
  }
  u64 p = lcnf_nat_alloc(rt, n);
  if (neg != 0ULL) {
    *(u64 *)p = *(u64 *)p | (1ULL << 48);
  }
  bn_copy(p + 16ULL, buf, n);
  return p;
}

u64 bn_nat_len(u64 a) {
  if ((a & 1ULL) != 0ULL) {
    return ((a >> 1) == 0ULL) ? 0ULL : 1ULL;
  }
  return *(u64 *)(a + 8ULL) >> 32;
}

u64 bn_int_len(u64 a) {
  if ((a & 1ULL) != 0ULL) {
    i64 sv = ((i64)a) >> 1;
    return (sv == 0) ? 0ULL : 1ULL;
  }
  return *(u64 *)(a + 8ULL) >> 32;
}

u64 bn_load_nat(u64 a, u64 dst) {
  if ((a & 1ULL) != 0ULL) {
    u64 v = a >> 1;
    if (v == 0ULL) {
      return 0ULL;
    }
    ((u64 *)dst)[0ULL] = v;
    return 1ULL;
  }
  u64 n = *(u64 *)(a + 8ULL) >> 32;
  bn_copy(dst, a + 16ULL, n);
  return n;
}

u64 bn_load_int(u64 a, u64 dst) {
  if ((a & 1ULL) != 0ULL) {
    i64 sv = ((i64)a) >> 1;
    if (sv == 0) {
      return 0ULL;
    }
    if (sv > 0) {
      ((u64 *)dst)[0ULL] = (u64)sv;
      return 2ULL;
    }
    ((u64 *)dst)[0ULL] = 0ULL - (u64)sv;
    return 3ULL;
  }
  u64 hdr = *(u64 *)a;
  u64 neg = (((hdr >> 48) & 0xffULL) != 0ULL) ? 1ULL : 0ULL;
  u64 n = *(u64 *)(a + 8ULL) >> 32;
  bn_copy(dst, a + 16ULL, n);
  return (n << 1) | neg;
}

i64 bn_cmp_fixed(u64 a, u64 b, u64 n) {
  u64 i = n;
  while (i > 0ULL) {
    i = i - 1ULL;
    u64 x = ((u64 *)a)[i];
    u64 y = ((u64 *)b)[i];
    if (x < y) {
      return -1;
    }
    if (x > y) {
      return 1;
    }
  }
  return 0;
}

i64 bn_cmp(u64 a, u64 na, u64 b, u64 nb) {
  na = bn_trim(a, na);
  nb = bn_trim(b, nb);
  if (na < nb) {
    return -1;
  }
  if (na > nb) {
    return 1;
  }
  return bn_cmp_fixed(a, b, na);
}

u64 bn_add(u64 a, u64 na, u64 b, u64 nb, u64 out) {
  u64 mn = na;
  u64 m = nb;
  if (na > nb) {
    mn = nb;
    m = na;
  }
  u64 mn4 = mn & 0xfffffffffffffffcULL;
  bool c = false;
  u64 i = 0ULL;
  while (i < mn4) {
    u64 s0 = 0ULL; u64 s1 = 0ULL; u64 s2 = 0ULL; u64 s3 = 0ULL;
    C0_TIE2(s0, c, c0_addc64(((u64 *)a)[i], ((u64 *)b)[i], c));
    ((u64 *)out)[i] = s0;
    C0_TIE2(s1, c, c0_addc64(((u64 *)a)[i + 1ULL], ((u64 *)b)[i + 1ULL], c));
    ((u64 *)out)[i + 1ULL] = s1;
    C0_TIE2(s2, c, c0_addc64(((u64 *)a)[i + 2ULL], ((u64 *)b)[i + 2ULL], c));
    ((u64 *)out)[i + 2ULL] = s2;
    C0_TIE2(s3, c, c0_addc64(((u64 *)a)[i + 3ULL], ((u64 *)b)[i + 3ULL], c));
    ((u64 *)out)[i + 3ULL] = s3;
    i = i + 4ULL;
  }
  while (i < m) {
    u64 x = (i < na) ? ((u64 *)a)[i] : 0ULL;
    u64 y = (i < nb) ? ((u64 *)b)[i] : 0ULL;
    u64 s = 0ULL;
    C0_TIE2(s, c, c0_addc64(x, y, c));
    ((u64 *)out)[i] = s;
    i = i + 1ULL;
  }
  ((u64 *)out)[m] = c ? 1ULL : 0ULL;
  return bn_trim(out, m + 1ULL);
}

u64 bn_add_one(u64 a, u64 na, u64 out) {
  bool c = true;
  u64 i = 0ULL;
  while (i < na) {
    u64 x = ((u64 *)a)[i];
    u64 s = 0ULL;
    C0_TIE2(s, c, c0_addc64(x, 0ULL, c));
    ((u64 *)out)[i] = s;
    i = i + 1ULL;
  }
  ((u64 *)out)[na] = c ? 1ULL : 0ULL;
  return bn_trim(out, na + 1ULL);
}

u64 bn_sub(u64 a, u64 na, u64 b, u64 nb, u64 out) {
  if (na == 0ULL) {
    return 0ULL;
  }
  u64 mn = (na < nb) ? na : nb;
  u64 mn4 = mn & 0xfffffffffffffffcULL;
  bool br = false;
  u64 i = 0ULL;
  while (i < mn4) {
    u64 d0 = 0ULL; u64 d1 = 0ULL; u64 d2 = 0ULL; u64 d3 = 0ULL;
    C0_TIE2(d0, br, c0_subb64(((u64 *)a)[i], ((u64 *)b)[i], br));
    ((u64 *)out)[i] = d0;
    C0_TIE2(d1, br, c0_subb64(((u64 *)a)[i + 1ULL], ((u64 *)b)[i + 1ULL], br));
    ((u64 *)out)[i + 1ULL] = d1;
    C0_TIE2(d2, br, c0_subb64(((u64 *)a)[i + 2ULL], ((u64 *)b)[i + 2ULL], br));
    ((u64 *)out)[i + 2ULL] = d2;
    C0_TIE2(d3, br, c0_subb64(((u64 *)a)[i + 3ULL], ((u64 *)b)[i + 3ULL], br));
    ((u64 *)out)[i + 3ULL] = d3;
    i = i + 4ULL;
  }
  while (i < na) {
    u64 x = ((u64 *)a)[i];
    u64 y = (i < nb) ? ((u64 *)b)[i] : 0ULL;
    u64 d = 0ULL;
    C0_TIE2(d, br, c0_subb64(x, y, br));
    ((u64 *)out)[i] = d;
    i = i + 1ULL;
  }
  return bn_trim(out, na);
}

u64 bn_sub_one(u64 a, u64 na, u64 out) {
  if (na == 0ULL) {
    return 0ULL;
  }
  bool br = true;
  u64 i = 0ULL;
  while (i < na) {
    u64 x = ((u64 *)a)[i];
    u64 d = 0ULL;
    C0_TIE2(d, br, c0_subb64(x, 0ULL, br));
    ((u64 *)out)[i] = d;
    i = i + 1ULL;
  }
  return bn_trim(out, na);
}

u64 bn_mul(u64 a, u64 na, u64 b, u64 nb, u64 out) {
  if (na == 0ULL || nb == 0ULL) {
    return 0ULL;
  }
  if (na == 4ULL && nb == 4ULL) {
    u64 a0 = ((u64 *)a)[0ULL];
    u64 a1 = ((u64 *)a)[1ULL];
    u64 a2 = ((u64 *)a)[2ULL];
    u64 a3 = ((u64 *)a)[3ULL];
    u64 b0 = ((u64 *)b)[0ULL];
    u64 r0 = 0ULL; u64 h0 = 0ULL; C0_TIE2(r0, h0, c0_umul128(a0, b0));
    ((u64 *)out)[0ULL] = r0;
    u64 l1 = 0ULL; u64 h1 = 0ULL; C0_TIE2(l1, h1, c0_umul128(a1, b0));
    u64 t1 = 0ULL; bool c0 = false; C0_TIE2(t1, c0, c0_addc64(h0, l1, false));
    u64 l2 = 0ULL; u64 h2 = 0ULL; C0_TIE2(l2, h2, c0_umul128(a2, b0));
    u64 t2 = 0ULL; C0_TIE2(t2, c0, c0_addc64(h1, l2, c0));
    u64 l3 = 0ULL; u64 h3 = 0ULL; C0_TIE2(l3, h3, c0_umul128(a3, b0));
    u64 t3 = 0ULL; C0_TIE2(t3, c0, c0_addc64(h2, l3, c0));
    u64 t4 = 0ULL; bool d0 = false; C0_TIE2(t4, d0, c0_addc64(h3, 0ULL, c0));

    u64 b1 = ((u64 *)b)[1ULL];
    u64 ml0 = 0ULL; u64 mh0 = 0ULL; C0_TIE2(ml0, mh0, c0_umul128(a0, b1));
    u64 r1 = 0ULL; bool cx = false; C0_TIE2(r1, cx, c0_addc64(t1, ml0, false));
    ((u64 *)out)[1ULL] = r1;
    u64 ml1 = 0ULL; u64 mh1 = 0ULL; C0_TIE2(ml1, mh1, c0_umul128(a1, b1));
    u64 q1 = 0ULL; bool ox = false; C0_TIE2(q1, ox, c0_addc64(t2, mh0, false));
    u64 u2 = 0ULL; C0_TIE2(u2, cx, c0_addc64(q1, ml1, cx));
    u64 ml2 = 0ULL; u64 mh2 = 0ULL; C0_TIE2(ml2, mh2, c0_umul128(a2, b1));
    u64 q2 = 0ULL; C0_TIE2(q2, ox, c0_addc64(t3, mh1, ox));
    u64 u3 = 0ULL; C0_TIE2(u3, cx, c0_addc64(q2, ml2, cx));
    u64 ml3 = 0ULL; u64 mh3 = 0ULL; C0_TIE2(ml3, mh3, c0_umul128(a3, b1));
    u64 q3 = 0ULL; C0_TIE2(q3, ox, c0_addc64(t4, mh2, ox));
    u64 u4 = 0ULL; C0_TIE2(u4, cx, c0_addc64(q3, ml3, cx));
    u64 q4 = 0ULL; bool dx = false; C0_TIE2(q4, dx, c0_addc64(mh3, 0ULL, ox));
    u64 u5 = 0ULL; C0_TIE2(u5, dx, c0_addc64(q4, 0ULL, cx));

    u64 b2 = ((u64 *)b)[2ULL];
    C0_TIE2(ml0, mh0, c0_umul128(a0, b2));
    u64 r2 = 0ULL; C0_TIE2(r2, cx, c0_addc64(u2, ml0, false));
    ((u64 *)out)[2ULL] = r2;
    C0_TIE2(ml1, mh1, c0_umul128(a1, b2));
    C0_TIE2(q1, ox, c0_addc64(u3, mh0, false));
    u64 v3 = 0ULL; C0_TIE2(v3, cx, c0_addc64(q1, ml1, cx));
    C0_TIE2(ml2, mh2, c0_umul128(a2, b2));
    C0_TIE2(q2, ox, c0_addc64(u4, mh1, ox));
    u64 v4 = 0ULL; C0_TIE2(v4, cx, c0_addc64(q2, ml2, cx));
    C0_TIE2(ml3, mh3, c0_umul128(a3, b2));
    C0_TIE2(q3, ox, c0_addc64(u5, mh2, ox));
    u64 v5 = 0ULL; C0_TIE2(v5, cx, c0_addc64(q3, ml3, cx));
    C0_TIE2(q4, dx, c0_addc64(mh3, 0ULL, ox));
    u64 v6 = 0ULL; C0_TIE2(v6, dx, c0_addc64(q4, 0ULL, cx));

    u64 b3 = ((u64 *)b)[3ULL];
    C0_TIE2(ml0, mh0, c0_umul128(a0, b3));
    u64 r3 = 0ULL; C0_TIE2(r3, cx, c0_addc64(v3, ml0, false));
    ((u64 *)out)[3ULL] = r3;
    C0_TIE2(ml1, mh1, c0_umul128(a1, b3));
    C0_TIE2(q1, ox, c0_addc64(v4, mh0, false));
    u64 r4 = 0ULL; C0_TIE2(r4, cx, c0_addc64(q1, ml1, cx));
    ((u64 *)out)[4ULL] = r4;
    C0_TIE2(ml2, mh2, c0_umul128(a2, b3));
    C0_TIE2(q2, ox, c0_addc64(v5, mh1, ox));
    u64 r5 = 0ULL; C0_TIE2(r5, cx, c0_addc64(q2, ml2, cx));
    ((u64 *)out)[5ULL] = r5;
    C0_TIE2(ml3, mh3, c0_umul128(a3, b3));
    C0_TIE2(q3, ox, c0_addc64(v6, mh2, ox));
    u64 r6 = 0ULL; C0_TIE2(r6, cx, c0_addc64(q3, ml3, cx));
    ((u64 *)out)[6ULL] = r6;
    C0_TIE2(q4, dx, c0_addc64(mh3, 0ULL, ox));
    u64 r7 = 0ULL; C0_TIE2(r7, dx, c0_addc64(q4, 0ULL, cx));
    ((u64 *)out)[7ULL] = r7;
    return bn_trim(out, 8ULL);
  }
  if (a == b && na == nb) {
    if (na == 1ULL) {
      u64 a0 = ((u64 *)a)[0ULL];
      u64 lo = 0ULL; u64 hi = 0ULL;
      C0_TIE2(lo, hi, c0_umul128(a0, a0));
      ((u64 *)out)[0ULL] = lo;
      ((u64 *)out)[1ULL] = hi;
      return bn_trim(out, 2ULL);
    }
    ((u64 *)out)[0ULL] = 0ULL;
    u64 m0 = ((u64 *)a)[0ULL];
    u64 src0 = a + 8ULL;
    u64 dst0 = out + 8ULL;
    u64 len0 = na - 1ULL;
    u64 len0_4 = len0 & 0xfffffffffffffffcULL;
    u64 carry0 = 0ULL;
    u64 k0 = 0ULL;
    while (k0 < len0_4) {
      u64 l0 = 0ULL; u64 h0 = 0ULL;
      C0_TIE2(l0, h0, c0_umul128(((u64 *)src0)[k0], m0));
      bool c = false; u64 s0 = 0ULL;
      C0_TIE2(s0, c, c0_addc64(l0, carry0, false));
      ((u64 *)dst0)[k0] = s0;
      u64 l1 = 0ULL; u64 h1 = 0ULL;
      C0_TIE2(l1, h1, c0_umul128(((u64 *)src0)[k0 + 1ULL], m0));
      u64 s1 = 0ULL;
      C0_TIE2(s1, c, c0_addc64(l1, h0, c));
      ((u64 *)dst0)[k0 + 1ULL] = s1;
      u64 l2 = 0ULL; u64 h2 = 0ULL;
      C0_TIE2(l2, h2, c0_umul128(((u64 *)src0)[k0 + 2ULL], m0));
      u64 s2 = 0ULL;
      C0_TIE2(s2, c, c0_addc64(l2, h1, c));
      ((u64 *)dst0)[k0 + 2ULL] = s2;
      u64 l3 = 0ULL; u64 h3 = 0ULL;
      C0_TIE2(l3, h3, c0_umul128(((u64 *)src0)[k0 + 3ULL], m0));
      u64 s3 = 0ULL;
      C0_TIE2(s3, c, c0_addc64(l3, h2, c));
      ((u64 *)dst0)[k0 + 3ULL] = s3;
      u64 cy = 0ULL; bool d = false;
      C0_TIE2(cy, d, c0_addc64(h3, 0ULL, c));
      carry0 = cy;
      k0 = k0 + 4ULL;
    }
    while (k0 < len0) {
      u64 lo = 0ULL; u64 hi = 0ULL;
      C0_TIE2(lo, hi, c0_umul128(((u64 *)src0)[k0], m0));
      bool c = false; u64 s = 0ULL;
      C0_TIE2(s, c, c0_addc64(lo, carry0, false));
      ((u64 *)dst0)[k0] = s;
      u64 cy = 0ULL; bool d = false;
      C0_TIE2(cy, d, c0_addc64(hi, 0ULL, c));
      carry0 = cy;
      k0 = k0 + 1ULL;
    }
    ((u64 *)out)[na] = carry0;
    u64 si = 1ULL;
    while (si + 1ULL < na) {
      u64 ai = ((u64 *)a)[si];
      u64 src = a + 8ULL * (si + 1ULL);
      u64 dst = out + 8ULL * (2ULL * si + 1ULL);
      u64 len = na - 1ULL - si;
      u64 len4 = len & 0xfffffffffffffffcULL;
      u64 carry = 0ULL;
      u64 k = 0ULL;
      while (k < len4) {
        u64 l0 = 0ULL; u64 h0 = 0ULL;
        C0_TIE2(l0, h0, c0_umul128(((u64 *)src)[k], ai));
        bool ox = false; bool cx = false; u64 t0 = 0ULL; u64 o0 = 0ULL;
        C0_TIE2(t0, ox, c0_addc64(l0, carry, false));
        C0_TIE2(o0, cx, c0_addc64(((u64 *)dst)[k], t0, false));
        ((u64 *)dst)[k] = o0;
        u64 l1 = 0ULL; u64 h1 = 0ULL;
        C0_TIE2(l1, h1, c0_umul128(((u64 *)src)[k + 1ULL], ai));
        u64 t1 = 0ULL; u64 o1 = 0ULL;
        C0_TIE2(t1, ox, c0_addc64(l1, h0, ox));
        C0_TIE2(o1, cx, c0_addc64(((u64 *)dst)[k + 1ULL], t1, cx));
        ((u64 *)dst)[k + 1ULL] = o1;
        u64 l2 = 0ULL; u64 h2 = 0ULL;
        C0_TIE2(l2, h2, c0_umul128(((u64 *)src)[k + 2ULL], ai));
        u64 t2 = 0ULL; u64 o2 = 0ULL;
        C0_TIE2(t2, ox, c0_addc64(l2, h1, ox));
        C0_TIE2(o2, cx, c0_addc64(((u64 *)dst)[k + 2ULL], t2, cx));
        ((u64 *)dst)[k + 2ULL] = o2;
        u64 l3 = 0ULL; u64 h3 = 0ULL;
        C0_TIE2(l3, h3, c0_umul128(((u64 *)src)[k + 3ULL], ai));
        u64 t3 = 0ULL; u64 o3 = 0ULL;
        C0_TIE2(t3, ox, c0_addc64(l3, h2, ox));
        C0_TIE2(o3, cx, c0_addc64(((u64 *)dst)[k + 3ULL], t3, cx));
        ((u64 *)dst)[k + 3ULL] = o3;
        u64 c1 = 0ULL; u64 c2 = 0ULL; bool d1 = false; bool d2 = false;
        C0_TIE2(c1, d1, c0_addc64(h3, 0ULL, ox));
        C0_TIE2(c2, d2, c0_addc64(c1, 0ULL, cx));
        carry = c2;
        k = k + 4ULL;
      }
      while (k < len) {
        u64 lo = 0ULL; u64 hi = 0ULL;
        C0_TIE2(lo, hi, c0_umul128(((u64 *)src)[k], ai));
        bool ox = false; bool cx = false; u64 t0 = 0ULL; u64 o0 = 0ULL;
        C0_TIE2(t0, ox, c0_addc64(lo, carry, false));
        C0_TIE2(o0, cx, c0_addc64(((u64 *)dst)[k], t0, false));
        ((u64 *)dst)[k] = o0;
        u64 c1 = 0ULL; u64 c2 = 0ULL; bool d1 = false; bool d2 = false;
        C0_TIE2(c1, d1, c0_addc64(hi, 0ULL, ox));
        C0_TIE2(c2, d2, c0_addc64(c1, 0ULL, cx));
        carry = c2;
        k = k + 1ULL;
      }
      ((u64 *)out)[si + na] = carry;
      si = si + 1ULL;
    }
    ((u64 *)out)[2ULL * na - 1ULL] = 0ULL;
    u64 sh_c = 0ULL;
    bool cy = false;
    si = 0ULL;
    while (si < na) {
      u64 ai = ((u64 *)a)[si];
      u64 dlo = 0ULL; u64 dhi = 0ULL;
      C0_TIE2(dlo, dhi, c0_umul128(ai, ai));
      u64 w0 = ((u64 *)out)[2ULL * si];
      u64 w1 = ((u64 *)out)[2ULL * si + 1ULL];
      u64 t0 = (w0 << 1) | sh_c;
      u64 t1 = (w1 << 1) | (w0 >> 63);
      sh_c = w1 >> 63;
      u64 s0 = 0ULL; u64 s1 = 0ULL;
      C0_TIE2(s0, cy, c0_addc64(t0, dlo, cy));
      C0_TIE2(s1, cy, c0_addc64(t1, dhi, cy));
      ((u64 *)out)[2ULL * si] = s0;
      ((u64 *)out)[2ULL * si + 1ULL] = s1;
      si = si + 1ULL;
    }
    return bn_trim(out, 2ULL * na);
  }
  if (nb < na) {
    u64 tp = a; a = b; b = tp;
    u64 tn = na; na = nb; nb = tn;
  }
  if (nb < 4ULL) {
    u64 a0 = ((u64 *)a)[0ULL];
    u64 carry0 = 0ULL;
    u64 j = 0ULL;
    while (j < nb) {
      u64 lo = 0ULL; u64 hi = 0ULL;
      C0_TIE2(lo, hi, c0_umul128(((u64 *)b)[j], a0));
      bool c = false; u64 s = 0ULL;
      C0_TIE2(s, c, c0_addc64(lo, carry0, false));
      ((u64 *)out)[j] = s;
      u64 cy = 0ULL; bool d = false;
      C0_TIE2(cy, d, c0_addc64(hi, 0ULL, c));
      carry0 = cy;
      j = j + 1ULL;
    }
    ((u64 *)out)[nb] = carry0;
    u64 i = 1ULL;
    while (i < na) {
      u64 ai = ((u64 *)a)[i];
      u64 oi = out + 8ULL * i;
      u64 carry = 0ULL;
      j = 0ULL;
      while (j < nb) {
        u64 lo = 0ULL; u64 hi = 0ULL;
        C0_TIE2(lo, hi, c0_umul128(((u64 *)b)[j], ai));
        bool ox = false; bool cx = false; u64 t0 = 0ULL; u64 o0 = 0ULL;
        C0_TIE2(t0, ox, c0_addc64(lo, carry, false));
        C0_TIE2(o0, cx, c0_addc64(((u64 *)oi)[j], t0, false));
        ((u64 *)oi)[j] = o0;
        u64 c1 = 0ULL; u64 c2 = 0ULL; bool d1 = false; bool d2 = false;
        C0_TIE2(c1, d1, c0_addc64(hi, 0ULL, ox));
        C0_TIE2(c2, d2, c0_addc64(c1, 0ULL, cx));
        carry = c2;
        j = j + 1ULL;
      }
      ((u64 *)out)[i + nb] = carry;
      i = i + 1ULL;
    }
    return bn_trim(out, na + nb);
  }
  u64 nb4 = nb & 0xfffffffffffffffcULL;
  u64 a0 = ((u64 *)a)[0ULL];
  u64 carry0 = 0ULL;
  u64 j = 0ULL;
  while (true) {
    u64 l0 = 0ULL; u64 h0 = 0ULL;
    C0_TIE2(l0, h0, c0_umul128(((u64 *)b)[j], a0));
    bool c = false; u64 s0 = 0ULL;
    C0_TIE2(s0, c, c0_addc64(l0, carry0, false));
    ((u64 *)out)[j] = s0;
    u64 l1 = 0ULL; u64 h1 = 0ULL;
    C0_TIE2(l1, h1, c0_umul128(((u64 *)b)[j + 1ULL], a0));
    u64 s1 = 0ULL;
    C0_TIE2(s1, c, c0_addc64(l1, h0, c));
    ((u64 *)out)[j + 1ULL] = s1;
    u64 l2 = 0ULL; u64 h2 = 0ULL;
    C0_TIE2(l2, h2, c0_umul128(((u64 *)b)[j + 2ULL], a0));
    u64 s2 = 0ULL;
    C0_TIE2(s2, c, c0_addc64(l2, h1, c));
    ((u64 *)out)[j + 2ULL] = s2;
    u64 l3 = 0ULL; u64 h3 = 0ULL;
    C0_TIE2(l3, h3, c0_umul128(((u64 *)b)[j + 3ULL], a0));
    u64 s3 = 0ULL;
    C0_TIE2(s3, c, c0_addc64(l3, h2, c));
    ((u64 *)out)[j + 3ULL] = s3;
    u64 cy = 0ULL; bool d = false;
    C0_TIE2(cy, d, c0_addc64(h3, 0ULL, c));
    carry0 = cy;
    j = j + 4ULL;
    if (j >= nb4) { break; }
  }
  while (j < nb) {
    u64 lo = 0ULL; u64 hi = 0ULL;
    C0_TIE2(lo, hi, c0_umul128(((u64 *)b)[j], a0));
    bool c = false; u64 s = 0ULL;
    C0_TIE2(s, c, c0_addc64(lo, carry0, false));
    ((u64 *)out)[j] = s;
    u64 cy = 0ULL; bool d = false;
    C0_TIE2(cy, d, c0_addc64(hi, 0ULL, c));
    carry0 = cy;
    j = j + 1ULL;
  }
  ((u64 *)out)[nb] = carry0;
  u64 i = 1ULL;
  while (i < na) {
    u64 ai = ((u64 *)a)[i];
    u64 oi = out + 8ULL * i;
    u64 carry = 0ULL;
    j = 0ULL;
    while (true) {
      u64 l0 = 0ULL; u64 h0 = 0ULL;
      C0_TIE2(l0, h0, c0_umul128(((u64 *)b)[j], ai));
      bool ox = false; bool cx = false; u64 t0 = 0ULL; u64 o0 = 0ULL;
      C0_TIE2(t0, ox, c0_addc64(l0, carry, false));
      C0_TIE2(o0, cx, c0_addc64(((u64 *)oi)[j], t0, false));
      ((u64 *)oi)[j] = o0;
      u64 l1 = 0ULL; u64 h1 = 0ULL;
      C0_TIE2(l1, h1, c0_umul128(((u64 *)b)[j + 1ULL], ai));
      u64 t1 = 0ULL; u64 o1 = 0ULL;
      C0_TIE2(t1, ox, c0_addc64(l1, h0, ox));
      C0_TIE2(o1, cx, c0_addc64(((u64 *)oi)[j + 1ULL], t1, cx));
      ((u64 *)oi)[j + 1ULL] = o1;
      u64 l2 = 0ULL; u64 h2 = 0ULL;
      C0_TIE2(l2, h2, c0_umul128(((u64 *)b)[j + 2ULL], ai));
      u64 t2 = 0ULL; u64 o2 = 0ULL;
      C0_TIE2(t2, ox, c0_addc64(l2, h1, ox));
      C0_TIE2(o2, cx, c0_addc64(((u64 *)oi)[j + 2ULL], t2, cx));
      ((u64 *)oi)[j + 2ULL] = o2;
      u64 l3 = 0ULL; u64 h3 = 0ULL;
      C0_TIE2(l3, h3, c0_umul128(((u64 *)b)[j + 3ULL], ai));
      u64 t3 = 0ULL; u64 o3 = 0ULL;
      C0_TIE2(t3, ox, c0_addc64(l3, h2, ox));
      C0_TIE2(o3, cx, c0_addc64(((u64 *)oi)[j + 3ULL], t3, cx));
      ((u64 *)oi)[j + 3ULL] = o3;
      u64 c1 = 0ULL; u64 c2 = 0ULL; bool d1 = false; bool d2 = false;
      C0_TIE2(c1, d1, c0_addc64(h3, 0ULL, ox));
      C0_TIE2(c2, d2, c0_addc64(c1, 0ULL, cx));
      carry = c2;
      j = j + 4ULL;
      if (j >= nb4) { break; }
    }
    while (j < nb) {
      u64 lo = 0ULL; u64 hi = 0ULL;
      C0_TIE2(lo, hi, c0_umul128(((u64 *)b)[j], ai));
      bool ox = false; bool cx = false; u64 t0 = 0ULL; u64 o0 = 0ULL;
      C0_TIE2(t0, ox, c0_addc64(lo, carry, false));
      C0_TIE2(o0, cx, c0_addc64(((u64 *)oi)[j], t0, false));
      ((u64 *)oi)[j] = o0;
      u64 c1 = 0ULL; u64 c2 = 0ULL; bool d1 = false; bool d2 = false;
      C0_TIE2(c1, d1, c0_addc64(hi, 0ULL, ox));
      C0_TIE2(c2, d2, c0_addc64(c1, 0ULL, cx));
      carry = c2;
      j = j + 1ULL;
    }
    ((u64 *)out)[i + nb] = carry;
    i = i + 1ULL;
  }
  return bn_trim(out, na + nb);
}

u64 bn_bitwise(u64 op, u64 a, u64 na, u64 b, u64 nb, u64 out) {
  u64 n = (op == 0ULL) ? ((na < nb) ? na : nb) : ((na > nb) ? na : nb);
  u64 i = 0ULL;
  while (i < n) {
    u64 x = (i < na) ? ((u64 *)a)[i] : 0ULL;
    u64 y = (i < nb) ? ((u64 *)b)[i] : 0ULL;
    u64 r = 0ULL;
    if (op == 0ULL) {
      r = x & y;
    } else if (op == 1ULL) {
      r = x | y;
    } else {
      r = x ^ y;
    }
    ((u64 *)out)[i] = r;
    i = i + 1ULL;
  }
  return bn_trim(out, n);
}

u64 bn_shl(u64 a, u64 na, u64 ws, u64 bs, u64 out) {
  if (na == 0ULL) {
    return 0ULL;
  }
  bn_zero(out, ws);
  if (bs == 0ULL) {
    bn_copy(out + 8ULL * ws, a, na);
    ((u64 *)out)[ws + na] = 0ULL;
    return bn_trim(out, ws + na + 1ULL);
  }
  u64 rbs = 64ULL - bs;
  u64 carry = 0ULL;
  u64 i = 0ULL;
  while (i < na) {
    u64 v = ((u64 *)a)[i];
    ((u64 *)out)[ws + i] = (v << bs) | carry;
    carry = v >> rbs;
    i = i + 1ULL;
  }
  ((u64 *)out)[ws + na] = carry;
  return bn_trim(out, ws + na + 1ULL);
}

u64 bn_shr(u64 a, u64 na, u64 ws, u64 bs, u64 out) {
  if (ws >= na) {
    return 0ULL;
  }
  u64 out_n = na - ws;
  if (bs == 0ULL) {
    bn_copy(out, a + 8ULL * ws, out_n);
    return bn_trim(out, out_n);
  }
  u64 lbs = 64ULL - bs;
  u64 i = 0ULL;
  while (i + 1ULL < out_n) {
    ((u64 *)out)[i] = (((u64 *)a)[ws + i] >> bs) | (((u64 *)a)[ws + i + 1ULL] << lbs);
    i = i + 1ULL;
  }
  ((u64 *)out)[out_n - 1ULL] = ((u64 *)a)[ws + out_n - 1ULL] >> bs;
  return bn_trim(out, out_n);
}

void bn_divmod(u64 a, u64 na, u64 b, u64 nb, u64 q, u64 r) {
  if (na == 0ULL || nb == 0ULL) {
    return;
  }
  if (na < nb) {
    u64 i = 0ULL;
    while (i < na) {
      ((u64 *)r)[i] = ((u64 *)a)[i];
      ((u64 *)q)[i] = 0ULL;
      i = i + 1ULL;
    }
    while (i < nb) {
      ((u64 *)r)[i] = 0ULL;
      i = i + 1ULL;
    }
    return;
  }
  if (na == 1ULL && nb == 1ULL) {
    u64 av = ((u64 *)a)[0ULL];
    u64 bv = ((u64 *)b)[0ULL];
    ((u64 *)q)[0ULL] = av / bv;
    ((u64 *)r)[0ULL] = av % bv;
    return;
  }
  u64 top_b = ((u64 *)b)[nb - 1ULL];
  u64 s = c0_clz64(top_b);
  if (na == nb && s == 0ULL) {
    bool br = false;
    u64 jj = 0ULL;
    while (jj < nb) {
      u64 aj = ((u64 *)a)[jj];
      u64 bj = ((u64 *)b)[jj];
      u64 d = 0ULL;
      C0_TIE2(d, br, c0_subb64(aj, bj, br));
      ((u64 *)r)[jj] = d;
      jj = jj + 1ULL;
    }
    ((u64 *)q)[0ULL] = br ? 0ULL : 1ULL;
    u64 i = 1ULL;
    while (i < nb) {
      ((u64 *)q)[i] = 0ULL;
      i = i + 1ULL;
    }
    if (br) {
      u64 k = 0ULL;
      while (k < nb) {
        ((u64 *)r)[k] = ((u64 *)a)[k];
        k = k + 1ULL;
      }
    }
    return;
  }
  u64 d1 = top_b;
  if (s != 0ULL) {
    if (nb == 1ULL) {
      d1 = top_b << s;
    } else {
      d1 = (top_b << s) | (((u64 *)b)[nb - 2ULL] >> (64ULL - s));
    }
  }
  u64 inv = 0ULL;
  if (d1 >= 0xffffffff00000000ULL) {
    inv = (d1 == 0xffffffff00000000ULL) ? 0x100000001ULL : (0ULL - d1);
  } else {
    u64 d32 = d1 >> 32;
    inv = ((0xffffffffffffffffULL / (d32 + 1ULL)) - (1ULL << 32)) << 32;
    u64 p_lo = 0ULL;
    u64 p_hi = 0ULL;
    C0_TIE2(p_lo, p_hi, c0_umul128(inv, d1));
    u64 r_hi = 0xffffffffffffffffULL - (p_hi + d1);
    u64 ql = 0ULL;
    u64 qh = 0ULL;
    C0_TIE2(ql, qh, c0_umul128(r_hi, inv));
    inv = inv + r_hi + qh;
    C0_TIE2(p_lo, p_hi, c0_umul128(inv, d1));
    r_hi = 0xffffffffffffffffULL - (p_hi + d1);
    C0_TIE2(ql, qh, c0_umul128(r_hi, inv));
    inv = inv + r_hi + qh;
  }
  while (true) {
    u64 p_lo = 0ULL;
    u64 p_hi = 0ULL;
    C0_TIE2(p_lo, p_hi, c0_umul128(inv, d1));
    u64 hi = p_hi + d1;
    if (hi < d1) {
      inv = inv - 1ULL;
    } else {
      u64 r_hi = 0xffffffffffffffffULL - hi;
      u64 r_lo = 0xffffffffffffffffULL - p_lo;
      if (r_hi > 0ULL || r_lo >= d1) {
        inv = inv + 1ULL;
      } else {
        break;
      }
    }
  }
  if (nb == 1ULL) {
    u64 rem = 0ULL;
    u64 i = na;
    if (s == 0ULL) {
      while (i > 0ULL) {
        i = i - 1ULL;
        u64 u0 = ((u64 *)a)[i];
        u64 ql = 0ULL;
        u64 qh = 0ULL;
        C0_TIE2(ql, qh, c0_umul128(inv, rem));
        bool c = false;
        C0_TIE2(ql, c, c0_addc64(ql, u0, false));
        C0_TIE2(qh, c, c0_addc64(qh, rem, c));
        qh = qh + 1ULL;
        u64 rv = u0 - qh * d1;
        if (rv > ql) {
          qh = qh - 1ULL;
          rv = rv + d1;
        }
        if (rv >= d1) {
          qh = qh + 1ULL;
          rv = rv - d1;
        }
        ((u64 *)q)[i] = qh;
        rem = rv;
      }
      ((u64 *)r)[0ULL] = rem;
    } else {
      u64 rs = 64ULL - s;
      rem = ((u64 *)a)[na - 1ULL] >> rs;
      while (i > 0ULL) {
        i = i - 1ULL;
        u64 u0 = (((u64 *)a)[i] << s) | ((i > 0ULL) ? (((u64 *)a)[i - 1ULL] >> rs) : 0ULL);
        u64 ql = 0ULL;
        u64 qh = 0ULL;
        C0_TIE2(ql, qh, c0_umul128(inv, rem));
        bool c = false;
        C0_TIE2(ql, c, c0_addc64(ql, u0, false));
        C0_TIE2(qh, c, c0_addc64(qh, rem, c));
        qh = qh + 1ULL;
        u64 rv = u0 - qh * d1;
        if (rv > ql) {
          qh = qh - 1ULL;
          rv = rv + d1;
        }
        if (rv >= d1) {
          qh = qh + 1ULL;
          rv = rv - d1;
        }
        ((u64 *)q)[i] = qh;
        rem = rv;
      }
      ((u64 *)r)[0ULL] = rem >> s;
    }
    return;
  }
  u64 u_top = 0ULL;
  if (s == 0ULL) {
    u64 i = 0ULL;
    while (i < na) {
      ((u64 *)q)[i] = ((u64 *)a)[i];
      i = i + 1ULL;
    }
    i = 0ULL;
    while (i < nb) {
      ((u64 *)r)[i] = ((u64 *)b)[i];
      i = i + 1ULL;
    }
  } else {
    u64 rs = 64ULL - s;
    u64 carry = 0ULL;
    u64 i = 0ULL;
    while (i < na) {
      u64 v = ((u64 *)a)[i];
      ((u64 *)q)[i] = (v << s) | carry;
      carry = v >> rs;
      i = i + 1ULL;
    }
    u_top = carry;
    carry = 0ULL;
    i = 0ULL;
    while (i < nb) {
      u64 v = ((u64 *)b)[i];
      ((u64 *)r)[i] = (v << s) | carry;
      carry = v >> rs;
      i = i + 1ULL;
    }
  }
  u64 d0 = ((u64 *)r)[nb - 2ULL];
  u64 q_lo = 0ULL;
  u64 j = na - nb + 1ULL;
  while (j > 0ULL) {
    j = j - 1ULL;
    u64 u1 = u_top;
    u64 u0 = ((u64 *)q)[j + nb - 1ULL];
    u64 qh = 0ULL;
    if (u1 >= d1) {
      qh = 0xffffffffffffffffULL;
    } else {
      u64 ql = 0ULL;
      C0_TIE2(ql, qh, c0_umul128(inv, u1));
      bool c = false;
      C0_TIE2(ql, c, c0_addc64(ql, u0, false));
      C0_TIE2(qh, c, c0_addc64(qh, u1, c));
      qh = qh + 1ULL;
      u64 rh = u0 - qh * d1;
      if (rh > ql) {
        qh = qh - 1ULL;
        rh = rh + d1;
      }
      if (rh >= d1) {
        qh = qh + 1ULL;
        rh = rh - d1;
      }
      u64 u_next = ((u64 *)q)[j + nb - 2ULL];
      u64 p_lo = 0ULL;
      u64 p_hi = 0ULL;
      C0_TIE2(p_lo, p_hi, c0_umul128(qh, d0));
      if (p_hi > rh || (p_hi == rh && p_lo > u_next)) {
        qh = qh - 1ULL;
        u64 rh2 = rh + d1;
        if (rh2 >= d1) {
          C0_TIE2(p_lo, p_hi, c0_umul128(qh, d0));
          if (p_hi > rh2 || (p_hi == rh2 && p_lo > u_next)) {
            qh = qh - 1ULL;
          }
        }
      }
    }
    u64 qj = q + 8ULL * j;
    u64 borrow = 0ULL;
    u64 i = 0ULL;
    while (i + 4ULL <= nb) {
      u64 l0 = 0ULL; u64 h0 = 0ULL; C0_TIE2(l0, h0, c0_umul128(((u64 *)r)[i], qh));
      bool c = false; u64 t0 = 0ULL;
      C0_TIE2(t0, c, c0_addc64(l0, borrow, false));
      u64 l1 = 0ULL; u64 h1 = 0ULL; C0_TIE2(l1, h1, c0_umul128(((u64 *)r)[i + 1ULL], qh));
      u64 t1 = 0ULL; C0_TIE2(t1, c, c0_addc64(l1, h0, c));
      u64 l2 = 0ULL; u64 h2 = 0ULL; C0_TIE2(l2, h2, c0_umul128(((u64 *)r)[i + 2ULL], qh));
      u64 t2 = 0ULL; C0_TIE2(t2, c, c0_addc64(l2, h1, c));
      u64 l3 = 0ULL; u64 h3 = 0ULL; C0_TIE2(l3, h3, c0_umul128(((u64 *)r)[i + 3ULL], qh));
      u64 t3 = 0ULL; C0_TIE2(t3, c, c0_addc64(l3, h2, c));
      u64 b1 = 0ULL; bool d_c1 = false;
      C0_TIE2(b1, d_c1, c0_addc64(h3, 0ULL, c));
      bool br = false;
      u64 o0 = 0ULL; C0_TIE2(o0, br, c0_subb64(((u64 *)qj)[i], t0, false)); ((u64 *)qj)[i] = o0;
      u64 o1 = 0ULL; C0_TIE2(o1, br, c0_subb64(((u64 *)qj)[i + 1ULL], t1, br));
      ((u64 *)qj)[i + 1ULL] = o1;
      u64 o2 = 0ULL; C0_TIE2(o2, br, c0_subb64(((u64 *)qj)[i + 2ULL], t2, br));
      ((u64 *)qj)[i + 2ULL] = o2;
      u64 o3 = 0ULL; C0_TIE2(o3, br, c0_subb64(((u64 *)qj)[i + 3ULL], t3, br));
      ((u64 *)qj)[i + 3ULL] = o3;
      u64 b2 = 0ULL; bool d_c2 = false;
      C0_TIE2(b2, d_c2, c0_addc64(b1, 0ULL, br));
      borrow = b2;
      i = i + 4ULL;
    }
    while (i < nb) {
      u64 lo = 0ULL; u64 hi = 0ULL;
      C0_TIE2(lo, hi, c0_umul128(((u64 *)r)[i], qh));
      u64 t0 = 0ULL; u64 o0 = 0ULL; u64 b1 = 0ULL; u64 b2 = 0ULL;
      bool c = false; bool br = false; bool d_c1 = false; bool d_c2 = false;
      C0_TIE2(t0, c, c0_addc64(lo, borrow, false));
      C0_TIE2(o0, br, c0_subb64(((u64 *)qj)[i], t0, false));
      ((u64 *)qj)[i] = o0;
      C0_TIE2(b1, d_c1, c0_addc64(hi, 0ULL, c));
      C0_TIE2(b2, d_c2, c0_addc64(b1, 0ULL, br));
      borrow = b2;
      i = i + 1ULL;
    }
    if (borrow > u1) {
      qh = qh - 1ULL;
      u64 pd = qj;
      u64 pr = r;
      u64 rem = nb;
      bool c = false;
      while (rem > 0ULL) {
        u64 sv = 0ULL;
        C0_TIE2(sv, c, c0_addc64(*(u64 *)pd, *(u64 *)pr, c));
        *(u64 *)pd = sv;
        pd = pd + 8ULL;
        pr = pr + 8ULL;
        rem = rem - 1ULL;
      }
    }
    if (j > 0ULL) {
      u_top = ((u64 *)q)[j + nb - 1ULL];
      ((u64 *)q)[j + nb - 1ULL] = qh;
    } else {
      q_lo = qh;
    }
  }
  if (s == 0ULL) {
    u64 i = 0ULL;
    while (i < nb) {
      ((u64 *)r)[i] = ((u64 *)q)[i];
      i = i + 1ULL;
    }
  } else {
    u64 ls = 64ULL - s;
    u64 i = 0ULL;
    while (i + 1ULL < nb) {
      ((u64 *)r)[i] = (((u64 *)q)[i] >> s) | (((u64 *)q)[i + 1ULL] << ls);
      i = i + 1ULL;
    }
    ((u64 *)r)[nb - 1ULL] = ((u64 *)q)[nb - 1ULL] >> s;
  }
  u64 qcnt = na - nb;
  u64 k = 0ULL;
  while (k < qcnt) {
    ((u64 *)q)[1ULL + k] = ((u64 *)q)[nb + k];
    k = k + 1ULL;
  }
  ((u64 *)q)[0ULL] = q_lo;
  k = qcnt + 1ULL;
  while (k < na) {
    ((u64 *)q)[k] = 0ULL;
    k = k + 1ULL;
  }
}

u64 bn_nat_pow(u64 rt, u64 a, u64 b) {
  if (b == 1ULL) {
    return 3ULL;
  }
  if (a == 1ULL) {
    return 1ULL;
  }
  if (a == 3ULL) {
    return 3ULL;
  }
  if ((b & 1ULL) == 0ULL) {
    lcnf_panic(rt, 4ULL);
    return 0ULL;
  }
  u64 exp = b >> 1;
  u64 na = bn_nat_len(a);
  if (na > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 cap = rt_scratch_cap(rt);
  u64 scr = rt_scratch(rt);
  if (scr == 0ULL || cap < 4ULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 slice = cap / 4ULL;
  if (na > slice) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 buf_res = scr;
  u64 buf_base = scr + 8ULL * slice;
  u64 buf_tmp = scr + 16ULL * slice;
  u64 buf_prod = scr + 24ULL * slice;
  ((u64 *)buf_res)[0ULL] = 1ULL;
  u64 rn = 1ULL;
  u64 bn = bn_load_nat(a, buf_base);
  while (exp > 0ULL) {
    if ((exp & 1ULL) != 0ULL) {
      if (rn + bn > slice) {
        lcnf_panic(rt, 4ULL);
        return 0ULL;
      }
      u64 pn = bn_mul(buf_res, rn, buf_base, bn, buf_prod);
      bn_copy(buf_res, buf_prod, pn);
      rn = pn;
    }
    exp = exp >> 1;
    if (exp > 0ULL) {
      if (bn + bn > slice) {
        lcnf_panic(rt, 4ULL);
        return 0ULL;
      }
      bn_copy(buf_tmp, buf_base, bn);
      u64 pn = bn_mul(buf_base, bn, buf_tmp, bn, buf_prod);
      bn_copy(buf_base, buf_prod, pn);
      bn = pn;
    }
  }
  return bn_nat_from_limbs(rt, buf_res, rn);
}

u64 bn_nat_gcd(u64 rt, u64 a, u64 b) {
  u64 na = bn_nat_len(a);
  u64 nb = bn_nat_len(b);
  if (na > 0x01fffffdULL || nb > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  if (na == 0ULL && nb == 0ULL) {
    return 1ULL;
  }
  if (na == 0ULL) {
    u64 scr = bn_require_scratch(rt, nb);
    nb = bn_load_nat(b, scr);
    return bn_nat_from_limbs(rt, scr, nb);
  }
  if (nb == 0ULL) {
    u64 scr = bn_require_scratch(rt, na);
    na = bn_load_nat(a, scr);
    return bn_nat_from_limbs(rt, scr, na);
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 scr = bn_require_scratch(rt, 4ULL * maxn);
  u64 u = scr;
  u64 v = scr + 8ULL * maxn;
  u64 t0 = scr + 16ULL * maxn;
  u64 t1 = scr + 24ULL * maxn;
  na = bn_load_nat(a, u);
  nb = bn_load_nat(b, v);
  if (bn_cmp(u, na, v, nb) < 0) {
    u64 tp = u; u = v; v = tp;
    u64 tn = na; na = nb; nb = tn;
  }
  while (nb > 0ULL) {
    if (nb == 1ULL) {
      u64 gv = ((u64 *)v)[0ULL];
      u64 gu = 0ULL;
      if (na == 1ULL) {
        gu = ((u64 *)u)[0ULL];
      } else {
        bn_divmod(u, na, v, 1ULL, t0, t1);
        gu = ((u64 *)t1)[0ULL];
      }
      if (gu != 0ULL) {
        u64 sa = c0_ctz64(gv);
        u64 sb = c0_ctz64(gu);
        u64 shift = (sa < sb) ? sa : sb;
        gv = gv >> sa;
        gu = gu >> sb;
        while (gv != gu) {
          if (gv < gu) {
            u64 t = gv; gv = gu; gu = t;
          }
          gv = gv - gu;
          gv = gv >> c0_ctz64(gv);
        }
        gv = gv << shift;
      }
      ((u64 *)u)[0ULL] = gv;
      na = 1ULL;
      break;
    }
    u64 uh64 = 0ULL;
    u64 vh64 = 0ULL;
    u64 top_u = ((u64 *)u)[na - 1ULL];
    u64 lz = c0_clz64(top_u);
    if (lz == 0ULL) {
      uh64 = top_u;
      vh64 = (nb == na) ? ((u64 *)v)[na - 1ULL] : 0ULL;
    } else {
      u64 rs = 64ULL - lz;
      uh64 = (top_u << lz) | (((u64 *)u)[na - 2ULL] >> rs);
      if (nb == na) {
        vh64 = (((u64 *)v)[na - 1ULL] << lz) | (((u64 *)v)[na - 2ULL] >> rs);
      } else if (nb + 1ULL == na) {
        vh64 = ((u64 *)v)[nb - 1ULL] >> rs;
      } else {
        vh64 = 0ULL;
      }
    }
    u64 uh = uh64 >> 1;
    u64 vh = vh64 >> 1;
    u64 mA = 1ULL; u64 mB = 0ULL;
    u64 mC = 0ULL; u64 mD = 1ULL;
    bool even = true;
    while (true) {
      if (even) {
        if (vh <= mC || uh < mB) {
          break;
        }
        u64 vh_lo = vh - mC;
        u64 vh_hi = vh + mD;
        u64 q1 = (uh + mA) / vh_lo;
        u64 q2 = (uh - mB) / vh_hi;
        if (q1 != q2 || q1 == 0ULL) {
          break;
        }
        u64 tA = mA + q1 * mC;
        u64 tB = mB + q1 * mD;
        u64 rem = uh - q1 * vh;
        uh = vh; vh = rem;
        mA = mC; mC = tA;
        mB = mD; mD = tB;
        even = false;
      } else {
        if (vh <= mD || uh < mA) {
          break;
        }
        u64 vh_lo = vh - mD;
        u64 vh_hi = vh + mC;
        u64 q1 = (uh + mB) / vh_lo;
        u64 q2 = (uh - mA) / vh_hi;
        if (q1 != q2 || q1 == 0ULL) {
          break;
        }
        u64 tA = mA + q1 * mC;
        u64 tB = mB + q1 * mD;
        u64 rem = uh - q1 * vh;
        uh = vh; vh = rem;
        mA = mC; mC = tA;
        mB = mD; mD = tB;
        even = true;
      }
    }
    if (mB == 0ULL) {
      bn_divmod(u, na, v, nb, t0, t1);
      u64 rn = bn_trim(t1, nb);
      u64 old_u = u;
      u = v; na = nb;
      v = t1; nb = rn;
      t1 = old_u;
    } else {
      u64 p1 = even ? u : v;
      u64 n1 = even ? na : nb;
      u64 p2 = even ? v : u;
      u64 n2 = even ? nb : na;
      u64 cA = even ? mA : mB;
      u64 cB = even ? mB : mA;
      u64 cC = even ? mC : mD;
      u64 cD = even ? mD : mC;
      u64 k = 0ULL;
      u64 pA_c = 0ULL; u64 pB_c = 0ULL;
      bool br0 = false;
      while (k < na) {
        u64 xk = (k < n1) ? ((u64 *)p1)[k] : 0ULL;
        u64 yk = (k < n2) ? ((u64 *)p2)[k] : 0ULL;
        u64 lA = 0ULL; u64 hA = 0ULL; C0_TIE2(lA, hA, c0_umul128(xk, cA));
        bool c0 = false; C0_TIE2(lA, c0, c0_addc64(lA, pA_c, false));
        bool d0 = false; C0_TIE2(pA_c, d0, c0_addc64(hA, 0ULL, c0));
        u64 lB = 0ULL; u64 hB = 0ULL; C0_TIE2(lB, hB, c0_umul128(yk, cB));
        bool c1 = false; C0_TIE2(lB, c1, c0_addc64(lB, pB_c, false));
        bool d1 = false; C0_TIE2(pB_c, d1, c0_addc64(hB, 0ULL, c1));
        u64 diff0 = 0ULL; C0_TIE2(diff0, br0, c0_subb64(lA, lB, br0));
        ((u64 *)t0)[k] = diff0;
        k = k + 1ULL;
      }
      k = 0ULL;
      u64 pD_c = 0ULL; u64 pC_c = 0ULL;
      bool br1 = false;
      while (k < na) {
        u64 xk = (k < n1) ? ((u64 *)p1)[k] : 0ULL;
        u64 yk = (k < n2) ? ((u64 *)p2)[k] : 0ULL;
        u64 lD = 0ULL; u64 hD = 0ULL; C0_TIE2(lD, hD, c0_umul128(yk, cD));
        bool c2 = false; C0_TIE2(lD, c2, c0_addc64(lD, pD_c, false));
        bool d2 = false; C0_TIE2(pD_c, d2, c0_addc64(hD, 0ULL, c2));
        u64 lC = 0ULL; u64 hC = 0ULL; C0_TIE2(lC, hC, c0_umul128(xk, cC));
        bool c3 = false; C0_TIE2(lC, c3, c0_addc64(lC, pC_c, false));
        bool d3 = false; C0_TIE2(pC_c, d3, c0_addc64(hC, 0ULL, c3));
        u64 diff1 = 0ULL; C0_TIE2(diff1, br1, c0_subb64(lD, lC, br1));
        ((u64 *)t1)[k] = diff1;
        k = k + 1ULL;
      }
      u64 na2 = bn_trim(t0, na);
      u64 nb2 = bn_trim(t1, na);
      u64 old_u = u; u64 old_v = v;
      u = t0; v = t1; na = na2; nb = nb2;
      t0 = old_u; t1 = old_v;
    }
  }
  return bn_nat_from_limbs(rt, u, na);
}

u64 lcnf_nat_arith(u64 rt, u64 op, u64 a, u64 b) {
  if (op == 17ULL) {
    if ((a & 1ULL) != 0ULL) {
      u64 v = a >> 1;
      if (v == 0ULL) {
        return 1ULL;
      }
      return ((v - 1ULL) << 1) | 1ULL;
    }
    u64 na = bn_nat_len(a);
    if (na == 0ULL || na > 0x01fffffdULL) {
      if (na == 0ULL) {
        return 1ULL;
      }
      lcnf_panic(rt, 2ULL);
      return 0ULL;
    }
    u64 scr = bn_require_scratch(rt, 2ULL * na);
    na = bn_load_nat(a, scr);
    u64 out_n = bn_sub_one(scr, na, scr + 8ULL * na);
    return bn_nat_from_limbs(rt, scr + 8ULL * na, out_n);
  }
  u64 na = bn_nat_len(a);
  u64 nb = bn_nat_len(b);
  if (na > 0x01fffffdULL || nb > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 scr = bn_require_scratch(rt, 2ULL * (na + nb) + 2ULL);
  u64 bufA = scr;
  u64 bufB = scr + 8ULL * na;
  u64 bufOut = scr + 8ULL * (na + nb);
  na = bn_load_nat(a, bufA);
  nb = bn_load_nat(b, bufB);
  if (op == 1ULL) {
    u64 rn = bn_add(bufA, na, bufB, nb, bufOut);
    return bn_nat_from_limbs(rt, bufOut, rn);
  } else if (op == 2ULL) {
    if (bn_cmp(bufA, na, bufB, nb) <= 0) {
      return 1ULL;
    }
    u64 rn = bn_sub(bufA, na, bufB, nb, bufOut);
    return bn_nat_from_limbs(rt, bufOut, rn);
  } else if (op == 3ULL) {
    if (na == 0ULL || nb == 0ULL) {
      return 1ULL;
    }
    u64 rn = bn_mul(bufA, na, bufB, nb, bufOut);
    return bn_nat_from_limbs(rt, bufOut, rn);
  } else if (op == 4ULL) {
    if (nb == 0ULL || bn_cmp(bufA, na, bufB, nb) < 0) {
      return 1ULL;
    }
    u64 bufQ = bufOut;
    u64 bufR = bufOut + 8ULL * na;
    bn_divmod(bufA, na, bufB, nb, bufQ, bufR);
    return bn_nat_from_limbs(rt, bufQ, na);
  } else if (op == 5ULL) {
    if (nb == 0ULL || bn_cmp(bufA, na, bufB, nb) < 0) {
      return bn_nat_from_limbs(rt, bufA, na);
    }
    u64 bufQ = bufOut;
    u64 bufR = bufOut + 8ULL * na;
    bn_divmod(bufA, na, bufB, nb, bufQ, bufR);
    return bn_nat_from_limbs(rt, bufR, nb);
  } else if (op == 6ULL) {
    return (bn_cmp(bufA, na, bufB, nb) == 0) ? 1ULL : 0ULL;
  } else if (op == 7ULL) {
    return (bn_cmp(bufA, na, bufB, nb) < 0) ? 1ULL : 0ULL;
  } else if (op == 8ULL) {
    return (bn_cmp(bufA, na, bufB, nb) <= 0) ? 1ULL : 0ULL;
  }
  lcnf_panic(rt, 5ULL);
  return 0ULL;
}

u64 lcnf_nat_bits(u64 rt, u64 op, u64 a, u64 b) {
  if (op == 13ULL) {
    u64 v = 0ULL;
    if ((a & 1ULL) != 0ULL) {
      v = a >> 1;
    } else {
      u64 na = *(u64 *)(a + 8ULL) >> 32;
      if (na > 0ULL) {
        v = ((u64 *)a)[2ULL];
      }
    }
    if (b == 0ULL) {
      return 0ULL;
    }
    if (b >= 64ULL) {
      return v;
    }
    return v & ((1ULL << b) - 1ULL);
  }
  if (op == 14ULL) {
    if (a < (1ULL << 63)) {
      return (a << 1) | 1ULL;
    }
    u64 p = lcnf_nat_alloc(rt, 1ULL);
    ((u64 *)p)[2ULL] = a;
    return p;
  }
  if (op == 19ULL) {
    if ((a & 1ULL) != 0ULL) {
      u64 v = a >> 1;
      if (v == 0ULL) {
        return 1ULL;
      }
      u64 lg = 63ULL - c0_clz64(v);
      return (lg << 1) | 1ULL;
    }
    u64 na = *(u64 *)(a + 8ULL) >> 32;
    u64 tn = bn_trim(a + 16ULL, na);
    if (tn == 0ULL) {
      return 1ULL;
    }
    u64 hi = ((u64 *)a)[2ULL + tn - 1ULL];
    u64 lg = (tn * 64ULL - 1ULL) - c0_clz64(hi);
    return (lg << 1) | 1ULL;
  }
  if (op == 9ULL) {
    if ((a & 1ULL) != 0ULL) {
      if ((b & 1ULL) == 0ULL) {
        return 1ULL;
      }
      u64 s = b >> 1;
      if (s >= 64ULL) {
        return 1ULL;
      }
      return (((a >> 1) >> s) << 1) | 1ULL;
    }
    if ((b & 1ULL) == 0ULL) {
      return 1ULL;
    }
    u64 s = b >> 1;
    u64 ws = s >> 6;
    u64 bs = s & 63ULL;
    u64 na = bn_nat_len(a);
    if (ws >= na || na > 0x01fffffdULL) {
      if (ws >= na) {
        return 1ULL;
      }
      lcnf_panic(rt, 2ULL);
      return 0ULL;
    }
    u64 scr = bn_require_scratch(rt, 2ULL * na - ws);
    na = bn_load_nat(a, scr);
    u64 rn = bn_shr(scr, na, ws, bs, scr + 8ULL * na);
    return bn_nat_from_limbs(rt, scr + 8ULL * na, rn);
  }
  if (op == 15ULL) {
    u64 na = bn_nat_len(a);
    if (na == 0ULL) {
      return 1ULL;
    }
    if ((b & 1ULL) == 0ULL) {
      lcnf_panic(rt, 3ULL);
      return 0ULL;
    }
    u64 s = b >> 1;
    u64 ws = s >> 6;
    u64 bs = s & 63ULL;
    if (na > 0x01fffffdULL || ws > 0x01fffffcULL || na + ws + 1ULL > 0x01fffffdULL) {
      lcnf_panic(rt, 3ULL);
      return 0ULL;
    }
    u64 scr = bn_require_scratch(rt, 2ULL * na + ws + 1ULL);
    na = bn_load_nat(a, scr);
    u64 rn = bn_shl(scr, na, ws, bs, scr + 8ULL * na);
    return bn_nat_from_limbs(rt, scr + 8ULL * na, rn);
  }
  u64 na = bn_nat_len(a);
  u64 nb = bn_nat_len(b);
  if (na > 0x01fffffdULL || nb > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 scr = bn_require_scratch(rt, na + nb + maxn + 1ULL);
  u64 bufA = scr;
  u64 bufB = scr + 8ULL * na;
  u64 bufOut = scr + 8ULL * (na + nb);
  na = bn_load_nat(a, bufA);
  nb = bn_load_nat(b, bufB);
  u64 b_op = op - 10ULL;
  u64 rn = bn_bitwise(b_op, bufA, na, bufB, nb, bufOut);
  return bn_nat_from_limbs(rt, bufOut, rn);
}

u64 lcnf_nat_slow(u64 rt, u64 op, u64 a, u64 b) {
  if ((op >= 1ULL && op <= 8ULL) || op == 17ULL) {
    return lcnf_nat_arith(rt, op, a, b);
  }
  if ((op >= 9ULL && op <= 15ULL) || op == 19ULL) {
    return lcnf_nat_bits(rt, op, a, b);
  }
  if (op == 16ULL) {
    return bn_nat_pow(rt, a, b);
  }
  if (op == 18ULL) {
    return bn_nat_gcd(rt, a, b);
  }
  lcnf_panic(rt, 5ULL);
  return 0ULL;
}

u64 lcnf_int_conv(u64 rt, u64 op, u64 a) {
  if (op == 1ULL) {
    if ((a & 1ULL) != 0ULL) {
      u64 v = a >> 1;
      if (v < (1ULL << 62)) {
        return (v << 1) | 1ULL;
      }
      u64 p = lcnf_nat_alloc(rt, 1ULL);
      ((u64 *)p)[2ULL] = v;
      return p;
    }
    return a;
  }
  if (op == 13ULL) {
    i64 sv = (i64)a;
    i64 lim = (i64)(1ULL << 62);
    if (sv >= -lim && sv < lim) {
      return (((u64)sv) << 1) | 1ULL;
    }
    u64 neg = (sv < 0) ? 1ULL : 0ULL;
    u64 mag = (neg != 0ULL) ? (0ULL - (u64)sv) : (u64)sv;
    u64 p = lcnf_nat_alloc(rt, 1ULL);
    if (neg != 0ULL) {
      *(u64 *)p = *(u64 *)p | (1ULL << 48);
    }
    ((u64 *)p)[2ULL] = mag;
    return p;
  }
  if (op == 16ULL) {
    if ((a & 1ULL) != 0ULL) {
      i64 sv = ((i64)a) >> 1;
      return (sv >= 0) ? 1ULL : 0ULL;
    }
    u64 hdr = *(u64 *)a;
    return (((hdr >> 48) & 0xffULL) == 0ULL) ? 1ULL : 0ULL;
  }
  if (op == 2ULL) {
    if ((a & 1ULL) != 0ULL) {
      u64 v = (a >> 1) + 1ULL;
      if (v <= (1ULL << 62)) {
        u64 u = 0ULL - v;
        return (u << 1) | 1ULL;
      }
      u64 p = lcnf_nat_alloc(rt, 1ULL);
      *(u64 *)p = *(u64 *)p | (1ULL << 48);
      ((u64 *)p)[2ULL] = v;
      return p;
    }
    u64 na = bn_nat_len(a);
    if (na > 0x01fffffdULL) {
      lcnf_panic(rt, 2ULL);
      return 0ULL;
    }
    u64 scr = bn_require_scratch(rt, na + 1ULL);
    u64 out_n = bn_add_one(a + 16ULL, na, scr);
    bn_dec_nat(rt, a);
    return bn_int_from_limbs(rt, 1ULL, scr, out_n);
  }
  u64 na = bn_int_len(a);
  if (na == 0ULL) {
    return 1ULL;
  }
  if (na > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 scr = bn_require_scratch(rt, na);
  u64 info = bn_load_int(a, scr);
  u64 lenA = info >> 1;
  u64 negA = info & 1ULL;
  if (op == 3ULL) {
    return bn_int_from_limbs(rt, (lenA == 0ULL) ? 0ULL : (1ULL - negA), scr, lenA);
  }
  if (op == 9ULL) {
    return bn_nat_from_limbs(rt, scr, lenA);
  }
  lcnf_panic(rt, 6ULL);
  return 0ULL;
}

u64 lcnf_int_addsub_cmp(u64 rt, u64 op, u64 a, u64 b) {
  u64 na = bn_int_len(a);
  u64 nb = bn_int_len(b);
  if (na > 0x01fffffdULL || nb > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 scr = bn_require_scratch(rt, na + nb + maxn + 1ULL);
  u64 bufA = scr;
  u64 bufB = scr + 8ULL * na;
  u64 bufOut = scr + 8ULL * (na + nb);
  u64 infoA = bn_load_int(a, bufA);
  u64 infoB = bn_load_int(b, bufB);
  u64 lenA = infoA >> 1;
  u64 negA = infoA & 1ULL;
  u64 lenB = infoB >> 1;
  u64 negB = infoB & 1ULL;
  if (op == 4ULL || op == 5ULL) {
    u64 negB_eff = negB;
    if (op == 5ULL && lenB > 0ULL) {
      negB_eff = 1ULL - negB;
    }
    if (lenA == 0ULL) {
      return bn_int_from_limbs(rt, negB_eff, bufB, lenB);
    }
    if (lenB == 0ULL) {
      return bn_int_from_limbs(rt, negA, bufA, lenA);
    }
    if (negA == negB_eff) {
      u64 rn = bn_add(bufA, lenA, bufB, lenB, bufOut);
      return bn_int_from_limbs(rt, negA, bufOut, rn);
    }
    i64 c = bn_cmp(bufA, lenA, bufB, lenB);
    if (c == 0) {
      return 1ULL;
    }
    if (c > 0) {
      u64 rn = bn_sub(bufA, lenA, bufB, lenB, bufOut);
      return bn_int_from_limbs(rt, negA, bufOut, rn);
    }
    u64 rn = bn_sub(bufB, lenB, bufA, lenA, bufOut);
    return bn_int_from_limbs(rt, negB_eff, bufOut, rn);
  }
  i64 cmp = 0;
  if (negA != negB) {
    cmp = (negA != 0ULL) ? -1 : 1;
  } else {
    i64 mc = bn_cmp(bufA, lenA, bufB, lenB);
    cmp = (negA != 0ULL) ? -mc : mc;
  }
  if (op == 10ULL) {
    return (cmp == 0) ? 1ULL : 0ULL;
  }
  if (op == 11ULL) {
    return (cmp < 0) ? 1ULL : 0ULL;
  }
  return (cmp <= 0) ? 1ULL : 0ULL;
}

u64 lcnf_int_muldiv(u64 rt, u64 op, u64 a, u64 b) {
  u64 na = bn_int_len(a);
  u64 nb = bn_int_len(b);
  if (na > 0x01fffffdULL || nb > 0x01fffffdULL) {
    lcnf_panic(rt, 2ULL);
    return 0ULL;
  }
  u64 maxn = (na > nb) ? na : nb;
  u64 scr = bn_require_scratch(rt, 2ULL * (na + nb) + maxn + 2ULL);
  u64 bufA = scr;
  u64 bufB = scr + 8ULL * na;
  u64 infoA = bn_load_int(a, bufA);
  u64 infoB = bn_load_int(b, bufB);
  u64 lenA = infoA >> 1;
  u64 negA = infoA & 1ULL;
  u64 lenB = infoB >> 1;
  u64 negB = infoB & 1ULL;
  if (op == 6ULL) {
    if (lenA == 0ULL || lenB == 0ULL) {
      return 1ULL;
    }
    u64 bufOut = scr + 8ULL * (na + nb);
    u64 rn = bn_mul(bufA, lenA, bufB, lenB, bufOut);
    return bn_int_from_limbs(rt, negA ^ negB, bufOut, rn);
  }
  if (lenB == 0ULL) {
    if (op == 7ULL || op == 14ULL) {
      return 1ULL;
    }
    return bn_int_from_limbs(rt, negA, bufA, lenA);
  }
  u64 bufQ = scr + 8ULL * (na + nb);
  u64 bufR = bufQ + 8ULL * na;
  u64 bufOut = bufR + 8ULL * nb;
  u64 qn = 0ULL;
  u64 rn = 0ULL;
  if (bn_cmp(bufA, lenA, bufB, lenB) < 0) {
    bn_copy(bufR, bufA, lenA);
    rn = lenA;
  } else {
    bn_divmod(bufA, lenA, bufB, lenB, bufQ, bufR);
    qn = bn_trim(bufQ, lenA);
    rn = bn_trim(bufR, lenB);
  }
  if (op == 14ULL) {
    return bn_int_from_limbs(rt, (qn == 0ULL) ? 0ULL : (negA ^ negB), bufQ, qn);
  }
  if (op == 15ULL) {
    return bn_int_from_limbs(rt, (rn == 0ULL) ? 0ULL : negA, bufR, rn);
  }
  if (op == 7ULL) {
    if (negA != 0ULL && rn != 0ULL) {
      u64 q1n = bn_add_one(bufQ, qn, bufOut);
      return bn_int_from_limbs(rt, negA ^ negB, bufOut, q1n);
    }
    return bn_int_from_limbs(rt, (qn == 0ULL) ? 0ULL : (negA ^ negB), bufQ, qn);
  }
  if (negA == 0ULL || rn == 0ULL) {
    return bn_int_from_limbs(rt, 0ULL, bufR, rn);
  }
  u64 r1n = bn_sub(bufB, lenB, bufR, rn, bufOut);
  return bn_int_from_limbs(rt, 0ULL, bufOut, r1n);
}

u64 lcnf_int_op(u64 rt, u64 op, u64 a, u64 b) {
  if (op == 1ULL || op == 2ULL || op == 3ULL || op == 9ULL || op == 13ULL || op == 16ULL) {
    return lcnf_int_conv(rt, op, a);
  }
  if (op == 4ULL || op == 5ULL || (op >= 10ULL && op <= 12ULL)) {
    return lcnf_int_addsub_cmp(rt, op, a, b);
  }
  if (op == 6ULL || op == 7ULL || op == 8ULL || op == 14ULL || op == 15ULL) {
    return lcnf_int_muldiv(rt, op, a, b);
  }
  lcnf_panic(rt, 6ULL);
  return 0ULL;
}
"

theorem LcnfC0BaseRt_sizeof_eq : LcnfC0BaseRt.sizeof = 33672 := by decide
theorem LcnfC0BigNumRt_sizeof_eq : LcnfC0BigNumRt.sizeof = 33688 := by decide

theorem rtR1_fns_wf : ∀ f ∈ rtR1_fns, f.Wf := by
  intro f hf
  simp only [rtR1_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact rt_scratch_wf
  · exact rt_scratch_cap_wf
  · exact lcnf_nat_alloc_wf
  · exact bn_dec_nat_wf
  · exact bn_require_scratch_wf
  · exact bn_trim_wf
  · exact bn_copy_wf
  · exact bn_zero_wf
  · exact bn_nat_from_limbs_wf
  · exact bn_int_from_limbs_wf
  · exact bn_nat_len_wf
  · exact bn_int_len_wf
  · exact bn_load_nat_wf
  · exact bn_load_int_wf
  · exact bn_cmp_fixed_wf
  · exact bn_cmp_wf
  · exact bn_add_wf
  · exact bn_add_one_wf
  · exact bn_sub_wf
  · exact bn_sub_one_wf
  · exact bn_mul_wf
  · exact bn_bitwise_wf
  · exact bn_shl_wf
  · exact bn_shr_wf
  · exact bn_divmod_wf
  · exact bn_nat_pow_wf
  · exact bn_nat_gcd_wf
  · exact lcnf_nat_arith_wf
  · exact lcnf_nat_bits_wf
  · exact lcnf_nat_slow_wf
  · exact lcnf_int_conv_wf
  · exact lcnf_int_addsub_cmp_wf
  · exact lcnf_int_muldiv_wf
  · exact lcnf_int_op_wf

def rtR1Mod : LeanQbe.T.Module :=
  { fns := rtR1_fns
    externs :=
      [ { name := "lcnf_alloc", as := [i64, i64], rs := [i64] }
      , { name := "lcnf_dec_ref_cold", as := [i64, i64], rs := [] } ]
    exits := ["lcnf_panic"] }

theorem rtR1_checkAcyclic : rtR1Mod.checkAcyclic = true := by
  t_kernel_rfl

end

end LeanQbe.T.LeanLCNF
