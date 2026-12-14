/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Verified C0 Canonical `GeomVert`-ID STEP AP214 Serializer (`BRep/Src/StepExport.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `rodata`, zero `externs`,
zero `exits`, zero `malloc`, zero `&local`, zero recursion, `<= 5` GPR args/fn Extended C0
ISO-10303-21 / AP214 serializer with:
* Exact closed-form 6-tier pairwise-disjoint canonical entity IDs (`cp_id(i) = 10 + 2*i`,
  `vp_id(i) = 10 + 2*i + 1`, zero vertex aliasing!).
* Deterministic pure-GPR fixed-point decimal formatting (`10^-6` units, zero libc `snprintf`).
* Strict fail-safe `[buf, buf + cap)` bounds checking via sticky overflow sentinel `BREP_STEP_OVF`.
* Full canonical topology & closed `EDGE_LOOP` validation (`0` degenerate edges, `0` broken loops).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.StepExport

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_step_export_types.h" "
#ifndef LEANQBE_BREP_STEP_EXPORT_TYPES_H
#define LEANQBE_BREP_STEP_EXPORT_TYPES_H

#include \"brep_types.h\"

/* Sticky overflow sentinel and count/capacity caps (all entity IDs stay < 2^33). */
#define BREP_STEP_OVF       0xFFFFFFFFFFFFFFFFULL
#define BREP_STEP_MAX_COUNT 0x0FFFFFFFULL
#define BREP_STEP_MAX_CAP   0x0FFFFFFFFFFFFFFFULL

/* Analytic surface kinds matching brep_exact_core.c. */
#define BREP_STEP_SURF_PLANE    1u
#define BREP_STEP_SURF_CYLINDER 2u
#define BREP_STEP_SURF_SPHERE   3u
#define BREP_STEP_SURF_CONE     4u
#define BREP_STEP_SURF_TORUS    5u

/* 32-byte canonical GeomVert record (LP64 ABI locked, stride << 5). */
typedef struct {
  u64 geom_vert_id; /* offset 0:  canonical GeomVert index (must equal array index i) */
  i64 x_um;         /* offset 8:  exact fixed-point X coordinate (x_um / 10^6) */
  i64 y_um;         /* offset 16: exact fixed-point Y coordinate (y_um / 10^6) */
  i64 z_um;         /* offset 24: exact fixed-point Z coordinate (z_um / 10^6) */
} BrepStepVert;

_Static_assert(sizeof(BrepStepVert) == 32, \"BrepStepVert must be 32 bytes\");
_Static_assert(offsetof(BrepStepVert, x_um) == 8, \"BrepStepVert.x_um offset\");
_Static_assert(offsetof(BrepStepVert, z_um) == 24, \"BrepStepVert.z_um offset\");

/* 64-byte canonical GeomEdge record (LP64 ABI locked, stride << 6). */
typedef struct {
  u64 geom_edge_id; /* offset 0:  canonical GeomEdge index (must equal array index e) */
  u32 v_start;      /* offset 8:  canonical start GeomVert index (< n_verts) */
  u32 v_end;        /* offset 12: canonical end GeomVert index (< n_verts, != v_start) */
  i64 dir_x_um;     /* offset 16: unit direction X (10^-6) */
  i64 dir_y_um;     /* offset 24: unit direction Y (10^-6) */
  i64 dir_z_um;     /* offset 32: unit direction Z (10^-6) */
  u64 len_um;       /* offset 40: positive edge length (10^-6, > 0) */
  u32 curve_kind;   /* offset 48: 1 = LINE */
  u32 flags;        /* offset 52: reserved */
  u64 pad;          /* offset 56 */
} BrepStepEdge;

_Static_assert(sizeof(BrepStepEdge) == 64, \"BrepStepEdge must be 64 bytes\");
_Static_assert(offsetof(BrepStepEdge, v_start) == 8, \"BrepStepEdge.v_start offset\");
_Static_assert(offsetof(BrepStepEdge, dir_x_um) == 16, \"BrepStepEdge.dir_x_um offset\");
_Static_assert(offsetof(BrepStepEdge, len_um) == 40, \"BrepStepEdge.len_um offset\");

/* 16-byte oriented half-edge record (LP64 ABI locked, stride << 4). */
typedef struct {
  u32 geom_edge_id; /* offset 0:  canonical GeomEdge index (< n_edges) */
  u32 sense;        /* offset 4:  1 = .T. (forward), 0 = .F. (reversed) */
  u32 loop_id;      /* offset 8:  parent loop index (< n_loops) */
  u32 pad;          /* offset 12 */
} BrepStepHe;

_Static_assert(sizeof(BrepStepHe) == 16, \"BrepStepHe must be 16 bytes\");
_Static_assert(offsetof(BrepStepHe, sense) == 4, \"BrepStepHe.sense offset\");

/* 16-byte edge-loop record (LP64 ABI locked, stride << 4). */
typedef struct {
  u32 he_start; /* offset 0:  start index into hes[] */
  u32 he_cnt;   /* offset 4:  half-edge count (>= 2, he_start + he_cnt <= n_hes) */
  u32 is_outer; /* offset 8:  1 = FACE_OUTER_BOUND, 0 = FACE_BOUND */
  u32 face_id;  /* offset 12: parent face index (< n_faces) */
} BrepStepLoop;

_Static_assert(sizeof(BrepStepLoop) == 16, \"BrepStepLoop must be 16 bytes\");
_Static_assert(offsetof(BrepStepLoop, is_outer) == 8, \"BrepStepLoop.is_outer offset\");

/* 128-byte face & analytic surface placement record (LP64 ABI locked, stride << 7). */
typedef struct {
  u32 face_id;    /* offset 0:   canonical face index (must equal array index f) */
  u32 sheet_id;   /* offset 4:   parent shell/sheet index (< n_sheets) */
  u32 surf_kind;  /* offset 8:   1=PLANE, 2=CYL, 3=SPH, 4=CONE, 5=TORUS, else SURFACE */
  u32 orient;     /* offset 12:  1 = .T., 0 = .F. */
  u32 loop_start; /* offset 16:  start index into loops[] */
  u32 loop_cnt;   /* offset 20:  loop count (>= 1, loop_start + loop_cnt <= n_loops) */
  i64 orig_x_um;  /* offset 24:  surface origin X (10^-6) */
  i64 orig_y_um;  /* offset 32:  surface origin Y (10^-6) */
  i64 orig_z_um;  /* offset 40:  surface origin Z (10^-6) */
  i64 ax_x_um;    /* offset 48:  surface Z-axis X (10^-6) */
  i64 ax_y_um;    /* offset 56:  surface Z-axis Y (10^-6) */
  i64 ax_z_um;    /* offset 64:  surface Z-axis Z (10^-6) */
  i64 ref_x_um;   /* offset 72:  surface X-ref X (10^-6) */
  i64 ref_y_um;   /* offset 80:  surface X-ref Y (10^-6) */
  i64 ref_z_um;   /* offset 88:  surface X-ref Z (10^-6) */
  u64 r_major_um; /* offset 96:  major radius / cone angle param (10^-6) */
  u64 r_minor_um; /* offset 104: minor radius for torus (10^-6) */
  u64 pad0;       /* offset 112 */
  u64 pad1;       /* offset 120 */
} BrepStepFace;

_Static_assert(sizeof(BrepStepFace) == 128, \"BrepStepFace must be 128 bytes\");
_Static_assert(offsetof(BrepStepFace, orig_x_um) == 24, \"BrepStepFace.orig_x_um offset\");
_Static_assert(offsetof(BrepStepFace, r_major_um) == 96, \"BrepStepFace.r_major_um offset\");

/* 96-byte top-level scene descriptor passed to all verified STEP emitters (LP64 ABI locked). */
typedef struct {
  const BrepStepVert *verts;    /* offset 0  */
  u64                 n_verts;  /* offset 8  */
  const BrepStepEdge *edges;    /* offset 16 */
  u64                 n_edges;  /* offset 24 */
  const BrepStepHe   *hes;      /* offset 32 */
  u64                 n_hes;    /* offset 40 */
  const BrepStepLoop *loops;    /* offset 48 */
  u64                 n_loops;  /* offset 56 */
  const BrepStepFace *faces;    /* offset 64 */
  u64                 n_faces;  /* offset 72 */
  u64                 n_sheets; /* offset 80 */
  u64                 flags;    /* offset 88 */
} BrepStepDesc;

_Static_assert(sizeof(BrepStepDesc) == 96, \"BrepStepDesc must be 96 bytes\");
_Static_assert(offsetof(BrepStepDesc, faces) == 64, \"BrepStepDesc.faces offset\");
_Static_assert(offsetof(BrepStepDesc, n_sheets) == 80, \"BrepStepDesc.n_sheets offset\");

#endif
"

brep_c0! brepStepExport "
#include \"brep_step_export_types.h\"

/* ============================================================================
 * Tier A & B: Bounded Sticky-Sentinel Byte Stream & Fixed-Point Decimal Primitives
 * ============================================================================ */

/* 1. Write `len` (<= 8) little-endian ASCII bytes from `packed` into buf[pos..pos+len). */
u64 brep_step_put_chunk(u8 *buf, u64 cap, u64 pos, u64 packed, u64 len) {
  if (pos == BREP_STEP_OVF || len > 8ULL || len > cap || pos > cap - len) {
    return BREP_STEP_OVF;
  }
  u64 v = packed;
  u64 k = 0ULL;
  while (k < len) {
    buf[pos + k] = (u8)(v & 0xFFULL);
    v = v >> 8ULL;
    k = k + 1ULL;
  }
  return pos + len;
}

/* 2. Write 16 packed little-endian ASCII bytes from two u64 words. */
u64 brep_step_put_str16(u8 *buf, u64 cap, u64 pos, u64 w0, u64 w1) {
  pos = brep_step_put_chunk(buf, cap, pos, w0, 8ULL);
  return brep_step_put_chunk(buf, cap, pos, w1, 8ULL);
}

/* 3. Exact base-10 ASCII digit count of unsigned 64-bit integer `v` (1..20). */
u64 brep_step_dec_len(u64 v) {
  if (v < 10ULL) {
    return 1ULL;
  }
  u64 n = 0ULL;
  while (v > 0ULL) {
    n = n + 1ULL;
    v = v / 10ULL;
  }
  return n;
}

/* 4. Write unsigned base-10 decimal ASCII digits of `v` into buf[pos..pos+len). */
u64 brep_step_put_u64(u8 *buf, u64 cap, u64 pos, u64 v) {
  u64 len = brep_step_dec_len(v);
  if (pos == BREP_STEP_OVF || len > cap || pos > cap - len) {
    return BREP_STEP_OVF;
  }
  u64 end = pos + len;
  if (v == 0ULL) {
    buf[pos] = (u8)48;
    return end;
  }
  u64 cur = end;
  while (v > 0ULL) {
    cur = cur - 1ULL;
    u64 q = v / 10ULL;
    u64 rem = v - q * 10ULL;
    buf[cur] = (u8)(48ULL + rem);
    v = q;
  }
  return end;
}

/* 5. Write exactly 6 zero-padded base-10 ASCII digits for `v mod 10^6`. */
u64 brep_step_put_u64_zpad6(u8 *buf, u64 cap, u64 pos, u64 v) {
  if (pos == BREP_STEP_OVF || 6ULL > cap || pos > cap - 6ULL) {
    return BREP_STEP_OVF;
  }
  u64 cur = pos + 6ULL;
  u64 k = 0ULL;
  while (k < 6ULL) {
    cur = cur - 1ULL;
    u64 q = v / 10ULL;
    u64 rem = v - q * 10ULL;
    buf[cur] = (u8)(48ULL + rem);
    v = q;
    k = k + 1ULL;
  }
  return pos + 6ULL;
}

/* 6. Write unsigned fixed-point ISO-10303-21 REAL `mag / 10^6` (`<whole>.<6 digits>`). */
u64 brep_step_put_u64_fixed6(u8 *buf, u64 cap, u64 pos, u64 mag) {
  u64 whole = mag / 1000000ULL;
  u64 frac = mag - whole * 1000000ULL;
  pos = brep_step_put_u64(buf, cap, pos, whole);
  pos = brep_step_put_chunk(buf, cap, pos, 46ULL, 1ULL);
  return brep_step_put_u64_zpad6(buf, cap, pos, frac);
}

/* 7. Write signed fixed-point ISO-10303-21 REAL `v / 10^6` (overflow-free even at INT64_MIN). */
u64 brep_step_put_fixed6(u8 *buf, u64 cap, u64 pos, i64 v) {
  if (v < 0LL) {
    pos = brep_step_put_chunk(buf, cap, pos, 45ULL, 1ULL);
    u64 mag = 0ULL - (u64)v;
    return brep_step_put_u64_fixed6(buf, cap, pos, mag);
  }
  return brep_step_put_u64_fixed6(buf, cap, pos, (u64)v);
}

/* 8. Write canonical STEP entity reference `#<id>`. */
u64 brep_step_put_ref(u8 *buf, u64 cap, u64 pos, u64 id) {
  pos = brep_step_put_chunk(buf, cap, pos, 35ULL, 1ULL);
  return brep_step_put_u64(buf, cap, pos, id);
}

/* 9. Write single ASCII separator byte followed by signed fixed-point REAL. */
u64 brep_step_put_fixed6_sep(u8 *buf, u64 cap, u64 pos, i64 v, u64 sep) {
  pos = brep_step_put_chunk(buf, cap, pos, sep, 1ULL);
  return brep_step_put_fixed6(buf, cap, pos, v);
}

/* 10. Write STEP Boolean literal `.T.` (b != 0) or `.F.` (b == 0). */
u64 brep_step_put_bool(u8 *buf, u64 cap, u64 pos, u64 b) {
  if (b != 0ULL) {
    return brep_step_put_chunk(buf, cap, pos, 0x00000000002E542EULL, 3ULL);
  }
  return brep_step_put_chunk(buf, cap, pos, 0x00000000002E462EULL, 3ULL);
}

/* ============================================================================
 * Tier C: ISO-10303-21 Header / Footer & Canonical Topology / Loop Validators
 * ============================================================================ */

/* 11. Emit ISO-10303-21 / AP214 header + DATA; opener (214 bytes). */
u64 brep_step_emit_header(u8 *buf, u64 cap, u64 pos) {
  pos = brep_step_put_str16(buf, cap, pos, 0x303330312D4F5349ULL, 0x45480A3B31322D33ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x49460A3B52454441ULL, 0x52435345445F454CULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x28284E4F49545049ULL, 0x6562516E61654C27ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x5041207065524220ULL, 0x32272C2927343132ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x49460A3B2927313BULL, 0x28454D414E5F454CULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x74732E7065726227ULL, 0x36323032272C2770ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x305434312D32312DULL, 0x2730303A30303A30ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x277065726227282CULL, 0x272C292727282C29ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x2927272C27272C27ULL, 0x535F454C49460A3BULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x272828414D454843ULL, 0x49544F4D4F545541ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x47495345445F4556ULL, 0x20302031207B204EULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x3132203330333031ULL, 0x2031203120312034ULL);
  pos = brep_step_put_str16(buf, cap, pos, 0x0A3B2929277D2031ULL, 0x0A3B434553444E45ULL);
  return brep_step_put_chunk(buf, cap, pos, 0x00000A3B41544144ULL, 6ULL);
}

/* 12. Emit ISO-10303-21 footer: ENDSEC; END-ISO-10303-21; (26 bytes). */
u64 brep_step_emit_footer(u8 *buf, u64 cap, u64 pos) {
  pos = brep_step_put_str16(buf, cap, pos, 0x0A3B434553444E45ULL, 0x2D4F53492D444E45ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x31322D3330333031ULL, 8ULL);
  return brep_step_put_chunk(buf, cap, pos, 0x0000000000000A3BULL, 2ULL);
}

/* 13. Validate counts, canonical GeomVert bijection indexing, and non-degenerate GeomEdges. */
u64 brep_step_validate_verts_edges(const BrepStepDesc *desc) {
  u64 nv = desc->n_verts;
  u64 ne = desc->n_edges;
  u64 nh = desc->n_hes;
  u64 nl = desc->n_loops;
  u64 nf = desc->n_faces;
  u64 ns = desc->n_sheets;
  if (nv == 0ULL || nv > BREP_STEP_MAX_COUNT || ne == 0ULL || ne > BREP_STEP_MAX_COUNT ||
      nh == 0ULL || nh > BREP_STEP_MAX_COUNT || nl == 0ULL || nl > BREP_STEP_MAX_COUNT ||
      nf == 0ULL || nf > BREP_STEP_MAX_COUNT || ns == 0ULL || ns > BREP_STEP_MAX_COUNT) {
    return BREP_ERR_CERT_FAIL;
  }
  const BrepStepVert *verts = desc->verts;
  u64 i = 0ULL;
  while (i < nv) {
    if (verts[i].geom_vert_id != i) {
      return BREP_ERR_CERT_FAIL;
    }
    i = i + 1ULL;
  }
  const BrepStepEdge *edges = desc->edges;
  u64 e = 0ULL;
  while (e < ne) {
    u64 eid = edges[e].geom_edge_id;
    u64 vs = (u64)edges[e].v_start;
    u64 ve = (u64)edges[e].v_end;
    u64 ln = edges[e].len_um;
    if (eid != e || vs >= nv || ve >= nv || vs == ve || ln == 0ULL) {
      return BREP_ERR_CERT_FAIL;
    }
    e = e + 1ULL;
  }
  return BREP_OK;
}

/* 14. Validate half-edges, loops, and faces index/flag ranges. */
u64 brep_step_validate_topo(const BrepStepDesc *desc) {
  u64 ne = desc->n_edges;
  u64 nh = desc->n_hes;
  u64 nl = desc->n_loops;
  u64 nf = desc->n_faces;
  u64 ns = desc->n_sheets;
  const BrepStepHe *hes = desc->hes;
  u64 h = 0ULL;
  while (h < nh) {
    u64 ge = (u64)hes[h].geom_edge_id;
    u64 sn = (u64)hes[h].sense;
    u64 lp = (u64)hes[h].loop_id;
    if (ge >= ne || sn > 1ULL || lp >= nl) {
      return BREP_ERR_CERT_FAIL;
    }
    h = h + 1ULL;
  }
  const BrepStepLoop *loops = desc->loops;
  u64 l = 0ULL;
  while (l < nl) {
    u64 hs = (u64)loops[l].he_start;
    u64 hc = (u64)loops[l].he_cnt;
    u64 io = (u64)loops[l].is_outer;
    u64 fi = (u64)loops[l].face_id;
    if (hc < 2ULL || hs > nh || hc > nh - hs || io > 1ULL || fi >= nf) {
      return BREP_ERR_CERT_FAIL;
    }
    l = l + 1ULL;
  }
  const BrepStepFace *faces = desc->faces;
  u64 f = 0ULL;
  while (f < nf) {
    u64 fid = (u64)faces[f].face_id;
    u64 sid = (u64)faces[f].sheet_id;
    u64 ori = (u64)faces[f].orient;
    u64 ls = (u64)faces[f].loop_start;
    u64 lc = (u64)faces[f].loop_cnt;
    if (fid != f || sid >= ns || ori > 1ULL || lc == 0ULL || ls > nl || lc > nl - ls) {
      return BREP_ERR_CERT_FAIL;
    }
    f = f + 1ULL;
  }
  return BREP_OK;
}

/* 15. Validate every EDGE_LOOP forms a strictly closed canonical GeomVert chain. */
u64 brep_step_validate_loops(const BrepStepDesc *desc) {
  const BrepStepEdge *edges = desc->edges;
  const BrepStepHe *hes = desc->hes;
  const BrepStepLoop *loops = desc->loops;
  u64 nl = desc->n_loops;
  u64 l = 0ULL;
  while (l < nl) {
    u64 hs = (u64)loops[l].he_start;
    u64 hc = (u64)loops[l].he_cnt;
    u64 k = 0ULL;
    while (k < hc) {
      u64 h0 = hs + k;
      u64 k1 = k + 1ULL;
      u64 h1 = hs;
      if (k1 < hc) {
        h1 = hs + k1;
      }
      u64 e0 = (u64)hes[h0].geom_edge_id;
      u64 s0 = (u64)hes[h0].sense;
      u64 e1 = (u64)hes[h1].geom_edge_id;
      u64 s1 = (u64)hes[h1].sense;
      u64 end0 = (u64)edges[e0].v_start;
      if (s0 != 0ULL) {
        end0 = (u64)edges[e0].v_end;
      }
      u64 start1 = (u64)edges[e1].v_end;
      if (s1 != 0ULL) {
        start1 = (u64)edges[e1].v_start;
      }
      if (end0 != start1) {
        return BREP_ERR_CERT_FAIL;
      }
      k = k + 1ULL;
    }
    l = l + 1ULL;
  }
  return BREP_OK;
}

/* ============================================================================
 * Tier D: Per-Entity & Per-Section Canonical STEP AP214 Emitters
 * ============================================================================ */

/* 16. Emit canonical CARTESIAN_POINT + VERTEX_POINT for GeomVert vi. */
u64 brep_step_emit_vert_one(const BrepStepDesc *desc, u64 vi, u8 *buf, u64 cap, u64 pos) {
  const BrepStepVert *verts = desc->verts;
  u64 cp = 10ULL + vi * 2ULL;
  u64 vp = cp + 1ULL;
  pos = brep_step_put_ref(buf, cap, pos, cp);
  pos = brep_step_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000005F76672728ULL, 5ULL);
  pos = brep_step_put_u64(buf, cap, pos, vi);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, verts[vi].x_um, 40ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, verts[vi].y_um, 44ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, verts[vi].z_um, 44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, vp);
  pos = brep_step_put_str16(buf, cap, pos, 0x5F5845545245563DULL, 0x762728544E494F50ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000005F70ULL, 2ULL);
  pos = brep_step_put_u64(buf, cap, pos, vi);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_step_put_ref(buf, cap, pos, cp);
  return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* 17. Emit all canonical GeomVert CARTESIAN_POINT + VERTEX_POINT pairs. */
u64 brep_step_emit_verts(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 nv = desc->n_verts;
  u64 i = 0ULL;
  while (i < nv) {
    pos = brep_step_emit_vert_one(desc, i, buf, cap, pos);
    if (pos == BREP_STEP_OVF) {
      return BREP_STEP_OVF;
    }
    i = i + 1ULL;
  }
  return pos;
}

/* 18. Emit DIRECTION + VECTOR + LINE + EDGE_CURVE for canonical GeomEdge ei. */
u64 brep_step_emit_edge_one(const BrepStepDesc *desc, u64 ei, u8 *buf, u64 cap, u64 pos) {
  const BrepStepEdge *edges = desc->edges;
  u64 base = 10ULL + desc->n_verts * 2ULL;
  u64 d_id = base + ei * 4ULL;
  u64 v_id = d_id + 1ULL;
  u64 c_id = d_id + 2ULL;
  u64 ec_id = d_id + 3ULL;
  u64 vs = (u64)edges[ei].v_start;
  u64 ve = (u64)edges[ei].v_end;
  pos = brep_step_put_ref(buf, cap, pos, d_id);
  pos = brep_step_put_chunk(buf, cap, pos, 0x495443455249443DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00002C2727284E4FULL, 6ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, edges[ei].dir_x_um, 40ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, edges[ei].dir_y_um, 44ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, edges[ei].dir_z_um, 44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, v_id);
  pos = brep_step_put_chunk(buf, cap, pos, 0x28524F544345563DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00000000002C2727ULL, 3ULL);
  pos = brep_step_put_ref(buf, cap, pos, d_id);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_u64_fixed6(buf, cap, pos, edges[ei].len_um);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  pos = brep_step_put_ref(buf, cap, pos, c_id);
  pos = brep_step_put_chunk(buf, cap, pos, 0x672728454E494C3DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000005F63ULL, 2ULL);
  pos = brep_step_put_u64(buf, cap, pos, ei);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_step_put_ref(buf, cap, pos, 10ULL + vs * 2ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_ref(buf, cap, pos, v_id);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  pos = brep_step_put_ref(buf, cap, pos, ec_id);
  pos = brep_step_put_str16(buf, cap, pos, 0x55435F454744453DULL, 0x5F63652728455652ULL);
  pos = brep_step_put_u64(buf, cap, pos, ei);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_step_put_ref(buf, cap, pos, 10ULL + vs * 2ULL + 1ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_ref(buf, cap, pos, 10ULL + ve * 2ULL + 1ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_ref(buf, cap, pos, c_id);
  return brep_step_put_chunk(buf, cap, pos, 0x000A3B292E542E2CULL, 7ULL);
}

/* 19. Emit all canonical GeomEdge records. */
u64 brep_step_emit_edges(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 ne = desc->n_edges;
  u64 i = 0ULL;
  while (i < ne) {
    pos = brep_step_emit_edge_one(desc, i, buf, cap, pos);
    if (pos == BREP_STEP_OVF) {
      return BREP_STEP_OVF;
    }
    i = i + 1ULL;
  }
  return pos;
}

/* 20. Emit all ORIENTED_EDGE records referencing canonical EDGE_CURVE IDs. */
u64 brep_step_emit_hes(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos) {
  const BrepStepHe *hes = desc->hes;
  u64 base_e = 10ULL + desc->n_verts * 2ULL;
  u64 base_h = base_e + desc->n_edges * 4ULL;
  u64 nh = desc->n_hes;
  u64 h = 0ULL;
  while (h < nh) {
    u64 oe_id = base_h + h;
    u64 ge = (u64)hes[h].geom_edge_id;
    u64 ec_id = base_e + ge * 4ULL + 3ULL;
    u64 sn = (u64)hes[h].sense;
    pos = brep_step_put_ref(buf, cap, pos, oe_id);
    pos = brep_step_put_str16(buf, cap, pos, 0x45544E4549524F3DULL, 0x2728454744455F44ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x00002C2A2C2A2C27ULL, 6ULL);
    pos = brep_step_put_ref(buf, cap, pos, ec_id);
    pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_step_put_bool(buf, cap, pos, sn);
    pos = brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
    if (pos == BREP_STEP_OVF) {
      return BREP_STEP_OVF;
    }
    h = h + 1ULL;
  }
  return pos;
}

/* 21. Emit EDGE_LOOP + FACE_OUTER_BOUND / FACE_BOUND for loop li. */
u64 brep_step_emit_loop_one(const BrepStepDesc *desc, u64 li, u8 *buf, u64 cap, u64 pos) {
  const BrepStepLoop *loops = desc->loops;
  u64 base_h = 10ULL + desc->n_verts * 2ULL + desc->n_edges * 4ULL;
  u64 base_l = base_h + desc->n_hes;
  u64 el_id = base_l + li * 2ULL;
  u64 fb_id = el_id + 1ULL;
  u64 hs = (u64)loops[li].he_start;
  u64 hc = (u64)loops[li].he_cnt;
  u64 io = (u64)loops[li].is_outer;
  pos = brep_step_put_ref(buf, cap, pos, el_id);
  pos = brep_step_put_chunk(buf, cap, pos, 0x4F4C5F454744453DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00282C272728504FULL, 7ULL);
  u64 k = 0ULL;
  while (k < hc) {
    if (k != 0ULL) {
      pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    }
    pos = brep_step_put_ref(buf, cap, pos, base_h + hs + k);
    k = k + 1ULL;
  }
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, fb_id);
  if (io != 0ULL) {
    pos = brep_step_put_str16(buf, cap, pos, 0x554F5F454341463DULL, 0x4E554F425F524554ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000002C27272844ULL, 5ULL);
  } else {
    pos = brep_step_put_chunk(buf, cap, pos, 0x4F425F454341463DULL, 8ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x002C272728444E55ULL, 7ULL);
  }
  pos = brep_step_put_ref(buf, cap, pos, el_id);
  return brep_step_put_chunk(buf, cap, pos, 0x000A3B292E542E2CULL, 7ULL);
}

/* 22. Emit all EDGE_LOOP + FACE_OUTER_BOUND / FACE_BOUND pairs. */
u64 brep_step_emit_loops(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 nl = desc->n_loops;
  u64 i = 0ULL;
  while (i < nl) {
    pos = brep_step_emit_loop_one(desc, i, buf, cap, pos);
    if (pos == BREP_STEP_OVF) {
      return BREP_STEP_OVF;
    }
    i = i + 1ULL;
  }
  return pos;
}

/* 23. Emit 3D surface placement frame for face fi (disjoint Tier-5 IDs). */
u64 brep_step_emit_face_frame(const BrepStepDesc *desc, u64 fi, u8 *buf, u64 cap, u64 pos) {
  const BrepStepFace *faces = desc->faces;
  u64 base_f = 10ULL + desc->n_verts * 2ULL + desc->n_edges * 4ULL +
               desc->n_hes + desc->n_loops * 2ULL;
  u64 fcp = base_f + fi * 6ULL;
  u64 fax = fcp + 1ULL;
  u64 fref = fcp + 2ULL;
  u64 fax2 = fcp + 3ULL;
  pos = brep_step_put_ref(buf, cap, pos, fcp);
  pos = brep_step_put_str16(buf, cap, pos, 0x495345545241433DULL, 0x544E494F505F4E41ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000002C272728ULL, 4ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].orig_x_um, 40ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].orig_y_um, 44ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].orig_z_um, 44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, fax);
  pos = brep_step_put_chunk(buf, cap, pos, 0x495443455249443DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00002C2727284E4FULL, 6ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].ax_x_um, 40ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].ax_y_um, 44ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].ax_z_um, 44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, fref);
  pos = brep_step_put_chunk(buf, cap, pos, 0x495443455249443DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00002C2727284E4FULL, 6ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].ref_x_um, 40ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].ref_y_um, 44ULL);
  pos = brep_step_put_fixed6_sep(buf, cap, pos, faces[fi].ref_z_um, 44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, fax2);
  pos = brep_step_put_str16(buf, cap, pos, 0x505F32534958413DULL, 0x544E454D4543414CULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x002C27272844335FULL, 7ULL);
  pos = brep_step_put_ref(buf, cap, pos, fcp);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_ref(buf, cap, pos, fax);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_ref(buf, cap, pos, fref);
  return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* 24. Emit analytic surface record for face fi. */
u64 brep_step_emit_face_surf(const BrepStepDesc *desc, u64 fi, u8 *buf, u64 cap, u64 pos) {
  const BrepStepFace *faces = desc->faces;
  u64 base_f = 10ULL + desc->n_verts * 2ULL + desc->n_edges * 4ULL +
               desc->n_hes + desc->n_loops * 2ULL;
  u64 fax2 = base_f + fi * 6ULL + 3ULL;
  u64 fsurf = fax2 + 1ULL;
  u64 sk = (u64)faces[fi].surf_kind;
  u64 rmaj = faces[fi].r_major_um;
  u64 rmin = faces[fi].r_minor_um;
  pos = brep_step_put_ref(buf, cap, pos, fsurf);
  if (sk == (u64)BREP_STEP_SURF_PLANE) {
    pos = brep_step_put_chunk(buf, cap, pos, 0x2728454E414C503DULL, 8ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000005F66ULL, 2ULL);
    pos = brep_step_put_u64(buf, cap, pos, fi);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_step_put_ref(buf, cap, pos, fax2);
    return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEP_SURF_CYLINDER) {
    pos = brep_step_put_str16(buf, cap, pos, 0x52444E494C59433DULL, 0x5255535F4C414349ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x5F66272845434146ULL, 8ULL);
    pos = brep_step_put_u64(buf, cap, pos, fi);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_step_put_ref(buf, cap, pos, fax2);
    pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_step_put_u64_fixed6(buf, cap, pos, rmaj);
    return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEP_SURF_SPHERE) {
    pos = brep_step_put_str16(buf, cap, pos, 0x434952454850533DULL, 0x41465255535F4C41ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x00005F6627284543ULL, 6ULL);
    pos = brep_step_put_u64(buf, cap, pos, fi);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_step_put_ref(buf, cap, pos, fax2);
    pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_step_put_u64_fixed6(buf, cap, pos, rmaj);
    return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEP_SURF_CONE) {
    pos = brep_step_put_str16(buf, cap, pos, 0x4C4143494E4F433DULL, 0x454341465255535FULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x000000005F662728ULL, 4ULL);
    pos = brep_step_put_u64(buf, cap, pos, fi);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_step_put_ref(buf, cap, pos, fax2);
    pos = brep_step_put_chunk(buf, cap, pos, 0x30303030302E302CULL, 8ULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C30ULL, 2ULL);
    pos = brep_step_put_u64_fixed6(buf, cap, pos, rmaj);
    return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  if (sk == (u64)BREP_STEP_SURF_TORUS) {
    pos = brep_step_put_str16(buf, cap, pos, 0x4144494F524F543DULL, 0x4341465255535F4CULL);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000005F66272845ULL, 5ULL);
    pos = brep_step_put_u64(buf, cap, pos, fi);
    pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
    pos = brep_step_put_ref(buf, cap, pos, fax2);
    pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_step_put_u64_fixed6(buf, cap, pos, rmaj);
    pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    pos = brep_step_put_u64_fixed6(buf, cap, pos, rmin);
    return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
  }
  pos = brep_step_put_chunk(buf, cap, pos, 0x454341465255533DULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000005F662728ULL, 4ULL);
  pos = brep_step_put_u64(buf, cap, pos, fi);
  return brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2927ULL, 4ULL);
}

/* 25. Emit full face block (frame + surface + ADVANCED_FACE) for face fi. */
u64 brep_step_emit_face_one(const BrepStepDesc *desc, u64 fi, u8 *buf, u64 cap, u64 pos) {
  const BrepStepFace *faces = desc->faces;
  u64 base_l = 10ULL + desc->n_verts * 2ULL + desc->n_edges * 4ULL + desc->n_hes;
  u64 base_f = base_l + desc->n_loops * 2ULL;
  u64 fsurf = base_f + fi * 6ULL + 4ULL;
  u64 faf = fsurf + 1ULL;
  u64 ls = (u64)faces[fi].loop_start;
  u64 lc = (u64)faces[fi].loop_cnt;
  u64 ori = (u64)faces[fi].orient;
  pos = brep_step_emit_face_frame(desc, fi, buf, cap, pos);
  pos = brep_step_emit_face_surf(desc, fi, buf, cap, pos);
  pos = brep_step_put_ref(buf, cap, pos, faf);
  pos = brep_step_put_str16(buf, cap, pos, 0x45434E415644413DULL, 0x2728454341465F44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x00000000005F6661ULL, 3ULL);
  pos = brep_step_put_u64(buf, cap, pos, fi);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000282C27ULL, 3ULL);
  u64 k = 0ULL;
  while (k < lc) {
    if (k != 0ULL) {
      pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
    }
    pos = brep_step_put_ref(buf, cap, pos, base_l + (ls + k) * 2ULL + 1ULL);
    k = k + 1ULL;
  }
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C29ULL, 2ULL);
  pos = brep_step_put_ref(buf, cap, pos, fsurf);
  pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
  pos = brep_step_put_bool(buf, cap, pos, ori);
  return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* 26. Emit all face blocks. */
u64 brep_step_emit_faces(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 nf = desc->n_faces;
  u64 i = 0ULL;
  while (i < nf) {
    pos = brep_step_emit_face_one(desc, i, buf, cap, pos);
    if (pos == BREP_STEP_OVF) {
      return BREP_STEP_OVF;
    }
    i = i + 1ULL;
  }
  return pos;
}

/* 27. Emit CLOSED_SHELL + MANIFOLD_SOLID_BREP for sheet si. */
u64 brep_step_emit_shell_one(const BrepStepDesc *desc, u64 si, u8 *buf, u64 cap, u64 pos) {
  const BrepStepFace *faces = desc->faces;
  u64 base_f = 10ULL + desc->n_verts * 2ULL + desc->n_edges * 4ULL +
               desc->n_hes + desc->n_loops * 2ULL;
  u64 nf = desc->n_faces;
  u64 base_s = base_f + nf * 6ULL;
  u64 cs_id = base_s + si * 2ULL;
  u64 msb_id = cs_id + 1ULL;
  pos = brep_step_put_ref(buf, cap, pos, cs_id);
  pos = brep_step_put_str16(buf, cap, pos, 0x5F4445534F4C433DULL, 0x7327284C4C454853ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000005F74656568ULL, 5ULL);
  pos = brep_step_put_u64(buf, cap, pos, si);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000282C27ULL, 3ULL);
  u64 first = 1ULL;
  u64 f = 0ULL;
  while (f < nf) {
    if ((u64)faces[f].sheet_id == si) {
      if (first == 0ULL) {
        pos = brep_step_put_chunk(buf, cap, pos, 44ULL, 1ULL);
      }
      pos = brep_step_put_ref(buf, cap, pos, base_f + f * 6ULL + 5ULL);
      first = 0ULL;
    }
    f = f + 1ULL;
  }
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000000A3B2929ULL, 4ULL);
  pos = brep_step_put_ref(buf, cap, pos, msb_id);
  pos = brep_step_put_str16(buf, cap, pos, 0x4C4F46494E414D3DULL, 0x5F44494C4F535F44ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x6F73272850455242ULL, 8ULL);
  pos = brep_step_put_chunk(buf, cap, pos, 0x000000005F64696CULL, 4ULL);
  pos = brep_step_put_u64(buf, cap, pos, si);
  pos = brep_step_put_chunk(buf, cap, pos, 0x0000000000002C27ULL, 2ULL);
  pos = brep_step_put_ref(buf, cap, pos, cs_id);
  return brep_step_put_chunk(buf, cap, pos, 0x00000000000A3B29ULL, 3ULL);
}

/* 28. Emit all CLOSED_SHELL + MANIFOLD_SOLID_BREP pairs. */
u64 brep_step_emit_shells(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos) {
  u64 ns = desc->n_sheets;
  u64 i = 0ULL;
  while (i < ns) {
    pos = brep_step_emit_shell_one(desc, i, buf, cap, pos);
    if (pos == BREP_STEP_OVF) {
      return BREP_STEP_OVF;
    }
    i = i + 1ULL;
  }
  return pos;
}

/* ============================================================================
 * Tier E: Top-Level Verified Canonical STEP AP214 Serializer Entrypoint
 * ============================================================================ */

/* 29. Validate canonical B-Rep tables & serialize exact ISO-10303-21 / AP214 STEP bytes. */
u64 brep_step_export_canonical(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 *out_len) {
  *out_len = 0ULL;
  if (cap > BREP_STEP_MAX_CAP) {
    return BREP_ERR_OOM;
  }
  if (brep_step_validate_verts_edges(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_step_validate_topo(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  if (brep_step_validate_loops(desc) != BREP_OK) {
    return BREP_ERR_CERT_FAIL;
  }
  u64 pos = 0ULL;
  pos = brep_step_emit_header(buf, cap, pos);
  pos = brep_step_emit_verts(desc, buf, cap, pos);
  pos = brep_step_emit_edges(desc, buf, cap, pos);
  pos = brep_step_emit_hes(desc, buf, cap, pos);
  pos = brep_step_emit_loops(desc, buf, cap, pos);
  pos = brep_step_emit_faces(desc, buf, cap, pos);
  pos = brep_step_emit_shells(desc, buf, cap, pos);
  pos = brep_step_emit_footer(buf, cap, pos);
  if (pos == BREP_STEP_OVF) {
    return BREP_ERR_OOM;
  }
  *out_len = pos;
  return BREP_OK;
}
"

def brepStepExportMod : Module :=
  { fns := brepStepExport_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.StepExport
