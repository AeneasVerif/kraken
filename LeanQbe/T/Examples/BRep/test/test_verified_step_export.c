/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live x86-64 Machine-Code Smoke & Adversarial Torture Suite for Verified C0 STEP AP214 Export
 * (`LeanQbe.T.Examples.BRep.Amd64.NativeBRepStepExport.brepStepExportReal`, <= std3, 0 sorry)
 *
 * Build & run with UBSan + ASan + LSan (against verified_brep_step_export_x64.o):
 *   gcc -c verified_brep_step_export_x64.S -o verified_brep_step_export_x64.o
 *   gcc -std=c11 -O2 -g -Wall -Wextra -Werror -fsanitize=address,undefined \
 *       test_verified_step_export.c verified_brep_step_export_x64.o -o test_verified_step_export
 *   ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 \
 *     UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 ./test_verified_step_export
 */

#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t  u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t  i64;

#define BREP_ERR_OOM       0ULL
#define BREP_OK            1ULL
#define BREP_ERR_CERT_FAIL 6ULL

#define BREP_STEP_OVF       0xFFFFFFFFFFFFFFFFULL
#define BREP_STEP_MAX_COUNT 0x0FFFFFFFULL
#define BREP_STEP_MAX_CAP   0x0FFFFFFFFFFFFFFFULL

#define BREP_STEP_SURF_PLANE    1u
#define BREP_STEP_SURF_CYLINDER 2u
#define BREP_STEP_SURF_SPHERE   3u
#define BREP_STEP_SURF_CONE     4u
#define BREP_STEP_SURF_TORUS    5u

/* Exact LP64 ABI structs matching LeanQbe/T/Examples/BRep/Src/StepExport.lean */
typedef struct {
  u64 geom_vert_id;
  i64 x_um;
  i64 y_um;
  i64 z_um;
} BrepStepVert;

_Static_assert(sizeof(BrepStepVert) == 32, "BrepStepVert size");
_Static_assert(offsetof(BrepStepVert, x_um) == 8, "BrepStepVert.x_um");
_Static_assert(offsetof(BrepStepVert, z_um) == 24, "BrepStepVert.z_um");

typedef struct {
  u64 geom_edge_id;
  u32 v_start;
  u32 v_end;
  i64 dir_x_um;
  i64 dir_y_um;
  i64 dir_z_um;
  u64 len_um;
  u32 curve_kind;
  u32 flags;
  u64 pad;
} BrepStepEdge;

_Static_assert(sizeof(BrepStepEdge) == 64, "BrepStepEdge size");
_Static_assert(offsetof(BrepStepEdge, v_start) == 8, "BrepStepEdge.v_start");
_Static_assert(offsetof(BrepStepEdge, dir_x_um) == 16, "BrepStepEdge.dir_x_um");
_Static_assert(offsetof(BrepStepEdge, len_um) == 40, "BrepStepEdge.len_um");

typedef struct {
  u32 geom_edge_id;
  u32 sense;
  u32 loop_id;
  u32 pad;
} BrepStepHe;

_Static_assert(sizeof(BrepStepHe) == 16, "BrepStepHe size");
_Static_assert(offsetof(BrepStepHe, sense) == 4, "BrepStepHe.sense");

typedef struct {
  u32 he_start;
  u32 he_cnt;
  u32 is_outer;
  u32 face_id;
} BrepStepLoop;

_Static_assert(sizeof(BrepStepLoop) == 16, "BrepStepLoop size");
_Static_assert(offsetof(BrepStepLoop, is_outer) == 8, "BrepStepLoop.is_outer");

typedef struct {
  u32 face_id;
  u32 sheet_id;
  u32 surf_kind;
  u32 orient;
  u32 loop_start;
  u32 loop_cnt;
  i64 orig_x_um;
  i64 orig_y_um;
  i64 orig_z_um;
  i64 ax_x_um;
  i64 ax_y_um;
  i64 ax_z_um;
  i64 ref_x_um;
  i64 ref_y_um;
  i64 ref_z_um;
  u64 r_major_um;
  u64 r_minor_um;
  u64 pad0;
  u64 pad1;
} BrepStepFace;

_Static_assert(sizeof(BrepStepFace) == 128, "BrepStepFace size");
_Static_assert(offsetof(BrepStepFace, orig_x_um) == 24, "BrepStepFace.orig_x_um");
_Static_assert(offsetof(BrepStepFace, r_major_um) == 96, "BrepStepFace.r_major_um");

typedef struct {
  const BrepStepVert *verts;
  u64                 n_verts;
  const BrepStepEdge *edges;
  u64                 n_edges;
  const BrepStepHe   *hes;
  u64                 n_hes;
  const BrepStepLoop *loops;
  u64                 n_loops;
  const BrepStepFace *faces;
  u64                 n_faces;
  u64                 n_sheets;
  u64                 flags;
} BrepStepDesc;

_Static_assert(sizeof(BrepStepDesc) == 96, "BrepStepDesc size");
_Static_assert(offsetof(BrepStepDesc, faces) == 64, "BrepStepDesc.faces");
_Static_assert(offsetof(BrepStepDesc, n_sheets) == 80, "BrepStepDesc.n_sheets");

/* Kernel-verified SysV x86-64 exported symbols from brepStepExportImg */
extern u64 leanqbe_brep_step_validate_verts_edges(const BrepStepDesc *desc);
extern u64 leanqbe_brep_step_validate_topo(const BrepStepDesc *desc);
extern u64 leanqbe_brep_step_validate_loops(const BrepStepDesc *desc);
extern u64 leanqbe_brep_step_emit_header(u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_header_ap242(u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_footer(u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_verts(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_edges(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_hes(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_loops(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_faces(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_emit_shells(const BrepStepDesc *desc, u8 *buf, u64 cap, u64 pos);
extern u64 leanqbe_brep_step_export_canonical(const BrepStepDesc *desc, u8 *buf, u64 cap,
                                              u64 *out_len);

#define CHECK(cond)                                                                                \
  do {                                                                                             \
    if (!(cond)) {                                                                                 \
      fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond);                           \
      exit(1);                                                                                     \
    }                                                                                              \
  } while (0)

/* ============================================================================
 * Independent C11 ISO-10303-21 STEP Parser & Structural Audit
 * ============================================================================ */

typedef struct {
  u64  id;
  char kind[40];
  char body[256];
} StepEntity;

typedef struct {
  StepEntity *ents;
  size_t      count;
  size_t      cap;
} StepTable;

static void step_table_free(StepTable *t) {
  free(t->ents);
  t->ents = NULL;
  t->count = 0;
  t->cap = 0;
}

static bool step_table_has_id(const StepTable *t, u64 id) {
  for (size_t i = 0; i < t->count; i++) {
    if (t->ents[i].id == id) return true;
  }
  return false;
}

static const StepEntity *step_table_find(const StepTable *t, u64 id) {
  for (size_t i = 0; i < t->count; i++) {
    if (t->ents[i].id == id) return &t->ents[i];
  }
  return NULL;
}

static void parse_and_audit_step(const char *txt, size_t len, StepTable *out,
                                 bool check_watertight_edges, bool expect_ap242) {
  /* 1. Envelope markers */
  CHECK(len >= 240);
  CHECK(strncmp(txt, "ISO-10303-21;\nHEADER;\n", 22) == 0);
  if (expect_ap242) {
    CHECK(strstr(txt, "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }") !=
          NULL);
  } else {
    CHECK(strstr(txt, "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }") != NULL);
  }
  const char *data_tok = strstr(txt, "ENDSEC;\nDATA;\n");
  CHECK(data_tok != NULL);
  const char *data_start = data_tok + strlen("ENDSEC;\nDATA;\n");
  const char *footer_tok = strstr(data_start, "ENDSEC;\nEND-ISO-10303-21;\n");
  CHECK(footer_tok != NULL);
  CHECK((size_t)((footer_tok + strlen("ENDSEC;\nEND-ISO-10303-21;\n")) - txt) == len);

  /* 2. Parse every #<id>=<KIND>(<body>); or #<id>=(<complex>); line in DATA section */
  out->count = 0;
  out->cap = 256;
  out->ents = (StepEntity *)calloc(out->cap, sizeof(StepEntity));
  CHECK(out->ents != NULL);

  const char *p = data_start;
  while (p < footer_tok) {
    const char *nl = memchr(p, '\n', (size_t)(footer_tok - p));
    CHECK(nl != NULL);
    CHECK(nl > p + 4);
    CHECK(*p == '#');
    char *after_id = NULL;
    unsigned long long id_val = strtoull(p + 1, &after_id, 10);
    CHECK(after_id != p + 1 && *after_id == '=');
    /* Strictly unique entity IDs */
    CHECK(!step_table_has_id(out, (u64)id_val));

    const char *lparen = memchr(after_id + 1, '(', (size_t)(nl - (after_id + 1)));
    CHECK(lparen != NULL);
    CHECK(nl[-1] == ';');
    CHECK(nl[-2] == ')');

    if (out->count == out->cap) {
      out->cap *= 2;
      out->ents = (StepEntity *)realloc(out->ents, out->cap * sizeof(StepEntity));
      CHECK(out->ents != NULL);
    }
    StepEntity *e = &out->ents[out->count++];
    e->id = (u64)id_val;
    size_t klen = (size_t)(lparen - (after_id + 1));
    CHECK(klen < sizeof(e->kind));
    if (klen == 0) {
      strcpy(e->kind, "COMPLEX");
    } else {
      memcpy(e->kind, after_id + 1, klen);
      e->kind[klen] = '\0';
    }

    size_t blen = (size_t)((nl - 2) - (lparen + 1));
    CHECK(blen < sizeof(e->body));
    memcpy(e->body, lparen + 1, blen);
    e->body[blen] = '\0';

    p = nl + 1;
  }

  /* 3. Verify 100% #ref resolution across every entity body */
  for (size_t i = 0; i < out->count; i++) {
    const char *s = out->ents[i].body;
    bool in_str = false;
    for (size_t k = 0; s[k] != '\0'; k++) {
      if (s[k] == '\'') {
        in_str = !in_str;
      } else if (!in_str && s[k] == '#') {
        char *endp = NULL;
        unsigned long long ref = strtoull(s + k + 1, &endp, 10);
        CHECK(endp != s + k + 1);
        CHECK(step_table_has_id(out, (u64)ref));
        k = (size_t)(endp - s) - 1;
      }
    }
    CHECK(!in_str);
  }

  /* 4. Optional watertight edge-use check: every EDGE_CURVE used once .T. and once .F. */
  if (check_watertight_edges) {
    size_t ec_checked = 0;
    for (size_t i = 0; i < out->count; i++) {
      if (strcmp(out->ents[i].kind, "EDGE_CURVE") != 0) continue;
      u64 ec_id = out->ents[i].id;
      int cnt_t = 0;
      int cnt_f = 0;
      char pat_t[64];
      char pat_f[64];
      snprintf(pat_t, sizeof(pat_t), "'',*,*,#%" PRIu64 ",.T.", ec_id);
      snprintf(pat_f, sizeof(pat_f), "'',*,*,#%" PRIu64 ",.F.", ec_id);
      for (size_t j = 0; j < out->count; j++) {
        if (strcmp(out->ents[j].kind, "ORIENTED_EDGE") != 0) continue;
        if (strcmp(out->ents[j].body, pat_t) == 0) cnt_t++;
        if (strcmp(out->ents[j].body, pat_f) == 0) cnt_f++;
      }
      CHECK(cnt_t == 1 && cnt_f == 1);
      ec_checked++;
    }
    CHECK(ec_checked > 0);
  }
}

/* ============================================================================
 * Canonical Cube Builder (8 GeomVerts, 12 Edges, 24 Half-Edges, 6 Loops, 6 Faces, 1 Shell)
 * ============================================================================ */

typedef struct {
  BrepStepVert verts[8];
  BrepStepEdge edges[12];
  BrepStepHe   hes[24];
  BrepStepLoop loops[6];
  BrepStepFace faces[6];
  BrepStepDesc desc;
} CubeScene;

static void init_cube_scene(CubeScene *sc, i64 x0, i64 x1, i64 y0, i64 y1, i64 z0, i64 z1) {
  memset(sc, 0, sizeof(*sc));
  const i64 coords[8][3] = {
    {x0, y0, z0}, {x1, y0, z0}, {x1, y1, z0}, {x0, y1, z0},
    {x0, y0, z1}, {x1, y0, z1}, {x1, y1, z1}, {x0, y1, z1},
  };
  for (u64 i = 0; i < 8; i++) {
    sc->verts[i].geom_vert_id = i;
    sc->verts[i].x_um = coords[i][0];
    sc->verts[i].y_um = coords[i][1];
    sc->verts[i].z_um = coords[i][2];
  }

  /* 12 canonical undirected edges */
  const u32 ev[12][2] = {
    {0, 1}, {1, 2}, {2, 3}, {3, 0}, /* bottom z=z0: 0..3 */
    {4, 5}, {5, 6}, {6, 7}, {7, 4}, /* top    z=z1: 4..7 */
    {0, 4}, {1, 5}, {2, 6}, {3, 7}, /* pillars:     8..11 */
  };
  const i64 ed[12][3] = {
    {1000000, 0, 0}, {0, 1000000, 0}, {-1000000, 0, 0}, {0, -1000000, 0},
    {1000000, 0, 0}, {0, 1000000, 0}, {-1000000, 0, 0}, {0, -1000000, 0},
    {0, 0, 1000000}, {0, 0, 1000000}, {0, 0, 1000000},  {0, 0, 1000000},
  };
  u64 len_x = (u64)(x1 - x0);
  u64 len_y = (u64)(y1 - y0);
  u64 len_z = (u64)(z1 - z0);
  if (len_x == 0) len_x = 1;
  if (len_y == 0) len_y = 1;
  if (len_z == 0) len_z = 1;
  const u64 elen[12] = {
    len_x, len_y, len_x, len_y,
    len_x, len_y, len_x, len_y,
    len_z, len_z, len_z, len_z,
  };
  for (u64 e = 0; e < 12; e++) {
    sc->edges[e].geom_edge_id = e;
    sc->edges[e].v_start = ev[e][0];
    sc->edges[e].v_end = ev[e][1];
    sc->edges[e].dir_x_um = ed[e][0];
    sc->edges[e].dir_y_um = ed[e][1];
    sc->edges[e].dir_z_um = ed[e][2];
    sc->edges[e].len_um = elen[e];
    sc->edges[e].curve_kind = 1u;
  }

  /* 6 outward-oriented faces, 4 half-edges each (every edge used once sense=1, once sense=0) */
  const u32 fhe[6][4][2] = {
    {{3, 0}, {2, 0}, {1, 0}, {0, 0}},
    {{4, 1}, {5, 1}, {6, 1}, {7, 1}},
    {{0, 1}, {9, 1}, {4, 0}, {8, 0}},
    {{11, 1}, {6, 0}, {10, 0}, {2, 1}},
    {{8, 1}, {7, 0}, {11, 0}, {3, 1}},
    {{1, 1}, {10, 1}, {5, 0}, {9, 0}},
  };
  for (u32 f = 0; f < 6; f++) {
    for (u32 k = 0; k < 4; k++) {
      u32 hi = f * 4u + k;
      sc->hes[hi].geom_edge_id = fhe[f][k][0];
      sc->hes[hi].sense = fhe[f][k][1];
      sc->hes[hi].loop_id = f;
    }
    sc->loops[f].he_start = f * 4u;
    sc->loops[f].he_cnt = 4u;
    sc->loops[f].is_outer = 1u;
    sc->loops[f].face_id = f;
  }

  const i64 f_orig[6][3] = {
    {x0, y0, z0}, {x0, y0, z1}, {x0, y0, z0},
    {x0, y1, z0}, {x0, y0, z0}, {x1, y0, z0},
  };
  const i64 f_ax[6][3] = {
    {0, 0, -1000000}, {0, 0, 1000000}, {0, -1000000, 0},
    {0, 1000000, 0},  {-1000000, 0, 0}, {1000000, 0, 0},
  };
  const i64 f_ref[6][3] = {
    {1000000, 0, 0}, {1000000, 0, 0}, {1000000, 0, 0},
    {1000000, 0, 0}, {0, 1000000, 0}, {0, 1000000, 0},
  };
  for (u32 f = 0; f < 6; f++) {
    sc->faces[f].face_id = f;
    sc->faces[f].sheet_id = 0u;
    sc->faces[f].surf_kind = BREP_STEP_SURF_PLANE;
    sc->faces[f].orient = 1u;
    sc->faces[f].loop_start = f;
    sc->faces[f].loop_cnt = 1u;
    sc->faces[f].orig_x_um = f_orig[f][0];
    sc->faces[f].orig_y_um = f_orig[f][1];
    sc->faces[f].orig_z_um = f_orig[f][2];
    sc->faces[f].ax_x_um = f_ax[f][0];
    sc->faces[f].ax_y_um = f_ax[f][1];
    sc->faces[f].ax_z_um = f_ax[f][2];
    sc->faces[f].ref_x_um = f_ref[f][0];
    sc->faces[f].ref_y_um = f_ref[f][1];
    sc->faces[f].ref_z_um = f_ref[f][2];
  }

  sc->desc.verts = sc->verts;
  sc->desc.n_verts = 8ULL;
  sc->desc.edges = sc->edges;
  sc->desc.n_edges = 12ULL;
  sc->desc.hes = sc->hes;
  sc->desc.n_hes = 24ULL;
  sc->desc.loops = sc->loops;
  sc->desc.n_loops = 6ULL;
  sc->desc.faces = sc->faces;
  sc->desc.n_faces = 6ULL;
  sc->desc.n_sheets = 1ULL;
  sc->desc.flags = 0ULL;
}

/* ============================================================================
 * Test 1: Canonical Watertight Cube + Independent STEP AP214 Parser Audit
 * ============================================================================ */

static void test_canonical_cube(u8 **out_ref_buf, u64 *out_ref_len) {
  CubeScene sc;
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);

  CHECK(leanqbe_brep_step_validate_verts_edges(&sc.desc) == BREP_OK);
  CHECK(leanqbe_brep_step_validate_topo(&sc.desc) == BREP_OK);
  CHECK(leanqbe_brep_step_validate_loops(&sc.desc) == BREP_OK);

  const u64 cap = 32768ULL;
  u8 *buf = (u8 *)calloc(cap + 1, 1);
  CHECK(buf != NULL);
  u64 out_len = 0ULL;
  u64 rc = leanqbe_brep_step_export_canonical(&sc.desc, buf, cap, &out_len);
  CHECK(rc == BREP_OK);
  CHECK(out_len > 240ULL && out_len < cap);
  buf[out_len] = '\0';

  /* Cross-check staged emitters match top-level byte-for-byte */
  u8 *staged = (u8 *)calloc(cap + 1, 1);
  CHECK(staged != NULL);
  u64 pos = 0ULL;
  pos = leanqbe_brep_step_emit_header(staged, cap, pos);
  pos = leanqbe_brep_step_emit_verts(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_edges(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_hes(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_loops(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_faces(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_shells(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_footer(staged, cap, pos);
  CHECK(pos == out_len);
  CHECK(memcmp(buf, staged, (size_t)out_len) == 0);
  free(staged);

  StepTable tab;
  parse_and_audit_step((const char *)buf, (size_t)out_len, &tab, true, false);

  /* Exact entity count: 17 roots + (2*8 + 4*12 + 24 + 2*6 + 6*6 + 2*1) + ABSR + SDR = 157 */
  CHECK(tab.count == 157);

  /* Exact canonical GeomVert bijection: cp_id = 20+2*i, vp_id = 21+2*i (disjoint from #1..#17) */
  for (u64 i = 0; i < 8; i++) {
    const StepEntity *cp = step_table_find(&tab, 20ULL + 2ULL * i);
    const StepEntity *vp = step_table_find(&tab, 21ULL + 2ULL * i);
    CHECK(cp != NULL && strcmp(cp->kind, "CARTESIAN_POINT") == 0);
    CHECK(vp != NULL && strcmp(vp->kind, "VERTEX_POINT") == 0);
    char want_vp[64];
    snprintf(want_vp, sizeof(want_vp), "'vp_%" PRIu64 "',#%" PRIu64, i, (u64)(20ULL + 2ULL * i));
    CHECK(strcmp(vp->body, want_vp) == 0);
  }

  /* Verify every EDGE_CURVE uses canonical VERTEX_POINT IDs (zero vertex aliasing) */
  const u64 base_e = 20ULL + 2ULL * 8ULL;
  for (u64 e = 0; e < 12; e++) {
    const StepEntity *ec = step_table_find(&tab, base_e + 4ULL * e + 3ULL);
    CHECK(ec != NULL && strcmp(ec->kind, "EDGE_CURVE") == 0);
    char want_ec[96];
    snprintf(want_ec, sizeof(want_ec),
             "'ec_%" PRIu64 "',#%" PRIu64 ",#%" PRIu64 ",#%" PRIu64 ",.T.",
             e, (u64)(21ULL + 2ULL * sc.edges[e].v_start),
             (u64)(21ULL + 2ULL * sc.edges[e].v_end),
             (u64)(base_e + 4ULL * e + 2ULL));
    CHECK(strcmp(ec->body, want_ec) == 0);
  }

  /* Check CLOSED_SHELL, MANIFOLD_SOLID_BREP, ABSR, and SDR */
  const u64 base_s = 20ULL + 2ULL * 8ULL + 4ULL * 12ULL + 24ULL + 2ULL * 6ULL + 6ULL * 6ULL;
  const StepEntity *cs = step_table_find(&tab, base_s);
  const StepEntity *msb = step_table_find(&tab, base_s + 1ULL);
  const StepEntity *absr = step_table_find(&tab, base_s + 2ULL);
  const StepEntity *sdr = step_table_find(&tab, base_s + 3ULL);
  CHECK(cs != NULL && strcmp(cs->kind, "CLOSED_SHELL") == 0);
  CHECK(msb != NULL && strcmp(msb->kind, "MANIFOLD_SOLID_BREP") == 0);
  CHECK(absr != NULL && strcmp(absr->kind, "ADVANCED_BREP_SHAPE_REPRESENTATION") == 0);
  CHECK(sdr != NULL && strcmp(sdr->kind, "SHAPE_DEFINITION_REPRESENTATION") == 0);

  step_table_free(&tab);
  *out_ref_buf = buf;
  *out_ref_len = out_len;
  printf("[PASS] Test 1: Canonical Cube AP214 Ed.3 (%" PRIu64
         " bytes, 157 unique entities, #1..#17+ABSR+SDR, 0 naked edges, 0 vertex aliasing)\n",
         out_len);
}

/* ============================================================================
 * Test 2: T31 Zero-Epsilon Vertex Aliasing Torture Test (1 um & Coincident Verts)
 * ============================================================================ */

static void test_t31_zero_epsilon_vertex_aliasing(void) {
  /* 2a: 1 um micro-cube [-1 um, 0]^3 with negative fixed-point coordinates */
  CubeScene sc1;
  init_cube_scene(&sc1, -1, 0, -1, 0, -1, 0);
  const u64 cap = 32768ULL;
  u8 *buf = (u8 *)calloc(cap + 1, 1);
  CHECK(buf != NULL);
  u64 out_len = 0ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc1.desc, buf, cap, &out_len) == BREP_OK);
  buf[out_len] = '\0';

  StepTable tab1;
  parse_and_audit_step((const char *)buf, (size_t)out_len, &tab1, true, false);
  CHECK(tab1.count == 157);
  const StepEntity *cp0 = step_table_find(&tab1, 20ULL);
  const StepEntity *cp1 = step_table_find(&tab1, 22ULL);
  CHECK(cp0 != NULL && strcmp(cp0->body, "'gv_0',(-0.000001,-0.000001,-0.000001)") == 0);
  CHECK(cp1 != NULL && strcmp(cp1->body, "'gv_1',(0.000000,-0.000001,-0.000001)") == 0);
  step_table_free(&tab1);

  /* 2b: Coincident-coordinate distinct geom_vert_ids (ZERO collapsing!) + large negative i64 */
  CubeScene sc2;
  init_cube_scene(&sc2, 0, 1000000, 0, 1000000, 0, 1000000);
  for (int i = 0; i < 8; i++) {
    sc2.verts[i].x_um = -1234567890123LL;
    sc2.verts[i].y_um = 0LL;
    sc2.verts[i].z_um = 42LL;
  }
  out_len = 0ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc2.desc, buf, cap, &out_len) == BREP_OK);
  buf[out_len] = '\0';

  StepTable tab2;
  parse_and_audit_step((const char *)buf, (size_t)out_len, &tab2, true, false);
  CHECK(tab2.count == 157);
  for (u64 i = 0; i < 8; i++) {
    const StepEntity *cp = step_table_find(&tab2, 20ULL + 2ULL * i);
    const StepEntity *vp = step_table_find(&tab2, 21ULL + 2ULL * i);
    CHECK(cp != NULL && vp != NULL);
    char want_cp[128];
    snprintf(want_cp, sizeof(want_cp), "'gv_%" PRIu64 "',(-1234567.890123,0.000000,0.000042)", i);
    CHECK(strcmp(cp->body, want_cp) == 0);
    char want_vp[64];
    snprintf(want_vp, sizeof(want_vp), "'vp_%" PRIu64 "',#%" PRIu64, i, (u64)(20ULL + 2ULL * i));
    CHECK(strcmp(vp->body, want_vp) == 0);
  }
  step_table_free(&tab2);
  free(buf);
  printf("[PASS] Test 2: T31 Zero-Epsilon Vertex Aliasing "
         "(1 um micro-cube + identical-coord distinct geom_vert_ids -> 0 collapses)\n");
}

/* ============================================================================
 * Test 3: Quadric Analytic Surfaces (CYL/SPH/CONE/TORUS) + Inner Hole (FACE_BOUND) + 2-Arc Loop
 * ============================================================================ */

static void test_quadric_surfaces_and_hole(void) {
  BrepStepVert verts[6];
  memset(verts, 0, sizeof(verts));
  for (u64 i = 0; i < 6; i++) {
    verts[i].geom_vert_id = i;
    verts[i].x_um = (i64)(i * 1000000ULL);
    verts[i].y_um = (i64)((i % 2) * 1000000ULL);
    verts[i].z_um = 0;
  }

  BrepStepEdge edges[6];
  memset(edges, 0, sizeof(edges));
  const u32 ev[6][2] = {{0, 1}, {1, 2}, {2, 3}, {3, 0}, {4, 5}, {5, 4}};
  for (u64 e = 0; e < 6; e++) {
    edges[e].geom_edge_id = e;
    edges[e].v_start = ev[e][0];
    edges[e].v_end = ev[e][1];
    edges[e].dir_x_um = 1000000;
    edges[e].len_um = 1000000;
    edges[e].curve_kind = 1u;
  }

  BrepStepHe hes[14];
  memset(hes, 0, sizeof(hes));
  for (u32 k = 0; k < 4; k++) {
    hes[k].geom_edge_id = k;
    hes[k].sense = 1u;
    hes[k].loop_id = 0u;
  }
  for (u32 l = 1; l < 6; l++) {
    u32 base = 4u + (l - 1u) * 2u;
    hes[base].geom_edge_id = 4u;
    hes[base].sense = 1u;
    hes[base].loop_id = l;
    hes[base + 1u].geom_edge_id = 5u;
    hes[base + 1u].sense = 1u;
    hes[base + 1u].loop_id = l;
  }

  BrepStepLoop loops[6] = {
    {0u, 4u, 1u, 0u},  /* FACE_OUTER_BOUND on face 0 */
    {4u, 2u, 0u, 0u},  /* FACE_BOUND (inner hole) on face 0 */
    {6u, 2u, 1u, 1u},  /* CYLINDER 2-arc loop */
    {8u, 2u, 1u, 2u},  /* SPHERE 2-arc loop */
    {10u, 2u, 1u, 3u}, /* CONE 2-arc loop */
    {12u, 2u, 1u, 4u}, /* TORUS 2-arc loop */
  };

  BrepStepFace faces[5];
  memset(faces, 0, sizeof(faces));
  const u32 kinds[5] = {
    BREP_STEP_SURF_PLANE, BREP_STEP_SURF_CYLINDER, BREP_STEP_SURF_SPHERE,
    BREP_STEP_SURF_CONE,  BREP_STEP_SURF_TORUS,
  };
  const u32 lstarts[5] = {0u, 2u, 3u, 4u, 5u};
  const u32 lcnts[5] = {2u, 1u, 1u, 1u, 1u};
  for (u32 f = 0; f < 5; f++) {
    faces[f].face_id = f;
    faces[f].sheet_id = 0u;
    faces[f].surf_kind = kinds[f];
    faces[f].orient = (f % 2u == 0u) ? 1u : 0u;
    faces[f].loop_start = lstarts[f];
    faces[f].loop_cnt = lcnts[f];
    faces[f].ax_z_um = 1000000;
    faces[f].ref_x_um = 1000000;
    faces[f].r_major_um = 2500000ULL;
    faces[f].r_minor_um = 500000ULL;
  }

  BrepStepDesc desc = {
    .verts = verts, .n_verts = 6ULL,
    .edges = edges, .n_edges = 6ULL,
    .hes = hes, .n_hes = 14ULL,
    .loops = loops, .n_loops = 6ULL,
    .faces = faces, .n_faces = 5ULL,
    .n_sheets = 1ULL, .flags = 0ULL,
  };

  const u64 cap = 32768ULL;
  u8 *buf = (u8 *)calloc(cap + 1, 1);
  CHECK(buf != NULL);
  u64 out_len = 0ULL;
  CHECK(leanqbe_brep_step_export_canonical(&desc, buf, cap, &out_len) == BREP_OK);
  buf[out_len] = '\0';

  StepTable tab;
  parse_and_audit_step((const char *)buf, (size_t)out_len, &tab, false, false);

  CHECK(strstr((const char *)buf, "FACE_OUTER_BOUND(") != NULL);
  CHECK(strstr((const char *)buf, "FACE_BOUND(") != NULL);
  CHECK(strstr((const char *)buf, "PLANE('f_0',") != NULL);
  CHECK(strstr((const char *)buf, "CYLINDRICAL_SURFACE('f_1',") != NULL);
  CHECK(strstr((const char *)buf, "SPHERICAL_SURFACE('f_2',") != NULL);
  const char *cone_p = strstr((const char *)buf, "CONICAL_SURFACE('f_3',");
  CHECK(cone_p != NULL);
  CHECK(strstr(cone_p, ",2.500000,0.500000);") != NULL);
  CHECK(strstr((const char *)buf, "TOROIDAL_SURFACE('f_4',") != NULL);
  CHECK(strstr((const char *)buf, ",2.500000,0.500000);") != NULL);

  step_table_free(&tab);
  free(buf);
  printf("[PASS] Test 3: Quadric Surfaces (PLANE/CYL/SPH/CONE/TORUS) + "
         "Inner FACE_BOUND Hole + 2-Arc Loops (%" PRIu64 " bytes)\n",
         out_len);
}

/* ============================================================================
 * Test 4: Exhaustive Exact-Capacity ASan/UBSan Buffer-Bounds Sweep
 * ============================================================================ */

static void test_exhaustive_bounds_sweep(const u8 *ref_buf, u64 exact_len) {
  CubeScene sc;
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);

  u64 out_len = 999ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, NULL, BREP_STEP_MAX_CAP + 1ULL, &out_len) ==
        BREP_ERR_OOM);
  CHECK(out_len == 0ULL);

  for (u64 cap = 0ULL; cap < exact_len; cap++) {
    u8 *buf = (cap == 0ULL) ? NULL : (u8 *)malloc((size_t)cap);
    if (cap > 0ULL) CHECK(buf != NULL);
    out_len = 12345ULL;
    u64 rc = leanqbe_brep_step_export_canonical(&sc.desc, buf, cap, &out_len);
    CHECK(rc == BREP_ERR_OOM);
    CHECK(out_len == 0ULL);
    free(buf);
  }

  u8 *exact_buf = (u8 *)malloc((size_t)exact_len);
  CHECK(exact_buf != NULL);
  out_len = 0ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, exact_buf, exact_len, &out_len) == BREP_OK);
  CHECK(out_len == exact_len);
  CHECK(memcmp(exact_buf, ref_buf, (size_t)exact_len) == 0);
  free(exact_buf);

  printf("[PASS] Test 4: Exhaustive Exact-Capacity ASan/UBSan Sweep (all %" PRIu64
         " sub-capacities -> BREP_ERR_OOM, exact %" PRIu64 "B -> BREP_OK)\n",
         exact_len, exact_len);
}

/* ============================================================================
 * Test 5: Invalid Topology Rejection (BREP_ERR_CERT_FAIL)
 * ============================================================================ */

static void test_invalid_topology_rejection(void) {
  u8 buf[1024];
  u64 out_len = 77ULL;
  CubeScene sc;

  /* 5a: Zero vertex count */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.desc.n_verts = 0ULL;
  CHECK(leanqbe_brep_step_validate_verts_edges(&sc.desc) == BREP_ERR_CERT_FAIL);
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);
  CHECK(out_len == 0ULL);

  /* 5b: Bad geom_vert_id != i */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.verts[3].geom_vert_id = 99ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5c: Degenerate edge (v_start == v_end) */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.edges[2].v_end = sc.edges[2].v_start;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5d: Zero-length edge (len_um == 0) */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.edges[5].len_um = 0ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5e: Out-of-bounds vertex index on edge */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.edges[0].v_end = 8u;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5f: Out-of-bounds geom_edge_id on half-edge */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.hes[4].geom_edge_id = 12u;
  CHECK(leanqbe_brep_step_validate_topo(&sc.desc) == BREP_ERR_CERT_FAIL);
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5g: Invalid loop he_cnt < 2 */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.loops[1].he_cnt = 1u;
  CHECK(leanqbe_brep_step_validate_topo(&sc.desc) == BREP_ERR_CERT_FAIL);
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5h: Invalid face sheet_id >= n_sheets */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.faces[2].sheet_id = 1u;
  CHECK(leanqbe_brep_step_validate_topo(&sc.desc) == BREP_ERR_CERT_FAIL);
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  /* 5i: Broken half-edge loop chain (flip one sense bit so end0 != start1) */
  init_cube_scene(&sc, 0, 1000000, 0, 1000000, 0, 1000000);
  sc.hes[5].sense ^= 1u;
  CHECK(leanqbe_brep_step_validate_verts_edges(&sc.desc) == BREP_OK);
  CHECK(leanqbe_brep_step_validate_topo(&sc.desc) == BREP_OK);
  CHECK(leanqbe_brep_step_validate_loops(&sc.desc) == BREP_ERR_CERT_FAIL);
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, sizeof(buf), &out_len) ==
        BREP_ERR_CERT_FAIL);

  printf("[PASS] Test 5: Invalid Topology Rejection (9/9 negative cases -> BREP_ERR_CERT_FAIL)\n");
}

static void test_ap242_mode_and_write(const char *ap214_path, const char *ap242_path) {
  CubeScene sc;
  init_cube_scene(&sc, 0, 10000000, 0, 10000000, 0, 10000000); /* 10x10x10 mm cube */
  const u64 cap = 32768ULL;
  u8 *buf = (u8 *)calloc(cap + 1, 1);
  CHECK(buf != NULL);

  if (ap214_path) {
    u64 n214 = 0ULL;
    CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, cap, &n214) == BREP_OK);
    FILE *fp = fopen(ap214_path, "wb");
    CHECK(fp != NULL);
    CHECK(fwrite(buf, 1, (size_t)n214, fp) == (size_t)n214);
    fclose(fp);
  }

  /* AP242 mode via desc.flags bit 0 */
  sc.desc.flags = 1ULL;
  u64 out_len = 0ULL;
  CHECK(leanqbe_brep_step_export_canonical(&sc.desc, buf, cap, &out_len) == BREP_OK);
  buf[out_len] = '\0';

  /* Cross-check staged AP242 emitter matches top-level byte-for-byte */
  u8 *staged = (u8 *)calloc(cap + 1, 1);
  CHECK(staged != NULL);
  u64 pos = 0ULL;
  pos = leanqbe_brep_step_emit_header_ap242(staged, cap, pos);
  pos = leanqbe_brep_step_emit_verts(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_edges(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_hes(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_loops(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_faces(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_shells(&sc.desc, staged, cap, pos);
  pos = leanqbe_brep_step_emit_footer(staged, cap, pos);
  CHECK(pos == out_len);
  CHECK(memcmp(buf, staged, (size_t)out_len) == 0);
  free(staged);

  StepTable tab;
  parse_and_audit_step((const char *)buf, (size_t)out_len, &tab, true, true);
  CHECK(tab.count == 157);
  step_table_free(&tab);

  if (ap242_path) {
    FILE *fp = fopen(ap242_path, "wb");
    CHECK(fp != NULL);
    CHECK(fwrite(buf, 1, (size_t)out_len, fp) == (size_t)out_len);
    fclose(fp);
  }

  free(buf);
  printf("[PASS] Test 6: AP242 Mode (flags=1, %" PRIu64 " bytes, 157 entities, 0 naked edges)\n",
         out_len);
}

int main(int argc, char **argv) {
  const char *ap214_path = NULL;
  const char *ap242_path = NULL;
  for (int i = 1; i + 1 < argc; i++) {
    if (strcmp(argv[i], "--write-ap214") == 0) ap214_path = argv[++i];
    else if (strcmp(argv[i], "--write-ap242") == 0) ap242_path = argv[++i];
  }
  u8 *ref_buf = NULL;
  u64 ref_len = 0ULL;
  test_canonical_cube(&ref_buf, &ref_len);
  test_t31_zero_epsilon_vertex_aliasing();
  test_quadric_surfaces_and_hole();
  test_exhaustive_bounds_sweep(ref_buf, ref_len);
  test_invalid_topology_rejection();
  test_ap242_mode_and_write(ap214_path, ap242_path);
  free(ref_buf);
  printf("ALL 6 VERIFIED STEP AP214 Ed.3 / AP242 LIVE X86-64 TESTS PASSED (UBSan+ASan+LSan clean)!\n");
  return 0;
}
