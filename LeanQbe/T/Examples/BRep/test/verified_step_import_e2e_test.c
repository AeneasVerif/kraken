/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live Silicon E2E + Guard-Page + ASan/UBSan/LSan + Real-World STEP Stress Test
 * for Track A `NativeBRepStepImport` (all 7 verified pure-GPR SysV x86-64 exports).
 */
#define _POSIX_C_SOURCE 200809L

#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#define BREP_LINK_VERIFIED_STEP_IMPORT_X64 1
#include "brep_step_import_proto.h"

static int g_pass = 0;
static int g_fail = 0;

#define CHECK(cond, msg)                                                       \
  do {                                                                         \
    if (cond) {                                                                \
      g_pass++;                                                                \
    } else {                                                                   \
      fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg));        \
      g_fail++;                                                                \
    }                                                                          \
  } while (0)

typedef struct {
  void *base;
  size_t total_len;
  uint8_t *ptr;
} GuardBuf;

static size_t page_sz(void) {
  long p = sysconf(_SC_PAGESIZE);
  return (p > 0) ? (size_t)p : 4096U;
}

/* Allocate a buffer placed right up against a trailing PROT_NONE guard page,
 * preceded by a leading PROT_NONE guard page, catching any 1-byte OOB read/write! */
static GuardBuf guard_alloc_end(size_t n) {
  size_t ps = page_sz();
  size_t data_pages = (n == 0) ? 1U : ((n + ps - 1U) / ps);
  size_t data_len = data_pages * ps;
  size_t total = ps + data_len + ps;
  void *p = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) {
    perror("mmap");
    exit(2);
  }
  if (mprotect(p, ps, PROT_NONE) != 0 ||
      mprotect((uint8_t *)p + ps + data_len, ps, PROT_NONE) != 0) {
    perror("mprotect");
    exit(2);
  }
  GuardBuf gb;
  gb.base = p;
  gb.total_len = total;
  gb.ptr = (uint8_t *)p + ps + data_len - n;
  return gb;
}

static void guard_free(GuardBuf *gb) {
  if (gb->base != NULL) {
    munmap(gb->base, gb->total_len);
    gb->base = NULL;
    gb->ptr = NULL;
    gb->total_len = 0;
  }
}

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void test_parse_fixed_s6(void) {
  struct {
    const char *s;
    int64_t expected;
    uint64_t expected_end;
    int ok;
  } cases[] = {
      {"0", 0LL, 1ULL, 1},
      {"0.000000", 0LL, 8ULL, 1},
      {"-0.0", 0LL, 4ULL, 1},
      {"+42", 42000000LL, 3ULL, 1},
      {"1.250000", 1250000LL, 8ULL, 1},
      {"-2.500000", -2500000LL, 9ULL, 1},
      {"3.75", 3750000LL, 4ULL, 1},
      {"10.", 10000000LL, 3ULL, 1},
      {"0.5", 500000LL, 3ULL, 1},
      {"-0.125", -125000LL, 6ULL, 1},
      {".5", 0LL, 0ULL, 0},     /* ISO 10303-21 §7.3.2 requires leading digit */
      {"-.125", 0LL, 0ULL, 0},  /* ISO 10303-21 §7.3.2 requires leading digit */
      {"-1.250000e1", -12500000LL, 11ULL, 1},
      {"1.2345675", 1234568LL, 9ULL, 1},   /* exact half-away rounding up */
      {"-1.2345675", -1234568LL, 10ULL, 1}, /* exact half-away rounding away from 0 */
      {"1.2345674", 1234567LL, 9ULL, 1},
      {"1e-6", 1LL, 4ULL, 1},
      {"5e-7", 1LL, 4ULL, 1},
      {"4e-7", 0LL, 4ULL, 1},
      {"1.5E+3", 1500000000LL, 6ULL, 1},
      {"1E-30", 0LL, 5ULL, 1},
      {"999999999999.999999", 999999999999999999LL, 19ULL, 1},
      {"-999999999999.999999", -999999999999999999LL, 20ULL, 1},
      {"1000000000000.0", 0LL, 0ULL, 0}, /* overflow > MAX_S6 */
      {"1e20", 0LL, 0ULL, 0},            /* exponent overflow */
      {"1e", 0LL, 0ULL, 0},              /* missing exponent digits */
      {"1e+", 0LL, 0ULL, 0},
      {".", 0LL, 0ULL, 0},
      {"+-1", 0LL, 0ULL, 0},
      {"abc", 0LL, 0ULL, 0},
  };
  size_t n_cases = sizeof(cases) / sizeof(cases[0]);
  for (size_t i = 0; i < n_cases; i++) {
    size_t len = strlen(cases[i].s);
    GuardBuf gb = guard_alloc_end(len);
    memcpy(gb.ptr, cases[i].s, len);
    int64_t val = -777LL;
    uint64_t end = 999ULL;
    uint64_t rc = leanqbe_brep_stepimp_parse_fixed_s6(gb.ptr, (uint64_t)len, 0ULL, &val, &end);
    if (cases[i].ok) {
      CHECK(rc == BREP_STEPIMP_OK, cases[i].s);
      CHECK(val == cases[i].expected, cases[i].s);
      CHECK(end == cases[i].expected_end, cases[i].s);
    } else {
      CHECK(rc == BREP_STEPIMP_ERR_SYNTAX, cases[i].s);
    }
    guard_free(&gb);
  }
  /* Null and bounds rejection */
  int64_t v = 0;
  uint64_t en = 0;
  uint8_t one = '1';
  CHECK(leanqbe_brep_stepimp_parse_fixed_s6(NULL, 1ULL, 0ULL, &v, &en) == BREP_STEPIMP_ERR_SYNTAX,
        "parse_fixed_s6 null buf");
  CHECK(leanqbe_brep_stepimp_parse_fixed_s6(&one, 1ULL, 0ULL, NULL, &en) == BREP_STEPIMP_ERR_SYNTAX,
        "parse_fixed_s6 null out_val");
  CHECK(leanqbe_brep_stepimp_parse_fixed_s6(&one, 1ULL, 0ULL, &v, NULL) == BREP_STEPIMP_ERR_SYNTAX,
        "parse_fixed_s6 null out_end");
  CHECK(leanqbe_brep_stepimp_parse_fixed_s6(&one, 1ULL, 1ULL, &v, &en) == BREP_STEPIMP_ERR_SYNTAX,
        "parse_fixed_s6 pos == len");
}

static void test_index_and_syntax_edges(void) {
  const char *good =
      "ISO-10303-21;\n"
      "HEADER;\n"
      "FILE_DESCRIPTION(('/* fake */ ''#99=PLANE(#1);'''),'2;1');\n"
      "/* comment with #88=CARTESIAN_POINT('',(0.,0.,0.)); ENDSEC; */\n"
      "ENDSEC;\n"
      "DATA;\n"
      "#30 = CARTESIAN_POINT('quote''s', (1.0, 2.0, 3.0));\n"
      "#10 = DIRECTION('dir', (0., 0., 1.));\n"
      "#20 = ( BOUNDED_SURFACE() B_SPLINE_SURFACE(3,3,((#30)),.UNSPECIFIED.,.F.,.F.,.F.) "
      "B_SPLINE_SURFACE_WITH_KNOTS((4,4),(4,4),(0.,1.),(0.,1.),.UNSPECIFIED.) "
      "GEOMETRIC_REPRESENTATION_ITEM() RATIONAL_B_SPLINE_SURFACE(((1.))) "
      "REPRESENTATION_ITEM('') SURFACE() );\n"
      "ENDSEC;\n"
      "END-ISO-10303-21;\n";
  size_t len = strlen(good);
  GuardBuf gb = guard_alloc_end(len);
  memcpy(gb.ptr, good, len);

  /* Off-by-1 capacity test: 3 entities, cap=2 -> ERR_CAPACITY */
  GuardBuf eb2 = guard_alloc_end(2U * sizeof(BrepStepImpEnt));
  uint64_t cnt = 99ULL;
  uint64_t rc = leanqbe_brep_stepimp_index_entities(
      gb.ptr, (uint64_t)len, (BrepStepImpEnt *)eb2.ptr, 2ULL, &cnt);
  CHECK(rc == BREP_STEPIMP_ERR_CAPACITY && cnt == 0ULL, "index off-by-1 capacity");
  guard_free(&eb2);

  /* Exact capacity=3 -> OK and sorted by entity_id (10, 20, 30) */
  GuardBuf eb3 = guard_alloc_end(3U * sizeof(BrepStepImpEnt));
  rc = leanqbe_brep_stepimp_index_entities(
      gb.ptr, (uint64_t)len, (BrepStepImpEnt *)eb3.ptr, 3ULL, &cnt);
  CHECK(rc == BREP_STEPIMP_OK && cnt == 3ULL, "index exact capacity=3");
  BrepStepImpEnt *ents = (BrepStepImpEnt *)eb3.ptr;
  CHECK(ents[0].entity_id == 10U && ents[0].kind == BREP_STEPIMP_K_DIRECTION, "ent[0]=#10 DIR");
  CHECK(ents[1].entity_id == 20U && ents[1].kind == BREP_STEPIMP_K_BSPLINE_SURFACE,
        "ent[1]=#20 complex BSPLINE_SURFACE");
  CHECK(ents[2].entity_id == 30U && ents[2].kind == BREP_STEPIMP_K_CARTESIAN_POINT,
        "ent[2]=#30 CP");

  /* Parse complex B-spline surface header */
  BrepStepImpIdx idx = {gb.ptr, (uint64_t)len, ents, cnt};
  BrepStepImpSurf bs;
  memset(&bs, 0xCC, sizeof(bs));
  rc = leanqbe_brep_stepimp_parse_surface(&idx, 20ULL, &bs);
  CHECK(rc == BREP_STEPIMP_OK && bs.kind == BREP_STEPIMP_K_BSPLINE_SURFACE &&
            bs.aux_u == 3U && bs.aux_v == 3U,
        "parse complex B-spline surface deg=(3,3)");

  /* Parse point3 directly */
  BrepStepImpVec3 pt;
  rc = leanqbe_brep_stepimp_parse_point3(gb.ptr, (uint64_t)len, ents[2].payload_off, &pt);
  CHECK(rc == BREP_STEPIMP_OK && pt.x_s6 == 1000000LL && pt.y_s6 == 2000000LL &&
            pt.z_s6 == 3000000LL,
        "parse_point3 #30");
  guard_free(&eb3);
  guard_free(&gb);

  /* Malformed STEP inputs -> ERR_SYNTAX */
  const char *bads[] = {
      "",
      "ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n#1=PLANE(#2);\nENDSEC;\n", /* missing END-ISO */
      "ISO-10303-21;\nHEADER;\n/* unclosed comment",
      "ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n#1=CARTESIAN_POINT('',(0.,0.,0.));\n"
      "#1=CARTESIAN_POINT('',(1.,0.,0.));\nENDSEC;\nEND-ISO-10303-21;\n", /* duplicate #1 */
      "NOT-STEP;\n",
  };
  BrepStepImpEnt scratch[16];
  for (size_t i = 0; i < sizeof(bads) / sizeof(bads[0]); i++) {
    size_t bl = strlen(bads[i]);
    GuardBuf bg = guard_alloc_end(bl == 0 ? 1U : bl);
    if (bl > 0) memcpy(bg.ptr, bads[i], bl);
    uint64_t bc = 123ULL;
    uint64_t brc = leanqbe_brep_stepimp_index_entities(bg.ptr, (uint64_t)bl, scratch, 16ULL, &bc);
    CHECK(brc == BREP_STEPIMP_ERR_SYNTAX && bc == 0ULL, "malformed STEP rejected");
    guard_free(&bg);
  }
}

static void test_all_geoms_voids_xform_and_capacity(void) {
  /* Rich AP242 scene containing ALL 6 surfaces, ALL 4 edge curve kinds + SURFACE_CURVE,
   * MANIFOLD_SOLID_BREP, BREP_WITH_VOIDS (with ORIENTED_CLOSED_SHELL), OPEN_SHELL,
   * and ITEM_DEFINED_TRANSFORMATION! */
  const char *scene =
      "ISO-10303-21;\nHEADER;\nENDSEC;\nDATA;\n"
      "#1=CARTESIAN_POINT('',(1.250000,-2.500000,3.750000));\n"
      "#2=CARTESIAN_POINT('',(10.000000,0.000000,0.000000));\n"
      "#3=DIRECTION('',(0.,0.,1.));\n"
      "#4=DIRECTION('',(1.,0.,0.));\n"
      "#5=AXIS2_PLACEMENT_3D('',#1,#3,#4);\n"
      "#6=AXIS2_PLACEMENT_3D('',#2,#3);\n" /* 2-arg default ref dir */
      "#7=VERTEX_POINT('',#1);\n"
      "#8=VERTEX_POINT('',#2);\n"
      /* All 6 surface kinds */
      "#10=PLANE('',#5);\n"
      "#11=CYLINDRICAL_SURFACE('',#5,5.500000);\n"
      "#12=CONICAL_SURFACE('',#5,4.000000,0.523599);\n"
      "#13=SPHERICAL_SURFACE('',#5,7.250000);\n"
      "#14=TOROIDAL_SURFACE('',#5,10.000000,2.500000);\n"
      "#15=B_SPLINE_SURFACE_WITH_KNOTS('',2,3,((#1)),.UNSPECIFIED.,.F.,.F.,.F.,(3,3),(4,4),"
      "(0.,1.),(0.,1.),.UNSPECIFIED.);\n"
      /* All 4 curve kinds + SURFACE_CURVE wrapper */
      "#20=VECTOR('',#4,2.500000);\n"
      "#21=LINE('',#1,#20);\n"
      "#22=CIRCLE('',#5,5.500000);\n"
      "#23=ELLIPSE('',#5,8.000000,3.000000);\n"
      "#24=B_SPLINE_CURVE_WITH_KNOTS('',3,(#1,#2),.UNSPECIFIED.,.F.,.F.,(4,4),(0.,1.),.UNSPECIFIED.);\n"
      "#25=SURFACE_CURVE('',#22,(),.PCURVE_S1.);\n"
      /* Edge curves */
      "#30=EDGE_CURVE('',#7,#8,#21,.T.);\n"
      "#31=EDGE_CURVE('',#7,#8,#25,.F.);\n" /* unwraps SURFACE_CURVE -> CIRCLE */
      "#32=EDGE_CURVE('',#7,#8,#23,.T.);\n"
      "#33=EDGE_CURVE('',#7,#8,#24,.T.);\n"
      /* Topology: loops, bounds, faces, shells, solid with void, open shell, xform */
      "#40=ORIENTED_EDGE('',*,*,#30,.T.);\n"
      "#41=ORIENTED_EDGE('',*,*,#31,.F.);\n"
      "#42=ORIENTED_EDGE('',*,*,#32,.T.);\n"
      "#43=ORIENTED_EDGE('',*,*,#33,.T.);\n"
      "#45=EDGE_LOOP('',(#40,#41));\n"
      "#46=EDGE_LOOP('',(#42,#43));\n"
      "#50=FACE_OUTER_BOUND('',#45,.T.);\n"
      "#51=FACE_BOUND('',#46,.F.);\n"
      "#60=ADVANCED_FACE('',(#50,#51),#11,.T.);\n"
      "#61=ADVANCED_FACE('',(#50),#10,.F.);\n"
      "#70=CLOSED_SHELL('',(#60));\n"
      "#71=CLOSED_SHELL('',(#61));\n"
      "#72=ORIENTED_CLOSED_SHELL('',*,#71,.F.);\n"
      "#80=BREP_WITH_VOIDS('hollow',#70,(#72));\n"
      "#81=OPEN_SHELL('sheet',(#61));\n"
      "#90=ITEM_DEFINED_TRANSFORMATION('xf','desc',#5,#6);\n"
      "ENDSEC;\nEND-ISO-10303-21;\n";

  size_t len = strlen(scene);
  GuardBuf gb = guard_alloc_end(len);
  memcpy(gb.ptr, scene, len);

  GuardBuf eb = guard_alloc_end(64U * sizeof(BrepStepImpEnt));
  uint64_t n_ents = 0;
  uint64_t rc = leanqbe_brep_stepimp_index_entities(
      gb.ptr, (uint64_t)len, (BrepStepImpEnt *)eb.ptr, 64ULL, &n_ents);
  CHECK(rc == BREP_STEPIMP_OK && n_ents == 40ULL, "rich scene indexed 40 entities");

  BrepStepImpIdx idx = {gb.ptr, (uint64_t)len, (BrepStepImpEnt *)eb.ptr, n_ents};

  /* Check parse_ax2 on both 3-arg (#5) and 2-arg (#6) */
  BrepStepImpAx2 ax5, ax6;
  CHECK(leanqbe_brep_stepimp_parse_ax2(&idx, 5ULL, &ax5) == BREP_STEPIMP_OK, "parse_ax2 #5");
  CHECK(ax5.orig.x_s6 == 1250000LL && ax5.orig.y_s6 == -2500000LL && ax5.orig.z_s6 == 3750000LL,
        "ax5 orig");
  CHECK(ax5.ax.z_s6 == 1000000LL && ax5.ref_dir.x_s6 == 1000000LL, "ax5 dirs");
  CHECK(leanqbe_brep_stepimp_parse_ax2(&idx, 6ULL, &ax6) == BREP_STEPIMP_OK, "parse_ax2 #6 (2-arg)");
  CHECK(ax6.orig.x_s6 == 10000000LL && ax6.ref_dir.x_s6 == 1000000LL, "ax6 default ref_dir");

  /* Check all 6 surface kinds */
  BrepStepImpSurf sf;
  CHECK(leanqbe_brep_stepimp_parse_surface(&idx, 10ULL, &sf) == BREP_STEPIMP_OK &&
            sf.kind == BREP_STEPIMP_K_PLANE,
        "surface PLANE");
  CHECK(leanqbe_brep_stepimp_parse_surface(&idx, 11ULL, &sf) == BREP_STEPIMP_OK &&
            sf.kind == BREP_STEPIMP_K_CYLINDRICAL_SURFACE && sf.r1_s6 == 5500000LL,
        "surface CYLINDRICAL");
  CHECK(leanqbe_brep_stepimp_parse_surface(&idx, 12ULL, &sf) == BREP_STEPIMP_OK &&
            sf.kind == BREP_STEPIMP_K_CONICAL_SURFACE && sf.r1_s6 == 4000000LL &&
            sf.r2_s6 == 523599LL,
        "surface CONICAL");
  CHECK(leanqbe_brep_stepimp_parse_surface(&idx, 13ULL, &sf) == BREP_STEPIMP_OK &&
            sf.kind == BREP_STEPIMP_K_SPHERICAL_SURFACE && sf.r1_s6 == 7250000LL,
        "surface SPHERICAL");
  CHECK(leanqbe_brep_stepimp_parse_surface(&idx, 14ULL, &sf) == BREP_STEPIMP_OK &&
            sf.kind == BREP_STEPIMP_K_TOROIDAL_SURFACE && sf.r1_s6 == 10000000LL &&
            sf.r2_s6 == 2500000LL,
        "surface TOROIDAL");
  CHECK(leanqbe_brep_stepimp_parse_surface(&idx, 15ULL, &sf) == BREP_STEPIMP_OK &&
            sf.kind == BREP_STEPIMP_K_BSPLINE_SURFACE && sf.aux_u == 2U && sf.aux_v == 3U,
        "surface BSPLINE (2,3)");

  /* Check all 4 edge curve kinds + SURFACE_CURVE transparent unwrapping */
  BrepStepImpEdge ed;
  CHECK(leanqbe_brep_stepimp_parse_edge_curve(&idx, 30ULL, &ed) == BREP_STEPIMP_OK &&
            ed.curve_kind == BREP_STEPIMP_K_LINE && ed.r1_s6 == 2500000LL && ed.same_sense == 1U,
        "edge LINE");
  CHECK(leanqbe_brep_stepimp_parse_edge_curve(&idx, 31ULL, &ed) == BREP_STEPIMP_OK &&
            ed.curve_kind == BREP_STEPIMP_K_CIRCLE && ed.r1_s6 == 5500000LL && ed.same_sense == 0U,
        "edge SURFACE_CURVE -> CIRCLE");
  CHECK(leanqbe_brep_stepimp_parse_edge_curve(&idx, 32ULL, &ed) == BREP_STEPIMP_OK &&
            ed.curve_kind == BREP_STEPIMP_K_ELLIPSE && ed.r1_s6 == 8000000LL &&
            ed.r2_s6 == 3000000LL,
        "edge ELLIPSE");
  CHECK(leanqbe_brep_stepimp_parse_edge_curve(&idx, 33ULL, &ed) == BREP_STEPIMP_OK &&
            ed.curve_kind == BREP_STEPIMP_K_BSPLINE_CURVE && ed.bs_deg == 3U,
        "edge BSPLINE deg=3");

  /* Extract full scene with exact guard-paged capacities:
   * 2 verts, 8 edges (4 in #60, 2 in #61 via void, 2 in #61 via open shell),
   * 3 faces, 3 shells (outer + void + open), 1 solid (BREP_WITH_VOIDS), 1 xform */
  GuardBuf bv = guard_alloc_end(2U * sizeof(BrepStepImpVert));
  GuardBuf be = guard_alloc_end(8U * sizeof(BrepStepImpEdge));
  GuardBuf bf = guard_alloc_end(3U * sizeof(BrepStepImpFace));
  GuardBuf bsh = guard_alloc_end(3U * sizeof(BrepStepImpShell));
  GuardBuf bso = guard_alloc_end(1U * sizeof(BrepStepImpSolid));
  GuardBuf bx = guard_alloc_end(1U * sizeof(BrepStepImpXform));

  BrepStepImpSceneOut out;
  memset(&out, 0, sizeof(out));
  out.verts = (BrepStepImpVert *)bv.ptr;
  out.cap_verts = 2ULL;
  out.edges = (BrepStepImpEdge *)be.ptr;
  out.cap_edges = 8ULL;
  out.faces = (BrepStepImpFace *)bf.ptr;
  out.cap_faces = 3ULL;
  out.shells = (BrepStepImpShell *)bsh.ptr;
  out.cap_shells = 3ULL;
  out.solids = (BrepStepImpSolid *)bso.ptr;
  out.cap_solids = 1ULL;
  out.xforms = (BrepStepImpXform *)bx.ptr;
  out.cap_xforms = 1ULL;

  rc = leanqbe_brep_stepimp_extract_scene(&idx, &out);
  CHECK(rc == BREP_STEPIMP_OK, "extract_scene rich scene exact caps");
  CHECK(out.n_verts == 2ULL && out.n_edges == 8ULL && out.n_faces == 3ULL &&
            out.n_shells == 3ULL && out.n_solids == 1ULL && out.n_xforms == 1ULL,
        "extract_scene exact counts");
  CHECK(out.solids[0].entity_id == 80U && out.solids[0].is_voids == 1U &&
            out.solids[0].shell_cnt == 2U,
        "BREP_WITH_VOIDS solid metadata");
  CHECK(out.shells[0].is_void == 0U && out.shells[0].orient == 1U &&
            out.shells[1].is_void == 1U && out.shells[1].orient == 0U &&
            out.shells[2].solid_idx == BREP_STEPIMP_NONE_IDX,
        "outer/void/open shell metadata");
  CHECK(out.xforms[0].entity_id == 90U && out.xforms[0].from_id == 5U &&
            out.xforms[0].to_id == 6U && out.xforms[0].to_ax2.orig.x_s6 == 10000000LL,
        "ITEM_DEFINED_TRANSFORMATION extracted");

  /* Off-by-1 ERR_CAPACITY checks on each of the 6 output arrays */
  uint64_t *caps[6] = {&out.cap_verts, &out.cap_edges, &out.cap_faces,
                       &out.cap_shells, &out.cap_solids, &out.cap_xforms};
  const char *names[6] = {"cap_verts-1", "cap_edges-1", "cap_faces-1",
                          "cap_shells-1", "cap_solids-1", "cap_xforms-1"};
  for (int i = 0; i < 6; i++) {
    uint64_t saved = *caps[i];
    *caps[i] = saved - 1ULL;
    uint64_t crc = leanqbe_brep_stepimp_extract_scene(&idx, &out);
    CHECK(crc == BREP_STEPIMP_ERR_CAPACITY, names[i]);
    *caps[i] = saved;
  }

  guard_free(&bx);
  guard_free(&bso);
  guard_free(&bsh);
  guard_free(&bf);
  guard_free(&be);
  guard_free(&bv);
  guard_free(&eb);
  guard_free(&gb);
}

static void benchmark_step_file(const char *path) {
  FILE *fp = fopen(path, "rb");
  if (!fp) {
    fprintf(stderr, "FAIL: cannot open %s\n", path);
    g_fail++;
    return;
  }
  fseek(fp, 0, SEEK_END);
  long fsz = ftell(fp);
  fseek(fp, 0, SEEK_SET);
  if (fsz <= 0) {
    fclose(fp);
    fprintf(stderr, "FAIL: empty file %s\n", path);
    g_fail++;
    return;
  }
  size_t len = (size_t)fsz;
  GuardBuf gb = guard_alloc_end(len);
  if (fread(gb.ptr, 1U, len, fp) != len) {
    fclose(fp);
    guard_free(&gb);
    fprintf(stderr, "FAIL: short read %s\n", path);
    g_fail++;
    return;
  }
  fclose(fp);

  const uint64_t cap_ents = 500000ULL;
  BrepStepImpEnt *ents = (BrepStepImpEnt *)calloc((size_t)cap_ents, sizeof(BrepStepImpEnt));
  uint64_t n_ents = 0;

  double t0 = now_ms();
  uint64_t rc_idx = leanqbe_brep_stepimp_index_entities(gb.ptr, (uint64_t)len, ents, cap_ents, &n_ents);
  double t1 = now_ms();
  CHECK(rc_idx == BREP_STEPIMP_OK && n_ents > 0ULL, "real STEP index_entities OK");

  uint64_t n_cp = 0, n_af = 0, n_prod = 0, n_xform = 0;
  for (uint64_t i = 0; i < n_ents; i++) {
    if (ents[i].kind == BREP_STEPIMP_K_CARTESIAN_POINT) n_cp++;
    else if (ents[i].kind == BREP_STEPIMP_K_ADVANCED_FACE) n_af++;
    else if (ents[i].kind == BREP_STEPIMP_K_PRODUCT_DEFINITION) n_prod++;
    else if (ents[i].kind == BREP_STEPIMP_K_ITEM_DEFINED_XFORM) n_xform++;
  }

  BrepStepImpIdx idx = {gb.ptr, (uint64_t)len, ents, n_ents};
  BrepStepImpSceneOut out;
  memset(&out, 0, sizeof(out));
  out.cap_verts = 200000ULL;
  out.cap_edges = 200000ULL;
  out.cap_faces = 50000ULL;
  out.cap_shells = 10000ULL;
  out.cap_solids = 5000ULL;
  out.cap_xforms = 5000ULL;
  out.verts = (BrepStepImpVert *)calloc((size_t)out.cap_verts, sizeof(BrepStepImpVert));
  out.edges = (BrepStepImpEdge *)calloc((size_t)out.cap_edges, sizeof(BrepStepImpEdge));
  out.faces = (BrepStepImpFace *)calloc((size_t)out.cap_faces, sizeof(BrepStepImpFace));
  out.shells = (BrepStepImpShell *)calloc((size_t)out.cap_shells, sizeof(BrepStepImpShell));
  out.solids = (BrepStepImpSolid *)calloc((size_t)out.cap_solids, sizeof(BrepStepImpSolid));
  out.xforms = (BrepStepImpXform *)calloc((size_t)out.cap_xforms, sizeof(BrepStepImpXform));

  double t2 = now_ms();
  uint64_t rc_sc = leanqbe_brep_stepimp_extract_scene(&idx, &out);
  double t3 = now_ms();
  CHECK(rc_sc == BREP_STEPIMP_OK, "real STEP extract_scene OK");

  printf("BENCH %s: size=%zu B (%.2f MB) | index=%.2f ms (%" PRIu64 " ents: "
         "%" PRIu64 " CARTESIAN_POINT, %" PRIu64 " ADVANCED_FACE, "
         "%" PRIu64 " PRODUCT_DEFINITION, %" PRIu64 " ITEM_DEFINED_XFORM) | "
         "extract=%.2f ms (rc=%" PRIu64 ": verts=%" PRIu64 ", edges=%" PRIu64
         ", faces=%" PRIu64 ", shells=%" PRIu64 ", solids=%" PRIu64 ", xforms=%" PRIu64 ")\n",
         path, len, (double)len / (1024.0 * 1024.0), t1 - t0, n_ents,
         n_cp, n_af, n_prod, n_xform, t3 - t2, rc_sc,
         out.n_verts, out.n_edges, out.n_faces, out.n_shells, out.n_solids, out.n_xforms);

  free(out.xforms);
  free(out.solids);
  free(out.shells);
  free(out.faces);
  free(out.edges);
  free(out.verts);
  free(ents);
  guard_free(&gb);
}

int main(int argc, char **argv) {
  test_parse_fixed_s6();
  test_index_and_syntax_edges();
  test_all_geoms_voids_xform_and_capacity();
  for (int i = 1; i < argc; i++) {
    benchmark_step_file(argv[i]);
  }
  printf("verified_step_import_e2e_test: %d passed, %d failed\n", g_pass, g_fail);
  return g_fail == 0 ? 0 : 1;
}
