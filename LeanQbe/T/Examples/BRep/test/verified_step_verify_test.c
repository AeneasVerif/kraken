/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Live x86-64 Machine-Code Smoke, Corpus & Adversarial Negative-Tamper Suite for
 * Verified C0 `.step`-on-Disk Validator (`NativeBRepStepVerify`, <= std3, 0 sorry).
 *
 * Build & run with ASan + UBSan + LSan (against verified_brep_step_verify_x64.o):
 *   gcc -c /tmp/brep_step_s1/verified_brep_step_verify_x64.S \
 *       -o /tmp/brep_step_s1/verified_brep_step_verify_x64.o
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *       verified_step_verify_test.c /tmp/brep_step_s1/verified_brep_step_verify_x64.o \
 *       -o /tmp/brep_step_s1/verified_step_verify_test
 *   ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 \
 *     UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1 \
 *     /tmp/brep_step_s1/verified_step_verify_test [--corpus-dir <dir>] [--check-file <path>]
 */

#define _POSIX_C_SOURCE 200809L

#include <dirent.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>

typedef uint8_t  u8;
typedef uint32_t u32;
typedef uint64_t u64;

#define BREP_OK            1ULL
#define BREP_ERR_CAPACITY  5ULL
#define BREP_ERR_CERT_FAIL 6ULL
#define BREP_STEPV_ERR     0xFFFFFFFFFFFFFFFFULL

/* Exact LP64 ABI structs matching LeanQbe/T/Examples/BRep/Src/StepVerify.lean */
typedef struct {
  u32 kind;
  u32 body_st;
  u32 body_en;
  u32 a0;
  u32 a1;
  u32 a2;
  u32 aux0;
  u32 aux1;
} BrepStepVSlot;

_Static_assert(sizeof(BrepStepVSlot) == 32, "BrepStepVSlot must be 32 bytes");
_Static_assert(offsetof(BrepStepVSlot, a0) == 12, "BrepStepVSlot.a0 offset");
_Static_assert(offsetof(BrepStepVSlot, aux0) == 24, "BrepStepVSlot.aux0 offset");

typedef struct {
  const u8      *buf;
  u64            len;
  BrepStepVSlot *slots;
  u64            max_slots;
  u64            flags;
  u64            err_code;
} BrepStepVerifyDesc;

_Static_assert(sizeof(BrepStepVerifyDesc) == 48, "BrepStepVerifyDesc must be 48 bytes");
_Static_assert(offsetof(BrepStepVerifyDesc, slots) == 16, "BrepStepVerifyDesc.slots offset");
_Static_assert(offsetof(BrepStepVerifyDesc, err_code) == 40, "BrepStepVerifyDesc.err_code offset");

/* Exported kernel-verified SysV x86-64 symbols from brepStepVerifyImg */
extern u64 leanqbe_brep_stepv_cmp_lex(const u8 *buf, u64 s1, u64 l1, u64 s2, u64 l2);
extern u64 leanqbe_brep_stepv_scan_complex(const u8 *buf, u64 len, u64 pos, u64 flags);
extern u64 leanqbe_brep_stepv_check_header(const u8 *buf, u64 len, u64 flags);
extern u64 leanqbe_brep_stepv_pass1_index(BrepStepVerifyDesc *desc, u64 pos);
extern u64 leanqbe_brep_stepv_check_all_refs(BrepStepVerifyDesc *desc);
extern u64 leanqbe_brep_stepv_check_shell(BrepStepVerifyDesc *desc, u64 cs_id);
extern u64 leanqbe_brep_stepv_check_roots(BrepStepVerifyDesc *desc);
extern u64 leanqbe_brep_step_verify_bytes(BrepStepVerifyDesc *desc);

#define CHECK(cond)                                                                                \
  do {                                                                                             \
    if (!(cond)) {                                                                                 \
      fprintf(stderr, "FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond);                           \
      exit(1);                                                                                     \
    }                                                                                              \
  } while (0)

static u64 run_verify_str(const char *txt, u64 max_slots, u64 flags, u64 *out_err) {
  size_t n = strlen(txt);
  u8 *copy = (u8 *)malloc(n > 0 ? n : 1);
  CHECK(copy != NULL);
  if (n > 0) memcpy(copy, txt, n);
  BrepStepVSlot *slots = (BrepStepVSlot *)calloc(max_slots > 0 ? (size_t)max_slots : 1,
                                                 sizeof(BrepStepVSlot));
  CHECK(slots != NULL);
  BrepStepVerifyDesc d;
  d.buf = copy;
  d.len = (u64)n;
  d.slots = slots;
  d.max_slots = max_slots;
  d.flags = flags;
  d.err_code = 0xDEADBEEFULL;
  u64 rc = leanqbe_brep_step_verify_bytes(&d);
  if (out_err) *out_err = d.err_code;
  free(slots);
  free(copy);
  return rc;
}

static char *replace_once(const char *src, const char *needle, const char *repl) {
  const char *pos = strstr(src, needle);
  CHECK(pos != NULL);
  size_t pre = (size_t)(pos - src);
  size_t nlen = strlen(needle);
  size_t rlen = strlen(repl);
  size_t slen = strlen(src);
  char *out = (char *)malloc(slen - nlen + rlen + 1);
  CHECK(out != NULL);
  memcpy(out, src, pre);
  memcpy(out + pre, repl, rlen);
  memcpy(out + pre + rlen, pos + nlen, slen - pre - nlen + 1);
  return out;
}

/* ============================================================================
 * Minimal Valid Watertight Tetrahedron Builder (AP214 Ed.3 / AP242 / Voids)
 * ============================================================================ */

static const char *VALID_TET_AP214 =
  "ISO-10303-21;\n"
  "HEADER;\n"
  "FILE_DESCRIPTION(('LeanQbe Verified Tet'),'2;1');\n"
  "FILE_NAME('tet.step','2026-12-15T00:00:00',('leanqbe'),(''),'','','');\n"
  "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n"
  "ENDSEC;\n"
  "DATA;\n"
  "#1=APPLICATION_CONTEXT('automotive design');\n"
  "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#1);\n"
  "#3=PRODUCT_CONTEXT('',#1,'mechanical');\n"
  "#4=PRODUCT('tet','tet','',(#3));\n"
  "#5=PRODUCT_DEFINITION_FORMATION('','',#4);\n"
  "#6=PRODUCT_DEFINITION_CONTEXT('part definition',#1,'design');\n"
  "#7=PRODUCT_DEFINITION('design','',#5,#6);\n"
  "#8=PRODUCT_DEFINITION_SHAPE('','',#7);\n"
  "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n"
  "#10=(NAMED_UNIT(*)PLANE_ANGLE_UNIT()SI_UNIT($,.RADIAN.));\n"
  "#11=(NAMED_UNIT(*)SI_UNIT($,.STERADIAN.)SOLID_ANGLE_UNIT());\n"
  "#12=UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(1.E-07),#9,'distance_accuracy_value','confusion accuracy');\n"
  "#13=(GEOMETRIC_REPRESENTATION_CONTEXT(3)GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#12))"
      "GLOBAL_UNIT_ASSIGNED_CONTEXT((#9,#10,#11))REPRESENTATION_CONTEXT('Context #1','3D Context'));\n"
  "#14=CARTESIAN_POINT('',(0.,0.,0.));\n"
  "#15=DIRECTION('',(0.,0.,1.));\n"
  "#16=DIRECTION('',(1.,0.,0.));\n"
  "#17=AXIS2_PLACEMENT_3D('',#14,#15,#16);\n"
  /* 4 vertices: v0=(0,0,0), v1=(1,0,0), v2=(0,1,0), v3=(0,0,1) */
  "#20=CARTESIAN_POINT('v0',(0.,0.,0.));\n"
  "#21=VERTEX_POINT('vp0',#20);\n"
  "#22=CARTESIAN_POINT('v1',(1.,0.,0.));\n"
  "#23=VERTEX_POINT('vp1',#22);\n"
  "#24=CARTESIAN_POINT('v2',(0.,1.,0.));\n"
  "#25=VERTEX_POINT('vp2',#24);\n"
  "#26=CARTESIAN_POINT('v3',(0.,0.,1.));\n"
  "#27=VERTEX_POINT('vp3',#26);\n"
  /* 6 edges: e0(0->1), e1(1->2), e2(2->0), e3(0->3), e4(1->3), e5(2->3) */
  "#30=DIRECTION('',(1.,0.,0.));\n"
  "#31=VECTOR('',#30,1.);\n"
  "#32=LINE('',#20,#31);\n"
  "#33=EDGE_CURVE('e0',#21,#23,#32,.T.);\n"
  "#34=DIRECTION('',(-0.707106,0.707106,0.));\n"
  "#35=VECTOR('',#34,1.414214);\n"
  "#36=LINE('',#22,#35);\n"
  "#37=EDGE_CURVE('e1',#23,#25,#36,.T.);\n"
  "#38=DIRECTION('',(0.,-1.,0.));\n"
  "#39=VECTOR('',#38,1.);\n"
  "#40=LINE('',#24,#39);\n"
  "#41=EDGE_CURVE('e2',#25,#21,#40,.T.);\n"
  "#42=DIRECTION('',(0.,0.,1.));\n"
  "#43=VECTOR('',#42,1.);\n"
  "#44=LINE('',#20,#43);\n"
  "#45=EDGE_CURVE('e3',#21,#27,#44,.T.);\n"
  "#46=DIRECTION('',(-0.707106,0.,0.707106));\n"
  "#47=VECTOR('',#46,1.414214);\n"
  "#48=LINE('',#22,#47);\n"
  "#49=EDGE_CURVE('e4',#23,#27,#48,.T.);\n"
  "#50=DIRECTION('',(0.,-0.707106,0.707106));\n"
  "#51=VECTOR('',#50,1.414214);\n"
  "#52=LINE('',#24,#51);\n"
  "#53=EDGE_CURVE('e5',#25,#27,#52,.T.);\n"
  /* 4 planes */
  "#60=PLANE('p0',#17);\n"
  "#61=PLANE('p1',#17);\n"
  "#62=PLANE('p2',#17);\n"
  "#63=PLANE('p3',#17);\n"
  /* Face 0 (bottom, 0->2->1): -e2, -e1, -e0 */
  "#70=ORIENTED_EDGE('',*,*,#41,.F.);\n"
  "#71=ORIENTED_EDGE('',*,*,#37,.F.);\n"
  "#72=ORIENTED_EDGE('',*,*,#33,.F.);\n"
  "#73=EDGE_LOOP('',(#70,#71,#72));\n"
  "#74=FACE_OUTER_BOUND('',#73,.T.);\n"
  "#75=ADVANCED_FACE('f0',(#74),#60,.F.);\n"
  /* Face 1 (0->1->3): +e0, +e4, -e3 */
  "#80=ORIENTED_EDGE('',*,*,#33,.T.);\n"
  "#81=ORIENTED_EDGE('',*,*,#49,.T.);\n"
  "#82=ORIENTED_EDGE('',*,*,#45,.F.);\n"
  "#83=EDGE_LOOP('',(#80,#81,#82));\n"
  "#84=FACE_OUTER_BOUND('',#83,.T.);\n"
  "#85=ADVANCED_FACE('f1',(#84),#61,.T.);\n"
  /* Face 2 (1->2->3): +e1, +e5, -e4 */
  "#90=ORIENTED_EDGE('',*,*,#37,.T.);\n"
  "#91=ORIENTED_EDGE('',*,*,#53,.T.);\n"
  "#92=ORIENTED_EDGE('',*,*,#49,.F.);\n"
  "#93=EDGE_LOOP('',(#90,#91,#92));\n"
  "#94=FACE_OUTER_BOUND('',#93,.T.);\n"
  "#95=ADVANCED_FACE('f2',(#94),#62,.T.);\n"
  /* Face 3 (2->0->3): +e2, +e3, -e5 */
  "#100=ORIENTED_EDGE('',*,*,#41,.T.);\n"
  "#101=ORIENTED_EDGE('',*,*,#45,.T.);\n"
  "#102=ORIENTED_EDGE('',*,*,#53,.F.);\n"
  "#103=EDGE_LOOP('',(#100,#101,#102));\n"
  "#104=FACE_OUTER_BOUND('',#103,.T.);\n"
  "#105=ADVANCED_FACE('f3',(#104),#63,.T.);\n"
  /* Closed shell + solid + ABSR + SDR */
  "#110=CLOSED_SHELL('cs0',(#75,#85,#95,#105));\n"
  "#111=MANIFOLD_SOLID_BREP('tet',#110);\n"
  "#112=ADVANCED_BREP_SHAPE_REPRESENTATION('tet',(#17,#111),#13);\n"
  "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#112);\n"
  "ENDSEC;\n"
  "END-ISO-10303-21;\n";

/* ============================================================================
 * 1. Direct Helper & Positive Conformance Tests
 * ============================================================================ */

static void test_helpers_and_positive(void) {
  /* cmp_lex: 0=<, 1===, 2=> */
  const u8 *s = (const u8 *)"BOUNDED_SURFACE_B_SPLINE_SURFACE";
  CHECK(leanqbe_brep_stepv_cmp_lex(s, 0, 15, 16, 16) == 0ULL);  /* BOUNDED < B_SPLINE ('O' < '_') */
  CHECK(leanqbe_brep_stepv_cmp_lex(s, 16, 16, 0, 15) == 2ULL);
  CHECK(leanqbe_brep_stepv_cmp_lex(s, 0, 15, 0, 15) == 1ULL);   /* equal */

  /* scan_complex: sorted vs unsorted */
  const char *cx_ok =
    "(BOUNDED_SURFACE()B_SPLINE_SURFACE(1,1,((#20,#22),(#24,#26)),.UNSPECIFIED.,.F.,.F.,.F.)"
    "B_SPLINE_SURFACE_WITH_KNOTS((2,2),(2,2),(0.,1.),(0.,1.),.UNSPECIFIED.)"
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(((1.,1.),(1.,1.)))"
    "REPRESENTATION_ITEM('')SURFACE())";
  u64 r_cx = leanqbe_brep_stepv_scan_complex((const u8 *)cx_ok, strlen(cx_ok), 0ULL, 1ULL);
  CHECK(r_cx != 0ULL && (r_cx >> 8ULL) == strlen(cx_ok));

  const char *cx_bad_order =
    "(SURFACE()BOUNDED_SURFACE()REPRESENTATION_ITEM(''))";
  CHECK(leanqbe_brep_stepv_scan_complex((const u8 *)cx_bad_order, strlen(cx_bad_order), 0ULL, 1ULL) == 0ULL);

  const char *cx_bad_w =
    "(BOUNDED_SURFACE()B_SPLINE_SURFACE(1,1,((#20,#22),(#24,#26)),.UNSPECIFIED.,.F.,.F.,.F.)"
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(((1.,0.),(1.,1.)))"
    "REPRESENTATION_ITEM('')SURFACE())";
  CHECK(leanqbe_brep_stepv_scan_complex((const u8 *)cx_bad_w, strlen(cx_bad_w), 0ULL, 1ULL) == 0ULL);

  /* Valid AP214 Ed.3 tetrahedron (default & strict) */
  u64 err = 999;
  CHECK(run_verify_str(VALID_TET_AP214, 256, 0ULL, &err) == BREP_OK);
  CHECK(err == 0ULL);
  CHECK(run_verify_str(VALID_TET_AP214, 256, 1ULL, &err) == BREP_OK);
  CHECK(err == 0ULL);

  /* Valid AP242 tetrahedron */
  char *tet_ap242 = replace_once(
    VALID_TET_AP214,
    "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }",
    "AP242_MANAGED_MODEL_BASED_3D_ENGINEERING_MIM_LF { 1 0 10303 442 1 1 4 }");
  CHECK(run_verify_str(tet_ap242, 256, 1ULL, &err) == BREP_OK);
  free(tet_ap242);

  /* Valid BREP_WITH_VOIDS with distinct cavity CLOSED_SHELL and AIC 514 WR5 `.F.` orientation */
  const char *void_shell_defs =
    "#120=ORIENTED_EDGE('',*,*,#41,.F.);#121=ORIENTED_EDGE('',*,*,#37,.F.);"
    "#122=ORIENTED_EDGE('',*,*,#33,.F.);#123=EDGE_LOOP('',(#120,#121,#122));"
    "#124=FACE_OUTER_BOUND('',#123,.T.);#125=ADVANCED_FACE('v0',(#124),#60,.T.);\n"
    "#130=ORIENTED_EDGE('',*,*,#33,.T.);#131=ORIENTED_EDGE('',*,*,#49,.T.);"
    "#132=ORIENTED_EDGE('',*,*,#45,.F.);#133=EDGE_LOOP('',(#130,#131,#132));"
    "#134=FACE_OUTER_BOUND('',#133,.T.);#135=ADVANCED_FACE('v1',(#134),#61,.F.);\n"
    "#140=ORIENTED_EDGE('',*,*,#37,.T.);#141=ORIENTED_EDGE('',*,*,#53,.T.);"
    "#142=ORIENTED_EDGE('',*,*,#49,.F.);#143=EDGE_LOOP('',(#140,#141,#142));"
    "#144=FACE_OUTER_BOUND('',#143,.T.);#145=ADVANCED_FACE('v2',(#144),#62,.F.);\n"
    "#150=ORIENTED_EDGE('',*,*,#41,.T.);#151=ORIENTED_EDGE('',*,*,#45,.T.);"
    "#152=ORIENTED_EDGE('',*,*,#53,.F.);#153=EDGE_LOOP('',(#150,#151,#152));"
    "#154=FACE_OUTER_BOUND('',#153,.T.);#155=ADVANCED_FACE('v3',(#154),#63,.F.);\n"
    "#115=CLOSED_SHELL('cs_void',(#125,#135,#145,#155));\n"
    "#114=ORIENTED_CLOSED_SHELL('',*,#115,.F.);\n"
    "#111=BREP_WITH_VOIDS('tet_void',#110,(#114));\n";
  char *tet_bwv = replace_once(
    VALID_TET_AP214,
    "#111=MANIFOLD_SOLID_BREP('tet',#110);\n",
    void_shell_defs);
  u64 rc_bwv = run_verify_str(tet_bwv, 256, 1ULL, &err);
  if (rc_bwv != BREP_OK) fprintf(stderr, "tet_bwv rc=%llu err=%llu\n", (unsigned long long)rc_bwv, (unsigned long long)err);
  CHECK(rc_bwv == BREP_OK);
  free(tet_bwv);

  /* Valid CONICAL_SURFACE (radius=5.0, semi_angle=0.5 < pi/2) + rational B-spline surface */
  char *tet_cone = replace_once(
    VALID_TET_AP214,
    "#60=PLANE('p0',#17);\n"
    "#61=PLANE('p1',#17);\n",
    "#60=CONICAL_SURFACE('c0',#17,5.0,0.5);\n"
    "#61=(BOUNDED_SURFACE()B_SPLINE_SURFACE(1,1,((#20,#22),(#24,#26)),.UNSPECIFIED.,.F.,.F.,.F.)"
    "B_SPLINE_SURFACE_WITH_KNOTS((2,2),(2,2),(0.,1.),(0.,1.),.UNSPECIFIED.)"
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(((1.,1.5),(2.,1.)))"
    "REPRESENTATION_ITEM('bs1')SURFACE());\n");
  CHECK(run_verify_str(tet_cone, 256, 1ULL, &err) == BREP_OK);
  free(tet_cone);

  /* Valid SURFACE_CURVE + PCURVE */
  char *tet_pcrv = replace_once(
    VALID_TET_AP214,
    "#33=EDGE_CURVE('e0',#21,#23,#32,.T.);\n",
    "#120=DEFINITIONAL_REPRESENTATION('',(#32),#13);\n"
    "#121=PCURVE('',#60,#120);\n"
    "#122=SURFACE_CURVE('',#32,(#121),.PCURVE_S1.);\n"
    "#33=EDGE_CURVE('e0',#21,#23,#122,.T.);\n");
  CHECK(run_verify_str(tet_pcrv, 256, 1ULL, &err) == BREP_OK);
  free(tet_pcrv);

  /* Probe E (positive): two MANIFOLD_SOLID_BREPs sharing ONE valid CLOSED_SHELL */
  char *tet_shared_cs = replace_once(
    VALID_TET_AP214,
    "#111=MANIFOLD_SOLID_BREP('tet',#110);\n"
    "#112=ADVANCED_BREP_SHAPE_REPRESENTATION('tet',(#17,#111),#13);\n",
    "#111=MANIFOLD_SOLID_BREP('tet_a',#110);\n"
    "#114=MANIFOLD_SOLID_BREP('tet_b',#110);\n"
    "#112=ADVANCED_BREP_SHAPE_REPRESENTATION('tet',(#17,#111,#114),#13);\n");
  CHECK(run_verify_str(tet_shared_cs, 256, 1ULL, &err) == BREP_OK);
  free(tet_shared_cs);

  /* Valid DEGENERATE_TOROIDAL_SURFACE with optional trailing boolean .T. */
  char *tet_dtorus = replace_once(
    VALID_TET_AP214,
    "#60=PLANE('p0',#17);\n",
    "#60=DEGENERATE_TOROIDAL_SURFACE('t0',#17,5.0,10.0,.T.);\n");
  CHECK(run_verify_str(tet_dtorus, 256, 1ULL, &err) == BREP_OK);
  free(tet_dtorus);

  printf("[PASS] helpers + positive conformance tests (AP214 Ed.3, AP242, BWV .F., Cone, NURBS, PCURVE, Shared-CS, DegTorus)\n");
}

/* ============================================================================
 * 2. Comprehensive Negative Tamper Suite (ALL MUST FAIL CLOSED!)
 * ============================================================================ */

static void assert_fails(const char *label, const char *txt, u64 flags, u64 exp_rc, u64 exp_err) {
  u64 err = 0;
  u64 rc = run_verify_str(txt, 256, flags, &err);
  if (rc != exp_rc || (exp_err != 0 && err != exp_err)) {
    fprintf(stderr, "FAIL negative '%s': got rc=%" PRIu64 " err=%" PRIu64
                    " (expected rc=%" PRIu64 " err=%" PRIu64 ")\n",
            label, rc, err, exp_rc, exp_err);
    exit(1);
  }
}

static void test_negative_tampers(void) {
  /* 1. Missing AP214/AP242 root entities */
  char *no_apd = replace_once(
    VALID_TET_AP214,
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#1);\n",
    "");
  assert_fails("missing APD", no_apd, 1ULL, BREP_ERR_CERT_FAIL, 113ULL);
  free(no_apd);

  char *no_sdr = replace_once(
    VALID_TET_AP214,
    "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#112);\n",
    "");
  assert_fails("missing SDR", no_sdr, 1ULL, BREP_ERR_CERT_FAIL, 113ULL);
  free(no_sdr);

  char *no_absr = replace_once(
    VALID_TET_AP214,
    "#112=ADVANCED_BREP_SHAPE_REPRESENTATION('tet',(#17,#111),#13);\n"
    "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#112);\n",
    "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#13);\n");
  assert_fails("missing ABSR", no_absr, 1ULL, BREP_ERR_CERT_FAIL, 113ULL);
  free(no_absr);

  char *bad_sdr_tgt = replace_once(
    VALID_TET_AP214,
    "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#112);\n",
    "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#13);\n");
  assert_fails("SDR not linking ABSR", bad_sdr_tgt, 1ULL, BREP_ERR_CERT_FAIL, 612ULL);
  free(bad_sdr_tgt);

  /* 2. Flipped AIC 514 WR5 `.T.` void shell -> MUST REJECT (err 603)! */
  char *bad_wr5 = replace_once(
    VALID_TET_AP214,
    "#111=MANIFOLD_SOLID_BREP('tet',#110);\n",
    "#115=CLOSED_SHELL('cs_void',(#75,#85,#95,#105));\n"
    "#114=ORIENTED_CLOSED_SHELL('',*,#115,.T.);\n"
    "#111=BREP_WITH_VOIDS('tet_bad_wr5',#110,(#114));\n");
  assert_fails("AIC 514 WR5 .T. void", bad_wr5, 1ULL, BREP_ERR_CERT_FAIL, 603ULL);
  free(bad_wr5);

  /* 3. Broken VERTEX_POINT :=: head-to-tail loop closure */
  char *bad_loop_chain = replace_once(
    VALID_TET_AP214,
    "#81=ORIENTED_EDGE('',*,*,#49,.T.);\n",
    "#81=ORIENTED_EDGE('',*,*,#49,.F.);\n");
  assert_fails("broken VP loop chain", bad_loop_chain, 1ULL, BREP_ERR_CERT_FAIL, 309ULL);
  free(bad_loop_chain);

  char *bad_loop_wrap = replace_once(
    VALID_TET_AP214,
    "#83=EDGE_LOOP('',(#80,#81,#82));\n",
    "#83=EDGE_LOOP('',(#80,#81));\n");
  assert_fails("unclosed VP loop wrap", bad_loop_wrap, 1ULL, BREP_ERR_CERT_FAIL, 316ULL);
  free(bad_loop_wrap);

  /* 4. Naked half-edge (degree-1: omit face 3 from CLOSED_SHELL) */
  char *naked_edge = replace_once(
    VALID_TET_AP214,
    "#110=CLOSED_SHELL('cs0',(#75,#85,#95,#105));\n",
    "#110=CLOSED_SHELL('cs0',(#75,#85,#95));\n");
  assert_fails("naked half-edge (deg 1)", naked_edge, 1ULL, BREP_ERR_CERT_FAIL, 312ULL);
  free(naked_edge);

  /* 5. Same-sense twin (flip FACE_OUTER_BOUND #84 orientation from .T. to .F.) */
  char *same_sense = replace_once(
    VALID_TET_AP214,
    "#84=FACE_OUTER_BOUND('',#83,.T.);\n",
    "#84=FACE_OUTER_BOUND('',#83,.F.);\n");
  assert_fails("same-sense twin", same_sense, 1ULL, BREP_ERR_CERT_FAIL, 312ULL);
  free(same_sense);

  /* 6. Unsorted complex entity keywords */
  char *unsorted_cx = replace_once(
    VALID_TET_AP214,
    "#9=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));\n",
    "#9=(SI_UNIT(.MILLI.,.METRE.)LENGTH_UNIT()NAMED_UNIT(*));\n");
  assert_fails("unsorted complex keywords", unsorted_cx, 1ULL, BREP_ERR_CERT_FAIL, 108ULL);
  free(unsorted_cx);

  /* 7. Invalid CONICAL_SURFACE semi_angle (0, negative, >= pi/2) */
  char *cone_zero = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n", "#60=CONICAL_SURFACE('c0',#17,5.0,0.0);\n");
  assert_fails("cone semi_angle=0", cone_zero, 1ULL, BREP_ERR_CERT_FAIL, 111ULL);
  free(cone_zero);

  char *cone_neg = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n", "#60=CONICAL_SURFACE('c0',#17,5.0,-0.3);\n");
  assert_fails("cone semi_angle<0", cone_neg, 1ULL, BREP_ERR_CERT_FAIL, 111ULL);
  free(cone_neg);

  char *cone_big = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n", "#60=CONICAL_SURFACE('c0',#17,5.0,1.60);\n");
  assert_fails("cone semi_angle>=pi/2", cone_big, 1ULL, BREP_ERR_CERT_FAIL, 111ULL);
  free(cone_big);

  /* 8. Non-positive NURBS weight & non-positive cylinder radius & zero DIRECTION */
  char *nurbs_zero_w = replace_once(
    VALID_TET_AP214,
    "#61=PLANE('p1',#17);\n",
    "#61=(BOUNDED_SURFACE()B_SPLINE_SURFACE(1,1,((#20,#22),(#24,#26)),.UNSPECIFIED.,.F.,.F.,.F.)"
    "GEOMETRIC_REPRESENTATION_ITEM()RATIONAL_B_SPLINE_SURFACE(((1.,-0.5),(1.,1.)))"
    "REPRESENTATION_ITEM('bs1')SURFACE());\n");
  assert_fails("negative NURBS weight", nurbs_zero_w, 1ULL, BREP_ERR_CERT_FAIL, 108ULL);
  free(nurbs_zero_w);

  char *cyl_zero_r = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n", "#60=CYLINDRICAL_SURFACE('c0',#17,0.0);\n");
  assert_fails("cylinder radius=0", cyl_zero_r, 1ULL, BREP_ERR_CERT_FAIL, 111ULL);
  free(cyl_zero_r);

  char *zero_dir = replace_once(
    VALID_TET_AP214, "#15=DIRECTION('',(0.,0.,1.));\n", "#15=DIRECTION('',(0.,0.,0.));\n");
  assert_fails("zero DIRECTION", zero_dir, 1ULL, BREP_ERR_CERT_FAIL, 111ULL);
  free(zero_dir);

  /* 9. Dangling #ref & duplicate #id & #0 entity ID */
  char *dangling_ref = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n", "#60=PLANE('p0',#200);\n");
  assert_fails("dangling #ref", dangling_ref, 1ULL, BREP_ERR_CERT_FAIL, 204ULL);
  free(dangling_ref);

  char *dup_id = replace_once(
    VALID_TET_AP214,
    "#61=PLANE('p1',#17);\n",
    "#61=PLANE('p1',#17);\n#61=PLANE('dup',#17);\n");
  assert_fails("duplicate #id", dup_id, 1ULL, BREP_ERR_CERT_FAIL, 106ULL);
  free(dup_id);

  char *zero_id = replace_once(
    VALID_TET_AP214,
    "#60=PLANE('p0',#17);\n",
    "#0=PLANE('z',#17);\n#60=PLANE('p0',#17);\n");
  assert_fails("#0 entity id", zero_id, 1ULL, BREP_ERR_CERT_FAIL, 105ULL);
  free(zero_id);

  /* 10. Truncated envelope & trailing junk & AP214 Ed.1 in strict mode */
  char *trunc_eof = replace_once(VALID_TET_AP214, "END-ISO-10303-21;\n", "");
  assert_fails("truncated END-ISO", trunc_eof, 1ULL, BREP_ERR_CERT_FAIL, 103ULL);
  free(trunc_eof);

  char *trail_junk = replace_once(VALID_TET_AP214, "END-ISO-10303-21;\n", "END-ISO-10303-21;\nX");
  assert_fails("trailing junk", trail_junk, 1ULL, BREP_ERR_CERT_FAIL, 103ULL);
  free(trail_junk);

  char *ed1_strict = replace_once(
    VALID_TET_AP214,
    "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }",
    "AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }");
  assert_fails("AP214 Ed.1 rejected in strict mode", ed1_strict, 1ULL, BREP_ERR_CERT_FAIL, 2ULL);
  /* Legacy compat mode (flags=0) accepts AP214 Ed.1 */
  u64 err0 = 0;
  CHECK(run_verify_str(ed1_strict, 256, 0ULL, &err0) == BREP_OK);
  free(ed1_strict);

  /* 11. Empty / short / UINT64_MAX / capacity bounds */
  assert_fails("empty buffer", "", 1ULL, BREP_ERR_CERT_FAIL, 1ULL);
  assert_fails("short buffer", "ISO-10303-21;\nHEADER;\n", 1ULL, BREP_ERR_CERT_FAIL, 1ULL);

  BrepStepVSlot tiny_slots[8];
  memset(tiny_slots, 0, sizeof(tiny_slots));
  BrepStepVerifyDesc bd = { (const u8 *)VALID_TET_AP214, UINT64_MAX, tiny_slots, 8, 1ULL, 0ULL };
  CHECK(leanqbe_brep_step_verify_bytes(&bd) == BREP_ERR_CERT_FAIL && bd.err_code == 1ULL);

  bd.len = strlen(VALID_TET_AP214);
  bd.max_slots = UINT64_MAX;
  CHECK(leanqbe_brep_step_verify_bytes(&bd) == BREP_ERR_CERT_FAIL && bd.err_code == 1ULL);

  bd.max_slots = 1;
  CHECK(leanqbe_brep_step_verify_bytes(&bd) == BREP_ERR_CERT_FAIL && bd.err_code == 1ULL);

  /* Capacity overflow: valid file with max id #113, given max_slots=64 -> BREP_ERR_CAPACITY */
  u64 cap_err = 0;
  CHECK(run_verify_str(VALID_TET_AP214, 64, 1ULL, &cap_err) == BREP_ERR_CAPACITY);
  CHECK(cap_err >= 64ULL);

  /* 12. R2 Adversarial Probes A, B, C, D, F + FILE_SCHEMA suffix/trailing garbage */
  /* Probe A: CONICAL_SURFACE pi/2 off-by-one (1.570796329 > pi/2 = 1.57079632679...) */
  char *probe_a = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n",
    "#60=CONICAL_SURFACE('c0',#17,5.0,1.570796329);\n");
  assert_fails("Probe A: cone semi_angle 1.570796329 > pi/2", probe_a, 1ULL,
               BREP_ERR_CERT_FAIL, 111ULL);
  free(probe_a);

  /* Probe B: CONICAL_SURFACE with lowercase e exponent in strict mode (trailing token after 1.0) */
  char *probe_b = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n",
    "#60=CONICAL_SURFACE('c0',#17,5.0,1.0e+50);\n");
  assert_fails("Probe B: cone 1.0e+50 strict trailing token", probe_b, 1ULL,
               BREP_ERR_CERT_FAIL, 111ULL);
  free(probe_b);

  /* Probe C: CYLINDRICAL_SURFACE with trailing garbage tokens */
  char *probe_c = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n",
    "#60=CYLINDRICAL_SURFACE('c0',#17,5.0GARBAGE,-999);\n");
  assert_fails("Probe C: cylinder trailing garbage", probe_c, 1ULL, BREP_ERR_CERT_FAIL, 111ULL);
  free(probe_c);

  /* Probe D: Hollow-file structural checks */
  char *probe_d_fd = replace_once(
    VALID_TET_AP214, "FILE_DESCRIPTION(('LeanQbe Verified Tet'),'2;1');\n",
    "FILE_DESCRIPTION();\n");
  assert_fails("Probe D1: empty FILE_DESCRIPTION()", probe_d_fd, 1ULL, BREP_ERR_CERT_FAIL, 2ULL);
  free(probe_d_fd);

  char *probe_d_plane = replace_once(
    VALID_TET_AP214, "#60=PLANE('p0',#17);\n", "#60=PLANE('p0',#110);\n");
  assert_fails("Probe D2: PLANE referencing non-AX2", probe_d_plane, 1ULL,
               BREP_ERR_CERT_FAIL, 402ULL);
  free(probe_d_plane);

  char *probe_d_line = replace_once(
    VALID_TET_AP214, "#32=LINE('',#20,#31);\n", "#32=LINE('',#20,#20);\n");
  assert_fails("Probe D3: LINE referencing non-VECTOR", probe_d_line, 1ULL,
               BREP_ERR_CERT_FAIL, 308ULL);
  free(probe_d_line);

  char *probe_d_absr = replace_once(
    VALID_TET_AP214,
    "#112=ADVANCED_BREP_SHAPE_REPRESENTATION('tet',(#17,#111),#13);\n",
    "#112=ADVANCED_BREP_SHAPE_REPRESENTATION('tet',(#17,#111),#110);\n");
  assert_fails("Probe D4: ABSR referencing non-CTX3D", probe_d_absr, 1ULL,
               BREP_ERR_CERT_FAIL, 615ULL);
  free(probe_d_absr);

  char *probe_d_sdr = replace_once(
    VALID_TET_AP214,
    "#113=SHAPE_DEFINITION_REPRESENTATION(#8,#112);\n",
    "#113=SHAPE_DEFINITION_REPRESENTATION(#110,#112);\n");
  assert_fails("Probe D5: SDR referencing non-PDS", probe_d_sdr, 1ULL,
               BREP_ERR_CERT_FAIL, 614ULL);
  free(probe_d_sdr);

  char *probe_d_apd = replace_once(
    VALID_TET_AP214,
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#1);\n",
    "#2=APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2010,#110);\n");
  assert_fails("Probe D6: APD referencing non-APPCTX", probe_d_apd, 1ULL,
               BREP_ERR_CERT_FAIL, 613ULL);
  free(probe_d_apd);

  /* Probe F: Exponent clamp bypass (0.000...[1,000,005 zeros]...1E+1000007 == 10.0 > pi/2) */
  {
    const size_t nzeros = 1000005;
    const char *pfx = "#60=CONICAL_SURFACE('c0',#17,5.0,0.";
    const char *sfx = "1E+1000007);\n";
    size_t rlen = strlen(pfx) + nzeros + strlen(sfx);
    char *cone_big_exp = (char *)malloc(rlen + 1);
    CHECK(cone_big_exp != NULL);
    memcpy(cone_big_exp, pfx, strlen(pfx));
    memset(cone_big_exp + strlen(pfx), '0', nzeros);
    memcpy(cone_big_exp + strlen(pfx) + nzeros, sfx, strlen(sfx) + 1);
    char *probe_f = replace_once(VALID_TET_AP214, "#60=PLANE('p0',#17);\n", cone_big_exp);
    free(cone_big_exp);
    assert_fails("Probe F: 1e6+ exponent clamp bypass", probe_f, 1ULL,
                 BREP_ERR_CERT_FAIL, 111ULL);
    free(probe_f);
  }

  /* FILE_SCHEMA suffix garbage & trailing tokens in strict mode */
  char *fs_suffix = replace_once(
    VALID_TET_AP214,
    "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }",
    "AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }GARBAGE");
  assert_fails("FILE_SCHEMA suffix garbage (strict)", fs_suffix, 1ULL, BREP_ERR_CERT_FAIL, 2ULL);
  free(fs_suffix);

  char *fs_trail = replace_once(
    VALID_TET_AP214,
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }'));\n",
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 3 1 1 }' GARBAGE));\n");
  assert_fails("FILE_SCHEMA trailing garbage", fs_trail, 1ULL, BREP_ERR_CERT_FAIL, 2ULL);
  free(fs_trail);

  printf("[PASS] all 36 negative tamper, bounds & R2 adversarial probes failed closed as expected\n");
}

/* ============================================================================
 * 3. Disk `.step` File & 53-Model Corpus Runner
 * ============================================================================ */

static int verify_disk_file(const char *path, u64 flags, bool verbose) {
  FILE *fp = fopen(path, "rb");
  if (!fp) {
    fprintf(stderr, "ERROR: cannot open %s\n", path);
    return -1;
  }
  CHECK(fseek(fp, 0, SEEK_END) == 0);
  long sz = ftell(fp);
  CHECK(sz >= 0);
  CHECK(fseek(fp, 0, SEEK_SET) == 0);
  u8 *buf = (u8 *)malloc((size_t)sz + 1);
  CHECK(buf != NULL);
  if (sz > 0) CHECK(fread(buf, 1, (size_t)sz, fp) == (size_t)sz);
  buf[sz] = 0;
  fclose(fp);

  u64 max_slots = 65536ULL;
  u64 rc = BREP_ERR_CAPACITY;
  u64 err = 0;
  while (rc == BREP_ERR_CAPACITY && max_slots <= 1048576ULL) {
    BrepStepVSlot *slots = (BrepStepVSlot *)calloc((size_t)max_slots, sizeof(BrepStepVSlot));
    CHECK(slots != NULL);
    BrepStepVerifyDesc d = { buf, (u64)sz, slots, max_slots, flags, 0ULL };
    rc = leanqbe_brep_step_verify_bytes(&d);
    err = d.err_code;
    free(slots);
    if (rc == BREP_ERR_CAPACITY) {
      u64 next = (err >= max_slots) ? (err + 1024ULL) : (max_slots * 2ULL);
      if (next > 1048576ULL) next = 1048576ULL;
      if (next <= max_slots) break;
      max_slots = next;
    }
  }
  free(buf);
  if (verbose || rc != BREP_OK) {
    printf("  [%s] %s (%ld B, flags=%" PRIu64 ", rc=%" PRIu64 ", err=%" PRIu64 ")\n",
           rc == BREP_OK ? "OK" : "FAIL", path, sz, flags, rc, err);
  }
  return rc == BREP_OK ? 0 : 1;
}

static int cmp_str_ptr(const void *a, const void *b) {
  const char *const *sa = (const char *const *)a;
  const char *const *sb = (const char *const *)b;
  return strcmp(*sa, *sb);
}

static void collect_step_files(const char *dir_path, char ***paths, size_t *n, size_t *cap) {
  CHECK(dir_path != NULL);
  DIR *dp = opendir(dir_path);
  CHECK(dp != NULL);
  struct dirent *ent;
  while ((ent = readdir(dp)) != NULL) {
    if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
    size_t dlen = strlen(dir_path);
    size_t len = strlen(ent->d_name);
    size_t plen = dlen + 1 + len + 1;
    char *full = (char *)malloc(plen);
    CHECK(full != NULL);
    memcpy(full, dir_path, dlen);
    full[dlen] = '/';
    memcpy(full + dlen + 1, ent->d_name, len + 1);
    struct stat st;
    if (stat(full, &st) == 0 && S_ISDIR(st.st_mode)) {
      collect_step_files(full, paths, n, cap);
      free(full);
      continue;
    }
    bool is_step = (len >= 5 && strcmp(ent->d_name + len - 5, ".step") == 0) ||
                   (len >= 4 && strcmp(ent->d_name + len - 4, ".stp") == 0);
    if (!is_step) {
      free(full);
      continue;
    }
    if (*n == *cap) {
      *cap = *cap ? *cap * 2 : 64;
      *paths = (char **)realloc(*paths, (*cap) * sizeof(char *));
      CHECK(*paths != NULL);
    }
    (*paths)[(*n)++] = full;
  }
  closedir(dp);
}

static void run_corpus_dir(const char *dir_path, u64 flags, bool strict_fail) {
  char **paths = NULL;
  size_t n = 0, cap = 0;
  collect_step_files(dir_path, &paths, &n, &cap);
  if (n > 1) qsort(paths, n, sizeof(char *), cmp_str_ptr);

  size_t pass = 0, fail = 0;
  for (size_t i = 0; i < n; i++) {
    int r = verify_disk_file(paths[i], flags, false);
    if (r == 0) pass++;
    else fail++;
    free(paths[i]);
  }
  free(paths);
  printf("[CORPUS] %s (flags=%" PRIu64 "): %zu/%zu PASSED (%zu failed)\n",
         dir_path, flags, pass, n, fail);
  if (strict_fail && fail > 0) exit(1);
}

int main(int argc, char **argv) {
  test_helpers_and_positive();
  test_negative_tampers();

  u64 cli_flags = 0ULL;
  bool strict_corpus = false;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--strict") == 0) {
      cli_flags = 1ULL;
    } else if (strcmp(argv[i], "--strict-fail") == 0) {
      strict_corpus = true;
    } else if (strcmp(argv[i], "--corpus-dir") == 0 && i + 1 < argc) {
      run_corpus_dir(argv[++i], cli_flags, strict_corpus);
    } else if (strcmp(argv[i], "--check-file") == 0 && i + 1 < argc) {
      int r = verify_disk_file(argv[++i], cli_flags, true);
      if (r != 0) return 1;
    }
  }
  printf("ALL VERIFIED STEP VALIDATOR TESTS COMPLETE\n");
  return 0;
}
