/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * LP64 ABI-locked C11/C++ extern declarations for the 21 exported kernel-verified
 * SysV x86-64 STEP v2 producer & validator symbols emitted by
 * `scripts/EmitStepVerifyAsm.lean` and `scripts/EmitBRepAsm.lean --target step_export`
 * (`<= std3`, `0 sorry`, `0` relocations):
 *
 *   A. `NativeBRepStepExport` v2 (13 exported symbols, 12,992 B x64):
 *        1.  leanqbe_brep_step_validate_verts_edges
 *        2.  leanqbe_brep_step_validate_topo
 *        3.  leanqbe_brep_step_validate_loops
 *        4.  leanqbe_brep_step_emit_header
 *        5.  leanqbe_brep_step_emit_header_ap242
 *        6.  leanqbe_brep_step_emit_footer
 *        7.  leanqbe_brep_step_emit_verts
 *        8.  leanqbe_brep_step_emit_edges
 *        9.  leanqbe_brep_step_emit_hes
 *       10.  leanqbe_brep_step_emit_loops
 *       11.  leanqbe_brep_step_emit_faces
 *       12.  leanqbe_brep_step_emit_shells
 *       13.  leanqbe_brep_step_export_canonical
 *
 *   B. `NativeBRepStepVerify` (8 exported symbols, 20,230 B x64):
 *        1.  leanqbe_brep_stepv_cmp_lex
 *        2.  leanqbe_brep_stepv_scan_complex
 *        3.  leanqbe_brep_stepv_check_header
 *        4.  leanqbe_brep_stepv_pass1_index
 *        5.  leanqbe_brep_stepv_check_all_refs
 *        6.  leanqbe_brep_stepv_check_shell
 *        7.  leanqbe_brep_stepv_check_roots
 *        8.  leanqbe_brep_step_verify_bytes
 *
 * Linkage policy (mirrors `brep_bsp3d_proto.h`):
 *   - `-DBREP_LINK_VERIFIED_X64_STEP_V2`: strong externs for all 21 symbols
 *     (hard-requires `verified_brep_step_export_x64.o` + `verified_brep_step_verify_x64.o`).
 *   - `-DBREP_LINK_VERIFIED_STEP_X64`: strong externs for the 13 `NativeBRepStepExport` v2 symbols.
 *   - `-DBREP_LINK_VERIFIED_STEP_VERIFY_X64`: strong externs for the 8 `NativeBRepStepVerify` symbols.
 *   - `-DBREP_LINK_VERIFIED_X64` (GCC/Clang): weak externs so linking the STEP v2 `.o` images
 *     automatically dispatches live on x86-64 silicon while external callers that haven't linked
 *     them still compile cleanly and fall back gracefully without NULL-pointer crashes.
 */
#ifndef LEANQBE_BREP_STEP_V2_PROTO_H
#define LEANQBE_BREP_STEP_V2_PROTO_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(__cplusplus)
#define BREP_STEP_V2_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define BREP_STEP_V2_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif

/* ============================================================================
 * 1. Exact ABI Constants & Structs for `NativeBRepStepExport` v2
 *    (Matches `LeanQbe/T/Examples/BRep/Src/StepExport.lean` byte-for-byte!)
 * ============================================================================ */
#define BREP_STEP_OVF            0xFFFFFFFFFFFFFFFFULL
#define BREP_STEP_MAX_COUNT      0x0FFFFFFFULL
#define BREP_STEP_MAX_CAP        0x0FFFFFFFFFFFFFFFULL

#define BREP_STEP_SURF_PLANE     1u
#define BREP_STEP_SURF_CYLINDER  2u
#define BREP_STEP_SURF_SPHERE    3u
#define BREP_STEP_SURF_CONE      4u
#define BREP_STEP_SURF_TORUS     5u

#define BREP_STEP_FLAG_AP214     0ULL
#define BREP_STEP_FLAG_AP242     1ULL

typedef struct {
    uint64_t geom_vert_id; /* offset 0:  canonical GeomVert index (must equal array index i) */
    int64_t  x_um;         /* offset 8:  exact fixed-point X coordinate (x_um / 10^6) */
    int64_t  y_um;         /* offset 16: exact fixed-point Y coordinate (y_um / 10^6) */
    int64_t  z_um;         /* offset 24: exact fixed-point Z coordinate (z_um / 10^6) */
} BrepStepVert;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepVert) == 32, "BrepStepVert must be 32 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVert, geom_vert_id) == 0, "BrepStepVert.geom_vert_id");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVert, x_um) == 8, "BrepStepVert.x_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVert, y_um) == 16, "BrepStepVert.y_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVert, z_um) == 24, "BrepStepVert.z_um");

typedef struct {
    uint64_t geom_edge_id; /* offset 0:  canonical GeomEdge index (must equal array index e) */
    uint32_t v_start;      /* offset 8:  canonical start GeomVert index (< n_verts) */
    uint32_t v_end;        /* offset 12: canonical end GeomVert index (< n_verts, != v_start) */
    int64_t  dir_x_um;     /* offset 16: direction X (10^-6) */
    int64_t  dir_y_um;     /* offset 24: direction Y (10^-6) */
    int64_t  dir_z_um;     /* offset 32: direction Z (10^-6) */
    uint64_t len_um;       /* offset 40: positive edge length (10^-6, > 0) */
    uint32_t curve_kind;   /* offset 48: 1 = LINE */
    uint32_t flags;        /* offset 52: reserved */
    uint64_t pad;          /* offset 56 */
} BrepStepEdge;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepEdge) == 64, "BrepStepEdge must be 64 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepEdge, v_start) == 8, "BrepStepEdge.v_start");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepEdge, v_end) == 12, "BrepStepEdge.v_end");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepEdge, dir_x_um) == 16, "BrepStepEdge.dir_x_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepEdge, len_um) == 40, "BrepStepEdge.len_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepEdge, curve_kind) == 48, "BrepStepEdge.curve_kind");

typedef struct {
    uint32_t geom_edge_id; /* offset 0:  canonical GeomEdge index (< n_edges) */
    uint32_t sense;        /* offset 4:  1 = .T. (forward), 0 = .F. (reversed) */
    uint32_t loop_id;      /* offset 8:  parent loop index (< n_loops) */
    uint32_t pad;          /* offset 12 */
} BrepStepHe;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepHe) == 16, "BrepStepHe must be 16 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepHe, sense) == 4, "BrepStepHe.sense");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepHe, loop_id) == 8, "BrepStepHe.loop_id");

typedef struct {
    uint32_t he_start; /* offset 0:  start index into hes[] */
    uint32_t he_cnt;   /* offset 4:  half-edge count (>= 2, he_start + he_cnt <= n_hes) */
    uint32_t is_outer; /* offset 8:  1 = FACE_OUTER_BOUND, 0 = FACE_BOUND */
    uint32_t face_id;  /* offset 12: parent face index (< n_faces) */
} BrepStepLoop;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepLoop) == 16, "BrepStepLoop must be 16 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepLoop, he_cnt) == 4, "BrepStepLoop.he_cnt");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepLoop, is_outer) == 8, "BrepStepLoop.is_outer");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepLoop, face_id) == 12, "BrepStepLoop.face_id");

typedef struct {
    uint32_t face_id;    /* offset 0:   canonical face index (must equal array index f) */
    uint32_t sheet_id;   /* offset 4:   parent shell/sheet index (< n_sheets) */
    uint32_t surf_kind;  /* offset 8:   1=PLANE, 2=CYL, 3=SPH, 4=CONE, 5=TORUS, else SURFACE */
    uint32_t orient;     /* offset 12:  1 = .T., 0 = .F. */
    uint32_t loop_start; /* offset 16:  start index into loops[] */
    uint32_t loop_cnt;   /* offset 20:  loop count (>= 1, loop_start + loop_cnt <= n_loops) */
    int64_t  orig_x_um;  /* offset 24:  surface origin X (10^-6) */
    int64_t  orig_y_um;  /* offset 32:  surface origin Y (10^-6) */
    int64_t  orig_z_um;  /* offset 40:  surface origin Z (10^-6) */
    int64_t  ax_x_um;    /* offset 48:  surface Z-axis X (10^-6) */
    int64_t  ax_y_um;    /* offset 56:  surface Z-axis Y (10^-6) */
    int64_t  ax_z_um;    /* offset 64:  surface Z-axis Z (10^-6) */
    int64_t  ref_x_um;   /* offset 72:  surface X-ref X (10^-6) */
    int64_t  ref_y_um;   /* offset 80:  surface X-ref Y (10^-6) */
    int64_t  ref_z_um;   /* offset 88:  surface X-ref Z (10^-6) */
    uint64_t r_major_um; /* offset 96:  major/base radius (cyl/sph/cone/torus, 10^-6) */
    uint64_t r_minor_um; /* offset 104: minor radius (torus) or semi_angle rad (cone, 10^-6) */
    uint64_t pad0;       /* offset 112 */
    uint64_t pad1;       /* offset 120 */
} BrepStepFace;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepFace) == 128, "BrepStepFace must be 128 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepFace, orig_x_um) == 24, "BrepStepFace.orig_x_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepFace, ax_x_um) == 48, "BrepStepFace.ax_x_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepFace, ref_x_um) == 72, "BrepStepFace.ref_x_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepFace, r_major_um) == 96, "BrepStepFace.r_major_um");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepFace, r_minor_um) == 104, "BrepStepFace.r_minor_um");

typedef struct {
    const BrepStepVert *verts;    /* offset 0  */
    uint64_t            n_verts;  /* offset 8  */
    const BrepStepEdge *edges;    /* offset 16 */
    uint64_t            n_edges;  /* offset 24 */
    const BrepStepHe   *hes;      /* offset 32 */
    uint64_t            n_hes;    /* offset 40 */
    const BrepStepLoop *loops;    /* offset 48 */
    uint64_t            n_loops;  /* offset 56 */
    const BrepStepFace *faces;    /* offset 64 */
    uint64_t            n_faces;  /* offset 72 */
    uint64_t            n_sheets; /* offset 80 */
    uint64_t            flags;    /* offset 88: bit 0 = 0: AP214 Ed.3, 1: AP242 */
} BrepStepDesc;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepDesc) == 96, "BrepStepDesc must be 96 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepDesc, edges) == 16, "BrepStepDesc.edges");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepDesc, hes) == 32, "BrepStepDesc.hes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepDesc, loops) == 48, "BrepStepDesc.loops");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepDesc, faces) == 64, "BrepStepDesc.faces");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepDesc, n_sheets) == 80, "BrepStepDesc.n_sheets");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepDesc, flags) == 88, "BrepStepDesc.flags");

/* ============================================================================
 * 2. Exact ABI Constants & Structs for `NativeBRepStepVerify`
 *    (Matches `LeanQbe/T/Examples/BRep/Src/StepVerify.lean` byte-for-byte!)
 * ============================================================================ */
#define BREP_STEPV_ERR           0xFFFFFFFFFFFFFFFFULL
#define BREP_STEPV_MAX_LEN       0x04000000ULL
#define BREP_STEPV_MAX_SLOTS     0x00100000ULL

#define BREP_STEPV_FLAG_COMPAT   0ULL
#define BREP_STEPV_FLAG_STRICT   1ULL

typedef struct {
    uint32_t kind;    /* offset 0:  STEPK_* (0 = absent) */
    uint32_t body_st; /* offset 4:  start offset in buf of entity record body */
    uint32_t body_en; /* offset 8:  offset in buf of ';' terminator */
    uint32_t a0;      /* offset 12: primary target #id / dim */
    uint32_t a1;      /* offset 16: secondary target #id / boolean orient (0/1) */
    uint32_t a2;      /* offset 20: tertiary #id / '(' offset of ref-list */
    uint32_t aux0;    /* offset 24: packed shell edge-use counts ((cnt_T << 16) | cnt_F) */
    uint32_t aux1;    /* offset 28: last owning shell/loop #id tag */
} BrepStepVSlot;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepVSlot) == 32, "BrepStepVSlot must be 32 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVSlot, a0) == 12, "BrepStepVSlot.a0");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVSlot, aux0) == 24, "BrepStepVSlot.aux0");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVSlot, aux1) == 28, "BrepStepVSlot.aux1");

typedef struct {
    const uint8_t *buf;       /* offset 0:  raw .step bytes on disk / in memory */
    uint64_t       len;       /* offset 8:  byte length */
    BrepStepVSlot *slots;     /* offset 16: caller-supplied scratch array [max_slots] */
    uint64_t       max_slots; /* offset 24: slot table capacity (> max #id) */
    uint64_t       flags;     /* offset 32: bit 0 = strict AP214 Ed.3/AP242 + Part21:2002 REAL */
    uint64_t       err_code;  /* offset 40: diagnostic error code (0 on BREP_OK) */
} BrepStepVerifyDesc;

BREP_STEP_V2_STATIC_ASSERT(sizeof(BrepStepVerifyDesc) == 48, "BrepStepVerifyDesc must be 48 bytes");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVerifyDesc, slots) == 16, "BrepStepVerifyDesc.slots");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVerifyDesc, flags) == 32, "BrepStepVerifyDesc.flags");
BREP_STEP_V2_STATIC_ASSERT(offsetof(BrepStepVerifyDesc, err_code) == 40, "BrepStepVerifyDesc.err_code");

/* ============================================================================
 * 3. Strong/Weak Kernel-Verified x86-64 Symbol Prototypes (13 + 8 = 21 symbols)
 * ============================================================================ */

#if defined(BREP_LINK_VERIFIED_X64_STEP_V2) || defined(BREP_LINK_VERIFIED_STEP_X64)
#define BREP_STEP_EXPORT_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_STEP_EXPORT_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_LINK_VERIFIED_X64_STEP_V2) || defined(BREP_LINK_VERIFIED_STEP_VERIFY_X64)
#define BREP_STEP_VERIFY_LINK_ATTR
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
#define BREP_STEP_VERIFY_LINK_ATTR __attribute__((weak))
#endif

#if defined(BREP_STEP_EXPORT_LINK_ATTR)
extern uint64_t leanqbe_brep_step_validate_verts_edges(
    const BrepStepDesc *desc) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_validate_topo(
    const BrepStepDesc *desc) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_validate_loops(
    const BrepStepDesc *desc) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_header(
    uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_header_ap242(
    uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_footer(
    uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_verts(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_edges(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_hes(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_loops(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_faces(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_emit_shells(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap, uint64_t pos) BREP_STEP_EXPORT_LINK_ATTR;
extern uint64_t leanqbe_brep_step_export_canonical(
    const BrepStepDesc *desc, uint8_t *buf, uint64_t cap,
    uint64_t *out_len) BREP_STEP_EXPORT_LINK_ATTR;
#endif

#if defined(BREP_STEP_VERIFY_LINK_ATTR)
extern uint64_t leanqbe_brep_stepv_cmp_lex(
    const uint8_t *buf, uint64_t s1, uint64_t l1,
    uint64_t s2, uint64_t l2) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv_scan_complex(
    const uint8_t *buf, uint64_t len, uint64_t pos,
    uint64_t flags) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv_check_header(
    const uint8_t *buf, uint64_t len, uint64_t flags) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv_pass1_index(
    BrepStepVerifyDesc *desc, uint64_t pos) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv_check_all_refs(
    BrepStepVerifyDesc *desc) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv_check_shell(
    BrepStepVerifyDesc *desc, uint64_t cs_id) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_stepv_check_roots(
    BrepStepVerifyDesc *desc) BREP_STEP_VERIFY_LINK_ATTR;
extern uint64_t leanqbe_brep_step_verify_bytes(
    BrepStepVerifyDesc *desc) BREP_STEP_VERIFY_LINK_ATTR;
#endif

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_STEP_V2_PROTO_H */
