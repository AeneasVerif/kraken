/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Examples.BRep.Src.Header

/-!
# Stage V2 `NativeBRepVKernelAlg` LP64 ABI-Locked Header (`BRep/Src/VKernelAlgHeader.lean`)

Data-pure C0 header (`brep_vkalg_types.h`) defining all LP64 `_Static_assert`-locked structs
and constants shared by `BRep/Src/VKernelAlg.lean` and `BRep/runtime/brep_vkernel_alg_proto.h`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.VKernelAlg

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_vkalg_types.h" "
#ifndef LEANQBE_BREP_VKALG_TYPES_H
#define LEANQBE_BREP_VKALG_TYPES_H

#include \"brep_types.h\"

#define BREP_VKALG_MAX_COUNT      0x0FFFFFFFULL
#define BREP_VKALG_LIMB_MASK      0xFFFFFFFFULL
#define BREP_VKALG_LIMB_BASE      0x100000000ULL
#define BREP_VKALG_MAX_DEG        32ULL
#define BREP_VKALG_MAX_POLY1_LEN  33ULL
#define BREP_VKALG_MAX_BIV_DEG    12ULL
#define BREP_VKALG_MAX_BIV_LEN    13ULL
#define BREP_VKALG_MAX_SYLV_N     24ULL
#define BREP_VKALG_MAX_CYC_N      32ULL
#define BREP_VKALG_BALL_MANT_MAX  536870912ULL
#define BREP_VKALG_BALL_EXP_MAX   1000000LL

#define BREP_VKALG_SCR_NUMS_MIN   3584ULL
#define BREP_VKALG_SCR_POLYS_MIN  32ULL
#define BREP_VKALG_SCR_BIVS_MIN   8ULL
#define BREP_VKALG_SCR_RATS_MIN   16ULL

/* 32-byte LP64 ABI-locked arbitrary-precision base-2^32 signed integer descriptor. */
typedef struct {
  u64 off; /* offset 0:  first limb index in arena->limbs[] */
  u64 len; /* offset 8:  active limb count (0 iff value == 0) */
  u64 neg; /* offset 16: 0 (>= 0) or 1 (< 0; 0 when len == 0) */
  u64 pad; /* offset 24: reserved */
} BrepVkAlgNum;

_Static_assert(sizeof(BrepVkAlgNum) == 32, \"BrepVkAlgNum must be 32 bytes\");
_Static_assert(offsetof(BrepVkAlgNum, off) == 0, \"BrepVkAlgNum.off\");
_Static_assert(offsetof(BrepVkAlgNum, len) == 8, \"BrepVkAlgNum.len\");
_Static_assert(offsetof(BrepVkAlgNum, neg) == 16, \"BrepVkAlgNum.neg\");
_Static_assert(offsetof(BrepVkAlgNum, pad) == 24, \"BrepVkAlgNum.pad\");

/* 32-byte LP64 ABI-locked monotonic base-2^32 limb arena + 16 scratch BrepVkAlgNum slots. */
typedef struct {
  u64          *limbs; /* offset 0:  writable u64 limb buffer (each limb < 2^32) */
  u64           len;   /* offset 8:  monotonic committed limb high-water mark */
  u64           cap;   /* offset 16: total capacity in u64 words */
  BrepVkAlgNum *tmp;   /* offset 24: caller 16-slot BrepVkAlgNum scratch array */
} BrepVkAlgArena;

_Static_assert(sizeof(BrepVkAlgArena) == 32, \"BrepVkAlgArena must be 32 bytes\");
_Static_assert(offsetof(BrepVkAlgArena, limbs) == 0, \"BrepVkAlgArena.limbs\");
_Static_assert(offsetof(BrepVkAlgArena, len) == 8, \"BrepVkAlgArena.len\");
_Static_assert(offsetof(BrepVkAlgArena, cap) == 16, \"BrepVkAlgArena.cap\");
_Static_assert(offsetof(BrepVkAlgArena, tmp) == 24, \"BrepVkAlgArena.tmp\");

/* 32-byte LP64 ABI-locked certified dyadic interval [mid - rad, mid + rad] * 2^exp. */
typedef struct {
  i64 mid; /* offset 0:  signed integer mantissa */
  u64 rad; /* offset 8:  unsigned integer radius */
  i64 exp; /* offset 16: binary exponent */
  u64 pad; /* offset 24: reserved */
} BrepVkAlgBall;

_Static_assert(sizeof(BrepVkAlgBall) == 32, \"BrepVkAlgBall must be 32 bytes\");
_Static_assert(offsetof(BrepVkAlgBall, mid) == 0, \"BrepVkAlgBall.mid\");
_Static_assert(offsetof(BrepVkAlgBall, rad) == 8, \"BrepVkAlgBall.rad\");
_Static_assert(offsetof(BrepVkAlgBall, exp) == 16, \"BrepVkAlgBall.exp\");

/* 64-byte LP64 ABI-locked exact rational num / den (den > 0). */
typedef struct {
  BrepVkAlgNum num; /* offset 0  */
  BrepVkAlgNum den; /* offset 32 */
} BrepVkAlgRat;

_Static_assert(sizeof(BrepVkAlgRat) == 64, \"BrepVkAlgRat must be 64 bytes\");
_Static_assert(offsetof(BrepVkAlgRat, num) == 0, \"BrepVkAlgRat.num\");
_Static_assert(offsetof(BrepVkAlgRat, den) == 32, \"BrepVkAlgRat.den\");

/* 32-byte LP64 ABI-locked dense univariate integer polynomial in Z[x]. */
typedef struct {
  BrepVkAlgNum *c;   /* offset 0:  array of cap coefficients c[0..len-1] */
  u64           len; /* offset 8:  0 iff zero poly; else deg + 1 with c[len-1] != 0 */
  u64           cap; /* offset 16: capacity (>= len, <= 33) */
  u64           pad; /* offset 24: reserved */
} BrepVkAlgPoly1;

_Static_assert(sizeof(BrepVkAlgPoly1) == 32, \"BrepVkAlgPoly1 must be 32 bytes\");
_Static_assert(offsetof(BrepVkAlgPoly1, c) == 0, \"BrepVkAlgPoly1.c\");
_Static_assert(offsetof(BrepVkAlgPoly1, len) == 8, \"BrepVkAlgPoly1.len\");
_Static_assert(offsetof(BrepVkAlgPoly1, cap) == 16, \"BrepVkAlgPoly1.cap\");

/* 160-byte LP64 ABI-locked exact real algebraic number (squarefree poly + isolating bracket). */
typedef struct {
  BrepVkAlgPoly1 poly; /* offset 0,   32 B */
  BrepVkAlgRat   lo;   /* offset 32,  64 B */
  BrepVkAlgRat   hi;   /* offset 96,  64 B */
} BrepVkAlgReal;

_Static_assert(sizeof(BrepVkAlgReal) == 160, \"BrepVkAlgReal must be 160 bytes\");
_Static_assert(offsetof(BrepVkAlgReal, poly) == 0, \"BrepVkAlgReal.poly\");
_Static_assert(offsetof(BrepVkAlgReal, lo) == 32, \"BrepVkAlgReal.lo\");
_Static_assert(offsetof(BrepVkAlgReal, hi) == 96, \"BrepVkAlgReal.hi\");

/* 32-byte LP64 ABI-locked dense v-major bivariate poly F(u,v)=sum_j (sum_i c[j*su+i] u^i) v^j. */
typedef struct {
  BrepVkAlgNum *c;        /* offset 0:  flat v-major grid c[j * stride_u + i] */
  u64           len_u;    /* offset 8:  deg_u + 1 (0 iff zero, <= 13) */
  u64           len_v;    /* offset 16: deg_v + 1 (0 iff zero, <= 13) */
  u64           stride_u; /* offset 24: row stride (>= len_u, <= 13) */
} BrepVkAlgPoly2;

_Static_assert(sizeof(BrepVkAlgPoly2) == 32, \"BrepVkAlgPoly2 must be 32 bytes\");
_Static_assert(offsetof(BrepVkAlgPoly2, c) == 0, \"BrepVkAlgPoly2.c\");
_Static_assert(offsetof(BrepVkAlgPoly2, len_u) == 8, \"BrepVkAlgPoly2.len_u\");
_Static_assert(offsetof(BrepVkAlgPoly2, len_v) == 16, \"BrepVkAlgPoly2.len_v\");
_Static_assert(offsetof(BrepVkAlgPoly2, stride_u) == 24, \"BrepVkAlgPoly2.stride_u\");

/* 160-byte LP64 ABI-locked monotone algebraic curve segment F(u,v)=0 on [u0, u1]. */
typedef struct {
  BrepVkAlgPoly2 curve; /* offset 0,   32 B */
  BrepVkAlgRat   u0;    /* offset 32,  64 B */
  BrepVkAlgRat   u1;    /* offset 96,  64 B */
} BrepVkAlgCurveSeg;

_Static_assert(sizeof(BrepVkAlgCurveSeg) == 160, \"BrepVkAlgCurveSeg must be 160 bytes\");
_Static_assert(offsetof(BrepVkAlgCurveSeg, curve) == 0, \"BrepVkAlgCurveSeg.curve\");
_Static_assert(offsetof(BrepVkAlgCurveSeg, u0) == 32, \"BrepVkAlgCurveSeg.u0\");
_Static_assert(offsetof(BrepVkAlgCurveSeg, u1) == 96, \"BrepVkAlgCurveSeg.u1\");

/* 96-byte LP64 ABI-locked linear half-space A*u + B*v + C >= 0. */
typedef struct {
  BrepVkAlgNum a; /* offset 0  */
  BrepVkAlgNum b; /* offset 32 */
  BrepVkAlgNum c; /* offset 64 */
} BrepVkAlgLinHalf;

_Static_assert(sizeof(BrepVkAlgLinHalf) == 96, \"BrepVkAlgLinHalf must be 96 bytes\");
_Static_assert(offsetof(BrepVkAlgLinHalf, a) == 0, \"BrepVkAlgLinHalf.a\");
_Static_assert(offsetof(BrepVkAlgLinHalf, b) == 32, \"BrepVkAlgLinHalf.b\");
_Static_assert(offsetof(BrepVkAlgLinHalf, c) == 64, \"BrepVkAlgLinHalf.c\");

/* 128-byte LP64 ABI-locked rational interval [uL, uR]. */
typedef struct {
  BrepVkAlgRat u_lo; /* offset 0  */
  BrepVkAlgRat u_hi; /* offset 64 */
} BrepVkAlgRatRange;

_Static_assert(sizeof(BrepVkAlgRatRange) == 128, \"BrepVkAlgRatRange must be 128 bytes\");
_Static_assert(offsetof(BrepVkAlgRatRange, u_lo) == 0, \"BrepVkAlgRatRange.u_lo\");
_Static_assert(offsetof(BrepVkAlgRatRange, u_hi) == 64, \"BrepVkAlgRatRange.u_hi\");

/* 288-byte LP64 ABI-locked exact cyclotomic Q(cos 2pi/n) frame output. */
typedef struct {
  BrepVkAlgPoly1 psi_2cos; /* offset 0,   32 B: monic minpoly Psi_n(x) of 2*cos(2pi/n) */
  BrepVkAlgRat   cos_lo;   /* offset 32,  64 B: lower bound for cos(2pi/n) */
  BrepVkAlgRat   cos_hi;   /* offset 96,  64 B: upper bound for cos(2pi/n) */
  BrepVkAlgRat   sin_lo;   /* offset 160, 64 B: lower bound for sin(2pi/n) */
  BrepVkAlgRat   sin_hi;   /* offset 224, 64 B: upper bound for sin(2pi/n) */
} BrepVkAlgCycloFrame;

_Static_assert(sizeof(BrepVkAlgCycloFrame) == 288, \"BrepVkAlgCycloFrame must be 288 bytes\");
_Static_assert(offsetof(BrepVkAlgCycloFrame, psi_2cos) == 0, \"BrepVkAlgCycloFrame.psi_2cos\");
_Static_assert(offsetof(BrepVkAlgCycloFrame, cos_lo) == 32, \"BrepVkAlgCycloFrame.cos_lo\");
_Static_assert(offsetof(BrepVkAlgCycloFrame, sin_hi) == 224, \"BrepVkAlgCycloFrame.sin_hi\");

/* 64-byte LP64 ABI-locked caller-owned stratified scratch arena (ZERO malloc). */
typedef struct {
  BrepVkAlgNum   *poly_nums; /* offset 0:  >= 3584 BrepVkAlgNum slots */
  u64             poly_cap;  /* offset 8 */
  BrepVkAlgPoly1 *polys;     /* offset 16: >= 32 BrepVkAlgPoly1 slots */
  u64             polys_cap; /* offset 24 */
  BrepVkAlgPoly2 *bivs;      /* offset 32: >= 8 BrepVkAlgPoly2 slots */
  u64             bivs_cap;  /* offset 40 */
  BrepVkAlgRat   *rats;      /* offset 48: >= 16 BrepVkAlgRat slots */
  u64             rats_cap;  /* offset 56 */
} BrepVkAlgScratch;

_Static_assert(sizeof(BrepVkAlgScratch) == 64, \"BrepVkAlgScratch must be 64 bytes\");
_Static_assert(offsetof(BrepVkAlgScratch, poly_nums) == 0, \"BrepVkAlgScratch.poly_nums\");
_Static_assert(offsetof(BrepVkAlgScratch, polys) == 16, \"BrepVkAlgScratch.polys\");
_Static_assert(offsetof(BrepVkAlgScratch, bivs) == 32, \"BrepVkAlgScratch.bivs\");
_Static_assert(offsetof(BrepVkAlgScratch, rats) == 48, \"BrepVkAlgScratch.rats\");

#endif
"

end

end LeanQbe.T.Examples.BRep.Src.VKernelAlg
