/*
 * Shared pure-C0 runtime header for `LeanQbe/T/LeanLCNF/` (`c0/lcnf_c0_rt.h`).
 *
 * Unifies the canonical `LcnfC0Stats` (`64` B), `LcnfC0Hdr` (`136` B), `LcnfC0Rt` (`33,672` B),
 * `LcnfC0BigNumRt` (`33,688` B nested base + R1 scratch), and `LcnfC0FullRt` (`33,688` B flat
 * dynamic-IO / SH-3 slab) definitions shared across `c0/*.c` and `LcnfC0{Rt,BigNum,Ffi}.lean`.
 *
 * Compatible with both Lean's C0 frontend (`c0_header!` / `elabC0Module`) and standalone host
 * C99 compilation (`gcc`/`clang -std=c99 -c`).
 */

#ifndef LCNF_C0_RT_H
#define LCNF_C0_RT_H

#include "../../Frontend/C0/c0.h"

typedef struct {
  u64 allocs;
  u64 frees;
  u64 live;
  u64 peak_live;
  u64 persistent;
  u64 reused;
  u64 cold_decs;
  u64 bytes;
} LcnfC0Stats;

typedef struct {
  u64 large_free;
  u64 ba_empty;
  u64 cur;
  u64 end;
  u64 work;
  u64 work_cap;
  u64 chunks;
  u64 nchunks;
  u64 chunks_cap;
  LcnfC0Stats st;
} LcnfC0Hdr;

typedef struct {
  u64 extra_args[32];
  u64 globals[4096];
  u64 free_list[64];
  LcnfC0Hdr s;
} LcnfC0Rt;

#ifndef LCNF_C0_BASE_ONLY

typedef struct {
  LcnfC0Rt base;
  u64 scratch;
  u64 scratch_cap;
} LcnfC0BigNumRt;

typedef struct {
  u64 extra_args[32];
  u64 globals[4096];
  u64 free_list[64];
  LcnfC0Hdr s;
  u64 scratch;
  u64 scratch_cap;
} LcnfC0FullRt;

#endif /* LCNF_C0_BASE_ONLY */

#endif /* LCNF_C0_RT_H */
