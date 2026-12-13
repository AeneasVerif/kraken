/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Examples.BRep.Src.Header
public import LeanQbe.T.Examples.BRep.Src.CertCheckV2
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Examples.BRep.Src.HeaderElab
meta import LeanQbe.T.Examples.BRep.Src.Header
meta import LeanQbe.T.Examples.BRep.Src.CertCheckV2
meta import LeanQbe.T.Examples.BRep.Src.HeaderElab

/-!
# Stage 3 Deterministic Algebraic Topological Naming (`BRep/Src/TopoName.lean`)

100% pure-GPR (dual-arch `Amd64` + `Arm64` `byteSem` ready!), zero `malloc`, zero `BiPool`,
zero recursion, `<= 4` GPR args/fn Extended C0 Stage-3 TNP-immunity kernel:
* `brep_toponame_cmp`: total lexicographic comparator on 32-byte `BrepTopoName` provenance keys
  (deliberately ignoring transient `entity_idx`).
* `brep_toponame_map_check_sorted`: O(n) strict-sortedness & global-uniqueness certifier for
  FreeCAD / SolveSpace / Dune 3D `ElementMap` tables.
* `brep_toponame_bsearch`: overflow-free O(log n) binary search on strictly sorted `ElementMap`s
  (proves TNP stability across arbitrary upstream index renumbering).
* `brep_toponame_check_lineage`: verifies exact parent-to-child algebraic provenance,
  orientation-flip parity, and sequential output coverage across `BrepFaceMapEntry` survival maps.
  Note on table ordering: `names_{a,b,c}` in `BrepTopoLineageView` are **shell-indexed** per-face
  tables (`names_c[out_f].entity_idx == out_f`), from which the `TopoKey`-sorted `ElementMap`
  (certified by `brep_toponame_map_check_sorted` + queried by `brep_toponame_bsearch`) is
  constructed by sorting on `TopoKey` (which simultaneously enforces strict `cell_rank` uniqueness
  across split sub-faces!).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Src.TopoName

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.BRep.Src

@[expose] public section

c0_header! "brep_toponame_types.h" "
#ifndef LEANQBE_BREP_TOPONAME_TYPES_H
#define LEANQBE_BREP_TOPONAME_TYPES_H

#include \"brep_cert_v2_types.h\"

/* 32-byte deterministic algebraic topological name (LP64 ABI locked, stride 32). */
typedef struct {
  u32 creator_feature; /* offset 0  */
  u32 tool_feature;    /* offset 4  */
  u32 surf_kind;       /* offset 8  */
  u32 origin_face;     /* offset 12 */
  u32 cell_rank;       /* offset 16 */
  u32 orient_bit;      /* offset 20 */
  u32 entity_kind;     /* offset 24: 0=FACE, 1=EDGE, 2=VERTEX */
  u32 entity_idx;      /* offset 28: transient shell index (ignored by key cmp) */
} BrepTopoName;

_Static_assert(sizeof(BrepTopoName) == 32, \"BrepTopoName must be 32 bytes\");
_Static_assert(offsetof(BrepTopoName, tool_feature) == 4, \"BrepTopoName.tool_feature\");
_Static_assert(offsetof(BrepTopoName, surf_kind) == 8, \"BrepTopoName.surf_kind\");
_Static_assert(offsetof(BrepTopoName, origin_face) == 12, \"BrepTopoName.origin_face\");
_Static_assert(offsetof(BrepTopoName, cell_rank) == 16, \"BrepTopoName.cell_rank\");
_Static_assert(offsetof(BrepTopoName, orient_bit) == 20, \"BrepTopoName.orient_bit\");
_Static_assert(offsetof(BrepTopoName, entity_kind) == 24, \"BrepTopoName.entity_kind\");
_Static_assert(offsetof(BrepTopoName, entity_idx) == 28, \"BrepTopoName.entity_idx\");

/* 48-byte view over shell-indexed parent & output per-face tables (`names_c[out_f].entity_idx
 * == out_f`). The TopoKey-sorted ElementMap (certified by brep_toponame_map_check_sorted and
 * queried by brep_toponame_bsearch) is constructed by sorting this table on TopoKey (enforcing
 * strict cell_rank uniqueness across split sub-faces). Keeps args <= 4 GPRs. */
typedef struct {
  const BrepTopoName *names_a; /* offset 0  */
  const BrepTopoName *names_b; /* offset 8  */
  const BrepTopoName *names_c; /* offset 16 */
  u64                 n_a;     /* offset 24 */
  u64                 n_b;     /* offset 32 */
  u64                 n_c;     /* offset 40 */
} BrepTopoLineageView;

_Static_assert(sizeof(BrepTopoLineageView) == 48, \"BrepTopoLineageView must be 48 bytes\");

#endif
"

brep_c0! brepTopoName "
#include \"brep_toponame_types.h\"

/* 1. Lexicographic 3-way provenance key comparator (0 = <, 1 = ==, 2 = >). */
u64 brep_toponame_cmp(const BrepTopoName *a, const BrepTopoName *b) {
  u64 va = (u64)a->entity_kind;
  u64 vb = (u64)b->entity_kind;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->creator_feature; vb = (u64)b->creator_feature;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->tool_feature; vb = (u64)b->tool_feature;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->surf_kind; vb = (u64)b->surf_kind;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->origin_face; vb = (u64)b->origin_face;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->cell_rank; vb = (u64)b->cell_rank;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  va = (u64)a->orient_bit; vb = (u64)b->orient_bit;
  if (va < vb) return 0ULL;
  if (va > vb) return 2ULL;
  return 1ULL;
}

/* 2. Verify strict sortedness (and hence zero TNP key collisions) of an ElementMap array. */
u64 brep_toponame_map_check_sorted(const BrepTopoName *entries, u64 n) {
  if (n <= 1ULL) return BREP_OK;
  u64 i = 0ULL;
  while (i + 1ULL < n) {
    u64 c = brep_toponame_cmp(&entries[i], &entries[i + 1ULL]);
    if (c != 0ULL) return BREP_ERR_CERT_FAIL;
    i = i + 1ULL;
  }
  return BREP_OK;
}

/* 3. Overflow-free O(log n) binary search by algebraic TopoKey; returns idx < n or n. */
u64 brep_toponame_bsearch(const BrepTopoName *entries, u64 n, const BrepTopoName *key) {
  u64 lo = 0ULL;
  u64 hi = n;
  while (lo < hi) {
    u64 mid = lo + ((hi - lo) >> 1ULL);
    u64 c = brep_toponame_cmp(&entries[mid], key);
    if (c == 1ULL) return mid;
    if (c == 0ULL) {
      lo = mid + 1ULL;
    } else {
      hi = mid;
    }
  }
  return n;
}

/* 4. Certify exact parent-to-child algebraic lineage & full sequential output coverage across a
 *    Boolean face survival map over shell-indexed per-face tables names_{a,b,c}. */
u64 brep_toponame_check_lineage(const BrepTopoLineageView *view,
                                const BrepFaceMapEntry *fmap, u64 n_fmap,
                                u64 feat_id) {
  if (n_fmap == 0ULL || feat_id >= 0x100000000ULL) return BREP_ERR_CERT_FAIL;
  const BrepTopoName *na = view->names_a;
  const BrepTopoName *nb = view->names_b;
  const BrepTopoName *nc = view->names_c;
  u64 n_a = view->n_a;
  u64 n_b = view->n_b;
  u64 n_c = view->n_c;
  u64 out_cnt = 0ULL;
  u64 i = 0ULL;
  while (i < n_fmap) {
    u64 kept = (u64)fmap[i].kept;
    u64 sh = (u64)fmap[i].origin_shell;
    if (kept > 1ULL || sh > 1ULL) return BREP_ERR_CERT_FAIL;
    if (kept == 1ULL) {
      u64 orig = (u64)fmap[i].origin_face;
      u64 out_f = (u64)fmap[i].out_face;
      u64 flip = (u64)fmap[i].flip_orient;
      const BrepTopoName *par = na;
      const BrepTopoName *ch = nc;
      u64 p_ori = 0ULL;
      u64 exp_ori = 0ULL;
      u64 ch_tool = 0ULL;
      u64 ch_kind = 0ULL;
      if (flip > 1ULL || out_f != out_cnt || out_f >= n_c) return BREP_ERR_CERT_FAIL;
      if (sh == 0ULL) {
        if (orig >= n_a) return BREP_ERR_CERT_FAIL;
        par = &na[orig];
      } else {
        if (orig >= n_b) return BREP_ERR_CERT_FAIL;
        par = &nb[orig];
      }
      ch = &nc[out_f];
      p_ori = (u64)par->orient_bit;
      if (p_ori > 1ULL) return BREP_ERR_CERT_FAIL;
      exp_ori = p_ori ^ flip;
      ch_kind = (u64)ch->entity_kind;
      if (ch_kind != 0ULL || ch_kind != (u64)par->entity_kind) return BREP_ERR_CERT_FAIL;
      if ((u64)ch->creator_feature != (u64)par->creator_feature) return BREP_ERR_CERT_FAIL;
      ch_tool = (u64)ch->tool_feature;
      if (ch_tool != (u64)par->tool_feature && ch_tool != feat_id) return BREP_ERR_CERT_FAIL;
      if ((u64)ch->surf_kind != (u64)par->surf_kind) return BREP_ERR_CERT_FAIL;
      if ((u64)ch->origin_face != (u64)par->origin_face) return BREP_ERR_CERT_FAIL;
      if ((u64)ch->orient_bit != exp_ori) return BREP_ERR_CERT_FAIL;
      if ((u64)ch->entity_idx != out_f) return BREP_ERR_CERT_FAIL;
      u32 ch_rank = ch->cell_rank;
      u64 j = 0ULL;
      while (j < i) {
        if (fmap[j].kept == 1u && (u64)fmap[j].origin_shell == sh &&
            (u64)fmap[j].origin_face == orig) {
          u64 j_out = (u64)fmap[j].out_face;
          if (nc[j_out].cell_rank == ch_rank) return BREP_ERR_CERT_FAIL;
        }
        j = j + 1ULL;
      }
      out_cnt = out_cnt + 1ULL;
    }
    i = i + 1ULL;
  }
  if (out_cnt != n_c) return BREP_ERR_CERT_FAIL;
  return BREP_OK;
}
"

def brepTopoNameMod : Module :=
  { fns := brepTopoName_fns, externs := [], exits := [] }

end

end LeanQbe.T.Examples.BRep.Src.TopoName
