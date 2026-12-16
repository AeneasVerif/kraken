/*
 * SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 LeanQbe Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * Arbitrary-nvars (<= BREP_DM_MAX_VARS = 256) Sparse Polynomial System,
 * Dulmage-Mendelsohn Block-Triangular SCC Decomposition Solver, and
 * Independent Posterior Sparse RUR Certificate Verifier (routed live through
 * kernel-verified x86-64 `leanqbe_brep_rur_check_root` when linked).
 */
#ifndef LEANQBE_BREP_QUERY_DM_OWEN_H
#define LEANQBE_BREP_QUERY_DM_OWEN_H

#include <stddef.h>
#include <stdint.h>

#include "flint_solve.h"

#ifdef __cplusplus
extern "C" {
#endif

#define BREP_DM_MAX_VARS 256u

typedef struct {
  uint32_t var;
  uint32_t exp;
} BrepSparseVarPow;

typedef struct {
  int64_t                 num;
  int64_t                 den;      /* 0 treated as 1 */
  const char             *num_str;  /* optional exact decimal override */
  const char             *den_str;  /* optional exact decimal override */
  const BrepSparseVarPow *exps;
  size_t                  n_exps;
} BrepSparseTerm;

typedef struct {
  const BrepSparseTerm *terms;
  size_t                n_terms;
} BrepSparsePoly;

typedef struct {
  BrepSparsePoly poly;
  FlintIneqKind  kind;
} BrepSparseIneq;

typedef struct {
  uint32_t              nvars;    /* 1 .. BREP_DM_MAX_VARS */
  const BrepSparsePoly *eqs;
  size_t                n_eqs;
  const BrepSparseIneq *ineqs;
  size_t                n_ineqs;
  size_t                max_deg;  /* 0 => default FLINT_SOLVE_MAX_DEG (16) */
} BrepSparsePolySystem;

typedef struct {
  size_t n_linear_elim;     /* variables eliminated by exact rational linear substitution */
  size_t n_scc_blocks;      /* nonlinear Dulmage-Mendelsohn SCC solve blocks */
  size_t max_block_vars;    /* largest nonlinear SCC block variable count */
  size_t max_block_eqs;     /* largest nonlinear SCC block equation count */
  size_t n_nf_joins;        /* flint_nf_join_primitive calls executed across blocks */
} BrepDmStats;

/* Solve a 0-D sparse semi-algebraic system (nvars <= 256) using Dulmage-Mendelsohn
 * decomposition (linear elimination + Kuhn bipartite matching + Kosaraju SCC +
 * staged block solving / flint_nf_join_primitive + back-substitution).
 * Fails closed with FLINT_SOLVE_POS_DIM on underconstrained/positive-dimensional systems
 * and FLINT_SOLVE_ERR_CAP if any irreducible nonlinear SCC exceeds FLINT_SOLVE_MAX_VARS. */
int brep_dm_solve_system(const BrepSparsePolySystem *sys,
                         FlintSolveResult *out,
                         BrepDmStats *stats_out);

/* Independent proof-carrying RUR certificate verifier for arbitrary-nvars sparse systems
 * (executes kernel-verified x86-64 `leanqbe_brep_rur_check_root` when linked). */
int brep_dm_check_rur_cert_sparse(const BrepSparsePolySystem *sys,
                                  const FlintSolveRoot *root);

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_QUERY_DM_OWEN_H */
