/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Frontend.C0.Elab

/-!
# Sundance Checker Shared C0 Header (`Sundance/Check/Header.lean`)

Registers `c0_header! "sundance_check_internal.h"` defining:
- Exact 128-byte (`16 × u64`) `SundanceCheckState` matching `Spec/Check/Base.lean`
  (`_Static_assert` on `sizeof == 128` and all 16 field offsets `0..120`).
- Exact `CPC1`/`CPCP` wire magics, section alignment, `SortKind`, `ArityCode`, `NodeOp`,
  and `StepOp` constants matching `Cpc.Wire.{Format,Opcodes}` and `Sundance.Ref.Wire`.
- **Magic-byte disambiguation rule:** Both 64-bit `BvPoly` and 32-bit `Bitblast` share
  magic `0x31505642` (`"BVP1"`). Every dispatcher routes STRICTLY by `StepHeader.opc`
  (`SC_STEP_SUB_BVP = 0x0085` vs `SC_STEP_SUB_ART = 0x0088`), NEVER by magic sniffing!

Strictly data-pure (`0` public `*Proof*`/`*Spec*`/`*Lemmas*`/`Amd64`/`Arm64`/`Kraken` imports;
private `import LeanQbe.T.Frontend.C0.Elab` per M3).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Check

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

c0_header! "sundance_check_internal.h" "
#define SC_PROB_MAGIC     0x31435043ULL
#define SC_CERT_MAGIC     0x50435043ULL
#define SC_WIRE_VERSION   1ULL
#define SC_NONE_ID        0xFFFFFFFFULL
#define SC_HDR_BYTES      64ULL
#define SC_STATE_BYTES    128ULL
#define SC_MAX_COUNT      0x04000000ULL

#define SC_CC01_MAGIC     0x31304343ULL
#define SC_LFK1_MAGIC     0x314B464CULL
#define SC_ORD1_MAGIC     0x3144524FULL
#define SC_BVP1_MAGIC     0x31505642ULL

#define SC_SORT_BOOL      0ULL
#define SC_SORT_INT       1ULL
#define SC_SORT_REAL      2ULL
#define SC_SORT_BV        3ULL
#define SC_SORT_ARRAY     4ULL
#define SC_SORT_USORT     5ULL
#define SC_SORT_SEQ       6ULL
#define SC_SORT_CHAR      7ULL
#define SC_SORT_REGLAN    8ULL
#define SC_SORT_DT        9ULL

#define SC_SYM_FUN        0ULL
#define SC_SYM_VAR        1ULL
#define SC_SYM_CTOR       2ULL
#define SC_SYM_SEL        3ULL

#define SC_AR_INLINE0     0ULL
#define SC_AR_INLINE1     1ULL
#define SC_AR_INLINE2     2ULL
#define SC_AR_POOLED      3ULL
#define SC_AR_LITERAL     4ULL
#define SC_AR_SYMREF      5ULL
#define SC_AR_SYMAPP      6ULL

#define SC_OP_SYMREF      0x0000ULL
#define SC_OP_SYMAPP      0x0001ULL
#define SC_OP_BOOL_TRUE   0x0002ULL
#define SC_OP_BOOL_FALSE  0x0003ULL
#define SC_OP_INT_POS     0x0004ULL
#define SC_OP_INT_NEG     0x0005ULL
#define SC_OP_BV_LIT      0x0006ULL
#define SC_OP_NOT         0x0008ULL
#define SC_OP_AND         0x0009ULL
#define SC_OP_OR          0x000AULL
#define SC_OP_XOR         0x000BULL
#define SC_OP_IMPLIES     0x000CULL
#define SC_OP_EQ          0x000DULL
#define SC_OP_DISTINCT    0x000EULL
#define SC_OP_ITE         0x000FULL

#define SC_OP_INT_NEGOP       0x0020ULL
#define SC_OP_INT_ABS         0x0021ULL
#define SC_OP_INT_ADD         0x0022ULL
#define SC_OP_INT_SUB         0x0023ULL
#define SC_OP_INT_MUL         0x0024ULL
#define SC_OP_INT_DIV         0x0025ULL
#define SC_OP_INT_MOD         0x0026ULL
#define SC_OP_INT_DIV_TOTAL   0x0027ULL
#define SC_OP_INT_MOD_TOTAL   0x0028ULL
#define SC_OP_INT_LE          0x0029ULL
#define SC_OP_INT_LT          0x002AULL
#define SC_OP_INT_GE          0x002BULL
#define SC_OP_INT_GT          0x002CULL
#define SC_OP_INT_POW2        0x002DULL
#define SC_OP_INT_LOG2        0x002EULL
#define SC_OP_INT_IS_POW2     0x002FULL
#define SC_OP_TO_REAL         0x0030ULL
#define SC_OP_TO_INT          0x0031ULL
#define SC_OP_IS_INT          0x0032ULL
#define SC_OP_REAL_NEGOP      0x0033ULL
#define SC_OP_REAL_ABS        0x0034ULL
#define SC_OP_REAL_ADD        0x0035ULL
#define SC_OP_REAL_SUB        0x0036ULL
#define SC_OP_REAL_MUL        0x0037ULL
#define SC_OP_REAL_DIV        0x0038ULL
#define SC_OP_REAL_DIV_TOTAL  0x0039ULL
#define SC_OP_REAL_LE         0x003AULL
#define SC_OP_REAL_LT         0x003BULL
#define SC_OP_REAL_GE         0x003CULL
#define SC_OP_REAL_GT         0x003DULL
#define SC_OP_REAL_LIT        0x003EULL

#define SC_OP_BV_NOT          0x0040ULL
#define SC_OP_BV_NEG          0x0041ULL
#define SC_OP_BV_NEGO         0x0042ULL
#define SC_OP_BV_AND          0x0043ULL
#define SC_OP_BV_OR           0x0044ULL
#define SC_OP_BV_XOR          0x0045ULL
#define SC_OP_BV_ADD          0x0049ULL
#define SC_OP_BV_SUB          0x004AULL
#define SC_OP_BV_MUL          0x004BULL
#define SC_OP_BV_ASHR         0x0053ULL
#define SC_OP_BV_COMP         0x0054ULL
#define SC_OP_BV_CONCAT       0x0055ULL
#define SC_OP_BV_EXTRACT      0x0056ULL
#define SC_OP_BV_ZEXT         0x0057ULL
#define SC_OP_BV_SEXT         0x0058ULL
#define SC_OP_BV_REPEAT       0x0059ULL
#define SC_OP_BV_ROTL         0x005AULL
#define SC_OP_BV_ROTR         0x005BULL
#define SC_OP_BV_ULT          0x005CULL
#define SC_OP_BV_SDIVO        0x006AULL
#define SC_OP_INT_TO_BV       0x006BULL
#define SC_OP_UBV_TO_INT      0x006CULL
#define SC_OP_SBV_TO_INT      0x006DULL
#define SC_OP_BV_SIZE         0x006EULL

#define SC_OP_ARRAY_SELECT    0x0080ULL
#define SC_OP_ARRAY_STORE     0x0081ULL
#define SC_OP_ARRAY_CONST     0x0082ULL

#define SC_OP_PURIFY          0x0090ULL
#define SC_OP_INT_DIV_BY_ZERO 0x0091ULL
#define SC_OP_MOD_BY_ZERO     0x0092ULL
#define SC_OP_REAL_DIV_BY_ZERO 0x0093ULL
#define SC_OP_ARRAY_DEQ_DIFF  0x0094ULL

#define SC_OP_FORALL          0x00A0ULL
#define SC_OP_EXISTS          0x00A1ULL
#define SC_OP_DT_TESTER       0x00A3ULL

#define SC_STEP_ASSUME            0x0001ULL
#define SC_STEP_CNF_AND_POS       0x0040ULL
#define SC_STEP_CNF_AND_NEG       0x0041ULL
#define SC_STEP_CNF_OR_POS        0x0042ULL
#define SC_STEP_CNF_OR_NEG        0x0043ULL
#define SC_STEP_CNF_IMP_POS       0x0044ULL
#define SC_STEP_CNF_IMP_NEG1      0x0045ULL
#define SC_STEP_CNF_IMP_NEG2      0x0046ULL
#define SC_STEP_CNF_EQV_POS1      0x0047ULL
#define SC_STEP_CNF_EQV_POS2      0x0048ULL
#define SC_STEP_CNF_EQV_NEG1      0x0049ULL
#define SC_STEP_CNF_EQV_NEG2      0x004AULL
#define SC_STEP_CNF_XOR_POS1      0x004BULL
#define SC_STEP_CNF_XOR_POS2      0x004CULL
#define SC_STEP_CNF_XOR_NEG1      0x004DULL
#define SC_STEP_CNF_XOR_NEG2      0x004EULL
#define SC_STEP_CNF_ITE_POS1      0x004FULL
#define SC_STEP_CNF_ITE_POS2      0x0050ULL
#define SC_STEP_CNF_ITE_POS3      0x0051ULL
#define SC_STEP_CNF_ITE_NEG1      0x0052ULL
#define SC_STEP_CNF_ITE_NEG2      0x0053ULL
#define SC_STEP_CNF_ITE_NEG3      0x0054ULL
#define SC_STEP_SUB_CC            0x0082ULL
#define SC_STEP_SUB_LRAT          0x0083ULL
#define SC_STEP_SUB_LFK           0x0084ULL
#define SC_STEP_SUB_BVP           0x0085ULL
#define SC_STEP_SUB_LIA           0x0087ULL
#define SC_STEP_SUB_ART           0x0088ULL
#define SC_STEP_INSTANTIATE       0x00C0ULL
#define SC_STEP_SKOLEMIZE         0x00C1ULL
#define SC_STEP_SKOLEM_INTRO      0x00C2ULL
#define SC_STEP_DT_SPLIT          0x00D0ULL
#define SC_STEP_DT_INJECTIVE      0x00D1ULL
#define SC_STEP_DT_CLASH          0x00D2ULL
#define SC_STEP_DT_COLLAPSE_SEL   0x00D3ULL
#define SC_STEP_DT_COLLAPSE_TEST  0x00D4ULL
#define SC_STEP_DT_CYCLE          0x00D6ULL
#define SC_STEP_DT_TESTER_SPLIT   0x00D7ULL
#define SC_STEP_DT_CONS_EQ        0x00D8ULL

typedef struct {
  u64 prob_ptr;
  u64 prob_len;
  u64 cert_ptr;
  u64 cert_len;
  u64 work_ptr;
  u64 work_len;
  u64 n_prob_nodes;
  u64 n_cert_nodes;
  u64 n_steps;
  u64 max_depth;
  u64 fact_off;
  u64 scope_off;
  u64 lit_map_off;
  u64 sub_work_off;
  u64 sub_work_len;
  u64 cur_step;
} SundanceCheckState;

_Static_assert(sizeof(SundanceCheckState) == 128, \"SundanceCheckState must be 128 bytes\");
_Static_assert(offsetof(SundanceCheckState, prob_ptr) == 0, \"prob_ptr offset\");
_Static_assert(offsetof(SundanceCheckState, prob_len) == 8, \"prob_len offset\");
_Static_assert(offsetof(SundanceCheckState, cert_ptr) == 16, \"cert_ptr offset\");
_Static_assert(offsetof(SundanceCheckState, cert_len) == 24, \"cert_len offset\");
_Static_assert(offsetof(SundanceCheckState, work_ptr) == 32, \"work_ptr offset\");
_Static_assert(offsetof(SundanceCheckState, work_len) == 40, \"work_len offset\");
_Static_assert(offsetof(SundanceCheckState, n_prob_nodes) == 48, \"n_prob_nodes offset\");
_Static_assert(offsetof(SundanceCheckState, n_cert_nodes) == 56, \"n_cert_nodes offset\");
_Static_assert(offsetof(SundanceCheckState, n_steps) == 64, \"n_steps offset\");
_Static_assert(offsetof(SundanceCheckState, max_depth) == 72, \"max_depth offset\");
_Static_assert(offsetof(SundanceCheckState, fact_off) == 80, \"fact_off offset\");
_Static_assert(offsetof(SundanceCheckState, scope_off) == 88, \"scope_off offset\");
_Static_assert(offsetof(SundanceCheckState, lit_map_off) == 96, \"lit_map_off offset\");
_Static_assert(offsetof(SundanceCheckState, sub_work_off) == 104, \"sub_work_off offset\");
_Static_assert(offsetof(SundanceCheckState, sub_work_len) == 112, \"sub_work_len offset\");
_Static_assert(offsetof(SundanceCheckState, cur_step) == 120, \"cur_step offset\");
"

end

end LeanQbe.T.Examples.Sundance.Check
