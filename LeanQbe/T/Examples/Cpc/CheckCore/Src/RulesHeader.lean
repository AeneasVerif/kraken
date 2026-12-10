/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
import LeanQbe.T.Frontend.C0.Elab

/-!
# Shared CPC/Sundance Rules & Sub-Checker C0 Header (`Cpc.CheckCore.Src.RulesHeader`)

Zero-theorem, zero-proof-import (`[M1]`/`[M3]` clean) C0 header extension `"cpc_rules_internal.h"`
defining all shared `StepOp` wire constants (`0x0040..0x0054` Tseitin CNF, `0x0081..0x0088`
sub-checker engines, `0x00B0..0x00B3` theory of arrays, `0x00C0..0x00C2` quantifiers/Skolem,
`0x00D0..0x00D8` algebraic datatypes) and sub-checker magic words (`AC01`, `CC01`, `LFK1`, `ORD1`,
`BVP1`, `CRP1`, `LIA1`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src

open LeanQbe.T.Frontend.C0

public section

c0_header! "cpc_rules_internal.h" "
#include \"cpc_internal.h\"

/* 21 Tseitin CNF StepOp wire codes (0x0040..0x0054). */
#define CPC_STEP_CNF_AND_POS       0x0040u
#define CPC_STEP_CNF_AND_NEG       0x0041u
#define CPC_STEP_CNF_OR_POS        0x0042u
#define CPC_STEP_CNF_OR_NEG        0x0043u
#define CPC_STEP_CNF_IMP_POS       0x0044u
#define CPC_STEP_CNF_IMP_NEG1      0x0045u
#define CPC_STEP_CNF_IMP_NEG2      0x0046u
#define CPC_STEP_CNF_EQV_POS1      0x0047u
#define CPC_STEP_CNF_EQV_POS2      0x0048u
#define CPC_STEP_CNF_EQV_NEG1      0x0049u
#define CPC_STEP_CNF_EQV_NEG2      0x004Au
#define CPC_STEP_CNF_XOR_POS1      0x004Bu
#define CPC_STEP_CNF_XOR_POS2      0x004Cu
#define CPC_STEP_CNF_XOR_NEG1      0x004Du
#define CPC_STEP_CNF_XOR_NEG2      0x004Eu
#define CPC_STEP_CNF_ITE_POS1      0x004Fu
#define CPC_STEP_CNF_ITE_POS2      0x0050u
#define CPC_STEP_CNF_ITE_POS3      0x0051u
#define CPC_STEP_CNF_ITE_NEG1      0x0052u
#define CPC_STEP_CNF_ITE_NEG2      0x0053u
#define CPC_STEP_CNF_ITE_NEG3      0x0054u

/* Sub-checker engine StepOp wire codes (0x0081..0x0088). */
#define CPC_STEP_SUB_AC            0x0081u
#define CPC_STEP_SUB_CC            0x0082u
#define CPC_STEP_SUB_LRAT          0x0083u
#define CPC_STEP_SUB_LFK           0x0084u
#define CPC_STEP_SUB_BVP           0x0085u
#define CPC_STEP_SUB_CRP           0x0086u
#define CPC_STEP_SUB_LIA           0x0087u
#define CPC_STEP_SUB_ART           0x0088u

/* Theory of Arrays StepOp wire codes (0x00B0..0x00B3). */
#define CPC_STEP_ARRAYS_ROW        0x00B0u
#define CPC_STEP_ARRAYS_ROW_CONTRA 0x00B1u
#define CPC_STEP_ARRAYS_ROW1       0x00B2u
#define CPC_STEP_ARRAYS_EXT        0x00B3u

/* Quantifier & Skolem StepOp wire codes (0x00C0..0x00C2). */
#define CPC_STEP_INSTANTIATE       0x00C0u
#define CPC_STEP_SKOLEMIZE         0x00C1u
#define CPC_STEP_SKOLEM_INTRO      0x00C2u

/* Algebraic datatype StepOp wire codes (0x00D0..0x00D8). */
#define CPC_STEP_DT_SPLIT          0x00D0u
#define CPC_STEP_DT_INJECTIVE      0x00D1u
#define CPC_STEP_DT_CLASH          0x00D2u
#define CPC_STEP_DT_COLLAPSE_SEL   0x00D3u
#define CPC_STEP_DT_COLLAPSE_TEST  0x00D4u
#define CPC_STEP_DT_COLLAPSE_UPD   0x00D5u
#define CPC_STEP_DT_CYCLE          0x00D6u
#define CPC_STEP_DT_TESTER_SPLIT   0x00D7u
#define CPC_STEP_DT_CONS_EQ        0x00D8u

/* Sub-checker binary payload magic words (NEVER used for opcode sniffing!). */
#define CPC_AC01_MAGIC             0x31304341u
#define CPC_CC01_MAGIC             0x31304343u
#define CPC_LFK1_MAGIC             0x314B464Cu
#define CPC_ORD1_MAGIC             0x3144524Fu
#define CPC_BVP1_MAGIC             0x31505642u
#define CPC_CRP1_MAGIC             0x31505243u
#define CPC_LIA1_MAGIC             0x3141494Cu
#define CPC_MAX_SUB_COUNT          0x04000000ULL
"

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src
