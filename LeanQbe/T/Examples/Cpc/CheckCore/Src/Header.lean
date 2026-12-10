/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.BytesBase
public import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# Shared CPC/Sundance C0 Kernel Internal Header & `c0_record_bytes!` Views
  (`Cpc.CheckCore.Src.Header`)

Zero-theorem, zero-proof-import (`[M1]`/`[M3]` clean) C0 header registration for the shared
verified CPC / Sundance checker kernel (`Cpc/CheckCore/*`):

- 16-byte wire records: `CpcRawRec`, `CpcSortRec`, `CpcSymRec`, `CpcNodeRec`, `CpcStepHdr`
- 8-byte entries: `CpcScopeEntry`, `CpcRomEntry`
- 64-byte / 16-byte headers: `CpcProbHdr`, `CpcCertHdr`, `CpcRomHdr`
- 128-byte unified workspace state header: `CpcState` (`work[0..128)`)
- Unified `CPC_MODE_*` bitmask constants (`PHASE1`, `ALLOW_REAL`, `ALLOW_DT_QUANT`,
  `ALLOW_SUB_EXT`, `REQUIRE_NO_ROM`, `SUNDANCE`)

Byte-serialization equivalence theorems connecting `toBytes` to `Cpc.Wire.Format`/`Decode` live in
`Cpc.CheckCore.Src.HeaderLemmas` so `meta import Cpc.CheckCore.Src.Header` has zero proof
transitives.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Src

open LeanQbe.T
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire

public section

/-! ## 1. C0 Internal Header (`cpc_internal.h`) & `c0_header_record_bytes!` Views -/

c0_header! "cpc_internal.h" "
#define CPC_PROB_MAGIC          0x31435043u
#define CPC_CERT_MAGIC          0x50435043u
#define CPC_ROM_MAGIC           0x52435043u
#define CPC_FORMAT_VERSION      1u
#define CPC_NONE_ID             0xFFFFFFFFu
#define CPC_MAX_BV_WIDTH        0x10000000u

#define CPC_PROB_HDR_BYTES      64ULL
#define CPC_CERT_HDR_BYTES      64ULL
#define CPC_ROM_HDR_BYTES       16ULL
#define CPC_RECORD_BYTES        16ULL
#define CPC_STATE_BYTES         128ULL
#define CPC_SCOPE_BYTES         8ULL

/* Unified mode_flags bitmask shared by cpc_check_bytes and sundance_check_bytes. */
#define CPC_MODE_ALLOW_REAL     1ULL
#define CPC_MODE_ALLOW_DT_QUANT 2ULL
#define CPC_MODE_ALLOW_SUB_EXT  4ULL
#define CPC_MODE_REQUIRE_NO_ROM 8ULL
#define CPC_MODE_PHASE1         0ULL
#define CPC_MODE_SUNDANCE       7ULL

#define CPC_SORT_BOOL           0u
#define CPC_SORT_INT            1u
#define CPC_SORT_REAL           2u
#define CPC_SORT_BV             3u
#define CPC_SORT_ARRAY          4u
#define CPC_SORT_USORT          5u
#define CPC_SORT_SEQ            6u
#define CPC_SORT_CHAR           7u
#define CPC_SORT_REGLAN         8u
#define CPC_SORT_DT             9u

#define CPC_SPACK_BOOL          0ULL
#define CPC_SPACK_INT           0x0000000100000000ULL
#define CPC_SPACK_REAL          0x0000000200000000ULL
#define CPC_SPACK_BV_TAG        3ULL
#define CPC_SPACK_ARRAY_TAG     4ULL
#define CPC_SPACK_DT_TAG        9ULL

#define CPC_SYM_FUN             0u
#define CPC_SYM_VAR             1u
#define CPC_SYM_CTOR            2u
#define CPC_SYM_SEL             3u

#define CPC_AR_INLINE0          0u
#define CPC_AR_INLINE1          1u
#define CPC_AR_INLINE2          2u
#define CPC_AR_POOLED           3u
#define CPC_AR_LITERAL          4u
#define CPC_AR_SYM_REF          5u
#define CPC_AR_SYM_APP          6u

#define CPC_BAD_NAT             0xFFFFFFFFFFFFFFFFULL
#define CPC_BIG_NAT             0xFFFFFFFFFFFFFFFEULL
#define CPC_MAX_DT_DECLS        64u

/* NodeOp wire codes: Core (0x0000..0x000F), Int/Real (0x0020..0x003E), BitVec (0x0040..0x006E),
   Arrays (0x0080..0x0082), Skolem/Choice (0x0090..0x0094), Binders/DT (0x00A0..0x00A4). */
#define CPC_OP_SYM_REF          0x0000u
#define CPC_OP_SYM_APP          0x0001u
#define CPC_OP_BOOL_TRUE        0x0002u
#define CPC_OP_BOOL_FALSE       0x0003u
#define CPC_OP_INT_POS          0x0004u
#define CPC_OP_INT_NEG          0x0005u
#define CPC_OP_BV_LIT           0x0006u
#define CPC_OP_STR_LIT          0x0007u
#define CPC_OP_NOT              0x0008u
#define CPC_OP_AND              0x0009u
#define CPC_OP_OR               0x000Au
#define CPC_OP_XOR              0x000Bu
#define CPC_OP_IMPLIES          0x000Cu
#define CPC_OP_EQ               0x000Du
#define CPC_OP_DISTINCT         0x000Eu
#define CPC_OP_ITE              0x000Fu

#define CPC_OP_INT_NEG_OP       0x0020u
#define CPC_OP_INT_ABS          0x0021u
#define CPC_OP_INT_ADD          0x0022u
#define CPC_OP_INT_SUB          0x0023u
#define CPC_OP_INT_MUL          0x0024u
#define CPC_OP_INT_DIV          0x0025u
#define CPC_OP_INT_MOD          0x0026u
#define CPC_OP_INT_DIV_TOTAL    0x0027u
#define CPC_OP_INT_MOD_TOTAL    0x0028u
#define CPC_OP_INT_LE           0x0029u
#define CPC_OP_INT_LT           0x002Au
#define CPC_OP_INT_GE           0x002Bu
#define CPC_OP_INT_GT           0x002Cu
#define CPC_OP_INT_POW2         0x002Du
#define CPC_OP_INT_LOG2         0x002Eu
#define CPC_OP_INT_IS_POW2      0x002Fu
#define CPC_OP_TO_REAL          0x0030u
#define CPC_OP_TO_INT           0x0031u
#define CPC_OP_IS_INT           0x0032u
#define CPC_OP_REAL_NEG_OP      0x0033u
#define CPC_OP_REAL_ABS         0x0034u
#define CPC_OP_REAL_ADD         0x0035u
#define CPC_OP_REAL_SUB         0x0036u
#define CPC_OP_REAL_MUL         0x0037u
#define CPC_OP_REAL_DIV         0x0038u
#define CPC_OP_REAL_DIV_TOTAL   0x0039u
#define CPC_OP_REAL_LE          0x003Au
#define CPC_OP_REAL_LT          0x003Bu
#define CPC_OP_REAL_GE          0x003Cu
#define CPC_OP_REAL_GT          0x003Du
#define CPC_OP_REAL_LIT         0x003Eu

#define CPC_OP_BV_NOT           0x0040u
#define CPC_OP_BV_NEG           0x0041u
#define CPC_OP_BV_NEGO          0x0042u
#define CPC_OP_BV_AND           0x0043u
#define CPC_OP_BV_OR            0x0044u
#define CPC_OP_BV_XOR           0x0045u
#define CPC_OP_BV_NAND          0x0046u
#define CPC_OP_BV_NOR           0x0047u
#define CPC_OP_BV_XNOR          0x0048u
#define CPC_OP_BV_ADD           0x0049u
#define CPC_OP_BV_SUB           0x004Au
#define CPC_OP_BV_MUL           0x004Bu
#define CPC_OP_BV_UDIV          0x004Cu
#define CPC_OP_BV_UREM          0x004Du
#define CPC_OP_BV_SDIV          0x004Eu
#define CPC_OP_BV_SREM          0x004Fu
#define CPC_OP_BV_SMOD          0x0050u
#define CPC_OP_BV_SHL           0x0051u
#define CPC_OP_BV_LSHR          0x0052u
#define CPC_OP_BV_ASHR          0x0053u
#define CPC_OP_BV_COMP          0x0054u
#define CPC_OP_BV_CONCAT        0x0055u
#define CPC_OP_BV_EXTRACT       0x0056u
#define CPC_OP_BV_ZERO_EXT      0x0057u
#define CPC_OP_BV_SIGN_EXT      0x0058u
#define CPC_OP_BV_REPEAT        0x0059u
#define CPC_OP_BV_ROT_LEFT      0x005Au
#define CPC_OP_BV_ROT_RIGHT     0x005Bu
#define CPC_OP_BV_ULT           0x005Cu
#define CPC_OP_BV_ULE           0x005Du
#define CPC_OP_BV_UGT           0x005Eu
#define CPC_OP_BV_UGE           0x005Fu
#define CPC_OP_BV_SLT           0x0060u
#define CPC_OP_BV_SLE           0x0061u
#define CPC_OP_BV_SGT           0x0062u
#define CPC_OP_BV_SGE           0x0063u
#define CPC_OP_BV_UADDO         0x0064u
#define CPC_OP_BV_SADDO         0x0065u
#define CPC_OP_BV_UMULO         0x0066u
#define CPC_OP_BV_SMULO         0x0067u
#define CPC_OP_BV_USUBO         0x0068u
#define CPC_OP_BV_SSUBO         0x0069u
#define CPC_OP_BV_SDIVO         0x006Au
#define CPC_OP_INT_TO_BV        0x006Bu
#define CPC_OP_UBV_TO_INT       0x006Cu
#define CPC_OP_SBV_TO_INT       0x006Du
#define CPC_OP_BV_SIZE          0x006Eu

#define CPC_OP_ARRAY_SELECT     0x0080u
#define CPC_OP_ARRAY_STORE      0x0081u
#define CPC_OP_ARRAY_CONST      0x0082u

#define CPC_OP_PURIFY           0x0090u
#define CPC_OP_INT_DIV_ZERO     0x0091u
#define CPC_OP_MOD_BY_ZERO      0x0092u
#define CPC_OP_REAL_DIV_ZERO    0x0093u
#define CPC_OP_ARRAY_DEQ_DIFF   0x0094u

#define CPC_OP_FORALL           0x00A0u
#define CPC_OP_EXISTS           0x00A1u
#define CPC_OP_DT_TESTER        0x00A3u
#define CPC_OP_DT_UPDATER       0x00A4u

/* Control StepOp wire codes (0x0001..0x0004). */
#define CPC_STEP_ASSUME         0x0001u
#define CPC_STEP_LEMMA          0x0002u
#define CPC_STEP_PUSH           0x0003u
#define CPC_STEP_POP            0x0004u

typedef struct {
  u32 w0;
  u32 w1;
  u32 w2;
  u32 w3;
} CpcRawRec;

typedef struct {
  u32 self_id;
  u32 kind;
  u32 a;
  u32 b;
} CpcSortRec;

typedef struct {
  u32 self_id;
  u32 kind_arity;
  u32 ret_sort;
  u32 arg_pool_off;
} CpcSymRec;

typedef struct {
  u32 a0;
  u32 a1;
  u32 op_ar;
  u32 sort_id;
} CpcNodeRec;

typedef struct {
  u32 opc_flags;
  u32 concl;
  u32 n_prem;
  u32 n_arg;
} CpcStepHdr;

typedef struct {
  u32 hyp_term_id;
  u32 start_step;
} CpcScopeEntry;

typedef struct {
  u32 magic;
  u32 version;
  u32 n_sorts;
  u32 n_syms;
  u32 n_nodes;
  u32 n_pool;
  u32 n_lit;
  u32 n_asserts;
  u32 n_lemmas;
  u32 n_dt;
  u32 prob_bytes;
  u32 rom_bytes;
  u32 reserved0;
  u32 reserved1;
  u32 reserved2;
  u32 reserved3;
} CpcProbHdr;

typedef struct {
  u32 magic;
  u32 version;
  u32 n_sorts_x;
  u32 n_syms_x;
  u32 n_nodes_x;
  u32 n_pool_x;
  u32 n_lit_x;
  u32 n_steps;
  u32 step_words;
  u32 max_depth;
  u32 scratch_bytes;
  u32 aux_bytes;
  u32 reserved0;
  u32 reserved1;
  u32 reserved2;
  u32 reserved3;
} CpcCertHdr;

typedef struct {
  u32 magic;
  u32 version;
  u32 n_rules;
  u32 code_words;
} CpcRomHdr;

typedef struct {
  u32 off;
  u16 len;
  u8  n_prem;
  u8  n_list;
} CpcRomEntry;

typedef struct {
  u64 in0_ptr;
  u64 in0_len;
  u64 cert_ptr;
  u64 cert_len;
  u64 work_ptr;
  u64 work_len;
  u64 fact_off;
  u64 scope_off;
  u64 mark_off;
  u64 scratch_off;
  u64 scratch_top;
  u32 n_sorts;
  u32 n_syms;
  u32 n_nodes;
  u32 total_sorts;
  u32 total_syms;
  u32 total_nodes;
  u32 n_steps;
  u32 max_depth;
  u32 cur_depth;
  u32 mark_epoch;
} CpcState;

_Static_assert(sizeof(CpcRawRec) == 16, \"CpcRawRec must be 16 bytes\");
_Static_assert(sizeof(CpcSortRec) == 16, \"CpcSortRec must be 16 bytes\");
_Static_assert(sizeof(CpcSymRec) == 16, \"CpcSymRec must be 16 bytes\");
_Static_assert(sizeof(CpcNodeRec) == 16, \"CpcNodeRec must be 16 bytes\");
_Static_assert(sizeof(CpcStepHdr) == 16, \"CpcStepHdr must be 16 bytes\");
_Static_assert(sizeof(CpcScopeEntry) == 8, \"CpcScopeEntry must be 8 bytes\");
_Static_assert(sizeof(CpcProbHdr) == 64, \"CpcProbHdr must be 64 bytes\");
_Static_assert(sizeof(CpcCertHdr) == 64, \"CpcCertHdr must be 64 bytes\");
_Static_assert(sizeof(CpcRomHdr) == 16, \"CpcRomHdr must be 16 bytes\");
_Static_assert(sizeof(CpcRomEntry) == 8, \"CpcRomEntry must be 8 bytes\");
_Static_assert(sizeof(CpcState) == 128, \"CpcState must be 128 bytes\");
_Static_assert(offsetof(CpcNodeRec, a0) == 0, \"CpcNodeRec.a0 offset\");
_Static_assert(offsetof(CpcNodeRec, a1) == 4, \"CpcNodeRec.a1 offset\");
_Static_assert(offsetof(CpcNodeRec, op_ar) == 8, \"CpcNodeRec.op_ar offset\");
_Static_assert(offsetof(CpcNodeRec, sort_id) == 12, \"CpcNodeRec.sort_id offset\");
_Static_assert(offsetof(CpcState, fact_off) == 48, \"CpcState.fact_off offset\");
_Static_assert(offsetof(CpcState, n_sorts) == 88, \"CpcState.n_sorts offset\");
_Static_assert(offsetof(CpcState, mark_epoch) == 124, \"CpcState.mark_epoch offset\");
"

c0_header_record_bytes!
  [CpcRawRec, CpcSortRec, CpcSymRec, CpcNodeRec, CpcStepHdr, CpcScopeEntry,
   CpcProbHdr, CpcCertHdr, CpcRomHdr, CpcRomEntry, CpcState]
  "cpc_internal.h"

/-! ## 2. Pure `c0_record_bytes!` → `Cpc.Wire.Format` Projections (`0` Theorems) -/

/-- Convert `BitVec 32` to `UInt32`. -/
@[expose] def bv32ToU32 (v : BitVec 32) : UInt32 :=
  UInt32.ofBitVec v

/-- Convert `CpcRawRec` (`c0_record_bytes!`) to `Wire.RawRecord`. -/
@[expose] def CpcRawRec.toWire (r : CpcRawRec) : RawRecord :=
  { w0 := UInt32.ofBitVec r.w0
    w1 := UInt32.ofBitVec r.w1
    w2 := UInt32.ofBitVec r.w2
    w3 := UInt32.ofBitVec r.w3 }

/-- Convert `CpcSortRec` to `Option Wire.SortRec` (succeeds iff `kind < 10`). -/
@[expose] def CpcSortRec.toWire? (r : CpcSortRec) : Option SortRec :=
  SortRec.ofRaw? ⟨UInt32.ofBitVec r.self_id, UInt32.ofBitVec r.kind,
                  UInt32.ofBitVec r.a, UInt32.ofBitVec r.b⟩

/-- Convert `CpcSymRec` to `Option Wire.SymRec` (succeeds iff `(kind_arity & 0xFF) < 4`). -/
@[expose] def CpcSymRec.toWire? (r : CpcSymRec) : Option SymRec :=
  SymRec.ofRaw? ⟨UInt32.ofBitVec r.self_id, UInt32.ofBitVec r.kind_arity,
                 UInt32.ofBitVec r.ret_sort, UInt32.ofBitVec r.arg_pool_off⟩

/-- Convert `CpcNodeRec` to `Option Wire.NodeRec` (succeeds iff `(op_ar >> 16) < 7`). -/
@[expose] def CpcNodeRec.toWire? (r : CpcNodeRec) : Option NodeRec :=
  NodeRec.ofRaw? ⟨UInt32.ofBitVec r.a0, UInt32.ofBitVec r.a1,
                  UInt32.ofBitVec r.op_ar, UInt32.ofBitVec r.sort_id⟩

/-- Convert `CpcStepHdr` to `Wire.StepHeader`. -/
@[expose] def CpcStepHdr.toWire (s : CpcStepHdr) : StepHeader :=
  StepHeader.ofRaw ⟨UInt32.ofBitVec s.opc_flags, UInt32.ofBitVec s.concl,
                    UInt32.ofBitVec s.n_prem, UInt32.ofBitVec s.n_arg⟩

/-- Convert `CpcScopeEntry` to `Wire.ScopeEntry`. -/
@[expose] def CpcScopeEntry.toWire (e : CpcScopeEntry) : ScopeEntry :=
  { hypTermId := UInt32.ofBitVec e.hyp_term_id
    startStep := UInt32.ofBitVec e.start_step }

/-- Convert `CpcProbHdr` to `Wire.ProbHeader`. -/
@[expose] def CpcProbHdr.toWire (h : CpcProbHdr) : ProbHeader :=
  { magic     := UInt32.ofBitVec h.magic
    version   := UInt32.ofBitVec h.version
    nSorts    := UInt32.ofBitVec h.n_sorts
    nSyms     := UInt32.ofBitVec h.n_syms
    nNodes    := UInt32.ofBitVec h.n_nodes
    nPool     := UInt32.ofBitVec h.n_pool
    nLit      := UInt32.ofBitVec h.n_lit
    nAsserts  := UInt32.ofBitVec h.n_asserts
    nLemmas   := UInt32.ofBitVec h.n_lemmas
    nDt       := UInt32.ofBitVec h.n_dt
    probBytes := UInt32.ofBitVec h.prob_bytes
    romBytes  := UInt32.ofBitVec h.rom_bytes
    reserved0 := UInt32.ofBitVec h.reserved0
    reserved1 := UInt32.ofBitVec h.reserved1
    reserved2 := UInt32.ofBitVec h.reserved2
    reserved3 := UInt32.ofBitVec h.reserved3 }

/-- Convert `CpcCertHdr` to `Wire.CertHeader`. -/
@[expose] def CpcCertHdr.toWire (h : CpcCertHdr) : CertHeader :=
  { magic        := UInt32.ofBitVec h.magic
    version      := UInt32.ofBitVec h.version
    nSortsX      := UInt32.ofBitVec h.n_sorts_x
    nSymsX       := UInt32.ofBitVec h.n_syms_x
    nNodesX      := UInt32.ofBitVec h.n_nodes_x
    nPoolX       := UInt32.ofBitVec h.n_pool_x
    nLitX        := UInt32.ofBitVec h.n_lit_x
    nSteps       := UInt32.ofBitVec h.n_steps
    stepWords    := UInt32.ofBitVec h.step_words
    maxDepth     := UInt32.ofBitVec h.max_depth
    scratchBytes := UInt32.ofBitVec h.scratch_bytes
    auxBytes     := UInt32.ofBitVec h.aux_bytes
    reserved0    := UInt32.ofBitVec h.reserved0
    reserved1    := UInt32.ofBitVec h.reserved1
    reserved2    := UInt32.ofBitVec h.reserved2
    reserved3    := UInt32.ofBitVec h.reserved3 }

/-- Convert `CpcRomHdr` to `Wire.RomHeader`. -/
@[expose] def CpcRomHdr.toWire (h : CpcRomHdr) : RomHeader :=
  { magic     := UInt32.ofBitVec h.magic
    version   := UInt32.ofBitVec h.version
    nRules    := UInt32.ofBitVec h.n_rules
    codeWords := UInt32.ofBitVec h.code_words }

end

end LeanQbe.T.Examples.Cpc.CheckCore.Src
