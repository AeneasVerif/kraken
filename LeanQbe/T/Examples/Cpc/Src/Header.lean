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
public import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.RecordBytesElab

/-!
# CPC C0 Kernel Internal Header & `c0_record_bytes!` Views (`Cpc.Src.Header`)

Registers `c0_header! "cpc_internal.h"` and `c0_header_record_bytes!` layouts matching
`Cpc.Wire.Format` and `Cpc.Wire.Opcodes` (Rulings 1 & 2 of `final_cpc_phased_plan_fable.md`):

- 16-byte wire records: `CpcRawRec`, `CpcSortRec`, `CpcSymRec`, `CpcNodeRec`, `CpcStepHdr`
- 8-byte entries: `CpcScopeEntry`, `CpcRomEntry`
- 64-byte / 16-byte headers: `CpcProbHdr`, `CpcCertHdr`, `CpcRomHdr`
- 128-byte workspace state header: `CpcState` (`work[0..128)`)
- Exact `<= std3` byte-serialization equivalence theorems connecting every `c0_record_bytes!`
  `toBytes` view to `Cpc.Wire.Format` / `Cpc.Wire.Decode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Src

open LeanQbe.T
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire

public section

/-! ## 1. C0 Internal Header (`cpc_internal.h`) & `c0_header_record_bytes!` Views -/

c0_header! "cpc_internal.h" "
#define CPC_PROB_MAGIC       0x31435043u
#define CPC_CERT_MAGIC       0x50435043u
#define CPC_ROM_MAGIC        0x52435043u
#define CPC_FORMAT_VERSION   1u
#define CPC_NONE_ID          0xFFFFFFFFu
#define CPC_MAX_BV_WIDTH     0x10000000u

#define CPC_PROB_HDR_BYTES   64ULL
#define CPC_CERT_HDR_BYTES   64ULL
#define CPC_ROM_HDR_BYTES    16ULL
#define CPC_RECORD_BYTES     16ULL
#define CPC_STATE_BYTES      128ULL
#define CPC_SCOPE_BYTES      8ULL

#define CPC_SORT_BOOL        0u
#define CPC_SORT_INT         1u
#define CPC_SORT_REAL        2u
#define CPC_SORT_BV          3u
#define CPC_SORT_ARRAY       4u
#define CPC_SORT_USORT       5u
#define CPC_SORT_SEQ         6u
#define CPC_SORT_CHAR        7u
#define CPC_SORT_REGLAN      8u
#define CPC_SORT_DT          9u

#define CPC_SPACK_BOOL       0ULL
#define CPC_SPACK_INT        0x0000000100000000ULL
#define CPC_SPACK_BV_TAG     3ULL

#define CPC_SYM_FUN          0u
#define CPC_SYM_VAR          1u
#define CPC_SYM_CTOR         2u
#define CPC_SYM_SEL          3u

#define CPC_AR_INLINE0       0u
#define CPC_AR_INLINE1       1u
#define CPC_AR_INLINE2       2u
#define CPC_AR_POOLED        3u
#define CPC_AR_LITERAL       4u
#define CPC_AR_SYM_REF       5u
#define CPC_AR_SYM_APP       6u

#define CPC_BAD_NAT          0xFFFFFFFFFFFFFFFFULL
#define CPC_BIG_NAT          0xFFFFFFFFFFFFFFFEULL

/* NodeOp wire codes: Core (0x0000..0x000F), Int (0x0020..0x002F), BitVec (0x0040..0x006E),
   and Phase-1 Skolem/Choice operators (0x0090..0x0092). */
#define CPC_OP_SYM_REF        0x0000u
#define CPC_OP_SYM_APP        0x0001u
#define CPC_OP_BOOL_TRUE      0x0002u
#define CPC_OP_BOOL_FALSE     0x0003u
#define CPC_OP_INT_POS        0x0004u
#define CPC_OP_INT_NEG        0x0005u
#define CPC_OP_BV_LIT         0x0006u
#define CPC_OP_STR_LIT        0x0007u
#define CPC_OP_NOT            0x0008u
#define CPC_OP_AND            0x0009u
#define CPC_OP_OR             0x000Au
#define CPC_OP_XOR            0x000Bu
#define CPC_OP_IMPLIES        0x000Cu
#define CPC_OP_EQ             0x000Du
#define CPC_OP_DISTINCT       0x000Eu
#define CPC_OP_ITE            0x000Fu

#define CPC_OP_INT_NEG_OP     0x0020u
#define CPC_OP_INT_ABS        0x0021u
#define CPC_OP_INT_ADD        0x0022u
#define CPC_OP_INT_SUB        0x0023u
#define CPC_OP_INT_MUL        0x0024u
#define CPC_OP_INT_DIV        0x0025u
#define CPC_OP_INT_MOD        0x0026u
#define CPC_OP_INT_DIV_TOTAL  0x0027u
#define CPC_OP_INT_MOD_TOTAL  0x0028u
#define CPC_OP_INT_LE         0x0029u
#define CPC_OP_INT_LT         0x002Au
#define CPC_OP_INT_GE         0x002Bu
#define CPC_OP_INT_GT         0x002Cu
#define CPC_OP_INT_POW2       0x002Du
#define CPC_OP_INT_LOG2       0x002Eu
#define CPC_OP_INT_IS_POW2    0x002Fu

#define CPC_OP_BV_NOT         0x0040u
#define CPC_OP_BV_NEG         0x0041u
#define CPC_OP_BV_NEGO        0x0042u
#define CPC_OP_BV_AND         0x0043u
#define CPC_OP_BV_OR          0x0044u
#define CPC_OP_BV_XOR         0x0045u
#define CPC_OP_BV_NAND        0x0046u
#define CPC_OP_BV_NOR         0x0047u
#define CPC_OP_BV_XNOR        0x0048u
#define CPC_OP_BV_ADD         0x0049u
#define CPC_OP_BV_SUB         0x004Au
#define CPC_OP_BV_MUL         0x004Bu
#define CPC_OP_BV_UDIV        0x004Cu
#define CPC_OP_BV_UREM        0x004Du
#define CPC_OP_BV_SDIV        0x004Eu
#define CPC_OP_BV_SREM        0x004Fu
#define CPC_OP_BV_SMOD        0x0050u
#define CPC_OP_BV_SHL         0x0051u
#define CPC_OP_BV_LSHR        0x0052u
#define CPC_OP_BV_ASHR        0x0053u
#define CPC_OP_BV_COMP        0x0054u
#define CPC_OP_BV_CONCAT      0x0055u
#define CPC_OP_BV_EXTRACT     0x0056u
#define CPC_OP_BV_ZERO_EXT    0x0057u
#define CPC_OP_BV_SIGN_EXT    0x0058u
#define CPC_OP_BV_REPEAT      0x0059u
#define CPC_OP_BV_ROT_LEFT    0x005Au
#define CPC_OP_BV_ROT_RIGHT   0x005Bu
#define CPC_OP_BV_ULT         0x005Cu
#define CPC_OP_BV_ULE         0x005Du
#define CPC_OP_BV_UGT         0x005Eu
#define CPC_OP_BV_UGE         0x005Fu
#define CPC_OP_BV_SLT         0x0060u
#define CPC_OP_BV_SLE         0x0061u
#define CPC_OP_BV_SGT         0x0062u
#define CPC_OP_BV_SGE         0x0063u
#define CPC_OP_BV_UADDO       0x0064u
#define CPC_OP_BV_SADDO       0x0065u
#define CPC_OP_BV_UMULO       0x0066u
#define CPC_OP_BV_SMULO       0x0067u
#define CPC_OP_BV_USUBO       0x0068u
#define CPC_OP_BV_SSUBO       0x0069u
#define CPC_OP_BV_SDIVO       0x006Au
#define CPC_OP_INT_TO_BV      0x006Bu
#define CPC_OP_UBV_TO_INT     0x006Cu
#define CPC_OP_SBV_TO_INT     0x006Du
#define CPC_OP_BV_SIZE        0x006Eu

#define CPC_OP_PURIFY         0x0090u
#define CPC_OP_INT_DIV_ZERO   0x0091u
#define CPC_OP_MOD_BY_ZERO    0x0092u

/* Control StepOp wire codes (0x0001..0x0004). */
#define CPC_STEP_ASSUME       0x0001u
#define CPC_STEP_LEMMA        0x0002u
#define CPC_STEP_PUSH         0x0003u
#define CPC_STEP_POP          0x0004u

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

/-! ## 2. Exact `c0_record_bytes!` ↔ `Cpc.Wire.Format` Equivalence Bridges (`<= std3`) -/

/-- Convert `BitVec 32` to `UInt32`. -/
@[expose] def bv32ToU32 (v : BitVec 32) : UInt32 :=
  UInt32.ofBitVec v

/-- `Int.toBytes 4 v.toInt` matches `Wire.u32ToBytesLE (UInt32.ofBitVec v)` identically. -/
theorem int_toBytes4_eq_u32ToBytesLE (v : BitVec 32) :
    Int.toBytes 4 v.toInt = u32ToBytesLE (UInt32.ofBitVec v) := by
  rw [toBytes4_bv32]
  dsimp only [u32ToBytesLE]
  have hbyte (s : Nat) (hlt : s < 32) :
      UInt8.ofNat ((v.toNat >>> s) % 256) = ((UInt32.ofBitVec v) >>> s.toUInt32).toUInt8 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have hs : (s.toUInt32.toBitVec % 32).toNat = s := by
      change (s % 4294967296) % 32 = s
      omega
    rw [UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']
    dsimp only [UInt32.ofBitVec]
    rw [hs, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight]
    omega
  have h0 : UInt8.ofNat (v.toNat % 256) = (UInt32.ofBitVec v).toUInt8 := by
    have h := hbyte 0 (by decide)
    simpa using h
  rw [h0, hbyte 8 (by decide), hbyte 16 (by decide), hbyte 24 (by decide)]
  rfl

/-- Convert `CpcRawRec` (`c0_record_bytes!`) to `Wire.RawRecord`. -/
@[expose] def CpcRawRec.toWire (r : CpcRawRec) : RawRecord :=
  { w0 := UInt32.ofBitVec r.w0
    w1 := UInt32.ofBitVec r.w1
    w2 := UInt32.ofBitVec r.w2
    w3 := UInt32.ofBitVec r.w3 }

theorem CpcRawRec.toWire_toBytesLE (r : CpcRawRec) :
    r.toWire.toBytesLE = r.toBytes := by
  rcases r with ⟨w0, w1, w2, w3⟩
  unfold CpcRawRec.toWire RawRecord.toBytesLE CpcRawRec.toBytes
  simp only [← int_toBytes4_eq_u32ToBytesLE, List.append_assoc]

theorem CpcRawRec.ofBytesLE?_toBytes (r : CpcRawRec) :
    RawRecord.ofBytesLE? r.toBytes = some r.toWire := by
  rw [← r.toWire_toBytesLE, RawRecord.ofBytesLE?_toBytesLE]

/-- Convert `CpcSortRec` to `Option Wire.SortRec` (succeeds iff `kind < 10`). -/
@[expose] def CpcSortRec.toWire? (r : CpcSortRec) : Option SortRec :=
  SortRec.ofRaw? ⟨UInt32.ofBitVec r.self_id, UInt32.ofBitVec r.kind,
                  UInt32.ofBitVec r.a, UInt32.ofBitVec r.b⟩

theorem CpcSortRec.ofBytesLE?_toBytes (r : CpcSortRec) :
    SortRec.ofBytesLE? r.toBytes = r.toWire? := by
  rcases r with ⟨s, k, a, b⟩
  have hraw : CpcSortRec.toBytes ⟨s, k, a, b⟩ =
      (CpcRawRec.mk s k a b).toBytes := rfl
  rw [hraw, SortRec.ofBytesLE?, CpcRawRec.ofBytesLE?_toBytes]
  rfl

/-- Convert `CpcSymRec` to `Option Wire.SymRec` (succeeds iff `(kind_arity & 0xFF) < 4`). -/
@[expose] def CpcSymRec.toWire? (r : CpcSymRec) : Option SymRec :=
  SymRec.ofRaw? ⟨UInt32.ofBitVec r.self_id, UInt32.ofBitVec r.kind_arity,
                 UInt32.ofBitVec r.ret_sort, UInt32.ofBitVec r.arg_pool_off⟩

theorem CpcSymRec.ofBytesLE?_toBytes (r : CpcSymRec) :
    SymRec.ofBytesLE? r.toBytes = r.toWire? := by
  rcases r with ⟨s, ka, rs, off⟩
  have hraw : CpcSymRec.toBytes ⟨s, ka, rs, off⟩ =
      (CpcRawRec.mk s ka rs off).toBytes := rfl
  rw [hraw, SymRec.ofBytesLE?, CpcRawRec.ofBytesLE?_toBytes]
  rfl

/-- Convert `CpcNodeRec` to `Option Wire.NodeRec` (succeeds iff `(op_ar >> 16) < 7`). -/
@[expose] def CpcNodeRec.toWire? (r : CpcNodeRec) : Option NodeRec :=
  NodeRec.ofRaw? ⟨UInt32.ofBitVec r.a0, UInt32.ofBitVec r.a1,
                  UInt32.ofBitVec r.op_ar, UInt32.ofBitVec r.sort_id⟩

theorem CpcNodeRec.ofBytesLE?_toBytes (r : CpcNodeRec) :
    NodeRec.ofBytesLE? r.toBytes = r.toWire? := by
  rcases r with ⟨a0, a1, opAr, sid⟩
  have hraw : CpcNodeRec.toBytes ⟨a0, a1, opAr, sid⟩ =
      (CpcRawRec.mk a0 a1 opAr sid).toBytes := rfl
  rw [hraw, NodeRec.ofBytesLE?, CpcRawRec.ofBytesLE?_toBytes]
  rfl

/-- Convert `CpcStepHdr` to `Wire.StepHeader`. -/
@[expose] def CpcStepHdr.toWire (s : CpcStepHdr) : StepHeader :=
  StepHeader.ofRaw ⟨UInt32.ofBitVec s.opc_flags, UInt32.ofBitVec s.concl,
                    UInt32.ofBitVec s.n_prem, UInt32.ofBitVec s.n_arg⟩

theorem CpcStepHdr.toWire_toBytesLE (s : CpcStepHdr) :
    s.toWire.toBytesLE = s.toBytes := by
  rcases s with ⟨w0, w1, w2, w3⟩
  have hraw : CpcStepHdr.toBytes ⟨w0, w1, w2, w3⟩ = (CpcRawRec.mk w0 w1 w2 w3).toBytes := rfl
  rw [hraw, StepHeader.toBytesLE, CpcStepHdr.toWire, stepHeader_toRaw_ofRaw]
  exact CpcRawRec.toWire_toBytesLE ⟨w0, w1, w2, w3⟩

theorem CpcStepHdr.ofBytesLE?_toBytes (s : CpcStepHdr) :
    StepHeader.ofBytesLE? s.toBytes = some s.toWire := by
  rw [← s.toWire_toBytesLE, StepHeader.ofBytesLE?_toBytesLE]

/-- Convert `CpcScopeEntry` to `Wire.ScopeEntry`. -/
@[expose] def CpcScopeEntry.toWire (e : CpcScopeEntry) : ScopeEntry :=
  { hypTermId := UInt32.ofBitVec e.hyp_term_id
    startStep := UInt32.ofBitVec e.start_step }

theorem CpcScopeEntry.toWire_toBytesLE (e : CpcScopeEntry) :
    e.toWire.toBytesLE = e.toBytes := by
  rcases e with ⟨h, s⟩
  unfold CpcScopeEntry.toWire ScopeEntry.toBytesLE CpcScopeEntry.toBytes
  simp only [← int_toBytes4_eq_u32ToBytesLE]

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

theorem CpcProbHdr.toWire_toBytes (h : CpcProbHdr) :
    encodeChunks u32ToBytesLE h.toWire.toWords.toList = h.toBytes := by
  rcases h with ⟨m, v, ns, ny, nn, np, nl, na, nle, ndt, pb, rb, r0, r1, r2, r3⟩
  rw [encodeChunks_eq_spec]
  unfold CpcProbHdr.toWire ProbHeader.toWords CpcProbHdr.toBytes
  simp only [encodeChunksSpec, ← int_toBytes4_eq_u32ToBytesLE,
    List.append_nil, List.append_assoc]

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

theorem CpcCertHdr.toWire_toBytes (h : CpcCertHdr) :
    encodeChunks u32ToBytesLE h.toWire.toWords.toList = h.toBytes := by
  rcases h with ⟨m, v, ns, ny, nn, np, nl, nst, sw, md, sb, ab, r0, r1, r2, r3⟩
  rw [encodeChunks_eq_spec]
  unfold CpcCertHdr.toWire CertHeader.toWords CpcCertHdr.toBytes
  simp only [encodeChunksSpec, ← int_toBytes4_eq_u32ToBytesLE,
    List.append_nil, List.append_assoc]

/-- Convert `CpcRomHdr` to `Wire.RomHeader`. -/
@[expose] def CpcRomHdr.toWire (h : CpcRomHdr) : RomHeader :=
  { magic     := UInt32.ofBitVec h.magic
    version   := UInt32.ofBitVec h.version
    nRules    := UInt32.ofBitVec h.n_rules
    codeWords := UInt32.ofBitVec h.code_words }

theorem CpcRomHdr.toWire_toBytes (h : CpcRomHdr) :
    encodeChunks u32ToBytesLE h.toWire.toWords.toList = h.toBytes := by
  rcases h with ⟨m, v, nr, cw⟩
  rw [encodeChunks_eq_spec]
  unfold CpcRomHdr.toWire RomHeader.toWords CpcRomHdr.toBytes
  simp only [encodeChunksSpec, ← int_toBytes4_eq_u32ToBytesLE,
    List.append_nil, List.append_assoc]

end

end LeanQbe.T.Examples.Cpc.Src
