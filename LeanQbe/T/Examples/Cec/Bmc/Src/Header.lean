/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Flat
public import LeanQbe.T.Module
import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Header
import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.HeaderElab
import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
meta import LeanQbe.T.Examples.Cec.FrontDoor19.Src.Header
import LeanQbe.T.Examples.Cec.Witness.Src.Header
meta import LeanQbe.T.Examples.Cec.Witness.Src.Header
import LeanQbe.T.Frontend.C0.Elab

/-!
# AIGER 1.9 `k`-Step BMC C0 Header (`Cec/Bmc/Src/Header.lean`)

Defines `BmcDesc` (`48` bytes, `_Static_assert`ed) and `BmcCtx` (`48` bytes,
`_Static_assert`ed) via `c0_header! "cec_bmc_internal.h"` plus protocol constants.

Strictly data-pure (`0` proof/spec/lemma/ISA/Kissat/Kitten dependencies).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Bmc.Src

open LeanQbe.T
open LeanQbe.T.Frontend.C0

@[expose] public section

/-! ## 1. Protocol & Layout Constants -/

def bmcAccept : BitVec 64 := 20#64
def bmcSat : BitVec 64 := 10#64
def bmcReject : BitVec 64 := 0#64
def bmcDescBytes : Nat := 48
def bmcCtxBytes : Nat := 48

/-! ## 2. Shared C0 Internal Header (`c0_header! "cec_bmc_internal.h"`) -/

c0_header! "cec_bmc_internal.h" "
#define BMC_ACCEPT       20ULL
#define BMC_SAT          10ULL
#define BMC_REJECT       0ULL
#define BMC_DESC_BYTES   48ULL
#define BMC_CTX_BYTES    48ULL
#define BMC_MAX_NODES    0x04000000ULL
#define BMC_MAX_OUT      1048576ULL
#define BMC_CEC2_MAGIC   0x32434543u
#define BMC_CEC2_VERSION 2u

typedef struct {
  u64 aig_ptr;
  u64 aig_len;
  u64 work_ptr;
  u64 work_cap;
  u32 prop;
  u32 k;
  u64 _rsvd;
} BmcDesc;

_Static_assert(sizeof(BmcDesc) == 48, \"BmcDesc must be 48 bytes\");
_Static_assert(offsetof(BmcDesc, aig_ptr) == 0, \"BmcDesc.aig_ptr offset\");
_Static_assert(offsetof(BmcDesc, aig_len) == 8, \"BmcDesc.aig_len offset\");
_Static_assert(offsetof(BmcDesc, work_ptr) == 16, \"BmcDesc.work_ptr offset\");
_Static_assert(offsetof(BmcDesc, work_cap) == 24, \"BmcDesc.work_cap offset\");
_Static_assert(offsetof(BmcDesc, prop) == 32, \"BmcDesc.prop offset\");
_Static_assert(offsetof(BmcDesc, k) == 36, \"BmcDesc.k offset\");
_Static_assert(offsetof(BmcDesc, _rsvd) == 40, \"BmcDesc._rsvd offset\");

typedef struct {
  u64 lm0;
  u64 lm1;
  u64 gate0;
  u64 out0;
  u32 n_pi;
  u32 blk;
  u32 prop;
  u32 k;
} BmcCtx;

_Static_assert(sizeof(BmcCtx) == 48, \"BmcCtx must be 48 bytes\");
_Static_assert(offsetof(BmcCtx, lm0) == 0, \"BmcCtx.lm0 offset\");
_Static_assert(offsetof(BmcCtx, lm1) == 8, \"BmcCtx.lm1 offset\");
_Static_assert(offsetof(BmcCtx, gate0) == 16, \"BmcCtx.gate0 offset\");
_Static_assert(offsetof(BmcCtx, out0) == 24, \"BmcCtx.out0 offset\");
_Static_assert(offsetof(BmcCtx, n_pi) == 32, \"BmcCtx.n_pi offset\");
_Static_assert(offsetof(BmcCtx, blk) == 36, \"BmcCtx.blk offset\");
_Static_assert(offsetof(BmcCtx, prop) == 40, \"BmcCtx.prop offset\");
_Static_assert(offsetof(BmcCtx, k) == 44, \"BmcCtx.k offset\");
"

end

end LeanQbe.T.Examples.Cec.Bmc.Src
