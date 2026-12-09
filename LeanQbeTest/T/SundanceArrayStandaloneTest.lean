/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Sundance.Ref.Wire
import LeanQbe.T.Examples.Sundance.Ref.Corpus
import LeanQbe.T.Examples.Sundance.Spec.StepSoundArray
import LeanQbe.T.Examples.Sundance.Spec.Check.sc_check_array
import LeanQbe.T.Examples.Sundance.Check.Header
import LeanQbe.T.Examples.Sundance.Check.HeaderElab
import LeanQbe.T.Examples.Sundance.Check.Validate
import LeanQbe.T.Examples.Sundance.Check.RulesArray
import LeanQbe.T.Examples.Sundance.Proofs.Lib.ArrayBridges
import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRulesArray
import LeanQbe.T.Examples.Sundance.Src.Egraph
import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.PrintC
import LeanQbe.T.FlatInterp
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
meta import Lean
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbe.T.Examples.Sundance.Ref.Corpus
meta import LeanQbe.T.Examples.Sundance.Check.Header
meta import LeanQbe.T.Examples.Sundance.Check.HeaderElab
meta import LeanQbe.T.Examples.Sundance.Check.Validate
meta import LeanQbe.T.Examples.Sundance.Check.RulesArray
meta import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRulesArray
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ArrayTheory
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse

/-!
# Sundance `SUN-ROAD-11a` Standalone Theory-of-Arrays Test Suite (`SundanceArrayStandaloneTest`)

M6 leaf test (`0` `public import`, `0` Hub imports, `0` X64/Arm64 arch imports) verifying:
1. `#assert_std3` kernel axiom audits (`<= std3`, `0` unsafe) across L0 array soundness theorems
   (`StepSoundArray` / `ArrayBridges`), FrameCalc WP theorems & closed `sundanceArrayCheckModule_ok`
   (`HelpersRulesArray`), and C0++ solver well-formedness (`arrayTheoryModule_wf`).
2. Acyclicity, closedness (`0` externs, `0` exits), `<= 6` argument bounds, and `PrintC` C99
   code generation for both `sundanceArrayCheckMod` and `arrayTheoryModule`.
3. Positive acceptance (`rc = 1`) and fail-closed adversarial rejection (`rc = 0`) across all 4
   CPC Array opcodes (`0x00B0` `arraysReadOverWrite`, `0x00B1` `arraysReadOverWriteContra`,
   `0x00B2` `arraysReadOverWrite1` + `constArray` read collapse + `select`/`store`/`constArray`
   congruence, `0x00B3` `arraysExt`) over unit, `INLINE2` `OR`, `POOLED` `OR`, `IMPLIES`, and
   premise-discharged conclusion shapes, with `FlatInterp` == `FastInterp` (unfused & fused) parity.
4. End-to-end `ArrayTheoryEngine` + `Egraph` C0++ propagation (`ROW1`, `constArray`, congruence,
   `ROW2`, `ROW-contra`, `arraysExt` fixed-point on `store(a, i, select(a, i)) != a`, deduplication,
   and `arr_push_level` / `arr_backtrack`), cross-checking 100% of serialized `PROB` + `CERT` wire
   streams directly through verified `sundanceArrayCheckMod` (`rc = 1`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SundanceArrayStandaloneTest

open _root_.Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Ref.Corpus
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.RulesArray
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.Sundance.Proofs.Check
open LeanQbe.T.Examples.Sundance.Src

-- Architecture-isolation guard: M6 leaf test must import 0 X64/Arm64 modules!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SundanceArrayStandaloneTest leaked arch imports: {arch.toList}"

/-! ## 1. `#assert_std3` Kernel Axiom Audits (`<= std3`, `0` `sorry`/`unsafe`) -/

-- L0 Theory-of-Arrays soundness theorems (`StepSoundArray` + `ArrayBridges`)
#assert_std3 arraysReadOverWrite_sound
#assert_std3 arraysReadOverWriteContra_sound
#assert_std3 arraysReadOverWrite1_sound
#assert_std3 arraysConstRead_sound
#assert_std3 arraysExt_sound
#assert_std3 arraysSelectCong_sound
#assert_std3 arraysStoreCong_sound
#assert_std3 arraysConstCong_sound
#assert_std3 arrayRulePred_sound
#assert_std3 scCheckArraySpec_xfree

-- FrameCalc WP & closed `52`-function standalone `ModuleOk` (`HelpersRulesArray`)
#assert_std3 sc_check_array_wp
#assert_std3 rulesArray_tableImpl
#assert_std3 sundanceArrayCheckModule_ok

-- C0++ `ArrayTheoryEngine` well-formedness (`ArrayTheory`)
#assert_std3 array_theory_fns_wf
#assert_std3 arrayTheoryModule_wf

/-! ## 2. Structural, Acyclicity & `PrintC` Emission Guards -/

#guard sundanceArrayCheckMod.checkAcyclic == true
#guard sundanceArrayCheckMod.externs.isEmpty
#guard sundanceArrayCheckMod.exits.isEmpty
#guard (sundanceArrayCheckFns.map Fn.name).eraseDups.length == sundanceArrayCheckFns.length
#guard (RulesArray.fns.all fun f => f.as.length <= 6)
#guard (PrintC.ppTModule sundanceArrayCheckMod).isOk
#guard (PrintC.ppTHeader sundanceArrayCheckMod).isOk

#guard arrayTheoryModule.checkAcyclic == true
#guard arrayTheoryModule.externs.isEmpty
#guard arrayTheoryModule.exits.isEmpty
#guard (arrayTheoryModule.fns.map Fn.name).eraseDups.length == arrayTheoryModule.fns.length
#guard (array_theory_fns.all fun f => f.as.length <= 6)
#guard (PrintC.ppTModule arrayTheoryModule).isOk
#guard (PrintC.ppTHeader arrayTheoryModule).isOk

/-! ## 3. Standalone C0 Checker Harness (`sc_validate_*` + `sc_check_array`) -/

sundance_c0! standalone_array_driver "
#include \"sundance_check_internal.h\"

extern u64 sc_align8(u64 n);
extern u64 sc_rd32(u64 buf_ptr, u64 off);
extern u64 sc_prob_section_off(u64 prob_ptr, u64 sec_id);
extern u64 sc_cert_section_off(u64 cert_ptr, u64 sec_id);
extern u64 sc_validate_prob(u64 state_ptr, u64 prob_ptr, u64 prob_len);
extern u64 sc_validate_cert(u64 state_ptr, u64 cert_ptr, u64 cert_len);
extern u64 sc_check_array(u64 state_ptr, u64 step_idx);

u64 sc_standalone_init_state(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                             u64 work_ptr, u64 work_len) {
  if (work_len < SC_STATE_BYTES) { return 0ULL; }
  if (sc_validate_prob(work_ptr, prob_ptr, prob_len) == 0ULL) { return 0ULL; }
  if (sc_validate_cert(work_ptr, cert_ptr, cert_len) == 0ULL) { return 0ULL; }
  u64 n_pnodes = sc_rd32(prob_ptr, 16ULL);
  u64 n_nx = sc_rd32(cert_ptr, 16ULL);
  u64 n_steps = sc_rd32(cert_ptr, 28ULL);
  u64 max_depth = sc_rd32(cert_ptr, 36ULL);
  if (n_steps == 0ULL) { return 0ULL; }
  u64 fact_off = SC_STATE_BYTES;
  u64 scope_off = sc_align8(fact_off + n_steps * 4ULL);
  u64 lit_map_off = sc_align8(scope_off + max_depth * 8ULL);
  u64 sub_work_off = lit_map_off;
  if (sub_work_off > work_len) { return 0ULL; }
  u64 sub_work_len = ((work_len - sub_work_off) >> 3ULL) << 3ULL;
  SundanceCheckState *st = (SundanceCheckState *)work_ptr;
  st->prob_ptr = prob_ptr;
  st->prob_len = prob_len;
  st->cert_ptr = cert_ptr;
  st->cert_len = cert_len;
  st->work_ptr = work_ptr;
  st->work_len = work_len;
  st->n_prob_nodes = n_pnodes;
  st->n_cert_nodes = n_nx;
  st->n_steps = n_steps;
  st->max_depth = max_depth;
  st->fact_off = fact_off;
  st->scope_off = scope_off;
  st->lit_map_off = lit_map_off;
  st->sub_work_off = sub_work_off;
  st->sub_work_len = sub_work_len;
  st->cur_step = 0ULL;
  u32 *facts = (u32 *)(work_ptr + fact_off);
  u64 i = 0ULL;
  while (i < n_steps) {
    facts[i] = 0xFFFFFFFFu;
    i = i + 1ULL;
  }
  return 1ULL;
}

u64 sc_standalone_check_array_cert(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                                   u64 work_ptr, u64 work_len) {
  if (sc_standalone_init_state(prob_ptr, prob_len, cert_ptr, cert_len,
                               work_ptr, work_len) == 0ULL) {
    return 0ULL;
  }
  SundanceCheckState *st = (SundanceCheckState *)work_ptr;
  u32 *facts = (u32 *)(work_ptr + st->fact_off);
  u64 n_asserts = sc_rd32(prob_ptr, 28ULL);
  u64 assert_off = sc_prob_section_off(prob_ptr, 5ULL);
  u64 step_off = sc_cert_section_off(cert_ptr, 5ULL);
  u64 step_pos = 0ULL;
  u64 s = 0ULL;
  while (s < st->n_steps) {
    st->cur_step = s;
    u64 soff = step_off + step_pos * 4ULL;
    u64 w0 = sc_rd32(cert_ptr, soff);
    u64 opc = w0 & 0xFFFFULL;
    u64 concl = sc_rd32(cert_ptr, soff + 4ULL);
    u64 np = sc_rd32(cert_ptr, soff + 8ULL);
    u64 na = sc_rd32(cert_ptr, soff + 12ULL);
    u64 ok = 0ULL;
    if (opc == SC_STEP_ASSUME) {
      if (na >= 1ULL) {
        u64 aidx = sc_rd32(cert_ptr, soff + (4ULL + np) * 4ULL);
        if (aidx < n_asserts && sc_rd32(prob_ptr, assert_off + aidx * 4ULL) == concl) {
          ok = 1ULL;
        }
      }
    } else if (opc >= 0x00B0ULL && opc <= 0x00B3ULL) {
      ok = sc_check_array(work_ptr, s);
    }
    if (ok == 0ULL) { return 0ULL; }
    facts[s] = (u32)concl;
    step_pos = step_pos + 4ULL + np + na;
    s = s + 1ULL;
  }
  return 1ULL;
}

u64 sc_standalone_call_array_step0(u64 prob_ptr, u64 prob_len, u64 cert_ptr, u64 cert_len,
                                   u64 work_ptr, u64 work_len) {
  if (sc_standalone_init_state(prob_ptr, prob_len, cert_ptr, cert_len,
                               work_ptr, work_len) == 0ULL) {
    return 0ULL;
  }
  return sc_check_array(work_ptr, 0ULL);
}
"

private def standaloneArrayCheckTestMod : LeanQbe.T.Module :=
  { fns := sundanceArrayCheckFns ++ standalone_array_driver_fns, externs := [], exits := [] }

#guard standaloneArrayCheckTestMod.checkAcyclic == true
#guard standaloneArrayCheckTestMod.externs.isEmpty

/-! ## 4. Direct `RulesArray` (`0x00B0..0x00B3`) Positive & Adversarial Fixtures -/

private def toBA (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

/-- Rich `QF_AX` DAG exercising `arraySelect`, `arrayStore`, `arrayConst`, `arrayDeqDiff`,
unit / `INLINE2` `OR` / `POOLED` `OR` / `IMPLIES` / premise-discharged conclusions, and
malformed adversarial conclusions. -/
private def arrayTestProb : SundanceProb :=
  let sorts := #[
    mkSort 0 .bool,
    mkSort 1 .int,
    mkSort 2 .array 1 1
  ]
  let syms := #[
    mkSym 0 .funSym 0 2, -- 0: a : Array Int Int
    mkSym 1 .funSym 0 2, -- 1: b : Array Int Int
    mkSym 2 .funSym 0 2, -- 2: c : Array Int Int
    mkSym 3 .funSym 0 1, -- 3: i : Int
    mkSym 4 .funSym 0 1, -- 4: j : Int
    mkSym 5 .funSym 0 1, -- 5: v : Int
    mkSym 6 .funSym 0 1  -- 6: w : Int
  ]
  -- Pool slices:
  --  0..2  : store(a=0, i=3, v=5)
  --  3..5  : store(b=1, j=4, w=6)
  --  6..8  : POOLED OR [¬(a=b)=26, ¬(i=j)=24, select(a,i)=select(b,j)=32]
  --  9..12 : POOLED OR [¬(a=b)=26, ¬(i=j)=24, ¬(v=w)=28, store(a,i,v)=store(b,j,w)=33]
  -- 13..14 : POOLED OR [i=j=23, select(store(a,i,v),j)=select(a,j)=35]
  let pool := #[
    0, 3, 5,
    1, 4, 6,
    26, 24, 32,
    26, 24, 28, 33,
    23, 35
  ]
  let nodes := #[
    mkNode .symRef       .symRef  2 0 0,   -- 0: a
    mkNode .symRef       .symRef  2 1 0,   -- 1: b
    mkNode .symRef       .symRef  2 2 0,   -- 2: c
    mkNode .symRef       .symRef  1 3 0,   -- 3: i
    mkNode .symRef       .symRef  1 4 0,   -- 4: j
    mkNode .symRef       .symRef  1 5 0,   -- 5: v
    mkNode .symRef       .symRef  1 6 0,   -- 6: w
    mkNode .arrayStore   .pooled  2 0 3,   -- 7: st_aiv = store(a, i, v)
    mkNode .arrayStore   .pooled  2 3 3,   -- 8: st_bjw = store(b, j, w)
    mkNode .arrayConst   .inline1 2 5 0,   -- 9: cst_v = const(v)
    mkNode .arrayConst   .inline1 2 6 0,   -- 10: cst_w = const(w)
    mkNode .arraySelect  .inline2 1 7 3,   -- 11: select(st_aiv, i)
    mkNode .arraySelect  .inline2 1 7 4,   -- 12: select(st_aiv, j)
    mkNode .arraySelect  .inline2 1 0 3,   -- 13: select(a, i)
    mkNode .arraySelect  .inline2 1 0 4,   -- 14: select(a, j)
    mkNode .arraySelect  .inline2 1 1 4,   -- 15: select(b, j)
    mkNode .arraySelect  .inline2 1 9 3,   -- 16: select(cst_v, i)
    mkNode .arrayDeqDiff .inline2 1 0 1,   -- 17: diff_ab = arrayDeqDiff(a, b)
    mkNode .arrayDeqDiff .inline2 1 0 2,   -- 18: diff_ac = arrayDeqDiff(a, c)
    mkNode .arraySelect  .inline2 1 0 17,  -- 19: select(a, diff_ab)
    mkNode .arraySelect  .inline2 1 1 17,  -- 20: select(b, diff_ab)
    mkNode .arraySelect  .inline2 1 0 18,  -- 21: select(a, diff_ac)
    mkNode .arraySelect  .inline2 1 1 18,  -- 22: select(b, diff_ac)
    mkNode .eq           .inline2 0 3 4,   -- 23: i = j
    mkNode .not          .inline1 0 23 0,  -- 24: ¬(i = j)
    mkNode .eq           .inline2 0 0 1,   -- 25: a = b
    mkNode .not          .inline1 0 25 0,  -- 26: ¬(a = b)
    mkNode .eq           .inline2 0 5 6,   -- 27: v = w
    mkNode .not          .inline1 0 27 0,  -- 28: ¬(v = w)
    mkNode .eq           .inline2 0 11 5,  -- 29: select(st_aiv, i) = v
    mkNode .eq           .inline2 0 12 5,  -- 30: select(st_aiv, j) = v
    mkNode .eq           .inline2 0 16 5,  -- 31: select(cst_v, i) = v
    mkNode .eq           .inline2 0 13 15, -- 32: select(a, i) = select(b, j)
    mkNode .eq           .inline2 0 7 8,   -- 33: store(a, i, v) = store(b, j, w)
    mkNode .eq           .inline2 0 9 10,  -- 34: const(v) = const(w)
    mkNode .eq           .inline2 0 12 14, -- 35: select(st_aiv, j) = select(a, j)
    mkNode .not          .inline1 0 35 0,  -- 36: ¬(select(st_aiv, j) = select(a, j))
    mkNode .eq           .inline2 0 19 20, -- 37: select(a, diff_ab) = select(b, diff_ab)
    mkNode .not          .inline1 0 37 0,  -- 38: ¬(select(a, diff_ab) = select(b, diff_ab))
    mkNode .distinct     .inline2 0 19 20, -- 39: select(a, diff_ab) != select(b, diff_ab)
    mkNode .or           .inline2 0 24 30, -- 40: ¬(i = j) ∨ (select(st_aiv, j) = v)
    mkNode .implies      .inline2 0 23 30, -- 41: (i = j) → (select(st_aiv, j) = v)
    mkNode .or           .pooled  0 6 3,   -- 42: POOLED OR select congruence
    mkNode .or           .pooled  0 9 4,   -- 43: POOLED OR store congruence
    mkNode .or           .inline2 0 28 34, -- 44: ¬(v = w) ∨ (const(v) = const(w))
    mkNode .or           .inline2 0 23 35, -- 45: (i = j) ∨ (select(st_aiv, j) = select(a, j))
    mkNode .or           .pooled  0 13 2,  -- 46: POOLED OR ROW2
    mkNode .implies      .inline2 0 24 35, -- 47: ¬(i = j) → (select(st_aiv, j) = select(a, j))
    mkNode .or           .inline2 0 35 23, -- 48: (select(st_aiv, j) = select(a, j)) ∨ (i = j)
    mkNode .implies      .inline2 0 36 23, -- 49: ¬(select(st_aiv, j) = select(a, j)) → (i = j)
    mkNode .or           .inline2 0 25 38, -- 50: (a = b) ∨ ¬(select(a, diff_ab) = select(b, ...))
    mkNode .or           .inline2 0 25 39, -- 51: (a = b) ∨ (select(a, diff_ab) != select(b, ...))
    mkNode .implies      .inline2 0 26 38, -- 52: ¬(a = b) → ¬(select(a, diff_ab) = select(b, ...))
    mkNode .eq           .inline2 0 11 6,  -- 53: BAD select(st_aiv, i) = w
    mkNode .eq           .inline2 0 12 15, -- 54: BAD select(st_aiv, j) = select(b, j)
    mkNode .or           .inline2 0 23 54, -- 55: BAD (i = j) ∨ (select(st_aiv, j) = select(b, j))
    mkNode .eq           .inline2 0 19 22, -- 56: BAD select(a, diff_ab) = select(b, diff_ac)
    mkNode .not          .inline1 0 56 0,  -- 57: BAD ¬(select(a, diff_ab) = select(b, diff_ac))
    mkNode .or           .inline2 0 25 57, -- 58: BAD (a = b) ∨ ¬(... mismatched diff ...)
    mkNode .eq           .inline2 0 21 22, -- 59: BAD select(a, diff_ac) = select(b, diff_ac)
    mkNode .not          .inline1 0 59 0,  -- 60: BAD ¬(select(a, diff_ac) = select(b, diff_ac))
    mkNode .or           .inline2 0 25 60  -- 61: BAD (a = b) ∨ ¬(... diff(a, c) != diff(a, b) ...)
  ]
  -- asserts: [0: i = j (23), 1: ¬(i = j) (24), 2: ¬(sel_st_j = sel_a_j) (36), 3: ¬(a = b) (26)]
  mkSundanceProb sorts syms nodes pool #[] #[23, 24, 36, 26] #[]

private def mkArrayCert (steps : Array DecodedStep) : ByteArray :=
  toBA (encodeCertBytes (mkSundanceCert #[] #[] #[] #[] #[] steps [] 0 8192))

/-! ## 5. End-to-End `C0++` `ArrayTheoryEngine` + `Egraph` Scenarios -/

cpp0_decl! (wf := true, prune_inline := true) array_test_scens "
#include \"sundance_p1_3_array.hpp\"

namespace sundance {

static inline ArenaBump * init_test_arena(u8 * arena, u64 arena_cap) {
  if (arena_cap < 512ULL) { return nullptr; }
  u64 base = reinterpret_cast<u64>(arena);
  u64 hdr_off = (base == 0ULL) ? 16ULL : 0ULL;
  ArenaBump * ab = reinterpret_cast<ArenaBump *>(base + hdr_off);
  ab->base = base;
  ab->cap  = arena_cap;
  ab->used = hdr_off + sizeof(ArenaBump);
  return ab;
}

// Scenario 1: ROW1 (syntactic + congruent) + constArray read + select/store/const congruence
extern \"C\" u64 scen_arr_row1_const_cong(u8 * arena, u64 arena_cap,
                                          u8 * out_buf, u64 out_half) {
  ArenaBump * ab = init_test_arena(arena, arena_cap);
  if (ab == nullptr) { return 0ULL; }
  DagView * d = reinterpret_cast<DagView *>(ab->alloc_bytes(sizeof(DagView), 8ULL));
  Egraph * eg = reinterpret_cast<Egraph *>(ab->alloc_bytes(sizeof(Egraph), 8ULL));
  ArrayTheoryEngine * at =
    reinterpret_cast<ArrayTheoryEngine *>(ab->alloc_bytes(sizeof(ArrayTheoryEngine), 8ULL));
  if (d == nullptr || eg == nullptr || at == nullptr) { return 0ULL; }
  if (!dag_init(d, ab, 16u, 16u, 128u, 256u)) { return 0ULL; }
  if (!eg_init(eg, ab, 128u, 128u, 16u)) { return 0ULL; }
  if (!arr_init(at, ab, d, 64u, 16u)) { return 0ULL; }

  u32 int_s = dag_add_sort(d, SORT_INT, 0u, 0u);
  u32 arr_s = dag_add_sort(d, SORT_ARRAY, int_s, int_s);
  u32 sa = dag_add_sym(d, SYM_FUN, 0u, arr_s, nullptr);
  u32 sb = dag_add_sym(d, SYM_FUN, 0u, arr_s, nullptr);
  u32 si = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);
  u32 sj = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);
  u32 sv = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);
  u32 sw = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);

  u32 ta = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sa, 0u, arr_s);
  u32 tb = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sb, 0u, arr_s);
  u32 ti = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, si, 0u, int_s);
  u32 tj = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sj, 0u, int_s);
  u32 tv = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sv, 0u, int_s);
  u32 tw = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sw, 0u, int_s);

  u32 st1 = dag_mk_array_store(d, ta, ti, tv);
  u32 st2 = dag_mk_array_store(d, tb, tj, tw);
  u32 c1  = dag_mk_array_const(d, tv, arr_s);
  u32 c2  = dag_mk_array_const(d, tw, arr_s);
  u32 sel_st_i = dag_mk_array_select(d, st1, ti);
  u32 sel_st_j = dag_mk_array_select(d, st1, tj);
  u32 sel_c1_j = dag_mk_array_select(d, c1, tj);
  u32 sel_a_i  = dag_mk_array_select(d, ta, ti);
  u32 sel_b_j  = dag_mk_array_select(d, tb, tj);

  u32 ea = eg_import_dag_term(eg, d, ta);
  u32 eb = eg_import_dag_term(eg, d, tb);
  u32 ei = eg_import_dag_term(eg, d, ti);
  u32 ej = eg_import_dag_term(eg, d, tj);
  u32 ev = eg_import_dag_term(eg, d, tv);
  u32 ew = eg_import_dag_term(eg, d, tw);
  eg_import_dag_term(eg, d, st1);
  eg_import_dag_term(eg, d, st2);
  eg_import_dag_term(eg, d, c1);
  eg_import_dag_term(eg, d, c2);
  eg_import_dag_term(eg, d, sel_st_i);
  eg_import_dag_term(eg, d, sel_st_j);
  eg_import_dag_term(eg, d, sel_c1_j);
  eg_import_dag_term(eg, d, sel_a_i);
  eg_import_dag_term(eg, d, sel_b_j);

  if (!eg_assert_equal(eg, ea, eb, 1)) { return 0ULL; }
  if (!eg_assert_equal(eg, ei, ej, 2)) { return 0ULL; }
  if (!eg_assert_equal(eg, ev, ew, 3)) { return 0ULL; }

  u32 emitted = arr_propagate_all(at, eg);
  if (emitted == 0u) { return 0ULL; }
  if (at->stat_row1 < 2ULL || at->stat_const_read < 1ULL || at->stat_cong < 3ULL) {
    return 0ULL;
  }
  // Deduplication invariant: re-running saturation at fixed point emits 0 duplicate lemmas!
  if (arr_propagate_all(at, eg) != 0u) { return 0ULL; }

  u64 plen = arr_serialize_prob_bytes(d, nullptr, 0u, out_buf, out_half);
  u64 clen = arr_serialize_cert_bytes(at, nullptr, 0u, out_buf + out_half, out_half);
  if (plen == 0ULL || clen == 0ULL) { return 0ULL; }
  return (clen << 32ULL) | plen;
}

// Scenario 2: ROW2 index-split (0x00B0) + active E-graph disequality ROW-contra (0x00B1)
extern \"C\" u64 scen_arr_row2_and_contra(u8 * arena, u64 arena_cap,
                                          u8 * out_buf, u64 out_half) {
  ArenaBump * ab = init_test_arena(arena, arena_cap);
  if (ab == nullptr) { return 0ULL; }
  DagView * d = reinterpret_cast<DagView *>(ab->alloc_bytes(sizeof(DagView), 8ULL));
  Egraph * eg = reinterpret_cast<Egraph *>(ab->alloc_bytes(sizeof(Egraph), 8ULL));
  ArrayTheoryEngine * at =
    reinterpret_cast<ArrayTheoryEngine *>(ab->alloc_bytes(sizeof(ArrayTheoryEngine), 8ULL));
  if (d == nullptr || eg == nullptr || at == nullptr) { return 0ULL; }
  if (!dag_init(d, ab, 16u, 16u, 128u, 256u)) { return 0ULL; }
  if (!eg_init(eg, ab, 128u, 128u, 16u)) { return 0ULL; }
  if (!arr_init(at, ab, d, 64u, 16u)) { return 0ULL; }

  u32 int_s = dag_add_sort(d, SORT_INT, 0u, 0u);
  u32 arr_s = dag_add_sort(d, SORT_ARRAY, int_s, int_s);
  u32 sa = dag_add_sym(d, SYM_FUN, 0u, arr_s, nullptr);
  u32 si = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);
  u32 sj = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);
  u32 sk = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);
  u32 sv = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);

  u32 ta = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sa, 0u, arr_s);
  u32 ti = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, si, 0u, int_s);
  u32 tj = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sj, 0u, int_s);
  u32 tk = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sk, 0u, int_s);
  u32 tv = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sv, 0u, int_s);

  u32 st = dag_mk_array_store(d, ta, ti, tv);
  u32 sel_w = dag_mk_array_select(d, st, tj);
  u32 sel_r = dag_mk_array_select(d, ta, tj);
  u32 sel_wk = dag_mk_array_select(d, st, tk);

  u32 ew = eg_import_dag_term(eg, d, sel_w);
  u32 er = eg_import_dag_term(eg, d, sel_r);
  eg_import_dag_term(eg, d, sel_wk);
  if (!eg_assert_disequal(eg, ew, er, 1)) { return 0ULL; }

  u32 emitted = arr_propagate_all(at, eg);
  if (emitted == 0u) { return 0ULL; }
  if (at->stat_row_contra < 1ULL || at->stat_row2 < 1ULL) { return 0ULL; }
  if (arr_propagate_all(at, eg) != 0u) { return 0ULL; }

  u64 plen = arr_serialize_prob_bytes(d, nullptr, 0u, out_buf, out_half);
  u64 clen = arr_serialize_cert_bytes(at, nullptr, 0u, out_buf + out_half, out_half);
  if (plen == 0ULL || clen == 0ULL) { return 0ULL; }
  return (clen << 32ULL) | plen;
}

// Scenario 3: Push/Backtrack + Extensionality (0x00B3) on store(a, i, select(a, i)) != a
extern \"C\" u64 scen_arr_ext_and_backtrack(u8 * arena, u64 arena_cap,
                                            u8 * out_buf, u64 out_half) {
  ArenaBump * ab = init_test_arena(arena, arena_cap);
  if (ab == nullptr) { return 0ULL; }
  DagView * d = reinterpret_cast<DagView *>(ab->alloc_bytes(sizeof(DagView), 8ULL));
  Egraph * eg = reinterpret_cast<Egraph *>(ab->alloc_bytes(sizeof(Egraph), 8ULL));
  ArrayTheoryEngine * at =
    reinterpret_cast<ArrayTheoryEngine *>(ab->alloc_bytes(sizeof(ArrayTheoryEngine), 8ULL));
  if (d == nullptr || eg == nullptr || at == nullptr) { return 0ULL; }
  if (!dag_init(d, ab, 16u, 16u, 128u, 256u)) { return 0ULL; }
  if (!eg_init(eg, ab, 128u, 128u, 16u)) { return 0ULL; }
  if (!arr_init(at, ab, d, 64u, 16u)) { return 0ULL; }

  u32 int_s = dag_add_sort(d, SORT_INT, 0u, 0u);
  u32 arr_s = dag_add_sort(d, SORT_ARRAY, int_s, int_s);
  u32 sa = dag_add_sym(d, SYM_FUN, 0u, arr_s, nullptr);
  u32 sb = dag_add_sym(d, SYM_FUN, 0u, arr_s, nullptr);
  u32 sc = dag_add_sym(d, SYM_FUN, 0u, arr_s, nullptr);
  u32 si = dag_add_sym(d, SYM_FUN, 0u, int_s, nullptr);

  u32 ta = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sa, 0u, arr_s);
  u32 tb = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sb, 0u, arr_s);
  u32 tc = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, sc, 0u, arr_s);
  u32 ti = dag_mk_node(d, OP_SYM_REF, AR_SYM_REF, si, 0u, int_s);

  u32 sel_ai = dag_mk_array_select(d, ta, ti);
  u32 wself  = dag_mk_array_store(d, ta, ti, sel_ai);
  u32 sel_wi = dag_mk_array_select(d, wself, ti);
  eg_import_dag_term(eg, d, ta);
  eg_import_dag_term(eg, d, tb);
  eg_import_dag_term(eg, d, tc);
  eg_import_dag_term(eg, d, wself);
  eg_import_dag_term(eg, d, sel_wi);

  // Test O(1) push/backtrack rollback of transient disequality b != c
  if (!eg_push_level(eg) || !arr_push_level(at)) { return 0ULL; }
  if (!arr_notify_diseq(at, eg, tb, tc, 10)) { return 0ULL; }
  if (at->n_diseqs != 1u || at->decision_level != 1u) { return 0ULL; }
  arr_backtrack(at, 0u);
  eg_backtrack(eg, 0u);
  if (at->n_diseqs != 0u || at->decision_level != 0u) { return 0ULL; }

  // Assert wself != a at level 0 -> triggers arraysExt (0x00B3) + ROW1 (0x00B2) + ROW2 (0x00B0)
  if (!arr_notify_diseq(at, eg, wself, ta, 11)) { return 0ULL; }
  u32 r1 = arr_propagate_all(at, eg);
  u32 r2 = arr_propagate_all(at, eg);
  if (r1 + r2 == 0u) { return 0ULL; }
  if (at->stat_ext != 1ULL || at->stat_row1 < 1ULL || at->stat_row2 < 1ULL) { return 0ULL; }
  if (arr_propagate_all(at, eg) != 0u) { return 0ULL; }

  u32 neq_wa = dag_mk_neq_node(d, wself, ta);
  at->scr_lits[0u] = neq_wa;
  u64 plen = arr_serialize_prob_bytes(d, at->scr_lits, 1u, out_buf, out_half);
  u64 clen = arr_serialize_cert_bytes(at, at->scr_lits, 1u, out_buf + out_half, out_half);
  if (plen == 0ULL || clen == 0ULL) { return 0ULL; }
  return (clen << 32ULL) | plen;
}

} // namespace sundance
"

private def arrayTheoryTestMod : LeanQbe.T.Module :=
  { fns := arrayTheoryModule.fns ++ array_test_scens_fns, externs := [], exits := [] }

#guard arrayTheoryTestMod.checkAcyclic == true
#guard arrayTheoryTestMod.externs.isEmpty

/-! ## 6. Multi-Engine Execution Helpers (`FlatInterp` & `FastInterp` Unfused + Fused) -/

private def extractMemBytes (m : Mem 64) (base len : Nat) : ByteArray := Id.run do
  let mut ba := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    let b := (m.get? (BitVec.ofNat 64 (base + i))).getD 0
    ba := ba.push b
  return ba

private def runStandaloneCheckAllEngines (entryFn : Sym) (probBA certBA : ByteArray)
    (workLen : Nat := 16384) : IO UInt64 := do
  let pBase : Nat := 0x1000
  let cBase : Nat := pBase + probBA.size + 64
  let wBase : Nat := cBase + certBA.size + 64
  let totalMem := wBase + workLen + 64
  let mut memArr : Array UInt8 := Array.replicate totalMem 0
  for i in [0:probBA.size] do
    memArr := memArr.set! (pBase + i) (probBA.get! i)
  for i in [0:certBA.size] do
    memArr := memArr.set! (cBase + i) (certBA.get! i)
  let m0 : Mem 64 := memArr.toList.At 0#64
  let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
    (BitVec.ofNat 64 pBase, BitVec.ofNat 64 probBA.size,
     BitVec.ofNat 64 cBase, BitVec.ofNat 64 certBA.size,
     BitVec.ofNat 64 wBase, BitVec.ofNat 64 workLen, ())
  let rcFlat ← match interpModule standaloneArrayCheckTestMod 2000000 entryFn
      [i64, i64, i64, i64, i64, i64] [i64] args m0 with
    | .ok (r, ()) _ => pure r.toNat.toUInt64
    | _ => throw (IO.userError s!"{entryFn}: FlatInterp failed")
  let prog0 ← match FastInterp.compile standaloneArrayCheckTestMod with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile checkMod failed: {repr e}")
  let argsList : List UInt64 :=
    [pBase.toUInt64, probBA.size.toUInt64, cBase.toUInt64, certBA.size.toUInt64,
     wBase.toUInt64, workLen.toUInt64]
  for fused in [false, true] do
    let prog := if fused then FastInterp.fuse prog0 else prog0
    match FastInterp.AVM.run prog 2000000 (FastInterp.AVM.init prog entryFn argsList m0) with
    | .done [rcFi] _ =>
      unless rcFi == rcFlat do
        throw (IO.userError s!"{entryFn}: Flat ({rcFlat}) != Fast fused={fused} ({rcFi})")
    | _ => throw (IO.userError s!"{entryFn}: FastInterp fused={fused} failed")
  return rcFlat

private def runTheoryScenFlat (fn : Sym) (arenaCap outHalf : Nat) :
    IO (UInt64 × ByteArray × ByteArray) := do
  let outBase := arenaCap + 64
  let m0 : Mem 64 := (List.replicate (outBase + 2 * outHalf + 64) (0 : UInt8)).At 0#64
  let args : Tup Val [i64, i64, i64, i64] :=
    (0#64, BitVec.ofNat 64 arenaCap, BitVec.ofNat 64 outBase, BitVec.ofNat 64 outHalf, ())
  match interpModule arrayTheoryTestMod 4000000 fn [i64, i64, i64, i64] [i64] args m0 with
  | .ok (r, ()) m' =>
    let rv := r.toNat.toUInt64
    let plen := (rv &&& 0xFFFFFFFF).toNat
    let clen := (rv >>> 32).toNat
    pure (rv, extractMemBytes m' outBase plen, extractMemBytes m' (outBase + outHalf) clen)
  | _ => throw (IO.userError s!"{fn}: FlatInterp failed")

private def runTheoryScenFast (fused : Bool) (fn : Sym) (arenaCap outHalf : Nat) :
    IO (UInt64 × ByteArray × ByteArray) := do
  let prog0 ← match FastInterp.compile arrayTheoryTestMod with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile arrayTheoryTestMod: {repr e}")
  let prog := if fused then FastInterp.fuse prog0 else prog0
  let outBase := arenaCap + 64
  let m0 : Mem 64 := (List.replicate (outBase + 2 * outHalf + 64) (0 : UInt8)).At 0#64
  let initSt := FastInterp.AVM.init prog fn
    [0, arenaCap.toUInt64, outBase.toUInt64, outHalf.toUInt64] m0
  match FastInterp.AVM.run prog 4000000 initSt with
  | .done [rv] m' =>
    let plen := (rv &&& 0xFFFFFFFF).toNat
    let clen := (rv >>> 32).toNat
    pure (rv, extractMemBytes m' outBase plen, extractMemBytes m' (outBase + outHalf) clen)
  | _ => throw (IO.userError s!"{fn}: FastInterp fused={fused} failed")

/-! ## 7. Execute All Direct Checker & End-to-End `ArrayTheoryEngine` Cross-Checks -/

#eval show IO Unit from do
  let probBA := toBA (encodeProbBytes arrayTestProb)
  let checkerCases : Array (String × Sym × ByteArray × UInt64) := #[
    -- Positive 0x00B2 (`arraysReadOverWrite1` + `constArray` + congruence)
    ("row1_unit", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 29], 1),
    ("row1_congruent_or2", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 40], 1),
    ("row1_congruent_implies", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 41], 1),
    ("row1_premise_discharged", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .assume 23 #[] #[0], mkStep .arraysReadOverWrite1 30 #[0]], 1),
    ("const_array_read", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 31], 1),
    ("select_cong_pooled_or", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 42], 1),
    ("store_cong_pooled_or", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 43], 1),
    ("const_cong_or2", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 44], 1),
    -- Positive 0x00B0 (`arraysReadOverWrite` ROW2)
    ("row2_inline2_or", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite 45], 1),
    ("row2_pooled_or", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite 46], 1),
    ("row2_implies", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite 47], 1),
    ("row2_premise_discharged", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .assume 24 #[] #[1], mkStep .arraysReadOverWrite 35 #[0]], 1),
    -- Positive 0x00B1 (`arraysReadOverWriteContra`)
    ("row_contra_or2", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWriteContra 48], 1),
    ("row_contra_implies", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWriteContra 49], 1),
    ("row_contra_premise", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .assume 36 #[] #[2], mkStep .arraysReadOverWriteContra 23 #[0]], 1),
    -- Positive 0x00B3 (`arraysExt`)
    ("ext_or2", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysExt 50], 1),
    ("ext_distinct_or2", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysExt 51], 1),
    ("ext_implies", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysExt 52], 1),
    ("ext_premise", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .assume 26 #[] #[3], mkStep .arraysExt 38 #[0]], 1),
    -- Negative fail-closed adversarial rejections (`expectedRc = 0`)
    ("bad_row1_missing_idx_eq", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 30], 0),
    ("bad_row1_wrong_val", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 53], 0),
    ("bad_row2_wrong_base", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite 55], 0),
    ("bad_row2_missing_idx_guard", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite 35], 0),
    ("bad_ext_mismatched_k", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysExt 58], 0),
    ("bad_ext_wrong_diff_args", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysExt 61], 0),
    ("bad_nonzero_flags", "sc_standalone_check_array_cert",
      mkArrayCert #[mkStep .arraysReadOverWrite1 29 #[] #[] 1], 0),
    ("bad_non_array_opcode_direct", "sc_standalone_call_array_step0",
      mkArrayCert #[mkStep .dtClash 29], 0)
  ]
  for (label, entryFn, certBA, expRc) in checkerCases do
    let got ← runStandaloneCheckAllEngines entryFn probBA certBA
    unless got == expRc do
      throw (IO.userError s!"checker case '{label}': got rc={got}, expected {expRc}")

  -- End-to-end C0++ ArrayTheoryEngine + Egraph -> wire PROB/CERT -> verified C0 checker == 1!
  let arenaCap := 196608
  let outHalf  := 8192
  for scenFn in ["scen_arr_row1_const_cong",
                 "scen_arr_row2_and_contra",
                 "scen_arr_ext_and_backtrack"] do
    let (rvFlat, pFlat, cFlat) ← runTheoryScenFlat scenFn arenaCap outHalf
    let (rvFiU,  pFiU,  cFiU)  ← runTheoryScenFast false scenFn arenaCap outHalf
    let (rvFiF,  pFiF,  cFiF)  ← runTheoryScenFast true  scenFn arenaCap outHalf
    unless rvFlat != 0 && rvFlat == rvFiU && rvFlat == rvFiF do
      throw (IO.userError s!"{scenFn}: return mismatch Flat={rvFlat} FiU={rvFiU} FiF={rvFiF}")
    unless pFlat.size >= 64 && cFlat.size >= 64 do
      throw (IO.userError s!"{scenFn}: unexpected wire sizes prob={pFlat.size} cert={cFlat.size}")
    unless pFlat.data == pFiU.data && pFlat.data == pFiF.data &&
           cFlat.data == cFiU.data && cFlat.data == cFiF.data do
      throw (IO.userError s!"{scenFn}: PROB/CERT byte-stream parity mismatch across engines!")
    let checkRc ← runStandaloneCheckAllEngines "sc_standalone_check_array_cert" pFlat cFlat
    unless checkRc == 1 do
      throw (IO.userError s!"{scenFn}: verified sundanceArrayCheckMod rejected emitted CERT!")

end LeanQbeTest.T.SundanceArrayStandaloneTest
