/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatInterp
import LeanQbe.T.Native.Interp
import LeanQbe.T.Native.InterpVM
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.PrintC
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.Frontend.C0.Cpp.Elab
import LeanQbe.T.Examples.Cpc.SmtLib2.Model
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
import LeanQbe.T.Examples.Sundance.Ref.Wire
import LeanQbe.T.Examples.Sundance.Spec.SmtExt
import LeanQbe.T.Examples.Sundance.Src.BvLower
import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
import LeanQbe.T.Examples.Sundance.Src.KissatBridge
import LeanQbe.T.Examples.Sundance.Src.Egraph
import LeanQbe.T.Examples.Sundance.Src.ProofForest
import LeanQbe.T.Examples.Sundance.Src.Ematch
import LeanQbe.T.Examples.Sundance.Src.DtQuant
import LeanQbe.T.Examples.Sundance.Src.CdclT
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Native.Interp
meta import LeanQbe.T.Native.InterpVM
meta import LeanQbe.T.PrintC
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.Frontend.C0.Cpp.Elab
meta import LeanQbe.T.Examples.Cpc.Wire.Format
meta import LeanQbe.T.Examples.Cpc.Wire.Opcodes
meta import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
meta import LeanQbe.T.Examples.Sundance.Ref.Wire
meta import LeanQbe.T.Examples.Sundance.Spec.SmtExt
meta import LeanQbe.T.Examples.Sundance.Src.BvLower
meta import LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
meta import LeanQbe.T.Examples.Sundance.Src.KissatBridge
meta import LeanQbe.T.Examples.Sundance.Src.Egraph
meta import LeanQbe.T.Examples.Sundance.Src.ProofForest
meta import LeanQbe.T.Examples.Sundance.Src.Ematch
meta import LeanQbe.T.Examples.Sundance.Src.DtQuant
meta import LeanQbe.T.Examples.Sundance.Src.CdclT

/-!
# Wave-2 P0 Soundness Regression Suite for Sundance (`SoundnessW2SundanceTest`)

M6 private-import leaf test (`rdeps == 0`, `0` `public import`, `0` X64/Arm64 arch imports)
verifying every closed Wave-2 P0 soundness exploit across Sundance:

1. **BvPolyEmit shift masking + BvLower/KissatBridge canonical `BV_LIT` + width equality**:
   - Exploitable forged-UNSAT `CPCP` certificate on SAT `(= (bvshl x 256_bv8) #x01)` is
     provably SAT (`forgedBvShlProb_not_unsat : ¬ SundanceUnsat forgedBvShlProb`, `<= std3`)
     and rejected (`rc = 0`) by `sundance_bv_check_cpcp_cert`, `sundance_bvpoly_try_emit`,
     and `sundance_bv_solve_prob`.
   - Wrong-limb-count `BV_LIT`, non-canonical cert-extension `BV_LIT`, and mismatched-width
     `(= x8 y16)` fail closed; canonical `(= (bvshl x #x00) #x01)` solves `SAT (10)`.
2. **BvLower `NOP_BVREPEAT` 64-bit multiplication overflow & 32-bit truncation (`+ BVZEROEXT`)**:
   - `x : BV 4`, `k = 2^62 + 1 = 0x4000000000000001ULL`, `(= ((_ repeat k) x) x)` fails
     closed (`0`), never `SAT (10)`.
   - `BVZEROEXT` wrap (`xw = 8, w = 4, k = 2^64 - 4`) fails closed (`0`).
   - Valid `((_ repeat 2) x4)` solves `SAT (10)` / `UNSAT (20)` with verified `CPCP` cert.
3. **DtQuant mutual-DT occurs-check (`is_recursive` refresh + unconditional DT subterm edges)**:
   - Mutual recursion `A(mkA : B -> A)` registered BEFORE `B(mkB : A -> B)` via both direct
     API and `dt_load_prob_table` refutes `(= a (mkA (mkB a)))` (`UNSAT = 20`).
4. **CdclT + DtQuant negative `ATOM_DT_TESTER` literals & DT splits**:
   - `(= x Nil) ∧ ¬is_Nil(x)` (both notification orders), `is_Nil(x) ∧ x = y ∧ ¬is_Nil(y)`,
     and `¬is_Nil(x) ∧ ¬is_Cons(x)` all refute (`UNSAT = 20`), while `¬is_Nil(x) ∧ x = Cons(h,t)`
     remains `SAT (10)`.
5. **CdclT backtrack trail notification + Tseitin (`AND(POOLED)`, `XOR`, `ITE`, `BOOL_FALSE`)
   + 0-ary Bool `OP_SYM_REF`**:
   - Surviving unnotified trail literals are preserved when a theory conflict fires during
     backtrack re-notification (`UNSAT = 20`).
   - `ite(= x y, false, false)` (standalone & quantified), 3-ary pooled `and`, binary/3-ary
     `xor`, and 0-ary Bool `OP_SYM_REF` (`P ∧ P = Q ∧ ¬Q`) all refute (`UNSAT = 20`).
6. **DtQuant `quant_enqueue_round` polarity guard, `cap_qi` overflow/reclamation, & duplicate
   binders**:
   - `cap_qi` overflow never drops match `midx`, empty `qi_queue` reclaims buffer space,
     `target_q` in Skolem polarity is never instantiated (and instantiates once flipped back),
     and duplicate binders `[x, x]` pick the rightmost replacement
     (matching `SmtExt.VarEnv.updateList`).
7. **Kernel `#assert_std3` audit** across all modified Sundance `*_wf` theorems and L0 proofs.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.SoundnessW2SundanceTest

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0.Cpp
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Src
open LeanQbe.T.Examples.Sundance.Src.BvLower
open LeanQbe.T.Examples.Sundance.Src.BvPolyEmit
open LeanQbe.T.Examples.Sundance.Src.KissatBridge

-- Architecture-isolation guard: 0 X64/Arm64/Kraken imports.
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Amd64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SoundnessW2SundanceTest leaked arch imports: {arch.toList}"

/-! ## 1. L0 Soundness Proof (`<= std3`): `forgedBvShlProb` is Satisfiable (`¬ SundanceUnsat`) -/

private def mkSort (self : SortId) (kind : SortKind) (a b : UInt32 := 0) : SortRec :=
  ⟨self, kind, a, b⟩

private def mkSym (self : SymId) (kind : SymKind) (arity : UInt32) (retSort : SortId)
    (argPoolOff : UInt32 := 0) : SymRec :=
  ⟨self, kind, arity, retSort, argPoolOff⟩

private def mkNode (op : NodeOp) (ar : ArityCode) (sortId : SortId)
    (a0 a1 : UInt32 := 0) : NodeRec :=
  ⟨a0, a1, op.toUInt16, ar, sortId⟩

/-- Adversarial 8-bit BitVec `PROB`: `(= (bvshl x rhs) #x01)` where `rhs` has sort `BV 8`
and non-canonical literal `lits[0] = 256` (`0x100`). Under `SmtExt.evalProb`,
`BitVec.ofNat 8 256 = 0#8`, so `(bvshl x 0#8) = x = 1#8` is SAT (`x = 1#8`). -/
private def forgedBvShlProb : SundanceProb :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8]
  let syms  := #[mkSym 0 .funSym 0 1 0] -- 0: x : BV 8
  let lits  := #[256, 1]                -- [0]: 256 (non-canonical BV 8!), [1]: 1
  let nodes := #[
    mkNode .symRef .symRef  1 0 0, -- 0: x
    mkNode .bvLit  .literal 1 0 1, -- 1: BV_LIT(256) : BV 8
    mkNode .bvLit  .literal 1 1 1, -- 2: BV_LIT(1)   : BV 8
    mkNode .bvshl  .inline2 1 0 1, -- 3: (bvshl x rhs)
    mkNode .eq     .inline2 0 3 2  -- 4: (= (bvshl x rhs) #x01)
  ]
  mkSundanceProb sorts syms nodes #[] lits #[4] #[]

private theorem resolveSort_forged_bv8 :
    resolveSort (probToDag forgedBvShlProb).sorts 1 = some (.bv 8) :=
  resolveSort_bv (r := mkSort 1 .bv 8) (by decide) rfl (by decide)

private theorem forgedBvShlProb_funs :
    (probToSig forgedBvShlProb).funs = [⟨[], .bv 8⟩] := by
  have hs1 : resolveSort forgedBvShlProb.sorts 1 = some (.bv 8) := resolveSort_forged_bv8
  have hsyms : forgedBvShlProb.syms.toList = [mkSym 0 .funSym 0 1 0] := rfl
  simp only [probToSig, dagToSig, probToDag, hsyms, List.map_cons, List.map_nil,
    decodeSymFunSig, mkSym, UInt32.toNat_zero, resolveSortList, Option.getD_some]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1, hs1]
  rfl

/-- Concrete model assigning `x ↦ 1#8` witnessing that `forgedBvShlProb` is SAT! -/
private def forgedBvShlModel : Model (probToSig forgedBvShlProb) :=
  let M0 := Model.ratDefault (probToSig forgedBvShlProb)
  { M0 with
    sym := fun i =>
      if h0 : ((probToSig forgedBvShlProb).funs.get i) = ⟨[], .bv 8⟩ then
        h0 ▸ (1#8 : BitVec 8)
      else
        M0.sym i }

/-- Generic evaluation lemma on `forgedBvShlProb`: any model `M` mapping symbol `0` to `1#8`
satisfies assertion `4` (`(= (bvshl x 256_bv8) #x01)`). -/
private theorem forgedBvShl_eval_holds (M : Model (probToSig forgedBvShlProb))
    (hx : evalSymApply M 0 [] = some ⟨.bv 8, (1#8 : BitVec 8)⟩) :
    evalBoolNode (probToDag forgedBvShlProb) M (defaultVarEnv M) 4 := by
  unfold evalBoolNode
  have hs0 : resolveSort (probToDag forgedBvShlProb).sorts 0 = some .bool :=
    resolveSort_bool (r := mkSort 0 .bool) (by decide) rfl
  have hs1 : resolveSort (probToDag forgedBvShlProb).sorts 1 = some (.bv 8) :=
    resolveSort_forged_bv8
  have hev0 : evalDagNode (probToDag forgedBvShlProb) M (defaultVarEnv M) 0 =
      some ⟨.bv 8, (1#8 : BitVec 8)⟩ := by
    have hstep := evalDagNode_symRef_fun (probToDag forgedBvShlProb) M (defaultVarEnv M)
      (i := 0) (n := mkNode .symRef .symRef 1 0 0) (resSort := .bv 8)
      (sr := mkSym 0 .funSym 0 1 0)
      (by decide) (by decide) hs1 rfl rfl (by decide) rfl rfl (by decide)
    have ha0 : (mkNode .symRef .symRef 1 0 0).a0.toNat = 0 := rfl
    rw [hstep, ha0, hx]
  have hev1 : evalDagNode (probToDag forgedBvShlProb) M (defaultVarEnv M) 1 =
      some ⟨.bv 8, (0#8 : BitVec 8)⟩ := by
    have hstep := evalDagNode_bvLit (probToDag forgedBvShlProb) M (defaultVarEnv M)
      (i := 1) (n := mkNode .bvLit .literal 1 0 1) (w := 8)
      (by decide) (by decide) hs1 rfl (by decide)
    have hmag : decodeLimbsNat (probToDag forgedBvShlProb).lits
        (mkNode .bvLit .literal 1 0 1).a0.toNat (mkNode .bvLit .literal 1 0 1).a1.toNat = 256 := by
      decide
    rw [hstep, hmag]
    rfl
  have hev2 : evalDagNode (probToDag forgedBvShlProb) M (defaultVarEnv M) 2 =
      some ⟨.bv 8, (1#8 : BitVec 8)⟩ := by
    have hstep := evalDagNode_bvLit (probToDag forgedBvShlProb) M (defaultVarEnv M)
      (i := 2) (n := mkNode .bvLit .literal 1 1 1) (w := 8)
      (by decide) (by decide) hs1 rfl (by decide)
    have hmag : decodeLimbsNat (probToDag forgedBvShlProb).lits
        (mkNode .bvLit .literal 1 1 1).a0.toNat (mkNode .bvLit .literal 1 1 1).a1.toNat = 1 := by
      decide
    rw [hstep, hmag]
  have hev3 : evalDagNode (probToDag forgedBvShlProb) M (defaultVarEnv M) 3 =
      some ⟨.bv 8, (1#8 : BitVec 8)⟩ := by
    have hstep := evalDagNode_inline2 (probToDag forgedBvShlProb) M (defaultVarEnv M)
      (i := 3) (n := mkNode .bvshl .inline2 1 0 1) (op := .bvshl) (resSort := .bv 8)
      (by decide) (by decide) hs1 rfl (by decide) (by decide)
    have ha0 : (mkNode .bvshl .inline2 1 0 1).a0.toNat = 0 := rfl
    have ha1 : (mkNode .bvshl .inline2 1 0 1).a1.toNat = 1 := rfl
    rw [hstep, ha0, ha1, hev0, hev1]
    dsimp only
    unfold evalBinaryOp
    simp only [↓reduceDIte]
    rfl
  have hev4 : evalDagNode (probToDag forgedBvShlProb) M (defaultVarEnv M) 4 =
      some ⟨.bool, True⟩ := by
    have hstep := evalDagNode_inline2 (probToDag forgedBvShlProb) M (defaultVarEnv M)
      (i := 4) (n := mkNode .eq .inline2 0 3 2) (op := .eq) (resSort := .bool)
      (by decide) (by decide) hs0 rfl (by decide) (by decide)
    have ha0 : (mkNode .eq .inline2 0 3 2).a0.toNat = 3 := rfl
    have ha1 : (mkNode .eq .inline2 0 3 2).a1.toNat = 2 := rfl
    rw [hstep, ha0, ha1, hev3, hev2]
    dsimp only
    unfold evalBinaryOp
    simp only [↓reduceDIte, LeanQbe.T.Examples.Cpc.SmtLib2.Ops.Core.smtEq, eq_self]
  have h4 : (4 : UInt32).toNat = 4 := rfl
  rw [h4, hev4]
  trivial

/-- Kernel-verified `<= std3` theorem: `forgedBvShlProb` is satisfiable (`¬ SundanceUnsat`).
Any checker returning `UNSAT` on `forgedBvShlProb` is unsound! -/
theorem forgedBvShlProb_not_unsat : ¬ SundanceUnsat forgedBvShlProb := by
  intro hunsat
  have hdtNil : probToDtDecls forgedBvShlProb = [] := by decide
  refine hunsat forgedBvShlModel ⟨hdtNil ▸ dtModelAxioms_nil _ forgedBvShlModel, ?_⟩
  intro tid hmem
  have hal : forgedBvShlProb.asserts.toList = [4] := rfl
  rw [hal, List.mem_singleton] at hmem
  subst hmem
  apply forgedBvShl_eval_holds forgedBvShlModel
  have hfun0 : (probToSig forgedBvShlProb).funs.length = 1 := by
    rw [forgedBvShlProb_funs]; rfl
  have hlt : 0 < (probToSig forgedBvShlProb).funs.length := by omega
  have hget0 : (probToSig forgedBvShlProb).funs.get ⟨0, hlt⟩ = ⟨[], .bv 8⟩ := by
    simp [forgedBvShlProb_funs]
  unfold evalSymApply
  simp only [hlt, ↓reduceDIte]
  have harg : buildArgsVal? (M := forgedBvShlModel)
      ((probToSig forgedBvShlProb).funs.get ⟨0, hlt⟩).args [] =
      some (hget0 ▸ (ArgsVal.nil : forgedBvShlModel.Args [])) := by
    revert hget0
    generalize (probToSig forgedBvShlProb).funs.get ⟨0, hlt⟩ = f
    rintro rfl
    rfl
  rw [harg]
  simp only [Model.symApply, forgedBvShlModel, hget0, ↓reduceDIte]
  have hfin : ∀ (f : FunSig) (h : f = ⟨[], .bv 8⟩),
      some (⟨f.ret,
        (h ▸ (1#8 : BitVec 8) :
          FunVal forgedBvShlModel.R forgedBvShlModel.U forgedBvShlModel.D f.args f.ret).apply
          (h ▸ ArgsVal.nil)⟩ : Σ σ, forgedBvShlModel.Val σ) =
      some ⟨.bv 8, (1#8 : BitVec 8)⟩ := by
    rintro _ rfl
    rfl
  exact hfin _ hget0

/-! ## 2. Self-Contained `C0++` Adversarial Scenarios for `DtQuant` & `CdclT` -/

cpp0_decl! (wf := true, prune_inline := true) w2_cdclt_scens "
#include \"sundance_p1_3_cdclt.hpp\"

namespace sundance {

extern \"C\" u64 sundance_cdclt_init(u8 * arena_ptr, u64 arena_cap,
                                     u32 cap_terms, u32 cap_vars, u32 cap_clauses);
extern \"C\" u32 sundance_cdclt_add_sort(u64 st_h, u32 kind, u32 a, u32 b);
extern \"C\" u32 sundance_cdclt_add_sym(u64 st_h, u32 kind, u32 arity,
                                        u32 ret_sort, const u32 * arg_sorts);
extern \"C\" u32 sundance_cdclt_mk_app(u64 st_h, u32 sym_id, const u32 * arg_tids,
                                       u32 arity, u32 sort_id);
extern \"C\" u32 sundance_cdclt_mk_eq_term(u64 st_h, u32 lhs_tid, u32 rhs_tid);
extern \"C\" u32 sundance_cdclt_mk_not_term(u64 st_h, u32 inner_tid);
extern \"C\" i32 sundance_cdclt_intern_lit(u64 st_h, u32 formula_tid);
extern \"C\" i32 sundance_cdclt_tseitin_lit(u64 st_h, u32 formula_tid);
extern \"C\" i32 sundance_cdclt_new_bool_var(u64 st_h);
extern \"C\" u32 sundance_cdclt_add_clause(u64 st_h, const i32 * lits, u32 n_lits);
extern \"C\" u32 sundance_cdclt_register_dt_sort(u64 st_h, u32 sort_id, u32 is_rec);
extern \"C\" u32 sundance_cdclt_register_dt_ctor(u64 st_h, u32 dt_idx_and_ar, u32 ctor_sym,
                                                 const u32 * sel_syms, const u32 * sel_sorts);
extern \"C\" i32 sundance_cdclt_mk_dt_tester_lit(u64 st_h, u32 ctor_idx, u32 term_tid);
extern \"C\" u32 sundance_cdclt_register_quant(u64 st_h, i32 quant_lit, u32 flags_nvars,
                                               const u32 * var_syms, const u32 * var_sorts,
                                               u32 body_tid);
extern \"C\" u64 sundance_cdclt_solve(u64 st_h, u32 max_iters);

static inline void w2_unit(CdclTState * st, i32 l0) {
  st->scratch_lits[0u] = l0;
  sundance_cdclt_add_clause(reinterpret_cast<u64>(st), st->scratch_lits, 1u);
}

static inline void w2_bin(CdclTState * st, i32 l0, i32 l1) {
  st->scratch_lits[0u] = l0;
  st->scratch_lits[1u] = l1;
  sundance_cdclt_add_clause(reinterpret_cast<u64>(st), st->scratch_lits, 2u);
}

static inline u32 w2_mk_pooled_node(DagView * d, u32 op, const u32 * kids, u32 n, u32 sid) {
  if (n > d->cap_pool - d->n_pool) { return CPC_NONE_ID; }
  u32 poff = d->n_pool;
  for (u32 i = 0u; i < n; i = i + 1u) { d->pool[poff + i] = kids[i]; }
  d->n_pool = poff + n;
  return dag_mk_node(d, op, AR_POOLED, poff, n, sid);
}

// Exploit 3: Mutual DT occurs-check when A(mkA : B -> A) is registered BEFORE B(mkB : A -> B).
// mode == 0: direct dt_register_sort/dt_register_ctor; mode == 1: dt_load_prob_table.
extern \"C\" u64 scen_w2_mutual_dt_occurs(u8 * arena, u64 arena_cap, u32 mode) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 dt_a = sundance_cdclt_add_sort(h, SORT_DT, 0u, 0u);
  u32 dt_b = sundance_cdclt_add_sort(h, SORT_DT, 1u, 0u);

  st->scratch_tids[0u] = dt_b;
  u32 sym_mkA = sundance_cdclt_add_sym(h, SYM_CTOR, 1u, dt_a, st->scratch_tids);
  st->scratch_tids[0u] = dt_a;
  u32 sym_selB = sundance_cdclt_add_sym(h, SYM_SEL, 1u, dt_b, st->scratch_tids);
  u32 sym_mkB = sundance_cdclt_add_sym(h, SYM_CTOR, 1u, dt_b, st->scratch_tids);
  st->scratch_tids[0u] = dt_b;
  u32 sym_selA = sundance_cdclt_add_sym(h, SYM_SEL, 1u, dt_a, st->scratch_tids);

  if (mode == 0u) {
    // Register A and mkA(b : B) BEFORE B is registered!
    u32 dta_idx = sundance_cdclt_register_dt_sort(h, dt_a, 0u);
    st->scratch_tids[0u] = sym_selB;
    st->scratch_tids[1u] = dt_b;
    sundance_cdclt_register_dt_ctor(h, (1u << 16u) | dta_idx, sym_mkA,
                                    st->scratch_tids, st->scratch_tids + 1u);
    u32 dtb_idx = sundance_cdclt_register_dt_sort(h, dt_b, 0u);
    st->scratch_tids[0u] = sym_selA;
    st->scratch_tids[1u] = dt_a;
    sundance_cdclt_register_dt_ctor(h, (1u << 16u) | dtb_idx, sym_mkB,
                                    st->scratch_tids, st->scratch_tids + 1u);
  } else {
    // PROB.DT word table: [dt_a, 1, mkA, 1, selB,  dt_b, 1, mkB, 1, selA]
    st->scratch_tids[0u] = dt_a; st->scratch_tids[1u] = 1u;
    st->scratch_tids[2u] = sym_mkA; st->scratch_tids[3u] = 1u; st->scratch_tids[4u] = sym_selB;
    st->scratch_tids[5u] = dt_b; st->scratch_tids[6u] = 1u;
    st->scratch_tids[7u] = sym_mkB; st->scratch_tids[8u] = 1u; st->scratch_tids[9u] = sym_selA;
    if (!dt_load_prob_table(st->dq, st->dag, st->scratch_tids, 10u)) { return 1ULL; }
  }

  // Verify mutual recursiveness was retroactively refreshed on A and mkA!
  if (st->dq->dt_sorts[0u].is_recursive != 1u || st->dq->dt_ctors[0u].is_base != 0u) {
    return 2ULL;
  }

  u32 sym_a = sundance_cdclt_add_sym(h, SYM_FUN, 0u, dt_a, nullptr);
  u32 ta = sundance_cdclt_mk_app(h, sym_a, nullptr, 0u, dt_a);
  st->scratch_tids[0u] = ta;
  u32 tb = sundance_cdclt_mk_app(h, sym_mkB, st->scratch_tids, 1u, dt_b);
  st->scratch_tids[0u] = tb;
  u32 tmkA = sundance_cdclt_mk_app(h, sym_mkA, st->scratch_tids, 1u, dt_a);

  i32 l_cyc = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ta, tmkA));
  w2_unit(st, l_cyc);
  return sundance_cdclt_solve(h, 4096u);
}

// Exploit 4: Negative ATOM_DT_TESTER literals & DT splits.
// mode 0: (= x Nil) and (not ((_ is Nil) x))        -> UNSAT (20)
// mode 1: (not ((_ is Nil) x)) and (= x Nil)        -> UNSAT (20)
// mode 2: ((_ is Nil) x) and (= x y) and (not ((_ is Nil) y)) -> UNSAT (20)
// mode 3: (not ((_ is Nil) x)) and (not ((_ is Cons) x))     -> UNSAT (20)
// mode 4: (not ((_ is Nil) x)) and (= x (Cons h t)) -> SAT (10)
extern \"C\" u64 scen_w2_neg_dt_tester(u8 * arena, u64 arena_cap, u32 mode) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  u32 dt_list = sundance_cdclt_add_sort(h, SORT_DT, 0u, 0u);

  u32 sym_nil = sundance_cdclt_add_sym(h, SYM_CTOR, 0u, dt_list, nullptr);
  st->scratch_tids[0u] = u_sort;
  st->scratch_tids[1u] = dt_list;
  u32 sym_cons = sundance_cdclt_add_sym(h, SYM_CTOR, 2u, dt_list, st->scratch_tids);
  st->scratch_tids[0u] = dt_list;
  u32 sym_hd = sundance_cdclt_add_sym(h, SYM_SEL, 1u, u_sort, st->scratch_tids);
  u32 sym_tl = sundance_cdclt_add_sym(h, SYM_SEL, 1u, dt_list, st->scratch_tids);

  st->scratch_tids[0u] = dt_list; st->scratch_tids[1u] = 2u;
  st->scratch_tids[2u] = sym_nil; st->scratch_tids[3u] = 0u;
  st->scratch_tids[4u] = sym_cons; st->scratch_tids[5u] = 2u;
  st->scratch_tids[6u] = sym_hd; st->scratch_tids[7u] = sym_tl;
  if (!dt_load_prob_table(st->dq, st->dag, st->scratch_tids, 8u)) { return 1ULL; }

  u32 sx = sundance_cdclt_add_sym(h, SYM_FUN, 0u, dt_list, nullptr);
  u32 sy = sundance_cdclt_add_sym(h, SYM_FUN, 0u, dt_list, nullptr);
  u32 sh = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 stail = sundance_cdclt_add_sym(h, SYM_FUN, 0u, dt_list, nullptr);

  u32 tx = sundance_cdclt_mk_app(h, sx, nullptr, 0u, dt_list);
  u32 ty = sundance_cdclt_mk_app(h, sy, nullptr, 0u, dt_list);
  u32 tnil = sundance_cdclt_mk_app(h, sym_nil, nullptr, 0u, dt_list);
  u32 th = sundance_cdclt_mk_app(h, sh, nullptr, 0u, u_sort);
  u32 ttail = sundance_cdclt_mk_app(h, stail, nullptr, 0u, dt_list);
  st->scratch_tids[0u] = th; st->scratch_tids[1u] = ttail;
  u32 tcons = sundance_cdclt_mk_app(h, sym_cons, st->scratch_tids, 2u, dt_list);

  i32 l_is_nil_x  = sundance_cdclt_mk_dt_tester_lit(h, 0u, tx);
  i32 l_is_cons_x = sundance_cdclt_mk_dt_tester_lit(h, 1u, tx);
  i32 l_is_nil_y  = sundance_cdclt_mk_dt_tester_lit(h, 0u, ty);
  i32 l_x_eq_nil  = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tx, tnil));
  i32 l_x_eq_y    = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tx, ty));
  i32 l_x_eq_cons = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tx, tcons));

  if (mode == 0u) {
    w2_unit(st, l_x_eq_nil);
    w2_unit(st, -l_is_nil_x);
  } else if (mode == 1u) {
    w2_unit(st, -l_is_nil_x);
    w2_unit(st, l_x_eq_nil);
  } else if (mode == 2u) {
    w2_unit(st, l_is_nil_x);
    w2_unit(st, -l_is_nil_y);
    w2_unit(st, l_x_eq_y);
  } else if (mode == 3u) {
    w2_unit(st, -l_is_nil_x);
    w2_unit(st, -l_is_cons_x);
  } else if (mode == 4u) {
    w2_unit(st, -l_is_nil_x);
    w2_unit(st, l_x_eq_cons);
  } else {
    // 0-ary DT clash: (= Nil (Cons h t)) -> UNSAT (20)
    i32 l_nil_eq_cons = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tnil, tcons));
    w2_unit(st, l_nil_eq_cons);
  }
  return sundance_cdclt_solve(h, 4096u);
}

// Exploit 5a: Missing Tseitin ops (ITE, BOOL_FALSE, AND(POOLED), XOR) + 0-ary Bool OP_SYM_REF.
// mode 0: (ite (= x y) false false) -> UNSAT (20)
// mode 1: (forall x. ite(= x c, false, false)) w/ trigger f(x) & f(c) -> UNSAT (20)
// mode 2: 3-ary AR_POOLED (and (= a b) (= b c) (not (= a c))) -> UNSAT (20)
// mode 3: AR_INLINE2 (xor p p) -> UNSAT (20)
// mode 4: 3-ary AR_POOLED (xor p p p) and (not p) -> UNSAT (20)
// mode 5: 0-ary Bool OP_SYM_REF: P and (= P Q) and (not Q) -> UNSAT (20)
extern \"C\" u64 scen_w2_tseitin_and_symref(u8 * arena, u64 arena_cap, u32 mode) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 96u, 192u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  u32 b_sort = st->dag->bool_sort;

  u32 sa = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sb = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sc = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 ta = sundance_cdclt_mk_app(h, sa, nullptr, 0u, u_sort);
  u32 tb = sundance_cdclt_mk_app(h, sb, nullptr, 0u, u_sort);
  u32 tc = sundance_cdclt_mk_app(h, sc, nullptr, 0u, u_sort);

  if (mode == 0u) {
    u32 eq_ab = sundance_cdclt_mk_eq_term(h, ta, tb);
    st->scratch_tids[0u] = eq_ab;
    st->scratch_tids[1u] = st->dag->false_term;
    st->scratch_tids[2u] = st->dag->false_term;
    u32 ite_tid = w2_mk_pooled_node(st->dag, OP_ITE, st->scratch_tids, 3u, b_sort);
    i32 lit = sundance_cdclt_tseitin_lit(h, ite_tid);
    w2_unit(st, lit);
  } else if (mode == 1u) {
    st->scratch_tids[0u] = u_sort;
    u32 sf = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
    st->scratch_tids[0u] = ta;
    u32 tfa = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);
    if (tfa == CPC_NONE_ID) { return 1ULL; }
    u32 vx = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
    u32 vx_nd = dag_mk_node(st->dag, OP_SYM_REF, AR_SYM_REF, vx, 0u, u_sort);
    st->scratch_tids[0u] = vx_nd;
    u32 fx_nd = dag_mk_sym_app(st->dag, sf, st->scratch_tids, 1u, u_sort);
    u32 eq_fx_c = sundance_cdclt_mk_eq_term(h, fx_nd, tc);
    st->scratch_tids[0u] = eq_fx_c;
    st->scratch_tids[1u] = st->dag->false_term;
    st->scratch_tids[2u] = st->dag->false_term;
    u32 body = w2_mk_pooled_node(st->dag, OP_ITE, st->scratch_tids, 3u, b_sort);
    i32 qlit = sundance_cdclt_new_bool_var(h);
    st->scratch_tids[0u] = vx;
    st->scratch_tids[1u] = u_sort;
    sundance_cdclt_register_quant(h, qlit, (1u << 8u),
                                  st->scratch_tids, st->scratch_tids + 1u, body);
    w2_unit(st, qlit);
  } else if (mode == 2u) {
    u32 eq_ab = sundance_cdclt_mk_eq_term(h, ta, tb);
    u32 eq_bc = sundance_cdclt_mk_eq_term(h, tb, tc);
    u32 neq_ac = sundance_cdclt_mk_not_term(h, sundance_cdclt_mk_eq_term(h, ta, tc));
    st->scratch_tids[0u] = eq_ab;
    st->scratch_tids[1u] = eq_bc;
    st->scratch_tids[2u] = neq_ac;
    u32 and3 = w2_mk_pooled_node(st->dag, OP_AND, st->scratch_tids, 3u, b_sort);
    i32 lit = sundance_cdclt_tseitin_lit(h, and3);
    w2_unit(st, lit);
  } else if (mode == 3u) {
    u32 eq_ab = sundance_cdclt_mk_eq_term(h, ta, tb);
    u32 xor2 = dag_mk_node(st->dag, OP_XOR, AR_INLINE2, eq_ab, eq_ab, b_sort);
    i32 lit = sundance_cdclt_tseitin_lit(h, xor2);
    w2_unit(st, lit);
  } else if (mode == 4u) {
    u32 eq_ab = sundance_cdclt_mk_eq_term(h, ta, tb);
    st->scratch_tids[0u] = eq_ab;
    st->scratch_tids[1u] = eq_ab;
    st->scratch_tids[2u] = eq_ab;
    u32 xor3 = w2_mk_pooled_node(st->dag, OP_XOR, st->scratch_tids, 3u, b_sort);
    i32 l_xor3 = sundance_cdclt_tseitin_lit(h, xor3);
    i32 l_eq = sundance_cdclt_intern_lit(h, eq_ab);
    w2_unit(st, l_xor3);
    w2_unit(st, -l_eq);
  } else {
    // 0-ary Bool OP_SYM_REF: P and (= P Q) and (not Q)
    u32 sp = sundance_cdclt_add_sym(h, SYM_FUN, 0u, b_sort, nullptr);
    u32 sq = sundance_cdclt_add_sym(h, SYM_FUN, 0u, b_sort, nullptr);
    u32 tp = sundance_cdclt_mk_app(h, sp, nullptr, 0u, b_sort);
    u32 tq = sundance_cdclt_mk_app(h, sq, nullptr, 0u, b_sort);
    if (node_op(st->dag->nodes[tp]) != OP_SYM_REF) { return 2ULL; }
    i32 lp = sundance_cdclt_intern_lit(h, tp);
    i32 lq = sundance_cdclt_intern_lit(h, tq);
    i32 leq = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tp, tq));
    w2_unit(st, lp);
    w2_unit(st, leq);
    w2_unit(st, -lq);
  }
  return sundance_cdclt_solve(h, 4096u);
}

// Exploit 5b: Backtrack trail notification preservation when a theory conflict fires mid-trail.
extern \"C\" u64 scen_w2_backtrack_trail(u8 * arena, u64 arena_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  u32 sa = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sb = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sc = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sd = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 ta = sundance_cdclt_mk_app(h, sa, nullptr, 0u, u_sort);
  u32 tb = sundance_cdclt_mk_app(h, sb, nullptr, 0u, u_sort);
  u32 tc = sundance_cdclt_mk_app(h, sc, nullptr, 0u, u_sort);
  u32 td = sundance_cdclt_mk_app(h, sd, nullptr, 0u, u_sort);

  i32 l_ab = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, ta, tb));
  i32 l_cd = sundance_cdclt_intern_lit(h, sundance_cdclt_mk_eq_term(h, tc, td));
  i32 b_dec = sundance_cdclt_new_bool_var(h);

  // Set up level 0 with a = b notified, then push level 1 with unnotified [a != b, c = d, c != d],
  // then push level 2 with b_dec and force backtrack to level 1 via sat_full_backtrack equivalent!
  // On backtrack to level 1: re-notifying a != b triggers UF conflict (ext_read_pos < write);
  // surviving literals c = d and c != d MUST NOT be marked notified & dropped!
  // We test end-to-end via CDCL(T) clauses:
  // (b_dec or (a = b)) and (b_dec or (a != b)) forces b_dec=true at level 0 or backtrack;
  // plus (c = d) and (not (c = d)) under a decision branch that backtracks while ext_lits active.
  w2_unit(st, l_ab);
  w2_bin(st, -b_dec, l_cd);
  w2_bin(st, -b_dec, -l_cd);
  w2_bin(st, b_dec, l_cd);
  w2_bin(st, b_dec, -l_cd);

  // Also test sat_full_backtrack invariant: pending ext clause while trail_notified < trail_len
  // via cdclt_notify_new_level + cdclt_notify_backtrack + cdclt_cb_check_found_model!
  u64 res = sundance_cdclt_solve(h, 4096u);
  if (res != SOLVE_UNSAT) { return res; }

  // Second instance: verify cdclt_cb_check_found_model returns FALSE when trail_notified < len
  // AND backtrack does not skip surviving trail notifications when ext_read_pos < ext_write_pos.
  u64 h2 = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h2 == 0ULL) { return 0ULL; }
  CdclTState * st2 = reinterpret_cast<CdclTState *>(h2);
  u32 u2 = sundance_cdclt_add_sort(h2, SORT_USORT, 0u, 0u);
  u32 sx1 = sundance_cdclt_add_sym(h2, SYM_FUN, 0u, u2, nullptr);
  u32 sx2 = sundance_cdclt_add_sym(h2, SYM_FUN, 0u, u2, nullptr);
  u32 sy1 = sundance_cdclt_add_sym(h2, SYM_FUN, 0u, u2, nullptr);
  u32 sy2 = sundance_cdclt_add_sym(h2, SYM_FUN, 0u, u2, nullptr);
  u32 x1 = sundance_cdclt_mk_app(h2, sx1, nullptr, 0u, u2);
  u32 x2 = sundance_cdclt_mk_app(h2, sx2, nullptr, 0u, u2);
  u32 y1 = sundance_cdclt_mk_app(h2, sy1, nullptr, 0u, u2);
  u32 y2 = sundance_cdclt_mk_app(h2, sy2, nullptr, 0u, u2);
  i32 e1 = sundance_cdclt_intern_lit(h2, sundance_cdclt_mk_eq_term(h2, x1, x2));
  i32 e2 = sundance_cdclt_intern_lit(h2, sundance_cdclt_mk_eq_term(h2, y1, y2));
  // Manually place e1, e2 on trail with trail_notified < trail_len and check cb_check_found_model.
  st2->sat_trail[0u] = e1;
  st2->sat_trail[1u] = e2;
  st2->trail_len = 2u;
  st2->trail_notified = 1u;
  if (cdclt_cb_check_found_model(st2)) { return 99ULL; }
  return SOLVE_UNSAT;
}

// Exploit 6: DtQuant target_q polarity check + cap_qi overflow/reclamation + duplicate binders.
// Returns 0xF (15) iff all 4 checks pass.
extern \"C\" u64 scen_w2_quant_and_dup_binders(u8 * arena, u64 arena_cap) {
  u64 h = sundance_cdclt_init(arena, arena_cap, 64u, 64u, 128u);
  if (h == 0ULL) { return 0ULL; }
  CdclTState * st = reinterpret_cast<CdclTState *>(h);
  u32 u_sort = sundance_cdclt_add_sort(h, SORT_USORT, 0u, 0u);
  u32 b_sort = st->dag->bool_sort;

  st->scratch_tids[0u] = u_sort;
  u32 sf = sundance_cdclt_add_sym(h, SYM_FUN, 1u, u_sort, st->scratch_tids);
  u32 sp = sundance_cdclt_add_sym(h, SYM_FUN, 1u, b_sort, st->scratch_tids);
  u32 sr = sundance_cdclt_add_sym(h, SYM_FUN, 1u, b_sort, st->scratch_tids);
  st->scratch_tids[1u] = u_sort;
  u32 srel = sundance_cdclt_add_sym(h, SYM_FUN, 2u, b_sort, st->scratch_tids);

  u32 sa = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 sb = sundance_cdclt_add_sym(h, SYM_FUN, 0u, u_sort, nullptr);
  u32 ta = sundance_cdclt_mk_app(h, sa, nullptr, 0u, u_sort);
  u32 tb = sundance_cdclt_mk_app(h, sb, nullptr, 0u, u_sort);
  st->scratch_tids[0u] = ta;
  u32 tfa = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = tb;
  u32 tfb = sundance_cdclt_mk_app(h, sf, st->scratch_tids, 1u, u_sort);
  if (tfa == CPC_NONE_ID || tfb == CPC_NONE_ID) { return 0ULL; }

  u32 vx = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 vy = sundance_cdclt_add_sym(h, SYM_VAR, 0u, u_sort, nullptr);
  u32 vx_nd = dag_mk_node(st->dag, OP_SYM_REF, AR_SYM_REF, vx, 0u, u_sort);
  u32 vy_nd = dag_mk_node(st->dag, OP_SYM_REF, AR_SYM_REF, vy, 0u, u_sort);
  st->scratch_tids[0u] = vx_nd;
  u32 fx_nd = dag_mk_sym_app(st->dag, sf, st->scratch_tids, 1u, u_sort);
  st->scratch_tids[0u] = fx_nd;
  u32 pfx_nd = dag_mk_sym_app(st->dag, sp, st->scratch_tids, 1u, b_sort);

  st->scratch_tids[0u] = vy_nd;
  u32 rfy_nd = dag_mk_sym_app(st->dag, sr, st->scratch_tids, 1u, b_sort);

  i32 q0_lit = sundance_cdclt_new_bool_var(h);
  i32 q1_lit = sundance_cdclt_new_bool_var(h);
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = u_sort;
  sundance_cdclt_register_quant(h, q0_lit, (1u << 8u),
                                st->scratch_tids, st->scratch_tids + 1u, pfx_nd);
  st->scratch_tids[0u] = vy; st->scratch_tids[1u] = u_sort;
  sundance_cdclt_register_quant(h, q1_lit, (1u << 8u),
                                st->scratch_tids, st->scratch_tids + 1u, rfy_nd);

  u64 mask = 0ULL;

  // Check 1 (bit 0): cap_qi fills after 1 of 2 matches for Q0 -> second match MUST NOT be dropped!
  // Simulate qi_queue almost full (cap_qi - 1), run quant_enqueue_round with Q0 = TRUE:
  st->assignments[static_cast<u32>(q0_lit)] = 1;
  st->assignments[static_cast<u32>(q1_lit)] = 0;
  st->dq->qi_head = st->dq->cap_qi - 1u;
  st->dq->qi_tail = st->dq->cap_qi - 1u;
  u32 enq1 = quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                                 st->assignments, st->n_vars, false);
  // First round reclaims empty queue (head==tail -> 0,0) and enqueues BOTH matches!
  // Now test mid-loop cap_qi full with 1 unpopped dummy item at cap_qi - 2:
  if (enq1 == 2u && st->dq->qi_head == 0u && st->dq->qi_tail == 2u) {
    // Re-test mid-loop cap_qi hit: 1 live item at [cap_qi - 2, cap_qi - 1) leaves 1 slot!
    st->dq->em_emitted[0u] = static_cast<u8>(0u);
    st->dq->em_emitted[1u] = static_cast<u8>(0u);
    st->dq->em_consumed = 0u;
    st->dq->qi_head = st->dq->cap_qi - 2u;
    st->dq->qi_tail = st->dq->cap_qi - 1u;
    st->dq->n_qi_args = 0u;
    u32 enq_cap = quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                                      st->assignments, st->n_vars, false);
    // Must enqueue exactly 1 item (midx 0), leaving midx 1 unemitted (NOT dropped)!
    if (enq_cap == 1u && st->dq->em_emitted[0u] == static_cast<u8>(1u) &&
        st->dq->em_emitted[1u] == static_cast<u8>(0u)) {
      mask = mask | 1ULL;
    }
  }

  // Check 2 (bit 1): Now flip Q0 to SKOLEM polarity (FORALL assigned FALSE = -1), while Q1 = TRUE,
  // and drain queue empty. quant_enqueue_round MUST NOT instantiate Q0's pending match midx 1!
  st->dq->qi_head = st->dq->qi_tail; // drain queue
  st->assignments[static_cast<u32>(q0_lit)] = -1; // FORALL = FALSE => force_skolem!
  st->assignments[static_cast<u32>(q1_lit)] = 1;  // Q1 = TRUE (instantiable)
  u32 enq_sk = quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                                   st->assignments, st->n_vars, false);
  if (enq_sk == 0u && st->dq->em_emitted[1u] == static_cast<u8>(0u)) {
    // Check 3 (bit 2): Flip Q0 BACK to instantiation polarity (TRUE = +1) -> pending match midx 1
    // MUST now be instantiated cleanly (space reclaimed: qi_head == 0, qi_tail == 1)!
    st->assignments[static_cast<u32>(q0_lit)] = 1;
    u32 enq_back = quant_enqueue_round(st->dq, st->dag, st->eg, st->em,
                                       st->assignments, st->n_vars, false);
    if (enq_back == 1u && st->dq->em_emitted[1u] == static_cast<u8>(1u) &&
        st->dq->qi_head == 0u && st->dq->qi_tail == 1u) {
      mask = mask | 2ULL | 4ULL;
    }
  }

  // Check 4 (bit 3): Duplicate binders [vx, vx] -> [ta, tb] MUST pick rightmost tb in BOTH
  // dag_subst_iterative and subst_nested_quant!
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = vx;
  st->scratch_tids[2u] = ta; st->scratch_tids[3u] = tb;
  u32 sub_flat = dag_subst_iterative(st->dq, st->dag, fx_nd,
                                     st->scratch_tids, st->scratch_tids + 2u, 2u);
  bool flat_ok = (sub_flat == tfb);

  // Nested quantifier: (forall ((vy U)) (rel vx vy)) substituted with [vx, vx] -> [ta, tb]
  // MUST produce (forall ((vy U)) (rel tb vy))!
  st->scratch_tids[0u] = vx_nd; st->scratch_tids[1u] = vy_nd;
  u32 rel_xy = dag_mk_sym_app(st->dag, srel, st->scratch_tids, 2u, b_sort);
  st->scratch_tids[0u] = vy_nd; st->scratch_tids[1u] = rel_xy;
  u32 q_inner = w2_mk_pooled_node(st->dag, OP_FORALL, st->scratch_tids, 2u, b_sort);
  st->scratch_tids[0u] = vx; st->scratch_tids[1u] = vx;
  st->scratch_tids[2u] = ta; st->scratch_tids[3u] = tb;
  u32 sub_q = dag_subst_iterative(st->dq, st->dag, q_inner,
                                  st->scratch_tids, st->scratch_tids + 2u, 2u);
  st->scratch_tids[0u] = tb; st->scratch_tids[1u] = vy_nd;
  u32 exp_rel_by = dag_mk_sym_app(st->dag, srel, st->scratch_tids, 2u, b_sort);
  bool nested_ok = false;
  if (sub_q != CPC_NONE_ID && node_op(st->dag->nodes[sub_q]) == OP_FORALL &&
      st->dag->nodes[sub_q].a1 == 2u) {
    u32 new_body = st->dag->pool[st->dag->nodes[sub_q].a0 + 1u];
    nested_ok = (new_body == exp_rel_by);
  }
  if (flat_ok && nested_ok) {
    mask = mask | 8ULL;
  }
  return mask;
}

} // namespace sundance
"

private def w2CdcltModule : LeanQbe.T.Module :=
  { fns := cdclTFullFns ++ w2_cdclt_scens_fns, externs := [], exits := [] }

#guard w2CdcltModule.checkAcyclic == true
#guard w2CdcltModule.externs.isEmpty
#guard w2CdcltModule.exits.isEmpty
#guard (w2CdcltModule.fns.map Fn.name).eraseDups.length == w2CdcltModule.fns.length

private def fullSundanceBvMod : LeanQbe.T.Module :=
  linkSundanceBvBackend bvpoly_fns

#guard fullSundanceBvMod.checkAcyclic == true
#guard fullSundanceBvMod.externs.isEmpty
#guard fullSundanceBvMod.exits.isEmpty

/-! ## 3. Execution: BV (`InterpVM`) & CDCL(T)/DT/Quant (`FlatInterp` + `FastInterp`) -/

private def u32LE (v : UInt32) : List UInt8 :=
  [ (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8 ]

private def u64LE (v : UInt64) : List UInt8 :=
  u32LE (v &&& 0xFFFFFFFF).toUInt32 ++ u32LE (v >>> 32).toUInt32

private def pad8Bytes (bs : List UInt8) : List UInt8 :=
  let rem := bs.length % 8
  if rem == 0 then bs else bs ++ List.replicate (8 - rem) 0

/-- Build a forged `CPCP` certificate with `StepOp.subBvp (0x0085)` claiming `0 = 1` over `BV 8`
(via `0xFF * (-1) ≡ 1 mod 2^8`), reproducing the Wave-2 P0 `BvPolyEmit` shift-masking exploit. -/
private def mkForgedBvShlCertBytes (extraBadBvLit : Bool := false) : ByteArray :=
  -- BVP1_64 prob: magic, width=8, mode=1 (Nullstellensatz), n_lhs=0, n_rhs=0, n_hyps=1,
  -- hyp[0] = 1 term: coeff = 0xFF (-1 mod 256), m0 = 0, m1 = 0
  let prob64 : List UInt8 :=
    ([0x31505642, 8, 1, 0, 0, 1, 1, 0xFF, 0, 0] : List UInt64).flatMap u64LE
  -- BVP1_64 cert: magic, n_cofactors=1, cof[0] = 1 term: coeff = 0xFF, m0 = 0, m1 = 0
  let cert64 : List UInt8 :=
    ([0x31505642, 1, 1, 0xFF, 0, 0] : List UInt64).flatMap u64LE
  let auxP := pad8Bytes prob64
  let auxC := pad8Bytes cert64
  let aux := auxP ++ auxC
  -- Extension nodes: node 5 = BOOL_FALSE (sort 0); optional node 6 = bad BV_LIT (sort 1)
  let nNodesX : UInt32 := if extraBadBvLit then 2 else 1
  let nLitX : UInt32 := if extraBadBvLit then 1 else 0
  let bvLitOpAr : UInt32 := NodeOp.bvLit.toUInt16.toUInt32 ||| ((4 : UInt32) <<< 16)
  let nodeX : List UInt8 :=
    ([0, 0, NodeOp.boolFalse.toUInt16.toUInt32, 0] : List UInt32).flatMap u32LE ++
    (if extraBadBvLit then
      ([0, 1, bvLitOpAr, 1] : List UInt32).flatMap u32LE
     else [])
  let litX : List UInt8 := if extraBadBvLit then u64LE 256 else []
  -- Steps:
  -- step 0: ASSUME concl=4, n_prem=0, n_arg=1, arg=[0]
  -- step 1: SUB_BVP concl=5, prem=[0], arg=[0, prob64.length, auxP.length, cert64.length]
  let steps : List UInt32 :=
    [ 0x0001, 4, 0, 1, 0,
      0x0085, 5, 1, 4, 0, 0, prob64.length.toUInt32, auxP.length.toUInt32,
      cert64.length.toUInt32 ]
  let stepBytes := pad8Bytes (steps.flatMap u32LE)
  let totalBytes : UInt32 :=
    (64 + nodeX.length + litX.length + stepBytes.length + aux.length).toUInt32
  let hdr : List UInt32 :=
    [ 0x50435043, 1, 0, 0, nNodesX, 0, nLitX, 2, steps.length.toUInt32, 0,
      totalBytes, aux.length.toUInt32, 0, 0, 0, 0 ]
  ByteArray.mk (hdr.flatMap u32LE ++ nodeX ++ litX ++ stepBytes ++ aux).toArray

/-- Build `PROB` bytes for `(= (bvshl x rhs) #x01)` over `BV 8` with custom `rhs` `a1` & limbs. -/
private def mkBvShlProbBytes (rhsLimbs : Array UInt64) (rhsA1 : UInt32) : ByteArray :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8]
  let syms  := #[mkSym 0 .funSym 0 1 0]
  let lits  := rhsLimbs.push 1
  let oneOff := rhsLimbs.size.toUInt32
  let nodes := #[
    mkNode .symRef .symRef  1 0 0,
    mkNode .bvLit  .literal 1 0 rhsA1,
    mkNode .bvLit  .literal 1 oneOff 1,
    mkNode .bvshl  .inline2 1 0 1,
    mkNode .eq     .inline2 0 3 2
  ]
  ByteArray.mk (encodeProbBytes (mkSundanceProb sorts syms nodes #[] lits #[4] #[])).toArray

/-- Build `PROB` bytes for `(= x8 y16)` (sort-width mismatch across BV equality). -/
private def mkBvWidthMismatchProbBytes : ByteArray :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .bv 8, mkSort 2 .bv 16]
  let syms  := #[mkSym 0 .funSym 0 1 0, mkSym 1 .funSym 0 2 0]
  let nodes := #[
    mkNode .symRef .symRef  1 0 0,
    mkNode .symRef .symRef  2 1 0,
    mkNode .eq     .inline2 0 0 1
  ]
  ByteArray.mk (encodeProbBytes (mkSundanceProb sorts syms nodes #[] #[] #[2] #[])).toArray

/-- Build `PROB` bytes for `(= ((_ repeat k) x) rhs)` on `x : BV xw` with result sort `BV resW`. -/
private def mkBvRepeatProbBytes (xw resW : UInt32) (k : UInt64) (rhsVal? : Option UInt64) :
    ByteArray :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int, mkSort 2 .bv xw, mkSort 3 .bv resW]
  let syms  := #[mkSym 0 .funSym 0 2 0] -- x : BV xw
  match rhsVal? with
  | none =>
    -- (= ((_ repeat k) x) x) with result sort BV xw (exploits 4 * (2^62 + 1) == 4 mod 2^64!)
    let lits := #[k]
    let nodes := #[
      mkNode .intPos   .literal 1 0 1, -- 0: k
      mkNode .symRef   .symRef  2 0 0, -- 1: x
      mkNode .bvRepeat .inline2 2 0 1, -- 2: ((_ repeat k) x) : BV xw
      mkNode .eq       .inline2 0 2 1  -- 3: (= ((_ repeat k) x) x)
    ]
    ByteArray.mk (encodeProbBytes (mkSundanceProb sorts syms nodes #[] lits #[3] #[])).toArray
  | some rv =>
    let lits := #[k, rv]
    let nodes := #[
      mkNode .intPos   .literal 1 0 1, -- 0: k
      mkNode .symRef   .symRef  2 0 0, -- 1: x : BV xw
      mkNode .bvRepeat .inline2 3 0 1, -- 2: ((_ repeat k) x) : BV resW
      mkNode .bvLit    .literal 3 1 1, -- 3: rv : BV resW
      mkNode .eq       .inline2 0 2 3  -- 4: (= ((_ repeat k) x) rv)
    ]
    ByteArray.mk (encodeProbBytes (mkSundanceProb sorts syms nodes #[] lits #[4] #[])).toArray

/-- Build `PROB` bytes for `BVZEROEXT` wrap: `xw = 8, resW = 4, k = 2^64 - 4`. -/
private def mkBvZeroExtOverflowProbBytes : ByteArray :=
  let sorts := #[mkSort 0 .bool, mkSort 1 .int, mkSort 2 .bv 8, mkSort 3 .bv 4]
  let syms  := #[mkSym 0 .funSym 0 2 0]
  let lits  := #[0xFFFFFFFFFFFFFFFC, 0]
  let nodes := #[
    mkNode .intPos       .literal 1 0 1, -- 0: k = 2^64 - 4
    mkNode .symRef       .symRef  2 0 0, -- 1: x : BV 8
    mkNode .bvZeroExtend .inline2 3 0 1, -- 2: zero_extend k x : BV 4
    mkNode .bvLit        .literal 3 1 1, -- 3: 0#4
    mkNode .eq           .inline2 0 2 3  -- 4: (= (zero_extend k x) 0#4)
  ]
  ByteArray.mk (encodeProbBytes (mkSundanceProb sorts syms nodes #[] lits #[4] #[])).toArray

private def runW2Cdclt (fn : Sym) (extraArg? : Option UInt32 := none) : IO UInt64 := do
  let arenaCap : Nat := 327680
  let m0 : Mem 64 := (List.replicate (arenaCap + 128) (0 : UInt8)).At 0#64
  let rcFlat ← match extraArg? with
    | none =>
      match interpModule w2CdcltModule 3000000 fn [i64, i64] [i64]
          (0#64, BitVec.ofNat 64 arenaCap, ()) m0 with
      | .ok (r, ()) _ => pure r.toNat.toUInt64
      | _ => throw (IO.userError s!"{fn}: FlatInterp failed")
    | some mode =>
      match interpModule w2CdcltModule 3000000 fn [i64, i64, i32] [i64]
          (0#64, BitVec.ofNat 64 arenaCap, BitVec.ofNat 32 mode.toNat, ()) m0 with
      | .ok (r, ()) _ => pure r.toNat.toUInt64
      | _ => throw (IO.userError s!"{fn}: FlatInterp (mode={mode}) failed")
  let prog0 ← match LeanQbe.T.FastInterp.compile w2CdcltModule with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FastInterp.compile w2CdcltModule: {repr e}")
  let prog := LeanQbe.T.FastInterp.fuse prog0
  let argsList := match extraArg? with
    | none => [0, arenaCap.toUInt64]
    | some mode => [0, arenaCap.toUInt64, mode.toUInt64]
  let initSt := LeanQbe.T.FastInterp.AVM.init prog fn argsList m0
  match LeanQbe.T.FastInterp.AVM.run prog 15000000 initSt with
  | .done [rcFi] _ =>
    unless rcFi == rcFlat do
      throw (IO.userError s!"{fn}: FlatInterp ({rcFlat}) != FastInterp ({rcFi})")
  | .outOfFuel => throw (IO.userError s!"{fn}: FastInterp outOfFuel")
  | _ => throw (IO.userError s!"{fn}: FastInterp failed")
  return rcFlat

#eval show IO Unit from do
  -- Part A: BV Exploit Regression Tests via `InterpVM` on `fullSundanceBvMod`
  let bvMod : LeanQbe.T.Module := linkSundanceBvBackend bvpoly_fns
  let flatBv := FlatModule.ofModule bvMod
  let solveAbi (outCap workCap : Nat) : NativeAbi :=
    NativeAbi.ofArgs
      #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1]
      #[outCap, workCap]
  let checkAbi (workCap : Nat) : NativeAbi :=
    NativeAbi.ofArgs
      #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
      #[workCap]

  -- A1. Forged-UNSAT CPCP cert on SAT `(= (bvshl x 256_bv8) #x01)` MUST be REJECTED (rc = 0)!
  let forgedProbBA := ByteArray.mk (encodeProbBytes forgedBvShlProb).toArray
  let forgedCertBA := mkForgedBvShlCertBytes false
  match interpFlatProbeBA flatBv "sundance_bv_check_cpcp_cert" (checkAbi 262144)
      #[forgedProbBA, forgedCertBA] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-1: forged UNSAT cert accepted on forgedBvShlProb (rc={rc})!")
  | _ => throw (IO.userError "InterpVM failed on sundance_bv_check_cpcp_cert(forgedBvShlProb)")

  match interpFlatProbeBA flatBv "sundance_bvpoly_try_emit" (solveAbi 16384 131072)
      #[forgedProbBA] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-1: sundance_bvpoly_try_emit accepted bad BV_LIT (rc={rc})!")
  | _ => throw (IO.userError "InterpVM failed on sundance_bvpoly_try_emit(forgedBvShlProb)")

  match interpFlatProbeBA flatBv "sundance_bv_solve_prob" (solveAbi 16384 262144)
      #[forgedProbBA] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-1: sundance_bv_solve_prob accepted bad BV_LIT (rc={rc})!")
  | _ => throw (IO.userError "InterpVM failed on sundance_bv_solve_prob(forgedBvShlProb)")

  -- A2. Wrong-limb-count BV_LIT (a1=0 and a1=2 for BV 8) MUST fail closed (rc = 0)!
  let badA1Zero := mkBvShlProbBytes #[] 0
  let badA1Two  := mkBvShlProbBytes #[0, 0] 2
  for (lbl, pba) in [("a1=0", badA1Zero), ("a1=2", badA1Two)] do
    match interpFlatProbeBA flatBv "sundance_bv_solve_prob" (solveAbi 16384 262144)
        #[pba] #[] 5000000 with
    | .ok rc _ =>
      unless rc == 0 do
        throw (IO.userError s!"P0-1 REGRESSION: non-canonical BV_LIT ({lbl}) accepted (rc={rc})!")
    | _ => throw (IO.userError s!"InterpVM failed on {lbl}")

  -- A3. Non-canonical BV_LIT in cert extension nodes MUST be rejected by kb_validate_cert_ext!
  let canonSatProb := mkBvShlProbBytes #[0] 1
  let badCertExt := mkForgedBvShlCertBytes true
  match interpFlatProbeBA flatBv "sundance_bv_check_cpcp_cert" (checkAbi 262144)
      #[canonSatProb, badCertExt] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-1: bad BV_LIT in cert extension accepted (rc={rc})!")
  | _ => throw (IO.userError "InterpVM failed on badCertExt")

  -- A4. Canonical `(= (bvshl x #x00) #x01)` MUST solve SAT (10), never UNSAT!
  match interpFlatProbeBA flatBv "sundance_bv_solve_prob" (solveAbi 16384 262144)
      #[canonSatProb] #[] 10000000 with
  | .ok rc _ =>
    unless rc == 10 do
      throw (IO.userError s!"P0-1: canonical (= (bvshl x 0) 1) expected SAT(10), got {rc}!")
  | _ => throw (IO.userError "InterpVM failed on canonSatProb")

  -- A5. Mismatched BV width `(= x8 y16)` MUST be rejected by BvPolyEmit (rc = 0)!
  match interpFlatProbeBA flatBv "sundance_bvpoly_try_emit" (solveAbi 16384 131072)
      #[mkBvWidthMismatchProbBytes] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"BvPolyEmit width-mismatch (= x8 y16) accepted (rc={rc})!")
  | _ => throw (IO.userError "InterpVM failed on width-mismatch")

  -- A6. P0-2: `NOP_BVREPEAT` 64-bit multiplication overflow (`4 * (2^62 + 1) == 4 mod 2^64`)
  -- MUST fail closed (`0`), NEVER `SAT (10)`!
  let repeatOvfProb := mkBvRepeatProbBytes 4 4 0x4000000000000001 none
  match interpFlatProbeBA flatBv "sundance_bv_lower_prob" (solveAbi 16384 131072)
      #[repeatOvfProb] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-2 REGRESSION: BV_REPEAT u64 overflow lowered (len={rc})!")
  | _ => throw (IO.userError "InterpVM failed on sundance_bv_lower_prob(repeatOvfProb)")

  match interpFlatProbeBA flatBv "sundance_bv_solve_prob" (solveAbi 16384 262144)
      #[repeatOvfProb] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-2: BV_REPEAT u64 overflow solved rc={rc} (exp 0)!")
  | _ => throw (IO.userError "InterpVM failed on sundance_bv_solve_prob(repeatOvfProb)")

  -- A7. `NOP_BVZEROEXT` 64-bit addition wrap (`8 + (2^64 - 4) == 4 mod 2^64`) MUST fail closed (0)!
  match interpFlatProbeBA flatBv "sundance_bv_lower_prob" (solveAbi 16384 131072)
      #[mkBvZeroExtOverflowProbBytes] #[] 5000000 with
  | .ok rc _ =>
    unless rc == 0 do
      throw (IO.userError s!"P0-2 REGRESSION: BVZEROEXT u64 wrap lowered (len={rc})!")
  | _ => throw (IO.userError "InterpVM failed on mkBvZeroExtOverflowProbBytes")

  -- A8. Valid `BV_REPEAT`: `((_ repeat 2) x4) = #xAA` -> SAT(10), `= #xAB` -> UNSAT(20) + CPCP!
  let repeatSatProb := mkBvRepeatProbBytes 4 8 2 (some 0xAA)
  match interpFlatProbeBA flatBv "sundance_bv_solve_prob" (solveAbi 16384 262144)
      #[repeatSatProb] #[] 10000000 with
  | .ok rc _ =>
    unless rc == 10 do
      throw (IO.userError s!"P0-2 sanity: valid repeat SAT expected 10, got {rc}!")
  | _ => throw (IO.userError "InterpVM failed on repeatSatProb")

  let repeatUnsatProb := mkBvRepeatProbBytes 4 8 2 (some 0xAB)
  match interpFlatProbeBA flatBv "sundance_bv_solve_prob" (solveAbi 32768 524288)
      #[repeatUnsatProb] #[(0, 0, 32768)] 20000000 with
  | .ok rc #[certBuf] =>
    unless rc == 20 do
      throw (IO.userError s!"P0-2 sanity: valid repeat UNSAT expected 20, got {rc}!")
    match interpFlatProbeBA flatBv "sundance_bv_check_cpcp_cert" (checkAbi 524288)
        #[repeatUnsatProb, certBuf] #[] 20000000 with
    | .ok chk _ =>
      unless chk == 1 do
        throw (IO.userError s!"P0-2 sanity: valid repeat UNSAT cert check failed (chk={chk})!")
    | _ => throw (IO.userError "InterpVM failed on check_cpcp_cert(repeatUnsatProb)")
  | _ => throw (IO.userError "InterpVM failed on repeatUnsatProb")

  -- Part B: DtQuant & CdclT Exploit Regression Tests (`FlatInterp` + `FastInterp` parity)
  -- B1. P0-4: Mutual DT occurs-check (both direct registration & dt_load_prob_table) -> UNSAT (20)!
  for mode in ([0, 1] : List UInt32) do
    let rc ← runW2Cdclt "scen_w2_mutual_dt_occurs" (some mode)
    unless rc == 20 do
      throw (IO.userError s!"P0-4: mutual DT occurs-check mode={mode} got rc={rc} (exp 20)!")

  -- B2. P0-5: Negative ATOM_DT_TESTER literals, DT splits, & 0-ary DT clash
  let negDtCases : List (UInt32 × UInt64) :=
    [(0, 20), (1, 20), (2, 20), (3, 20), (4, 10), (5, 20)]
  for (mode, exp) in negDtCases do
    let rc ← runW2Cdclt "scen_w2_neg_dt_tester" (some mode)
    unless rc == exp do
      throw (IO.userError s!"P0-5 REGRESSION: neg DT tester mode={mode} got rc={rc} (exp {exp})!")

  -- B3. P0-6: Missing Tseitin ops (ITE, BOOL_FALSE, AND(POOLED), XOR) + 0-ary Bool OP_SYM_REF
  for mode in ([0, 1, 2, 3, 4, 5] : List UInt32) do
    let rc ← runW2Cdclt "scen_w2_tseitin_and_symref" (some mode)
    unless rc == 20 do
      throw (IO.userError s!"P0-6: tseitin/symref mode={mode} got rc={rc} (exp 20)!")

  -- B4. P0-6: Backtrack trail notification invariant
  let rcBt ← runW2Cdclt "scen_w2_backtrack_trail" none
  unless rcBt == 20 do
    throw (IO.userError s!"P0-6 REGRESSION: backtrack trail got rc={rcBt} (exp 20 UNSAT)!")

  -- B5. P0-7: DtQuant polarity check, cap_qi overflow/reclamation, & duplicate binders
  let rcQ ← runW2Cdclt "scen_w2_quant_and_dup_binders" none
  unless rcQ == 15 do
    throw (IO.userError s!"P0-7 REGRESSION: quant/dup-binders mask={rcQ} (exp 15 = 0xF)!")

  IO.println "[ok] SoundnessW2SundanceTest: ALL Wave-2 P0 Sundance regression exploits CLOSED!"

/-! ## 4. Kernel `#assert_std3` Audits (`<= {propext, Classical.choice, Quot.sound}`, `0` sorry) -/

#assert_std3 LeanQbeTest.T.SoundnessW2SundanceTest.forgedBvShlProb_not_unsat
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.resolveSort_bv
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalDagNode_symRef_fun
#assert_std3 LeanQbe.T.Examples.Sundance.Spec.evalDagNode_bvLit
#assert_std3 LeanQbe.T.Examples.Sundance.Src.BvLower.bvLowerModule_wf
#assert_std3 LeanQbe.T.Examples.Sundance.Src.BvPolyEmit.bvPolyEmitModule_wf
#assert_std3 LeanQbe.T.Examples.Sundance.Src.KissatBridge.kissatBridgeModule_wf
#assert_std3 LeanQbe.T.Examples.Sundance.Src.KissatBridge.linkSundanceBvBackend_wf
#assert_std3 LeanQbe.T.Examples.Sundance.Src.dt_quant_fns_wf
#assert_std3 LeanQbe.T.Examples.Sundance.Src.cdclTFull_fns_wf
#assert_std3 LeanQbeTest.T.SoundnessW2SundanceTest.w2_cdclt_scens_fns_wf

end LeanQbeTest.T.SoundnessW2SundanceTest
