/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FlatLemmas
import LeanQbe.T.LinkRec
import LeanQbe.T.Frontend.C0.ToFlat
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.LeanLCNF.LExprSem
import LeanQbe.T.Bootstrap0.Bridge0
import LeanQbe.T.Logic.SpecTable
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Frontend.C0.ToFlat
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Frontend.C0.RecordBytesElab
meta import LeanQbe.T.Bootstrap0.Bridge0

/-!
# C0 `call_table`, `(cyclic := true)`, `Bootstrap0/Bridge0`, & `LExprSem` Tests (`CO-1`)

Verifies Wave 2 `CO-1` (`<= std3`):
1. Surface C0 `call_table` declarations and call sites (expression, multi-return tuple & `C0_TIE2`,
   void statement, narrow index promotion, empty table, `ProjectElab` `c0_wf_of_denote`, and
   `ToFlat.compileC0Source`).
2. Acyclic `c0_decl! (wf := true)` with `c0_record_bytes!`, `Env.HasUniformTable`, 1-step
   `FrameCalc` `fcall_tbl` proofs, and closed `ModuleOk` via `Module.moduleOk_of_checkAcyclic`.
3. Cyclic / mutually recursive `c0_decl! (cyclic := true, wf := true)` through `call_table`,
   `LinkRec.checkCyclic = true`, and measure-indexed `LinkRec.ModuleRecOk`.
4. Named-SSA `LExpr.callTable` semantics (`LExpr.wp`, `LExpr.wp_callTable`) and soundness of
   `lExprToTFlat` (`lExprToTFlat_sound`, `lExprToTFlat_func_sound`, `TFlatFn.wp_of_lExpr`).
5. `Bootstrap0.Bridge0.ofTFlatModule` fail-closed rejection on `.callTable`.
6. Negative fail-closed tests (`collectLExprCalls` / `checkLModuleAcyclic` forward & self-recursive
   table targets, undeclared target, signature mismatch, name collisions, uncast 64-bit index, and
   non-table indirect call syntax).
-/

set_option autoImplicit false
set_option framecalc.check true

open Std Std.ExtHashMap
open LeanQbe.T hiding TFlatFn
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Frontend.C0

namespace LeanQbeTest.T.C0CallTableTest

/-! ## 1. Surface C0 `call_table` Forms, `ProjectElab`, & `ToFlat.compileC0Source` -/

def surfaceSrc : String := "
typedef struct {
  u32 vtag;
  u32 flags;
  u64 acc;
} AccObj;

enum {
  TAG_ADD = 0,
  TAG_SUB = 1
};

u64 op_add(u64 a, u64 b) {
  return a + b;
}

u64 op_sub(u64 a, u64 b) {
  return a - b;
}

(u64, u32) step_add(AccObj *p, u64 x) {
  u64 next = p->acc + x;
  p->acc = next;
  return (next, p->vtag);
}

(u64, u32) step_double(AccObj *p, u64 x) {
  u64 next = p->acc + (x << 1);
  p->acc = next;
  return (next, p->vtag);
}

void reset_zero(AccObj *p) {
  p->acc = 0ULL;
}

void reset_one(AccObj *p) {
  p->acc = 1ULL;
}

call_table binop_vtbl : (u64, u64) -> (u64) = { op_add, op_sub };
call_table step_vtbl : (AccObj *, u64) -> (u64, u32) = { step_add, step_double };
call_table reset_vtbl : (AccObj *) -> () = { reset_zero, reset_one };
call_table empty_vtbl : (u64) -> void = {};

u64 run_surface(AccObj *p, u8 small_idx, u64 x) {
  reset_vtbl[p->vtag](p);
  (u64 v1, u32 t1) = step_vtbl[p->vtag](p, x);
  u64 v2 = 0ULL;
  u32 t2 = 0U;
  C0_TIE2(v2, t2, step_vtbl[TAG_ADD](p, v1));
  u64 r = binop_vtbl[small_idx](v2, (u64)(t1 + t2));
  return r;
}
"

c0_decl! (wf := true) surfMod "
typedef struct {
  u32 vtag;
  u32 flags;
  u64 acc;
} AccObj;

enum {
  TAG_ADD = 0,
  TAG_SUB = 1
};

u64 op_add(u64 a, u64 b) {
  return a + b;
}

u64 op_sub(u64 a, u64 b) {
  return a - b;
}

(u64, u32) step_add(AccObj *p, u64 x) {
  u64 next = p->acc + x;
  p->acc = next;
  return (next, p->vtag);
}

(u64, u32) step_double(AccObj *p, u64 x) {
  u64 next = p->acc + (x << 1);
  p->acc = next;
  return (next, p->vtag);
}

void reset_zero(AccObj *p) {
  p->acc = 0ULL;
}

void reset_one(AccObj *p) {
  p->acc = 1ULL;
}

call_table binop_vtbl : (u64, u64) -> (u64) = { op_add, op_sub };
call_table step_vtbl : (AccObj *, u64) -> (u64, u32) = { step_add, step_double };
call_table reset_vtbl : (AccObj *) -> () = { reset_zero, reset_one };
call_table empty_vtbl : (u64) -> void = {};

u64 run_surface(AccObj *p, u8 small_idx, u64 x) {
  reset_vtbl[p->vtag](p);
  (u64 v1, u32 t1) = step_vtbl[p->vtag](p, x);
  u64 v2 = 0ULL;
  u32 t2 = 0U;
  C0_TIE2(v2, t2, step_vtbl[TAG_ADD](p, v1));
  u64 r = binop_vtbl[small_idx](v2, (u64)(t1 + t2));
  return r;
}
"

theorem surfMod_acyclic : surfMod_module.checkAcyclic = true := rfl
theorem binop_vtbl_targets : binop_vtbl.targets = ["op_add", "op_sub"] := rfl
theorem empty_vtbl_targets : empty_vtbl.targets = [] := rfl

#guard (compileC0Source ["c0_abort"] surfaceSrc).isOk

namespace ProjDenoteCheck
run_cmd do
  elabProjectC0 `projSurf
    "u64 p_inc(u64 x) { return x + 1ULL; }
     u64 p_dec(u64 x) { return x - 1ULL; }
     call_table p_tbl : (u64) -> (u64) = { p_inc, p_dec };
     u64 p_apply(u32 tag, u64 x) { return p_tbl[tag](x); }"
    (postlude := true)

run_cmd do
  let env ← Lean.getEnv
  let some lfn := (c0LFnExt.getState env).find? ``p_apply_body
    | Lean.Elab.Command.liftTermElabM <| throwError "missing p_apply_body in c0LFnExt"
  let (fuel, blob) ← match encodeLFnTFlat lfn with
    | .ok p => pure p
    | .error err => Lean.Elab.Command.liftTermElabM <| throwError err
  let (asE, rsE) := lFnSigExprs lfn
  let tfApp := Lean.mkApp3 (Lean.mkConst ``c0_decode_tflat)
    rsE (Lean.mkNatLit fuel) (Lean.mkStrLit blob)
  let decBody := Lean.mkApp3 (Lean.mkConst ``c0_denote_func) asE rsE tfApp
  let funcTy := Lean.mkApp2 (Lean.mkConst ``Func) asE rsE
  Lean.Elab.Command.liftTermElabM do
    let u ← Lean.Meta.getLevel funcTy
    let eqTy := Lean.mkApp3 (Lean.mkConst ``Eq [u]) funcTy (Lean.mkConst ``p_apply_body) decBody
    let eqPf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [u]) funcTy (Lean.mkConst ``p_apply_body)
    Lean.addDecl (.thmDecl {
      name := `LeanQbeTest.T.C0CallTableTest.ProjDenoteCheck.p_apply_decode_eq
      levelParams := [], type := eqTy, value := eqPf
    })
    let wfTy := Lean.mkApp3 (Lean.mkConst ``Func.Wf) asE rsE decBody
    let wfPf := Lean.mkApp4 (Lean.mkConst ``c0_wf_decode_func)
      asE rsE (Lean.mkNatLit fuel) (Lean.mkStrLit blob)
    Lean.addDecl (.thmDecl {
      name := `LeanQbeTest.T.C0CallTableTest.ProjDenoteCheck.p_apply_decode_wf
      levelParams := [], type := wfTy, value := wfPf
    })
end ProjDenoteCheck

/-! ## 2. Acyclic C0 `call_table` + `c0_record_bytes!` + `fcall_tbl` + `ModuleOk` -/

namespace PolyBump

c0_record_bytes! "
struct PolyCell {
  u32 vtag;
  u32 pad;
  u64 val;
};
"

c0_decl! (wf := true) polyMod "
struct PolyCell {
  u32 vtag;
  u32 pad;
  u64 val;
};

u64 cell_bump_a(struct PolyCell *p, u64 delta) {
  u64 next = p->val + delta;
  p->val = next;
  return next;
}

u64 cell_bump_b(struct PolyCell *p, u64 delta) {
  u64 next = p->val + delta;
  p->val = next;
  return next;
}

call_table cell_bump_vtbl : (struct PolyCell *, u64) -> (u64) = { cell_bump_a, cell_bump_b };

u64 poly_dispatch(struct PolyCell *p, u64 delta) {
  u32 tag = p->vtag;
  return cell_bump_vtbl[tag](p, delta);
}
"

theorem polyMod_checkAcyclic : polyMod_module.checkAcyclic = true := rfl

def cellBumpSpec : Spec [i64, i64] [i64] :=
  fun (p, delta, ()) m Q _ =>
    ∃ (s : PolyCell) (R : Mem 64 → Prop),
      (Eq (s.At p) ⋆ R) m ∧
      ∀ m', (Eq (({ s with val := s.val + delta } : PolyCell).At p) ⋆ R) m' →
        Q (s.val + delta, ()) m'

theorem cell_bump_a_spec (Γ : Env) (p delta : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : cellBumpSpec (p, delta, ()) m Q X) :
    Func.wp Γ cell_bump_a_body (p, delta, ()) m Q X := by
  rcases h with ⟨s, R, hm, hpost⟩
  dsimp only [Func.wp, cell_bump_a_body]
  sym =>
    fsteps
    framecalc

theorem cell_bump_b_spec (Γ : Env) (p delta : BitVec 64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) (h : cellBumpSpec (p, delta, ()) m Q X) :
    Func.wp Γ cell_bump_b_body (p, delta, ()) m Q X := by
  rcases h with ⟨s, R, hm, hpost⟩
  dsimp only [Func.wp, cell_bump_b_body]
  sym =>
    fsteps
    framecalc

def polyDispSpec : Spec [i64, i64] [i64] :=
  fun (p, delta, ()) m Q _ =>
    ∃ (s : PolyCell) (R : Mem 64 → Prop),
      s.vtag.toNat < 2 ∧
      (Eq (s.At p) ⋆ R) m ∧
      ∀ m', (Eq (({ s with val := s.val + delta } : PolyCell).At p) ⋆ R) m' →
        Q (s.val + delta, ()) m'

theorem poly_dispatch_spec (Γ : Env)
    (hTbl : Γ.HasUniformTable cell_bump_vtbl cellBumpSpec)
    (p delta : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : polyDispSpec (p, delta, ()) m Q X) :
    Func.wp Γ poly_dispatch_body (p, delta, ()) m Q X := by
  rcases h with ⟨s, R, htag, hm, hpost⟩
  dsimp only [Func.wp, poly_dispatch_body]
  sym =>
    fsteps
    fcall_tbl hTbl
    · fsteps
      framecalc
    · exact htag

theorem poly_dispatch_spec_auto (Γ : Env)
    (hTbl : Γ.HasUniformTable cell_bump_vtbl cellBumpSpec)
    (p delta : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (h : polyDispSpec (p, delta, ()) m Q X) :
    Func.wp Γ poly_dispatch_body (p, delta, ()) m Q X := by
  rcases h with ⟨s, R, htag, hm, hpost⟩
  dsimp only [Func.wp, poly_dispatch_body]
  sym =>
    fsteps
    fcall_tbl
    · fsteps
      framecalc
    · exact htag

def polyEnv : Env :=
  Env.ofTable
    [ SpecEntry.ofFn cell_bump_a cellBumpSpec
    , SpecEntry.ofFn cell_bump_b cellBumpSpec
    , SpecEntry.ofFn poly_dispatch polyDispSpec
    ]

theorem polyEnv_hasTable : polyEnv.HasUniformTable cell_bump_vtbl cellBumpSpec := by
  refine Env.HasTable.of_sat fun i f hget => ?_
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    intro xs m Q X h
    exact Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩
  | succ j =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      intro xs m Q X h
      exact Or.inr ⟨fun h1 => absurd h1.1 (by decide), Or.inl ⟨⟨rfl, rfl, rfl⟩, h⟩⟩
    | succ k =>
      simp at hget

theorem polyMod_ok : ModuleOk polyEnv polyMod_module := by
  refine Module.moduleOk_of_checkAcyclic polyMod_checkAcyclic ?_ ?_
  · intro fn hfn
    simp only [polyMod_module, polyMod_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · exact cell_bump_a_wf
    · exact cell_bump_b_wf
    · exact poly_dispatch_wf
  · intro fn hfn xs m Q X hspec
    simp only [polyMod_module, polyMod_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · rcases xs with ⟨p, delta, ⟨⟩⟩
      simp only [polyEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        cell_bump_a] at hspec
      rcases hspec with ⟨_, h⟩ | ⟨hne, _⟩
      · exact cell_bump_a_spec polyEnv p delta m Q X h
      · exact absurd ⟨trivial, trivial, trivial⟩ hne
    · rcases xs with ⟨p, delta, ⟨⟩⟩
      simp only [polyEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        cell_bump_a, cell_bump_b] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨_, h⟩ | ⟨hne, _⟩⟩
      · exact absurd h1.1 (by decide)
      · exact cell_bump_b_spec polyEnv p delta m Q X h
      · exact absurd ⟨trivial, trivial, trivial⟩ hne
    · rcases xs with ⟨p, delta, ⟨⟩⟩
      simp only [polyEnv, Env.ofTable, SpecEntry.ofFn, SpecEntry.cast, SpecEntry.eff,
        cell_bump_a, cell_bump_b, poly_dispatch] at hspec
      rcases hspec with ⟨h1, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨_, ⟨_, h⟩ | ⟨hne, _⟩⟩⟩
      · exact absurd h1.1 (by decide)
      · exact absurd h2.1 (by decide)
      · exact poly_dispatch_spec polyEnv polyEnv_hasTable p delta m Q X h
      · exact absurd ⟨trivial, trivial, trivial⟩ hne

end PolyBump

/-! ## 3. Cyclic / Mutually Recursive `c0_decl! (cyclic := true, wf := true)` & `LinkRec` -/

namespace CyclicCallTable

c0_decl! (cyclic := true, wf := true) cycMod "
u64 rec_dispatch(u32 n, u64 acc);

u64 rec_base(u32 n, u64 acc) {
  (void)n;
  return acc;
}

u64 rec_step(u32 n, u64 acc) {
  return rec_dispatch(n - 1U, acc + 1ULL);
}

call_table rec_vtbl : (u32, u64) -> (u64) = { rec_base, rec_step };

u64 rec_dispatch(u32 n, u64 acc) {
  u32 tag = 0U;
  if (n != 0U) {
    tag = 1U;
  }
  return rec_vtbl[tag](n, acc);
}
"

theorem cycMod_not_acyclic : cycMod_module.checkAcyclic = false := rfl
theorem cycMod_checkCyclic : LinkRec.checkCyclic cycMod_module = true := rfl

def cycMeasureSpec : Sym → Nat → Spec [i32, i64] [i64]
  | "rec_base", _, (_, acc, ()), m, Q, _ =>
    Q (acc, ()) m
  | "rec_step", k, (n, acc, ()), m, Q, _ =>
    0 < n.toNat ∧ 2 * n.toNat ≤ k ∧ Q (acc + BitVec.ofNat 64 n.toNat, ()) m
  | "rec_dispatch", k, (n, acc, ()), m, Q, _ =>
    2 * n.toNat + 1 ≤ k ∧ Q (acc + BitVec.ofNat 64 n.toNat, ()) m
  | _, _, _, _, _, _ => False

abbrev cycΓ : Nat → Env := LinkRec.envOfMeasureSpec cycMeasureSpec
abbrev emptyExtΓ : Env := fun _ _ _ _ _ _ _ => False

private theorem sub1_toNat_of_pos {n : BitVec 32} (hpos : 0 < n.toNat) :
    (n - 1#32).toNat = n.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le]
  · simp
  · exact (BitVec.le_def).mpr hpos

private theorem add_one_add_pred {acc : BitVec 64} {k : Nat} (hpos : 0 < k) :
    acc + 1#64 + BitVec.ofNat 64 (k - 1) = acc + BitVec.ofNat 64 k := by
  have hk : 1 + (k - 1) = k := by omega
  calc
    acc + 1#64 + BitVec.ofNat 64 (k - 1)
        = acc + (BitVec.ofNat 64 1 + BitVec.ofNat 64 (k - 1)) := by
          rw [BitVec.add_assoc]
    _ = acc + BitVec.ofNat 64 (1 + (k - 1)) := by rw [← BitVec.ofNat_add]
    _ = acc + BitVec.ofNat 64 k := by rw [hk]

theorem cycMod_recOk : LinkRec.ModuleRecOk cycΓ emptyExtΓ cycMod_module := by
  have hnd : cycMod_module.namesNodup :=
    Module.namesNodup_of_checkNamesNodup (by decide : cycMod_module.checkNamesNodup = true)
  refine ⟨hnd, fun fn hfn => ?_⟩
  simp only [cycMod_module, cycMod_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl
  · refine ⟨rec_base_wf, Fn.callsOk_of_checkCallsOk rfl, ?_⟩
    intro k xs m Q X hspec
    rcases xs with ⟨n, acc, ⟨⟩⟩
    rcases hspec with ⟨ha, hb, hq⟩
    cases ha; cases hb
    exact hq
  · refine ⟨rec_step_wf, Fn.callsOk_of_checkCallsOk rfl, ?_⟩
    intro k xs m Q X hspec
    rcases xs with ⟨n, acc, ⟨⟩⟩
    rcases hspec with ⟨ha, hb, hpos, hle, hq⟩
    cases ha; cases hb
    dsimp only [Func.wp, rec_step, rec_step_body, wp, Op.wp, OpCode.wp, vals, Arg.val, lift2]
    have hsub : (n - 1#32).toNat = n.toNat - 1 := sub1_toNat_of_pos hpos
    refine ⟨fun (r, ()) m' => r = (acc + 1#64) + BitVec.ofNat 64 (n - 1#32).toNat ∧ m' = m, X,
      Or.inl ⟨by simp [cycMod_module, cycMod_fns, Fn.sig, rec_dispatch],
        2 * (n.toNat - 1) + 1, by omega, rfl, rfl,
        by change 2 * (n - 1#32).toNat + 1 ≤ _; rw [hsub]; exact Nat.le_refl _, ⟨rfl, rfl⟩⟩,
      ?_, fun _ _ _ _ hx => hx⟩
    rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
    rw [hsub, add_one_add_pred hpos]
    exact hq
  · refine ⟨rec_dispatch_wf, Fn.callsOk_of_checkCallsOk rfl, ?_⟩
    intro k xs m Q X hspec
    rcases xs with ⟨n, acc, ⟨⟩⟩
    rcases hspec with ⟨ha, hb, hle, hq⟩
    cases ha; cases hb
    dsimp only [Func.wp, rec_dispatch, rec_dispatch_body, wp, Closed, Op.wp, OpCode.wp, vals,
      Arg.val, lift2, liftCmp, CmpOp.evalBits]
    intro Js hcl
    refine ⟨fun hNe => ?_, fun hEq => ?_⟩
    · have hpos : 0 < n.toNat := by
        have hne0 : n ≠ 0#32 := bne_iff_ne.mp hNe
        have hneNat : n.toNat ≠ 0 := fun h0 => hne0 (BitVec.eq_of_toNat_eq h0)
        omega
      apply hcl.1 (1#32, ()) m
      refine ⟨"rec_step", rfl,
        fun (r, ()) m' => r = acc + BitVec.ofNat 64 n.toNat ∧ m' = m, X,
        Or.inl ⟨by simp [cycMod_module, cycMod_fns, Fn.sig, rec_step],
          2 * n.toNat, by omega, rfl, rfl, hpos, Nat.le_refl _, rfl, rfl⟩,
        ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      exact hq
    · have hn0 : n = 0#32 := by simpa [bne_eq_false_iff_eq] using hEq
      subst hn0
      apply hcl.1 (0#32, ()) m
      refine ⟨"rec_base", rfl, fun (r, ()) m' => r = acc ∧ m' = m, X,
        Or.inl ⟨by simp [cycMod_module, cycMod_fns, Fn.sig, rec_base],
          0, by omega, rfl, rfl, rfl, rfl⟩,
        ?_, fun _ _ _ _ hx => hx⟩
      rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      dsimp only [wp, vals, Arg.val]
      simpa using hq

end CyclicCallTable

/-! ## 4. Named-SSA `LExpr.callTable` & `lExprToTFlat_sound` -/

namespace LExprCallTableSem

def lcnfStyleTbl : CallTable := ⟨"lcnf_apply_tbl_1", ["clo_thunk_0", "clo_thunk_1"]⟩

def applyParams : List LVar :=
  [{ id := 0, name := "fid", ty := i32 }, { id := 1, name := "arg", ty := i64 }]

/-- Guarded indirect call in `LExpr` (mirroring `LeanLCNF` `genApply`):
`if fid <u 2 then r := callTable lcnf_apply_tbl_1[fid](arg); ret r else exit "lcnf_panic"(arg)`. -/
def guardedCallTableLExpr : LExpr :=
  .let_
    { rs := [.bool], sig := [i32, i32], code := .cmp .ult i32,
      args := [.var 0 i32, .imm i32 2#32] }
    [{ id := 2, name := "in_bounds", ty := .bool }]
    (.jnz (.var 2 .bool)
      (.callTable lcnfStyleTbl [i64] [i64] (.var 0 i32) [.var 1 i64]
        [{ id := 3, name := "res", ty := i64 }]
        (.ret [i64] [.var 3 i64]))
      (.exit "lcnf_panic" [i64] [.var 1 i64]))

def guardedCallTableTf : TFlat [i64] :=
  .let_ ⟨.cmp .ult i32, (Arg.var 1, Arg.imm 2#32, ())⟩
    (.jnz (Arg.var 0)
      (.callTable lcnfStyleTbl (as := [i64]) [i64] (Arg.var 2) (Arg.var 1, ())
        (.ret (Arg.var 0, ())))
      (.exit "lcnf_panic" (as := [i64]) (Arg.var 1, ())))

theorem guardedCallTable_toFlat :
    lExprToTFlat (({} : LFlatCtx).pushVars applyParams) [i64] guardedCallTableLExpr =
      .ok guardedCallTableTf := rfl

def thunkEnv : Env :=
  Env.ofTable
    [ ⟨"clo_thunk_0", [i64], [i64], fun (x, ()) m Q _ => Q (x + 10#64, ()) m, false⟩
    , ⟨"clo_thunk_1", [i64], [i64], fun (x, ()) m Q _ => Q (x * 2#64, ()) m, false⟩
    ]

theorem guardedCallTable_tflat_wp (fid : BitVec 32) (arg : BitVec 64) (m : Mem 64) :
    Func.wp thunkEnv
      ({ name := "lcnf_apply_1", as := [i32, i64], rs := [i64],
         flat := guardedCallTableTf } : TFlatFn).toFn.body
      (fid, arg, ()) m
      (fun (r, ()) m' =>
        ((fid = 0#32 ∧ r = arg + 10#64) ∨ (fid = 1#32 ∧ r = arg * 2#64)) ∧ m' = m)
      (fun g cs ys m' =>
        2 ≤ fid.toNat ∧ g = "lcnf_panic" ∧ ∃ h : cs = [i64], ys = h ▸ (arg, ()) ∧ m' = m) := by
  refine TFlatFn.wp_of_lExpr guardedCallTable_toFlat thunkEnv (fid, arg, ()) m _ _ ?_
  refine ⟨rfl, (fid, 2#32, ()), rfl, ?_⟩
  refine ⟨decide (fid < 2#32), rfl, fun hlt => ?_, fun hge => ?_⟩
  · have hbound : fid.toNat < 2 := by
      have h1 : fid < 2#32 := of_decide_eq_true hlt
      exact (BitVec.lt_def).mp h1
    have hcases : fid = 0#32 ∨ fid = 1#32 := by
      rcases (by omega : fid.toNat = 0 ∨ fid.toNat = 1) with h0 | h1
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h1
    rcases hcases with rfl | rfl
    · refine LExpr.wp_callTable rfl rfl rfl (f := "clo_thunk_0") rfl
        (P := fun (r, ()) m' => r = arg + 10#64 ∧ m' = m)
        (E := fun _ _ _ _ => False)
        (Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩) ?_ (fun _ _ _ _ hx => False.elim hx)
      rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      exact ⟨rfl, (arg + 10#64, ()), rfl, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · refine LExpr.wp_callTable rfl rfl rfl (f := "clo_thunk_1") rfl
        (P := fun (r, ()) m' => r = arg * 2#64 ∧ m' = m)
        (E := fun _ _ _ _ => False)
        (Or.inr ⟨fun h1 => absurd h1.1 (by decide), Or.inl ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩⟩)
        ?_ (fun _ _ _ _ hx => False.elim hx)
      rintro ⟨r, ⟨⟩⟩ m' ⟨rfl, rfl⟩
      exact ⟨rfl, (arg * 2#64, ()), rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · have hgeNat : 2 ≤ fid.toNat := by
      have h1 : ¬ (fid < 2#32) := of_decide_eq_false hge
      have h2 : ¬ (fid.toNat < 2) := fun h => h1 ((BitVec.lt_def).mpr h)
      omega
    exact ⟨(arg, ()), rfl, hgeNat, rfl, rfl, rfl, rfl⟩

end LExprCallTableSem

/-! ## 5. `Bootstrap0.Bridge0` Fail-Closed Check on `.callTable` -/

theorem bridge0_rejects_callTable :
    (LeanQbe.T.Bootstrap0.ofTFlatModule
      [{ name := "f_tbl", as := [i32, i64], rs := [i64],
         flat := LExprCallTableSem.guardedCallTableTf }]
      [] ["lcnf_panic"]).isOk = false := rfl

def plainIncTf : TFlat [i64] :=
  .let_ ⟨.add i64, (Arg.var 0, Arg.imm 1#64, ())⟩ (.ret (Arg.var 0, ()))

theorem bridge0_accepts_plain_tflat :
    (LeanQbe.T.Bootstrap0.ofTFlatModule
      [{ name := "plain_inc", as := [i64], rs := [i64], flat := plainIncTf }]
      [] ["c0_abort"]).isOk = true := rfl

#guard
  (do
    let tfs ← compileC0Source ["c0_abort"] "u64 plain_inc(u64 x) { return x + 1ULL; }"
    LeanQbe.T.Bootstrap0.ofTFlatModule tfs [] ["c0_abort"]).isOk == true

/-! ## 6. Negative Fail-Closed Validation Tests -/

private meta def checkAcyclicPipeline (src : String) : Except String Unit := do
  let tu ← parseC0 src
  let lmod ← lowerTranslationUnit tu
  checkLModuleAcyclic lmod

private meta def checkCyclicPipeline (src : String) : Except String Unit := do
  let tu ← parseC0 src
  let lmod ← lowerTranslationUnit tu
  checkLModuleCyclic lmod

-- 6a. `collectLExprCalls` rejects self-recursive `call_table` when `cyclic := false`
#guard (checkAcyclicPipeline "
  u64 self_fn(u32 tag, u64 x);
  call_table self_vtbl : (u32, u64) -> (u64) = { self_fn };
  u64 self_fn(u32 tag, u64 x) { return self_vtbl[tag](tag, x); }
").isOk == false

-- 6b. `collectLExprCalls` rejects forward/mutually-recursive `call_table` when `cyclic := false`,
-- while `checkLModuleCyclic` (`cyclic := true`) accepts the exact same source!
def forwardTableSrc : String := "
  u64 fwd_target(u64 x);
  call_table fwd_vtbl : (u64) -> (u64) = { fwd_target };
  u64 caller(u32 tag, u64 x) { return fwd_vtbl[tag](x); }
  u64 fwd_target(u64 x) { return x + 1ULL; }
"

#guard (checkAcyclicPipeline forwardTableSrc).isOk == false
#guard (checkCyclicPipeline forwardTableSrc).isOk == true

-- 6c. Undeclared target in `call_table` is rejected
#guard (compileC0Source ["c0_abort"] "
  call_table bad_vtbl : (u64) -> (u64) = { no_such_fn };
  u64 f(u32 tag, u64 x) { return bad_vtbl[tag](x); }
").isOk == false

-- 6d. Target signature mismatch (parameter or return type) is rejected
#guard (compileC0Source ["c0_abort"] "
  u32 wrong_ret(u64 x) { return (u32)x; }
  call_table bad_sig_vtbl : (u64) -> (u64) = { wrong_ret };
  u64 f(u32 tag, u64 x) { return bad_sig_vtbl[tag](x); }
").isOk == false

-- 6e. Duplicate `call_table` name or collision with function name is rejected
#guard (compileC0Source ["c0_abort"] "
  u64 g(u64 x) { return x; }
  call_table dup_vtbl : (u64) -> (u64) = { g };
  call_table dup_vtbl : (u64) -> (u64) = { g };
").isOk == false

#guard (compileC0Source ["c0_abort"] "
  u64 collide(u64 x) { return x; }
  call_table collide : (u64) -> (u64) = { collide };
").isOk == false

-- 6f. Uncast 64-bit index (`u64`) is rejected (preventing silent 64->32 truncation)
#guard (compileC0Source ["c0_abort"] "
  u64 g(u64 x) { return x; }
  call_table g_vtbl : (u64) -> (u64) = { g };
  u64 bad_idx(u64 wide_idx, u64 x) { return g_vtbl[wide_idx](x); }
").isOk == false

-- 6g. Calling non-function-pointer `(*fp)(x)` on `u64 *fp` is rejected
#guard (compileC0Source ["c0_abort"] "
  u64 bad_fp(u64 *fp, u64 x) { return (*fp)(x); }
").isOk == false

-- 6h. Exit symbol `c0_abort` cannot be placed in a `call_table`
#guard (compileC0Source ["c0_abort"] "
  void c0_abort(i32 line);
  call_table abort_vtbl : (i32) -> () = { c0_abort };
").isOk == false

/-! ## 7. `<= std3` Axiom Audit -/

#assert_std3 LeanQbe.T.Frontend.C0.lExprToTFlat_sound
#assert_std3 LeanQbe.T.Frontend.C0.lBlocksToTBlocks_sound
#assert_std3 LeanQbe.T.Frontend.C0.lExprToTFlat_func_sound
#assert_std3 LeanQbe.T.Frontend.C0.TFlatFn.wp_of_lExpr
#assert_std3 LeanQbe.T.Frontend.C0.LExpr.wp_callTable
#assert_std3 LeanQbe.T.Frontend.C0.c0_wf_of_denote
#assert_std3 LeanQbe.T.Frontend.C0.c0_wf_decode_func
#assert_std3 LeanQbeTest.T.C0CallTableTest.run_surface_wf
#assert_std3 LeanQbeTest.T.C0CallTableTest.surfMod_acyclic
#assert_std3 LeanQbeTest.T.C0CallTableTest.binop_vtbl_targets
#assert_std3 LeanQbeTest.T.C0CallTableTest.empty_vtbl_targets
#assert_std3 LeanQbeTest.T.C0CallTableTest.ProjDenoteCheck.p_apply_wf
#assert_std3 LeanQbeTest.T.C0CallTableTest.ProjDenoteCheck.p_apply_decode_eq
#assert_std3 LeanQbeTest.T.C0CallTableTest.ProjDenoteCheck.p_apply_decode_wf
#assert_std3 LeanQbeTest.T.C0CallTableTest.ProjDenoteCheck.fns_wf
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.polyMod_checkAcyclic
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.cell_bump_a_spec
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.cell_bump_b_spec
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.poly_dispatch_spec
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.poly_dispatch_spec_auto
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.polyEnv_hasTable
#assert_std3 LeanQbeTest.T.C0CallTableTest.PolyBump.polyMod_ok
#assert_std3 LeanQbeTest.T.C0CallTableTest.CyclicCallTable.cycMod_not_acyclic
#assert_std3 LeanQbeTest.T.C0CallTableTest.CyclicCallTable.cycMod_checkCyclic
#assert_std3 LeanQbeTest.T.C0CallTableTest.CyclicCallTable.cycMod_recOk
#assert_std3 LeanQbeTest.T.C0CallTableTest.LExprCallTableSem.guardedCallTable_toFlat
#assert_std3 LeanQbeTest.T.C0CallTableTest.LExprCallTableSem.guardedCallTable_tflat_wp
#assert_std3 LeanQbeTest.T.C0CallTableTest.bridge0_rejects_callTable
#assert_std3 LeanQbeTest.T.C0CallTableTest.bridge0_accepts_plain_tflat

end LeanQbeTest.T.C0CallTableTest
