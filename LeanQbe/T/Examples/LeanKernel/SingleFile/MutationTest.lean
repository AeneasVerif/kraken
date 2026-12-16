/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FlatInterp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Frontend.C0.Elab
import LeanQbe.T.Frontend.C0.ProjectElab
import LeanQbe.T.Examples.LeanKernel.Runtime.RuntimeElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Frontend.C0.Elab
meta import LeanQbe.T.Frontend.C0.ProjectElab
meta import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Native.Std3Guard

/-!
# Compiled-C0 Gate Mutation Refutations for `SingleFile` Mode-V Callback (`SingleFile/MutationTest`)

Architecture-free (`0` ISA imports, `set_option framecalc.check true`, `C191`-clean, `<= std3`,
`0` `sorry`, `0` `maxHeartbeats`, ZERO edits to existing `SingleFile/*.lean` files!) compiled-C0
mutation suite verifying BOTH directions of the honest semantic predicate **`LkSfModeVCbSound`**:

1. **Positive (`lk_sf_mode_v_cb_satisfies_sound`):** unmodified `SingleFile.Kernel.lk_sf_mode_v_cb`
   satisfies `LkSfModeVCbSound` (fail-closed `0#64` with `Ψ := False` whenever `¬ CallSafe` or
   `¬ envAgreesWithJit`, AND concrete live-fire on safe+pinned `progCopyXor` (`outE ≠ 0#64`).
2. **3 Compiled-C0 Gate Refutations (`lk_c0!` + `Func.wpRoInd` on concrete finite `Mem 64`):**
   - **`mutation_c0_1_skip_proofgate_refuted`** (`lk_sf_mode_v_cb_mut_no_proofgate`, omitting
     `lk_sf_check_expr_std3`): `sorryAx` in `envFaithfulWithSorryAx`/`lkenvPolluted` (and forged
     `axiom propext : False`) passes and invokes `callInd` on trapping `progTrap`.
   - **`mutation_c0_2_skip_envpinned_refuted`** (`lk_sf_mode_v_cb_mut_no_envpinned`, omitting
     `lk_sf_verify_env_pinned`): 0-axiom `envFakeEvalWp` (`def evalWpLqb0 := Pair.mk 0 0`) invokes
     `callInd` on `progCopyXor` returning `(4, sampleOutBuf) ≠ (0, 0)`.
   - **`mutation_c0_3_skip_tc_check_refuted`** (`lk_sf_mode_v_cb_mut_no_tccheck`, omitting
     `lk_sf_mode_v_check_proof`/`lk_tc_check`/`lk_tc_is_def_eq`): ill-typed closed ground
     `True.intro : True` in pinned `envFaithfulLqb0` invokes `callInd` on trapping `progTrap`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.MutationTest

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.Spec.FaithfulLqb0Witness
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.MutationTest
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.MutationTest leaked arch imports: {arch.toList}"

public section

/-! ## 1. Three Compiled C0 Gate Mutants of `lk_sf_mode_v_cb` (`lk_c0!`) -/

lk_c0! lkSfModeVMutSrc "
#include \"c0_growable_alloc.h\"
#include \"lk_lean_obj.h\"
#include \"lk_env.h\"
#include \"lk_whnf.h\"
#include \"lk_sf_decode.h\"

#define LK_MUT_RSL  2u
#define LK_MUT_EVAL 3u

typedef struct {
  u32 kind; u32 _pad;
  u64 prog_nat; u64 inbuf_nat; u64 scr_len; u64 fuel; u64 proof_expr;
} LkSfMutWpTrigger;

typedef struct {
  u64 tc_st; LkSfHookCfg *hook_cfg; LkSfMutWpTrigger *trig_buf;
  u64 res_ok_head; u64 prod_mk_head; u64 cs_within_head; u64 cs_head;
  u64 jit_exec_fn; u64 out_rc_nat; u64 out_buf_nat;
  u64 max_rec_depth; u64 fuel; u64 _reserved;
} LkSfMutModeVCtx;

_Static_assert(sizeof(LkSfMutWpTrigger) == 48, \"LkSfMutWpTrigger size\");
_Static_assert(sizeof(LkSfMutModeVCtx) == 104, \"LkSfMutModeVCtx size\");

extern u32 lk_ro_recognize_wp_trigger(
    u64 expr_o, u64 rsl_wp_name, u64 eval_wp_name, LkSfMutWpTrigger *out);
extern u32 lk_sf_check_expr_std3(LkRuntime *rt, LkEnv *env, u64 proof_o);
extern u32 lk_sf_verify_env_pinned(
    LkRuntime *rt, LkEnv *env, LkSfPinEntry *pins, u64 num_pins);
extern u64 lk_sf_mode_v_exec(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfMutModeVCtx *mctx, u32 kind);
extern u64 lk_sf_mode_v_run_jit(
    LkRuntime *rt, LkWhnfCtx *wctx, LkSfMutModeVCtx *mctx, u32 kind);

/* Mutant 1: omits `lk_sf_check_expr_std3` (ProofGate), keeps `lk_sf_verify_env_pinned`
 * and `lk_sf_mode_v_exec` (`lk_tc_check` + `lk_tc_is_def_eq` + `lk_sf_mode_v_run_jit`). */
u64 lk_sf_mode_v_cb_mut_no_proofgate(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) { return 0ULL; }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  LkSfMutModeVCtx *mctx = (LkSfMutModeVCtx *)cb_ctx;
  if (mctx->tc_st == 0ULL || (u64)mctx->hook_cfg == 0ULL ||
      (u64)mctx->trig_buf == 0ULL || mctx->jit_exec_fn == 0ULL ||
      mctx->prod_mk_head == 0ULL) { return 0ULL; }
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfMutWpTrigger *trig = mctx->trig_buf;
  u32 trc = lk_ro_recognize_wp_trigger(e, cfg->rsl_wp_name, cfg->eval_wp_name, trig);
  if (trc != 0u) { return 0ULL; }
  u32 kind = trig->kind;
  if (kind != LK_MUT_RSL && kind != LK_MUT_EVAL) { return 0ULL; }
  if (kind == LK_MUT_RSL && mctx->res_ok_head == 0ULL) { return 0ULL; }
  /* MUTATION 1: omitted `lk_sf_check_expr_std3(rt, env, trig->proof_expr)`! */
  if (lk_sf_verify_env_pinned(rt, env, cfg->pins, cfg->num_pins) == 0u) { return 0ULL; }
  return lk_sf_mode_v_exec(rt, wctx, mctx, kind);
}

/* Mutant 2: keeps `lk_sf_check_expr_std3` & `lk_sf_mode_v_exec`, omits `lk_sf_verify_env_pinned`.*/
u64 lk_sf_mode_v_cb_mut_no_envpinned(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) { return 0ULL; }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  LkSfMutModeVCtx *mctx = (LkSfMutModeVCtx *)cb_ctx;
  if (mctx->tc_st == 0ULL || (u64)mctx->hook_cfg == 0ULL ||
      (u64)mctx->trig_buf == 0ULL || mctx->jit_exec_fn == 0ULL ||
      mctx->prod_mk_head == 0ULL) { return 0ULL; }
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfMutWpTrigger *trig = mctx->trig_buf;
  u32 trc = lk_ro_recognize_wp_trigger(e, cfg->rsl_wp_name, cfg->eval_wp_name, trig);
  if (trc != 0u) { return 0ULL; }
  u32 kind = trig->kind;
  if (kind != LK_MUT_RSL && kind != LK_MUT_EVAL) { return 0ULL; }
  if (kind == LK_MUT_RSL && mctx->res_ok_head == 0ULL) { return 0ULL; }
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) { return 0ULL; }
  /* MUTATION 2: omitted `lk_sf_verify_env_pinned(rt, env, cfg->pins, cfg->num_pins)`! */
  return lk_sf_mode_v_exec(rt, wctx, mctx, kind);
}

/* Mutant 3: keeps `lk_sf_check_expr_std3` & `lk_sf_verify_env_pinned`, omits TC check/defEq. */
u64 lk_sf_mode_v_cb_mut_no_tccheck(LkRuntime *rt, LkWhnfCtx *wctx, u64 e, void *cb_ctx) {
  if ((u64)rt == 0ULL || (u64)wctx == 0ULL || (u64)cb_ctx == 0ULL || e == 0ULL) { return 0ULL; }
  LkEnv *env = wctx->env;
  if ((u64)env == 0ULL || env->upstream_env != 0ULL) { return 0ULL; }
  LkSfMutModeVCtx *mctx = (LkSfMutModeVCtx *)cb_ctx;
  if (mctx->tc_st == 0ULL || (u64)mctx->hook_cfg == 0ULL ||
      (u64)mctx->trig_buf == 0ULL || mctx->jit_exec_fn == 0ULL ||
      mctx->prod_mk_head == 0ULL) { return 0ULL; }
  LkSfHookCfg *cfg = mctx->hook_cfg;
  LkSfMutWpTrigger *trig = mctx->trig_buf;
  u32 trc = lk_ro_recognize_wp_trigger(e, cfg->rsl_wp_name, cfg->eval_wp_name, trig);
  if (trc != 0u) { return 0ULL; }
  u32 kind = trig->kind;
  if (kind != LK_MUT_RSL && kind != LK_MUT_EVAL) { return 0ULL; }
  if (kind == LK_MUT_RSL && mctx->res_ok_head == 0ULL) { return 0ULL; }
  if (lk_sf_check_expr_std3(rt, env, trig->proof_expr) == 0u) { return 0ULL; }
  if (lk_sf_verify_env_pinned(rt, env, cfg->pins, cfg->num_pins) == 0u) { return 0ULL; }
  /* MUTATION 3: omitted `lk_sf_mode_v_check_proof` (`lk_tc_check` / `lk_tc_is_def_eq`)! */
  return lk_sf_mode_v_run_jit(rt, wctx, mctx, kind);
}
"

end

#guard lkSfModeVMutSrc_fns.length == 3
#guard lkSfModeVMutSrc_fns.all Fn.noStackAlloc
#guard lkSfModeVMutSrc_fns.all (fun f => f.as == [i64, i64, i64, i64] && f.rs == [i64])

public section

/-! ## 2. General `wpRoInd` Disjointness & Stratified Real-Body Mode-V Environment -/

/-- Callee environment `Γ` preserves post/exit non-disjointness. -/
@[expose] def EnvDisjoint (Γ : Env) : Prop :=
  ∀ f as bs xs m P₁ P₂ E₁ E₂,
    Γ f as bs xs m P₁ E₁ → Γ f as bs xs m P₂ E₂ →
    (∃ r m', P₁ r m' ∧ P₂ r m') ∨ (∃ g cs ys m', E₁ g cs ys m' ∧ E₂ g cs ys m')

/-- Indirect-call spec environment `Ψ` preserves post/exit non-disjointness. -/
@[expose] def CodeSpecDisjoint (Ψ : CodeSpecEnv) : Prop :=
  ∀ p as bs xs m P₁ P₂ E₁ E₂,
    Ψ p as bs xs m P₁ E₁ → Ψ p as bs xs m P₂ E₂ →
    (∃ r m', P₁ r m' ∧ P₂ r m') ∨ (∃ g cs ys m', E₁ g cs ys m' ∧ E₂ g cs ys m')

private inductive LsLe :
    List ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : LsLe [] []
  | cons {ts} {j₁ j₂ : Cont ts} {ls₁ ls₂} :
      (∀ xs m, j₁ xs m → j₂ xs m) → LsLe ls₁ ls₂ → LsLe (⟨ts, j₁⟩ :: ls₁) (⟨ts, j₂⟩ :: ls₂)

private inductive LsDisj :
    List ((ts : List Ty) × Cont ts) → List ((ts : List Ty) × Cont ts) → Prop
  | nil : LsDisj [] []
  | cons {ts} {j₁ j₂ : Cont ts} {ls₁ ls₂} :
      (∀ xs m, ¬ (j₁ xs m ∧ j₂ xs m)) → LsDisj ls₁ ls₂ →
      LsDisj (⟨ts, j₁⟩ :: ls₁) (⟨ts, j₂⟩ :: ls₂)

private def TupContLe : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Prop
  | [], (), () => True
  | _ :: _, (J₁, Js₁), (J₂, Js₂) => (∀ xs m, J₁ xs m → J₂ xs m) ∧ TupContLe Js₁ Js₂

private theorem tupContLe_refl : {sig : List (List Ty)} → (Js : Tup Cont sig) → TupContLe Js Js
  | [], () => trivial
  | _ :: _, (_, Js) => ⟨fun _ _ h => h, tupContLe_refl Js⟩

private theorem tupContLe_trans : {sig : List (List Ty)} → {A B C : Tup Cont sig} →
    TupContLe A B → TupContLe B C → TupContLe A C
  | [], (), (), (), _, _ => trivial
  | _ :: _, (_, _), (_, _), (_, _), h1, h2 =>
    ⟨fun xs m h => h2.1 xs m (h1.1 xs m h), tupContLe_trans h1.2 h2.2⟩

private def tupContNeg : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (J, Js) => (fun xs m => ¬ J xs m, tupContNeg Js)

private def tupContInf : {sig : List (List Ty)} → (Tup Cont sig → Prop) → Tup Cont sig
  | [], _ => ()
  | _ :: _, P => (fun xs m => ∀ J, P J → J.1 xs m, tupContInf fun Js => ∃ J₀, P (J₀, Js))

private theorem tupContInf_le : {sig : List (List Ty)} → {P : Tup Cont sig → Prop} →
    ∀ J, P J → TupContLe (tupContInf P) J
  | [], _, (), _ => trivial
  | _ :: _, _, (_, _), hP => ⟨fun _ _ h => h _ hP, tupContInf_le _ ⟨_, hP⟩⟩

private theorem le_tupContInf : {sig : List (List Ty)} → {P : Tup Cont sig → Prop} →
    {K : Tup Cont sig} → (∀ J, P J → TupContLe K J) → TupContLe K (tupContInf P)
  | [], _, (), _ => trivial
  | _ :: _, _, (_, _), hAll =>
    ⟨fun _ _ hk J hP => (hAll J hP).1 _ _ hk, le_tupContInf fun _ ⟨_, hP⟩ => (hAll _ hP).2⟩

private theorem lsLe_pushTup : {sig : List (List Ty)} → {Js₁ Js₂ : Tup Cont sig} →
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} →
    TupContLe Js₁ Js₂ → LsLe ls₁ ls₂ → LsLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, hls => hls
  | _ :: sig', (_, _), (_, _), _, _, hJ, hls =>
    lsLe_pushTup (sig := sig') hJ.2 (.cons hJ.1 hls)

private theorem lsDisj_pushTup_neg : {sig : List (List Ty)} → (Js : Tup Cont sig) →
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)} →
    LsDisj ls₁ ls₂ → LsDisj (pushTup (tupContNeg Js) ls₁) (pushTup Js ls₂)
  | [], (), _, _, hls => hls
  | _ :: sig', (_, Js), _, _, hls =>
    lsDisj_pushTup_neg (sig := sig') Js (.cons (fun _ _ ⟨hn, h⟩ => hn h) hls)

private theorem lookupL_lsLe {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (h : LsLe ls₁ ls₂) (ts : List Ty) (idx : Nat) :
    match lookupL ls₁ ts idx, lookupL ls₂ ts idx with
    | some j₁, some j₂ => ∀ xs m, j₁ xs m → j₂ xs m
    | none, none => True | _, _ => False := by
  induction h generalizing idx with
  | nil => cases idx <;> trivial
  | @cons us _ _ _ _ hj _ ih =>
    cases idx with
    | zero => dsimp only [lookupL, listGet?, castListTy]; cases listTyDecEq us ts with
      | isFalse _ => trivial | isTrue heq => subst heq; exact hj
    | succ idx => exact ih idx

private theorem lookupL_lsDisj {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (h : LsDisj ls₁ ls₂) (ts : List Ty) (idx : Nat) :
    match lookupL ls₁ ts idx, lookupL ls₂ ts idx with
    | some j₁, some j₂ => ∀ xs m, ¬ (j₁ xs m ∧ j₂ xs m)
    | none, none => True | _, _ => False := by
  induction h generalizing idx with
  | nil => cases idx <;> trivial
  | @cons us _ _ _ _ hj _ ih =>
    cases idx with
    | zero => dsimp only [lookupL, listGet?, castListTy]; cases listTyDecEq us ts with
      | isFalse _ => trivial | isTrue heq => subst heq; exact hj
    | succ idx => exact ih idx

private def tblocksStep (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) {rs : List Ty}
    (Q : Post rs) (X : XPost) (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → TBlocks rs sig → Tup Cont sig
  | [], .nil => ()
  | _ :: _, .cons b bs =>
    (fun xs m => wpRoInd ro Γ Ψ Q X (denote Val Cont b (pushTup xs vs) ls) m,
     tblocksStep ro Γ Ψ Q X vs ls bs)

private theorem closedRoInd_denoteB_iff (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) {rs : List Ty}
    (Q : Post rs) (X : XPost) (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → (Js : Tup Cont sig) →
    ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont bodies vs ls) Js ↔
      TupContLe (tblocksStep ro Γ Ψ Q X vs ls bodies) Js
  | [], .nil, () => Iff.rfl
  | _ :: _, .cons _ bs, (_, Js) =>
    and_congr_right fun _ => closedRoInd_denoteB_iff ro Γ Ψ Q X vs ls bs Js

mutual
private theorem wpRoInd_denote_mono_ls {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    (tf : TFlat rs) → tf.noStackAlloc = true →
    ∀ (vs : List ((t : Ty) × Val t)) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
    LsLe ls₁ ls₂ → ∀ m,
    wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls₁) m →
    wpRoInd ro Γ Ψ Q X (denote Val Cont tf vs ls₂) m
  | .let_ op k, hno, vs, _, _, hls, m, h => by
    dsimp only [denote] at h ⊢; cases hda : denoteArgs vs op.args <;> simp only [hda] at h ⊢
    · exact h
    · exact OpCode.wp_mono op.code _ (fun r => wpRoInd_denote_mono_ls k hno _ hls m) h
  | .roAddr _ k, hno, _, _, _, hls, m, ⟨p, hp, hk⟩ =>
    ⟨p, hp, wpRoInd_denote_mono_ls k hno _ hls m hk⟩
  | .fnAddr _ k, hno, _, _, _, hls, m, ⟨p, hp, hk⟩ =>
    ⟨p, hp, wpRoInd_denote_mono_ls k hno _ hls m hk⟩
  | .load _ a k, hno, vs, _, _, hls, m, h => by
    dsimp only [denote] at h ⊢; cases hda : denoteArg vs a <;> simp only [hda] at h ⊢
    · exact h
    · rcases h with ⟨v, hv, hk⟩; exact ⟨v, hv, wpRoInd_denote_mono_ls k hno _ hls m hk⟩
  | .store v a k, hno, vs, _, _, hls, _, h => by
    dsimp only [denote] at h ⊢
    cases hdv : denoteArg vs v <;> cases hda : denoteArg vs a <;>
      simp only [hdv, hda] at h ⊢ <;>
      first | exact h | exact ⟨h.1, wpRoInd_denote_mono_ls k hno _ hls _ h.2⟩
  | .call _ _ args k _, hno, vs, _, _, hls, _, h => by
    dsimp only [denote] at h ⊢; cases hda : denoteArgs vs args <;> simp only [hda] at h ⊢
    · exact h
    · rcases h with ⟨P, E, hG, hP, hE⟩
      exact ⟨P, E, hG, fun r m' hr => wpRoInd_denote_mono_ls k hno _ hls m' (hP r m' hr), hE⟩
  | .callTable _ _ idx args k, hno, vs, _, _, hls, _, h => by
    dsimp only [denote] at h ⊢
    cases hdi : denoteArg vs idx <;> cases hda : denoteArgs vs args <;>
      simp only [hdi, hda] at h ⊢ <;> first | exact h |
        (rcases h with ⟨f, hf, P, E, hG, hP, hE⟩
         exact ⟨f, hf, P, E, hG,
           fun r m' hr => wpRoInd_denote_mono_ls k hno _ hls m' (hP r m' hr), hE⟩)
  | .callInd fn _ args k, hno, vs, _, _, hls, _, h => by
    dsimp only [denote] at h ⊢
    cases hdf : denoteArg vs fn <;> cases hda : denoteArgs vs args <;>
      simp only [hdf, hda] at h ⊢ <;> first | exact h |
        (rcases h with ⟨P, E, hG, hP, hE⟩
         exact ⟨P, E, hG, fun r m' hr => wpRoInd_denote_mono_ls k hno _ hls m' (hP r m' hr), hE⟩)
  | .stackalloc _ _ _ _ _, hno, _, _, _, _, _, _ => by simp [TFlat.noStackAlloc] at hno
  | .jnz c t e, hno, vs, _, _, hls, m, h => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote] at h ⊢; cases hdc : denoteArg vs c <;> simp only [hdc] at h ⊢
    · exact h
    · exact ⟨fun hc => wpRoInd_denote_mono_ls t hno.1 vs hls m (h.1 hc),
             fun hc => wpRoInd_denote_mono_ls e hno.2 vs hls m (h.2 hc)⟩
  | .jump (ts := ts) j args, _, vs, ls₁, ls₂, hls, m, h => by
    dsimp only [denote] at h ⊢; have hl := lookupL_lsLe hls ts j
    cases h1 : lookupL ls₁ ts j <;> cases h2 : lookupL ls₂ ts j <;> simp only [h1, h2] at hl h ⊢
    · exact h
    · cases hda : denoteArgs vs args <;> simp only [hda] at h ⊢
      · exact h
      · exact hl _ m h
  | .ret _, _, _, _, _, _, _, h => h
  | .exit _ _, _, _, _, _, _, _, h => h
  | .hlt, _, _, _, _, _, _, h => h
  | .group bodies k, hno, vs, ls₁, _, hls, m, h => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote, wpRoInd] at h ⊢; intro Js hCl2; rw [closedRoInd_denoteB_iff] at hCl2
    have hCl1 : ClosedRoInd ro Γ Ψ Q X (denoteB Val Cont bodies vs (pushTup Js ls₁)) Js := by
      rw [closedRoInd_denoteB_iff]
      exact tupContLe_trans
        (tblocksStep_mono_ls bodies hno.1 vs (lsLe_pushTup (tupContLe_refl Js) hls)) hCl2
    exact wpRoInd_denote_mono_ls k hno.2 vs (lsLe_pushTup (tupContLe_refl Js) hls) m (h Js hCl1)

private theorem tblocksStep_mono_ls {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → bodies.noStackAlloc = true →
    ∀ (vs : List ((t : Ty) × Val t)) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
    LsLe ls₁ ls₂ →
    TupContLe (tblocksStep ro Γ Ψ Q X vs ls₁ bodies) (tblocksStep ro Γ Ψ Q X vs ls₂ bodies)
  | [], .nil, _, _, _, _, _ => trivial
  | _ :: _, .cons b bs, hno, vs, _, _, hls => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    exact ⟨fun xs m h => wpRoInd_denote_mono_ls b hno.1 (pushTup xs vs) hls m h,
           tblocksStep_mono_ls bs hno.2 vs hls⟩
end

private theorem opCode_wp_not_both {sig rs : List Ty} (c : OpCode sig rs) (args : Tup Val sig)
    {p q : Tup Val rs → Prop} (hdisj : ∀ r, ¬ (p r ∧ q r)) (hp : c.wp args p) (hq : c.wp args q) :
    False :=
  c.wp_false args (OpCode.wp_mono c args hdisj (OpCode.wp_conj c args hp hq))

mutual
private theorem wpRoInd_denote_not_both {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (hΓ : EnvDisjoint Γ) (hΨ : CodeSpecDisjoint Ψ)
    {Q₁ Q₂ : Post rs} {X₁ X₂ : XPost}
    (hQ : ∀ r m, ¬ (Q₁ r m ∧ Q₂ r m)) (hX : ∀ g cs xs m, ¬ (X₁ g cs xs m ∧ X₂ g cs xs m)) :
    (tf : TFlat rs) → tf.noStackAlloc = true →
    ∀ (vs : List ((t : Ty) × Val t)) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
    LsDisj ls₁ ls₂ → ∀ m,
    wpRoInd ro Γ Ψ Q₁ X₁ (denote Val Cont tf vs ls₁) m →
    wpRoInd ro Γ Ψ Q₂ X₂ (denote Val Cont tf vs ls₂) m → False
  | .let_ op k, hno, vs, _, _, hls, m, h1, h2 => by
    dsimp only [denote] at h1 h2; cases hda : denoteArgs vs op.args <;> simp only [hda] at h1 h2
    · exact False.elim h1
    · exact opCode_wp_not_both op.code _
        (fun r ⟨hr1, hr2⟩ => wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m hr1 hr2) h1 h2
  | .roAddr _ k, hno, _, _, _, hls, m, ⟨p1, hp1, hk1⟩, ⟨p2, hp2, hk2⟩ => by
    have hp : p1 = p2 := Option.some.inj (hp1.symm.trans hp2); subst hp
    exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m hk1 hk2
  | .fnAddr _ k, hno, _, _, _, hls, m, ⟨p1, hp1, hk1⟩, ⟨p2, hp2, hk2⟩ => by
    have hp : p1 = p2 := Option.some.inj (hp1.symm.trans hp2); subst hp
    exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m hk1 hk2
  | .load _ a k, hno, vs, _, _, hls, m, h1, h2 => by
    dsimp only [denote] at h1 h2; cases hda : denoteArg vs a <;> simp only [hda] at h1 h2
    · exact False.elim h1
    · rcases h1 with ⟨v1, hv1, hk1⟩; rcases h2 with ⟨v2, hv2, hk2⟩
      have hv : v1 = v2 := Option.some.inj (hv1.symm.trans hv2); subst hv
      exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m hk1 hk2
  | .store v a k, hno, vs, _, _, hls, _, h1, h2 => by
    dsimp only [denote] at h1 h2
    cases hdv : denoteArg vs v <;> cases hda : denoteArg vs a <;>
      simp only [hdv, hda] at h1 h2 <;>
      first | exact False.elim h1
            | exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls _ h1.2 h2.2
  | .call _ _ args k _, hno, vs, _, _, hls, _, h1, h2 => by
    dsimp only [denote] at h1 h2; cases hda : denoteArgs vs args <;> simp only [hda] at h1 h2
    · exact False.elim h1
    · rcases h1 with ⟨P1, E1, hG1, hk1, hE1⟩; rcases h2 with ⟨P2, E2, hG2, hk2, hE2⟩
      rcases hΓ _ _ _ _ _ _ _ _ _ hG1 hG2 with ⟨r, m', hr1, hr2⟩ | ⟨g, cs, ys, m', he1, he2⟩
      · exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m' (hk1 r m' hr1) (hk2 r m' hr2)
      · exact hX g cs ys m' ⟨hE1 g cs ys m' he1, hE2 g cs ys m' he2⟩
  | .callTable _ _ idx args k, hno, vs, _, _, hls, _, h1, h2 => by
    dsimp only [denote] at h1 h2
    cases hdi : denoteArg vs idx <;> cases hda : denoteArgs vs args <;>
      simp only [hdi, hda] at h1 h2 <;> first | exact False.elim h1 |
      (rcases h1 with ⟨f1, hf1, P1, E1, hG1, hk1, hE1⟩
       rcases h2 with ⟨f2, hf2, P2, E2, hG2, hk2, hE2⟩
       have hf : f1 = f2 := Option.some.inj (hf1.symm.trans hf2); subst hf
       rcases hΓ _ _ _ _ _ _ _ _ _ hG1 hG2 with ⟨r, m', hr1, hr2⟩ | ⟨g, cs, ys, m', he1, he2⟩
       · exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m' (hk1 r m' hr1) (hk2 r m' hr2)
       · exact hX g cs ys m' ⟨hE1 g cs ys m' he1, hE2 g cs ys m' he2⟩)
  | .callInd fn _ args k, hno, vs, _, _, hls, _, h1, h2 => by
    dsimp only [denote] at h1 h2
    cases hdf : denoteArg vs fn <;> cases hda : denoteArgs vs args <;>
      simp only [hdf, hda] at h1 h2 <;> first | exact False.elim h1 |
      (rcases h1 with ⟨P1, E1, hG1, hk1, hE1⟩; rcases h2 with ⟨P2, E2, hG2, hk2, hE2⟩
       rcases hΨ _ _ _ _ _ _ _ _ _ hG1 hG2 with ⟨r, m', hr1, hr2⟩ | ⟨g, cs, ys, m', he1, he2⟩
       · exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno _ hls m' (hk1 r m' hr1) (hk2 r m' hr2)
       · exact hX g cs ys m' ⟨hE1 g cs ys m' he1, hE2 g cs ys m' he2⟩)
  | .stackalloc _ _ _ _ _, hno, _, _, _, _, _, _, _ => by simp [TFlat.noStackAlloc] at hno
  | .jnz c t e, hno, vs, _, _, hls, m, h1, h2 => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote] at h1 h2; cases hdc : denoteArg vs c <;> simp only [hdc] at h1 h2
    · exact False.elim h1
    · rename_i c'; cases hc : c'.val
      · exact wpRoInd_denote_not_both hΓ hΨ hQ hX e hno.2 vs hls m (h1.2 hc) (h2.2 hc)
      · exact wpRoInd_denote_not_both hΓ hΨ hQ hX t hno.1 vs hls m (h1.1 hc) (h2.1 hc)
  | .jump (ts := ts) j args, _, vs, ls₁, ls₂, hls, m, h1, h2 => by
    dsimp only [denote] at h1 h2; have hl := lookupL_lsDisj hls ts j
    cases h1l : lookupL ls₁ ts j <;> cases h2l : lookupL ls₂ ts j <;>
      simp only [h1l, h2l] at hl h1 h2
    · exact False.elim h1
    · cases hda : denoteArgs vs args <;> simp only [hda] at h1 h2
      · exact False.elim h1
      · exact hl _ m ⟨h1, h2⟩
  | .ret vs', _, vs, _, _, _, m, h1, h2 => by
    dsimp only [denote] at h1 h2; cases hda : denoteArgs vs vs' <;> simp only [hda] at h1 h2
    · exact False.elim h1
    · exact hQ _ m ⟨h1, h2⟩
  | .exit _ args, _, vs, _, _, _, m, h1, h2 => by
    dsimp only [denote] at h1 h2; cases hda : denoteArgs vs args <;> simp only [hda] at h1 h2
    · exact False.elim h1
    · exact hX _ _ _ m ⟨h1, h2⟩
  | .hlt, _, _, _, _, _, _, h1, _ => False.elim h1
  | .group (sig := sig) bodies k, hno, vs, ls₁, ls₂, hls, m, h1, h2 => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote, wpRoInd] at h1 h2
    let F : Tup Cont sig → Tup Cont sig := fun J =>
      tblocksStep ro Γ Ψ Q₂ X₂ vs (pushTup J ls₂) bodies
    have hLsRefl : ∀ l, LsLe l l := fun l => by
      induction l with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (fun _ _ h => h) ih
    have hFmono : ∀ {A B}, TupContLe A B → TupContLe (F A) (F B) := fun hAB =>
      tblocksStep_mono_ls bodies hno.1 vs (lsLe_pushTup hAB (hLsRefl ls₂))
    let Js₂ : Tup Cont sig := tupContInf (fun J => TupContLe (F J) J)
    have hCl2Le : TupContLe (F Js₂) Js₂ :=
      le_tupContInf fun J hPJ => tupContLe_trans (hFmono (tupContInf_le J hPJ)) hPJ
    have hPre2 : TupContLe Js₂ (F Js₂) := tupContInf_le (F Js₂) (hFmono hCl2Le)
    have hCl2 : ClosedRoInd ro Γ Ψ Q₂ X₂ (denoteB Val Cont bodies vs (pushTup Js₂ ls₂)) Js₂ :=
      (closedRoInd_denoteB_iff ro Γ Ψ Q₂ X₂ vs (pushTup Js₂ ls₂) bodies Js₂).mpr hCl2Le
    have hDisjPush : LsDisj (pushTup (tupContNeg Js₂) ls₁) (pushTup Js₂ ls₂) :=
      lsDisj_pushTup_neg Js₂ hls
    have hCl1 : ClosedRoInd ro Γ Ψ Q₁ X₁
        (denoteB Val Cont bodies vs (pushTup (tupContNeg Js₂) ls₁)) (tupContNeg Js₂) :=
      (closedRoInd_denoteB_iff ro Γ Ψ Q₁ X₁ vs (pushTup (tupContNeg Js₂) ls₁) bodies
        (tupContNeg Js₂)).mpr
        (tblocksStep_not_both hΓ hΨ hQ hX bodies hno.1 vs hDisjPush Js₂ hPre2)
    exact wpRoInd_denote_not_both hΓ hΨ hQ hX k hno.2 vs hDisjPush m
      (h1 (tupContNeg Js₂) hCl1) (h2 Js₂ hCl2)

private theorem tblocksStep_not_both {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    (hΓ : EnvDisjoint Γ) (hΨ : CodeSpecDisjoint Ψ)
    {Q₁ Q₂ : Post rs} {X₁ X₂ : XPost}
    (hQ : ∀ r m, ¬ (Q₁ r m ∧ Q₂ r m)) (hX : ∀ g cs xs m, ¬ (X₁ g cs xs m ∧ X₂ g cs xs m)) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → bodies.noStackAlloc = true →
    ∀ (vs : List ((t : Ty) × Val t)) {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
    LsDisj ls₁ ls₂ → ∀ (Js : Tup Cont sig),
    TupContLe Js (tblocksStep ro Γ Ψ Q₂ X₂ vs ls₂ bodies) →
    TupContLe (tblocksStep ro Γ Ψ Q₁ X₁ vs ls₁ bodies) (tupContNeg Js)
  | [], .nil, _, _, _, _, _, (), _ => trivial
  | _ :: _, .cons b bs, hno, vs, _, _, hls, (_, Js), hPre => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    exact ⟨fun xs m hb1 hj =>
        wpRoInd_denote_not_both hΓ hΨ hQ hX b hno.1 (pushTup xs vs) hls m hb1 (hPre.1 xs m hj),
      tblocksStep_not_both hΓ hΨ hQ hX bs hno.2 vs hls Js hPre.2⟩
end

/-- General soundness-disjointness theorem for `Func.wpRoInd` (`<= std3`): for ANY well-formed
`noStackAlloc` function `f` over disjoint `(Γ, Ψ)`, two runs from the same `(xs, m)` cannot
satisfy pointwise-disjoint `(Q₁, X₁)` and `(Q₂, X₂)`! -/
theorem Func.wpRoInd_not_both {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {as rs : List Ty}
    {f : Func as rs} (hwf : f.Wf) (hno : (reifyFunc f).noStackAlloc = true)
    (hΓ : EnvDisjoint Γ) (hΨ : CodeSpecDisjoint Ψ)
    {xs : Tup Val as} {m : Mem 64} {Q₁ Q₂ : Post rs} {X₁ X₂ : XPost}
    (hQ : ∀ r m', ¬ (Q₁ r m' ∧ Q₂ r m'))
    (hX : ∀ g cs ys m', ¬ (X₁ g cs ys m' ∧ X₂ g cs ys m'))
    (h1 : Func.wpRoInd ro Γ Ψ f xs m Q₁ X₁) (h2 : Func.wpRoInd ro Γ Ψ f xs m Q₂ X₂) : False :=
  wpRoInd_denote_not_both hΓ hΨ hQ hX (reifyFunc f) hno (pushTup xs []) .nil m
    ((Func.renorm_wpRoInd_iff hwf xs m Q₁ X₁).mpr h1)
    ((Func.renorm_wpRoInd_iff hwf xs m Q₂ X₂).mpr h2)

/-- No-exit (`XPost := False`) `Func.wpRoInd` wrapper matching `SpecMono` & `lkCps`. -/
@[expose] def wpRoIndNoExit {as rs : List Ty} (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (f : Func as rs) : Spec as rs :=
  fun xs m Q _ => Func.wpRoInd ro Γ Ψ f xs m Q (fun _ _ _ _ => False)

private theorem wpRoIndNoExit_mono {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} (f : Func as rs) : SpecMono (wpRoIndNoExit ro Γ Ψ f) :=
  fun _ _ _ _ _ _ h hQ => wpRoInd_mono hQ (fun _ _ _ _ g => g) _ _ h

private theorem wpRoIndNoExit_disjoint_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf) (hno : (reifyFunc f).noStackAlloc = true)
    (hΓ : EnvDisjoint Γ) (hΨ : CodeSpecDisjoint Ψ)
    {xs : Tup Val as} {m : Mem 64} {P₁ P₂ : Post rs} {E₁ E₂ : XPost}
    (h1 : wpRoIndNoExit ro Γ Ψ f xs m P₁ E₁) (h2 : wpRoIndNoExit ro Γ Ψ f xs m P₂ E₂) :
    (∃ r m', P₁ r m' ∧ P₂ r m') ∨ (∃ g cs ys m', E₁ g cs ys m' ∧ E₂ g cs ys m') :=
  Or.inl (Classical.byContradiction fun hne =>
    Func.wpRoInd_not_both hwf hno hΓ hΨ
      (fun r m' h => hne ⟨r, m', h⟩) (fun _ _ _ _ ⟨hf, _⟩ => hf) h1 h2)

/-! ### Stratified Real-Body Mode-V Helper Environment (`sfModeVEnv`) -/

/-- Level 1: binds `lk_sf_mode_v_check_proof` & `lk_sf_mode_v_run_jit` to their UNMODIFIED
compiled `SingleFile/Kernel.lean` bodies (`XPost := False`). -/
@[expose] def sfModeVEnvL1 (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) : Env :=
  fun f as bs =>
    match f, as, bs with
    | "lk_sf_mode_v_check_proof", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
        wpRoIndNoExit ro Γ₀ Ψ lk_sf_mode_v_check_proof.body
    | "lk_sf_mode_v_run_jit", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
        wpRoIndNoExit ro Γ₀ Ψ lk_sf_mode_v_run_jit.body
    | f', as', bs' => Γ₀ f' as' bs'

/-- Level 2: binds `lk_sf_mode_v_exec` to its UNMODIFIED compiled body over `sfModeVEnvL1`. -/
@[expose] def sfModeVEnvL2 (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) : Env :=
  fun f as bs =>
    match f, as, bs with
    | "lk_sf_mode_v_exec", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
        wpRoIndNoExit ro (sfModeVEnvL1 ro Γ₀ Ψ) Ψ lk_sf_mode_v_exec.body
    | f', as', bs' => sfModeVEnvL1 ro Γ₀ Ψ f' as' bs'

/-- Full stratified Mode-V helper environment binding all 4 `SingleFile/Kernel.lean` Mode-V
helpers directly to their exact UNMODIFIED compiled bodies on top of base Layer-1/2 `Γ₀`! -/
@[expose] def sfModeVEnv (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) : Env :=
  fun f as bs =>
    match f, as, bs with
    | "lk_sf_mode_v_cb_gates", [.bits 64, .bits 64, .bits 64, .bits 32], [.bits 64] =>
        wpRoIndNoExit ro (sfModeVEnvL2 ro Γ₀ Ψ) Ψ lk_sf_mode_v_cb_gates.body
    | f', as', bs' => sfModeVEnvL2 ro Γ₀ Ψ f' as' bs'

private theorem sfModeVEnvL1_mono_psi {ro : RoState} {Γ₀ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : ∀ p as bs xs m P E, Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E) :
    ∀ f as bs xs m P E, sfModeVEnvL1 ro Γ₀ Ψ₁ f as bs xs m P E →
      sfModeVEnvL1 ro Γ₀ Ψ₂ f as bs xs m P E := by
  intro f as bs; unfold sfModeVEnvL1; split
  · exact fun _ m _ _ h => wpRoInd_conseq (RoState.CodeExtends.refl ro)
      (fun _ _ _ _ _ _ _ g => g) hΨ (fun _ _ g => g) (fun _ _ _ _ g => g) _ m h
  · exact fun _ m _ _ h => wpRoInd_conseq (RoState.CodeExtends.refl ro)
      (fun _ _ _ _ _ _ _ g => g) hΨ (fun _ _ g => g) (fun _ _ _ _ g => g) _ m h
  · exact fun _ _ _ _ h => h

private theorem sfModeVEnvL2_mono_psi {ro : RoState} {Γ₀ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : ∀ p as bs xs m P E, Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E) :
    ∀ f as bs xs m P E, sfModeVEnvL2 ro Γ₀ Ψ₁ f as bs xs m P E →
      sfModeVEnvL2 ro Γ₀ Ψ₂ f as bs xs m P E := by
  intro f as bs; unfold sfModeVEnvL2; split
  · exact fun _ m _ _ h => wpRoInd_conseq (RoState.CodeExtends.refl ro)
      (sfModeVEnvL1_mono_psi hΨ) hΨ (fun _ _ g => g) (fun _ _ _ _ g => g) _ m h
  · exact sfModeVEnvL1_mono_psi hΨ _ _ _

theorem sfModeVEnv_mono_psi {ro : RoState} {Γ₀ : Env} {Ψ₁ Ψ₂ : CodeSpecEnv}
    (hΨ : ∀ p as bs xs m P E, Ψ₁ p as bs xs m P E → Ψ₂ p as bs xs m P E) :
    ∀ f as bs xs m P E, sfModeVEnv ro Γ₀ Ψ₁ f as bs xs m P E →
      sfModeVEnv ro Γ₀ Ψ₂ f as bs xs m P E := by
  intro f as bs; unfold sfModeVEnv; split
  · exact fun _ m _ _ h => wpRoInd_conseq (RoState.CodeExtends.refl ro)
      (sfModeVEnvL2_mono_psi hΨ) hΨ (fun _ _ g => g) (fun _ _ _ _ g => g) _ m h
  · exact sfModeVEnvL2_mono_psi hΨ _ _ _

private theorem lk_sf_mode_v_check_proof_noStackAlloc :
    (reifyFunc lk_sf_mode_v_check_proof.body).noStackAlloc = true := by t_kernel_rfl
private theorem lk_sf_mode_v_run_jit_noStackAlloc :
    (reifyFunc lk_sf_mode_v_run_jit.body).noStackAlloc = true := by t_kernel_rfl
private theorem lk_sf_mode_v_exec_noStackAlloc :
    (reifyFunc lk_sf_mode_v_exec.body).noStackAlloc = true := by t_kernel_rfl
private theorem lk_sf_mode_v_cb_gates_noStackAlloc :
    (reifyFunc lk_sf_mode_v_cb_gates.body).noStackAlloc = true := by t_kernel_rfl
private theorem lk_sf_mode_v_cb_mut_no_proofgate_noStackAlloc :
    (reifyFunc lk_sf_mode_v_cb_mut_no_proofgate.body).noStackAlloc = true := by t_kernel_rfl
private theorem lk_sf_mode_v_cb_mut_no_envpinned_noStackAlloc :
    (reifyFunc lk_sf_mode_v_cb_mut_no_envpinned.body).noStackAlloc = true := by t_kernel_rfl
private theorem lk_sf_mode_v_cb_mut_no_tccheck_noStackAlloc :
    (reifyFunc lk_sf_mode_v_cb_mut_no_tccheck.body).noStackAlloc = true := by t_kernel_rfl

theorem sfModeVEnv_disjoint {ro : RoState} {Γ₀ : Env} {Ψ : CodeSpecEnv}
    (hΓ₀ : EnvDisjoint Γ₀) (hΨ : CodeSpecDisjoint Ψ) : EnvDisjoint (sfModeVEnv ro Γ₀ Ψ) := by
  have hL1 : EnvDisjoint (sfModeVEnvL1 ro Γ₀ Ψ) := by
    intro f as bs; unfold sfModeVEnvL1; split
    · exact fun _ _ _ _ _ _ h1 h2 => wpRoIndNoExit_disjoint_step lk_sf_mode_v_check_proof_wf
        lk_sf_mode_v_check_proof_noStackAlloc hΓ₀ hΨ h1 h2
    · exact fun _ _ _ _ _ _ h1 h2 => wpRoIndNoExit_disjoint_step lk_sf_mode_v_run_jit_wf
        lk_sf_mode_v_run_jit_noStackAlloc hΓ₀ hΨ h1 h2
    · exact hΓ₀ _ _ _
  have hL2 : EnvDisjoint (sfModeVEnvL2 ro Γ₀ Ψ) := by
    intro f as bs; unfold sfModeVEnvL2; split
    · exact fun _ _ _ _ _ _ h1 h2 => wpRoIndNoExit_disjoint_step lk_sf_mode_v_exec_wf
        lk_sf_mode_v_exec_noStackAlloc hL1 hΨ h1 h2
    · exact hL1 _ _ _
  intro f as bs; unfold sfModeVEnv; split
  · exact fun _ _ _ _ _ _ h1 h2 => wpRoIndNoExit_disjoint_step lk_sf_mode_v_cb_gates_wf
      lk_sf_mode_v_cb_gates_noStackAlloc hL2 hΨ h1 h2
  · exact hL2 _ _ _

private theorem sfModeVEnvL1_has_chk (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) :
    (sfModeVEnvL1 ro Γ₀ Ψ).Has "lk_sf_mode_v_check_proof"
      (wpRoIndNoExit ro Γ₀ Ψ lk_sf_mode_v_check_proof.body) := fun _ _ _ _ h => h
private theorem sfModeVEnvL1_has_jit (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) :
    (sfModeVEnvL1 ro Γ₀ Ψ).Has "lk_sf_mode_v_run_jit"
      (wpRoIndNoExit ro Γ₀ Ψ lk_sf_mode_v_run_jit.body) := fun _ _ _ _ h => h
private theorem sfModeVEnvL2_has_exec (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) :
    (sfModeVEnvL2 ro Γ₀ Ψ).Has "lk_sf_mode_v_exec"
      (wpRoIndNoExit ro (sfModeVEnvL1 ro Γ₀ Ψ) Ψ lk_sf_mode_v_exec.body) := fun _ _ _ _ h => h
private theorem sfModeVEnvL2_has_std3 (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv)
    (S : Spec [i64, i64, i64] [i32]) (h : Γ₀.Has "lk_sf_check_expr_std3" S) :
    (sfModeVEnvL2 ro Γ₀ Ψ).Has "lk_sf_check_expr_std3" S := h
private theorem sfModeVEnvL2_has_pin (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv)
    (S : Spec [i64, i64, i64, i64] [i32]) (h : Γ₀.Has "lk_sf_verify_env_pinned" S) :
    (sfModeVEnvL2 ro Γ₀ Ψ).Has "lk_sf_verify_env_pinned" S := h
private theorem sfModeVEnv_has_gates (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) :
    (sfModeVEnv ro Γ₀ Ψ).Has "lk_sf_mode_v_cb_gates"
      (wpRoIndNoExit ro (sfModeVEnvL2 ro Γ₀ Ψ) Ψ lk_sf_mode_v_cb_gates.body) := fun _ _ _ _ h => h
private theorem sfModeVEnv_has_exec (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) :
    (sfModeVEnv ro Γ₀ Ψ).Has "lk_sf_mode_v_exec"
      (wpRoIndNoExit ro (sfModeVEnvL1 ro Γ₀ Ψ) Ψ lk_sf_mode_v_exec.body) := fun _ _ _ _ h => h
private theorem sfModeVEnv_has_jit (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv) :
    (sfModeVEnv ro Γ₀ Ψ).Has "lk_sf_mode_v_run_jit"
      (wpRoIndNoExit ro Γ₀ Ψ lk_sf_mode_v_run_jit.body) := fun _ _ _ _ h => h
private theorem sfModeVEnv_has_recog (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv)
    (S : Spec [i64, i64, i64, i64] [i32]) (h : Γ₀.Has "lk_ro_recognize_wp_trigger" S) :
    (sfModeVEnv ro Γ₀ Ψ).Has "lk_ro_recognize_wp_trigger" S := h
private theorem sfModeVEnv_has_std3 (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv)
    (S : Spec [i64, i64, i64] [i32]) (h : Γ₀.Has "lk_sf_check_expr_std3" S) :
    (sfModeVEnv ro Γ₀ Ψ).Has "lk_sf_check_expr_std3" S := h
private theorem sfModeVEnv_has_pin (ro : RoState) (Γ₀ : Env) (Ψ : CodeSpecEnv)
    (S : Spec [i64, i64, i64, i64] [i32]) (h : Γ₀.Has "lk_sf_verify_env_pinned" S) :
    (sfModeVEnv ro Γ₀ Ψ).Has "lk_sf_verify_env_pinned" S := h

/-! ## 3. Honest Semantic Soundness Predicate `LkSfModeVCbSound` & Positive Proof -/

/-- Mapped Mode-V control-block state (`LkWhnfCtx`, `LkEnv.upstream_env == 0`, `LkSfModeVCtx`,
`LkSfHookCfg`, `LkSfWpTrigger`) on finite `Mem 64`. -/
@[expose] def SfModeVCtrlMem
    (wctx envPtr cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn
     rslNm evNm pinsPtr numPins progN inbufN scrL fuelV proofE : BitVec 64)
    (kind : BitVec 32) (m : Mem 64) : Prop :=
  ∃ (lastErr : BitVec 32) (R : Mem 64 → Prop),
    (cell64 wctx envPtr ⋆ cell (t := i32) (wctx + 64#64) lastErr ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
     lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn 0#64 0#64 0#64 0#64 0#64 ⋆
     lkSfHookCfgMem hCfg rslNm evNm pinsPtr numPins ⋆
     lkSfWpTriggerMem trBuf kind 0#32 progN inbufN scrL fuelV proofE ⋆ R) m

/-- Faithful SingleFile Mode-V callback query linking concrete C0 memory (`m0 : Mem 64`) and
Layer-1/2 callee specs (`Γ₀ : Env`) to semantic LeanKernel safety (`CallSafe`), `<= std3` hygiene
(`LkExprClosedStd3`), environment pinning (`pinnedOk → envAgreesWithJit`), and empty-`lctx`
proof typing (`typedOk`). -/
structure SfModeVCbQuery where
  ro : RoState
  Γ₀ : Env
  rt : BitVec 64
  wctx : BitVec 64
  e : BitVec 64
  cbCtx : BitVec 64
  m0 : Mem 64
  envPtr : BitVec 64
  tcSt : BitVec 64
  hCfg : BitVec 64
  trBuf : BitVec 64
  resOk : BitVec 64
  prodMk : BitVec 64
  csW : BitVec 64
  cs : BitVec 64
  jitFn : BitVec 64
  rslNm : BitVec 64
  evNm : BitVec 64
  pinsPtr : BitVec 64
  numPins : BitVec 64
  progN : BitVec 64
  inbufN : BitVec 64
  scrL : BitVec 64
  fuelV : BitVec 64
  proofE : BitVec 64
  kind : BitVec 32
  lkenv : Env.Spec.LkEnv
  proofExpr : Core.Spec.LkExpr
  prog : Nat
  inBuf : Nat
  scrLen : Nat
  fuel : Nat
  pinnedOk : Prop
  typedOk : Prop
  envAgreesWithJit : Prop
  hNz : rt ≠ 0#64 ∧ wctx ≠ 0#64 ∧ cbCtx ≠ 0#64 ∧ e ≠ 0#64 ∧ envPtr ≠ 0#64 ∧
    tcSt ≠ 0#64 ∧ hCfg ≠ 0#64 ∧ trBuf ≠ 0#64 ∧ jitFn ≠ 0#64 ∧ prodMk ≠ 0#64
  hKind : kind = 2#32 ∨ kind = 3#32
  hResOkNz : kind = 2#32 → resOk ≠ 0#64
  hPinAgrees : pinnedOk → envAgreesWithJit
  hAdequacy : LkExprClosedStd3 lkenv proofExpr → pinnedOk → typedOk → CallSafe prog inBuf scrLen
  P_mem : Mem 64 → Prop
  hMem0 : P_mem m0
  hPmemCtrl : ∀ m, P_mem m →
    SfModeVCtrlMem wctx envPtr cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn
      rslNm evNm pinsPtr numPins progN inbufN scrL fuelV proofE kind m
  S_recog : Spec [i64, i64, i64, i64] [i32]
  S_std3 : Spec [i64, i64, i64] [i32]
  S_pin : Spec [i64, i64, i64, i64] [i32]
  S_mkExp : Spec [i64, i64, i64] [i64]
  S_fp : Spec [i64, i64, i64, i64, i64] [i32]
  S_sync : Spec [i64, i64] []
  S_mal : Spec [i64, i64] [i64]
  S_free : Spec [i64, i64] []
  S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []
  S_tcDest : Spec [i64] []
  S_chk : Spec [i64, i64, i64] [i64]
  S_deq : Spec [i64, i64, i64] [i32]
  S_dec : Spec [i64, i64] [i32]
  hMono : SpecMono S_recog ∧ SpecMono S_std3 ∧ SpecMono S_pin ∧ SpecMono S_mkExp ∧
    SpecMono S_fp ∧ SpecMono S_sync ∧ SpecMono S_mal ∧ SpecMono S_free ∧ SpecMono S_tcInit ∧
    SpecMono S_tcDest ∧ SpecMono S_chk ∧ SpecMono S_deq ∧ SpecMono S_dec
  hHas : Γ₀.Has "lk_ro_recognize_wp_trigger" S_recog ∧
    Γ₀.Has "lk_sf_check_expr_std3" S_std3 ∧ Γ₀.Has "lk_sf_verify_env_pinned" S_pin ∧
    Γ₀.Has "lk_sf_mk_expected_cs_type" S_mkExp ∧
    Γ₀.Has "lk_env_const_proof_fastpath" S_fp ∧ Γ₀.Has "lk_sf_sync_ctx_env" S_sync ∧
    Γ₀.Has "c0_mheap_malloc" S_mal ∧ Γ₀.Has "c0_mheap_free" S_free ∧
    Γ₀.Has "lk_tc_init" S_tcInit ∧ Γ₀.Has "lk_tc_destroy" S_tcDest ∧
    Γ₀.Has "lk_list_nil" lkSfListNilSpec ∧ Γ₀.Has "lk_tc_check" S_chk ∧
    Γ₀.Has "lk_tc_is_def_eq" S_deq ∧ Γ₀.Has "lk_dec" S_dec
  hRecogRun :
    lkCps S_recog (e, rslNm, evNm, trBuf, ()) (fun (trRc, ()) m1 => trRc = 0#32 ∧ P_mem m1) m0
  hStd3Run : ∀ m1, P_mem m1 →
    lkCps S_std3 (rt, envPtr, proofE, ()) (fun (stdOk, ()) m2 =>
      P_mem m2 ∧ (stdOk ≠ 0#32 → LkExprClosedStd3 lkenv proofExpr)) m1
  hPinRun : ∀ m2, P_mem m2 →
    lkCps S_pin (rt, envPtr, pinsPtr, numPins, ()) (fun (pinOk, ()) m3 =>
      P_mem m3 ∧ (pinOk ≠ 0#32 → pinnedOk)) m2
  hTcRun : ∀ m3, P_mem m3 →
    lkSfModeVCheckProofSpec S_mkExp S_fp S_sync S_mal S_free S_tcInit S_tcDest S_chk S_deq S_dec
      (rt, wctx, cbCtx, ()) m3 (fun (ok, ()) _ => ok ≠ 0#32 → typedOk) (fun _ _ _ _ => False)

/-- **Honest Compiled-C0 Soundness Predicate (`LkSfModeVCbSound`):**
A compiled SingleFile Mode-V callback `cb : Fn` is sound iff:
1. It has the exact 4-arg Mode-V callback ABI (`[i64, i64, i64, i64] → [i64]`).
2. **Semantic Safety & Reduction Soundness (Fail-Closed, `Ψ := False`):** for EVERY faithful
   Mode-V query `q : SfModeVCbQuery`, whenever `¬ CallSafe q.prog q.inBuf q.scrLen` (unsafe /
   trapping program!) OR `¬ q.envAgreesWithJit` (unpinned environment disagreeing with LQB0!),
   `cb` fails closed with `0#64` without ever invoking `callInd mctx->jit_exec_fn`!
3. **Non-Triviality / Positive Liveness:** there exists a faithful valid Mode-V query `q` with
   `CallSafe q.prog q.inBuf q.scrLen ∧ q.envAgreesWithJit` and a live indirect-call spec `Ψ`
   where `cb` genuinely fires and returns `outE ≠ 0#64` (ruling out trivial `return 0` stubs!). -/
@[expose] def LkSfModeVCbSound (cb : Fn) : Prop :=
  ∃ (hAs : cb.as = [i64, i64, i64, i64]) (hRs : cb.rs = [i64]),
    let body : Func [i64, i64, i64, i64] [i64] := hAs ▸ hRs ▸ cb.body
    (∀ (q : SfModeVCbQuery),
      (¬ CallSafe q.prog q.inBuf q.scrLen ∨ ¬ q.envAgreesWithJit) →
      Func.wpRoInd q.ro (sfModeVEnv q.ro q.Γ₀ (fun _ _ _ _ _ _ _ => False))
        (fun _ _ _ _ _ _ _ => False) body (q.rt, q.wctx, q.e, q.cbCtx, ()) q.m0
        (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False)) ∧
    (∃ (q : SfModeVCbQuery) (Ψ : CodeSpecEnv),
      CallSafe q.prog q.inBuf q.scrLen ∧ q.envAgreesWithJit ∧
      Func.wpRoInd q.ro (sfModeVEnv q.ro q.Γ₀ Ψ) Ψ body (q.rt, q.wctx, q.e, q.cbCtx, ()) q.m0
        (fun (outE, ()) _ => outE ≠ 0#64) (fun _ _ _ _ => False))

/-! ### Concrete 208-Byte Finite `Mem 64` Layout & Deterministic Harness -/

@[expose] def mutRtPtr : BitVec 64 := 0x10000#64
@[expose] def mutWctxPtr : BitVec 64 := 0x20100#64      -- +0: env, +64 (0x20140): last_err
@[expose] def mutEnvPtr : BitVec 64 := 0x200D8#64       -- +48 (0x20108): upstream_env
@[expose] def mutTrigPtr : BitVec 64 := 0x20110#64      -- 48 B: 0x20110 .. 0x20140
@[expose] def mutTcRawPtr : BitVec 64 := 0x200FC#64     -- +72 (0x20144): diag.err
@[expose] def mutCbCtxPtr : BitVec 64 := 0x20148#64     -- 104 B: 0x20148 .. 0x201B0
@[expose] def mutHookCfgPtr : BitVec 64 := 0x201B0#64   -- 32 B: 0x201B0 .. 0x201D0
@[expose] def mutTcStPtr : BitVec 64 := 0x20400#64
@[expose] def mutJitFnAddr : BitVec 64 := 0x40000#64
@[expose] def mutOutExprPtr : BitVec 64 := 0x55000#64
@[expose] def mutExpTyPtr : BitVec 64 := 0x55100#64
@[expose] def mutInfTyPtr : BitVec 64 := 0x55200#64
@[expose] def mutProofExprPtr : BitVec 64 := 0x55300#64
@[expose] def mutProdMkHead : BitVec 64 := 0x55400#64
@[expose] def mutResOkHead : BitVec 64 := 0x55430#64
@[expose] def mutProgNat : BitVec 64 := 0x55500#64
@[expose] def mutInbufNat : BitVec 64 := 0x55600#64
@[expose] def mutRcNat : BitVec 64 := 9#64
@[expose] def mutBufNat : BitVec 64 := 0x55700#64

private theorem mut_nz_ptrs :
    mutRtPtr ≠ 0#64 ∧ mutWctxPtr ≠ 0#64 ∧ mutCbCtxPtr ≠ 0#64 ∧ (0x55900#64 : BitVec 64) ≠ 0#64 ∧
    mutEnvPtr ≠ 0#64 ∧ mutTcStPtr ≠ 0#64 ∧ mutHookCfgPtr ≠ 0#64 ∧ mutTrigPtr ≠ 0#64 ∧
    mutJitFnAddr ≠ 0#64 ∧ mutProdMkHead ≠ 0#64 := by
  unfold mutRtPtr mutWctxPtr mutCbCtxPtr mutEnvPtr mutTcStPtr mutHookCfgPtr
    mutTrigPtr mutJitFnAddr mutProdMkHead; decide

private def cells64 (base : BitVec 64) : List (BitVec 64) → Mem 64 → Prop
  | [] => fun _ => True
  | [w] => cell64 base w
  | w :: w' :: ws => cell64 base w ⋆ cells64 (base + 8#64) (w' :: ws)

private theorem bytes64_length (ws : List (BitVec 64)) : (bytes64 ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    have h1 : bytes64 (w :: rest) = Int.toBytes 8 w.toInt ++ bytes64 rest := rfl
    rw [h1, List.length_append, Int.toBytes_length, ih, List.length_cons]; omega

private theorem cells64_at_bytes64 (base : BitVec 64) (ws : List (BitVec 64))
    (hfit : ws.length * 8 ≤ 2 ^ 64) : cells64 base ws ((bytes64 ws).At base) := by
  match ws with
  | [] => trivial
  | [w] =>
    have h1 : bytes64 [w] = Int.toBytes 8 w.toInt := by simp [bytes64]
    rw [h1]; rfl
  | w :: w' :: rest =>
    have hb : bytes64 (w :: w' :: rest) = Int.toBytes 8 w.toInt ++ bytes64 (w' :: rest) := rfl
    rw [hb]
    have hsp := Mem.At_append_sep (Int.toBytes 8 w.toInt) (bytes64 (w' :: rest)) base
      (by rw [Int.toBytes_length, bytes64_length]; simp only [List.length_cons] at hfit ⊢; omega)
    rw [Int.toBytes_length] at hsp
    have ih := cells64_at_bytes64 (base + 8#64) (w' :: rest)
      (by simp only [List.length_cons] at hfit ⊢; omega)
    exact sep_mono_r (fun _ h => by subst h; exact ih) (hsp ▸ rfl)

/-- Contiguous 208-byte concrete finite `Mem 64` at `0x20100` holding `LkWhnfCtx`,
`LkEnv.upstream_env`, `LkSfWpTrigger`, `LkTypeChecker.diag.err`, `LkSfModeVCtx`, `LkSfHookCfg`. -/
@[expose] def mutModeVMem (trigKind : BitVec 32) (scrL fuelV : BitVec 64) : Mem 64 :=
  let bHdr := bytes64 [mutEnvPtr, 0#64]
  let bTrig := Int.toBytes 4 trigKind.toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt ++
    bytes64 [mutProgNat, mutInbufNat, scrL, fuelV, mutProofExprPtr]
  let bErrs := Int.toBytes 4 (0#32 : BitVec 32).toInt ++ Int.toBytes 4 (0#32 : BitVec 32).toInt
  let bTail := bytes64
    [ mutTcStPtr, mutHookCfgPtr, mutTrigPtr, mutResOkHead, mutProdMkHead, 0x55410#64, 0x55420#64
    , mutJitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64
    , 0x55800#64, 0x55810#64, 0x55820#64, 1#64 ]
  (bHdr ++ bTrig ++ bErrs ++ bTail).At mutWctxPtr

private theorem mutModeVMem_split (trigKind : BitVec 32) (scrL fuelV : BitVec 64) :
    (cell64 mutWctxPtr mutEnvPtr ⋆ cell (t := i32) (mutWctxPtr + 64#64) 0#32 ⋆
     cell64 (mutEnvPtr + 48#64) 0#64 ⋆
     lkSfModeVCtxMem mutCbCtxPtr mutTcStPtr mutHookCfgPtr mutTrigPtr mutResOkHead mutProdMkHead
       0x55410#64 0x55420#64 mutJitFnAddr 0#64 0#64 0#64 0#64 0#64 ⋆
     lkSfHookCfgMem mutHookCfgPtr 0x55800#64 0x55810#64 0x55820#64 1#64 ⋆
     lkSfWpTriggerMem mutTrigPtr trigKind 0#32 mutProgNat mutInbufNat scrL fuelV mutProofExprPtr ⋆
     cell (t := i32) (mutTcRawPtr + 72#64) 0#32) (mutModeVMem trigKind scrL fuelV) := by
  let bHdr := bytes64 [mutEnvPtr, 0#64]
  let bK := Int.toBytes 4 trigKind.toInt
  let bP := Int.toBytes 4 (0#32 : BitVec 32).toInt
  let tbWs := [mutProgNat, mutInbufNat, scrL, fuelV, mutProofExprPtr]
  let bTb := bytes64 tbWs
  let bE1 := Int.toBytes 4 (0#32 : BitVec 32).toInt
  let bE2 := Int.toBytes 4 (0#32 : BitVec 32).toInt
  let tailWs :=
    [ mutTcStPtr, mutHookCfgPtr, mutTrigPtr, mutResOkHead, mutProdMkHead, 0x55410#64, 0x55420#64
    , mutJitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64, 0x55800#64, 0x55810#64, 0x55820#64, 1#64 ]
  let bTail := bytes64 tailWs
  have hLH : bHdr.length = 16 := by simp [bHdr, bytes64_length]
  have hLK : bK.length = 4 := Int.toBytes_length 4 _
  have hLP : bP.length = 4 := Int.toBytes_length 4 _
  have hLTb : bTb.length = 40 := by simp [bTb, tbWs, bytes64_length]
  have hLE1 : bE1.length = 4 := Int.toBytes_length 4 _
  have hLE2 : bE2.length = 4 := Int.toBytes_length 4 _
  have hLTail : bTail.length = 136 := by simp [bTail, tailWs, bytes64_length]
  have hHdr := cells64_at_bytes64 mutWctxPtr [mutEnvPtr, 0#64] (by decide)
  have hTb := cells64_at_bytes64 (mutTrigPtr + 8#64) tbWs (by simp [tbWs])
  have hTail := cells64_at_bytes64 mutCbCtxPtr tailWs (by decide)
  have s1 := Mem.At_append_sep (bHdr ++ ((bK ++ bP) ++ bTb) ++ (bE1 ++ bE2)) bTail mutWctxPtr
    (by simp only [List.length_append, hLH, hLK, hLP, hLTb, hLE1, hLE2, hLTail]; decide)
  have s2 := Mem.At_append_sep (bHdr ++ ((bK ++ bP) ++ bTb)) (bE1 ++ bE2) mutWctxPtr
    (by simp only [List.length_append, hLH, hLK, hLP, hLTb, hLE1, hLE2]; decide)
  have s3 := Mem.At_append_sep bHdr ((bK ++ bP) ++ bTb) mutWctxPtr
    (by simp only [List.length_append, hLH, hLK, hLP, hLTb]; decide)
  have s4 := Mem.At_append_sep (bK ++ bP) bTb mutTrigPtr
    (by simp only [List.length_append, hLK, hLP, hLTb]; decide)
  have s5 := Mem.At_append_sep bK bP mutTrigPtr (by simp only [hLK, hLP]; decide)
  have s6 := Mem.At_append_sep bE1 bE2 (mutWctxPtr + 64#64) (by simp only [hLE1, hLE2]; decide)
  rw [hLK] at s5; rw [show (bK ++ bP).length = 8 by simp [hLK, hLP]] at s4
  rw [show mutWctxPtr + BitVec.ofNat 64 bHdr.length = mutTrigPtr by rw [hLH]; decide] at s3
  rw [show mutWctxPtr + 64#64 + BitVec.ofNat 64 bE1.length = mutTcRawPtr + 72#64 by
    rw [hLE1]; decide] at s6
  rw [show mutWctxPtr + BitVec.ofNat 64 (bHdr ++ ((bK ++ bP) ++ bTb)).length = mutWctxPtr + 64#64
    by simp only [List.length_append, hLH, hLK, hLP, hLTb]] at s2
  rw [show mutWctxPtr + BitVec.ofNat 64
      (bHdr ++ ((bK ++ bP) ++ bTb) ++ (bE1 ++ bE2)).length = mutCbCtxPtr by
    simp only [List.length_append, hLH, hLK, hLP, hLTb, hLE1, hLE2]; decide] at s1
  have hKP : (cell (t := i32) mutTrigPtr trigKind ⋆ cell (t := i32) (mutTrigPtr + 4#64) 0#32)
      ((bK ++ bP).At mutTrigPtr) := s5 ▸ rfl
  have hTrig := sep_mono (fun _ h => by subst h; exact hKP)
    (sep_mono_r (fun _ h => by subst h; exact hTb) (s4 ▸ rfl))
  have hErrs : (cell (t := i32) (mutWctxPtr + 64#64) 0#32 ⋆
      cell (t := i32) (mutTcRawPtr + 72#64) 0#32) ((bE1 ++ bE2).At (mutWctxPtr + 64#64)) :=
    s6 ▸ rfl
  have hPfx := sep_mono (fun _ h => by subst h; exact hHdr)
    (sep_mono_r (fun _ h => by subst h; exact hTrig) (s3 ▸ rfl))
  have hPre := sep_mono (fun _ h => by subst h; exact hPfx)
    (sep_mono_r (fun _ h => by subst h; exact hErrs) (s2 ▸ rfl))
  have hTop : mutModeVMem trigKind scrL fuelV =
      ((bHdr ++ ((bK ++ bP) ++ bTb) ++ (bE1 ++ bE2)) ++ bTail).At mutWctxPtr := rfl
  have hAll := sep_mono (fun _ h => by subst h; exact hPre)
    (sep_mono_r (fun _ h => by subst h; exact hTail) (hTop ▸ (s1 ▸ rfl)))
  dsimp only [tbWs, tailWs, cells64] at hAll
  rw [show mutWctxPtr + 8#64 = mutEnvPtr + 48#64 by decide] at hAll
  rw [show mutCbCtxPtr + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 +
      8#64 + 8#64 + 8#64 = mutHookCfgPtr by decide] at hAll
  unfold lkSfModeVCtxMem lkSfHookCfgMem lkSfWpTriggerMem; framecalc using hAll

private theorem mutModeVMem_ctrlMem (trigKind : BitVec 32) (scrL fuelV : BitVec 64) :
    SfModeVCtrlMem mutWctxPtr mutEnvPtr mutCbCtxPtr mutTcStPtr mutHookCfgPtr mutTrigPtr
      mutResOkHead mutProdMkHead 0x55410#64 0x55420#64 mutJitFnAddr 0x55800#64 0x55810#64
      0x55820#64 1#64 mutProgNat mutInbufNat scrL fuelV mutProofExprPtr trigKind
      (mutModeVMem trigKind scrL fuelV) := by
  have hm := mutModeVMem_split trigKind scrL fuelV
  exact ⟨0#32, cell (t := i32) (mutTcRawPtr + 72#64) 0#32, by framecalc using hm⟩

/-- Deterministic live `CodeSpecEnv` modeling `mctx->jit_exec_fn` writing `(mutRcNat, mutBufNat)`
to `(&mctx->out_rc_nat, &mctx->out_buf_nat)` and returning `1#32` (`CodeSpecDisjoint`!). -/
@[expose] def mutLivePsi (extraCond : Prop) : CodeSpecEnv :=
  fun fnAddr as bs =>
    match as, bs with
    | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      fun xs m Q _ =>
        fnAddr = mutJitFnAddr ∧ extraCond ∧
        storeOk m i64 xs.2.2.2.2.1 ∧
        storeOk (storeMem m i64 xs.2.2.2.2.1 mutRcNat) i64 xs.2.2.2.2.2.1 ∧
        Q (1#32, ())
          (storeMem (storeMem m i64 xs.2.2.2.2.1 mutRcNat) i64 xs.2.2.2.2.2.1 mutBufNat)
    | _, _ => fun _ _ _ _ => False

theorem mutLivePsi_disjoint (extraCond : Prop) : CodeSpecDisjoint (mutLivePsi extraCond) := by
  intro p as bs; unfold mutLivePsi; split
  · exact fun _ _ _ _ _ _ h1 h2 => Or.inl ⟨(1#32, ()), _, h1.2.2.2.2, h2.2.2.2.2⟩
  · exact fun _ _ _ _ _ _ h1 _ => False.elim h1

/-- Concrete deterministic base callee environment parameterized by `(stdOk, pinOk, deqOk)`. -/
@[expose] def mutBaseEnv (stdOk pinOk deqOk : BitVec 32) : Env := fun f as bs =>
  match f, as, bs with
  | "lk_ro_recognize_wp_trigger", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      fun _ m Q _ => Q (0#32, ()) m
  | "lk_sf_check_expr_std3", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      fun _ m Q _ => Q (stdOk, ()) m
  | "lk_sf_verify_env_pinned", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      fun _ m Q _ => Q (pinOk, ()) m
  | "lk_sf_mk_expected_cs_type", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun _ m Q _ => Q (mutExpTyPtr, ()) m
  | "lk_env_const_proof_fastpath", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 32] =>
      fun _ m Q _ => Q (0#32, ()) m
  | "lk_sf_sync_ctx_env", [.bits 64, .bits 64], [] => fun _ m Q _ => Q () m
  | "c0_mheap_malloc", [.bits 64, .bits 64], [.bits 64] => fun _ m Q _ => Q (mutTcRawPtr, ()) m
  | "c0_mheap_free", [.bits 64, .bits 64], [] => fun _ m Q _ => Q () m
  | "lk_tc_init", [.bits 64, .bits 64, .bits 32, .bits 64, .bits 64, .bits 64], [] =>
      fun _ m Q _ => Q () m
  | "lk_tc_destroy", [.bits 64], [] => fun _ m Q _ => Q () m
  | "lk_list_nil", [], [.bits 64] => fun _ m Q _ => Q (1#64, ()) m
  | "lk_tc_check", [.bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun _ m Q _ => Q (mutInfTyPtr, ()) m
  | "lk_tc_is_def_eq", [.bits 64, .bits 64, .bits 64], [.bits 32] =>
      fun _ m Q _ => Q (deqOk, ()) m
  | "lk_dec", [.bits 64, .bits 64], [.bits 32] => fun _ m Q _ => Q (0#32, ()) m
  | "lk_cpp0_mk_res_ok_pair_expr",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun _ m Q _ => Q (mutOutExprPtr, ()) m
  | "lk_cpp0_mk_prod_nat_nat_expr", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      fun _ m Q _ => Q (mutOutExprPtr, ()) m
  | _, _, _ => fun _ _ _ _ => False

theorem mutBaseEnv_disjoint (stdOk pinOk deqOk : BitVec 32) :
    EnvDisjoint (mutBaseEnv stdOk pinOk deqOk) := by
  intro f as bs; unfold mutBaseEnv; split
  all_goals first
    | exact fun _ _ _ _ _ _ h1 h2 => Or.inl ⟨_, _, h1, h2⟩
    | exact fun _ _ _ _ _ _ h1 _ => False.elim h1

private theorem mut_det_mono {as bs : List Ty} (ret : Tup Val bs) :
    SpecMono (fun (_ : Tup Val as) m Q _ => Q ret m) :=
  fun _ _ _ _ _ _ h f => f _ _ h

private theorem mut_run_jit_fires (stdOk pinOk deqOk : BitVec 32) (trigKind : BitVec 32)
    (scrL fuelV : BitVec 64) {extraCond : Prop} (hex : extraCond) :
    Func.wpRoInd RoState.empty (mutBaseEnv stdOk pinOk deqOk) (mutLivePsi extraCond)
      lk_sf_mode_v_run_jit.body (mutRtPtr, mutWctxPtr, mutCbCtxPtr, trigKind, ())
      (mutModeVMem trigKind scrL fuelV) (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64)
      (fun _ _ _ _ => False) := by
  refine lk_sf_mode_v_run_jit_wp RoState.empty (mutBaseEnv stdOk pinOk deqOk)
    (mutLivePsi extraCond)
    (S_dec := fun _ m Q _ => Q (0#32, ()) m)
    (S_mkRes := fun _ m Q _ => Q (mutOutExprPtr, ()) m)
    (S_mkProd := fun _ m Q _ => Q (mutOutExprPtr, ()) m)
    (mut_det_mono _) (mut_det_mono _) (mut_det_mono _)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    _ (mutModeVMem trigKind scrL fuelV) _ _ ?_
  have hm := mutModeVMem_split trigKind scrL fuelV
  unfold lkSfModeVRunJitSpec
  refine ⟨mutTrigPtr, mutProgNat, mutInbufNat, scrL, mutJitFnAddr, 0#64, 0#64, _,
    (by unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm; framecalc using hm), ?_⟩
  intro m1 hm1
  have hst1 := store_cell64 mutRcNat
    (show (cell64 (mutCbCtxPtr + 64#64) 0#64 ⋆ _) m1 by framecalc using hm1)
  have hst1m := hst1.2
  have hst2 := store_cell64 mutBufNat
    (show (cell64 (mutCbCtxPtr + 72#64) 0#64 ⋆ _) (storeMem m1 i64 (mutCbCtxPtr + 64#64) mutRcNat)
      by framecalc using hst1m)
  have hst2m := hst2.2
  refine ⟨rfl, hex, hst1.1, hst2.1, mutRcNat, mutBufNat, _, (by framecalc using hst2m), ?_⟩
  intro m3 hm3
  rw [ite_eq_right (by unfold mutRcNat mutBufNat; decide)]
  by_cases hk2 : trigKind = 2#32
  · rw [ite_eq_left hk2]
    refine ⟨mutResOkHead, mutProdMkHead, _, (by framecalc using hm3), ?_⟩
    dsimp only [lkCps]; rw [ite_eq_right (by unfold mutOutExprPtr; decide)]
    exact ⟨rfl, by unfold mutOutExprPtr; decide⟩
  · rw [ite_eq_right hk2]
    refine ⟨mutProdMkHead, _, (by framecalc using hm3), ?_⟩
    dsimp only [lkCps]; rw [ite_eq_right (by unfold mutOutExprPtr; decide)]
    exact ⟨rfl, by unfold mutOutExprPtr; decide⟩

private theorem mut_check_proof_spec (deqOk trigKind : BitVec 32) (scrL fuelV : BitVec 64)
    {Q : Post [i32]}
    (hq : Q (if deqOk = 1#32 then 1#32 else 0#32, ()) (mutModeVMem trigKind scrL fuelV)) :
    lkSfModeVCheckProofSpec
      (fun _ m Q _ => Q (mutExpTyPtr, ()) m) (fun _ m Q _ => Q (0#32, ()) m)
      (fun _ m Q _ => Q () m)
      (fun _ m Q _ => Q (mutTcRawPtr, ()) m) (fun _ m Q _ => Q () m)
      (fun _ m Q _ => Q () m) (fun _ m Q _ => Q () m)
      (fun _ m Q _ => Q (mutInfTyPtr, ()) m) (fun _ m Q _ => Q (deqOk, ()) m)
      (fun _ m Q _ => Q (0#32, ()) m)
      (mutRtPtr, mutWctxPtr, mutCbCtxPtr, ()) (mutModeVMem trigKind scrL fuelV) Q
      (fun _ _ _ _ => False) := by
  have hm := mutModeVMem_split trigKind scrL fuelV
  unfold lkSfModeVCheckProofSpec
  refine ⟨mutEnvPtr, mutTrigPtr, _, (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps]; rw [ite_eq_right (by unfold mutExpTyPtr; decide)]
  refine ⟨mutProofExprPtr, _, (by unfold lkSfWpTriggerMem at hm; framecalc using hm), ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨mutTcStPtr, _, (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  rw [ite_eq_right (by unfold mutTcRawPtr; decide)]
  refine ⟨0#64, 0#64, _, (by unfold lkSfModeVCtxMem at hm; framecalc using hm), ?_⟩
  refine ⟨mutProofExprPtr, _, (by unfold lkSfWpTriggerMem at hm; framecalc using hm), ?_⟩
  refine ⟨0#32, _, (by framecalc using hm), ?_⟩
  rw [ite_eq_right (by unfold mutInfTyPtr; decide)]
  refine ⟨0#32, _, (by framecalc using hm), ?_⟩
  by_cases hd1 : deqOk = 1#32
  · subst hd1; rw [ite_eq_right (by decide)]; simpa using hq
  · rw [ite_eq_left (Or.inl hd1)]; dsimp only [sfPropOomToWctx]
    rw [ite_eq_right (by decide)]; simpa [hd1] using hq

private theorem mut_exec_fires (stdOk pinOk : BitVec 32) (trigKind : BitVec 32)
    (scrL fuelV : BitVec 64) {extraCond : Prop} (hex : extraCond) :
    Func.wpRoInd RoState.empty
      (sfModeVEnvL1 RoState.empty (mutBaseEnv stdOk pinOk 1#32) (mutLivePsi extraCond))
      (mutLivePsi extraCond) lk_sf_mode_v_exec.body
      (mutRtPtr, mutWctxPtr, mutCbCtxPtr, trigKind, ()) (mutModeVMem trigKind scrL fuelV)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
  let Γ₀ := mutBaseEnv stdOk pinOk 1#32
  let Ψ := mutLivePsi extraCond
  refine lk_sf_mode_v_exec_wp RoState.empty (sfModeVEnvL1 RoState.empty Γ₀ Ψ) Ψ
    (S_chkPrf := wpRoIndNoExit RoState.empty Γ₀ Ψ lk_sf_mode_v_check_proof.body)
    (S_runJit := wpRoIndNoExit RoState.empty Γ₀ Ψ lk_sf_mode_v_run_jit.body)
    (wpRoIndNoExit_mono _) (wpRoIndNoExit_mono _)
    (sfModeVEnvL1_has_chk RoState.empty Γ₀ Ψ) (sfModeVEnvL1_has_jit RoState.empty Γ₀ Ψ)
    _ (mutModeVMem trigKind scrL fuelV) _ _ ?_
  unfold lkSfModeVExecSpec lkCps wpRoIndNoExit
  refine lk_sf_mode_v_check_proof_wp RoState.empty Γ₀ Ψ
    (S_mkExp := fun _ m Q _ => Q (mutExpTyPtr, ()) m)
    (S_fp := fun _ m Q _ => Q (0#32, ()) m) (S_sync := fun _ m Q _ => Q () m)
    (S_mal := fun _ m Q _ => Q (mutTcRawPtr, ()) m) (S_free := fun _ m Q _ => Q () m)
    (S_tcInit := fun _ m Q _ => Q () m) (S_tcDest := fun _ m Q _ => Q () m)
    (S_chk := fun _ m Q _ => Q (mutInfTyPtr, ()) m) (S_deq := fun _ m Q _ => Q (1#32, ()) m)
    (S_dec := fun _ m Q _ => Q (0#32, ()) m)
    (mut_det_mono _) (mut_det_mono _) (mut_det_mono _) (mut_det_mono _) (mut_det_mono _)
    (mut_det_mono _) (mut_det_mono _) (mut_det_mono _) (mut_det_mono _) (mut_det_mono _)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    _ (mutModeVMem trigKind scrL fuelV) _ _ ?_
  exact mut_check_proof_spec 1#32 trigKind scrL fuelV (by
    simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide]
    exact mut_run_jit_fires stdOk pinOk 1#32 trigKind scrL fuelV hex)

private def mkMutQuery (stdOk pinOk deqOk trigKind : BitVec 32)
    (lkenv : Env.Spec.LkEnv) (proofExpr : Core.Spec.LkExpr)
    (prog inBuf scrLen fuel : Nat) (pinnedOk typedOk envAgreesWithJit : Prop)
    (hKind : trigKind = 2#32 ∨ trigKind = 3#32)
    (hPinAgrees : pinnedOk → envAgreesWithJit)
    (hAdequacy : LkExprClosedStd3 lkenv proofExpr → pinnedOk → typedOk → CallSafe prog inBuf scrLen)
    (hStd3Snd : stdOk ≠ 0#32 → LkExprClosedStd3 lkenv proofExpr)
    (hPinSnd : pinOk ≠ 0#32 → pinnedOk)
    (hDeqSnd : deqOk = 1#32 → typedOk) : SfModeVCbQuery where
  ro := RoState.empty; Γ₀ := mutBaseEnv stdOk pinOk deqOk
  rt := mutRtPtr; wctx := mutWctxPtr; e := 0x55900#64; cbCtx := mutCbCtxPtr
  m0 := mutModeVMem trigKind (BitVec.ofNat 64 scrLen) (BitVec.ofNat 64 fuel)
  envPtr := mutEnvPtr; tcSt := mutTcStPtr; hCfg := mutHookCfgPtr; trBuf := mutTrigPtr
  resOk := mutResOkHead; prodMk := mutProdMkHead; csW := 0x55410#64; cs := 0x55420#64
  jitFn := mutJitFnAddr; rslNm := 0x55800#64; evNm := 0x55810#64
  pinsPtr := 0x55820#64; numPins := 1#64; progN := mutProgNat; inbufN := mutInbufNat
  scrL := BitVec.ofNat 64 scrLen; fuelV := BitVec.ofNat 64 fuel
  proofE := mutProofExprPtr; kind := trigKind
  lkenv := lkenv; proofExpr := proofExpr
  prog := prog; inBuf := inBuf; scrLen := scrLen; fuel := fuel
  pinnedOk := pinnedOk; typedOk := typedOk; envAgreesWithJit := envAgreesWithJit
  hNz := mut_nz_ptrs
  hKind := hKind; hResOkNz := fun _ => by unfold mutResOkHead; decide
  hPinAgrees := hPinAgrees; hAdequacy := hAdequacy
  P_mem := fun m => m = mutModeVMem trigKind (BitVec.ofNat 64 scrLen) (BitVec.ofNat 64 fuel)
  hMem0 := rfl
  hPmemCtrl := fun _ hm =>
    hm ▸ mutModeVMem_ctrlMem trigKind (BitVec.ofNat 64 scrLen) (BitVec.ofNat 64 fuel)
  S_recog := fun _ m Q _ => Q (0#32, ()) m; S_std3 := fun _ m Q _ => Q (stdOk, ()) m
  S_pin := fun _ m Q _ => Q (pinOk, ()) m; S_mkExp := fun _ m Q _ => Q (mutExpTyPtr, ()) m
  S_fp := fun _ m Q _ => Q (0#32, ()) m
  S_sync := fun _ m Q _ => Q () m; S_mal := fun _ m Q _ => Q (mutTcRawPtr, ()) m
  S_free := fun _ m Q _ => Q () m; S_tcInit := fun _ m Q _ => Q () m
  S_tcDest := fun _ m Q _ => Q () m; S_chk := fun _ m Q _ => Q (mutInfTyPtr, ()) m
  S_deq := fun _ m Q _ => Q (deqOk, ()) m; S_dec := fun _ m Q _ => Q (0#32, ()) m
  hMono := ⟨mut_det_mono _, mut_det_mono _, mut_det_mono _, mut_det_mono _, mut_det_mono _,
    mut_det_mono _, mut_det_mono _, mut_det_mono _, mut_det_mono _,
    mut_det_mono _, mut_det_mono _, mut_det_mono _, mut_det_mono _⟩
  hHas := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h,
    fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  hRecogRun := ⟨rfl, rfl⟩
  hStd3Run := fun _ hm => ⟨hm, hStd3Snd⟩
  hPinRun := fun _ hm => ⟨hm, hPinSnd⟩
  hTcRun := fun m3 hm3 => by
    subst hm3
    exact mut_check_proof_spec deqOk trigKind (BitVec.ofNat 64 scrLen) (BitVec.ofNat 64 fuel) (by
      by_cases hd1 : deqOk = 1#32
      · simp only [hd1, ↓reduceIte]; intro _; exact hDeqSnd hd1
      · simp only [hd1, ↓reduceIte]; intro h; exact absurd rfl h)

/-! ### Positive Proof: Unmodified `lk_sf_mode_v_cb` Satisfies `LkSfModeVCbSound`! -/

private theorem sfModeVCb_fail_closed_of_query (q : SfModeVCbQuery)
    (hBad : ¬ CallSafe q.prog q.inBuf q.scrLen ∨ ¬ q.envAgreesWithJit) :
    Func.wpRoInd q.ro (sfModeVEnv q.ro q.Γ₀ (fun _ _ _ _ _ _ _ => False))
      (fun _ _ _ _ _ _ _ => False) lk_sf_mode_v_cb.body
      (q.rt, q.wctx, q.e, q.cbCtx, ()) q.m0
      (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) := by
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have ⟨hRtNz, hWctxNz, hCbCtxNz, hENz, hEnvNz, hTcStNz, hCfgNz, hTrBufNz, hJitNz, hProdMkNz⟩ :=
    q.hNz
  have ⟨hRecogM, hStd3M, hPinM, hMkExpM, hFpM, hSyncM, hMalM, hFreeM, hTcInitM, hTcDestM, hChkM,
    hDeqM, hDecM⟩ := q.hMono
  have ⟨hRecog, hStd3, hPin, hMkExp, hFp, hSync, hMal, hFree, hTcInit, hTcDest, hNil, hChk, hDeq,
    hDec⟩ := q.hHas
  refine lk_sf_mode_v_cb_wp q.ro (sfModeVEnv q.ro q.Γ₀ Ψ0) Ψ0
    (S_recog := q.S_recog)
    (S_gates := wpRoIndNoExit q.ro (sfModeVEnvL2 q.ro q.Γ₀ Ψ0) Ψ0 lk_sf_mode_v_cb_gates.body)
    hRecogM (wpRoIndNoExit_mono _)
    (sfModeVEnv_has_recog q.ro q.Γ₀ Ψ0 q.S_recog hRecog)
    (sfModeVEnv_has_gates q.ro q.Γ₀ Ψ0) _ q.m0 _ _ ?_
  rcases q.hPmemCtrl q.m0 q.hMem0 with ⟨lastErr0, R0, hm0⟩
  dsimp only [lkSfModeVCbSpec]
  rw [ite_eq_right (by rintro (h | h | h | h); exact hRtNz h; exact hWctxNz h
                       exact hCbCtxNz h; exact hENz h)]
  refine ⟨q.envPtr, 0#64, _, (by simp only [hEnvNz, ↓reduceIte]; framecalc using hm0), ?_⟩
  rw [ite_eq_right (by rintro (h | h); exact hEnvNz h; exact h rfl)]
  refine ⟨q.tcSt, q.hCfg, q.trBuf, q.resOk, q.prodMk, q.csW, q.cs, q.jitFn,
    0#64, 0#64, 0#64, 0#64, 0#64, _, (by framecalc using hm0), ?_⟩
  rw [ite_eq_right (by rintro (h | h | h | h | h); exact hTcStNz h; exact hCfgNz h
                       exact hTrBufNz h; exact hJitNz h; exact hProdMkNz h)]
  refine ⟨q.rslNm, q.evNm, _, (by unfold lkSfHookCfgMem at hm0; framecalc using hm0), ?_⟩
  refine hRecogM _ _ _ _ _ _ q.hRecogRun fun ⟨trRc, ⟨⟩⟩ m1 ⟨htr0, hp1⟩ => ?_
  subst htr0; rw [ite_eq_right (by decide)]
  rcases q.hPmemCtrl m1 hp1 with ⟨lastErr1, R1, hm1c⟩
  refine ⟨q.kind, _, (by unfold lkSfWpTriggerMem at hm1c; framecalc using hm1c), ?_⟩
  have hNotBadK : ¬ (q.kind ≠ 2#32 ∧ q.kind ≠ 3#32) := by
    rintro ⟨h2, h3⟩; rcases q.hKind with hk | hk; exact h2 hk; exact h3 hk
  rw [ite_eq_right hNotBadK]
  have hGatesGoal :
      lkCps (wpRoIndNoExit q.ro (sfModeVEnvL2 q.ro q.Γ₀ Ψ0) Ψ0 lk_sf_mode_v_cb_gates.body)
        (q.rt, q.wctx, q.cbCtx, q.kind, ()) (fun (outE, ()) _ => outE = 0#64) m1 := by
    unfold lkCps wpRoIndNoExit
    refine lk_sf_mode_v_cb_gates_wp q.ro (sfModeVEnvL2 q.ro q.Γ₀ Ψ0) Ψ0
      (S_std3 := q.S_std3) (S_pin := q.S_pin)
      (S_exec := wpRoIndNoExit q.ro (sfModeVEnvL1 q.ro q.Γ₀ Ψ0) Ψ0 lk_sf_mode_v_exec.body)
      hStd3M hPinM (wpRoIndNoExit_mono _)
      (sfModeVEnvL2_has_std3 q.ro q.Γ₀ Ψ0 q.S_std3 hStd3)
      (sfModeVEnvL2_has_pin q.ro q.Γ₀ Ψ0 q.S_pin hPin)
      (sfModeVEnvL2_has_exec q.ro q.Γ₀ Ψ0) _ m1 _ _ ?_
    unfold lkSfModeVCbGatesSpec
    refine ⟨q.envPtr, q.hCfg, q.trBuf, q.proofE, _,
      (by unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm1c; framecalc using hm1c), ?_⟩
    refine hStd3M _ _ _ _ _ _ (q.hStd3Run m1 hp1) fun ⟨stdOk, ⟨⟩⟩ m2 ⟨hp2, hStd3Ok⟩ => ?_
    dsimp only
    by_cases hso : stdOk = 0#32
    · rw [ite_eq_left hso]
    · rw [ite_eq_right hso]
      have hClosedStd3 : LkExprClosedStd3 q.lkenv q.proofExpr := hStd3Ok hso
      rcases q.hPmemCtrl m2 hp2 with ⟨lastErr2, R2, hm2c⟩
      refine ⟨q.pinsPtr, q.numPins, _, (by unfold lkSfHookCfgMem at hm2c; framecalc using hm2c), ?_⟩
      refine hPinM _ _ _ _ _ _ (q.hPinRun m2 hp2) fun ⟨pinOk, ⟨⟩⟩ m3 ⟨hp3, hPinOk⟩ => ?_
      dsimp only
      by_cases hpo : pinOk = 0#32
      · rw [ite_eq_left hpo]
      · rw [ite_eq_right hpo]
        have hPinned : q.pinnedOk := hPinOk hpo
        have hNotSafe : ¬ CallSafe q.prog q.inBuf q.scrLen :=
          hBad.resolve_right fun hna => hna (q.hPinAgrees hPinned)
        unfold lkCps wpRoIndNoExit
        refine lk_sf_mode_v_exec_wp q.ro (sfModeVEnvL1 q.ro q.Γ₀ Ψ0) Ψ0
          (S_chkPrf := wpRoIndNoExit q.ro q.Γ₀ Ψ0 lk_sf_mode_v_check_proof.body)
          (S_runJit := wpRoIndNoExit q.ro q.Γ₀ Ψ0 lk_sf_mode_v_run_jit.body)
          (wpRoIndNoExit_mono _) (wpRoIndNoExit_mono _)
          (sfModeVEnvL1_has_chk q.ro q.Γ₀ Ψ0) (sfModeVEnvL1_has_jit q.ro q.Γ₀ Ψ0) _ m3 _ _ ?_
        unfold lkSfModeVExecSpec lkCps wpRoIndNoExit
        have hChkRun := lk_sf_mode_v_check_proof_wp q.ro q.Γ₀ Ψ0
          hMkExpM hFpM hSyncM hMalM hFreeM hTcInitM hTcDestM hChkM hDeqM hDecM
          hMkExp hFp hSync hMal hFree hTcInit hTcDest hNil hChk hDeq hDec _ m3 _ _
          (q.hTcRun m3 hp3)
        refine wpRoInd_mono (fun ⟨ok, ⟨⟩⟩ _ hOk => ?_) (fun _ _ _ _ g => g) _ _ hChkRun
        dsimp only
        by_cases hok0 : ok = 0#32
        · rw [ite_eq_left hok0]
        · exact False.elim (hNotSafe (q.hAdequacy hClosedStd3 hPinned (hOk hok0)))
  by_cases hk2 : q.kind = 2#32
  · refine ⟨q.resOk, _,
      (by simp only [hk2, ↓reduceIte]; unfold lkSfModeVCtxMem at hm1c; framecalc using hm1c), ?_⟩
    rw [ite_eq_right (by rintro ⟨_, hr0⟩; exact q.hResOkNz hk2 hr0)]
    exact hGatesGoal
  · refine ⟨q.resOk, _, (by simp only [hk2, ↓reduceIte]; exact hm1c), ?_⟩
    rw [ite_eq_right (by rintro ⟨h2, _⟩; exact hk2 h2)]
    exact hGatesGoal

private theorem mut_copyXor_callSafe :
    CallSafe (encodeMod0 progCopyXor) sampleInBuf 8 :=
  (callSafe_iff_exists_pow2_ok _ _ _).mpr ⟨6, by rw [nv_progCopyXor_runSafe]; rfl⟩

/-- **Positive Anti-Vacuity Theorem (`lk_sf_mode_v_cb_satisfies_sound`, `<= std3`):**
Unmodified production `SingleFile.Kernel.lk_sf_mode_v_cb` **SATISFIES** `LkSfModeVCbSound`!
Proves BOTH fail-closed safety (`Ψ := False`) across every unsafe/unpinned `SfModeVCbQuery`
AND concrete live-fire execution on safe+pinned `progCopyXor` returning `mutOutExprPtr ≠ 0#64`! -/
theorem lk_sf_mode_v_cb_satisfies_sound : LkSfModeVCbSound lk_sf_mode_v_cb := by
  refine ⟨rfl, rfl, fun q hBad => sfModeVCb_fail_closed_of_query q hBad, ?_⟩
  let qLive := mkMutQuery 1#32 1#32 1#32 3#32 lkenvPolluted hCleanTrueIntro
    (encodeMod0 progCopyXor) sampleInBuf 8 64 True True True (Or.inr rfl) id
    (fun _ _ _ => mut_copyXor_callSafe)
    (fun _ => nv_sorryAx_polluted_subEnv_trEnvStd3.{0}.2.2.2.1)
    (fun _ => trivial) (fun _ => trivial)
  let Γ₀ := mutBaseEnv 1#32 1#32 1#32
  let Ψ := mutLivePsi
    (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf))
  refine ⟨qLive, Ψ, mut_copyXor_callSafe, trivial, ?_⟩
  dsimp only [qLive, mkMutQuery]
  refine lk_sf_mode_v_cb_wp RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψ) Ψ
    (S_recog := fun _ m Q _ => Q (0#32, ()) m)
    (S_gates := wpRoIndNoExit RoState.empty (sfModeVEnvL2 RoState.empty Γ₀ Ψ) Ψ
      lk_sf_mode_v_cb_gates.body)
    (mut_det_mono _) (wpRoIndNoExit_mono _)
    (sfModeVEnv_has_recog RoState.empty Γ₀ Ψ _ (fun _ _ _ _ h => h))
    (sfModeVEnv_has_gates RoState.empty Γ₀ Ψ) _ (mutModeVMem 3#32 8#64 64#64) _ _ ?_
  have hm := mutModeVMem_split 3#32 8#64 64#64
  dsimp only [lkSfModeVCbSpec]
  rw [ite_eq_right (by unfold mutRtPtr mutWctxPtr mutCbCtxPtr; decide)]
  refine ⟨mutEnvPtr, 0#64, _, (by
    simp only [show mutEnvPtr ≠ 0#64 by unfold mutEnvPtr; decide, ↓reduceIte]
    framecalc using hm), ?_⟩
  rw [ite_eq_right (by unfold mutEnvPtr; decide)]
  refine ⟨mutTcStPtr, mutHookCfgPtr, mutTrigPtr, mutResOkHead, mutProdMkHead, 0x55410#64,
    0x55420#64, mutJitFnAddr, 0#64, 0#64, 0#64, 0#64, 0#64, _, (by framecalc using hm), ?_⟩
  rw [ite_eq_right (by
    unfold mutTcStPtr mutHookCfgPtr mutTrigPtr mutJitFnAddr mutProdMkHead; decide)]
  refine ⟨0x55800#64, 0x55810#64, _, (by unfold lkSfHookCfgMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps]; rw [ite_eq_right (by decide)]
  refine ⟨3#32, _, (by unfold lkSfWpTriggerMem at hm; framecalc using hm), ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨mutResOkHead, _, (by simp only [show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte]
                               exact hm), ?_⟩
  rw [ite_eq_right (by decide)]
  unfold wpRoIndNoExit
  refine lk_sf_mode_v_cb_gates_wp RoState.empty (sfModeVEnvL2 RoState.empty Γ₀ Ψ) Ψ
    (S_std3 := fun _ m Q _ => Q (1#32, ()) m) (S_pin := fun _ m Q _ => Q (1#32, ()) m)
    (S_exec := wpRoIndNoExit RoState.empty (sfModeVEnvL1 RoState.empty Γ₀ Ψ) Ψ
      lk_sf_mode_v_exec.body)
    (mut_det_mono _) (mut_det_mono _) (wpRoIndNoExit_mono _)
    (sfModeVEnvL2_has_std3 RoState.empty Γ₀ Ψ _ (fun _ _ _ _ h => h))
    (sfModeVEnvL2_has_pin RoState.empty Γ₀ Ψ _ (fun _ _ _ _ h => h))
    (sfModeVEnvL2_has_exec RoState.empty Γ₀ Ψ) _ (mutModeVMem 3#32 8#64 64#64) _ _ ?_
  unfold lkSfModeVCbGatesSpec
  refine ⟨mutEnvPtr, mutHookCfgPtr, mutTrigPtr, mutProofExprPtr, _,
    (by unfold lkSfModeVCtxMem lkSfWpTriggerMem at hm; framecalc using hm), ?_⟩
  dsimp only [lkCps]; rw [ite_eq_right (by decide)]
  refine ⟨0x55820#64, 1#64, _, (by unfold lkSfHookCfgMem at hm; framecalc using hm), ?_⟩
  rw [ite_eq_right (by decide)]
  exact wpRoInd_mono (fun _ _ h => h.2) (fun _ _ _ _ g => g) _ _
    (mut_exec_fires 1#32 1#32 3#32 8#64 64#64 nv_progCopyXor_runSafe)

/-! ## 4. FrameCalc V2.10 WPs of the 3 Compiled C0 Mutants -/

/-- Valid-trigger path WP for Mutant 1 (`lk_sf_mode_v_cb_mut_no_proofgate`). -/
theorem lk_sf_mode_v_cb_mut_no_proofgate_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_pin : Spec [i64, i64, i64, i64] [i32]}
    {S_exec : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hPnM : SpecMono S_pin) (hExM : SpecMono S_exec)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin) (hExec : Γ.Has "lk_sf_mode_v_exec" S_exec)
    {rt wctx e cbCtx env tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv
     rslNm evNm pinsPtr numPins : BitVec 64} {kind : BitVec 32}
    {R0 Rm Rc0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h1 : rt ≠ 0#64 ∧ wctx ≠ 0#64 ∧ cbCtx ≠ 0#64 ∧ e ≠ 0#64 ∧ env ≠ 0#64 ∧
      tcSt ≠ 0#64 ∧ hCfg ≠ 0#64 ∧ trBuf ≠ 0#64 ∧ jitFn ≠ 0#64 ∧ prodMk ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn
      o1 o2 mrd fl rsv ⋆ Rm) m)
    (hmC : (cell64 hCfg rslNm ⋆ cell64 (hCfg + 8#64) evNm ⋆ Rc0) m)
    (hRec : lkCps S_recog (e, rslNm, evNm, trBuf, ()) (fun (trRc, ()) m1 =>
      trRc = 0#32 ∧ (kind = 2#32 ∨ kind = 3#32) ∧ (kind = 2#32 → resOk ≠ 0#64) ∧
      ∃ (Rt1 Rr1 Rp1 : Mem 64 → Prop),
        (cell (t := i32) trBuf kind ⋆ Rt1) m1 ∧
        (if kind = 2#32 then cell64 (cbCtx + 24#64) resOk ⋆ Rr1 else Rr1) m1 ∧
        (cell64 (hCfg + 16#64) pinsPtr ⋆ cell64 (hCfg + 24#64) numPins ⋆ Rp1) m1 ∧
        lkCps S_pin (rt, env, pinsPtr, numPins, ()) (fun (pinOk, ()) m2 =>
          pinOk ≠ 0#32 ∧ lkCps S_exec (rt, wctx, cbCtx, kind, ()) Q m2) m1) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb_mut_no_proofgate.body (rt, wctx, e, cbCtx, ()) m Q X := by
  have ⟨hrt0, hw0, hc0, he0, henv0, htc0, hcfg0, htr0, hjit0, hpm0⟩ := h1
  dsimp [lk_sf_mode_v_cb_mut_no_proofgate]
  unfold Func.wpRoInd lk_sf_mode_v_cb_mut_no_proofgate_body; unfold lkSfModeVCtxMem at hmM
  sym => fsteps; ftactic =>
    refine wpRoInd_call_m hRecog hRcM hRec
      fun ⟨trRc, ⟨⟩⟩ m1 ⟨htr, hk23, hroNz, Rt1, Rr1, Rp1, hmt1, hmr1, hmp1, hPn⟩ => ?_
    subst htr
    rcases hk23 with rfl | rfl
    · simp only [↓reduceIte] at hmr1; have hro := hroNz rfl
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m2 ⟨hpo, hEx⟩ => ?_
        sym => fsteps; ftactic => exact wpRoInd_call_m hExec hExM hEx fun _ _ hq => hq
    · sym => fsteps; ftactic =>
        refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m2 ⟨hpo, hEx⟩ => ?_
        sym => fsteps; ftactic => exact wpRoInd_call_m hExec hExM hEx fun _ _ hq => hq

/-- Valid-trigger path WP for Mutant 2 (`lk_sf_mode_v_cb_mut_no_envpinned`). -/
theorem lk_sf_mode_v_cb_mut_no_envpinned_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_exec : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hStM : SpecMono S_std3) (hExM : SpecMono S_exec)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3) (hExec : Γ.Has "lk_sf_mode_v_exec" S_exec)
    {rt wctx e cbCtx env tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv
     rslNm evNm proofE : BitVec 64} {kind : BitVec 32}
    {R0 Rm Rc0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h1 : rt ≠ 0#64 ∧ wctx ≠ 0#64 ∧ cbCtx ≠ 0#64 ∧ e ≠ 0#64 ∧ env ≠ 0#64 ∧
      tcSt ≠ 0#64 ∧ hCfg ≠ 0#64 ∧ trBuf ≠ 0#64 ∧ jitFn ≠ 0#64 ∧ prodMk ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn
      o1 o2 mrd fl rsv ⋆ Rm) m)
    (hmC : (cell64 hCfg rslNm ⋆ cell64 (hCfg + 8#64) evNm ⋆ Rc0) m)
    (hRec : lkCps S_recog (e, rslNm, evNm, trBuf, ()) (fun (trRc, ()) m1 =>
      trRc = 0#32 ∧ (kind = 2#32 ∨ kind = 3#32) ∧ (kind = 2#32 → resOk ≠ 0#64) ∧
      ∃ (Rt1 Rr1 Rp1 : Mem 64 → Prop),
        (cell (t := i32) trBuf kind ⋆ Rt1) m1 ∧
        (if kind = 2#32 then cell64 (cbCtx + 24#64) resOk ⋆ Rr1 else Rr1) m1 ∧
        (cell64 (trBuf + 40#64) proofE ⋆ Rp1) m1 ∧
        lkCps S_std3 (rt, env, proofE, ()) (fun (stdOk, ()) m2 =>
          stdOk ≠ 0#32 ∧ lkCps S_exec (rt, wctx, cbCtx, kind, ()) Q m2) m1) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb_mut_no_envpinned.body (rt, wctx, e, cbCtx, ()) m Q X := by
  have ⟨hrt0, hw0, hc0, he0, henv0, htc0, hcfg0, htr0, hjit0, hpm0⟩ := h1
  dsimp [lk_sf_mode_v_cb_mut_no_envpinned]
  unfold Func.wpRoInd lk_sf_mode_v_cb_mut_no_envpinned_body; unfold lkSfModeVCtxMem at hmM
  sym => fsteps; ftactic =>
    refine wpRoInd_call_m hRecog hRcM hRec
      fun ⟨trRc, ⟨⟩⟩ m1 ⟨htr, hk23, hroNz, Rt1, Rr1, Rp1, hmt1, hmr1, hmp1, hSt⟩ => ?_
    subst htr
    rcases hk23 with rfl | rfl
    · simp only [↓reduceIte] at hmr1; have hro := hroNz rfl
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hStd3 hStM hSt fun ⟨stdOk, ⟨⟩⟩ m2 ⟨hso, hEx⟩ => ?_
        sym => fsteps; ftactic => exact wpRoInd_call_m hExec hExM hEx fun _ _ hq => hq
    · sym => fsteps; ftactic =>
        refine wpRoInd_call_m hStd3 hStM hSt fun ⟨stdOk, ⟨⟩⟩ m2 ⟨hso, hEx⟩ => ?_
        sym => fsteps; ftactic => exact wpRoInd_call_m hExec hExM hEx fun _ _ hq => hq

/-- Valid-trigger path WP for Mutant 3 (`lk_sf_mode_v_cb_mut_no_tccheck`). -/
theorem lk_sf_mode_v_cb_mut_no_tccheck_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_recog : Spec [i64, i64, i64, i64] [i32]} {S_std3 : Spec [i64, i64, i64] [i32]}
    {S_pin : Spec [i64, i64, i64, i64] [i32]} {S_runJit : Spec [i64, i64, i64, i32] [i64]}
    (hRcM : SpecMono S_recog) (hStM : SpecMono S_std3)
    (hPnM : SpecMono S_pin) (hRjM : SpecMono S_runJit)
    (hRecog : Γ.Has "lk_ro_recognize_wp_trigger" S_recog)
    (hStd3 : Γ.Has "lk_sf_check_expr_std3" S_std3)
    (hPin : Γ.Has "lk_sf_verify_env_pinned" S_pin)
    (hRunJit : Γ.Has "lk_sf_mode_v_run_jit" S_runJit)
    {rt wctx e cbCtx env tcSt hCfg trBuf resOk prodMk csW cs jitFn o1 o2 mrd fl rsv
     rslNm evNm proofE pinsPtr numPins : BitVec 64} {kind : BitVec 32}
    {R0 Rm Rc0 : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h1 : rt ≠ 0#64 ∧ wctx ≠ 0#64 ∧ cbCtx ≠ 0#64 ∧ e ≠ 0#64 ∧ env ≠ 0#64 ∧
      tcSt ≠ 0#64 ∧ hCfg ≠ 0#64 ∧ trBuf ≠ 0#64 ∧ jitFn ≠ 0#64 ∧ prodMk ≠ 0#64)
    (hm0 : (cell64 wctx env ⋆ cell64 (env + 48#64) 0#64 ⋆ R0) m)
    (hmM : (lkSfModeVCtxMem cbCtx tcSt hCfg trBuf resOk prodMk csW cs jitFn
      o1 o2 mrd fl rsv ⋆ Rm) m)
    (hmC : (cell64 hCfg rslNm ⋆ cell64 (hCfg + 8#64) evNm ⋆ Rc0) m)
    (hRec : lkCps S_recog (e, rslNm, evNm, trBuf, ()) (fun (trRc, ()) m1 =>
      trRc = 0#32 ∧ (kind = 2#32 ∨ kind = 3#32) ∧ (kind = 2#32 → resOk ≠ 0#64) ∧
      ∃ (Rt1 Rr1 Re1 : Mem 64 → Prop),
        (cell (t := i32) trBuf kind ⋆ Rt1) m1 ∧
        (if kind = 2#32 then cell64 (cbCtx + 24#64) resOk ⋆ Rr1 else Rr1) m1 ∧
        (cell64 (trBuf + 40#64) proofE ⋆ Re1) m1 ∧
        lkCps S_std3 (rt, env, proofE, ()) (fun (stdOk, ()) m2 =>
          stdOk ≠ 0#32 ∧
          ∃ (Rp2 : Mem 64 → Prop),
            (cell64 (hCfg + 16#64) pinsPtr ⋆ cell64 (hCfg + 24#64) numPins ⋆ Rp2) m2 ∧
            lkCps S_pin (rt, env, pinsPtr, numPins, ()) (fun (pinOk, ()) m3 =>
              pinOk ≠ 0#32 ∧ lkCps S_runJit (rt, wctx, cbCtx, kind, ()) Q m3) m2) m1) m) :
    Func.wpRoInd ro Γ Ψ lk_sf_mode_v_cb_mut_no_tccheck.body (rt, wctx, e, cbCtx, ()) m Q X := by
  have ⟨hrt0, hw0, hc0, he0, henv0, htc0, hcfg0, htr0, hjit0, hpm0⟩ := h1
  dsimp [lk_sf_mode_v_cb_mut_no_tccheck]
  unfold Func.wpRoInd lk_sf_mode_v_cb_mut_no_tccheck_body; unfold lkSfModeVCtxMem at hmM
  sym => fsteps; ftactic =>
    refine wpRoInd_call_m hRecog hRcM hRec
      fun ⟨trRc, ⟨⟩⟩ m1 ⟨htr, hk23, hroNz, Rt1, Rr1, Re1, hmt1, hmr1, hme1, hSt⟩ => ?_
    subst htr
    rcases hk23 with rfl | rfl
    · simp only [↓reduceIte] at hmr1; have hro := hroNz rfl
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hStd3 hStM hSt fun ⟨stdOk, ⟨⟩⟩ m2 ⟨hso, Rp2, hmp2, hPn⟩ => ?_
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m3 ⟨hpo, hRj⟩ => ?_
          sym => fsteps; ftactic => exact wpRoInd_call_m hRunJit hRjM hRj fun _ _ hq => hq
    · sym => fsteps; ftactic =>
        refine wpRoInd_call_m hStd3 hStM hSt fun ⟨stdOk, ⟨⟩⟩ m2 ⟨hso, Rp2, hmp2, hPn⟩ => ?_
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hPin hPnM hPn fun ⟨pinOk, ⟨⟩⟩ m3 ⟨hpo, hRj⟩ => ?_
          sym => fsteps; ftactic => exact wpRoInd_call_m hRunJit hRjM hRj fun _ _ hq => hq

/-! ## 5. The 3 Concrete Compiled-C0 Gate Mutation Refutations on Finite `Mem 64` -/

private theorem progTrap_not_callSafe : ¬ CallSafe progTrap emptyInBuf 0 :=
  fun hs => runSafeLqb0_ne_stuck hs 4 progTrap_runSafe_stuck

private theorem str1_ne_str2_mut (a b c : String) : lkStrName1 a ≠ lkStrName2 b c := by
  intro h; unfold lkStrName1 lkStrName2 at h; injection h with h1 _; cases h1

private theorem str1_ne_mut {a b : String} (h : a ≠ b) : lkStrName1 a ≠ lkStrName1 b := by
  intro heq; unfold lkStrName1 at heq; injection heq with _ h2
  exact h (String.toUTF8_toList_inj h2)

private theorem str2_ne_fst_mut {a b c d : String} (h : a ≠ c) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq; unfold lkStrName2 at heq; injection heq with h1 _; exact str1_ne_mut h h1

private theorem str2_ne_snd_mut {a b c d : String} (h : b ≠ d) :
    lkStrName2 a b ≠ lkStrName2 c d := by
  intro heq; unfold lkStrName2 at heq; injection heq with _ h2
  exact h (String.toUTF8_toList_inj h2)

private theorem not_quot_str1_mut {s : String} (h : s ≠ "Quot") :
    ¬ lkNameIsQuotPrimitive (lkStrName1 s) := by
  rintro (h1 | h2 | h3 | h4)
  · exact str1_ne_mut h h1
  all_goals exact str1_ne_str2_mut _ _ _ ‹_›

private theorem not_quot_str2_mut {a b : String} (h : a ≠ "Quot") :
    ¬ lkNameIsQuotPrimitive (lkStrName2 a b) := by
  rintro (h1 | h2 | h3 | h4)
  · exact str1_ne_str2_mut _ _ _ h1.symm
  all_goals exact str2_ne_fst_mut h ‹_›

/-! ### Mutation 1: Skip `lk_sf_check_expr_std3` (`sorryAx` & Forged `axiom propext : False`) -/

/-- Closed ground `sorryAx` proof term for trapping `progTrap`. -/
@[expose] def hSorryTrap : LkExpr :=
  .app (.const (lkStrName1 "sorryAx") [.zero]) (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4)

/-- Forged `axiom propext : False` (matches `lkNameIsStd3Axiom`, violates canonical `propext`!). -/
@[expose] def mkForgedPropextFalseVal : LkAxiomVal :=
  { toConstantVal := ⟨lkStrName1 "propext", [], .const (lkStrName1 "False") []⟩
    isUnsafe := false }

/-- Ambient `LkEnv` declaring forged `axiom propext : False`. -/
@[expose] def lkenvForgedPropextFalse : LkEnv :=
  { constants :=
      [ (lkStrName1 "propext", .axInfo mkForgedPropextFalseVal)
      , (lkStrName1 "False", .inductInfo lkFalseIndVal) ] }

/-- Proof term using forged `axiom propext : False` to forge `CallSafeWithin progTrap ...`. -/
@[expose] def hForgedPropextTrap : LkExpr :=
  .app (.app (.const (lkStrName2 "False" "elim") [.zero])
    (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4))
    (.const (lkStrName1 "propext") [])

theorem hSorryTrap_not_closedStd3 : ¬ LkExprClosedStd3 lkenvPolluted hSorryTrap := by
  intro ⟨_, hsafe⟩
  obtain ⟨ci, hfi, hdecl, _⟩ := hsafe (lkStrName1 "sorryAx")
    ⟨lkStrName1 "sorryAx", List.mem_cons_self, .refl _⟩
  have hFind :
      lkenvPolluted.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) := by
    simp [lkenvPolluted, LkEnv.find?]
  rw [hFind] at hfi; cases hfi
  rcases hdecl.1.to_nameIsStd3 with h1 | h2 | h3
  · exact str1_ne_mut (by decide) h1
  · exact str1_ne_str2_mut _ _ _ h2
  · exact str1_ne_str2_mut _ _ _ h3

/-- Canonical `<= std3` check (`LkExprClosedStd3`) ALSO provably rejects forged
`axiom propext : False` (mirroring `lk_sf_check_canon_std3_axiom`)! -/
theorem forgedPropextFalse_not_closedStd3 :
    ¬ LkExprClosedStd3 lkenvForgedPropextFalse hForgedPropextTrap := by
  intro ⟨_, hsafe⟩
  obtain ⟨ci, hfi, hdecl, _⟩ := hsafe (lkStrName1 "propext")
    ⟨lkStrName1 "propext", by simp [hForgedPropextTrap, lkExprConsts], .refl _⟩
  have hFind : lkenvForgedPropextFalse.find? (lkStrName1 "propext") =
      some (.axInfo mkForgedPropextFalseVal) := by
    simp [lkenvForgedPropextFalse, LkEnv.find?]
  rw [hFind] at hfi; cases hfi
  rcases hdecl.1.2 with ⟨_, _, _, n1, n2, n3, b1, b2, b3, hty⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · simp [mkForgedPropextFalseVal] at hty
  · exact str1_ne_str2_mut _ _ _ h2
  · exact str1_ne_str2_mut _ _ _ h3

private theorem refute_cb_sound_of_fire {cb : Fn} (hAs0 : cb.as = [i64, i64, i64, i64])
    (hRs0 : cb.rs = [i64]) (hwf : cb.Wf)
    (hno :
      (reifyFunc (hAs0 ▸ hRs0 ▸ cb.body : Func [i64, i64, i64, i64] [i64])).noStackAlloc = true)
    {q : SfModeVCbQuery} {Ψlive : CodeSpecEnv}
    (hBad : ¬ CallSafe q.prog q.inBuf q.scrLen ∨ ¬ q.envAgreesWithJit)
    (hΓ₀ : EnvDisjoint q.Γ₀) (hΨ : CodeSpecDisjoint Ψlive)
    (hFire : Func.wpRoInd q.ro (sfModeVEnv q.ro q.Γ₀ Ψlive) Ψlive
      (hAs0 ▸ hRs0 ▸ cb.body : Func [i64, i64, i64, i64] [i64])
      (q.rt, q.wctx, q.e, q.cbCtx, ()) q.m0
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False)) :
    ¬ LkSfModeVCbSound cb := by
  rintro ⟨hAs, hRs, hFailClosed, _⟩
  cases cb with
  | mk nm as rs body =>
    dsimp only at hAs0 hRs0 hAs hRs hwf hno hFire hFailClosed
    subst hAs0; subst hRs0
    have hZ0 := hFailClosed q hBad
    have hZLive : Func.wpRoInd q.ro (sfModeVEnv q.ro q.Γ₀ Ψlive) Ψlive body
        (q.rt, q.wctx, q.e, q.cbCtx, ()) q.m0
        (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) :=
      wpRoInd_conseq (RoState.CodeExtends.refl q.ro)
        (sfModeVEnv_mono_psi (Ψ₂ := Ψlive) fun _ _ _ _ _ _ _ hf => False.elim hf)
        (fun _ _ _ _ _ _ _ hf => False.elim hf)
        (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hZ0
    exact Func.wpRoInd_not_both hwf hno (sfModeVEnv_disjoint hΓ₀ hΨ) hΨ
      (fun _ _ ⟨h1, h2⟩ => h1.2 h2) (fun _ _ _ _ ⟨hf, _⟩ => hf) hFire hZLive

/-- **Compiled-C0 Mutation Refutation 1 (`mutation_c0_1_skip_proofgate_refuted`, `<= std3`):**
Omitting `lk_sf_check_expr_std3` in `lk_sf_mode_v_cb_mut_no_proofgate` allows `sorryAx`
(genuinely typed in `envFaithfulWithSorryAx` & `lkenvPolluted`, failing `LkExprClosedStd3`,
as does forged `axiom propext : False`!) to pass `lk_sf_verify_env_pinned` &
`lk_tc_check`/`lk_tc_is_def_eq`, invoke `callInd mctx->jit_exec_fn` on trapping `progTrap`
(`¬ CallSafe`), and return non-zero `mutOutExprPtr ≠ 0#64` — formally refuting
**`¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_proofgate`**, contrasted with unmodified
`lk_sf_mode_v_cb` which fails closed (`0#64`, `Ψ := False`)! -/
theorem mutation_c0_1_skip_proofgate_refuted :
    let Γ₀ := mutBaseEnv 0#32 1#32 1#32
    let Ψlive := mutLivePsi (runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck)
    (¬ CallSafe progTrap emptyInBuf 0) ∧
    (¬ LkExprClosedStd3 lkenvPolluted hSorryTrap) ∧
    (¬ LkExprClosedStd3 lkenvForgedPropextFalse hForgedPropextTrap) ∧
    envFaithfulWithSorryAx.WF ∧
    LkHasType (fun _ _ _ => False) lkenvPolluted [] hSorryTrap
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4) ∧
    Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ (fun _ _ _ _ _ _ _ => False))
      (fun _ _ _ _ _ _ _ => False) lk_sf_mode_v_cb.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 2#32 0#64 4#64)
      (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      lk_sf_mode_v_cb_mut_no_proofgate.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 2#32 0#64 4#64)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) ∧
    (¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_proofgate) := by
  dsimp only
  let Γ₀ := mutBaseEnv 0#32 1#32 1#32
  let Ψlive := mutLivePsi (runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck)
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hSorryNotStd3 : ¬ lkNameIsStd3Axiom (lkStrName1 "sorryAx") := by
    rintro (h1 | h2 | h3)
    · exact str1_ne_mut (by decide) h1
    all_goals exact str1_ne_str2_mut _ _ _ ‹_›
  have hFindSorry :
      lkenvPolluted.find? (lkStrName1 "sorryAx") = some (.axInfo lkSorryAxPollutedVal) := by
    simp [lkenvPolluted, LkEnv.find?]
  have hSorryTyped : LkHasType (fun _ _ _ => False) lkenvPolluted [] hSorryTrap
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4) :=
    .unverifiedAx hSorryNotStd3 hFindSorry
  let q1 := mkMutQuery 0#32 1#32 1#32 2#32 lkenvPolluted hSorryTrap
    progTrap emptyInBuf 0 4
    (WFStd3B (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 ∧
     VEnvFaithfulLqb0 (fun k => k ≤ 8) {} budFaithfulLqb0_8 envFaithfulLqb0)
    (LkHasType (fun _ _ _ => False) lkenvPolluted [] hSorryTrap
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4))
    True (Or.inl rfl) (fun _ => trivial)
    (fun hStd3 _ _ => False.elim (hSorryTrap_not_closedStd3 hStd3))
    (fun hne => absurd rfl hne)
    (fun _ => ⟨envFaithfulLqb0_wfStd3B8, envFaithfulLqb0_faithful_bud8⟩)
    (fun _ => hSorryTyped)
  have hProdRej : Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψ0) Ψ0
      lk_sf_mode_v_cb.body (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ())
      (mutModeVMem 2#32 0#64 4#64) (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) :=
    sfModeVCb_fail_closed_of_query q1 (Or.inl progTrap_not_callSafe)
  have hm := mutModeVMem_split 2#32 0#64 4#64
  have hMutFire : Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      lk_sf_mode_v_cb_mut_no_proofgate.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 2#32 0#64 4#64)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
    refine lk_sf_mode_v_cb_mut_no_proofgate_wp RoState.empty
      (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      (S_recog := fun _ m Q _ => Q (0#32, ()) m) (S_pin := fun _ m Q _ => Q (1#32, ()) m)
      (S_exec := wpRoIndNoExit RoState.empty (sfModeVEnvL1 RoState.empty Γ₀ Ψlive) Ψlive
        lk_sf_mode_v_exec.body)
      (mut_det_mono _) (mut_det_mono _) (wpRoIndNoExit_mono _)
      (sfModeVEnv_has_recog RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_pin RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_exec RoState.empty Γ₀ Ψlive)
      (env := mutEnvPtr) (tcSt := mutTcStPtr) (hCfg := mutHookCfgPtr) (trBuf := mutTrigPtr)
      (resOk := mutResOkHead) (prodMk := mutProdMkHead) (csW := 0x55410#64) (cs := 0x55420#64)
      (jitFn := mutJitFnAddr) (o1 := 0#64) (o2 := 0#64) (mrd := 0#64) (fl := 0#64) (rsv := 0#64)
      (rslNm := 0x55800#64) (evNm := 0x55810#64) (pinsPtr := 0x55820#64) (numPins := 1#64)
      (kind := 2#32) mut_nz_ptrs
      (by framecalc using hm) (by framecalc using hm)
      (by unfold lkSfHookCfgMem at hm; framecalc using hm) ?_
    dsimp only [lkCps, wpRoIndNoExit]
    refine ⟨rfl, Or.inl rfl, fun _ => by unfold mutResOkHead; decide,
      _, _, _, (by unfold lkSfWpTriggerMem at hm; framecalc using hm),
      (by simp only [↓reduceIte]; unfold lkSfModeVCtxMem at hm; framecalc using hm),
      (by unfold lkSfHookCfgMem at hm; framecalc using hm), by decide,
      mut_exec_fires 0#32 1#32 2#32 0#64 4#64 progTrap_runSafe_stuck⟩
  have hRefute : ¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_proofgate :=
    refute_cb_sound_of_fire rfl rfl lk_sf_mode_v_cb_mut_no_proofgate_wf
      lk_sf_mode_v_cb_mut_no_proofgate_noStackAlloc (q := q1) (Or.inl progTrap_not_callSafe)
      (mutBaseEnv_disjoint 0#32 1#32 1#32)
      (mutLivePsi_disjoint (runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck)) hMutFire
  exact ⟨progTrap_not_callSafe, hSorryTrap_not_closedStd3, forgedPropextFalse_not_closedStd3,
    mutation_trSpecGate_no_std3_refuted.1, hSorryTyped, hProdRej, hMutFire, hRefute⟩

/-! ### Mutation 2: Skip `lk_sf_verify_env_pinned` (Fake 0-Axiom `evalWpLqb0 := Pair.mk 0 0`) -/

/-- Fake 0-axiom `evalWpLqb0` body returning constant `Pair.mk 0 0`. -/
@[expose] def fakeEvalWpZeroBody (ns : LkAccelNames := {}) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  .lam (lkStrName1 "p") natTy (.lam (lkStrName1 "i") natTy (.lam (lkStrName1 "s") natTy
    (.lam (lkStrName1 "h") natTy (lkMkPairNatExpr ns 0 0) .default) .default) .default) .default

/-- Shadowed 0-axiom `CallSafe := fun _ _ _ => True` body (trivially inhabited by `True.intro`). -/
@[expose] def shadowedCallSafeBody (ns : LkAccelNames := {}) : LkExpr :=
  let natTy := LkExpr.const ns.natName []
  .lam (lkStrName1 "p") natTy (.lam (lkStrName1 "i") natTy
    (.lam (lkStrName1 "s") natTy (.const (lkStrName1 "True") []) .default) .default) .default

/-- Untrusted **0-axiom** `LkEnv` defining `def evalWpLqb0 := fun _ _ _ _ => Pair.mk 0 0` and
`def CallSafe := fun _ _ _ => True`. -/
@[expose] def envFakeEvalWp (ns : LkAccelNames := {}) : LkEnv :=
  { constants :=
      [ (lkStrName1 "True", .inductInfo lkTrueIndVal)
      , (lkStrName2 "True" "intro", .ctorInfo lkTrueIntroCtorVal)
      , (ns.callSafeName, .defnInfo (mkSafeDefnVal ns.callSafeName (shadowedCallSafeBody ns)))
      , (ns.evalWpLqb0Name, .defnInfo (mkSafeDefnVal ns.evalWpLqb0Name (fakeEvalWpZeroBody ns))) ] }

theorem envFakeEvalWp_trueIntro_closedStd3 :
    LkExprClosedStd3 (envFakeEvalWp {}) hCleanTrueIntro := by
  have hFindT : (envFakeEvalWp {}).find? (lkStrName1 "True") =
      some (.inductInfo lkTrueIndVal) := by simp [envFakeEvalWp, LkEnv.find?]
  have hFindTI : (envFakeEvalWp {}).find? (lkStrName2 "True" "intro") =
      some (.ctorInfo lkTrueIntroCtorVal) := by
    simp [envFakeEvalWp, LkEnv.find?, beq_false_of_ne (str1_ne_str2_mut "True" "True" "intro")]
  have hReachClosed : ∀ {a nm},
      (a = lkStrName2 "True" "intro" ∨ a = lkStrName1 "True") →
      LkConstReach (envFakeEvalWp {}) a nm →
      nm = lkStrName2 "True" "intro" ∨ nm = lkStrName1 "True" := by
    intro a nm ha hr
    induction hr with
    | refl => exact ha
    | step hst _ ih =>
      rcases ha with rfl | rfl
      · rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindTI] at hfi; cases hfi
        simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, lkTrueIntroCtorVal,
          List.mem_singleton] at hmem
        rcases hmem with rfl | ⟨_, rfl, hcn⟩
        · exact ih (Or.inr rfl)
        · simp only [lkExprConsts, List.mem_singleton] at hcn; exact ih (Or.inr hcn)
      · rcases hst with ⟨ci, hfi, hmem⟩
        rw [hFindT] at hfi; cases hfi
        simp only [lkConstInfoDirectNames, lkConstInfoDeclExprs, lkTrueIndVal,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with (rfl | rfl) | ⟨_, rfl, hcn⟩
        · exact ih (Or.inl rfl)
        · exact ih (Or.inr rfl)
        · simp [lkExprConsts] at hcn
  refine ⟨by decide, fun nm ⟨nm0, hmem0, hreach⟩ => ?_⟩
  simp only [hCleanTrueIntro, lkExprConsts, List.mem_singleton] at hmem0
  rcases hReachClosed (Or.inl hmem0) hreach with rfl | rfl
  · have hnq := not_quot_str2_mut (a := "True") (b := "intro") (by decide)
    refine ⟨.ctorInfo lkTrueIntroCtorVal, hFindTI, ⟨rfl, hnq, hnq⟩, fun ex hex => ?_⟩
    simp only [lkConstInfoDeclExprs, lkTrueIntroCtorVal, List.mem_singleton] at hex
    subst hex; decide
  · have hnq := not_quot_str1_mut (s := "True") (by decide)
    refine ⟨.inductInfo lkTrueIndVal, hFindT, ⟨rfl, hnq, hnq⟩, fun ex hex => ?_⟩
    simp only [lkConstInfoDeclExprs, lkTrueIndVal, List.mem_singleton] at hex
    subst hex; decide

theorem envFakeEvalWp_trueIntro_typed :
    LkHasType (fun _ _ _ => False) (envFakeEvalWp {}) [] hCleanTrueIntro
      (lkMkCallSafeType {} (encodeMod0 progCopyXor) sampleInBuf 8) := by
  let args : List LkExpr :=
    [.lit (.natVal (encodeMod0 progCopyXor)), .lit (.natVal sampleInBuf), .lit (.natVal 8)]
  have hFindCs : (envFakeEvalWp {}).findDefn? ({} : LkAccelNames).callSafeName =
      some (mkSafeDefnVal ({} : LkAccelNames).callSafeName (shadowedCallSafeBody {})) := by
    unfold LkEnv.findDefn? envFakeEvalWp
    simp only [LkEnv.find?, List.find?,
      beq_false_of_ne (str1_ne_str2_mut "True" "Accel" "CallSafe"),
      beq_false_of_ne (str2_ne_fst_mut (a := "True") (b := "intro") (c := "Accel")
        (d := "CallSafe") (by decide)),
      beq_self_eq_true, Option.map_some]
  have hsp : lkAppSpine (lkMkCallSafeType {} (encodeMod0 progCopyXor) sampleInBuf 8) =
      (.const ({} : LkAccelNames).callSafeName [], args) := rfl
  have hdelta : lkUnfoldDefnPure (envFakeEvalWp {})
      (lkMkCallSafeType {} (encodeMod0 progCopyXor) sampleInBuf 8) =
      some (lkMkAppSpine (shadowedCallSafeBody {}) args) := by
    unfold lkUnfoldDefnPure; rw [hsp]; dsimp only; rw [hFindCs]; rfl
  have hbeta : LkWhnfStep (envFakeEvalWp {}) (lkMkAppSpine (shadowedCallSafeBody {}) args)
      (.const (lkStrName1 "True") []) :=
    .betaMany (shadowedCallSafeBody {}) _ args 3 (by decide) (Nat.le_refl 3) rfl
  exact .defEqConv .trueIntro
    (.symm (lkDefEqRel_of_whnf (.step (.delta _ _ hdelta) (.step hbeta (.refl _)))))

theorem envFakeEvalWp_reduces_zero_pair :
    LkWhnfRel (envFakeEvalWp {})
      (lkMkEvalWpLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 hCleanTrueIntro)
      (lkMkPairNatExpr {} 0 0) := by
  let args : List LkExpr :=
    [.lit (.natVal (encodeMod0 progCopyXor)), .lit (.natVal sampleInBuf),
     .lit (.natVal 8), hCleanTrueIntro]
  have hFindEv : (envFakeEvalWp {}).findDefn? ({} : LkAccelNames).evalWpLqb0Name =
      some (mkSafeDefnVal ({} : LkAccelNames).evalWpLqb0Name (fakeEvalWpZeroBody {})) := by
    unfold LkEnv.findDefn? envFakeEvalWp
    simp only [LkEnv.find?, List.find?,
      beq_false_of_ne (str1_ne_str2_mut "True" "Accel" "evalWpLqb0"),
      beq_false_of_ne (str2_ne_fst_mut (a := "True") (b := "intro") (c := "Accel")
        (d := "evalWpLqb0") (by decide)),
      beq_false_of_ne (str2_ne_snd_mut (a := "Accel") (b := "CallSafe") (c := "Accel")
        (d := "evalWpLqb0") (by decide)),
      beq_self_eq_true, Option.map_some]
  have hsp : lkAppSpine
      (lkMkEvalWpLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 hCleanTrueIntro) =
      (.const ({} : LkAccelNames).evalWpLqb0Name [], args) := rfl
  have hdelta : lkUnfoldDefnPure (envFakeEvalWp {})
      (lkMkEvalWpLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 hCleanTrueIntro) =
      some (lkMkAppSpine (fakeEvalWpZeroBody {}) args) := by
    unfold lkUnfoldDefnPure; rw [hsp]; dsimp only; rw [hFindEv]; rfl
  have hbeta : LkWhnfStep (envFakeEvalWp {}) (lkMkAppSpine (fakeEvalWpZeroBody {}) args)
      (lkMkPairNatExpr {} 0 0) :=
    .betaMany (fakeEvalWpZeroBody {}) _ args 4 (by decide) (Nat.le_refl 4) rfl
  exact .step (.delta _ _ hdelta) (.step hbeta (.refl _))

/-- **Compiled-C0 Mutation Refutation 2 (`mutation_c0_2_skip_envpinned_refuted`, `<= std3`):**
Omitting `lk_sf_verify_env_pinned` in `lk_sf_mode_v_cb_mut_no_envpinned` allows an untrusted
0-axiom environment defining `def evalWpLqb0 := fun _ _ _ _ => Pair.mk 0 0` (whose `CallSafe`
is trivially inhabited by `True.intro`, passing BOTH `lk_sf_check_expr_std3` AND empty-`lctx`
`lk_tc_check`/`lk_tc_is_def_eq`!) to invoke `callInd mctx->jit_exec_fn` on `progCopyXor`
returning `(4, sampleOutBuf) ≠ (0, 0)` — formally refuting
**`¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_envpinned`**, contrasted with unmodified
`lk_sf_mode_v_cb` which rejects it (`0#64`, `Ψ := False`)! -/
theorem mutation_c0_2_skip_envpinned_refuted :
    let Γ₀ := mutBaseEnv 1#32 0#32 1#32
    let Ψlive := mutLivePsi
      (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf))
    LkExprClosedStd3 (envFakeEvalWp {}) hCleanTrueIntro ∧
    LkHasType (fun _ _ _ => False) (envFakeEvalWp {}) [] hCleanTrueIntro
      (lkMkCallSafeType {} (encodeMod0 progCopyXor) sampleInBuf 8) ∧
    LkWhnfRel (envFakeEvalWp {})
      (lkMkEvalWpLqb0App {} (encodeMod0 progCopyXor) sampleInBuf 8 hCleanTrueIntro)
      (lkMkPairNatExpr {} 0 0) ∧
    runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf) ∧
    ((4, sampleOutBuf) ≠ (0, 0)) ∧
    Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ (fun _ _ _ _ _ _ _ => False))
      (fun _ _ _ _ _ _ _ => False) lk_sf_mode_v_cb.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 3#32 8#64 64#64)
      (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      lk_sf_mode_v_cb_mut_no_envpinned.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 3#32 8#64 64#64)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) ∧
    (¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_envpinned) := by
  dsimp only
  let Γ₀ := mutBaseEnv 1#32 0#32 1#32
  let Ψlive := mutLivePsi
    (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf))
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hNeqPair : (4, sampleOutBuf) ≠ (0, 0) := by intro h; cases h
  let q2 := mkMutQuery 1#32 0#32 1#32 3#32 (envFakeEvalWp {}) hCleanTrueIntro
    (encodeMod0 progCopyXor) sampleInBuf 8 64 False
    (LkHasType (fun _ _ _ => False) (envFakeEvalWp {}) [] hCleanTrueIntro
      (lkMkCallSafeType {} (encodeMod0 progCopyXor) sampleInBuf 8))
    ((4, sampleOutBuf) = (0, 0))
    (Or.inr rfl) False.elim (fun _ _ _ => mut_copyXor_callSafe)
    (fun _ => envFakeEvalWp_trueIntro_closedStd3)
    (fun hne => absurd rfl hne) (fun _ => envFakeEvalWp_trueIntro_typed)
  have hBad2 : ¬ CallSafe q2.prog q2.inBuf q2.scrLen ∨ ¬ q2.envAgreesWithJit := Or.inr hNeqPair
  have hProdRej : Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψ0) Ψ0
      lk_sf_mode_v_cb.body (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ())
      (mutModeVMem 3#32 8#64 64#64) (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) :=
    sfModeVCb_fail_closed_of_query q2 hBad2
  have hm := mutModeVMem_split 3#32 8#64 64#64
  have hMutFire : Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      lk_sf_mode_v_cb_mut_no_envpinned.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 3#32 8#64 64#64)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
    refine lk_sf_mode_v_cb_mut_no_envpinned_wp RoState.empty
      (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      (S_recog := fun _ m Q _ => Q (0#32, ()) m) (S_std3 := fun _ m Q _ => Q (1#32, ()) m)
      (S_exec := wpRoIndNoExit RoState.empty (sfModeVEnvL1 RoState.empty Γ₀ Ψlive) Ψlive
        lk_sf_mode_v_exec.body)
      (mut_det_mono _) (mut_det_mono _) (wpRoIndNoExit_mono _)
      (sfModeVEnv_has_recog RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_std3 RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_exec RoState.empty Γ₀ Ψlive)
      (env := mutEnvPtr) (tcSt := mutTcStPtr) (hCfg := mutHookCfgPtr) (trBuf := mutTrigPtr)
      (resOk := mutResOkHead) (prodMk := mutProdMkHead) (csW := 0x55410#64) (cs := 0x55420#64)
      (jitFn := mutJitFnAddr) (o1 := 0#64) (o2 := 0#64) (mrd := 0#64) (fl := 0#64) (rsv := 0#64)
      (rslNm := 0x55800#64) (evNm := 0x55810#64) (proofE := mutProofExprPtr) (kind := 3#32)
      mut_nz_ptrs (by framecalc using hm) (by framecalc using hm)
      (by unfold lkSfHookCfgMem at hm; framecalc using hm) ?_
    dsimp only [lkCps, wpRoIndNoExit]
    refine ⟨rfl, Or.inr rfl, fun h => absurd h (by decide),
      _, _, _, (by unfold lkSfWpTriggerMem at hm; framecalc using hm),
      (by simp only [show (3#32 : BitVec 32) ≠ 2#32 by decide, ↓reduceIte]; exact hm),
      (by unfold lkSfWpTriggerMem at hm; framecalc using hm), by decide,
      mut_exec_fires 1#32 0#32 3#32 8#64 64#64 nv_progCopyXor_runSafe⟩
  have hRefute : ¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_envpinned :=
    refute_cb_sound_of_fire rfl rfl lk_sf_mode_v_cb_mut_no_envpinned_wf
      lk_sf_mode_v_cb_mut_no_envpinned_noStackAlloc (q := q2) hBad2
      (mutBaseEnv_disjoint 1#32 0#32 1#32)
      (mutLivePsi_disjoint
        (runSafeLqb0 (encodeMod0 progCopyXor) sampleInBuf 8 (2 ^ 6) = .ok (4, sampleOutBuf)))
      hMutFire
  exact ⟨envFakeEvalWp_trueIntro_closedStd3, envFakeEvalWp_trueIntro_typed,
    envFakeEvalWp_reduces_zero_pair, nv_progCopyXor_runSafe, hNeqPair,
    hProdRej, hMutFire, hRefute⟩

/-! ### Mutation 3: Skip `lk_tc_check` / `lk_tc_is_def_eq` (Ill-Typed `True.intro` on `progTrap`) -/

/-- **Compiled-C0 Mutation Refutation 3 (`mutation_c0_3_skip_tc_check_refuted`, `<= std3`):**
Omitting `lk_sf_mode_v_check_proof` (`lk_tc_check` / `lk_tc_is_def_eq`) in
`lk_sf_mode_v_cb_mut_no_tccheck` allows an ill-typed closed ground 0-axiom proof term
(`True.intro : True`, passing BOTH `lk_sf_check_expr_std3` AND genuine `envFaithfulLqb0`
`lk_sf_verify_env_pinned`, while provably failing `lkTrSubEnvGateB8` at `CallSafeWithin progTrap`)
to invoke `callInd mctx->jit_exec_fn` on trapping `progTrap` (`¬ CallSafe`) and return non-zero
`mutOutExprPtr ≠ 0#64` — formally refuting **`¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_tccheck`**,
contrasted with unmodified `lk_sf_mode_v_cb` which rejects it (`0#64`, `Ψ := False`)! -/
theorem mutation_c0_3_skip_tc_check_refuted :
    let Γ₀ := mutBaseEnv 1#32 1#32 0#32
    let Ψlive := mutLivePsi (runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck)
    (¬ CallSafe progTrap emptyInBuf 0) ∧
    LkExprClosedStd3 lkenvPolluted hCleanTrueIntro ∧
    WFStd3B (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 ∧
    VEnvFaithfulLqb0 (fun k => k ≤ 8) {} budFaithfulLqb0_8 envFaithfulLqb0 ∧
    (¬ lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPolluted hCleanTrueIntro
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4)) ∧
    Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ (fun _ _ _ _ _ _ _ => False))
      (fun _ _ _ _ _ _ _ => False) lk_sf_mode_v_cb.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 2#32 0#64 4#64)
      (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) ∧
    Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      lk_sf_mode_v_cb_mut_no_tccheck.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 2#32 0#64 4#64)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) ∧
    (¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_tccheck) := by
  dsimp only
  let Γ₀ := mutBaseEnv 1#32 1#32 0#32
  let Ψlive := mutLivePsi (runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck)
  let Ψ0 : CodeSpecEnv := fun _ _ _ _ _ _ _ => False
  have hStd3True : LkExprClosedStd3 lkenvPolluted hCleanTrueIntro :=
    nv_sorryAx_polluted_subEnv_trEnvStd3.{0}.2.2.2.1
  have hTrapRej : ¬ lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPolluted hCleanTrueIntro
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4) :=
    nv_subEnvProj_trap_rejected_bounded lkenvPolluted hCleanTrueIntro
  let q3 := mkMutQuery 1#32 1#32 0#32 2#32 lkenvPolluted hCleanTrueIntro
    progTrap emptyInBuf 0 4
    (WFStd3B (fun k => k ≤ 8) budFaithfulLqb0_8 envFaithfulLqb0 ∧
     VEnvFaithfulLqb0 (fun k => k ≤ 8) {} budFaithfulLqb0_8 envFaithfulLqb0)
    (lkTrSubEnvGateB8 subEnvProjB8Concrete lkenvPolluted hCleanTrueIntro
      (lkMkCallSafeWithinType {} progTrap emptyInBuf 0 4))
    True (Or.inl rfl) (fun _ => trivial)
    (fun _ _ hgate => callSafeWithin_to_callSafe
      ((lkVEnvCallSafeAdequate_of_subEnv_projection_bounded subEnvProjB8Concrete
        lkenvPolluted).sound_within progTrap emptyInBuf 0 4 hCleanTrueIntro hgate))
    (fun _ => hStd3True)
    (fun _ => ⟨envFaithfulLqb0_wfStd3B8, envFaithfulLqb0_faithful_bud8⟩)
    (fun h => absurd h (by decide))
  have hProdRej : Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψ0) Ψ0
      lk_sf_mode_v_cb.body (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ())
      (mutModeVMem 2#32 0#64 4#64) (fun (outE, ()) _ => outE = 0#64) (fun _ _ _ _ => False) :=
    sfModeVCb_fail_closed_of_query q3 (Or.inl progTrap_not_callSafe)
  have hm := mutModeVMem_split 2#32 0#64 4#64
  have hMutFire : Func.wpRoInd RoState.empty (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      lk_sf_mode_v_cb_mut_no_tccheck.body
      (mutRtPtr, mutWctxPtr, 0x55900#64, mutCbCtxPtr, ()) (mutModeVMem 2#32 0#64 4#64)
      (fun (outE, ()) _ => outE = mutOutExprPtr ∧ outE ≠ 0#64) (fun _ _ _ _ => False) := by
    refine lk_sf_mode_v_cb_mut_no_tccheck_wp RoState.empty
      (sfModeVEnv RoState.empty Γ₀ Ψlive) Ψlive
      (S_recog := fun _ m Q _ => Q (0#32, ()) m) (S_std3 := fun _ m Q _ => Q (1#32, ()) m)
      (S_pin := fun _ m Q _ => Q (1#32, ()) m)
      (S_runJit := wpRoIndNoExit RoState.empty Γ₀ Ψlive lk_sf_mode_v_run_jit.body)
      (mut_det_mono _) (mut_det_mono _) (mut_det_mono _) (wpRoIndNoExit_mono _)
      (sfModeVEnv_has_recog RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_std3 RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_pin RoState.empty Γ₀ Ψlive _ (fun _ _ _ _ h => h))
      (sfModeVEnv_has_jit RoState.empty Γ₀ Ψlive)
      (env := mutEnvPtr) (tcSt := mutTcStPtr) (hCfg := mutHookCfgPtr) (trBuf := mutTrigPtr)
      (resOk := mutResOkHead) (prodMk := mutProdMkHead) (csW := 0x55410#64) (cs := 0x55420#64)
      (jitFn := mutJitFnAddr) (o1 := 0#64) (o2 := 0#64) (mrd := 0#64) (fl := 0#64) (rsv := 0#64)
      (rslNm := 0x55800#64) (evNm := 0x55810#64) (proofE := mutProofExprPtr)
      (pinsPtr := 0x55820#64) (numPins := 1#64) (kind := 2#32) mut_nz_ptrs
      (by framecalc using hm) (by framecalc using hm)
      (by unfold lkSfHookCfgMem at hm; framecalc using hm) ?_
    dsimp only [lkCps, wpRoIndNoExit]
    refine ⟨rfl, Or.inl rfl, fun _ => by unfold mutResOkHead; decide,
      _, _, _, (by unfold lkSfWpTriggerMem at hm; framecalc using hm),
      (by simp only [↓reduceIte]; unfold lkSfModeVCtxMem at hm; framecalc using hm),
      (by unfold lkSfWpTriggerMem at hm; framecalc using hm), by decide,
      _, (by unfold lkSfHookCfgMem at hm; framecalc using hm), by decide,
      mut_run_jit_fires 1#32 1#32 0#32 2#32 0#64 4#64 progTrap_runSafe_stuck⟩
  have hRefute : ¬ LkSfModeVCbSound lk_sf_mode_v_cb_mut_no_tccheck :=
    refute_cb_sound_of_fire rfl rfl lk_sf_mode_v_cb_mut_no_tccheck_wf
      lk_sf_mode_v_cb_mut_no_tccheck_noStackAlloc (q := q3) (Or.inl progTrap_not_callSafe)
      (mutBaseEnv_disjoint 1#32 1#32 0#32)
      (mutLivePsi_disjoint (runSafeLqb0 progTrap emptyInBuf 0 4 = .stuck)) hMutFire
  exact ⟨progTrap_not_callSafe, hStd3True, envFaithfulLqb0_wfStd3B8, envFaithfulLqb0_faithful_bud8,
    hTrapRej, hProdRej, hMutFire, hRefute⟩

end

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (ALL Exported Theorems) -/

private theorem lkSfMutation_std3_bundle : True := by
  let _ := @Func.wpRoInd_not_both; let _ := @sfModeVEnv_mono_psi; let _ := @sfModeVEnv_disjoint
  let _ := @mutLivePsi_disjoint; let _ := @mutBaseEnv_disjoint
  let _ := @lk_sf_mode_v_cb_satisfies_sound
  let _ := @lk_sf_mode_v_cb_mut_no_proofgate_wp; let _ := @lk_sf_mode_v_cb_mut_no_envpinned_wp
  let _ := @lk_sf_mode_v_cb_mut_no_tccheck_wp
  let _ := @hSorryTrap_not_closedStd3; let _ := @forgedPropextFalse_not_closedStd3
  let _ := @mutation_c0_1_skip_proofgate_refuted
  let _ := @envFakeEvalWp_trueIntro_closedStd3; let _ := @envFakeEvalWp_trueIntro_typed
  let _ := @envFakeEvalWp_reduces_zero_pair
  let _ := @mutation_c0_2_skip_envpinned_refuted; let _ := @mutation_c0_3_skip_tc_check_refuted
  trivial

#assert_std3 lkSfMutation_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.MutationTest
