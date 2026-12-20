/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.Abstract
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfs
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 General Exact-RC `lk_expr_abstract`, General `LkAlgExprBindCallees`, & Zero-Shadowing
`sfRemExtKillCompiledEnv` (`SingleFile/UnivTcRemExtKillAbstract`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) discharge of:

1. **General Real-Compiled `lk_expr_abstract` WP (`lk_expr_abstract_rc_wp`)** directly on
   `LkTwoZoneExtInv` + exact `LkRcInv` (`LkAlgRcState`) + `LkHeapPin` + `LkDfsExprAlloc`, reusing
   `UnivTcRemExtKillDfs`'s shared 5-word DFS engine (`dfs_after_loop_alloc_wp`,
   `dfs_inc_res_alloc_wp`, `dfs_push_alloc_wp`, `dfs_ascent_alloc_wp`) definitionally (`rfl`),
   with **ZERO `LkExprBindFastOk` restriction** and **ZERO `8 * ps.length < 2^64` hypothesis**
   (derived unconditionally from `array64` disjointness!).
2. **General `LkAlgExprBindCallees` (`Dom := fun _ => True`, ZERO `LkExprBindFastOk`!):**
   `lkAlgExprBindCallees_gen` discharges ALL THREE Core callees (`lk_expr_abstract`,
   `lk_expr_has_loose_bvar`, `lk_expr_lower_loose_bvars`) on `SfAlgLctxStateAt`, preserving
   `LkHeapFVarsFreshForGen ng H'` via `lkHeapFVarsFreshForGen_of_dfsAlloc`!
3. **Closed Zero-Shadowing Compiled Environment `sfRemExtKillCompiledEnv Ψ`:**
   Extends `sfFullCompiledTcEnv Ψ` strictly via **`envOr`** (`0` mocks, `0` `Env.override`, `0`
   externs, `0` exits, `0` overlap with `102`-fn cyclic `lkTcFullRecMod`!) with all 7 general
   real-C0 binding/DFS specs (`lk_expr_has_loose_bvar`, `lk_expr_shift_loose_bvars_core`,
   `lk_expr_lower_loose_bvars`, `lk_expr_abstract`, `lk_lctx_mk_binding`, `lk_lctx_mk_pi`,
   `lk_lctx_mk_lambda` — all verified `∈ lkSfFullMod.fns` via `t_kernel_rfl`!), yielding general
   (`Dom := fun _ => True`!) `sfRemExtKill_mkPiLam_gen_ok`, `sfRemExtKill_mkPiLet_gen_ok`, and
   `sfRemExtKill_lctxMkLambda_gen_ok` directly inside `sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillAbstract

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate2
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec (lkTcFullRecMod)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
  (lkUnivRtCoreSpecsTable lkUnivRtCoreExtraSpecs lkUnivRtCoreEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase (ListRel)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2 (vLCtxOfBinders)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
  (LiveLamBindersIn LiveLetBindersIn lkMkPiLamPure lkMkPiLetPure)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (VLCtxPushFVars)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInst
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfsOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillDfs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillHasBVar
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcRemExtKillAbstract leaked arch imports: {arch.toList}"

local fc_simp_set! wpU := [
  op1_eq_mk, op2_eq_mk, op3_eq_mk,
  wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq, wp_let_and_eq, wp_let_or_eq,
  wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_zext_eq, wp_let_trunc_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq,
  evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne, evalBool_ult_eq, evalBool_ule_eq,
  evalBool_ugt_eq, evalBool_uge_eq, lift1, lift2, liftCmp, shl_three, cast_eq,
  Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq,
  Bool.not_eq_true, beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
private theorem wp_fwd_join_ab {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

/-! ## 0. Pure `abstractPure`, `array64` Bound, & `LkTwoZoneExtInv` Helpers -/

private theorem cell64_disj_self_ab {p a b : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p a ⋆ cell64 p b ⋆ R) m) : False := by
  have h1' : (cell64 p a ⋆ (cell64 p b ⋆ R)) m := by fperm h
  obtain ⟨m1, m2, _, hd, h1, h2⟩ := sep_iff.mp h1'
  have hmem1 : p ∈ m1 := region_mem_base (by decide)
    ⟨Int.toBytes 8 a.toInt, Int.toBytes_length 8 _, h1.symm⟩
  have hmem2 : p ∈ m2 := sep_mem_of_left h2 fun _ hc =>
    region_mem_base (by decide) ⟨Int.toBytes 8 b.toInt, Int.toBytes_length 8 _, hc.symm⟩
  exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd p)
    (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem1, hmem2⟩)

private theorem array64_len_le_2_61_ab {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (array64 p xs ⋆ R) m) : xs.length ≤ 2 ^ 61 := by
  refine Classical.byContradiction fun hgt => ?_
  have hgt' : 2 ^ 61 < xs.length := Nat.lt_of_not_ge hgt
  cases xs with
  | nil => simp at hgt'
  | cons x0 tl =>
    simp only [List.length_cons] at hgt'
    rw [array64_cons] at h
    have hk : 2 ^ 61 - 1 < tl.length := by omega
    have hsp := array64_focus (p + 8) tl hk
    have haddr : p + 8 + BitVec.ofNat 64 (8 * (2 ^ 61 - 1)) = p := by
      rw [BitVec.add_assoc]
      have h0 : (8 : BitVec 64) + BitVec.ofNat 64 (8 * (2 ^ 61 - 1)) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [h0, BitVec.add_zero]
    rw [hsp, haddr] at h
    exact cell64_disj_self_ab (p := p) (a := x0) (b := tl[2 ^ 61 - 1]'hk)
      (R := array64 (p + 8) (List.take (2 ^ 61 - 1) tl) ⋆
        array64 (p + 8) (List.drop (2 ^ 61 - 1 + 1) tl) ⋆ R) (by fperm h)

private theorem array64_load_idx_ab {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {j : BitVec 64} (hj : j.toNat < xs.length)
    (h : (array64 p xs ⋆ R) m) :
    loadVal m i64 (p + j * 8#64) = some (xs[j.toNat]'hj) := by
  have hle := array64_len_le_2_61_ab h
  have hmul : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mul_comm]
  rw [array64_focus p xs hj] at h
  rw [hmul]
  exact loadVal_cell64 (by fperm h)

private theorem lkMDataDepth_abstract_eq_ab (e : LkExpr) (off : Nat) (ss : List LkExpr) :
    lkMDataDepth (e.abstractPure off ss) = lkMDataDepth e := by
  by_cases hem : ss.isEmpty = true
  · unfold LkExpr.abstractPure; rw [ite_eq_left hem]
  · induction e generalizing off with
    | bvar _ | sort _ | const _ _ | lit _ =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]
    | fvar _ | mvar _ =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only; split <;> rfl
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | proj _ _ _ =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; rfl
    | mdata _ _ ih =>
      unfold LkExpr.abstractPure; rw [ite_eq_right hem]; dsimp only [lkMDataDepth]; rw [ih]

private theorem lkExpr_abstractPure_eq_ab (subst : List LkExpr) (hne : subst ≠ []) :
    (∀ off id, (LkExpr.fvar id).abstractPure off subst =
      match lkAbstractScan off subst.length (.fvar id) subst 0 with
      | some idx => .bvar idx | none => .fvar id) ∧
    (∀ off id, (LkExpr.mvar id).abstractPure off subst =
      match lkAbstractScan off subst.length (.mvar id) subst 0 with
      | some idx => .bvar idx | none => .mvar id) ∧
    (∀ off f a, (LkExpr.app f a).abstractPure off subst =
      .app (f.abstractPure off subst) (a.abstractPure off subst)) ∧
    (∀ off nm t b bi, (LkExpr.lam nm t b bi).abstractPure off subst =
      .lam nm (t.abstractPure off subst) (b.abstractPure (off + 1) subst) bi) ∧
    (∀ off nm t b bi, (LkExpr.forallE nm t b bi).abstractPure off subst =
      .forallE nm (t.abstractPure off subst) (b.abstractPure (off + 1) subst) bi) ∧
    (∀ off nm t v b nd, (LkExpr.letE nm t v b nd).abstractPure off subst =
      .letE nm (t.abstractPure off subst) (v.abstractPure off subst)
        (b.abstractPure (off + 1) subst) nd) ∧
    (∀ off md e', (LkExpr.mdata md e').abstractPure off subst =
      .mdata md (e'.abstractPure off subst)) ∧
    (∀ off sn idx e', (LkExpr.proj sn idx e').abstractPure off subst =
      .proj sn idx (e'.abstractPure off subst)) := by
  have he : subst.isEmpty = false := by cases subst; exact absurd rfl hne; rfl
  refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
    (conv => lhs; unfold LkExpr.abstractPure; rw [he]; simp only [Bool.false_eq_true, ↓reduceIte])
  all_goals rfl

private theorem lkName_beq_comm_ab (a b : LkName) : (a == b) = (b == a) := by
  by_cases h : a = b; · subst h; rfl
  rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem lkAbstractScan_drop_step_ab (off n : Nat) (target : LkExpr) (subst : List LkExpr)
    (j : Nat) (hj : j < subst.length) :
    lkAbstractScan off n target (subst.drop j) j =
      match lkAbstractScan off n target (subst.drop (j + 1)) (j + 1) with
      | some idx => some idx
      | none => match target, subst[j] with
        | .fvar n1, .fvar n2 | .mvar n1, .mvar n2 =>
          if n1 == n2 then some (off + n - j - 1) else none
        | _, _ => none := by rw [List.drop_eq_getElem_cons hj]; rfl

private theorem lkAbstractScan_drop_some_ab (off n : Nat) (target : LkExpr) :
    ∀ (xs : List LkExpr) (i k idx : Nat),
      lkAbstractScan off n target (xs.drop k) (i + k) = some idx →
      lkAbstractScan off n target xs i = some idx
  | _, _, 0, _, h => by simpa using h
  | [], _, _ + 1, _, h => by simp [lkAbstractScan] at h
  | _ :: xs, i, k + 1, idx, h => by
    simp only [List.drop_succ_cons] at h
    have h1 := lkAbstractScan_drop_some_ab off n target xs (i + 1) k idx
      (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
    simp [lkAbstractScan, h1]

private theorem lkExprListLiveBvr_mono_ab {H H' : LkHeapMap} (hle : H ⊆_heap H') :
    ∀ {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H' es ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨liveExprIn_mono hle h1, lkExprListLiveBvr_mono_ab hle hr⟩

private theorem lkExprListLiveBvr_take_ab {H : LkHeapMap} :
    ∀ (k : Nat) {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → LkExprListLiveBvr H (es.take k) (ps.take k)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, ⟨h1, hr⟩ => ⟨h1, lkExprListLiveBvr_take_ab k hr⟩

private theorem lkExprListLiveBvr_of_listRel_ab {H : LkHeapMap} :
    ∀ {ps : List (BitVec 64)} {es : List LkExpr},
      ListRel (LiveExprIn H) ps es → LkExprListLiveBvr H es ps
  | [], [], .nil => trivial
  | _ :: _, _ :: _, .cons h1 hr => ⟨h1, lkExprListLiveBvr_of_listRel_ab hr⟩

private theorem tz_expr_has_fvar_ok_ab {M : Nat} {rt p : BitVec 64} {e : LkExpr} {H : LkHeapMap}
    {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasFVar then 1#32 else 0#32, ()) m) :
    lkExprHasFVarSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmD⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hbi := lkExpr_data_invariant e (liveExprIn_bvarBounded he)
  dsimp only [lkExprHasFVarSpec, lkExprDataSpec]
  exact ⟨hdr, e.data, R0, hmD, by rw [hbi.2.1]; exact hQ⟩

private theorem tz_expr_has_expr_mvar_ok_ab {M : Nat} {rt p : BitVec 64} {e : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if e.structHasExprMVar then 1#32 else 0#32, ()) m) :
    lkExprHasExprMVarSpec (p, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  obtain ⟨hdr, R0, hmD⟩ := lkLiveHeapInv_extract_expr_data hinv he
  have hbi := lkExpr_data_invariant e (liveExprIn_bvarBounded he)
  dsimp only [lkExprHasExprMVarSpec, lkExprDataSpec]
  exact ⟨hdr, e.data, R0, hmD, by rw [hbi.2.2.1]; exact hQ⟩

private theorem tz_name_eq_ok_ab {M : Nat} {rt pool a b : BitVec 64} {na nb : LkName}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (hSt : LkAlgRcState M H R)
    (ha : LiveNameIn H a na) (hb : LiveNameIn H b nb)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : Q (if na == nb then 1#32 else 0#32, ()) m) :
    Core.ProofsCoreAlgName.lkNameEqSpec (pool, a, b, ()) m Q X := by
  have hinv := lkTwoZoneExt_to_liveHeapInv hm hSt.2.2.2.2.2.1
  exact ⟨LiveNatIn H, na, nb, lkNatPairCompat_of_liveHeapInv hinv hSt.2.2.1.1,
    lkNameMemAt_det_of_wf hSt.1, liveNameIn_to_lkNameMemAt hinv ha,
    liveNameIn_to_lkNameMemAt hinv hb, hQ⟩

private theorem tz_expr_var_name_ok_ab {M : Nat} {rt p : BitVec 64} {e : LkExpr} {nm : LkName}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hSt : LkAlgRcState M H R) (he : LiveExprIn H p e)
    (hvar : e = .fvar nm ∨ e = .mvar nm)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ nmp, LiveNameIn H nmp nm → Q (nmp, ()) m) :
    lkCtorGetSpec (p, 0#32, ()) m Q X := by
  rcases hvar with rfl | rfl <;>
    (rcases he with ⟨nmp, hc, hnm⟩
     exact tz_ctor_get_ok hSt hc (idx := 0#32) (by simp) hm (hQ nmp hnm))

private theorem abs_has_var_wp_ab {Γ : Env} {M : Nat} {rt e : BitVec 64} {eE : LkExpr}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} {onNoVar : Expr Val Cont [i64]} {JHas : Cont []}
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hSt : LkAlgRcState M H R) (he : LiveExprIn H e eE)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hNo : eE.structHasFVar = false → eE.structHasExprMVar = false → wp Γ Q X onNoVar m)
    (hYes : (eE.structHasFVar = true ∨ eE.structHasExprMVar = true) → JHas () m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i32]) "lk_expr_has_fvar" (.var e, ()) fun p1 =>
      .let_ (op2 (.cmp .eq i32) (.var p1.fst) (.imm 0)) fun p2 => .jnz (.var p2.fst)
        (.call (as := [i64]) (bs := [i32]) "lk_expr_has_expr_mvar" (.var e, ()) fun p3 =>
          .let_ (op2 (.cmp .eq i32) (.var p3.fst) (.imm 0)) fun p4 =>
            .jnz (.var p4.fst) onNoVar (.jump JHas ()))
        (.jump JHas ())) m := by
  apply wp_call_of_spec; apply hHasFVar; dsimp only [vals, Arg.val]
  refine tz_expr_has_fvar_ok_ab hSt he hm ?_; fsimp [wpU]
  by_cases hfv : eE.structHasFVar = true
  · rw [ite_eq_left hfv]; exact jnz_np (by decide) (hYes (Or.inl hfv))
  · have hfvF := Bool.eq_false_iff.mpr hfv; rw [ite_eq_right hfv]
    refine jnz_p rfl ?_
    apply wp_call_of_spec; apply hHasEMVar; dsimp only [vals, Arg.val]
    refine tz_expr_has_expr_mvar_ok_ab hSt he hm ?_; fsimp [wpU]
    by_cases hmv : eE.structHasExprMVar = true
    · rw [ite_eq_left hmv]; exact jnz_np (by decide) (hYes (Or.inr hmv))
    · have hmvF := Bool.eq_false_iff.mpr hmv; rw [ite_eq_right hmv]
      exact jnz_p rfl (hNo hfvF hmvF)

private theorem bv64_sub1_toNat_ab {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ x.toNat; omega)]; rfl

private theorem dfs_abs_leaf_alloc_wp {Γ : Env} {rt pool n subst craw : BitVec 64}
    {M : Nat} {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {ext0 : AllocMap}
    {crawCap : Nat} {e0 : LkExpr} {ss : List LkExpr} {ps : List (BitVec 64)}
    {curName : LkName} {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {Jd3 : Cont DfsDescTs} {st : LkRcDfsSt craw} {m : Mem 64}
    (env : LkRcDfsEnv Γ) (hNameEq : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec)
    (hsubNe : ss ≠ []) (hnLen : ss.length = n.toNat)
    (harr : ∀ m', F m' → ∃ Rf, (array64 subst ps ⋆ Rf) m')
    (hsubR : LkExprListLiveBvr H0 ss (ps.take n.toNat))
    (hnLePs : n.toNat ≤ ps.length)
    (hinv : LkRcDfsLoopInvAlloc M H0 R0 ext0 crawCap e0 (fun off x => x.abstractPure off ss) st)
    (hoom0 : st.oom = 0#32) (hhr0 : st.hasRes = 0#32)
    (hleaf : (st.topE = .fvar curName ∧ lkExprTag st.topE = 1#32) ∨
      (st.topE = .mvar curName ∧ lkExprTag st.topE = 2#32))
    (hm : LkRcDfsLoopMem rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJd3 : DfsDescContAllocOk M H0 R0 ext0 crawCap e0 (fun off x => x.abstractPure off ss) rt
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jd3) :
    wp Γ Q X (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (.var st.cur, .imm 0, ())
      fun p_17 => .group (sig := [[i64, i64, i32]]) (fun Js6 => .cons
      (fun p_18 => .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .group (sig := [[i32, i64, i32]]) (fun _ => .cons (fun p => .jump Jd3 (.var st.cap,
          .var st.stk, .var st.top, .var st.cur, .var p.1, .var p.2.1, .var p.2.2.1, ())) .nil)
          fun Js => .let_ (op2 (.cmp .eq i32) (.var p_18.2.2.1) (.imm 0)) fun p => .jnz (.var p.1)
            (.call (as := [i64]) (bs := []) "lk_inc" (.var st.cur, ()) fun _ =>
              .jump Js.1 (.imm 1, .var st.cur, .var st.oom, ()))
            (.group (sig := [[i32, i32]]) (fun _ => .cons (fun p => .jump Js.1 (.var p.1,
              .var p_18.1, .var p.2.1, ())) .nil) fun Js2 =>
              .let_ (op2 (.cmp .eq i64) (.var p_18.1) (.imm 0)) fun p => .jnz (.var p.1)
                (.jump Js2.1 (.var st.hasRes, .imm 1, ()))
                (.jump Js2.1 (.imm 1, .var st.oom, ())))) .nil) fun JsExit =>
      .let_ (op2 (.cmp .ugt i64) (.var p_18.2.1) (.imm 0)) fun p_19 => .jnz (.var p_19.1)
        (.let_ (op2 (.cmp .eq i32) (.var p_18.2.2.1) (.imm 0)) fun p_20 => .jnz (.var p_20.1)
          (.let_ (op2 (.sub i64) (.var p_18.2.1) (.imm 1)) fun p_21 =>
           .let_ (op2 (.mul i64) (.var p_21.1) (.imm 8)) fun p_22 =>
           .let_ (op2 (.add i64) (.var subst) (.var p_22.1)) fun p_23 =>
           .load i64 (.var p_23.1) fun ld =>
          .group (sig := [[i64, i32]]) (fun _ => .cons (fun p => .jump Js6.1 (.var p.1,
            .var p_21.1, .var p.2.1, ())) .nil) fun JsIter =>
            .call (as := [i64]) (bs := [i32]) "lk_obj_tag" (.var ld, ()) fun p_24 =>
            .let_ (op2 (.cmp .eq i32) (.var p_24.1) (.var (lkExprTag st.topE))) fun p_25 =>
            .jnz (.var p_25.1)
              (.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get" (.var ld, .imm 0, ())
                fun p_26 => .call (as := [i64, i64, i64]) (bs := [i32]) "lk_name_eq"
                (.var pool, .var p_26.1, .var p_17.1, ()) fun p_27 =>
              .let_ (op2 (.cmp .ne i32) (.var p_27.1) (.imm 0)) fun p_28 => .jnz (.var p_28.1)
                (.let_ (op2 (.sub i64) (.var n) (.var p_21.1)) fun p_29 =>
                 .let_ (op2 (.sub i64) (.var p_29.1) (.imm 1)) fun p_30 =>
                 .group (sig := [[i64]]) (fun _ => .cons (fun p => .jump JsIter.1 (.var p.1,
                   .imm 1, ())) .nil) fun JsBvr =>
                  .let_ (op2 (.cmp .uge i64) (.var st.off) (.imm 1048575)) fun p_31 =>
                  .jnz (.var p_31.1) (.jump JsBvr.1 (.imm 0, ()))
                    (.let_ (op2 (.sub i64) (.imm 1048575) (.var st.off)) fun p_32 =>
                     .let_ (op2 (.cmp .uge i64) (.var p_30.1) (.var p_32.1)) fun p_33 =>
                     .jnz (.var p_33.1) (.jump JsBvr.1 (.imm 0, ()))
                      (.let_ (op2 (.add i64) (.var st.off) (.var p_30.1)) fun p_34 =>
                       .call (as := [i64]) (bs := [i64]) "lk_box" (.var p_34.1, ()) fun p_35 =>
                       .call (as := [i64, i64]) (bs := [i64]) "lk_expr_mk_bvar"
                         (.var rt, .var p_35.1, ()) fun p => .jump JsBvr.1 (.var p.1, ()))))
                (.jump JsIter.1 (.var p_18.1, .var p_18.2.2.1, ())))
              (.jump JsIter.1 (.var p_18.1, .var p_18.2.2.1, ())))
          (.jump JsExit.1 ())) (.jump JsExit.1 ())) .nil)
      fun Js6 => .jump Js6.1 (.var st.res, .var n, .imm 0, ())) m := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  let Fw := st.cb.mem ⋆ bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆ F1
  let f : Nat → LkExpr → LkExpr := fun off x => x.abstractPure off ss
  let sc := lkAbstractScan st.off.toNat ss.length st.topE
  obtain ⟨hFVarEq, hMVarEq, _⟩ := lkExpr_abstractPure_eq_ab ss hsubNe
  obtain ⟨hcur0, hoffEq⟩ := (hinv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).2.2.1 hhr0
  have hcurH := liveExprIn_mono hinv.1.1.1 hcur0
  have hsubH := lkExprListLiveBvr_mono_ab hinv.1.1.1 hsubR
  have hlenTake : (ps.take n.toNat).length = ss.length := by
    rw [List.length_take_of_le hnLePs, hnLen]
  have habsLeaf : f st.topOff st.topE =
      match sc ss 0 with | some idx => .bvar idx | none => st.topE := by
    dsimp only [f, sc]; rw [← hoffEq]
    rcases hleaf with ⟨hce, _⟩ | ⟨hce, _⟩ <;>
      (rw [hce]; first | exact hFVarEq _ _ | exact hMVarEq _ _)
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ Fw) m := by
    unfold LkRcDfsLoopMem at hm; dsimp only [Fw, F1]; fperm hm
  have hloadArr : ∀ {H1 : LkHeapMap} {m1 : Mem 64} {k : BitVec 64} (hk : k.toNat < n.toNat),
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ Fw) m1 →
      loadVal m1 i64 (subst + k * 8#64) = some ((ps.take n.toNat)[k.toNat]'(by
        rw [List.length_take_of_le hnLePs]; exact hk)) := by
    intro H1 m1 k hk hm1
    have hspF : (F ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (dfsFramesWords st.frames.reverse) ++ st.tail) ⋆
        region (craw + 408#64) (crawCap - 408))) m1 := by dsimp only [Fw, F1] at hm1; fperm hm1
    obtain ⟨mF, mO, rfl, hd, hF, hO⟩ := sep_iff.mp hspF
    obtain ⟨Rf, hArrF⟩ := harr mF hF
    have hArrAll : (array64 subst ps ⋆ (Rf ⋆ Eq mO)) (mF ∪ mO) := by
      have h0 := sep_iff.mpr ⟨mF, mO, rfl, hd, hArrF, rfl⟩; fperm h0
    have hld := array64_load_idx_ab (by omega : k.toNat < ps.length) hArrAll
    simpa [List.getElem_take] using hld
  apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
  refine tz_expr_var_name_ok_ab hinv.1.2.1 hcurH (hleaf.imp And.left And.left) hm_w
    fun curNm hcurNm => ?_
  let Rtot := dfsTotalRc R0 st.cb st.frames st.oom st.hasRes st.res
  refine wp_while_record (ts := [i64, i64, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 32 × LkHeapMap)
    (fun a => (a.1, a.2.1, a.2.2.1, ()))
    (fun a => if a.2.2.1 = 0#32 then a.2.1.toNat + 1 else 0)
    (fun a => let (r, j, fnd, H1) := a
      j.toNat ≤ ss.length ∧ LkHeapPin st.H H1 ∧ LkDfsExprAlloc st.H H1 ∧
      ((fnd = 0#32 ∧ H1 = st.H ∧ sc (ss.drop j.toNat) j.toNat = none) ∨
       (fnd = 1#32 ∧
        LkAlgRcState M H1 (if r = 0#64 then Rtot else rcAdd1 Rtot r) ∧
        ∃ idx, sc ss 0 = some idx ∧ (r = 0#64 ∨ LiveExprIn H1 r (.bvar idx)))))
    (fun a => LkTwoZoneExtInv rt a.2.2.2 LkPersistMap.empty st.ext) Fw
    (fun _L hL => hL (st.res, n, 0#32, st.H) m
      ⟨by omega, lkHeapPin_refl st.H, lkDfsExprAlloc_refl st.H,
       Or.inl ⟨rfl, rfl, by rw [← hnLen, List.drop_length]; rfl⟩⟩ hm_w)
    fun _L ⟨r, j, fnd, H1⟩ m1 ⟨hjLe, hPin1, hDfs1, hst1⟩ hm1 ih => ?_
  dsimp only [Blocks.get] at hjLe hPin1 hDfs1 hst1 hm1 ⊢
  refine wp_join_state0 (α := Unit) (fun _ m' => m' = m1 ∧ (j = 0#64 ∨ fnd ≠ 0#32))
    (fun _J _ m' ⟨hmEq, hexit⟩ => by
      subst m'
      refine wp_fwd_join_ab fun Jp hJp => ?_; fsimp [wpU]
      rcases hst1 with ⟨rfl, rfl, hnone⟩ | ⟨rfl, hSt1, idx, hsome, hresBvr⟩
      · have hnone0 : sc ss 0 = none := by
          rcases hexit with rfl | hne; · simpa using hnone
          exact absurd rfl hne
        refine jnz_p rfl ?_
        apply wp_call_of_spec; apply env.hInc; dsimp only [vals, Arg.val]
        refine lkAlgRc_inc hinv.1.2.1 (liveExprIn_liveObjAt hcurH) hm1 fun m2 hle2 hSt2 hm2 => ?_
        exact hJp (1#32, st.cur, st.oom, ()) m2 (by
          dsimp only [wp, vals, Arg.val]
          exact hJd3 { st with hasRes := 1#32, res := st.cur, H := st.H.incAtN st.cur 1 } m2
            (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
                have := lkExprDfsWork_ge2 st.topE; simp; omega)
            (dfs_inv_set_res_alloc hinv hoom0 hhr0 (lkHeapPin_incAtN st.cur (lkHeapPin_refl st.H))
              (lkDfsExprAlloc_of_sub (lkDfsExprAlloc_refl st.H) (lkHeapSubEq_incAtN st.H st.cur))
              hSt2 (by dsimp only [f] at habsLeaf; rw [habsLeaf, hnone0]
                       exact liveExprIn_mono hle2 hcurH))
            (by unfold LkRcDfsLoopMem; dsimp only [Fw, F1] at hm2 ⊢; fperm hm2) rfl)
      · refine jnz_np (by decide) (wp_fwd_join_ab fun Jp2 hJp2 => ?_); fsimp [wpU]
        by_cases hr0 : r = 0#64
        · rw [ite_eq_left hr0] at hSt1
          have hinv1 : LkRcDfsLoopInvAlloc M H0 R0 ext0 crawCap e0 f
              { st with res := r, oom := 1#32, H := H1 } := by
            rcases hinv with ⟨⟨h0, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
              _, hle2, _⟩, hDfs0⟩
            have hRcO : Rtot = dfsTotalRc R0 st.cb st.frames 1#32 st.hasRes r := by
              funext q; unfold Rtot dfsTotalRc
              simp only [hhr0, show (0#32 : BitVec 32) ≠ 1#32 by decide,
                show (1#32 : BitVec 32) ≠ 0#32 by decide, and_false, ↓reduceIte]
            have hcb' : lkRepCacheWfOn st.cb st.ext H1 f := by
              rcases h5 with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
              exact ⟨a1, a2, a3, a4, a5, a6, a7, fun ent hE hk =>
                let ⟨e, hK, hV⟩ := a8 ent hE hk
                ⟨e, liveExprIn_mono hPin1.1 hK, liveExprIn_mono hPin1.1 hV⟩⟩
            exact ⟨⟨lkHeapPin_trans h0 hPin1, hRcO ▸ hSt1, h1, h2, h3, h4, hcb', h6, h7, h8, h9,
              h10, h11, h12, h13, h14, Or.inr rfl, hle2, fun h => by cases h⟩,
              lkDfsExprAlloc_trans hDfs0 hDfs1 hPin1.1⟩
          exact jnz_p hr0 (hJp2 _ m1 (hJp _ m1 (hJd3 { st with res := r, oom := 1#32, H := H1 } m1
            (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]; simp) hinv1
            (by unfold LkRcDfsLoopMem; dsimp only [Fw, F1] at hm1 ⊢; fperm hm1) rfl)))
        · rw [ite_eq_right hr0] at hSt1
          rcases hresBvr with hbad | hbvrReal; · exact absurd hbad hr0
          exact jnz_np hr0 (hJp2 _ m1 (hJp _ m1 (hJd3 { st with hasRes := 1#32, res := r, H := H1 }
            m1 (by dsimp only [LkRcDfsSt.meas]; rw [hoom0, hhr0]
                   have := lkExprDfsWork_ge2 st.topE; simp; omega)
            (dfs_inv_set_res_alloc hinv hoom0 hhr0 hPin1 hDfs1 hSt1
              (by dsimp only [f] at habsLeaf; rw [habsLeaf, hsome]; exact hbvrReal))
            (by unfold LkRcDfsLoopMem; dsimp only [Fw, F1] at hm1 ⊢; fperm hm1) rfl))))
    fun JExit hJExit => ?_
  fsimp [wpU]; by_cases hj0 : j = 0#64
  · subst hj0; exact jnz_f (by decide) (hJExit () m1 ⟨rfl, Or.inl rfl⟩)
  · have hjPos : 0 < j.toNat := Nat.pos_of_ne_zero fun h => hj0 (BitVec.eq_of_toNat_eq h)
    have hgt : (0#64 : BitVec 64).ult j = true := by simp [BitVec.ult, hjPos]
    refine jnz_t hgt ?_
    rcases hst1 with ⟨rfl, rfl, hnone⟩ | ⟨rfl, _⟩
    · refine jnz_p rfl ?_
      have hj1 := bv64_sub1_toNat_ab hjPos
      have hj1Lt : (j - 1#64).toNat < ss.length := by omega
      have hld := hloadArr (k := j - 1#64) (by omega) hm1
      refine ⟨_, hld, ?_⟩
      have hsReal := lkExprListLiveBvr_get hsubH hj1Lt (by rw [hlenTake]; exact hj1Lt)
      have hstepScan := lkAbstractScan_drop_step_ab st.off.toNat ss.length st.topE ss
        (j - 1#64).toNat hj1Lt
      dsimp only [sc] at hnone
      rw [show (j - 1#64).toNat + 1 = j.toNat by omega, hnone] at hstepScan
      refine wp_join_state (ts := [i64, i32]) (α := BitVec 64 × BitVec 32 × LkHeapMap)
        (fun a => (a.1, a.2.1, ()))
        (fun a m2 => let (nr, nf, H2) := a
          LkHeapPin st.H H2 ∧ LkDfsExprAlloc st.H H2 ∧
          (LkTwoZoneExtInv rt H2 LkPersistMap.empty st.ext ⋆ Fw) m2 ∧
          ((nf = 0#32 ∧ H2 = st.H ∧ sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat = none) ∨
           (nf = 1#32 ∧ LkAlgRcState M H2 (if nr = 0#64 then Rtot else rcAdd1 Rtot nr) ∧
            ∃ idx, sc ss 0 = some idx ∧ (nr = 0#64 ∨ LiveExprIn H2 nr (.bvar idx)))))
        (fun _J ⟨nr, nf, H2⟩ m2 ⟨hP2, hD2, hm2, hI2⟩ => by
          dsimp only [Blocks.get]
          refine ih (nr, j - 1#64, nf, H2) m2 ?_ ⟨by omega, hP2, hD2, hI2⟩ hm2
          rcases hI2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only
          · rw [ite_eq_left rfl, ite_eq_left rfl]; omega
          · rw [ite_eq_right (by decide), ite_eq_left rfl]; omega)
        fun JIter hJIter => ?_
      apply wp_call_of_spec; apply env.hTag; dsimp only [vals, Arg.val]
      refine tz_expr_tag_ok hinv.1.2.1 hsReal hm1 ?_; fsimp [wpU]
      by_cases htagEq : lkExprTag ss[(j - 1#64).toNat] = lkExprTag st.topE
      · have hmatch : (∃ sNm, ss[(j - 1#64).toNat] = .fvar sNm ∧ st.topE = .fvar curName) ∨
            (∃ sNm, ss[(j - 1#64).toNat] = .mvar sNm ∧ st.topE = .mvar curName) := by
          rcases hleaf with ⟨hce, ht⟩ | ⟨hce, ht⟩ <;>
            (rw [ht] at htagEq; cases hsE : ss[(j - 1#64).toNat] <;>
              simp only [hsE, lkExprTag] at htagEq)
          all_goals first
            | exact Or.inl ⟨_, rfl, hce⟩ | exact Or.inr ⟨_, rfl, hce⟩
            | exact absurd htagEq (by decide)
        refine jnz_p htagEq ?_
        obtain ⟨sNm, hpair⟩ : ∃ sNm,
            (ss[(j - 1#64).toNat] = .fvar sNm ∧ st.topE = .fvar curName) ∨
            (ss[(j - 1#64).toNat] = .mvar sNm ∧ st.topE = .mvar curName) :=
          hmatch.elim (fun ⟨sNm, h1, h2⟩ => ⟨sNm, Or.inl ⟨h1, h2⟩⟩)
            (fun ⟨sNm, h1, h2⟩ => ⟨sNm, Or.inr ⟨h1, h2⟩⟩)
        apply wp_call_of_spec; apply env.hGet; dsimp only [vals, Arg.val]
        refine tz_expr_var_name_ok_ab hinv.1.2.1 hsReal (hpair.imp And.left And.left) hm1
          fun sNmP hsNmLive => ?_
        apply wp_call_of_spec; apply hNameEq; dsimp only [vals, Arg.val]
        refine tz_name_eq_ok_ab hinv.1.2.1 hsNmLive hcurNm hm1 ?_; fsimp [wpU]
        by_cases hneq : sNm = curName
        · rw [ite_eq_left hneq]
          have hidxEq : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat =
              some (st.off.toNat + ss.length - (j - 1#64).toNat - 1) := by
            dsimp only [sc]; rw [hstepScan]
            have hc : (curName == sNm) = true := beq_iff_eq.mpr hneq.symm
            rcases hpair with ⟨hsE, hce⟩ | ⟨hsE, hce⟩ <;> simp only [hsE, hce, hc, ↓reduceIte]
          have hdelta : ((n - (j - 1#64)) - 1#64).toNat = ss.length - (j - 1#64).toNat - 1 := by
            have hnj : (n - (j - 1#64)).toNat = n.toNat - (j - 1#64).toNat :=
              BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
            rw [bv64_sub1_toNat_ab (by omega), hnj]; omega
          refine ⟨fun _ => wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap)
            Prod.fst (fun a m2 => LkHeapPin st.H a.2 ∧ LkDfsExprAlloc st.H a.2 ∧
              LkAlgRcState M a.2 (if a.1 = 0#64 then Rtot else rcAdd1 Rtot a.1) ∧
              (LkTwoZoneExtInv rt a.2 LkPersistMap.empty st.ext ⋆ Fw) m2 ∧
              (a.1 = 0#64 ∨ LiveExprIn a.2 a.1
                (.bvar (st.off.toNat + ss.length - (j - 1#64).toNat - 1))))
            (fun _J ⟨rb, H2⟩ m2 ⟨hP2, hD2, hSt2, hm2, hrb⟩ => by
              fsimp [wpU]
              exact hJIter (rb, 1#32, H2) m2
                ⟨hP2, hD2, hm2, Or.inr ⟨rfl, hSt2, _,
                  lkAbstractScan_drop_some_ab _ _ _ _ 0 _ _ (by simpa using hidxEq), hrb⟩⟩)
            fun JBvr hJBvr => ?_, fun h => absurd h (by decide)⟩
          fsimp [wpU]
          by_cases hoffBig : (1048575#64 : BitVec 64).ule st.off = true
          · exact jnz_t hoffBig
              (hJBvr (0#64, st.H) m1 ⟨lkHeapPin_refl st.H, lkDfsExprAlloc_refl st.H,
              by rw [ite_eq_left rfl]; exact hinv.1.2.1, hm1, Or.inl rfl⟩)
          · have hoffSm := Bool.eq_false_iff.mpr hoffBig
            have hoffLt : st.off.toNat < lkExprMaxBvr := by
              unfold BitVec.ule at hoffSm; unfold lkExprMaxBvr; simp at hoffSm; omega
            have hrem : (1048575#64 - st.off).toNat = lkExprMaxBvr - st.off.toNat := by
              unfold lkExprMaxBvr at hoffLt ⊢
              rw [BitVec.toNat_sub_of_le
                (by rw [BitVec.le_def]; change st.off.toNat ≤ 1048575; omega)]
              rfl
            refine jnz_f hoffSm ?_
            by_cases hdelBig : (1048575#64 - st.off).ule ((n - (j - 1#64)) - 1#64) = true
            · exact jnz_t hdelBig (hJBvr (0#64, st.H) m1 ⟨lkHeapPin_refl st.H,
                lkDfsExprAlloc_refl st.H,
                by rw [ite_eq_left rfl]; exact hinv.1.2.1, hm1, Or.inl rfl⟩)
            · have hdelSm := Bool.eq_false_iff.mpr hdelBig
              have hidxLt : st.off.toNat + ss.length - (j - 1#64).toNat - 1 < lkExprMaxBvr := by
                unfold BitVec.ule at hdelSm; rw [hrem, hdelta] at hdelSm; simp at hdelSm; omega
              have hsumEq : st.off + ((n - (j - 1#64)) - 1#64) =
                  BitVec.ofNat 64 (st.off.toNat + ss.length - (j - 1#64).toNat - 1) := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, hdelta, BitVec.toNat_ofNat]
                unfold lkExprMaxBvr at hidxLt; omega
              refine jnz_f hdelSm ?_
              apply wp_call_of_spec; apply env.hBox; dsimp only [vals, Arg.val, lkBoxSpec]
              apply wp_call_of_spec; apply env.hMkBVar; dsimp only [vals, Arg.val]
              refine dfs_mk_bvar_box_alloc_ok hinv.1.2.1 hsumEq hidxLt hm1
                fun rb H2 m2 hP2 hD2 hSt2 hm2 hrb => hJBvr (rb, H2) m2 ⟨hP2, hD2, hSt2, hm2,
                  by by_cases h0 : rb = 0#64
                     · exact Or.inl h0
                     · exact Or.inr (hrb h0)⟩
        · rw [ite_eq_right hneq]
          have hnone' : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat = none := by
            dsimp only [sc]; rw [hstepScan]
            have hc : (curName == sNm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hneq)
            rcases hpair with ⟨hsE, hce⟩ | ⟨hsE, hce⟩ <;>
              simp only [hsE, hce, hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => absurd rfl h, fun _ => hJIter (r, 0#32, st.H) m1
            ⟨lkHeapPin_refl st.H, lkDfsExprAlloc_refl st.H, hm1, Or.inl ⟨rfl, rfl, hnone'⟩⟩⟩
      · have hnone' : sc (ss.drop (j - 1#64).toNat) (j - 1#64).toNat = none := by
          dsimp only [sc]; rw [hstepScan]; rcases hleaf with ⟨hce, ht⟩ | ⟨hce, ht⟩ <;>
            (rw [ht] at htagEq; cases hsE : ss[(j - 1#64).toNat] <;>
              simp only [hsE, hce, lkExprTag] at htagEq ⊢)
          all_goals first | rfl | exact absurd trivial htagEq
        exact jnz_np htagEq (hJIter (r, 0#32, st.H) m1
          ⟨lkHeapPin_refl st.H, lkDfsExprAlloc_refl st.H, hm1, Or.inl ⟨rfl, rfl, hnone'⟩⟩)
    · exact jnz_np (by decide) (hJExit () m1 ⟨rfl, Or.inr (by decide)⟩)

/-! ## 1. General Exact-RC `lk_expr_abstract` Spec & WP (ZERO `LkExprBindFastOk`!) -/

public section

/-- **General Exact-RC `lk_expr_abstract(rt, pool, ep, n, subst)` Specification:**
Works on ANY expression `e` (including `.fvar`/`.mvar`-containing expressions!) and ANY `subst`
array with `n.toNat ≤ ps.length`, returning BOTH `LkHeapPin H H'` AND `LkDfsExprAlloc H H'`
(preserving `LkHeapFVarsFreshForGen ng H'` and all read-only structural heap invariants!). -/
@[expose] def lkExprAbstractRcSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, ep, n, subst, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (ext : AllocMap)
      (e : LkExpr) (ss : List LkExpr) (ps : List (BitVec 64)) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgRcState M H R ∧
      LiveExprIn H ep e ∧
      (∀ m', F m' → ∃ Rf, (array64 subst ps ⋆ Rf) m') ∧
      LkExprListLiveBvr H ss ps ∧ n.toNat ≤ ps.length ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m', LkHeapPin H H' → LkDfsExprAlloc H H' →
        LkAlgRcState M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → LiveExprIn H' r (e.abstractPure 0 (ss.take n.toNat))) → Q (r, ()) m'

theorem lkExprAbstractRcSpec_mono : SpecMono lkExprAbstractRcSpec := by
  rintro ⟨rt, pool, ep, n, subst, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, ext, e, ss, ps, F, hFr, hSt, he, harr, hsub, hnLe, hm, hQ⟩ himp
  exact ⟨M, H, R, ext, e, ss, ps, F, hFr, hSt, he, harr, hsub, hnLe, hm,
    fun r H' m' hP hD hSt' hm' hr => himp _ _ (hQ r H' m' hP hD hSt' hm' hr)⟩

theorem lkExprAbstractRcSpec_xfree : lkExprAbstractRcSpec.XFree := by xfree

/-- **General Real-Compiled `lk_expr_abstract` WP (ZERO `LkExprBindFastOk` restriction!):**
Directly proves `Func.wp Γ lk_expr_abstract.body` against `lkExprAbstractRcSpec`, reusing
`UnivTcRemExtKillDfs`'s shared 5-word DFS engine (`dfs_after_loop_alloc_wp`, `dfs_inc_res_alloc_wp`,
`dfs_push_alloc_wp`, `dfs_ascent_alloc_wp`) definitionally (`rfl`)! -/
theorem lk_expr_abstract_rc_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hBox : Γ.Has "lk_box" lkBoxSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNameEq : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec)
    (hHasFVar : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec)
    (hHasEMVar : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec)
    (hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec)
    (hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprAbstractRcSpec xs m Q X → Func.wp Γ lk_expr_abstract.body xs m Q X := by
  have env : LkRcDfsEnv Γ := ⟨hRealloc, hFree, hBox, hTag, hInc, hDec, hGet, hBvr, hMkBVar,
    hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_abstract]; rintro ⟨rt, pool, e0p, n, subst, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0', ext0, e0, ssAll, ps, F, hFr0, hSt0', he0, harr, hsubAll, hnLePs, hm0, hQ0'⟩
  let ss := ssAll.take n.toNat
  have hlenAll := lkExprListLiveBvr_len hsubAll
  have hnLen : ss.length = n.toNat := by dsimp only [ss]; rw [List.length_take_of_le (by omega)]
  have hsubR : LkExprListLiveBvr H0 ss (ps.take n.toNat) :=
    lkExprListLiveBvr_take_ab n.toNat hsubAll
  obtain ⟨R0, hR0Le, hPinBase, hSt0, hPin0⟩ := lkPinBase_of_algRc hSt0'
  have hQ0 : ∀ r H' m', LkHeapPin H0 H' → LkDfsExprAlloc H0 H' →
      LkAlgRcState M H' (if r = 0#64 then R0 else rcAdd1 R0 r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → LiveExprIn H' r (e0.abstractPure 0 ss)) → Q (r, ()) m' :=
    fun r H' m' hPin' hDfs' hSt' hm' hr => hQ0' r H' m' hPin' hDfs'
      (lkAlgRcState_weaken_R (fun q => by by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hSt')
      hm' hr
  unfold Func.wp lk_expr_abstract_body
  let f : Nat → LkExpr → LkExpr := fun off x => x.abstractPure off ss
  refine wp_join_state0 (α := Unit) (fun _ m1 => m1 = m0 ∧ f 0 e0 = e0)
    (fun _J _ m1 ⟨hmEq, heq⟩ => by
      subst hmEq; apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
      refine lkAlgRc_inc hSt0 (liveExprIn_liveObjAt he0) hm0 fun m2 hle1 hSt1 hm1 => ?_
      have he0Ne := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he0).1
      exact hQ0 e0p _ m2 (lkHeapPin_incAtN e0p hPin0)
        (lkDfsExprAlloc_of_sub (lkDfsExprAlloc_refl H0) (lkHeapSubEq_incAtN H0 e0p))
        (by rw [ite_eq_right he0Ne]; exact hSt1) hm1
        fun _ => by dsimp only [f] at heq; rw [heq]; exact liveExprIn_mono hle1 he0)
    fun JSc hJSc => ?_
  fsimp [wpU]; by_cases hn0 : n = 0#64
  · have hnil : ss = [] := List.eq_nil_of_length_eq_zero (by rw [hnLen, hn0]; rfl)
    exact jnz_p hn0 (hJSc () m0 ⟨rfl, abstractPure_shortCircuit e0 0 ss (Or.inr hnil)⟩)
  · have hsubNe : ss ≠ [] := fun h => by
      rw [h] at hnLen; simp at hnLen; exact hn0 (BitVec.eq_of_toNat_eq hnLen.symm)
    refine jnz_np hn0 (wp_join_state0 (α := Unit) (fun _ m1 => m1 = m0)
      (fun _J _ m1 hmEq => ?_) fun JWork hJWork =>
        abs_has_var_wp_ab hHasFVar hHasEMVar hSt0 he0 hm0
          (fun hfvF hmvF =>
            hJSc () m0 ⟨rfl, abstractPure_shortCircuit e0 0 ss (Or.inl ⟨hfvF, hmvF⟩)⟩)
          (fun _ => hJWork () m0 rfl))
    subst hmEq; apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
    refine lkTwoZoneExt_malloc_buf hm0 fun craw m1 hresC => ?_
    rcases hresC with ⟨rfl, hm1⟩ |
      ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
    · fsimp [wpU]
      exact jnz_p rfl (hQ0 0#64 H0 m1 hPin0 (lkDfsExprAlloc_refl H0)
        (by rw [ite_eq_left rfl]; exact hSt0) hm1 fun h => absurd rfl h)
    · fsimp [wpU]; refine jnz_np hcraw0 ?_
      have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
      have hcrawLt : crawCap < 2 ^ 64 := by omega
      rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
      let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
      apply wp_call_of_spec; apply hRepInit; dsimp only [vals, Arg.val]
      refine lkRepCacheBuf_rc_init (ext := ext0.insert craw crawCap) (H := H0) (f := f)
        hcraw0 (by fperm hm1) fun cb0 hcb0Es hcb0Rc hcb0K0 hcb0Wf m2 hm2 => ?_
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val]
      refine lkTwoZoneExt_malloc_buf (F := cb0.mem ⋆ F1) (by fperm hm2) fun sraw m3 hresS => ?_
      rcases hresS with ⟨rfl, hm3⟩ |
        ⟨stkCap, hsraw0, _, hstkLe, _, _, _, hstkFit, hstkNone1, _, hm3⟩
      · fsimp [wpU]; refine jnz_p rfl ?_
        have hStCb0 : LkAlgRcState M H0 (fun q => R0 q + lkRepSlotRc cb0.slots q) := by
          have : (fun q => R0 q + lkRepSlotRc cb0.slots q) = R0 := by
            funext q; rw [hcb0Rc q]; omega
          exact this.symm ▸ hSt0
        have hFrDes0 : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
            else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
          rw [ite_eq_left hcb0Es]
          exact fun p c hp m' hm' => lkExtFramed_dfs_craw_only hFr0 p c hp m'
            (by dsimp only [F1] at hm'; fperm hm')
        apply wp_call_of_spec; apply hRepDes; dsimp only [vals, Arg.val]
        refine lkRepCacheBuf_rc_destroy_sub hFrDes0 hPinBase hPin0 (fun _ => Nat.le_refl _)
          hStCb0 hcb0Wf (by fperm hm3) fun H4 m4 hPin04 hSub04 _ hSt4 hm4 => ?_
        rw [ite_eq_left hcb0Es] at hm4
        have hregC : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext0.insert craw crawCap) ⋆
            region craw crawCap ⋆ F) m4 := by
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)]
          dsimp only [F1] at hm4; fperm hm4
        have hFrC : LkExtFramed ((ext0.insert craw crawCap).erase craw) F := by
          rw [allocMap_er_ins_d hcrawNone]; exact hFr0
        apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val]
        refine lkTwoZoneExt_free_buf hcraw0 (by omega) (AllocMap.insert_self _ _ _) hFrC hregC
          fun m5 hm5 => ?_
        rw [allocMap_er_ins_d hcrawNone] at hm5
        exact hQ0 0#64 H4 m5 hPin04 (lkDfsExprAlloc_of_sub (lkDfsExprAlloc_refl H0) hSub04)
          (by rw [ite_eq_left rfl]; exact hSt4) hm5 fun h => absurd rfl h
      · fsimp [wpU]; refine jnz_np hsraw0 ?_
        have hsrawCraw : sraw ≠ craw := fun h => by
          subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
        have hsrawNone0 : ext0 sraw = none := by
          unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
        obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
          (region sraw stkCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty _ ⋆ cb0.mem ⋆ F1)) m3)
        let st0 : LkRcDfsSt craw :=
          ⟨32#64, sraw, 0#64, e0p, 0#64, 0#32, 0#64, 0#32, H0,
            (ext0.insert craw crawCap).insert sraw stkCap, cb0, stkCap, [], bs0, e0, 0⟩
        refine wp_while_record_break (brkTs := DfsLoopTs) (lpTs := DfsLoopTs)
          (β := LkRcDfsSt craw) (α := LkRcDfsSt craw)
          LkRcDfsSt.proj (LkRcDfsBrkInvAlloc M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1)
          LkRcDfsSt.proj LkRcDfsSt.meas
          (LkRcDfsLoopInvAlloc M H0 R0 ext0 crawCap e0 f) (LkRcDfsLoopMem rt F1) emp
          (fun B bst ml hbrk hml => by
            rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
            have h := dfs_after_loop_alloc_wp (B := B) (X := X) env hPinBase hFr0 hcraw0
              hcrawNone hcrawLe' hcrawLt hQ0 hbrk hml
            dsimp only [dfsAfterExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
              kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
              LkRcDfsSt.proj] at h
            exact h)
          (fun B L stL ml hB ih hinvL hml => by
            rw [sep_emp] at hml; dsimp only [Blocks.get, LkRcDfsSt.proj]
            apply FC.Head.head_wp_cmp_eq rfl rfl
            rcases hinvL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
            · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := DfsLoopTs)
                (α := LkRcDfsSt craw) LkRcDfsSt.proj
                (fun st' m' => st'.meas < stL.meas ∧
                  LkRcDfsLoopInvAlloc M H0 R0 ext0 crawCap e0 f st' ∧
                  LkRcDfsLoopMem rt F1 st' m')
                (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                fun Jc hJc => ?_)
              apply FC.Head.head_wp_cmp_eq rfl rfl
              rcases (hinvL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
              · refine jnz_t (beq_iff_eq.mpr hhr0) ?_
                obtain ⟨_, hfrs, hhr0Ok, _⟩ :=
                  hinvL.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
                obtain ⟨hcur0, hoffEq⟩ := hhr0Ok hhr0
                have hcurH := liveExprIn_mono hinvL.1.1.1 hcur0
                have hoffLe : stL.off.toNat ≤ stL.frames.length :=
                  hoffEq ▸ dfsFramesOk_off_le hfrs
                have hoff32 : (stL.off.setWidth 32).toNat = stL.off.toNat :=
                  bv64_sw32_d (by have := hinvL.1.2.2.2.2.2.2.2.2.1
                                  have := hinvL.1.2.2.2.2.2.2.2.2.2.1
                                  have := hinvL.1.2.2.2.2.2.2.2.2.2.2.2.1; omega)
                have hml_w : (LkTwoZoneExtInv rt stL.H LkPersistMap.empty stL.ext ⋆
                    (stL.cb.mem ⋆ bytes stL.stk
                      (bytes64 (dfsFramesWords stL.frames.reverse) ++ stL.tail) ⋆ F1)) ml := by
                  unfold LkRcDfsLoopMem at hml; fperm hml
                refine wp_fwd_join_ab fun Jd hJd => ?_
                have hJd' : DfsDescContAllocOk M H0 R0 ext0 crawCap e0 f rt F1 stL Jd :=
                  fun st' m' hmt hi' hm' hoff' => hJd _ m' (by
                    dsimp only [wp, vals, Arg.val]; rw [← hoff']
                    exact hJc st' m' ⟨hmt, hi', hm'⟩)
                refine wp_join_state0 (α := Unit) (fun _ m' => m' = ml ∧
                    (stL.topE.structHasFVar = true ∨ stL.topE.structHasExprMVar = true))
                  (fun _J _ m' ⟨hmEq', hhasVar⟩ => ?_)
                  (fun JNoSc hJNoSc => abs_has_var_wp_ab hHasFVar hHasEMVar hinvL.1.2.1 hcurH
                    hml_w (fun hfvF hmvF => dfs_inc_res_alloc_wp env hinvL hoom0 hhr0
                      (by dsimp only [f]
                          rw [abstractPure_shortCircuit stL.topE stL.topOff ss
                            (Or.inl ⟨hfvF, hmvF⟩)]
                          exact hcurH) hml_w hJd')
                    (fun hv => hJNoSc () ml ⟨rfl, hv⟩))
                subst m'
                refine wp_join_state1 (t := i64) (α := BitVec 64) id
                  (fun hit m1 => ml = m1 ∧
                    (hit = 0#64 ∨ (hit ≠ 0#64 ∧ LiveExprIn stL.H hit (f stL.topOff stL.topE))))
                  ?_ ?_
                · rintro _ hit _ ⟨rfl, hhit⟩
                  refine wp_fwd_join_ab fun Jd2 hJd2 => ?_; fsimp [wpU]
                  by_cases hhit0 : hit = 0#64
                  · refine ⟨fun h => absurd hhit0 h, fun _ => ?_⟩
                    apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                    refine tz_expr_tag_ok hinvL.1.2.1 hcurH hml_w
                      (wp_fwd_join_ab fun Jd3 hJd3 => ?_)
                    have hJd3' : DfsDescContAllocOk M H0 R0 ext0 crawCap e0 f rt F1 stL Jd3 :=
                      fun st' m' hmt hi' hm' ho =>
                        hJd3 _ m' (hJd2 _ m' (hJd' st' m' hmt hi' hm' ho))
                    refine wp_join_state0 (α := LkName)
                      (fun nm m3 => m3 = ml ∧ ((stL.topE = .fvar nm ∧ lkExprTag stL.topE = 1#32) ∨
                        (stL.topE = .mvar nm ∧ lkExprTag stL.topE = 2#32)))
                      (fun _J curNm m3 ⟨hmEq3, hleaf⟩ => hmEq3 ▸
                        dfs_abs_leaf_alloc_wp (Q := Q) (X := X) (Jd3 := Jd3) env hNameEq hsubNe
                          hnLen harr hsubR hnLePs hinvL hoom0 hhr0 hleaf hml hJd3')
                      fun JLeaf hJLeaf => ?_
                    by_cases ht1 : lkExprTag stL.topE = 1#32
                    · cases he : stL.topE <;> simp only [he, lkExprTag] at ht1
                      all_goals try (exact absurd ht1 (by decide))
                      dsimp only [lkExprTag]
                      apply FC.Head.head_wp_cmp_eq rfl rfl
                      exact jnz_t rfl (hJLeaf _ ml ⟨rfl, Or.inl ⟨he, by rw [he]; rfl⟩⟩)
                    · by_cases ht2 : lkExprTag stL.topE = 2#32
                      · cases he : stL.topE <;> simp only [he, lkExprTag] at ht2
                        all_goals try (exact absurd ht2 (by decide))
                        dsimp only [lkExprTag]
                        apply FC.Head.head_wp_cmp_eq rfl rfl
                        refine jnz_f (by decide) ?_
                        apply FC.Head.head_wp_cmp_eq rfl rfl
                        exact jnz_t rfl (hJLeaf _ ml ⟨rfl, Or.inr ⟨he, by rw [he]; rfl⟩⟩)
                      · have hcomp : match stL.topE with
                            | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ | .letE _ _ _ _ _
                            | .mdata _ _ | .proj _ _ _ => True | _ => False := by
                          cases he : stL.topE <;> rw [he] at hhasVar ht1 ht2
                          · simp [LkExpr.structHasFVar, LkExpr.structHasExprMVar] at hhasVar
                          · exact absurd rfl ht1
                          · exact absurd rfl ht2
                          · simp [LkExpr.structHasFVar, LkExpr.structHasExprMVar] at hhasVar
                          · simp [LkExpr.structHasFVar, LkExpr.structHasExprMVar] at hhasVar
                          · trivial
                          · trivial
                          · trivial
                          · trivial
                          · simp [LkExpr.structHasFVar, LkExpr.structHasExprMVar] at hhasVar
                          · trivial
                          · trivial
                        apply FC.Head.head_wp_cmp_eq rfl rfl
                        refine jnz_f (beq_eq_false_iff_ne.mpr ht1) ?_
                        apply FC.Head.head_wp_cmp_eq rfl rfl
                        refine jnz_f (beq_eq_false_iff_ne.mpr ht2) ?_
                        have h := dfs_push_alloc_wp (Q := Q) (X := X) (B := B) (L := L)
                          (Jc := Jc) (Jd3 := Jd3) env hinvL hoom0 hhr0 hcomp hml
                          (fun st' m' hmt hi' hm' => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                          hJd3'
                        dsimp only [dfsPushExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD,
                          kJnzED, kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                          LkRcDfsSt.proj] at h
                        exact h
                  · exact ⟨fun _ => dfs_inc_res_alloc_wp env hinvL hoom0 hhr0
                      (by rcases hhit with h0 | ⟨_, hr⟩; exact absurd h0 hhit0; exact hr)
                      hml_w fun st' m' hmt hi' hm' ho => hJd2 _ m' (hJd' st' m' hmt hi' hm' ho),
                      fun h => absurd h hhit0⟩
                · intro Jh hJh; apply wp_call_of_spec; apply hUnsh; dsimp only [vals, Arg.val]
                  refine tz_expr_unsh_ok hinvL.1.2.1 hcurH hml_w fun b hb => ?_; fsimp [wpU]
                  rcases hb with rfl | rfl
                  · refine jnz_p rfl ?_; apply wp_call_of_spec; apply hRepLk
                    dsimp only [vals, Arg.val]
                    refine lkRepCacheBuf_rc_lookup hinvL.1.2.1.1 hinvL.1.2.2.2.2.2.2.1 hcurH
                      (by unfold LkRcDfsLoopMem at hml; fperm hml) fun r hr => ?_
                    rw [hoff32, hoffEq] at hr; exact hJh r ml ⟨rfl, hr⟩
                  · exact jnz_np (by decide) (hJh 0#64 ml ⟨rfl, Or.inl rfl⟩)
              · refine jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide) ?_
                have h := dfs_ascent_alloc_wp (Q := Q) (X := X) (B := B) (L := L) (Jc := Jc)
                  (K := 0) env hPinBase hFr0
                  (by have := liveExprIn_maxSubMDataDepth_le hSt0.2.2.1 he0; omega)
                  (fun off u => by dsimp only [f]; rw [lkMDataDepth_abstract_eq_ab]; omega)
                  (fun off =>
                    let ⟨_, _, h1, h2, h3, h4, h5, h6⟩ := lkExpr_abstractPure_eq_ab ss hsubNe
                    ⟨h1 off, h2 off, h3 off, h4 off, h5 off, h6 off⟩)
                  hinvL hoom0 hhr1 hml
                  (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                  fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩
                dsimp only [dfsAscentExprD, shiftLoopRootD, kFD, kLetD, kCallD, kJnzTD, kJnzED,
                  kGrpB0D, kGrpED, lk_expr_shift_loose_bvars_core_body, Blocks.get,
                  LkRcDfsSt.proj] at h
                exact h
            · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                (hB stL ml ⟨⟨hinvL.1, fun h => absurd (hoom1.symm.trans h) (by decide)⟩, hinvL.2⟩
                  (by rw [sep_emp]; exact hml)))
          fun _ _ _ hL => hL st0 m3
            ⟨⟨hPin0,
              by have hRc0 : dfsTotalRc R0 cb0 [] 0#32 0#32 0#64 = R0 := by
                   funext q; unfold dfsTotalRc dfsStackRc; rw [hcb0Rc q]
                   rw [ite_eq_right (fun h => absurd h.2 (by decide))]; omega
                 exact hRc0.symm ▸ hSt0,
              hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExtD, st0, hcb0Es],
              by rcases hcb0Wf with ⟨a1, a2, a3, a4, a5, a6, _, a8⟩
                 exact ⟨a1, a2, a3, a4, a5, a6, fun h => absurd hcb0Es h, a8⟩,
              fun ent hE hk => absurd (hcb0K0 ent hE) hk, rfl,
              by dsimp only [st0]; decide, by dsimp only [st0]; decide,
              by dsimp only [st0]; decide,
              by change 1280 ≤ stkCap at hstkLe; dsimp [st0]; omega,
              by dsimp only [st0]; omega, hstkFit, by simp [st0, hbs0Len], Or.inl rfl,
              (fun _ h => by cases h),
              fun _ => ⟨Or.inl rfl, ⟨rfl, rfl⟩, fun _ => ⟨he0, rfl⟩,
                fun h => by cases h⟩⟩, lkDfsExprAlloc_refl H0⟩
            (by rw [sep_emp]; unfold LkRcDfsLoopMem; dsimp only [st0, List.reverse_nil,
              dfsFramesWords, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)

end

/-! ## 2. General `LkAlgExprBindCallees` (`Dom := fun _ => True`, ZERO `LkExprBindFastOk`!) -/

private theorem sfaSt_dfs_lift_ab {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng dyn cs R_pin ngPfx ngIdx
    H R A F Δ lps k m}
    (hm : SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m) :
    let R_loc : BitVec 64 → Nat :=
      fun p => rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p
    let Frest : Mem 64 → Prop :=
      (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
    LkExtFramed (allocMapUnion cs.bufLive A) Frest ∧
    LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m ∧
    (∀ r H' m', LkHeapPin H H' → LkDfsExprAlloc H H' →
      LkAlgRcState cfg.base.M H'
        (if r = 0#64 then (fun p => R_loc p + rcFull cfg.R_env R p)
         else rcAdd1 (fun p => R_loc p + rcFull cfg.R_env R p) r) →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m' →
      LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' ∧
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H'
        (if r = 0#64 then R else rcAdd1 R r) A F Δ lps k m') := by
  rcases hm with ⟨hFr, hdisj, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive, hcs, hfl, hcompat,
    hpref, hndV, hch, hlp, hrlp, hngPfx, hngIdx, hngLe, hfvFr, hvlFr, hstFr, hmem⟩
  dsimp only
  refine ⟨sfu_extFramed hFr hcs, ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩,
    by fperm hmem, fun r H' m' hPin hDfs hSt' hm' => ?_⟩
  have hle : H ⊆_heap H' := hPin.1
  have hRcEq : (if r = 0#64 then (fun p =>
        (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p)
      else rcAdd1 (fun p =>
        (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env R p) r) =
      (fun p => (rcUnit dyn.head p + rcUnit ngPfx p + sfTcCachesMapRc cs p + R_pin p) +
        rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
    by_cases hr : r = 0#64
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]; funext p; simp only [rcAdd1, rcFull]; omega
  rw [hRcEq] at hSt'
  have hleOn : LkHeapLeOn (sfAlgReach cfg H dyn.head R) H H' := hle.to_on.anti fun _ _ => trivial
  have hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin cs :=
    sfUnifiedCachesWf_mono_on hndH
      (fun p hp => hRlive p (by unfold rcSupp at hp ⊢; dsimp only at hp ⊢; omega))
      (hle.to_on.anti fun _ _ => trivial) hcs
  have hch' : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' dyn.head Δ.entries :=
    liveVLCtxChainWfCastB_mono_on (hle.to_on.anti fun _ _ => trivial)
      (heapClosed_true H) trivial hch
  have hlp' : LiveLpsIn H' dyn.lpP lps := liveLpsIn_mono hle hlp
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun h => heapReach_of_heapLeOn
      (liveFootprint_reach hndH fun p hp => hRlive p (by
        unfold rcSupp at hp ⊢; dsimp only [rcFull] at hp ⊢; omega))
      (hle.to_on.anti fun _ _ => trivial) (fun _ h0 => TwoZoneReach.root h0) _ h
  have hngPfx' : LiveNameIn H' ngPfx ng.pfx := liveNameIn_mono hle hngPfx
  have hfvFr' : LkHeapFVarsFreshForGen ng H' :=
    lkHeapFVarsFreshForGen_of_dfsAlloc hSt'.1 hndH hle hDfs hfvFr
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by unfold rcSupp at hp ⊢; dsimp only [rcFull] at hp ⊢; omega))
      (hle.to_on.anti fun _ _ => trivial) hx) (by fperm hm')
  exact ⟨hleOn, hFr, hdisj, hSt'.1, hSt'.2.1, hSt'.2.2.1, hSt'.2.2.2.1, hSt'.2.2.2.2.1,
    hSt'.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2, hcs', hfl, hcompat, hpref, hndV,
    hch', hlp', hrlp', hngPfx', hngIdx, hngLe, hfvFr', hvlFr, hstFr, by fperm hmEnv⟩

public section

/-- **GENERAL (`Dom := fun _ => True`, ZERO `LkExprBindFastOk`!) Real-C0 `LkAlgExprBindCallees`:**
Discharges ALL THREE Core expression transformers (`lk_expr_abstract`, `lk_expr_has_loose_bvar`,
`lk_expr_lower_loose_bvars`) on `SfAlgLctxStateAt` directly from our general real-C0 WPs,
preserving `LkHeapFVarsFreshForGen ng H'` via `LkDfsExprAlloc`! -/
theorem lkAlgExprBindCallees_gen {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    LkAlgExprBindCallees cfg Ψ (fun _ => True)
      lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec lkExprLowerLooseBVarsRcSpec where
  absMono := fun _ _ _ _ _ _ h hi => lkExprAbstractRcSpec_mono _ _ _ _ _ _ h hi
  hasMono := fun _ _ _ _ _ _ h hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h hi
  lowMono := fun _ _ _ _ _ _ h hi => lkExprLowerLooseBVarsRcSpec_mono _ _ _ _ _ _ h hi
  dom_abs := fun _ _ _ _ => trivial
  dom_low := fun _ _ => trivial
  dom_lam := fun _ _ _ _ _ _ => trivial
  dom_forallE := fun _ _ _ _ _ _ => trivial
  dom_letE := fun _ _ _ _ _ _ _ _ => trivial
  abs_ok := by
    intro fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m e n fvars eE fvPtrs fvEs Q X
      hm he _ harr hrel _ hn hQ
    obtain ⟨hExtFr, hSt, hmTZ, hRepack⟩ := sfaSt_dfs_lift_ab hm
    refine ⟨cfg.base.M, H, _, allocMapUnion cs.bufLive A, eE, fvEs, fvPtrs, _, hExtFr, hSt, he,
      fun m' hmF => by
        obtain ⟨m1, m2, rfl, hd, h1, h2⟩ := sep_iff.mp (by fperm hmF : (F ⋆ _) m')
        obtain ⟨Rf, hArr⟩ := harr m1 h1
        exact ⟨Rf ⋆ Eq m2, by have h0 := sep_iff.mpr ⟨m1, m2, rfl, hd, hArr, rfl⟩; fperm h0⟩,
      lkExprListLiveBvr_of_listRel_ab hrel, hn, hmTZ, fun r H' m' hPin hDfs hSt' hm' hr => ?_⟩
    obtain ⟨hleOn, hm'St⟩ := hRepack r H' m' hPin hDfs hSt' hm'
    exact hQ r H' m' hleOn hm'St hr
  hasBVar_ok := by
    intro fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m e idx eE Q X hm he _ hQ
    obtain ⟨_, hSt, hmTZ, hRepack⟩ := sfaSt_dfs_lift_ab hm
    refine ⟨H, allocMapUnion cs.bufLive A, eE, _, hSt.1, he, hmTZ, fun r m' hm' hr => ?_⟩
    have ⟨_, hm'St⟩ := hRepack 0#64 H m' (lkHeapPin_refl H) (lkDfsExprAlloc_refl H)
      (by rw [ite_eq_left rfl]; exact hSt) hm'
    rw [ite_eq_left rfl] at hm'St
    refine hQ r H m' (LkHeapLeOn.refl _ H) hm'St ?_ fun hne2 => ?_
    · rcases hr with rfl | rfl
      · cases eE.hasLooseBVar idx.toNat <;> simp
      · exact Or.inr (Or.inr rfl)
    · rcases hr with rfl | rfl
      · cases hb : eE.hasLooseBVar idx.toNat <;> simp
      · exact absurd rfl hne2
  low_ok := by
    intro fvSt ng dyn cs R_pin ngPfx ngIdx H R A F Δ lps k m e s d eE Q X hm he _ _ _ hQ
    obtain ⟨hExtFr, hSt, hmTZ, hRepack⟩ := sfaSt_dfs_lift_ab hm
    refine ⟨cfg.base.M, H, _, allocMapUnion cs.bufLive A, eE, _, hExtFr, hSt, he, hmTZ,
      fun r H' m' hPin hDfs hSt' hm' hr => ?_⟩
    obtain ⟨hleOn, hm'St⟩ := hRepack r H' m' hPin hDfs hSt' hm'
    exact hQ r H' m' hleOn hm'St hr

end

/-! ## 3. Closed Zero-Shadowing `sfRemExtKillCompiledEnv Ψ` (All 7 General Binding/DFS Fns!) -/

private theorem mem_coreFullMod_to_sfRtCore_ab {f : Fn} (h : f ∈ lkCoreFullMod.fns) :
    f ∈ lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ h))))))))))))

private theorem mem_sfFull_of_rtLive_ab {f : Fn} (h : f ∈ lkSfRtLiveMod.fns) :
    f ∈ lkSfFullMod.fns := by
  dsimp only [lkSfFullMod, lkSfRtLiveMod] at h ⊢
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

private theorem func_wp_to_wpRoInd_ab {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem wpRoInd_env_lift_ab {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : ∀ nm a b x m0 P E, Γ1 nm a b x m0 P E → Γ2 nm a b x m0 P E)
    (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) : Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq ⟨⟨fun _ _ h0 => h0, fun _ _ h0 => h0⟩, fun _ _ h0 => h0⟩
    hle (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem envOfTable_impl_sound_ab {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sat_append_split_ab {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he),
   fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_ab {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl)
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hmem : ⟨nm, as, bs, S, false⟩ ∈ tbl) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

local macro "mem_spec_ab" tbl:ident : tactic =>
  `(tactic| (dsimp only [$tbl:ident]
             repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))

private theorem lkUnivRtCoreSpecs_nodup_ab : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem sfLowerExtraSpecs_nodup_ab (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem sfAlgExprExtraSpecs_nodup_ab :
    (sfAlgExprExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgExprExtraSpecs.map SpecEntry.name =
      [ "lk_expr_mk_bvar", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
      , "lk_expr_mk_mdata", "lk_expr_mk_proj", "lk_level_mk_max_raw", "lk_level_mk_imax_raw"
      , "lk_level_get_level_offset", "lk_level_mk_max", "lk_level_mk_imax"
      , "lk_tc_mk_dont_care", "lk_tc_obj_vec_free", "lk_tc_mk_app_slice"
      , "lk_expr_update_app", "lk_expr_update_lam", "lk_expr_update_forall", "lk_expr_update_let"
      , "lk_expr_update_mdata", "lk_expr_update_proj"
      , "lk_rep_cache_destroy", "lk_rep_cache_grow", "lk_rep_cache_insert"
      , "lk_expr_shift_loose_bvars_core", "lk_expr_lift_loose_bvars"
      , "lk_expr_instantiate_from", "lk_expr_instantiate_core"
      , "lk_expr_instantiate", "lk_expr_instantiate_rev", "lk_expr_instantiate1"
      , "lk_expr_cheap_beta_reduce" ] := rfl
  rw [hEq]; decide

private theorem sfAlgLctxExtraSpecs_nodup_ab :
    (sfAlgLctxExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgLctxExtraSpecs.map SpecEntry.name =
      [ "lk_name_mk_num", "lk_expr_mk_fvar", "lk_expr_mk_lam", "lk_expr_mk_forall"
      , "lk_expr_mk_let", "lk_ngen_next", "lk_ldecl_mk_cdecl", "lk_ldecl_mk_ldecl"
      , "lk_lctx_mk_cdecl", "lk_lctx_mk_ldecl", "lk_lctx_mk_cdecl_fresh"
      , "lk_lctx_mk_ldecl_fresh", "lk_lctx_validate_fvars", "lk_expr_abstract"
      , "lk_expr_has_loose_bvar", "lk_expr_shift_loose_bvars_core"
      , "lk_expr_lower_loose_bvars", "lk_lctx_mk_binding", "lk_lctx_mk_pi"
      , "lk_lctx_mk_lambda" ] := rfl
  rw [hEq]; decide

public section

/-- All 7 real compiled general DFS/Binding C0 functions added on top of `sfFullCompiledTcEnv Ψ`
(replacing `LkExprBindFastOk` with general `Dom := fun _ => True` via pure `envOr`!). -/
@[expose] def sfRemExtKillGenBindExtraFns : List Fn :=
  [ lk_expr_has_loose_bvar, lk_expr_shift_loose_bvars_core, lk_expr_lower_loose_bvars
  , lk_expr_abstract, lk_lctx_mk_binding, lk_lctx_mk_pi, lk_lctx_mk_lambda ]

/-- Every function in `sfRemExtKillGenBindExtraFns` is literally a member of `lkSfFullMod.fns`! -/
theorem sfRemExtKillGenBindExtraFns_mem_lkSfFullMod :
    ∀ f ∈ sfRemExtKillGenBindExtraFns, f ∈ lkSfFullMod.fns := by
  intro f hf
  apply sfAlgLctxExtraFns_mem_fullMod
  dsimp only [sfRemExtKillGenBindExtraFns] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> mem_spec_ab sfAlgLctxExtraFns

/-- Exact zero-mock specification table for all 7 general binding/DFS C0 functions. -/
@[expose] def sfRemExtKillGenBindExtraSpecs : List SpecEntry :=
  [ ⟨"lk_expr_has_loose_bvar", [i64, i64, i64], [i32], lkExprHasLooseBVarRcSpec, false⟩
  , ⟨"lk_expr_shift_loose_bvars_core", [i64, i64, i64, i64, i32], [i64],
      lkExprShiftLooseBVarsCoreAllocSpec, false⟩
  , ⟨"lk_expr_lower_loose_bvars", [i64, i64, i64, i64], [i64], lkExprLowerLooseBVarsRcSpec, false⟩
  , ⟨"lk_expr_abstract", [i64, i64, i64, i64, i64], [i64], lkExprAbstractRcSpec, false⟩
  , ⟨"lk_lctx_mk_binding", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkBindingExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsRcSpec, false⟩
  , ⟨"lk_lctx_mk_pi", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkPiExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsRcSpec, false⟩
  , ⟨"lk_lctx_mk_lambda", [i64, i64, i64, i64, i64, i32], [i64],
      lkLctxMkLambdaExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsRcSpec, false⟩ ]

/-- Closed backing compiled module (`0` externs, `0` exits, `0` overlap with `102`-fn cyclic
`lkTcFullRecMod`) for `sfRemExtKillCompiledEnv Ψ`! -/
@[expose] def sfRemExtKillCompiledMod : LeanQbe.T.Module :=
  { fns := sfFullCompiledTcMod.fns ++ sfRemExtKillGenBindExtraFns
    externs := []
    exits := [] }

/-- **Unified Zero-Shadowing Wave-E5 Closed Compiled Environment (`sfRemExtKillCompiledEnv Ψ`):**
Extends `sfFullCompiledTcEnv Ψ` (`1,225` entries / `614` unique fns, all `25/25` merged C0
algebraic externs + `SF-D3` `66/66` + `SF-E1` + LIVE `LiveAccelWp`) strictly via **`envOr`**
(`0` mocks, `0` `Env.override` shadowing!) with all 7 general exact-RC DFS/binding C0 specs! -/
abbrev sfRemExtKillCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  envOr (sfFullCompiledTcEnv Ψ) (Env.ofTable sfRemExtKillGenBindExtraSpecs)

end

private theorem sfRemExtKillGenBindExtraSpecs_nodup :
    (sfRemExtKillGenBindExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfRemExtKillGenBindExtraSpecs.map SpecEntry.name =
      [ "lk_expr_has_loose_bvar", "lk_expr_shift_loose_bvars_core", "lk_expr_lower_loose_bvars"
      , "lk_expr_abstract", "lk_lctx_mk_binding", "lk_lctx_mk_pi", "lk_lctx_mk_lambda" ] := rfl
  rw [hEq]; decide

private theorem sfRemExtKillGenBindExtraFns_disjoint_fullRec_bool :
    (sfRemExtKillGenBindExtraFns.all fun f =>
      !(lkTcFullRecMod.fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfRemExtKillGenBindExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfRemExtKillCompiledEnv Ψ) Ψ
      sfRemExtKillGenBindExtraFns sfRemExtKillGenBindExtraSpecs := by
  let Γ := sfRemExtKillCompiledEnv Ψ
  have hLFull : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfFullCompiledTcEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (h xs m Q X hs)
  have hLExpr : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAlgExprCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLFull (fun xs m Q X hs => Or.inr (Or.inl (Or.inl (Or.inr (h xs m Q X hs)))))
  have hLLctx : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAlgLctxCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLFull (fun xs m Q X hs => Or.inr (Or.inl (Or.inr (h xs m Q X hs))))
  have hLUni : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLExpr (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLUni (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLExLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExExpr : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgExprExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLExpr (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExLctx : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfAlgLctxExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h => hLLctx (fun xs m Q X hs => Or.inr (h xs m Q X hs))
  have hLExG : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (Env.ofTable sfRemExtKillGenBindExtraSpecs).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_ab
  obtain ⟨hsatFull, _⟩ := sat_append_split_ab hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_ab hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_ab hF0
  obtain ⟨hF2, _⟩ := sat_append_split_ab hF1
  obtain ⟨hsatCore, hsatHM⟩ := sat_append_split_ab hF2
  obtain ⟨hC0, hsatStrUpd⟩ := sat_append_split_ab hsatCore
  obtain ⟨hC1, hsatExpr⟩ := sat_append_split_ab hC0
  obtain ⟨hC2, _⟩ := sat_append_split_ab hC1
  obtain ⟨hsatMH, hsatObj⟩ := sat_append_split_ab hC2
  have hSatExLow : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_ab Ψ)
  have hSatExExpr : (Env.ofTable sfAlgExprExtraSpecs).Sat sfAlgExprExtraSpecs :=
    Env.Sat.ofTable_self sfAlgExprExtraSpecs_nodup_ab
  have hSatExLctx : (Env.ofTable sfAlgLctxExtraSpecs).Sat sfAlgLctxExtraSpecs :=
    Env.Sat.ofTable_self sfAlgLctxExtraSpecs_nodup_ab
  have hSatExG : (Env.ofTable sfRemExtKillGenBindExtraSpecs).Sat sfRemExtKillGenBindExtraSpecs :=
    Env.Sat.ofTable_self sfRemExtKillGenBindExtraSpecs_nodup
  -- Runtime & Core callees
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec :=
    hLCore (has_of_sat_mem_ab hsatMH (by mem_spec_ab multiHeapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec :=
    hLCore (has_of_sat_mem_ab hsatMH (by mem_spec_ab multiHeapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec :=
    hLCore (has_of_sat_mem_ab hsatMH (by mem_spec_ab multiHeapSpecs))
  have hPsetInit : Γ.Has "lk_pset_init" lkPsetInitSpec :=
    hLCore (has_of_sat_mem_ab hsatHM (by mem_spec_ab lkCoreHashMapSpecs))
  have hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec :=
    hLCore (has_of_sat_mem_ab hsatHM (by mem_spec_ab lkCoreHashMapSpecs))
  have hPsetIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec :=
    hLCore (has_of_sat_mem_ab hsatHM (by mem_spec_ab lkCoreHashMapSpecs))
  have hNameEq : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec :=
    hLCore (has_of_sat_mem_ab hsatStrUpd (by mem_spec_ab lkCoreStrUpdatersSpecs))
  have hIsSc : Γ.Has "lk_is_scalar" lkIsScalarSpec :=
    hLCore (has_of_sat_mem_ab hsatObj (by mem_spec_ab lkCoreLeanObjSpecs))
  have hBox : Γ.Has "lk_box" lkBoxSpec :=
    hLCore (has_of_sat_mem_ab hsatObj (by mem_spec_ab lkCoreLeanObjSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hLCore (has_of_sat_mem_ab hsatObj (by mem_spec_ab lkCoreLeanObjSpecs))
  have hInc : Γ.Has "lk_inc" lkIncSpec :=
    hLCore (has_of_sat_mem_ab hsatObj (by mem_spec_ab lkCoreLeanObjSpecs))
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hLCore (has_of_sat_mem_ab hsatObj (by mem_spec_ab lkCoreLeanObjSpecs))
  have hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec :=
    hLCore (has_of_sat_mem_ab hsatObj (by mem_spec_ab lkCoreLeanObjSpecs))
  have hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec :=
    hLCore (has_of_sat_mem_ab hsatExpr (by mem_spec_ab lkCoreExprReplaceSpecs))
  have hHFv : Γ.Has "lk_expr_has_fvar" lkExprHasFVarSpec :=
    hLCore (has_of_sat_mem_ab hsatExpr (by mem_spec_ab lkCoreExprReplaceSpecs))
  have hHEM : Γ.Has "lk_expr_has_expr_mvar" lkExprHasExprMVarSpec :=
    hLCore (has_of_sat_mem_ab hsatExpr (by mem_spec_ab lkCoreExprReplaceSpecs))
  have hBvr : Γ.Has "lk_expr_loose_bvar_range" lkExprLooseBVarRangeSpec :=
    hLCore (has_of_sat_mem_ab hsatExpr (by mem_spec_ab lkCoreExprReplaceSpecs))
  have hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec :=
    hLCore (has_of_sat_mem_ab hsatExpr (by mem_spec_ab lkCoreExprReplaceSpecs))
  have hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec :=
    hLCore (has_of_sat_mem_ab hsatExpr (by mem_spec_ab lkCoreExprReplaceSpecs))
  -- Exact-RC lower / AlgExpr / AlgLctx callees
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec :=
    hLExLow (has_of_sat_mem_ab hSatExLow (by mem_spec_ab sfLowerExtraSpecs))
  have hFind : Γ.Has "lk_lctx_find_decl" lkLctxFindDeclSpec :=
    hLExLow (has_of_sat_mem_ab hSatExLow (by mem_spec_ab sfLowerExtraSpecs))
  have hMkBVar : Γ.Has "lk_expr_mk_bvar" lkExprMkBVarExtSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hMkLam : Γ.Has "lk_expr_mk_lam" (UnivAlgLctxWpBase.lkExprMkBinderExtSpec 6 29#32) :=
    hLExLctx (has_of_sat_mem_ab hSatExLctx (by mem_spec_ab sfAlgLctxExtraSpecs))
  have hMkFor : Γ.Has "lk_expr_mk_forall" (UnivAlgLctxWpBase.lkExprMkBinderExtSpec 7 31#32) :=
    hLExLctx (has_of_sat_mem_ab hSatExLctx (by mem_spec_ab sfAlgLctxExtraSpecs))
  have hMkLet : Γ.Has "lk_expr_mk_let" UnivAlgLctxWpBase.lkExprMkLetExtSpec :=
    hLExLctx (has_of_sat_mem_ab hSatExLctx (by mem_spec_ab sfAlgLctxExtraSpecs))
  have hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32) :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32) :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec :=
    hLExExpr (has_of_sat_mem_ab hSatExExpr (by mem_spec_ab sfAlgExprExtraSpecs))
  have hVal : Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec :=
    hLExLctx (has_of_sat_mem_ab hSatExLctx (by mem_spec_ab sfAlgLctxExtraSpecs))
  -- Self-table general DFS/Binding callees
  have hHasBVar : Γ.Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarRcSpec :=
    hLExG (has_of_sat_mem_ab hSatExG (by mem_spec_ab sfRemExtKillGenBindExtraSpecs))
  have hShift : Γ.Has "lk_expr_shift_loose_bvars_core" lkExprShiftLooseBVarsCoreAllocSpec :=
    hLExG (has_of_sat_mem_ab hSatExG (by mem_spec_ab sfRemExtKillGenBindExtraSpecs))
  have hLow : Γ.Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsRcSpec :=
    hLExG (has_of_sat_mem_ab hSatExG (by mem_spec_ab sfRemExtKillGenBindExtraSpecs))
  have hAbs : Γ.Has "lk_expr_abstract" lkExprAbstractRcSpec :=
    hLExG (has_of_sat_mem_ab hSatExG (by mem_spec_ab sfRemExtKillGenBindExtraSpecs))
  have hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec lkExprAbstractRcSpec
      lkExprHasLooseBVarRcSpec lkExprLowerLooseBVarsRcSpec) :=
    hLExG (has_of_sat_mem_ab hSatExG (by mem_spec_ab sfRemExtKillGenBindExtraSpecs))
  refine
    ⟨⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab (lk_expr_has_loose_bvar_rc_wp Γ
        hMalloc hRealloc hFree hTag hGet hBvr hUnsh hPsetInit hPsetIns hPsetDest xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab
        (lk_expr_shift_loose_bvars_core_alloc_wp Γ hMalloc hRealloc hFree hBox hTag hInc hDec hGet
          hMkBVar hBvr hUnsh hRepInit hRepLk hRepIns hRepDes hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd
          hUpdProj xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab
        (lk_expr_lower_loose_bvars_rc_wp Γ hShift xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab
        (lk_expr_abstract_rc_wp Γ hMalloc hRealloc hFree hBox hTag hInc hDec hGet hNameEq hHFv
          hHEM hBvr hMkBVar hUnsh hRepInit hRepLk hRepIns hRepDes hUpdApp hUpdLam hUpdFor
          hUpdLet hUpdMd hUpdProj xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab (lk_lctx_mk_binding_ext_wp Γ
        (absSpec := lkExprAbstractRcSpec) (hasBVarSpec := lkExprHasLooseBVarRcSpec)
        (lowSpec := lkExprLowerLooseBVarsRcSpec)
        (fun _ _ _ _ _ _ h1 hi => lkExprAbstractRcSpec_mono _ _ _ _ _ _ h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsRcSpec_mono _ _ _ _ _ _ h1 hi)
        hVal hAbs hIsSc hTag hGet hGetU8 hFind hHasBVar hLow hInc hDec hMkLet hMkLam hMkFor
        xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab (lk_lctx_mk_pi_ext_wp Γ
        (absSpec := lkExprAbstractRcSpec) (hasBVarSpec := lkExprHasLooseBVarRcSpec)
        (lowSpec := lkExprLowerLooseBVarsRcSpec)
        (fun _ _ _ _ _ _ h1 hi => lkExprAbstractRcSpec_mono _ _ _ _ _ _ h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsRcSpec_mono _ _ _ _ _ _ h1 hi)
        hBind xs m Q X h)⟩,
     ⟨rfl, rfl, rfl, fun xs m Q X h => func_wp_to_wpRoInd_ab (lk_lctx_mk_lambda_ext_wp Γ
        (absSpec := lkExprAbstractRcSpec) (hasBVarSpec := lkExprHasLooseBVarRcSpec)
        (lowSpec := lkExprLowerLooseBVarsRcSpec)
        (fun _ _ _ _ _ _ h1 hi => lkExprAbstractRcSpec_mono _ _ _ _ _ _ h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprHasLooseBVarRcSpec_mono _ _ _ _ _ _ h1 hi)
        (fun _ _ _ _ _ _ h1 hi => lkExprLowerLooseBVarsRcSpec_mono _ _ _ _ _ _ h1 hi)
        hBind xs m Q X h)⟩,
     trivial⟩

public section

/-- **Closed Zero-Mock Compiled Soundness (`sfRemExtKillCompiledEnv_sound`):**
EVERY call accepted by `sfRemExtKillCompiledEnv Ψ` is implemented by a real compiled function
`f ∈ sfRemExtKillCompiledMod.fns` whose `.body` satisfies `Func.wpRoInd ro
(sfRemExtKillCompiledEnv Ψ) Ψ` (`0` mocks, `0` `Env.override`, `0` externs, `0` exits!). -/
theorem sfRemExtKillCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfRemExtKillCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f ∈ sfRemExtKillCompiledMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfRemExtKillCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hFull | hGen
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ := sfFullCompiledTcEnv_sound ro Ψ hΨM nm as bs xs m Q X hFull
    exact ⟨f, List.mem_append_left _ hf, hfn, has, hrs,
      wpRoInd_env_lift_ab (fun _ _ _ _ _ _ _ hg => Or.inl hg) hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_ab (sfRemExtKillGenBindExtraSpecs_tableImplRoInd ro Ψ)
        nm as bs xs m Q X hGen
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs, hwp⟩

/-- Every function in `sfRemExtKillCompiledMod.fns` is disjoint from all `102` cyclic
`lkTcFullRecMod.fns`! -/
theorem sfRemExtKillCompiledEnv_disjoint_fullRec :
    ∀ fn ∈ sfRemExtKillCompiledMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name := by
  intro fn hfn
  rcases List.mem_append.mp hfn with h1 | h2
  · exact sfFullCompiledTcEnv_disjoint_fullRec fn h1
  · intro hmem
    have hall := List.all_eq_true.mp sfRemExtKillGenBindExtraFns_disjoint_fullRec_bool fn h2
    obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
    have hany : (lkTcFullRecMod.fns.any fun g => g.name == fn.name) = true :=
      List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgnm⟩
    rw [hany] at hall; cases hall

/-- Direct `.Has` access to all 7 general exact-RC DFS/binding specs inside
`sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!). -/
theorem sfRemExtKillCompiledEnv_genBind (Ψ : CodeSpecEnv) :
    (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_has_loose_bvar" lkExprHasLooseBVarRcSpec ∧
    (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_shift_loose_bvars_core"
      lkExprShiftLooseBVarsCoreAllocSpec ∧
    (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_lower_loose_bvars" lkExprLowerLooseBVarsRcSpec ∧
    (sfRemExtKillCompiledEnv Ψ).Has "lk_expr_abstract" lkExprAbstractRcSpec ∧
    (sfRemExtKillCompiledEnv Ψ).Has "lk_lctx_mk_binding"
      (lkLctxMkBindingExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsRcSpec) ∧
    (sfRemExtKillCompiledEnv Ψ).Has "lk_lctx_mk_pi"
      (lkLctxMkPiExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsRcSpec) ∧
    (sfRemExtKillCompiledEnv Ψ).Has "lk_lctx_mk_lambda"
      (lkLctxMkLambdaExtSpec lkExprAbstractRcSpec lkExprHasLooseBVarRcSpec
        lkExprLowerLooseBVarsRcSpec) := by
  have hSat := Env.Sat.ofTable_self sfRemExtKillGenBindExtraSpecs_nodup
  have hL : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ sfRemExtKillGenBindExtraSpecs →
      (sfRemExtKillCompiledEnv Ψ).Has nm S :=
    fun hmem xs m Q X hs => Or.inr (has_of_sat_mem_ab hSat hmem xs m Q X hs)
  exact ⟨hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs),
    hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs),
    hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs),
    hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs),
    hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs),
    hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs),
    hL (by mem_spec_ab sfRemExtKillGenBindExtraSpecs)⟩

/-- **GENERAL `lk_lctx_mk_pi` (Lam, ZERO `LkExprBindFastOk` restriction!):**
Discharges arbitrary `.fvar`/loose-bvar binder domains & body directly inside zero-shadowing
`sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!) on `SfAssemblyLctxCoreH`! -/
theorem sfRemExtKill_mkPiLam_gen_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R A P hpPin sh} {Δ0 : VLCtx} {lps k m} {fd fs fc r1 : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {r1E : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkBinderInfo × VExpr)} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R
      ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, hpPin⟩
      ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩ lps k m)
    (hlb : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩
        lps k m →
      LiveLamBindersIn LiveExprIn H sh
        (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) dyn.head)
    (hnd : (bs.map Prod.fst).Nodup)
    (hr1 : LiveExprIn H r1 r1E)
    (hrel : ListRel (LiveExprIn H) fvPtrs (bs.map fun x => LkExpr.fvar x.1))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if res = 0#64 then R else rcAdd1 R res)
        ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, none⟩
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlam x.2.2.2.2)) ++ Δ0.entries⟩
        lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkMkPiLamPure r1E (bs.map fun x => LkExpr.fvar x.1)
          (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1)))) →
      Q (res, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  (sfRemExtKillCompiledEnv_genBind Ψ).2.2.2.2.2.1 _ _ _ _
    (sfa_mkPiLam_ok (lkAlgExprBindCallees_gen cfg Ψ) hm.1 hlb hnd hr1 trivial
      (fun _ _ => trivial) hrel hfvReach
      fun res H' m' hle hm' hres => hQ res H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

/-- **GENERAL `lk_lctx_mk_pi` (Let, ZERO `LkExprBindFastOk` restriction!):**
Discharges arbitrary `.fvar`/loose-bvar let-binder domains, values & body directly inside
zero-shadowing `sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!) on `SfAssemblyLctxCoreH`! -/
theorem sfRemExtKill_mkPiLet_gen_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R A P hpPin sh} {Δ0 : VLCtx} {lps k m} {fd fs fc r1 : BitVec 64} {fCapB : Nat}
    {fvPtrs : List (BitVec 64)} {r1E : LkExpr}
    {bs : List (LkName × LkName × LkExpr × LkExpr × VExpr × VExpr)} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R
      ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, hpPin⟩
      ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
        Δ0.entries⟩ lps k m)
    (hlb : ∀ dyn cs R_pin ngPfx ngIdx,
      SfAlgLctxStateAt cfg Ψ fvSt ng dyn cs R_pin ngPfx ngIdx H R A
        (UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P)
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
          Δ0.entries⟩ lps k m →
      LiveLetBindersIn LiveExprIn H sh
        (bs.reverse.map fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.1)) dyn.head)
    (hnd : (bs.map Prod.fst).Nodup)
    (hr1 : LiveExprIn H r1 r1E)
    (hrel : ListRel (LiveExprIn H) fvPtrs (bs.map fun x => LkExpr.fvar x.1))
    (hfvReach : ∀ p ∈ fvPtrs, sfRcReach cfg H R p)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if res = 0#64 then R else rcAdd1 R res)
        ⟨⟨A, UnivTcInferCoreWpDefs.u64VecMem fd fs fc fCapB fvPtrs ⋆ P⟩, none⟩
        ⟨vLCtxOfBinders (bs.map fun x => (x.1, VLocalDecl.vlet x.2.2.2.2.1 x.2.2.2.2.2)) ++
          Δ0.entries⟩ lps k m' →
      (res ≠ 0#64 → LiveExprIn H' res
        (lkMkPiLetPure r1E (bs.map fun x => LkExpr.fvar x.1)
          (bs.map fun x => (x.2.1, x.2.2.1, x.2.2.2.1))
          (r1E.abstractPure 0 (bs.map fun x => LkExpr.fvar x.1)))) →
      Q (res, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_lctx_mk_pi" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, fs, fd, r1, 1#32, ()) m Q (fun _ _ _ _ => False) :=
  (sfRemExtKillCompiledEnv_genBind Ψ).2.2.2.2.2.1 _ _ _ _
    (sfa_mkPiLet_ok (lkAlgExprBindCallees_gen cfg Ψ) hm.1 hlb hnd hr1 trivial
      (fun _ _ => ⟨trivial, trivial⟩) hrel hfvReach
      fun res H' m' hle hm' hres => hQ res H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

/-- **GENERAL `lk_lctx_mk_lambda` (ZERO `LkExprBindFastOk` restriction!):**
Discharges arbitrary `.fvar`-containing binder domains & body directly inside zero-shadowing
`sfRemExtKillCompiledEnv Ψ` (`0` `Γrem`!) on `SfAssemblyLctxCoreH`, returning `TrExprS` (and
full `denVOfHC` on `.proj`-free heaps) for `VExpr.lams doms r'`! -/
theorem sfRemExtKill_lctxMkLambda_gen_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt ng H R} {Fr : SfAssemblyFrame}
    {Δ Δn : VLCtx} {lps k m} {num fvars r : BitVec 64}
    {ptrs : List (BitVec 64)} {fids : List LkName} {doms : List VExpr}
    {rE : LkExpr} {r' : VExpr} {Q : Post [i64]}
    (hm : SfAssemblyLctxCoreH cfg Ψ fvSt ng H R Fr Δn lps k m)
    (harr : ∀ m', Fr.tcFr.mem m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64) (hnum : num.toNat = ptrs.length)
    (hfit : ptrs.length * 8 < 2 ^ 64) (hlen : ptrs.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega))))
    (hfvReach : ∀ p ∈ ptrs, sfRcReach cfg H R p) (hpush : VLCtxPushFVars Δ fids doms Δn)
    (hr : LiveExprIn H r rE) (hlc : UnivTcFullCicBase.lkExprLC rE)
    (htr : TrExprS env lkenv lps Δn rE r')
    (hQ : ∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfAssemblyLctxCoreH cfg Ψ fvSt ng H' (if lam = 0#64 then R else rcAdd1 R lam)
        ⟨Fr.tcFr, none⟩ Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ UnivTcFullCicBase.lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') :
    sfRemExtKillCompiledEnv Ψ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  (sfRemExtKillCompiledEnv_genBind Ψ).2.2.2.2.2.2 _ _ _ _
    (sfa_lctxMkLambda_defEq_ok (lkAlgExprBindCallees_gen cfg Ψ) hm.1 harr hnum0 hnum hfit hlen
      hrel hfvReach hpush hr hlc trivial (fun _ _ _ _ => trivial) htr
      fun lam H' m' hle hm' hres => hQ lam H' m' hle ⟨hm', fun _ h => by cases h⟩ hres)

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkExprAbstractRcSpec
#assert_std3 lkExprAbstractRcSpec_mono
#assert_std3 lkExprAbstractRcSpec_xfree
#assert_std3 lk_expr_abstract_rc_wp
#assert_std3 lkAlgExprBindCallees_gen
#assert_std3 sfRemExtKillGenBindExtraFns
#assert_std3 sfRemExtKillGenBindExtraFns_mem_lkSfFullMod
#assert_std3 sfRemExtKillGenBindExtraSpecs
#assert_std3 sfRemExtKillCompiledEnv
#assert_std3 sfRemExtKillCompiledMod
#assert_std3 sfRemExtKillCompiledEnv_sound
#assert_std3 sfRemExtKillCompiledEnv_disjoint_fullRec
#assert_std3 sfRemExtKillCompiledEnv_genBind
#assert_std3 sfRemExtKill_mkPiLam_gen_ok
#assert_std3 sfRemExtKill_mkPiLet_gen_ok
#assert_std3 sfRemExtKill_lctxMkLambda_gen_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcRemExtKillAbstract
