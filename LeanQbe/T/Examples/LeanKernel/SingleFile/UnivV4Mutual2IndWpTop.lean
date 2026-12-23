/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpPos
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Stage-4 V4 Mutual/Big Inductive Top-Level Compiled FrameCalc WPs & `MR 156` Bridge

Arch-free (`0` ISA imports), `<= std3`, total-memory-safety (`XPost := False`, `0` leaks)
compiled FrameCalc WPs for the Stage-4 cleanup, core pipeline, and top-level dispatch functions of
`SimpleInductV4Core.lean` & `SimpleInductV4.lean` (`MR 155`):

1. **`lk_v4_ind_destroy_wp`** & **`lk_v4_ind_destroy_atomic_rollback_zero_leak`**:
   - Compiled `Func.wp` (`XPost := False`) for `lk_v4_ind_destroy(st, do_rollback)`: reverse LIFO
     `lk_env_erase` rollback of `st->added[0..n_added-1]` when `do_rollback ≠ 0#32`, followed by
     `lk_v2_ind_dec_arr` on `minors`, reverse per-type loop (`t = ntypes - 1 .. 0`) releasing
     `&st->indices[t * 16]` and optional `m_C[t]`, `m_major[t]`, `rec_name[t]`, `ind_const[t]`,
     `lk_v2_ind_dec_arr` on `params`, optional `elim_level` / `result_level` / `levels`,
     `lk_lctx_destroy`, `lk_ngen_destroy`, and `c0_mheap_free(&rt->mh, st)`.
   - Genuinely stateful ghost invariant `Inv : Nat → List (BitVec 64) → Mem 64 → Prop` deriving
     `Inv 0 (if doRb ≠ 0#32 then added.reverse else []) m'` step-by-step across every resource
     release (`minors`, per-type `indices` + `4` optional handles, `params`, `3` level handles,
     `lctx`, `ngen`, and the `LkV4IndSt` heap allocation).
2. **`lk_v4_ind_run_core_wp`**, **`lk_sf_v4_add_big_inductive_budget_wp`**,
   **`lk_sf_v4_add_mut2_inductive_budget_wp`**, & **`lk_sf_v4_add_inductive_budget_wp`**:
   - Compiled `Func.wp` (`XPost := False`, `0` leaks) for `lk_v4_ind_run_core` (header/arity
     validation, `10744`-byte `LkV4IndSt` heap allocation, `1`-type/`2`-type field initialization,
     `max_rec_depth` clamp `[1, 512]` and `fuel` clamp `[1, 1073741823]`, `lctx`/`ngen` init with
     OOM cleanup, `6`-stage pipeline, commit clean-block update + `destroy(st, 0u)`, rollback
     `destroy(st, 1u)`).
   - Compiled `Func.wp` (`XPost := False`, `0` leaks) for `lk_sf_v4_add_big_inductive_budget`,
     `lk_sf_v4_add_mut2_inductive_budget`, and unified `lk_sf_v4_add_inductive_budget` (fast-path
     delegation to `lk_sf_v3n_add_inductive_budget`, fallback/big-inductive dispatch, and `2`-type
     mutual dispatch).
3. **`lk_sf_v4_add_inductive_budget_mr156_sound`**:
   - Honest conjunctive bridge combining:
     - `hsub : v2EnvSub Γc Γ`, `hWpTop : lkSfV4AddInductiveBudgetSpec Γc ...`,
       `hWpCore : lkV4IndRunCoreSpec Γc ...` (for `req_ntypes = 2#64`),
     - `hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc`,
       `hSpec : V4Mut2IndSpecOk (fun k => k ≤ 8) budSub env decl it0 it1 u0 u1 ...`,
       `hStd : RespectsStdHooks (.induct decl)`,
       `hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩`,
     yielding compiled `Func.wp` for both `lk_sf_v4_add_inductive_budget` and `lk_v4_ind_run_core`
     (`XPost := False`), clamped budget bounds (`[1, 512]` & `[1, 1073741823]`), and `MR 156`'s
     `InductWFB`, `WFStd3CastB`, `EnvModel boundedHierarchy8` (+ `DefEqSubtermOk`,
     `HasAllStdHooks`, `DefEqSemHasType`, `OneCtorProjSem`), `False`-consistency (`HasTypeCastB`
     and `HasTypeB`), and exact `I_0`, `I_1`, `I_0.rec`, `I_1.rec` constant installation.
4. **`lkSfV4IndMod_verified_gates_mem`**:
   - Certifies `lkSfV4IndMod` (`78` fns): well-formed, acyclic, duplicate-free, and contains all
     `8` compiled V4 functions verified across `UnivV4Mutual2IndWpPos` and `UnivV4Mutual2IndWpTop`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Spec Spec.Model Spec.ModelCastBase Spec.ModelCast Spec.Consistency Spec.TcEnvMetaCastCore
open SimpleInductV4Core SimpleInductV4 UnivTcFullCicBase UnivV4Mutual2IndSem UnivV4Mutual2IndWpPos
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open scoped LeanQbe.T.FC

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV4Mutual2IndWpTop must be arch-free, found ISA imports: {arch}"

private theorem wp_v4Lshr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .lshr i64, args := (a, b, ()) } k) m := by
  rw [wp_let_lshr_eq]; exact hk

private theorem wp_v4Ule64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a.ule b = true → wp Γ Q X e1 m)
    (h2 : a.ule b = false → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ule (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by simpa [CmpOp.evalBits] using h))
    (fun h => h2 (by simpa [CmpOp.evalBits] using h))

private theorem wp_v4AdRetErr {Γ : Env} {Q : Post [i32]} {X : XPost} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64} (h : v2AdRetErr out_err rc Q m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => .ret (Arg.var (t := i32) rc, ())) Blocks.nil)
      (fun Js => v2Cmp .ne (.var out_err) (.imm 0#64)
        (.store (Arg.var (t := i32) rc) (.var out_err) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  dsimp only [v2AdRetErr] at h
  refine wp_join_group (ts := []) (fun _ m' => Q (rc, ()) m') (fun _ _ _ hm => hm)
    fun _ hJ => wp_v2Ne64 (fun hne => by
        have hne' : out_err ≠ 0#64 := hne; rw [ite_eq_left hne'] at h
        exact wp_v2Wr32 h fun m1 hm1 => hJ () m1 hm1)
      (fun h0 => by
        have h0' : out_err = 0#64 := h0
        rw [ite_eq_right (Classical.not_not.mpr h0')] at h; exact hJ () m h)

private theorem wp_v4AdRetErrImm {Γ : Env} {Q : Post [i32]} {X : XPost} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64} (h : v2AdRetErr out_err rc Q m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => .ret (Arg.imm (t := i32) rc, ())) Blocks.nil)
      (fun Js => v2Cmp .ne (.var out_err) (.imm 0#64)
        (.store (Arg.imm (t := i32) rc) (.var out_err) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  dsimp only [v2AdRetErr] at h
  refine wp_join_group (ts := []) (fun _ m' => Q (rc, ()) m') (fun _ _ _ hm => hm)
    fun _ hJ => wp_v2Ne64 (fun hne => by
        have hne' : out_err ≠ 0#64 := hne; rw [ite_eq_left hne'] at h
        exact wp_v2Wr32 h fun m1 hm1 => hJ () m1 hm1)
      (fun h0 => by
        have h0' : out_err = 0#64 := h0
        rw [ite_eq_right (Classical.not_not.mpr h0')] at h; exact hJ () m h)

public section

/-! ## 1. Compiled `Func.wp` for `lk_v4_ind_destroy` & Stateful Atomic Rollback -/

/-- Conditional `lk_dec` of scalar struct field `*(st + off)`. -/
@[expose] def v4DecOptField (Γc : Env) (st rt off : BitVec 64) (Q : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  v2Rd64 (st + off) (fun v m1 =>
    if v ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, v, ()) (fun _ => Q) m1
    else Q m1) m

/-- Reverse LIFO rollback loop in `lk_v4_ind_destroy`: erases `st->added[k]` (offset `1552`)
for `k = n_added - 1` down to `0` via `lk_env_erase(rt, st->pool, st->env, st->added[k])`. -/
@[expose] def v4IndDestroyRbLoop (Γc : Env) (st rt : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, k, m => (0#64 : BitVec 64).ult k = false ∧ Q m
  | n + 1, k, m =>
      if (0#64 : BitVec 64).ult k = true then
        let k1 := k - 1#64
        v2Rd64 (st + 8#64) (fun pool =>
          v2Rd64 (st + 16#64) (fun env =>
            v2Rd64 (st + 1552#64 + k1 * 8#64) (fun nm =>
              v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, env, nm, ())
                (fun _ => v4IndDestroyRbLoop Γc st rt Q n k1)))) m
      else Q m

/-- Conditional `lk_dec` of array slot `*(st + baseOff + idx * 8)`. -/
@[expose] def v4DecOptArrSlot (Γc : Env) (st rt baseOff idx : BitVec 64) (Q : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  v2Rd64 (st + baseOff + idx * 8#64) (fun v m1 =>
    if v ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, v, ()) (fun _ => Q) m1
    else Q m1) m

/-- Reverse per-type resource-drain loop (`t = ntypes - 1 .. 0`) in `lk_v4_ind_destroy`:
releases `&st->indices[t * 16]` (`n_indices_init[t]` entries) and optional handles `m_C[t]`,
`m_major[t]`, `rec_name[t]`, `ind_const[t]`. -/
@[expose] def v4IndDestroyTypesLoop (Γc : Env) (st rt : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, t, m => (0#64 : BitVec 64).ult t = false ∧ Q m
  | n + 1, t, m =>
      if (0#64 : BitVec 64).ult t = true then
        let t1 := t - 1#64
        v2Rd64 (st + 264#64 + t1 * 8#64) (fun ni =>
          v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64]
            (rt, st + 656#64 + (t1 * 16#64) * 8#64, ni, ())
            (v4DecOptArrSlot Γc st rt 296#64 t1 <|
             v4DecOptArrSlot Γc st rt 280#64 t1 <|
             v4DecOptArrSlot Γc st rt 232#64 t1 <|
             v4DecOptArrSlot Γc st rt 216#64 t1 <|
             v4IndDestroyTypesLoop Γc st rt Q n t1)) m
      else Q m

/-- Post-rollback cleanup tail in `lk_v4_ind_destroy`: decrements `minors`, runs the reverse
per-type cleanup loop, decrements `params` and optional `elim_level`/`result_level`/`levels`,
destroys `lctx` & `ngen`, and frees `st` via `c0_mheap_free(&rt->mh, st)`. -/
@[expose] def v4IndDestroyAfterRb (Γc : Env) (st rt : BitVec 64) (Q : Post [])
    (m : Mem 64) : Prop :=
  v2Rd64 (st + 376#64) (fun nmin =>
    v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 912#64, nmin, ()) (fun m1 =>
      v2Rd64 (st + 56#64) (fun nt m2 =>
        ∃ nT, v4IndDestroyTypesLoop Γc st rt
          (v2Rd64 (st + 368#64) (fun npi =>
            v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 400#64, npi, ()) <|
            v4DecOptField Γc st rt 88#64 <|
            v4DecOptField Γc st rt 80#64 <|
            v4DecOptField Γc st rt 72#64 <|
            v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ()) <|
            v2Call0 Γc "lk_ngen_destroy" [i64, i64] (rt, st + 352#64, ()) <|
            v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Q ()))) nT nt m2) m1)) m

/-- Full CPS total-safety spec for `lk_v4_ind_destroy(st, do_rollback)` (`XPost := False`,
`0` leaks, reverse LIFO rollback when `do_rollback ≠ 0#32`). -/
@[expose] def lkV4IndDestroySpec (Γc : Env) : Spec [i64, i32] [] :=
  fun (st, doRb, ()) m Q _ =>
    v2Rd64 st (fun rt =>
      let afterRb := v4IndDestroyAfterRb Γc st rt Q
      if doRb ≠ 0#32 then
        v2Rd64 (st + 384#64) (fun na m0 => ∃ n, v4IndDestroyRbLoop Γc st rt afterRb n na m0)
      else afterRb) m

private theorem v4DecOptArrSlot_mono {Γc : Env} {st rt baseOff idx : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : v4DecOptArrSlot Γc st rt baseOff idx k1 m) (hi : ∀ m', k1 m' → k2 m') :
    v4DecOptArrSlot Γc st rt baseOff idx k2 m := by
  refine v2Rd64_mono h fun v m1 hv => ?_
  by_cases hne : v ≠ 0#64
  · rw [ite_eq_left hne] at hv ⊢; exact v2Call_mono hv fun _ m' hm' => hi m' hm'
  · rw [ite_eq_right hne] at hv ⊢; exact hi _ hv

private theorem v4DecOptField_mono {Γc : Env} {st rt off : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64} (h : v4DecOptField Γc st rt off k1 m) (hi : ∀ m', k1 m' → k2 m') :
    v4DecOptField Γc st rt off k2 m := by
  refine v2Rd64_mono h fun v m1 hv => ?_
  by_cases hne : v ≠ 0#64
  · rw [ite_eq_left hne] at hv ⊢; exact v2Call_mono hv fun _ m' hm' => hi m' hm'
  · rw [ite_eq_right hne] at hv ⊢; exact hi _ hv

private theorem v4DestroyRbLoop_mono {Γc : Env} {st rt : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {n : Nat} {k : BitVec 64} {m : Mem 64}
    (h : v4IndDestroyRbLoop Γc st rt k1 n k m) (hi : ∀ m', k1 m' → k2 m') :
    v4IndDestroyRbLoop Γc st rt k2 n k m := by
  induction n generalizing k m with
  | zero => exact ⟨h.1, hi m h.2⟩
  | succ n ih =>
    dsimp only [v4IndDestroyRbLoop] at h ⊢
    by_cases hlt : (0#64 : BitVec 64).ult k = true
    · rw [ite_eq_left hlt] at h ⊢
      exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Rd64_mono h2 fun _ _ h3 => v2Call_mono h3 fun _ _ h4 => ih h4
    · rw [ite_eq_right hlt] at h ⊢; exact hi m h

private theorem v4DestroyTypesLoop_mono {Γc : Env} {st rt : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {n : Nat} {t : BitVec 64} {m : Mem 64}
    (h : v4IndDestroyTypesLoop Γc st rt k1 n t m) (hi : ∀ m', k1 m' → k2 m') :
    v4IndDestroyTypesLoop Γc st rt k2 n t m := by
  induction n generalizing t m with
  | zero => exact ⟨h.1, hi m h.2⟩
  | succ n ih =>
    dsimp only [v4IndDestroyTypesLoop] at h ⊢
    by_cases hlt : (0#64 : BitVec 64).ult t = true
    · rw [ite_eq_left hlt] at h ⊢
      exact v2Rd64_mono h fun _ _ h1 => v2Call_mono h1 fun _ _ h2 =>
        v4DecOptArrSlot_mono h2 fun _ h3 => v4DecOptArrSlot_mono h3 fun _ h4 =>
          v4DecOptArrSlot_mono h4 fun _ h5 => v4DecOptArrSlot_mono h5 fun _ h6 => ih h6
    · rw [ite_eq_right hlt] at h ⊢; exact hi m h

/-- Postcondition monotonicity of `lkV4IndDestroySpec`. -/
theorem lkV4IndDestroySpec_mono (Γc : Env) : V4SpecMono (lkV4IndDestroySpec Γc) := by
  rintro ⟨st, doRb, ⟨⟩⟩ m Q Q' _ _ hQ h
  have hAfter : ∀ rt m', v4IndDestroyAfterRb Γc st rt Q m' →
      v4IndDestroyAfterRb Γc st rt Q' m' := fun rt m' ha =>
    v2Rd64_mono ha fun _ _ h1 => v2Call_mono h1 fun _ _ h2 =>
      v2Rd64_mono h2 fun _ _ ⟨nT, hT⟩ => ⟨nT, v4DestroyTypesLoop_mono hT fun _ h3 =>
        v2Rd64_mono h3 fun _ _ h4 => v2Call_mono h4 fun _ _ h5 =>
          v4DecOptField_mono h5 fun _ h6 => v4DecOptField_mono h6 fun _ h7 =>
            v4DecOptField_mono h7 fun _ h8 => v2Call_mono h8 fun _ _ h9 =>
              v2Call_mono h9 fun _ _ h10 => v2Call_mono h10 fun _ mF hF => hQ () mF hF⟩
  refine v2Rd64_mono h fun rt m0 h0 => ?_
  by_cases hrb : doRb ≠ 0#32
  · rw [ite_eq_left hrb] at h0 ⊢
    exact v2Rd64_mono h0 fun _ _ ⟨n, hn⟩ => ⟨n, v4DestroyRbLoop_mono hn (hAfter rt)⟩
  · rw [ite_eq_right hrb] at h0 ⊢; exact hAfter rt m0 h0

private theorem wp_v4DecOptField {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {st rt off : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hpre : v4DecOptField Γc st rt off k' m)
    (hcont : ∀ (J : Cont []) m1, k' m1 → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m1) :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js =>
      v2Add (.var st) (.imm off) fun p => .load i64 (.var p.1) fun v =>
        v2Cmp .ne (.var v) (.imm 0#64)
          (v2Add (.var st) (.imm off) fun p2 => .load i64 (.var p2.1) fun v2 =>
            .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var v2, ()) fun _ =>
              .jump Js.1 ())
          (.jump Js.1 ())) m := by
  rcases hpre with ⟨v, R, hm, hv⟩
  refine wp_join_group (ts := []) (fun _ m1 => k' m1) (fun J _ m1 hm1 => hcont J m1 hm1)
    fun _ hJ => wp_v2Add <| wp_load_cell64 hm <|
      wp_v2Ne64 (fun hne => by
          have hne' : v ≠ 0#64 := hne; rw [ite_eq_left hne'] at hv
          exact wp_v2Add <| wp_load_cell64 hm <| wp_v2Call hsub hv fun _ m1 hm1 => hJ () m1 hm1)
        (fun h0 => by
          have h0' : v = 0#64 := h0
          rw [ite_eq_right (Classical.not_not.mpr h0')] at hv; exact hJ () m hv)

private theorem wp_v4DecOptArrSlot {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {st rt baseOff idx : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hpre : v4DecOptArrSlot Γc st rt baseOff idx k' m)
    (hcont : ∀ (J : Cont []) m1, k' m1 → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m1) :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js =>
      v2Add (.var st) (.imm baseOff) fun p =>
        .let_ { sig := [i64, i64], code := .mul i64, args := (.var idx, .imm 8#64, ()) } fun o =>
          v2Add (.var p.1) (.var o.1) fun a => .load i64 (.var a.1) fun v =>
            v2Cmp .ne (.var v) (.imm 0#64)
              (v2Add (.var st) (.imm baseOff) fun p2 =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var idx, .imm 8#64, ()) } fun o2 =>
                  v2Add (.var p2.1) (.var o2.1) fun a2 => .load i64 (.var a2.1) fun v2 =>
                    .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var v2, ())
                      fun _ => .jump Js.1 ())
              (.jump Js.1 ())) m := by
  rcases hpre with ⟨v, R, hm, hv⟩
  refine wp_join_group (ts := []) (fun _ m1 => k' m1) (fun J _ m1 hm1 => hcont J m1 hm1)
    fun _ hJ => wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_load_cell64 hm <|
      wp_v2Ne64 (fun hne => by
          have hne' : v ≠ 0#64 := hne; rw [ite_eq_left hne'] at hv
          exact wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_load_cell64 hm <|
            wp_v2Call hsub hv fun _ m1 hm1 => hJ () m1 hm1)
        (fun h0 => by
          have h0' : v = 0#64 := h0
          rw [ite_eq_right (Classical.not_not.mpr h0')] at hv; exact hJ () m hv)

/-- Compiled FrameCalc WP for `lk_v4_ind_destroy(st, do_rollback)` under `hsub : v2EnvSub Γc Γ`
(`XPost := False`, `0` leaks, reverse LIFO rollback when `do_rollback ≠ 0#32`). -/
theorem lk_v4_ind_destroy_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkV4IndDestroySpec Γc xs m Q X → Func.wp Γ lk_v4_ind_destroy.body xs m Q X := by
  rintro ⟨st, doRb, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v4_ind_destroy; dsimp only [Fn.body]
  refine wp_v2Rd64 h fun rt hrt => ?_
  refine wp_join_group (ts := []) (fun _ m1 => v4IndDestroyAfterRb Γc st rt Q m1) ?_ ?_
  · rintro _ ⟨⟩ m1 hA
    refine wp_v2Add <| wp_v2Rd64_off hA fun nmin h1 => wp_v2Call0 hsub h1 fun m2 h2 =>
      wp_v2Rd64_off h2 fun nt ⟨nT, hT⟩ => ?_
    let tail : Mem 64 → Prop :=
      v2Rd64 (st + 368#64) (fun npi =>
        v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 400#64, npi, ()) <|
        v4DecOptField Γc st rt 88#64 <|
        v4DecOptField Γc st rt 80#64 <|
        v4DecOptField Γc st rt 72#64 <|
        v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ()) <|
        v2Call0 Γc "lk_ngen_destroy" [i64, i64] (rt, st + 352#64, ()) <|
        v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Q ()))
    refine wp_loop_group (ts := [i64])
      (fun k xs ml => v4IndDestroyTypesLoop Γc st rt tail k xs.1 ml)
      ?_ (fun _ hJ => hJ nT (nt, ()) m2 hT)
    intro _ k ⟨t, ⟨⟩⟩ ml ih hL
    have hStep :
        (∃ k', k' < k ∧ (0#64 : BitVec 64).ult t = true ∧
          v4IndDestroyTypesLoop Γc st rt tail (k' + 1) t ml) ∨
        ((0#64 : BitVec 64).ult t = false ∧ tail ml) := by
      cases k with
      | zero => exact Or.inr hL
      | succ k' =>
        by_cases hgt : (0#64 : BitVec 64).ult t = true
        · exact Or.inl ⟨k', Nat.lt_succ_self _, hgt, hL⟩
        · dsimp only [v4IndDestroyTypesLoop] at hL; rw [ite_eq_right hgt] at hL
          exact Or.inr ⟨Bool.eq_false_iff.mpr hgt, hL⟩
    refine wp_v2Ugt64 (fun hgt => ?_) (fun hle => ?_)
    · have hgt' : (0#64 : BitVec 64).ult t = true := hgt
      rcases hStep with ⟨k', hltK, _, hB⟩ | ⟨hbad, _⟩
      · dsimp only [v4IndDestroyTypesLoop] at hB; rw [ite_eq_left hgt'] at hB
        exact wp_v2Sub <| wp_v2Add <| wp_v2Mul <| wp_v2Mul <| wp_v2Add <|
          wp_v2Rd64_arr hB fun ni h3 => wp_v2Call0 hsub h3 fun _ h4 =>
            wp_v4DecOptArrSlot hsub h4 fun _ _ h5 =>
              wp_v4DecOptArrSlot hsub h5 fun _ _ h6 =>
                wp_v4DecOptArrSlot hsub h6 fun _ _ h7 =>
                  wp_v4DecOptArrSlot hsub h7 fun _ ml' h8 =>
                    ih k' (t - 1#64, ()) ml' hltK h8
      · rw [hgt'] at hbad; cases hbad
    · have hle' : (0#64 : BitVec 64).ult t = false := hle
      rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, ht⟩
      · rw [hbad] at hle'; cases hle'
      · dsimp only [tail] at ht
        exact wp_v2Add <| wp_v2Rd64_off ht fun npi h3 => wp_v2Call0 hsub h3 fun _ h4 =>
          wp_v4DecOptField hsub h4 fun _ _ h5 => wp_v4DecOptField hsub h5 fun _ _ h6 =>
            wp_v4DecOptField hsub h6 fun _ _ h7 => wp_v2Add <|
              wp_v2Call0 hsub h7 fun _ h8 => wp_v2Add <|
                wp_v2Call0 hsub h8 fun _ h9 => wp_v2Call0 hsub h9 fun _ h10 => h10
  · intro _ hAfter
    refine wp_v2Ne32 (fun hne => ?_) (fun h0 => ?_)
    · have hne' : doRb ≠ 0#32 := hne; rw [ite_eq_left hne'] at hrt
      refine wp_v2Rd64_off hrt fun na ⟨n, hn⟩ =>
        wp_loop_group (ts := [i64])
          (fun k xs ml =>
            v4IndDestroyRbLoop Γc st rt (v4IndDestroyAfterRb Γc st rt Q) k xs.1 ml)
          ?_ (fun _ hJ => hJ n (na, ()) m hn)
      intro _ k ⟨idx, ⟨⟩⟩ ml ih hL
      have hStep :
          (∃ k', k' < k ∧ (0#64 : BitVec 64).ult idx = true ∧
            v4IndDestroyRbLoop Γc st rt (v4IndDestroyAfterRb Γc st rt Q) (k' + 1) idx ml) ∨
          ((0#64 : BitVec 64).ult idx = false ∧ v4IndDestroyAfterRb Γc st rt Q ml) := by
        cases k with
        | zero => exact Or.inr hL
        | succ k' =>
          by_cases hgt : (0#64 : BitVec 64).ult idx = true
          · exact Or.inl ⟨k', Nat.lt_succ_self _, hgt, hL⟩
          · dsimp only [v4IndDestroyRbLoop] at hL; rw [ite_eq_right hgt] at hL
            exact Or.inr ⟨Bool.eq_false_iff.mpr hgt, hL⟩
      refine wp_v2Ugt64 (fun hgt => ?_) (fun hle => ?_)
      · have hgt' : (0#64 : BitVec 64).ult idx = true := hgt
        rcases hStep with ⟨k', hltK, _, hB⟩ | ⟨hbad, _⟩
        · dsimp only [v4IndDestroyRbLoop] at hB; rw [ite_eq_left hgt'] at hB
          exact wp_v2Sub <| wp_v2Rd64_off hB fun pool h1 => wp_v2Rd64_off h1 fun env h2 =>
            wp_v2Rd64_arr h2 fun nm h3 => wp_v2Call hsub h3 fun _ ml' h4 =>
              ih k' (idx - 1#64, ()) ml' hltK h4
        · rw [hgt'] at hbad; cases hbad
      · have hle' : (0#64 : BitVec 64).ult idx = false := hle
        rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, ha⟩
        · rw [hbad] at hle'; cases hle'
        · exact hAfter () ml ha
    · have h0' : doRb = 0#32 := h0
      rw [ite_eq_right (Classical.not_not.mpr h0')] at hrt; exact hAfter () m hrt

/-- Exact count of non-null handles in a list of optional C0 object pointers. -/
@[expose] def v4NonNullCount (xs : List (BitVec 64)) : Nat :=
  (xs.filter (fun p => decide (p ≠ 0#64))).length

/-- Total live handle count owned across a list of per-type records `(nIdxInit, optHandles)`
in `LkV4IndSt` (`indices[t * 16 .. t * 16 + nIdxInit - 1]` plus non-null `m_C`, `m_major`,
`rec_name`, `ind_const`). -/
@[expose] def v4TypesLive : List (Nat × List (BitVec 64)) → Nat
  | [] => 0
  | (ni, hs) :: rest => ni + v4NonNullCount hs + v4TypesLive rest

private theorem v4TypesLive_append (xs ys : List (Nat × List (BitVec 64))) :
    v4TypesLive (xs ++ ys) = v4TypesLive xs + v4TypesLive ys := by
  induction xs with
  | nil => simp [v4TypesLive]
  | cons x xs ih =>
    rcases x with ⟨ni, hs⟩
    simp only [List.cons_append, v4TypesLive, ih]; omega

private theorem v4TypesLive_take_succ {rs : List (Nat × List (BitVec 64))} {t : Nat}
    (ht : t < rs.length) :
    v4TypesLive (rs.take (t + 1)) =
      v4TypesLive (rs.take t) + (rs[t]).1 + v4NonNullCount (rs[t]).2 := by
  rw [List.take_succ_eq_append_getElem ht, v4TypesLive_append]
  rcases h : rs[t] with ⟨ni, hs⟩
  simp [v4TypesLive]; omega

private theorem v4NonNullCount_cons (p : BitVec 64) (ps : List (BitVec 64)) :
    v4NonNullCount (p :: ps) = (if p ≠ 0#64 then v4NonNullCount ps + 1 else v4NonNullCount ps) := by
  unfold v4NonNullCount
  rw [List.filter_cons]
  by_cases hne : p ≠ 0#64
  · rw [ite_eq_left hne, ite_eq_left (decide_eq_true hne), List.length_cons]
  · rw [ite_eq_right hne, ite_eq_right (by simp [hne])]

/-- Stateful atomic rollback + `leaked = 0` ownership-drain theorem for compiled
`lk_v4_ind_destroy`: parameterized by a stateful invariant
`Inv : Nat → List (BitVec 64) → Mem 64 → Prop` tracking live allocations `leaked` and erased-name
log `erased`. Starting from
`Inv (nMinors + v4TypesLive typeRecs + nParams + v4NonNullCount [elimLvl, resLvl, lvls] +`
`lctxLive + ngenLive + 1) [] m`,
stepping compiled `lk_v4_ind_destroy.body` via:
- `hErase`: `(leaked, erased) ↦ (leaked, erased ++ [nm])` for each rollback erasure,
- `hDecArr`: `(leaked + n, erased) ↦ (leaked, erased)` for `lk_v2_ind_dec_arr` on `minors`,
  each type's `indices[t * 16]`, and `params`,
- `hDec`: `(leaked + 1, erased) ↦ (leaked, erased)` for each non-null optional handle,
- `hLctx` / `hNgen` / `hFreeSt`: draining `lctxLive`, `ngenLive`, and the `1` `LkV4IndSt` heap
  allocation (`1 ↦ 0`),
genuinely derives `Inv 0 (if doRb ≠ 0#32 then added.reverse else []) m'` with `XPost := False`. -/
theorem lk_v4_ind_destroy_atomic_rollback_zero_leak {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {st rt pool env elimLvl resLvl lvls : BitVec 64} {doRb : BitVec 32}
    {added : List (BitVec 64)} {typeRecs : List (Nat × List (BitVec 64))}
    {nMinors nParams lctxLive ngenLive : Nat}
    {m : Mem 64} {Inv : Nat → List (BitVec 64) → Mem 64 → Prop}
    (hLenA : added.length < 2 ^ 64)
    (hLenT : typeRecs.length < 2 ^ 64)
    (hMinLt : nMinors < 2 ^ 64)
    (hParLt : nParams < 2 ^ 64)
    (hRecsShape : ∀ (t : Nat) (ht : t < typeRecs.length),
      (typeRecs[t]).1 < 2 ^ 64 ∧ (typeRecs[t]).2.length = 4)
    (hRt : ∀ leaked erased m', Inv leaked erased m' → ∃ F, (cell64 st rt ⋆ F) m')
    (hPool : ∀ leaked erased m', Inv leaked erased m' → ∃ F, (cell64 (st + 8#64) pool ⋆ F) m')
    (hEnv : ∀ leaked erased m', Inv leaked erased m' → ∃ F, (cell64 (st + 16#64) env ⋆ F) m')
    (hNt : ∀ leaked erased m', Inv leaked erased m' →
      ∃ F, (cell64 (st + 56#64) (BitVec.ofNat 64 typeRecs.length) ⋆ F) m')
    (hLvls : ∀ leaked erased m', Inv leaked erased m' →
      (∃ F, (cell64 (st + 88#64) elimLvl ⋆ F) m') ∧
      (∃ F, (cell64 (st + 80#64) resLvl ⋆ F) m') ∧
      (∃ F, (cell64 (st + 72#64) lvls ⋆ F) m'))
    (hNpar : ∀ leaked erased m', Inv leaked erased m' →
      ∃ F, (cell64 (st + 368#64) (BitVec.ofNat 64 nParams) ⋆ F) m')
    (hNmin : ∀ leaked erased m', Inv leaked erased m' →
      ∃ F, (cell64 (st + 376#64) (BitVec.ofNat 64 nMinors) ⋆ F) m')
    (hNa : ∀ leaked erased m', Inv leaked erased m' →
      ∃ F, (cell64 (st + 384#64) (BitVec.ofNat 64 added.length) ⋆ F) m')
    (hAdded : ∀ leaked erased m', Inv leaked erased m' →
      ∀ (j : Nat) (hj : j < added.length),
        ∃ F, (cell64 (st + 1552#64 + BitVec.ofNat 64 j * 8#64) added[j] ⋆ F) m')
    (hTypeCells : ∀ leaked erased m', Inv leaked erased m' →
      ∀ (t : Nat) (ht : t < typeRecs.length),
        (∃ F, (cell64 (st + 264#64 + BitVec.ofNat 64 t * 8#64)
          (BitVec.ofNat 64 (typeRecs[t]).1) ⋆ F) m') ∧
        (∃ F, (cell64 (st + 296#64 + BitVec.ofNat 64 t * 8#64)
          ((typeRecs[t]).2[0]'(by have := (hRecsShape t ht).2; omega)) ⋆ F) m') ∧
        (∃ F, (cell64 (st + 280#64 + BitVec.ofNat 64 t * 8#64)
          ((typeRecs[t]).2[1]'(by have := (hRecsShape t ht).2; omega)) ⋆ F) m') ∧
        (∃ F, (cell64 (st + 232#64 + BitVec.ofNat 64 t * 8#64)
          ((typeRecs[t]).2[2]'(by have := (hRecsShape t ht).2; omega)) ⋆ F) m') ∧
        (∃ F, (cell64 (st + 216#64 + BitVec.ofNat 64 t * 8#64)
          ((typeRecs[t]).2[3]'(by have := (hRecsShape t ht).2; omega)) ⋆ F) m'))
    (hErase : ∀ leaked erased nm m' k,
      erased.length < added.length →
      Inv leaked erased m' →
      (∀ m'', Inv leaked (erased ++ [nm]) m'' → k m'') →
      v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, env, nm, ())
        (fun _ => k) m')
    (hDecArr : ∀ leaked erased (arr : BitVec 64) (cnt : Nat) m' k,
      cnt < 2 ^ 64 →
      Inv (leaked + cnt) erased m' →
      (∀ m'', Inv leaked erased m'' → k m'') →
      v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, arr, BitVec.ofNat 64 cnt, ()) k m')
    (hDec : ∀ leaked erased p m' k, p ≠ 0#64 →
      Inv (leaked + 1) erased m' →
      (∀ m'', Inv leaked erased m'' → k m'') →
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, p, ()) (fun _ => k) m')
    (hLctx : ∀ leaked erased m' k,
      Inv (leaked + lctxLive) erased m' →
      (∀ m'', Inv leaked erased m'' → k m'') →
      v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ()) k m')
    (hNgen : ∀ leaked erased m' k,
      Inv (leaked + ngenLive) erased m' →
      (∀ m'', Inv leaked erased m'' → k m'') →
      v2Call0 Γc "lk_ngen_destroy" [i64, i64] (rt, st + 352#64, ()) k m')
    (hFreeSt : ∀ erased m' k,
      Inv 1 erased m' →
      (∀ m'', Inv 0 erased m'' → k m'') →
      v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) k m')
    (hInit : Inv (nMinors + v4TypesLive typeRecs + nParams +
      v4NonNullCount [elimLvl, resLvl, lvls] + lctxLive + ngenLive + 1) [] m) :
    Func.wp Γ lk_v4_ind_destroy.body (st, doRb, ()) m
      (fun _ m' => Inv 0 (if doRb ≠ 0#32 then added.reverse else []) m')
      (fun _ _ _ _ => False) := by
  let erasedFinal : List (BitVec 64) := if doRb ≠ 0#32 then added.reverse else []
  let Qpost : Post [] := fun _ m' => Inv 0 erasedFinal m'
  let restAfterTypes : Nat :=
    nParams + v4NonNullCount [elimLvl, resLvl, lvls] + lctxLive + ngenLive + 1
  have hStepOptArr : ∀ (baseOff idx p : BitVec 64) (rem : Nat) (mCur : Mem 64)
      (K : Mem 64 → Prop),
      (∃ F, (cell64 (st + baseOff + idx * 8#64) p ⋆ F) mCur) →
      Inv (rem + (if p ≠ 0#64 then 1 else 0)) erasedFinal mCur →
      (∀ mNext, Inv rem erasedFinal mNext → K mNext) →
      v4DecOptArrSlot Γc st rt baseOff idx K mCur := by
    intro baseOff idx p rem mCur K ⟨F, hF⟩ hInv hK
    refine ⟨p, F, hF, ?_⟩
    dsimp only
    by_cases hne : p ≠ 0#64
    · rw [ite_eq_left hne] at hInv ⊢
      exact hDec rem erasedFinal p mCur K hne hInv hK
    · rw [ite_eq_right hne] at hInv ⊢
      exact hK mCur (by simpa using hInv)
  have hStepOptFld : ∀ (off p : BitVec 64) (rem : Nat) (mCur : Mem 64) (K : Mem 64 → Prop),
      (∃ F, (cell64 (st + off) p ⋆ F) mCur) →
      Inv (rem + (if p ≠ 0#64 then 1 else 0)) erasedFinal mCur →
      (∀ mNext, Inv rem erasedFinal mNext → K mNext) →
      v4DecOptField Γc st rt off K mCur := by
    intro off p rem mCur K ⟨F, hF⟩ hInv hK
    refine ⟨p, F, hF, ?_⟩
    dsimp only
    by_cases hne : p ≠ 0#64
    · rw [ite_eq_left hne] at hInv ⊢
      exact hDec rem erasedFinal p mCur K hne hInv hK
    · rw [ite_eq_right hne] at hInv ⊢
      exact hK mCur (by simpa using hInv)
  have hTail : ∀ m0, Inv restAfterTypes erasedFinal m0 →
      v2Rd64 (st + 368#64) (fun npi =>
        v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 400#64, npi, ()) <|
        v4DecOptField Γc st rt 88#64 <|
        v4DecOptField Γc st rt 80#64 <|
        v4DecOptField Γc st rt 72#64 <|
        v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ()) <|
        v2Call0 Γc "lk_ngen_destroy" [i64, i64] (rt, st + 352#64, ()) <|
        v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Qpost ())) m0 := by
    intro m0 hInv0
    obtain ⟨Fnp, hFnp⟩ := hNpar _ _ _ hInv0
    refine ⟨BitVec.ofNat 64 nParams, Fnp, hFnp, ?_⟩
    have hA0 : restAfterTypes =
        (v4NonNullCount [elimLvl, resLvl, lvls] + lctxLive + ngenLive + 1) + nParams := by
      dsimp only [restAfterTypes]; omega
    refine hDecArr _ erasedFinal (st + 400#64) nParams m0 _ hParLt (hA0 ▸ hInv0) fun m1 hInv1 => ?_
    have hL1 := hLvls _ _ _ hInv1
    have hC1 : v4NonNullCount [elimLvl, resLvl, lvls] + lctxLive + ngenLive + 1 =
        (v4NonNullCount [resLvl, lvls] + lctxLive + ngenLive + 1) +
        (if elimLvl ≠ 0#64 then 1 else 0) := by
      rw [v4NonNullCount_cons]; split <;> omega
    refine hStepOptFld 88#64 elimLvl _ m1 _ hL1.1 (hC1 ▸ hInv1) fun m2 hInv2 => ?_
    have hL2 := hLvls _ _ _ hInv2
    have hC2 : v4NonNullCount [resLvl, lvls] + lctxLive + ngenLive + 1 =
        (v4NonNullCount [lvls] + lctxLive + ngenLive + 1) +
        (if resLvl ≠ 0#64 then 1 else 0) := by
      rw [v4NonNullCount_cons]; split <;> omega
    refine hStepOptFld 80#64 resLvl _ m2 _ hL2.2.1 (hC2 ▸ hInv2) fun m3 hInv3 => ?_
    have hL3 := hLvls _ _ _ hInv3
    have hC3 : v4NonNullCount [lvls] + lctxLive + ngenLive + 1 =
        (lctxLive + ngenLive + 1) + (if lvls ≠ 0#64 then 1 else 0) := by
      rw [v4NonNullCount_cons]; simp [v4NonNullCount]; split <;> omega
    refine hStepOptFld 72#64 lvls _ m3 _ hL3.2.2 (hC3 ▸ hInv3) fun m4 hInv4 => ?_
    have hC4 : lctxLive + ngenLive + 1 = (ngenLive + 1) + lctxLive := by omega
    refine hLctx (ngenLive + 1) erasedFinal m4 _ (hC4 ▸ hInv4) fun m5 hInv5 => ?_
    have hC5 : ngenLive + 1 = 1 + ngenLive := by omega
    refine hNgen 1 erasedFinal m5 _ (hC5 ▸ hInv5) fun m6 hInv6 =>
      hFreeSt erasedFinal m6 (Qpost ()) hInv6 (fun _ hZ => hZ)
  have hTypes : ∀ (t : Nat) (ht : t ≤ typeRecs.length) (mCur : Mem 64),
      Inv (v4TypesLive (typeRecs.take t) + restAfterTypes) erasedFinal mCur →
      v4IndDestroyTypesLoop Γc st rt
        (v2Rd64 (st + 368#64) (fun npi =>
          v2Call0 Γc "lk_v2_ind_dec_arr" [i64, i64, i64] (rt, st + 400#64, npi, ()) <|
          v4DecOptField Γc st rt 88#64 <|
          v4DecOptField Γc st rt 80#64 <|
          v4DecOptField Γc st rt 72#64 <|
          v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ()) <|
          v2Call0 Γc "lk_ngen_destroy" [i64, i64] (rt, st + 352#64, ()) <|
          v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Qpost ())))
        t (BitVec.ofNat 64 t) mCur := by
    intro t
    induction t with
    | zero =>
      intro _ mCur hInv
      exact ⟨by decide, hTail mCur (by simpa [v4TypesLive] using hInv)⟩
    | succ t' ih =>
      intro ht mCur hInv
      have ht' : t' < typeRecs.length := by omega
      have hgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (t' + 1)) = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod]
        rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (Nat.succ_pos _)
      have hsubBv : BitVec.ofNat 64 (t' + 1) - 1#64 = BitVec.ofNat 64 t' := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        have h1 : t' + 1 < 2 ^ 64 := by omega
        have h2 : t' < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
      dsimp only [v4IndDestroyTypesLoop]
      rw [ite_eq_left hgt, hsubBv]
      have hShape := hRecsShape t' ht'
      have hCells0 := hTypeCells _ _ _ hInv t' ht'
      obtain ⟨Fni, hFni⟩ := hCells0.1
      refine ⟨BitVec.ofNat 64 (typeRecs[t']).1, Fni, hFni, ?_⟩
      have hTake := v4TypesLive_take_succ ht'
      rcases hRecEq : (typeRecs[t']).2 with _ | ⟨p0, r1⟩
      · simp [hRecEq] at hShape
      rcases r1 with _ | ⟨p1, r2⟩
      · simp [hRecEq] at hShape
      rcases r2 with _ | ⟨p2, r3⟩
      · simp [hRecEq] at hShape
      rcases r3 with _ | ⟨p3, r4⟩
      · simp [hRecEq] at hShape
      rcases r4 with _ | ⟨_, _⟩
      · have hAr0 : v4TypesLive (typeRecs.take (t' + 1)) + restAfterTypes =
            (v4TypesLive (typeRecs.take t') + restAfterTypes +
              v4NonNullCount [p0, p1, p2, p3]) + (typeRecs[t']).1 := by
          rw [hTake, hRecEq]; omega
        refine hDecArr _ erasedFinal (st + 656#64 + (BitVec.ofNat 64 t' * 16#64) * 8#64)
          (typeRecs[t']).1 mCur _ hShape.1 (hAr0 ▸ hInv) fun m1 hInv1 => ?_
        have hC1 := hTypeCells _ _ _ hInv1 t' ht'
        have hp0 : (typeRecs[t']).2[0]'(by omega) = p0 := by simp [hRecEq]
        have hAr1 : v4TypesLive (typeRecs.take t') + restAfterTypes +
              v4NonNullCount [p0, p1, p2, p3] =
            (v4TypesLive (typeRecs.take t') + restAfterTypes + v4NonNullCount [p1, p2, p3]) +
            (if p0 ≠ 0#64 then 1 else 0) := by
          rw [v4NonNullCount_cons]; split <;> omega
        refine hStepOptArr 296#64 (BitVec.ofNat 64 t') p0 _ m1 _ (hp0 ▸ hC1.2.1) (hAr1 ▸ hInv1)
          fun m2 hInv2 => ?_
        have hC2 := hTypeCells _ _ _ hInv2 t' ht'
        have hp1 : (typeRecs[t']).2[1]'(by omega) = p1 := by simp [hRecEq]
        have hAr2 : v4TypesLive (typeRecs.take t') + restAfterTypes + v4NonNullCount [p1, p2, p3] =
            (v4TypesLive (typeRecs.take t') + restAfterTypes + v4NonNullCount [p2, p3]) +
            (if p1 ≠ 0#64 then 1 else 0) := by
          rw [v4NonNullCount_cons]; split <;> omega
        refine hStepOptArr 280#64 (BitVec.ofNat 64 t') p1 _ m2 _ (hp1 ▸ hC2.2.2.1) (hAr2 ▸ hInv2)
          fun m3 hInv3 => ?_
        have hC3 := hTypeCells _ _ _ hInv3 t' ht'
        have hp2 : (typeRecs[t']).2[2]'(by omega) = p2 := by simp [hRecEq]
        have hAr3 : v4TypesLive (typeRecs.take t') + restAfterTypes + v4NonNullCount [p2, p3] =
            (v4TypesLive (typeRecs.take t') + restAfterTypes + v4NonNullCount [p3]) +
            (if p2 ≠ 0#64 then 1 else 0) := by
          rw [v4NonNullCount_cons]; split <;> omega
        refine hStepOptArr 232#64 (BitVec.ofNat 64 t') p2 _ m3 _ (hp2 ▸ hC3.2.2.2.1)
          (hAr3 ▸ hInv3) fun m4 hInv4 => ?_
        have hC4 := hTypeCells _ _ _ hInv4 t' ht'
        have hp3 : (typeRecs[t']).2[3]'(by omega) = p3 := by simp [hRecEq]
        have hAr4 : v4TypesLive (typeRecs.take t') + restAfterTypes + v4NonNullCount [p3] =
            (v4TypesLive (typeRecs.take t') + restAfterTypes) +
            (if p3 ≠ 0#64 then 1 else 0) := by
          rw [v4NonNullCount_cons]; simp only [v4NonNullCount, List.filter_nil, List.length_nil]
        exact hStepOptArr 216#64 (BitVec.ofNat 64 t') p3 _ m4 _ (hp3 ▸ hC4.2.2.2.2) (hAr4 ▸ hInv4)
          fun m5 hInv5 => ih (by omega) m5 hInv5
      · simp [hRecEq] at hShape
  have hAfter : ∀ m0,
      Inv (nMinors + v4TypesLive typeRecs + restAfterTypes) erasedFinal m0 →
      v4IndDestroyAfterRb Γc st rt Qpost m0 := by
    intro m0 hInv0
    obtain ⟨Fm, hFm⟩ := hNmin _ _ _ hInv0
    refine ⟨BitVec.ofNat 64 nMinors, Fm, hFm, ?_⟩
    have hAm : nMinors + v4TypesLive typeRecs + restAfterTypes =
        (v4TypesLive typeRecs + restAfterTypes) + nMinors := by omega
    refine hDecArr _ erasedFinal (st + 912#64) nMinors m0 _ hMinLt (hAm ▸ hInv0)
      fun m1 hInv1 => ?_
    obtain ⟨Fnt, hFnt⟩ := hNt _ _ _ hInv1
    refine ⟨BitVec.ofNat 64 typeRecs.length, Fnt, hFnt, typeRecs.length, ?_⟩
    have hTakeAll : typeRecs.take typeRecs.length = typeRecs := List.take_length
    exact hTypes typeRecs.length (Nat.le_refl _) m1 (hTakeAll.symm ▸ hInv1)
  have hInit' : Inv (nMinors + v4TypesLive typeRecs + restAfterTypes) [] m := by
    have hEq : nMinors + v4TypesLive typeRecs + restAfterTypes =
        nMinors + v4TypesLive typeRecs + nParams +
          v4NonNullCount [elimLvl, resLvl, lvls] + lctxLive + ngenLive + 1 := by
      dsimp only [restAfterTypes]; omega
    exact hEq ▸ hInit
  refine lk_v4_ind_destroy_wp hsub (st, doRb, ()) m Qpost (fun _ _ _ _ => False) ?_
  obtain ⟨Frt, hFrt⟩ := hRt _ _ _ hInit'
  refine ⟨rt, Frt, hFrt, ?_⟩
  dsimp only
  by_cases hrb : doRb ≠ 0#32
  · rw [ite_eq_left hrb]
    obtain ⟨Fna, hFna⟩ := hNa _ _ _ hInit'
    refine ⟨BitVec.ofNat 64 added.length, Fna, hFna, added.length, ?_⟩
    have hRbLoop : ∀ (k : Nat) (hk : k ≤ added.length) (mCur : Mem 64),
        Inv (nMinors + v4TypesLive typeRecs + restAfterTypes) (added.drop k).reverse mCur →
        v4IndDestroyRbLoop Γc st rt (v4IndDestroyAfterRb Γc st rt Qpost)
          k (BitVec.ofNat 64 k) mCur := by
      intro k
      induction k with
      | zero =>
        intro _ mCur hInv
        have hEr : erasedFinal = added.reverse := by
          dsimp only [erasedFinal]; rw [ite_eq_left hrb]
        exact ⟨by decide, hAfter mCur (by simpa [hEr] using hInv)⟩
      | succ k' ih =>
        intro hk mCur hInv
        have hgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (k' + 1)) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod]
          rw [Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true (Nat.succ_pos _)
        have hsubBv : BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          have h1 : k' + 1 < 2 ^ 64 := by omega
          have h2 : k' < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
        dsimp only [v4IndDestroyRbLoop]
        rw [ite_eq_left hgt, hsubBv]
        obtain ⟨Fp, hFp⟩ := hPool _ _ _ hInv
        obtain ⟨Fe, hFe⟩ := hEnv _ _ _ hInv
        obtain ⟨Fa, hFa⟩ := hAdded _ _ _ hInv k' (by omega)
        have hLenEr : (added.drop (k' + 1)).reverse.length < added.length := by
          simp only [List.length_reverse, List.length_drop]; omega
        have hDropStep : (added.drop k').reverse =
            (added.drop (k' + 1)).reverse ++ [added[k']'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega), List.reverse_cons]
        refine ⟨pool, Fp, hFp, env, Fe, hFe, added[k']'(by omega), Fa, hFa, ?_⟩
        exact hErase _ _ _ mCur _ hLenEr hInv fun mNext hNext =>
          ih (by omega) mNext (hDropStep ▸ hNext)
    exact hRbLoop added.length (Nat.le_refl _) m (by simpa using hInit')
  · rw [ite_eq_right hrb]
    have hEr : erasedFinal = [] := by dsimp only [erasedFinal]; rw [ite_eq_right hrb]
    exact hAfter m (hEr.symm ▸ hInit')

/-! ## 2. Compiled `Func.wp` for `lk_v4_ind_run_core`, Big/Mut2 Wrappers & Unified Entry -/

/-- Exact `max_rec_depth` clamp performed by `lk_v4_ind_run_core`: `0 ↦ 128`, `> 512 ↦ 512`. -/
@[expose] def lkSfV4IndClampMrd (mrd : BitVec 64) : BitVec 64 :=
  let m1 := if mrd = 0#64 then 128#64 else mrd
  if (512#64 : BitVec 64).ult m1 = true then 512#64 else m1

/-- Exact `fuel` clamp performed by `lk_v4_ind_run_core`: `0 ↦ 256`, `> 1073741823 ↦ 1073741823`. -/
@[expose] def lkSfV4IndClampFuel (fuel : BitVec 64) : BitVec 64 :=
  let f1 := if fuel = 0#64 then 256#64 else fuel
  if (1073741823#64 : BitVec 64).ult f1 = true then 1073741823#64 else f1

/-- Exact numeric range bounds for Stage-4 clamped recursion depth (`[1, 512]`) and fuel
(`[1, 1073741823]`). -/
theorem lk_sf_v4_ind_clamp_bounds (mrd fuel : BitVec 64) :
    1 ≤ (lkSfV4IndClampMrd mrd).toNat ∧ (lkSfV4IndClampMrd mrd).toNat ≤ 512 ∧
    1 ≤ (lkSfV4IndClampFuel fuel).toNat ∧ (lkSfV4IndClampFuel fuel).toNat ≤ 1073741823 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lkSfV4IndClampMrd; by_cases h0 : mrd = 0#64
    · simp [h0]
    · by_cases h1 : (512#64 : BitVec 64).ult mrd = true
      · simp [h0, h1]
      · have hne : mrd.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        simp [h0, h1]; omega
  · unfold lkSfV4IndClampMrd; by_cases h0 : mrd = 0#64
    · simp [h0]
    · by_cases h1 : (512#64 : BitVec 64).ult mrd = true
      · simp [h0, h1]
      · have hle : mrd.toNat ≤ 512 := by
          have : ¬ (512 < mrd.toNat) := by simpa [BitVec.ult] using h1
          omega
        simp [h0, h1, hle]
  · unfold lkSfV4IndClampFuel; by_cases h0 : fuel = 0#64
    · simp [h0]
    · by_cases h1 : (1073741823#64 : BitVec 64).ult fuel = true
      · simp [h0, h1]
      · have hne : fuel.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
        simp [h0, h1]; omega
  · unfold lkSfV4IndClampFuel; by_cases h0 : fuel = 0#64
    · simp [h0]
    · by_cases h1 : (1073741823#64 : BitVec 64).ult fuel = true
      · simp [h0, h1]
      · have hle : fuel.toNat ≤ 1073741823 := by
          have : ¬ (1073741823 < fuel.toNat) := by simpa [BitVec.ult] using h1
          omega
        simp [h0, h1, hle]

/-- Final commit/rollback tail of `lk_v4_ind_run_core`: on `rc = 0#32`, calls
`lk_env_update_clean_induct_block(rt, pool, env, st->added, st->n_added)` then
`lk_v4_ind_destroy(st, 0#32)`; otherwise rolls back via `lk_v4_ind_destroy(st, 1#32)`. -/
@[expose] def v4RunCoreFin (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Rd64 (st + 384#64) (fun nadd =>
      v2Call Γc "lk_env_update_clean_induct_block" [i64, i64, i64, i64, i64] [i32]
        (rt, pool, env, st + 1552#64, nadd, ()) (fun _ =>
          v2Call0 Γc "lk_v4_ind_destroy" [i64, i32] (st, 0#32, ()) (Q (rc, ())))) m
  else v2Call0 Γc "lk_v4_ind_destroy" [i64, i32] (st, 1#32, ()) (Q (rc, ())) m

/-- Stage 6 of `lk_v4_ind_run_core`: if `rc = 0#32`, run `lk_v4_ind_check_recs(st)`. -/
@[expose] def v4RunCoreStage6 (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Call1 Γc "lk_v4_ind_check_recs" [i64] i32 (st, ()) (v4RunCoreFin Γc st rt pool env Q) m
  else v4RunCoreFin Γc st rt pool env Q rc m

/-- Stage 5 of `lk_v4_ind_run_core`: if `rc = 0#32`, run `lk_v4_ind_declare_recs(st)`. -/
@[expose] def v4RunCoreStage5 (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Call1 Γc "lk_v4_ind_declare_recs" [i64] i32 (st, ())
      (v4RunCoreStage6 Γc st rt pool env Q) m
  else v4RunCoreStage6 Γc st rt pool env Q rc m

/-- Stage 4 of `lk_v4_ind_run_core`: if `rc = 0#32`, run `lk_v4_ind_declare_ind_ctors(st)`. -/
@[expose] def v4RunCoreStage4 (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Call1 Γc "lk_v4_ind_declare_ind_ctors" [i64] i32 (st, ())
      (v4RunCoreStage5 Γc st rt pool env Q) m
  else v4RunCoreStage5 Γc st rt pool env Q rc m

/-- Stage 3 of `lk_v4_ind_run_core`: if `rc = 0#32`, run `lk_v4_ind_check_ctors(st)`. -/
@[expose] def v4RunCoreStage3 (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Call1 Γc "lk_v4_ind_check_ctors" [i64] i32 (st, ())
      (v4RunCoreStage4 Γc st rt pool env Q) m
  else v4RunCoreStage4 Γc st rt pool env Q rc m

/-- Stage 2 of `lk_v4_ind_run_core`: if `rc = 0#32`, run `lk_v4_ind_check_flags_and_elim(st)`. -/
@[expose] def v4RunCoreStage2 (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Call1 Γc "lk_v4_ind_check_flags_and_elim" [i64] i32 (st, ())
      (v4RunCoreStage3 Γc st rt pool env Q) m
  else v4RunCoreStage3 Γc st rt pool env Q rc m

/-- Full `6`-stage inductive pipeline after `lctx`/`ngen` initialization in `lk_v4_ind_run_core`. -/
@[expose] def v4RunCorePipeline (Γc : Env) (st rt pool env : BitVec 64) (Q : Post [i32])
    (m : Mem 64) : Prop :=
  v2Call1 Γc "lk_v4_ind_check_types" [i64] i32 (st, ())
    (v4RunCoreStage2 Γc st rt pool env Q) m

/-- Initialization of `LkV4IndSt` fields (`0..399` and `tc_ctx` at `10704..10743`), `lctx`/`ngen`
setup (with OOM cleanup `lk_lctx_destroy` + `c0_mheap_free`), and `6`-stage pipeline in
`lk_v4_ind_run_core`. -/
@[expose] def v4RunCoreInitSt (Γc : Env)
    (parent rt pool env lparams nparams reqNtypes totalCtors it0 cs0 nc0 it1 cs1 nc1 st :
      BitVec 64) (Q : Post [i32]) (m : Mem 64) : Prop :=
  (v2Wr64 st rt <| v2Wr64 (st + 8#64) pool <| v2Wr64 (st + 16#64) env <|
  v2Rd64 parent (fun pst => v2Wr64 (st + 24#64) pst <|
  v2Rd64 (parent + 8#64) (fun phooks => v2Wr64 (st + 32#64) phooks <|
  v2Wr64 (st + 40#64) lparams <| v2Wr64 (st + 48#64) nparams <|
  v2Wr64 (st + 56#64) reqNtypes <| v2Wr64 (st + 64#64) totalCtors <|
  v2Wr64 (st + 72#64) 0#64 <| v2Wr64 (st + 80#64) 0#64 <| v2Wr64 (st + 88#64) 0#64 <|
  v2Wr32 (st + 96#64) 0#32 <| v2Wr32 (st + 100#64) 0#32 <| v2Wr32 (st + 104#64) 0#32 <|
  v2Wr32 (st + 108#64) 0#32 <| v2Wr32 (st + 112#64) 0#32 <| v2Wr32 (st + 116#64) 0#32 <|
  v2Wr64 (st + 120#64) it0 <|
  v2Call1 Γc "lk_indtype_name" [i64] i64 (it0, ()) (fun in0 =>
    v2Wr64 (st + 136#64) in0 <|
    v2Call1 Γc "lk_indtype_type" [i64] i64 (it0, ()) (fun ot0 =>
      v2Wr64 (st + 152#64) ot0 <|
      v2Wr64 (st + 168#64) cs0 <| v2Wr64 (st + 184#64) nc0 <|
      v2Wr64 (st + 200#64) 0#64 <| v2Wr64 (st + 216#64) 0#64 <|
      v2Wr64 (st + 232#64) 0#64 <| v2Wr64 (st + 248#64) 0#64 <|
      v2Wr64 (st + 264#64) 0#64 <| v2Wr64 (st + 280#64) 0#64 <|
      v2Wr64 (st + 296#64) 0#64 <| v2Wr32 (st + 312#64) 0#32 <|
      v2Wr32 (st + 320#64) 0#32 <| v2Wr64 (st + 128#64) it1 <|
      (let afterOt1 : BitVec 64 → Mem 64 → Prop := fun ot1 =>
        v2Wr64 (st + 160#64) ot1 <|
        v2Wr64 (st + 176#64) cs1 <| v2Wr64 (st + 192#64) nc1 <|
        v2Wr64 (st + 208#64) nc0 <| v2Wr64 (st + 224#64) 0#64 <|
        v2Wr64 (st + 240#64) 0#64 <| v2Wr64 (st + 256#64) 0#64 <|
        v2Wr64 (st + 272#64) 0#64 <| v2Wr64 (st + 288#64) 0#64 <|
        v2Wr64 (st + 304#64) 0#64 <| v2Wr32 (st + 316#64) 0#32 <|
        v2Wr32 (st + 324#64) 0#32 <|
        v2Wr64 (st + 368#64) 0#64 <| v2Wr64 (st + 376#64) 0#64 <|
        v2Wr64 (st + 384#64) 0#64 <| v2Wr64 (st + 392#64) 0#64 <|
        v2Rd64 (parent + 16#64) (fun mrd =>
        v2Rd64 (parent + 24#64) (fun fl =>
        v2Rd64 parent (fun pst2 =>
          v2Wr64 (st + 10704#64) pst2 <| v2Wr64 (st + 10712#64) 0#64 <|
          v2Wr64 (st + 10720#64) (lkSfV4IndClampMrd mrd) <|
          v2Wr64 (st + 10728#64) (lkSfV4IndClampFuel fl) <|
          v2Wr32 (st + 10736#64) 0#32 <| v2Wr32 (st + 10740#64) 0#32 <|
          v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 328#64, pool, ()) <|
          v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 352#64, ())
            (fun ok mOk =>
              if ok = 0#32 then
                v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ())
                  (v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Q (15#32, ()))) mOk
              else v4RunCorePipeline Γc st rt pool env Q mOk))))
       let afterIn1 : BitVec 64 → Mem 64 → Prop := fun in1 =>
         v2Wr64 (st + 144#64) in1 <|
         if reqNtypes = 2#64 then
           v2Call1 Γc "lk_indtype_type" [i64] i64 (it1, ()) afterOt1
         else afterOt1 0#64
       if reqNtypes = 2#64 then
         v2Call1 Γc "lk_indtype_name" [i64] i64 (it1, ()) afterIn1
       else afterIn1 0#64)))))) m

/-- Full CPS total-safety spec for `lk_v4_ind_run_core(parent, rt, pool, env, decl, req_ntypes)`
(`XPost := False`, `0` leaks, handles `req_ntypes ∈ {1, 2}`). -/
@[expose] def lkV4IndRunCoreSpec (Γc : Env) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (parent, rt, pool, env, decl, reqNtypes, ()) m Q _ =>
    if parent = 0#64 then Q (13#32, ()) m
    else v2Rd64 parent (fun pst m0 =>
      if pst = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then Q (13#32, ()) m0
      else v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ()) (fun scD m1 =>
        if scD ≠ 0#32 ∨ reqNtypes = 0#64 ∨ (2#64 : BitVec 64).ult reqNtypes = true then
          Q (13#32, ()) m1
        else v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ()) (fun dk m2 =>
          if dk ≠ 6#32 then Q (13#32, ()) m2
          else v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ()) (fun iu m3 =>
            if iu ≠ 0#32 then Q (13#32, ()) m3
            else v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ()) (fun npb m4 =>
              v2Call1 Γc "lk_is_scalar" [i64] i32 (npb, ()) (fun scN m5 =>
                if scN = 0#32 then Q (13#32, ()) m5
                else
                  let nparams := npb >>> 1
                  v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ()) (fun tys m6 =>
                    if (32#64 : BitVec 64).ult nparams = true then Q (13#32, ()) m6
                    else v2Call1 Γc "lk_list_len" [i64] i64 (tys, ()) (fun nt m7 =>
                      if nt ≠ reqNtypes then Q (13#32, ()) m7
                      else v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ()) (fun lps m8 =>
                        v2Call1 Γc "lk_v2_ind_check_dup_lparams" [i64, i64] i32 (pool, lps, ())
                          (fun drc m9 =>
                            if drc ≠ 0#32 then Q (drc, ()) m9
                            else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tys, 0#32, ())
                              (fun it0 m10 =>
                                v2Call1 Γc "lk_indtype_ctors" [i64] i64 (it0, ()) (fun cs0 m11 =>
                                  v2Call1 Γc "lk_list_len" [i64] i64 (cs0, ()) (fun nc0 m12 =>
                                    v2Call1 Γc "lk_list_nil" [] i64 () (fun nilV m13 =>
                                      let afterIt1 : BitVec 64 → BitVec 64 → BitVec 64 →
                                          Mem 64 → Prop := fun it1 cs1 nc1 m14 =>
                                        let tot := nc0 + nc1
                                        if (80#64 : BitVec 64).ult tot = true then
                                          Q (13#32, ()) m14
                                        else v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64
                                          (rt, 10744#64, ()) (fun stRaw m15 =>
                                            if stRaw = 0#64 then Q (15#32, ()) m15
                                            else v4RunCoreInitSt Γc parent rt pool env lps
                                              nparams reqNtypes tot it0 cs0 nc0 it1 cs1 nc1
                                              stRaw Q m15) m14
                                      if reqNtypes = 2#64 then
                                        v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tys, 1#32, ())
                                          (fun tl m14 =>
                                            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tl, 0#32, ())
                                              (fun it1 m15 =>
                                                v2Call1 Γc "lk_indtype_ctors" [i64] i64 (it1, ())
                                                  (fun cs1 m16 =>
                                                    v2Call1 Γc "lk_list_len" [i64] i64 (cs1, ())
                                                      (fun nc1 => afterIt1 it1 cs1 nc1)
                                                      m16) m15) m14) m13
                                      else afterIt1 0#64 nilV 0#64 m13) m12) m11) m10) m9)
                        m8) m7) m6) m5) m4) m3) m2) m1) m0) m

private theorem wp_v4Wr64_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (ha : a1 = a2) (h : v2Wr64 a2 v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var a1) k) m := by
  subst ha; exact wp_v2Wr64 h hk

private theorem wp_v4Wr64ArrImm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {st baseOff idx off : BitVec 64} {v : Arg Val i64} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (hoff : baseOff + idx * 8#64 = off)
    (h : v2Wr64 (st + off) v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Add (.var st) (.imm baseOff) fun p0 =>
      v2Mul (.imm idx) (.imm 8#64) fun p1 =>
      v2Add (.var p0.1) (.var p1.1) fun p2 => .store v (.var p2.1) k) m := by
  have hAddr : st + baseOff + idx * 8#64 = st + off := by rw [← hoff]; bv_omega
  exact wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v4Wr64_eq hAddr h hk

private theorem wp_v4Wr32_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a1 a2 : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (ha : a1 = a2) (h : v2Wr32 a2 v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.store v (.var a1) k) m := by
  subst ha; exact wp_v2Wr32 h hk

private theorem wp_v4Wr32ArrImm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {st baseOff idx off : BitVec 64} {v : Arg Val i32} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (hoff : baseOff + idx * 4#64 = off)
    (h : v2Wr32 (st + off) v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Add (.var st) (.imm baseOff) fun p0 =>
      v2Mul (.imm idx) (.imm 4#64) fun p1 =>
      v2Add (.var p0.1) (.var p1.1) fun p2 => .store v (.var p2.1) k) m := by
  have hAddr : st + baseOff + idx * 4#64 = st + off := by rw [← hoff]; bv_omega
  exact wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v4Wr32_eq hAddr h hk

/-- Compiled FrameCalc WP for `lk_v4_ind_run_core` under `hsub : v2EnvSub Γc Γ` (`XPost := False`,
`0` leaks, covering both `req_ntypes = 1#64` big single and `req_ntypes = 2#64` mutual). -/
theorem lk_v4_ind_run_core_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkV4IndRunCoreSpec Γc xs m Q X → Func.wp Γ lk_v4_ind_run_core.body xs m Q X := by
  rintro ⟨parent, rt, pool, env, decl, reqNtypes, ⟨⟩⟩ m Q X h
  dsimp only [lkV4IndRunCoreSpec] at h
  unfold Func.wp lk_v4_ind_run_core; dsimp only [Fn.body]; unfold lk_v4_ind_run_core_body
  refine wp_v2Eq64 (fun hp0 => by
        have hp0' : parent = 0#64 := hp0; rw [ite_eq_left hp0'] at h; exact h)
      fun hpn => ?_
  have hpn' : parent ≠ 0#64 := hpn; rw [ite_eq_right hpn'] at h
  refine wp_v2Rd64 h fun pst h0 =>
    wp_v2Eq64 (fun h1 => by
        have h1' : pst = 0#64 := h1; rw [ite_eq_left (Or.inl h1')] at h0; exact h0)
      fun hpstn => wp_v2Eq64 (fun h1 => by
          have h1' : rt = 0#64 := h1
          rw [ite_eq_left (Or.inr (Or.inl h1'))] at h0; exact h0)
        fun hrtn => wp_v2Eq64 (fun h1 => by
            have h1' : env = 0#64 := h1
            rw [ite_eq_left (Or.inr (Or.inr (Or.inl h1')))] at h0; exact h0)
          fun henvn => wp_v2Eq64 (fun h1 => by
              have h1' : decl = 0#64 := h1
              rw [ite_eq_left (Or.inr (Or.inr (Or.inr h1')))] at h0; exact h0)
            fun hdecln => ?_
  have hnn : ¬ (pst = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact hpstn rfl
    · exact hrtn rfl
    · exact henvn rfl
    · exact hdecln rfl
  rw [ite_eq_right hnn] at h0
  refine wp_v2Call1 hsub h0 fun scD m1 hscD =>
    wp_v2Ne32 (fun h1 => by
        have h1' : scD ≠ 0#32 := h1
        rw [ite_eq_left (Or.inl h1')] at hscD; exact hscD)
      fun hsc0 => wp_v2Eq64 (fun h1 => by
          have h1' : reqNtypes = 0#64 := h1
          rw [ite_eq_left (Or.inr (Or.inl h1'))] at hscD; exact hscD)
        fun hrqn => wp_v2Ugt64 (fun h1 => by
            have h1' : (2#64 : BitVec 64).ult reqNtypes = true := h1
            rw [ite_eq_left (Or.inr (Or.inr h1'))] at hscD; exact hscD)
          fun hrqle => ?_
  have hrqOk : ¬ (scD ≠ 0#32 ∨ reqNtypes = 0#64 ∨ (2#64 : BitVec 64).ult reqNtypes = true) := by
    rintro (h1 | rfl | h3)
    · exact h1 hsc0
    · exact hrqn rfl
    · have hrqle' : (2#64 : BitVec 64).ult reqNtypes = false := hrqle
      rw [hrqle'] at h3; cases h3
  rw [ite_eq_right hrqOk] at hscD
  refine wp_v2Call1 hsub hscD fun dk m2 hdk => wp_v2Ne32 (fun h1 => by
        have h1' : dk ≠ 6#32 := h1; rw [ite_eq_left h1'] at hdk; exact hdk)
      fun hdk6 => ?_
  have hdk6' : dk = 6#32 := hdk6; rw [ite_eq_right (Classical.not_not.mpr hdk6')] at hdk
  refine wp_v2Call1 hsub hdk fun iu m3 hiu => wp_v2Ne32 (fun h1 => by
      have h1' : iu ≠ 0#32 := h1; rw [ite_eq_left h1'] at hiu; exact hiu)
    fun hiu0 => ?_
  have hiu0' : iu = 0#32 := hiu0; rw [ite_eq_right (Classical.not_not.mpr hiu0')] at hiu
  refine wp_v2Call1 hsub hiu fun npb m4 h4 => wp_v2Call1 hsub h4 fun scN m5 hscN =>
    wp_v2Eq32 (fun h1 => by
        have h1' : scN = 0#32 := h1; rw [ite_eq_left h1'] at hscN; exact hscN)
      fun hscNn => ?_
  have hscNn' : scN ≠ 0#32 := hscNn; rw [ite_eq_right hscNn'] at hscN
  refine wp_v4Lshr <| wp_v2Call1 hsub hscN fun tys m6 h6 =>
    wp_v2Ugt64 (fun h1 => by
        have h1' : (32#64 : BitVec 64).ult (npb >>> 1) = true := h1
        rw [ite_eq_left h1'] at h6; exact h6)
      fun hle32 => ?_
  have hle32' : (32#64 : BitVec 64).ult (npb >>> 1) = false := hle32
  rw [ite_eq_right (by simp [hle32'])] at h6
  refine wp_v2Call1 hsub h6 fun nt m7 h7 => wp_v2Ne64 (fun h1 => by
      have h1' : nt ≠ reqNtypes := h1; rw [ite_eq_left h1'] at h7; exact h7)
    fun hntEq => ?_
  have hntEq' : nt = reqNtypes := hntEq; rw [ite_eq_right (Classical.not_not.mpr hntEq')] at h7
  refine wp_v2Call1 hsub h7 fun lps m8 h8 => wp_v2Call1 hsub h8 fun drc m9 hdrc =>
    wp_v2Ne32 (fun h1 => by
        have h1' : drc ≠ 0#32 := h1; rw [ite_eq_left h1'] at hdrc; exact hdrc)
      fun hdrc0 => ?_
  have hdrc0' : drc = 0#32 := hdrc0; rw [ite_eq_right (Classical.not_not.mpr hdrc0')] at hdrc
  refine wp_v2Call1 hsub hdrc fun it0 m10 h10 => wp_v2Call1 hsub h10 fun cs0 m11 h11 =>
    wp_v2Call1 hsub h11 fun nc0 m12 h12 => wp_v2Call1 hsub h12 fun nilV m13 h13 => ?_
  let afterIt1 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop := fun it1 cs1 nc1 m14 =>
    let tot := nc0 + nc1
    if (80#64 : BitVec 64).ult tot = true then Q (13#32, ()) m14
    else v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64 (rt, 10744#64, ()) (fun stRaw m15 =>
      if stRaw = 0#64 then Q (15#32, ()) m15
      else v4RunCoreInitSt Γc parent rt pool env lps (npb >>> 1) reqNtypes tot it0 cs0 nc0
        it1 cs1 nc1 stRaw Q m15) m14
  refine wp_join_group (ts := [i64, i64, i64])
    (fun r m14 => afterIt1 r.1 r.2.1 r.2.2.1 m14) ?_ ?_
  · rintro _ ⟨it1, cs1, nc1, ⟨⟩⟩ m14 h14
    dsimp only [afterIt1] at h14
    refine wp_v2Add <| wp_v2Ugt64 (fun hgt => by
        have hgt' : (80#64 : BitVec 64).ult (nc0 + nc1) = true := hgt
        rw [ite_eq_left hgt'] at h14; exact h14)
      fun hle80 => ?_
    have hle80' : (80#64 : BitVec 64).ult (nc0 + nc1) = false := hle80
    rw [ite_eq_right (by simp [hle80'])] at h14
    refine wp_v2Call1 hsub h14 fun st m15 h15 =>
      wp_v2Eq64 (fun hs0 => by
          have hs0' : st = 0#64 := hs0; rw [ite_eq_left hs0'] at h15; exact h15)
        fun hsn => ?_
    have hsn' : st ≠ 0#64 := hsn; rw [ite_eq_right hsn'] at h15
    dsimp only [v4RunCoreInitSt] at h15
    refine wp_v2Wr64 h15 fun _ h16 => wp_v2Wr64_off h16 fun _ h17 =>
      wp_v2Wr64_off h17 fun _ h18 => wp_v2Rd64 h18 fun pst1 h19 =>
      wp_v2Wr64_off h19 fun _ h20 => wp_v2Rd64_off h20 fun phk h21 =>
      wp_v2Wr64_off h21 fun _ h22 => wp_v2Wr64_off h22 fun _ h23 =>
      wp_v2Wr64_off h23 fun _ h24 => wp_v2Wr64_off h24 fun _ h25 =>
      wp_v2Wr64_off h25 fun _ h26 => wp_v2Wr64_off h26 fun _ h27 =>
      wp_v2Wr64_off h27 fun _ h28 => wp_v2Wr64_off h28 fun _ h29 =>
      wp_v2Wr32_off h29 fun _ h30 => wp_v2Wr32_off h30 fun _ h31 =>
      wp_v2Wr32_off h31 fun _ h32 => wp_v2Wr32_off h32 fun _ h33 =>
      wp_v2Wr32_off h33 fun _ h34 => wp_v2Wr32_off h34 fun _ h35 => ?_
    refine wp_v4Wr64ArrImm (by decide) h35 fun _ h36 =>
      wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub h36 fun in0 _ h37 =>
      wp_v4Wr64_eq (by dsimp only [Arg.val]; bv_omega) h37 fun _ h38 =>
      wp_v2Add <| wp_v2Mul <| wp_v2Add <| wp_v2Call1 hsub h38 fun ot0 _ h39 =>
      wp_v4Wr64_eq (by dsimp only [Arg.val]; bv_omega) h39 fun _ h40 =>
      wp_v4Wr64ArrImm (by decide) h40 fun _ h41 =>
      wp_v4Wr64ArrImm (by decide) h41 fun _ h42 =>
      wp_v4Wr64ArrImm (by decide) h42 fun _ h43 =>
      wp_v4Wr64ArrImm (by decide) h43 fun _ h44 =>
      wp_v4Wr64ArrImm (by decide) h44 fun _ h45 =>
      wp_v4Wr64ArrImm (by decide) h45 fun _ h46 =>
      wp_v4Wr64ArrImm (by decide) h46 fun _ h47 =>
      wp_v4Wr64ArrImm (by decide) h47 fun _ h48 =>
      wp_v4Wr64ArrImm (by decide) h48 fun _ h49 =>
      wp_v4Wr32ArrImm (by decide) h49 fun _ h50 =>
      wp_v4Wr32ArrImm (by decide) h50 fun _ h51 =>
      wp_v4Wr64ArrImm (by decide) h51 fun m52 h52 => ?_
    refine wp_v2Add <| wp_v2Mul <| wp_v2Add <|
      wp_join_group (ts := [i64]) (fun r mA =>
        v2Wr64 (st + 144#64) r.1 (
          let afterOt1 : BitVec 64 → Mem 64 → Prop := fun ot1 =>
            v2Wr64 (st + 160#64) ot1 <|
            v2Wr64 (st + 176#64) cs1 <| v2Wr64 (st + 192#64) nc1 <|
            v2Wr64 (st + 208#64) nc0 <| v2Wr64 (st + 224#64) 0#64 <|
            v2Wr64 (st + 240#64) 0#64 <| v2Wr64 (st + 256#64) 0#64 <|
            v2Wr64 (st + 272#64) 0#64 <| v2Wr64 (st + 288#64) 0#64 <|
            v2Wr64 (st + 304#64) 0#64 <| v2Wr32 (st + 316#64) 0#32 <|
            v2Wr32 (st + 324#64) 0#32 <|
            v2Wr64 (st + 368#64) 0#64 <| v2Wr64 (st + 376#64) 0#64 <|
            v2Wr64 (st + 384#64) 0#64 <| v2Wr64 (st + 392#64) 0#64 <|
            v2Rd64 (parent + 16#64) (fun mrd =>
            v2Rd64 (parent + 24#64) (fun fl =>
            v2Rd64 parent (fun pst2 =>
              v2Wr64 (st + 10704#64) pst2 <| v2Wr64 (st + 10712#64) 0#64 <|
              v2Wr64 (st + 10720#64) (lkSfV4IndClampMrd mrd) <|
              v2Wr64 (st + 10728#64) (lkSfV4IndClampFuel fl) <|
              v2Wr32 (st + 10736#64) 0#32 <| v2Wr32 (st + 10740#64) 0#32 <|
              v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 328#64, pool, ()) <|
              v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 352#64, ())
                (fun ok mOk =>
                  if ok = 0#32 then
                    v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ())
                      (v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Q (15#32, ()))) mOk
                  else v4RunCorePipeline Γc st rt pool env Q mOk))))
          if reqNtypes = 2#64 then v2Call1 Γc "lk_indtype_type" [i64] i64 (it1, ()) afterOt1
          else afterOt1 0#64) mA) ?_ ?_
    · rintro _ ⟨in1, ⟨⟩⟩ mA hA
      refine wp_v4Wr64_eq (by dsimp only [Arg.val]; bv_omega) hA fun mB hB =>
        wp_v2Add <| wp_v2Mul <| wp_v2Add <|
        wp_join_group (ts := [i64]) (fun r mC =>
          v2Wr64 (st + 160#64) r.1 (
            v2Wr64 (st + 176#64) cs1 <| v2Wr64 (st + 192#64) nc1 <|
            v2Wr64 (st + 208#64) nc0 <| v2Wr64 (st + 224#64) 0#64 <|
            v2Wr64 (st + 240#64) 0#64 <| v2Wr64 (st + 256#64) 0#64 <|
            v2Wr64 (st + 272#64) 0#64 <| v2Wr64 (st + 288#64) 0#64 <|
            v2Wr64 (st + 304#64) 0#64 <| v2Wr32 (st + 316#64) 0#32 <|
            v2Wr32 (st + 324#64) 0#32 <|
            v2Wr64 (st + 368#64) 0#64 <| v2Wr64 (st + 376#64) 0#64 <|
            v2Wr64 (st + 384#64) 0#64 <| v2Wr64 (st + 392#64) 0#64 <|
            v2Rd64 (parent + 16#64) (fun mrd =>
            v2Rd64 (parent + 24#64) (fun fl =>
            v2Rd64 parent (fun pst2 =>
              v2Wr64 (st + 10704#64) pst2 <| v2Wr64 (st + 10712#64) 0#64 <|
              v2Wr64 (st + 10720#64) (lkSfV4IndClampMrd mrd) <|
              v2Wr64 (st + 10728#64) (lkSfV4IndClampFuel fl) <|
              v2Wr32 (st + 10736#64) 0#32 <| v2Wr32 (st + 10740#64) 0#32 <|
              v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 328#64, pool, ()) <|
              v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 352#64, ())
                (fun ok mOk =>
                  if ok = 0#32 then
                    v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 328#64, ())
                      (v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ()) (Q (15#32, ()))) mOk
                  else v4RunCorePipeline Γc st rt pool env Q mOk))))) mC) ?_ ?_
      · rintro _ ⟨ot1, ⟨⟩⟩ mC hC
        refine wp_v4Wr64_eq (by dsimp only [Arg.val]; bv_omega) hC fun _ h53 =>
          wp_v4Wr64ArrImm (by decide) h53 fun _ h54 =>
          wp_v4Wr64ArrImm (by decide) h54 fun _ h55 =>
          wp_v4Wr64ArrImm (by decide) h55 fun _ h56 =>
          wp_v4Wr64ArrImm (by decide) h56 fun _ h57 =>
          wp_v4Wr64ArrImm (by decide) h57 fun _ h58 =>
          wp_v4Wr64ArrImm (by decide) h58 fun _ h59 =>
          wp_v4Wr64ArrImm (by decide) h59 fun _ h60 =>
          wp_v4Wr64ArrImm (by decide) h60 fun _ h61 =>
          wp_v4Wr64ArrImm (by decide) h61 fun _ h62 =>
          wp_v4Wr32ArrImm (by decide) h62 fun _ h63 =>
          wp_v4Wr32ArrImm (by decide) h63 fun _ h64 =>
          wp_v2Wr64_off h64 fun _ h65 => wp_v2Wr64_off h65 fun _ h66 =>
          wp_v2Wr64_off h66 fun _ h67 => wp_v2Wr64_off h67 fun m68 h68 =>
          wp_v2Rd64_off h68 fun mrd h69 => ?_
        refine wp_join_group (ts := [i64])
            (fun r mM => r.1 = (if mrd = 0#64 then 128#64 else mrd) ∧ mM = m68) ?_ ?_
        · rintro _ ⟨mrd1, ⟨⟩⟩ m68a ⟨rfl, rfl⟩
          refine wp_join_group (ts := [i64])
              (fun r mM => r.1 = lkSfV4IndClampMrd mrd ∧ mM = m68a) ?_ ?_
          · rintro _ ⟨mrdC, ⟨⟩⟩ m68b ⟨rfl, rfl⟩
            refine wp_v2Rd64_off h69 fun fl h70 => ?_
            refine wp_join_group (ts := [i64])
                (fun r mF => r.1 = (if fl = 0#64 then 256#64 else fl) ∧ mF = m68b) ?_ ?_
            · rintro _ ⟨fl1, ⟨⟩⟩ m68c ⟨rfl, rfl⟩
              refine wp_join_group (ts := [i64])
                  (fun r mF => r.1 = lkSfV4IndClampFuel fl ∧ mF = m68c) ?_ ?_
              · rintro _ ⟨flC, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                refine wp_v2Rd64 h70 fun pst2 h71 =>
                  wp_v2Wr64_off h71 fun _ h72 => wp_v2Wr64_off h72 fun _ h73 =>
                  wp_v2Wr64_off h73 fun _ h74 => wp_v2Wr64_off h74 fun _ h75 =>
                  wp_v2Wr32_off h75 fun _ h76 => wp_v2Wr32_off h76 fun _ h77 =>
                  wp_v2Add <| wp_v2Call0 hsub h77 fun _ h78 =>
                  wp_v2Add <| wp_v2Call1 hsub h78 fun ok _ hok => ?_
                refine wp_v2Eq32 (fun h1 => by
                    have h1' : ok = 0#32 := h1; rw [ite_eq_left h1'] at hok
                    exact wp_v2Add <| wp_v2Call0 hsub hok fun _ h79 =>
                      wp_v2Call0 hsub h79 fun _ h80 => h80) fun hokn => ?_
                have hokn' : ok ≠ 0#32 := hokn; rw [ite_eq_right hokn'] at hok
                dsimp only [v4RunCorePipeline] at hok
                refine wp_v2Call1 hsub hok fun rc1 mA0 hA0 =>
                  wp_join_group (ts := [i32])
                    (fun r mA => v4RunCoreStage3 Γc st rt pool env Q r.1 mA)
                    (fun _ r mA hA =>
                    wp_join_group (ts := [i32])
                      (fun r mB => v4RunCoreStage4 Γc st rt pool env Q r.1 mB)
                      (fun _ r mB hB =>
                      wp_join_group (ts := [i32])
                        (fun r mC => v4RunCoreStage5 Γc st rt pool env Q r.1 mC)
                        (fun _ r mC hC =>
                        wp_join_group (ts := [i32])
                          (fun r mD => v4RunCoreStage6 Γc st rt pool env Q r.1 mD)
                          (fun _ r mD hD =>
                          wp_join_group (ts := [i32])
                            (fun r mE => v4RunCoreFin Γc st rt pool env Q r.1 mE)
                            (fun _ r mE hE => by
                              refine wp_join_group (ts := []) (fun _ mF => Q (r.1, ()) mF) ?_ ?_
                              · intro _ _ _ hF; exact hF
                              intro _ hDone
                              exact wp_v2Eq32 (fun h0 => by
                                  dsimp only [v4RunCoreFin] at hE
                                  have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hE
                                  exact wp_v2Add <| wp_v2Rd64_off hE fun nadd hE1 =>
                                    wp_v2Call hsub hE1 fun _ mE2 hE2 =>
                                      wp_v2Call0 hsub hE2 fun mE3 hE3 =>
                                        hDone () mE3 (h0'.symm ▸ hE3))
                                (fun hn => by
                                  dsimp only [v4RunCoreFin] at hE
                                  have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hE
                                  exact wp_v2Call0 hsub hE fun mE2 hE2 => hDone () mE2 hE2))
                            fun _ hJ5 => wp_v2Eq32 (fun h0 => by
                                dsimp only [v4RunCoreStage6] at hD
                                have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hD
                                exact wp_v2Call1 hsub hD fun rc5 mD1 hD1 =>
                                  hJ5 (rc5, ()) mD1 hD1)
                              (fun hn => by
                                dsimp only [v4RunCoreStage6] at hD
                                have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hD
                                exact hJ5 r mD hD))
                          fun _ hJ4 => wp_v2Eq32 (fun h0 => by
                              dsimp only [v4RunCoreStage5] at hC
                              have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hC
                              exact wp_v2Call1 hsub hC fun rc4 mC1 hC1 => hJ4 (rc4, ()) mC1 hC1)
                            (fun hn => by
                              dsimp only [v4RunCoreStage5] at hC
                              have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hC
                              exact hJ4 r mC hC))
                        fun _ hJ3 => wp_v2Eq32 (fun h0 => by
                            dsimp only [v4RunCoreStage4] at hB
                            have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hB
                            exact wp_v2Call1 hsub hB fun rc3 mB1 hB1 => hJ3 (rc3, ()) mB1 hB1)
                          (fun hn => by
                            dsimp only [v4RunCoreStage4] at hB
                            have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hB
                            exact hJ3 r mB hB))
                      fun _ hJ2 => wp_v2Eq32 (fun h0 => by
                          dsimp only [v4RunCoreStage3] at hA
                          have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hA
                          exact wp_v2Call1 hsub hA fun rc2 mA1 hA1 => hJ2 (rc2, ()) mA1 hA1)
                        (fun hn => by
                          dsimp only [v4RunCoreStage3] at hA
                          have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hA
                          exact hJ2 r mA hA))
                    fun _ hJ1 => wp_v2Eq32 (fun h0 => by
                        dsimp only [v4RunCoreStage2] at hA0
                        have h0' : rc1 = 0#32 := h0; rw [ite_eq_left h0'] at hA0
                        exact wp_v2Call1 hsub hA0 fun rc2 mA1 hA1 => hJ1 (rc2, ()) mA1 hA1)
                      (fun hn => by
                        dsimp only [v4RunCoreStage2] at hA0
                        have hn' : rc1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hA0
                        exact hJ1 (rc1, ()) mA0 hA0)
              · intro _ hJ
                exact wp_v2Ugt64 (fun hgt => hJ (1073741823#64, ()) m68c ⟨by
                    have hgt' : (1073741823#64 : BitVec 64).ult
                        (if fl = 0#64 then 256#64 else fl) = true := hgt
                    dsimp only [lkSfV4IndClampFuel]; rw [ite_eq_left hgt'], rfl⟩)
                  (fun hle => hJ ((if fl = 0#64 then 256#64 else fl), ()) m68c ⟨by
                    have hle' : (1073741823#64 : BitVec 64).ult
                        (if fl = 0#64 then 256#64 else fl) = false := hle
                    dsimp only [lkSfV4IndClampFuel]; simp [hle'], rfl⟩)
            · intro _ hJ
              exact wp_v2Eq64 (fun hz => hJ (256#64, ()) m68b ⟨by
                  have hz' : fl = 0#64 := hz; rw [ite_eq_left hz'], rfl⟩)
                (fun hnz => hJ (fl, ()) m68b ⟨by
                  have hnz' : fl ≠ 0#64 := hnz; rw [ite_eq_right hnz'], rfl⟩)
          · intro _ hJ
            exact wp_v2Ugt64 (fun hgt => hJ (512#64, ()) m68a ⟨by
                have hgt' : (512#64 : BitVec 64).ult
                    (if mrd = 0#64 then 128#64 else mrd) = true := hgt
                dsimp only [lkSfV4IndClampMrd]; rw [ite_eq_left hgt'], rfl⟩)
              (fun hle => hJ ((if mrd = 0#64 then 128#64 else mrd), ()) m68a ⟨by
                have hle' : (512#64 : BitVec 64).ult
                    (if mrd = 0#64 then 128#64 else mrd) = false := hle
                dsimp only [lkSfV4IndClampMrd]; simp [hle'], rfl⟩)
        · intro _ hJ
          exact wp_v2Eq64 (fun hz => hJ (128#64, ()) m68 ⟨by
              have hz' : mrd = 0#64 := hz; rw [ite_eq_left hz'], rfl⟩)
            (fun hnz => hJ (mrd, ()) m68 ⟨by
              have hnz' : mrd ≠ 0#64 := hnz; rw [ite_eq_right hnz'], rfl⟩)
      · intro _ hJ
        exact wp_v2Eq64 (fun h2 => by
            have h2' : reqNtypes = 2#64 := h2; rw [ite_eq_left h2'] at hB
            exact wp_v2Call1 hsub hB fun ot1 mC hC => hJ (ot1, ()) mC hC)
          (fun hn2 => by
            have hn2' : reqNtypes ≠ 2#64 := hn2; rw [ite_eq_right hn2'] at hB
            exact hJ (0#64, ()) mB hB)
    · intro _ hJ
      exact wp_v2Eq64 (fun h2 => by
          have h2' : reqNtypes = 2#64 := h2; rw [ite_eq_left h2'] at h52
          exact wp_v2Call1 hsub h52 fun in1 mA hA => hJ (in1, ()) mA hA)
        (fun hn2 => by
          have hn2' : reqNtypes ≠ 2#64 := hn2; rw [ite_eq_right hn2'] at h52
          exact hJ (0#64, ()) m52 h52)
  · intro _ hJ
    exact wp_v2Eq64 (fun h2 => by
        have h2' : reqNtypes = 2#64 := h2; rw [ite_eq_left h2'] at h13
        exact wp_v2Call1 hsub h13 fun tl m14 h14 =>
          wp_v2Call1 hsub h14 fun it1 m15 h15 =>
            wp_v2Call1 hsub h15 fun cs1 m16 h16 =>
              wp_v2Call1 hsub h16 fun nc1 m17 h17 =>
                hJ (it1, cs1, nc1, ()) m17 h17)
      (fun hn2 => by
        have hn2' : reqNtypes ≠ 2#64 := hn2; rw [ite_eq_right hn2'] at h13
        exact hJ (0#64, nilV, 0#64, ()) m13 h13)

/-- Full CPS total-safety spec for `lk_sf_v4_add_big_inductive_budget` (`req_ntypes = 1#64`). -/
@[expose] def lkSfV4AddBigSpec (Γc : Env) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tc_ctx, rt, pool, env, decl, out_err, ()) m Q _ =>
    v2Call1 Γc "lk_v4_ind_run_core" [i64, i64, i64, i64, i64, i64] i32
      (tc_ctx, rt, pool, env, decl, 1#64, ()) (fun rc => v2AdRetErr out_err rc Q) m

/-- Compiled FrameCalc WP for `lk_sf_v4_add_big_inductive_budget` (`XPost := False`, `0` leaks). -/
theorem lk_sf_v4_add_big_inductive_budget_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkSfV4AddBigSpec Γc xs m Q X →
      Func.wp Γ lk_sf_v4_add_big_inductive_budget.body xs m Q X := by
  rintro ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV4AddBigSpec] at h
  unfold Func.wp lk_sf_v4_add_big_inductive_budget; dsimp only [Fn.body]
  exact wp_v2Call1 hsub h fun rc _ hrc => wp_v4AdRetErr hrc

/-- Full CPS total-safety spec for `lk_sf_v4_add_mut2_inductive_budget` (`req_ntypes = 2#64`). -/
@[expose] def lkSfV4AddMut2Spec (Γc : Env) : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tc_ctx, rt, pool, env, decl, out_err, ()) m Q _ =>
    v2Call1 Γc "lk_v4_ind_run_core" [i64, i64, i64, i64, i64, i64] i32
      (tc_ctx, rt, pool, env, decl, 2#64, ()) (fun rc => v2AdRetErr out_err rc Q) m

/-- Compiled FrameCalc WP for `lk_sf_v4_add_mut2_inductive_budget` (`XPost := False`, `0` leaks). -/
theorem lk_sf_v4_add_mut2_inductive_budget_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkSfV4AddMut2Spec Γc xs m Q X →
      Func.wp Γ lk_sf_v4_add_mut2_inductive_budget.body xs m Q X := by
  rintro ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV4AddMut2Spec] at h
  unfold Func.wp lk_sf_v4_add_mut2_inductive_budget; dsimp only [Fn.body]
  exact wp_v2Call1 hsub h fun rc _ hrc => wp_v4AdRetErr hrc

/-- Full CPS total-safety spec for unified Stage-4 entrypoint
`lk_sf_v4_add_inductive_budget(tc_ctx, rt, pool, env, decl, out_err)` (`XPost := False`,
`0` leaks):
- Validates non-null `tc_ctx`/`rt`/`env`/`decl`, non-scalar `decl`, `LK_DECL_INDUCT`, safe flag,
  and scalar `nparams`.
- `nt = 1#64`: if `nparams ≤ 16` and `nctors ≤ 64`, delegates fast-path to
  `lk_sf_v3n_add_inductive_budget` (returning immediately on `OK = 0`, `OOM = 15`,
  `ALREADY_DECL = 2`, `DUP_UNIV = 4`); otherwise dispatches to
  `lk_sf_v4_add_big_inductive_budget`.
- `nt = 2#64`: dispatches to `lk_sf_v4_add_mut2_inductive_budget`.
- Otherwise stores `*out_err = 13#32` (if non-null) and returns `13#32`. -/
@[expose] def lkSfV4AddInductiveBudgetSpec (Γc : Env) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tc_ctx, rt, pool, env, decl, out_err, ()) m Q _ =>
    if tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then v2AdRetErr out_err 13#32 Q m
    else v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ()) (fun scD m1 =>
      if scD ≠ 0#32 then v2AdRetErr out_err 13#32 Q m1
      else v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ()) (fun dk m2 =>
        if dk ≠ 6#32 then v2AdRetErr out_err 13#32 Q m2
        else v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ()) (fun iu m3 =>
          if iu ≠ 0#32 then v2AdRetErr out_err 13#32 Q m3
          else v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ()) (fun npb m4 =>
            v2Call1 Γc "lk_is_scalar" [i64] i32 (npb, ()) (fun scN m5 =>
              if scN = 0#32 then v2AdRetErr out_err 13#32 Q m5
              else
                let nparams := npb >>> 1
                v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ()) (fun tys m6 =>
                  v2Call1 Γc "lk_list_len" [i64] i64 (tys, ()) (fun nt m7 =>
                    if nt = 1#64 then
                      v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tys, 0#32, ()) (fun it0 m8 =>
                        v2Call1 Γc "lk_indtype_ctors" [i64] i64 (it0, ()) (fun cs0 m9 =>
                          v2Call1 Γc "lk_list_len" [i64] i64 (cs0, ()) (fun nc0 m10 =>
                            let callBig : Mem 64 → Prop :=
                              v2Call1 Γc "lk_sf_v4_add_big_inductive_budget"
                                [i64, i64, i64, i64, i64, i64] i32
                                (tc_ctx, rt, pool, env, decl, out_err, ())
                                (fun rc => Q (rc, ()))
                            if nparams.ule 16#64 = true ∧ nc0.ule 64#64 = true then
                              v2Call1 Γc "lk_sf_v3n_add_inductive_budget"
                                [i64, i64, i64, i64, i64, i64] i32
                                (tc_ctx, rt, pool, env, decl, out_err, ())
                                (fun rc0 m11 =>
                                  if rc0 = 0#32 ∨ rc0 = 15#32 ∨ rc0 = 2#32 ∨ rc0 = 4#32 then
                                    Q (rc0, ()) m11
                                  else callBig m11) m10
                            else callBig m10) m9) m8) m7
                    else if nt = 2#64 then
                      v2Call1 Γc "lk_sf_v4_add_mut2_inductive_budget"
                        [i64, i64, i64, i64, i64, i64] i32
                        (tc_ctx, rt, pool, env, decl, out_err, ())
                        (fun rc => Q (rc, ())) m7
                    else v2AdRetErr out_err 13#32 Q m7) m6) m5) m4) m3) m2) m1) m

/-- Compiled FrameCalc WP for `lk_sf_v4_add_inductive_budget` under `hsub : v2EnvSub Γc Γ`
(`XPost := False`, `0` leaks, fast-path delegation + big single + 2-type mutual dispatch). -/
theorem lk_sf_v4_add_inductive_budget_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkSfV4AddInductiveBudgetSpec Γc xs m Q X →
      Func.wp Γ lk_sf_v4_add_inductive_budget.body xs m Q X := by
  rintro ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩ m Q X h
  dsimp only [lkSfV4AddInductiveBudgetSpec] at h
  unfold Func.wp lk_sf_v4_add_inductive_budget; dsimp only [Fn.body]
  refine wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err 13#32 Q m')
    (fun _ _ _ hm => wp_v4AdRetErrImm hm) fun _ hErr1 =>
    wp_v2Eq64 (fun h1 => by
        have h1' : tc_ctx = 0#64 := h1; rw [ite_eq_left (Or.inl h1')] at h; exact hErr1 () m h)
      fun htc => wp_v2Eq64 (fun h1 => by
          have h1' : rt = 0#64 := h1
          rw [ite_eq_left (Or.inr (Or.inl h1'))] at h; exact hErr1 () m h)
        fun hrt => wp_v2Eq64 (fun h1 => by
            have h1' : env = 0#64 := h1
            rw [ite_eq_left (Or.inr (Or.inr (Or.inl h1')))] at h; exact hErr1 () m h)
          fun henv => wp_v2Eq64 (fun h1 => by
              have h1' : decl = 0#64 := h1
              rw [ite_eq_left (Or.inr (Or.inr (Or.inr h1')))] at h; exact hErr1 () m h)
            fun hdecl => ?_
  have hnn : ¬ (tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact htc rfl
    · exact hrt rfl
    · exact henv rfl
    · exact hdecl rfl
  rw [ite_eq_right hnn] at h
  refine wp_v2Call1 hsub h fun scD m1 hscD => wp_v2Ne32 (fun h1 => by
      have h1' : scD ≠ 0#32 := h1; rw [ite_eq_left h1'] at hscD; exact hErr1 () m1 hscD)
    fun hsc0 => ?_
  have hsc0' : scD = 0#32 := hsc0; rw [ite_eq_right (Classical.not_not.mpr hsc0')] at hscD
  refine wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err 13#32 Q m')
    (fun _ _ _ hm => wp_v4AdRetErrImm hm) fun _ hErr2 =>
    wp_v2Call1 hsub hscD fun dk m2 hdk => wp_v2Ne32 (fun h1 => by
        have h1' : dk ≠ 6#32 := h1; rw [ite_eq_left h1'] at hdk; exact hErr2 () m2 hdk)
      fun hdk6 => ?_
  have hdk6' : dk = 6#32 := hdk6; rw [ite_eq_right (Classical.not_not.mpr hdk6')] at hdk
  refine wp_v2Call1 hsub hdk fun iu m3 hiu => wp_v2Ne32 (fun h1 => by
      have h1' : iu ≠ 0#32 := h1; rw [ite_eq_left h1'] at hiu; exact hErr2 () m3 hiu)
    fun hiu0 => ?_
  have hiu0' : iu = 0#32 := hiu0; rw [ite_eq_right (Classical.not_not.mpr hiu0')] at hiu
  refine wp_v2Call1 hsub hiu fun npb m4 h4 => wp_v2Call1 hsub h4 fun scN m5 hscN =>
    wp_v2Eq32 (fun h1 => by
        have h1' : scN = 0#32 := h1; rw [ite_eq_left h1'] at hscN; exact wp_v4AdRetErrImm hscN)
      fun hscNn => ?_
  have hscNn' : scN ≠ 0#32 := hscNn; rw [ite_eq_right hscNn'] at hscN
  refine wp_v4Lshr <| wp_v2Call1 hsub hscN fun tys m6 h6 =>
    wp_v2Call1 hsub h6 fun nt m7 h7 => wp_v2Eq64 (fun hnt1 => ?_) (fun hnt1n => ?_)
  · have hnt1' : nt = 1#64 := hnt1; rw [ite_eq_left hnt1'] at h7
    refine wp_v2Call1 hsub h7 fun it0 m8 h8 => wp_v2Call1 hsub h8 fun cs0 m9 h9 =>
      wp_v2Call1 hsub h9 fun nc0 m10 h10 => ?_
    let callBig : Mem 64 → Prop :=
      v2Call1 Γc "lk_sf_v4_add_big_inductive_budget" [i64, i64, i64, i64, i64, i64] i32
        (tc_ctx, rt, pool, env, decl, out_err, ()) (fun rc => Q (rc, ()))
    refine wp_join_group (ts := []) (fun _ m' => callBig m')
      (fun _ _ _ hm => wp_v2Call1 hsub hm fun rc _ hrc => hrc) fun _ hBig =>
      wp_v4Ule64 (fun hnp => wp_v4Ule64 (fun hnc => ?_) (fun hncF => by
          have hncF' : nc0.ule 64#64 = false := hncF
          have hBad : ¬ ((npb >>> 1).ule 16#64 = true ∧ nc0.ule 64#64 = true) := by
            intro h2; rw [hncF'] at h2; cases h2.2
          rw [ite_eq_right hBad] at h10; exact hBig () m10 h10))
        (fun hnpF => by
          have hnpF' : (npb >>> 1).ule 16#64 = false := hnpF
          have hBad : ¬ ((npb >>> 1).ule 16#64 = true ∧ nc0.ule 64#64 = true) := by
            intro h2; rw [hnpF'] at h2; cases h2.1
          rw [ite_eq_right hBad] at h10; exact hBig () m10 h10)
    have hnp' : (npb >>> 1).ule 16#64 = true := hnp
    have hnc' : nc0.ule 64#64 = true := hnc
    rw [ite_eq_left ⟨hnp', hnc'⟩] at h10
    refine wp_v2Call1 hsub h10 fun rc0 m11 h11 =>
      wp_v2Eq32 (fun h0 => by
          have h0' : rc0 = 0#32 := h0
          rw [ite_eq_left (Or.inl h0')] at h11; exact h11)
        fun h0n => wp_v2Eq32 (fun h15 => by
            have h15' : rc0 = 15#32 := h15
            rw [ite_eq_left (Or.inr (Or.inl h15'))] at h11; exact h11)
          fun h15n => wp_v2Eq32 (fun h2 => by
              have h2' : rc0 = 2#32 := h2
              rw [ite_eq_left (Or.inr (Or.inr (Or.inl h2')))] at h11; exact h11)
            fun h2n => wp_v2Eq32 (fun h4 => by
                have h4' : rc0 = 4#32 := h4
                rw [ite_eq_left (Or.inr (Or.inr (Or.inr h4')))] at h11; exact h11)
              fun h4n => ?_
    have hNotFast : ¬ (rc0 = 0#32 ∨ rc0 = 15#32 ∨ rc0 = 2#32 ∨ rc0 = 4#32) := by
      rintro (rfl | rfl | rfl | rfl)
      · exact h0n rfl
      · exact h15n rfl
      · exact h2n rfl
      · exact h4n rfl
    rw [ite_eq_right hNotFast] at h11
    exact hBig () m11 h11
  · have hnt1n' : nt ≠ 1#64 := hnt1n; rw [ite_eq_right hnt1n'] at h7
    refine wp_v2Eq64 (fun hnt2 => by
        have hnt2' : nt = 2#64 := hnt2; rw [ite_eq_left hnt2'] at h7
        exact wp_v2Call1 hsub h7 fun rc _ hrc => hrc)
      (fun hnt2n => by
        have hnt2n' : nt ≠ 2#64 := hnt2n; rw [ite_eq_right hnt2n'] at h7
        exact wp_v4AdRetErrImm h7)

/-! ## 3. Honest Conjunctive Bridge to `MR 156` & `78`-fn `lkSfV4IndMod` Certification -/

/-- Honest 1:1 conjunctive soundness bridge pairing compiled Stage-4 dispatch & core WPs with
`MR 156`'s `v4Mut2Ind_wfStd3CastB_model_and_consistent`.

Explicit preconditions (listed 1:1):
1. `hsub : v2EnvSub Γc Γ`: callee environment containment for `lk_sf_v4_add_inductive_budget` and
   `lk_v4_ind_run_core`.
2. `hWpTop : lkSfV4AddInductiveBudgetSpec Γc ...`: CPS precondition for compiled
   `lk_sf_v4_add_inductive_budget`.
3. `hWpCore : lkV4IndRunCoreSpec Γc ...`: CPS precondition for compiled `lk_v4_ind_run_core` at
   `req_ntypes = 2#64`.
4. `hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc`: well-formed base environment.
5. `hSpec : V4Mut2IndSpecOk (fun k => k ≤ 8) budSub env decl it0 it1 u0 u1 numNested isUnsafe`
   `okInd`: `MR 156` 2-type mutual inductive specification on the abstract `VInductDecl`.
6. `hStd : RespectsStdHooks (.induct decl)`: standard prelude hook discipline.
7. `hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩`: `False : Prop` in `env`.

Concludes compiled `Func.wp` (`XPost := False`) for both `lk_sf_v4_add_inductive_budget` and
`lk_v4_ind_run_core`, clamped budget bounds (`[1, 512]` & `[1, 1073741823]`), and `MR 156`'s
`InductWFB`, `WFStd3CastB`, `EnvModel boundedHierarchy8` (+ `DefEqSubtermOk`, `HasAllStdHooks`,
`DefEqSemHasType`, `OneCtorProjSem`), `False`-consistency (`HasTypeCastB` and `HasTypeB`), and
exact `I_0`, `I_1`, `I_0.rec`, `I_1.rec` constant installation. -/
theorem lk_sf_v4_add_inductive_budget_mr156_sound
    {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {tc_ctx rt pool envPtr declPtr out_err mrd fuel : BitVec 64}
    {mTop mCore : Mem 64} {QTop QCore : Post [i32]}
    (hWpTop : lkSfV4AddInductiveBudgetSpec Γc
      (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) mTop QTop (fun _ _ _ _ => False))
    (hWpCore : lkV4IndRunCoreSpec Γc
      (tc_ctx, rt, pool, envPtr, declPtr, 2#64, ()) mCore QCore (fun _ _ _ _ => False))
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {decl : VInductDecl} {it0 it1 : VInductType} {u0 u1 : VLevel}
    {numNested : Nat} {isUnsafe : Bool} {okInd : List Nat → Prop}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hSpec : V4Mut2IndSpecOk (fun k => k ≤ 8) budSub env decl it0 it1 u0 u1
      numNested isUnsafe okInd)
    (hStd : RespectsStdHooks (.induct decl))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub decl okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud decl okInd
    let env' := decl.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct decl) I np ni nf nrecs curIdx
    Func.wp Γ lk_sf_v4_add_inductive_budget.body
      (tc_ctx, rt, pool, envPtr, declPtr, out_err, ()) mTop QTop (fun _ _ _ _ => False) ∧
    Func.wp Γ lk_v4_ind_run_core.body
      (tc_ctx, rt, pool, envPtr, declPtr, 2#64, ()) mCore QCore (fun _ _ _ _ => False) ∧
    (1 ≤ (lkSfV4IndClampMrd mrd).toNat ∧ (lkSfV4IndClampMrd mrd).toNat ≤ 512 ∧
     1 ≤ (lkSfV4IndClampFuel fuel).toNat ∧ (lkSfV4IndClampFuel fuel).toNat ≤ 1073741823) ∧
    InductWFB (fun k => k ≤ 8) budSub env decl okInd ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 budSub' env' M ∧
      HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
      OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
    (¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    (¬ ∃ t, HasTypeB (fun k => k ≤ 8) bud' env' 0 (fun _ => 0) [] t
      (.const stdFalseName [])) ∧
    env'.constants it0.name = some ⟨decl.uvars, v4Mut2IndTypeExpr decl it0 u0⟩ ∧
    env'.constants it1.name = some ⟨decl.uvars, v4Mut2IndTypeExpr decl it1 u1⟩ ∧
    env'.constants it0.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr 0 it0⟩ ∧
    env'.constants it1.name.mkRec = some ⟨decl.recUvars, decl.recTypeExpr 1 it1⟩ := by
  have hExecTop := lk_sf_v4_add_inductive_budget_wp hsub _ _ _ _ hWpTop
  have hExecCore := lk_v4_ind_run_core_wp hsub _ _ _ _ hWpCore
  have hBnd := lk_sf_v4_ind_clamp_bounds mrd fuel
  obtain ⟨hInd, hWf', hMod, hConsC, hConsB, hI0, hI1, hR0, hR1⟩ :=
    v4Mut2Ind_wfStd3CastB_model_and_consistent hwf hSpec hStd hFalse
  exact ⟨hExecTop, hExecCore, hBnd, hInd, hWf', hMod, hConsC, hConsB, hI0, hI1, hR0, hR1⟩

/-- Certifies `lkSfV4IndMod` (`78` functions from `SimpleInductV4.lean`): well-formed, acyclic,
duplicate-free, and contains all `8` compiled Stage-4 V4 functions verified across
`UnivV4Mutual2IndWpPos` and `UnivV4Mutual2IndWpTop`. -/
theorem lkSfV4IndMod_verified_gates_mem :
    lkSfV4IndMod.fns.length = 78 ∧
    (∀ f ∈ lkSfV4IndMod.fns, f.Wf) ∧
    lkSfV4IndMod.checkAcyclicTrie = true ∧
    (lkSfV4IndMod.fns.map Fn.name).Nodup ∧
    lk_v4_ind_has_any_occ ∈ lkSfV4IndMod.fns ∧
    lk_v4_ind_is_valid_app_i ∈ lkSfV4IndMod.fns ∧
    lk_v4_ind_check_positivity ∈ lkSfV4IndMod.fns ∧
    lk_v4_ind_destroy ∈ lkSfV4IndMod.fns ∧
    lk_v4_ind_run_core ∈ lkSfV4IndMod.fns ∧
    lk_sf_v4_add_big_inductive_budget ∈ lkSfV4IndMod.fns ∧
    lk_sf_v4_add_mut2_inductive_budget ∈ lkSfV4IndMod.fns ∧
    lk_sf_v4_add_inductive_budget ∈ lkSfV4IndMod.fns := by
  have hMemCore : ∀ f ∈ lkSfV4IndCoreSrc_fns, f ∈ lkSfV4IndMod.fns := fun f hf =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf)))
  have hMemEntry : ∀ f ∈ lkSfV4IndEntrySrc_fns, f ∈ lkSfV4IndMod.fns := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ hf)
  refine ⟨by t_kernel_rfl, lkSfV4Ind_fns_wf, lkSfV4IndMod_checkAcyclic,
    lkSfV4Ind_names_nodup,
    hMemCore _ (by simp [lkSfV4IndCoreSrc_fns, lkSfV4IndHelperSrc_fns]),
    hMemCore _ (by simp [lkSfV4IndCoreSrc_fns, lkSfV4IndHelperSrc_fns]),
    hMemCore _ (by simp [lkSfV4IndCoreSrc_fns, lkSfV4IndHelperSrc_fns]),
    hMemCore _ (by simp [lkSfV4IndCoreSrc_fns, lkSfV4IndCheckTypesSrc_fns]),
    hMemEntry _ (by simp [lkSfV4IndEntrySrc_fns]),
    hMemEntry _ (by simp [lkSfV4IndEntrySrc_fns]),
    hMemEntry _ (by simp [lkSfV4IndEntrySrc_fns]),
    hMemEntry _ (by simp [lkSfV4IndEntrySrc_fns])⟩

end

#assert_std3 v4DecOptField

#assert_std3 v4IndDestroyRbLoop
#assert_std3 v4DecOptArrSlot
#assert_std3 v4IndDestroyTypesLoop
#assert_std3 v4IndDestroyAfterRb
#assert_std3 lkV4IndDestroySpec
#assert_std3 lkV4IndDestroySpec_mono
#assert_std3 lk_v4_ind_destroy_wp
#assert_std3 v4NonNullCount
#assert_std3 v4TypesLive
#assert_std3 lk_v4_ind_destroy_atomic_rollback_zero_leak
#assert_std3 lkSfV4IndClampMrd
#assert_std3 lkSfV4IndClampFuel
#assert_std3 lk_sf_v4_ind_clamp_bounds
#assert_std3 v4RunCoreFin
#assert_std3 v4RunCoreStage6
#assert_std3 v4RunCoreStage5
#assert_std3 v4RunCoreStage4
#assert_std3 v4RunCoreStage3
#assert_std3 v4RunCoreStage2
#assert_std3 v4RunCorePipeline
#assert_std3 v4RunCoreInitSt
#assert_std3 lkV4IndRunCoreSpec
#assert_std3 lk_v4_ind_run_core_wp
#assert_std3 lkSfV4AddBigSpec
#assert_std3 lk_sf_v4_add_big_inductive_budget_wp
#assert_std3 lkSfV4AddMut2Spec
#assert_std3 lk_sf_v4_add_mut2_inductive_budget_wp
#assert_std3 lkSfV4AddInductiveBudgetSpec
#assert_std3 lk_sf_v4_add_inductive_budget_wp
#assert_std3 lk_sf_v4_add_inductive_budget_mr156_sound
#assert_std3 lkSfV4IndMod_verified_gates_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV4Mutual2IndWpTop
