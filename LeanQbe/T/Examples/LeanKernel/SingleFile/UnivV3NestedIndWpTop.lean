/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpGates
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndSem
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeBudget
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3OpaqueBridgeTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundChecks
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
# Stage-4 V3 Nested-Inductive Top-Level Compiled WPs & `MR 141`/`MR 154` Bridges

Arch-free (`0` ISA imports), `<= std3`, total-memory-safety (`XPost := False`, `0` leaks) compiled
FrameCalc WPs and end-to-end semantic bridges for `SimpleInductV3Nested.lean` (`MR 151`):

1. **`lk_v3n_destroy_wp`** & **`lk_v3n_destroy_atomic_rollback_zero_leak`**: compiled `Func.wp`
   (`XPost := False`) proving reverse LIFO `lk_env_erase` rollback on `do_rollback ≠ 0`
   (`erased ↦ erased ++ [nm]`), `lk_dec` decrement of all `18` `LkNestedIndSt` extension slots
   (`motives[0..2]`, `majors[0..2]`, `rec_names[1..2]`, `lst_app..list_nm`; `leaked + 1 ↦ leaked`
   for each non-null pointer), and `lk_v2_ind_destroy(nst, 0u)` (`baseLive ↦ 0`), genuinely
   stepping a stateful invariant `Inv : Nat → List (BitVec 64) → Mem 64 → Prop` from
   `Inv (v3nNonNullCount extVals + baseLive) [] m` to
   `Inv 0 (if doRb ≠ 0#32 then added.reverse else []) m'`.
2. **`lk_sf_v3n_add_inductive_budget_wp`**: compiled `Func.wp` (`XPost := False`) for the Phase-2
   nested-inductive entrypoint under `v2EnvSub Γc Γ` and `lkSfV3nAddInductiveBudgetSpec Γc`
   (Phase-1 fast-path, pre-checks, `5672`-byte `LkNestedIndSt` alloc, `MR 154` `max_rec_depth`/
   `fuel` clamping, `lctx`/`ngen` OOM cleanup, `6`-stage pipeline, commit vs. rollback).
3. **`lk_sf_v3n_add_inductive_budget_clamped_8MiB_bounds`**: links the exact clamping of
   `lk_sf_v3n_add_inductive_budget` to `MR 154`'s `8 MiB` stack decoupling (`rdCap = 128`,
   `fuel ≤ 65536`).
4. **`lk_v3n_canon_list_array_match_mr141`** & **`lk_sf_v3n_add_inductive_budget_mr141_sound`**:
   pure arity/shape match from `LkEnvHasCanonArray` to `v3ListIndDecl`/`v3ArrayIndDecl`, plus a
   conjunctive packaging theorem combining compiled `lk_sf_v3n_add_inductive_budget` `Func.wp`
   execution (`hWp`), `MR 154` clamping bounds for arbitrary `(mrd, fuel)`, and `MR 141`'s
   `v3ElimNestedDecl_wfStd3CastB_model_and_consistent` under explicit semantic premises (`hwf`,
   `hNested : v3NestedIndWFB ...`, `hStd`, `hFalse`).
5. **`lkSfV3NestedIndMod_verified_gates_mem`**: certifies `53`-function module well-formedness,
   acyclicity, name uniqueness, and membership of all `7` verified C0 functions.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpTop

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Core.Abstract Core.Spec Env.Spec Env.ProofsEnv
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open SimpleInductV3Nested UnivArenaTotalSafetyWpBase UnivV2Std3GateWpEnv
open UnivTcFullCicBase UnivTcBudgetStepSoundBase UnivTcBudgetStepSoundTop
open UnivTcStackFuelSoundBase UnivTcStackFuelSoundTop
open UnivV3NestedIndWpGates UnivV3NestedIndWpCanon UnivV3NestedIndSem
open UnivV3OpaqueBridgeBudget UnivV3OpaqueBridgeTop
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundChecks UnivV2SimpleIndSoundTop
open scoped LeanQbe.T.FC

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Riscv64"
  if !arch.isEmpty then
    throwError "UnivV3NestedIndWpTop must be arch-free, found ISA imports: {arch}"

public section

/-! ## 1. Compiled `Func.wp` for `lk_v3n_destroy` (Atomic Rollback & `0` Leaks) -/

/-- Conditional `lk_dec` of array slot `*(nst + baseOff + i * 8)`. -/
@[expose] def v3nDecOptArrSlot (Γc : Env) (nst rt baseOff i : BitVec 64) (Q : Mem 64 → Prop)
    (m : Mem 64) : Prop :=
  v2Rd64 (nst + baseOff + i * 8#64) (fun v m1 =>
    if v ≠ 0#64 then v2Call Γc "lk_dec" [i64, i64] [i32] (rt, v, ()) (fun _ => Q) m1
    else Q m1) m

/-- `0..2` loop in `lk_v3n_destroy` freeing `nst->motives[i]` and `nst->majors[i]`. -/
@[expose] def v3nDestroyMotivesLoop (Γc : Env) (nst rt : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => ¬ (i.ult 3#64 = true) ∧ Q m
  | n + 1, i, m =>
      if i.ult 3#64 = true then
        v3nDecOptArrSlot Γc nst rt 5056#64 i
          (v3nDecOptArrSlot Γc nst rt 5080#64 i
            (v3nDestroyMotivesLoop Γc nst rt Q n (i + 1#64))) m
      else Q m

/-- Post-rollback cleanup tail for `lk_v3n_destroy`: frees `motives[0..2]`, `majors[0..2]`,
all `12` extension pointer fields, and delegates to `lk_v2_ind_destroy(nst, 0u)`. -/
@[expose] def v3nDestroyAfterRb (Γc : Env) (nst rt : BitVec 64) (Q : Post []) (m : Mem 64) :
    Prop :=
  ∃ n, v3nDestroyMotivesLoop Γc nst rt
    (v2IndDecOptField Γc nst rt 5040#64 <|
     v2IndDecOptField Γc nst rt 5048#64 <|
     v2IndDecOptField Γc nst rt 5024#64 <|
     v2IndDecOptField Γc nst rt 5016#64 <|
     v2IndDecOptField Γc nst rt 5008#64 <|
     v2IndDecOptField Γc nst rt 5000#64 <|
     v2IndDecOptField Γc nst rt 4992#64 <|
     v2IndDecOptField Γc nst rt 4984#64 <|
     v2IndDecOptField Γc nst rt 4976#64 <|
     v2IndDecOptField Γc nst rt 4968#64 <|
     v2IndDecOptField Γc nst rt 4960#64 <|
     v2IndDecOptField Γc nst rt 4952#64 <|
     v2Call0 Γc "lk_v2_ind_destroy" [i64, i32] (nst, 0#32, ()) (Q ())) n 0#64 m

/-- Full CPS total-safety spec for `lk_v3n_destroy(nst, do_rollback)` (`XPost := False`,
`0` leaks, reverse LIFO rollback when `do_rollback ≠ 0#32`). -/
@[expose] def lkV3nDestroySpec (Γc : Env) : Spec [i64, i32] [] :=
  fun (nst, do_rb, ()) m Q _ =>
    v2Rd64 nst (fun rt =>
      let afterRb := v3nDestroyAfterRb Γc nst rt Q
      if do_rb ≠ 0#32 then
        v2Rd64 (nst + 256#64) (fun na m0 => ∃ n, v2IndDestroyRollbackLoop Γc nst rt afterRb n na m0)
      else afterRb) m

private theorem v3nDecOptField_mono {Γc : Env} {st rt off : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {m : Mem 64} (h : v2IndDecOptField Γc st rt off k1 m) (hi : ∀ m', k1 m' → k2 m') :
    v2IndDecOptField Γc st rt off k2 m :=
  v2Rd64_mono h fun v _ hv => by
    by_cases hne : v ≠ 0#64
    · rw [ite_eq_left hne] at hv ⊢; exact v2Call_mono hv fun _ m' hm' => hi m' hm'
    · rw [ite_eq_right hne] at hv ⊢; exact hi _ hv

private theorem v3nDecOptArrSlot_mono {Γc : Env} {nst rt baseOff i : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (h : v3nDecOptArrSlot Γc nst rt baseOff i k1 m)
    (hi : ∀ m', k1 m' → k2 m') : v3nDecOptArrSlot Γc nst rt baseOff i k2 m :=
  v2Rd64_mono h fun v _ hv => by
    by_cases hne : v ≠ 0#64
    · rw [ite_eq_left hne] at hv ⊢; exact v2Call_mono hv fun _ m' hm' => hi m' hm'
    · rw [ite_eq_right hne] at hv ⊢; exact hi _ hv

private theorem v3nDestroyMotivesLoop_mono {Γc : Env} {nst rt : BitVec 64}
    {k1 k2 : Mem 64 → Prop} {n : Nat} {i : BitVec 64} {m : Mem 64}
    (h : v3nDestroyMotivesLoop Γc nst rt k1 n i m) (hi : ∀ m', k1 m' → k2 m') :
    v3nDestroyMotivesLoop Γc nst rt k2 n i m := by
  induction n generalizing i m with
  | zero => exact ⟨h.1, hi m h.2⟩
  | succ n ih =>
    dsimp only [v3nDestroyMotivesLoop] at h ⊢
    by_cases hlt : i.ult 3#64 = true
    · rw [ite_eq_left hlt] at h ⊢
      exact v3nDecOptArrSlot_mono h fun m1 h1 =>
        v3nDecOptArrSlot_mono h1 fun m2 h2 => ih h2
    · rw [ite_eq_right hlt] at h ⊢; exact hi m h

private theorem v3nDestroyRbLoop_mono {Γc : Env} {st rt : BitVec 64} {k1 k2 : Mem 64 → Prop}
    {n : Nat} {k : BitVec 64} {m : Mem 64}
    (h : v2IndDestroyRollbackLoop Γc st rt k1 n k m) (hi : ∀ m', k1 m' → k2 m') :
    v2IndDestroyRollbackLoop Γc st rt k2 n k m := by
  induction n generalizing k m with
  | zero => exact ⟨h.1, hi m h.2⟩
  | succ n ih =>
    dsimp only [v2IndDestroyRollbackLoop] at h ⊢
    by_cases hlt : (0#64 : BitVec 64).ult k = true
    · rw [ite_eq_left hlt] at h ⊢
      exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
        v2Rd64_mono h2 fun _ _ h3 => v2Call_mono h3 fun _ _ h4 => ih h4
    · rw [ite_eq_right hlt] at h ⊢; exact hi m h

/-- `lkV3nDestroySpec` is monotone in its postcondition and ignores exceptions. -/
theorem lkV3nDestroySpec_mono (Γc : Env) : V3nSpecMono (lkV3nDestroySpec Γc) := by
  rintro ⟨nst, do_rb, ⟨⟩⟩ m Q1 Q2 _ _ h hi
  have hAfter : ∀ rt m1, v3nDestroyAfterRb Γc nst rt Q1 m1 → v3nDestroyAfterRb Γc nst rt Q2 m1 :=
    fun rt m1 ⟨n, hn⟩ => ⟨n, v3nDestroyMotivesLoop_mono hn fun m2 h2 =>
      v3nDecOptField_mono h2 fun _ h3 => v3nDecOptField_mono h3 fun _ h4 =>
      v3nDecOptField_mono h4 fun _ h5 => v3nDecOptField_mono h5 fun _ h6 =>
      v3nDecOptField_mono h6 fun _ h7 => v3nDecOptField_mono h7 fun _ h8 =>
      v3nDecOptField_mono h8 fun _ h9 => v3nDecOptField_mono h9 fun _ h10 =>
      v3nDecOptField_mono h10 fun _ h11 => v3nDecOptField_mono h11 fun _ h12 =>
      v3nDecOptField_mono h12 fun _ h13 => v3nDecOptField_mono h13 fun _ h14 =>
      v2Call_mono h14 fun _ m' hq => hi () m' hq⟩
  refine v2Rd64_mono h fun rt _ h0 => ?_
  by_cases hrb : do_rb ≠ 0#32
  · rw [ite_eq_left hrb] at h0 ⊢
    exact v2Rd64_mono h0 fun _ _ ⟨n, hn⟩ => ⟨n, v3nDestroyRbLoop_mono hn (hAfter rt)⟩
  · rw [ite_eq_right hrb] at h0 ⊢; exact hAfter rt _ h0

private theorem wp_v3nDecOptField {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {st rt off : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hpre : v2IndDecOptField Γc st rt off k' m)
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

private theorem wp_v3nDecOptArrSlot {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {nst rt baseOff i : BitVec 64} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hpre : v3nDecOptArrSlot Γc nst rt baseOff i k' m)
    (hcont : ∀ (J : Cont []) m1, k' m1 → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m1) :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js =>
      v2Add (.var nst) (.imm baseOff) fun p =>
        .let_ { sig := [i64, i64], code := .mul i64, args := (.var i, .imm 8#64, ()) } fun o =>
          v2Add (.var p.1) (.var o.1) fun a => .load i64 (.var a.1) fun v =>
            v2Cmp .ne (.var v) (.imm 0#64)
              (v2Add (.var nst) (.imm baseOff) fun p2 =>
                .let_ { sig := [i64, i64], code := .mul i64,
                        args := (.var i, .imm 8#64, ()) } fun o2 =>
                  v2Add (.var p2.1) (.var o2.1) fun a2 => .load i64 (.var a2.1) fun v2 =>
                    .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var v2, ()) fun _ =>
                      .jump Js.1 ())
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

private theorem wp_v3nSext {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val.signExtend 64, ())) m) :
    wp Γ Q X (.let_ { sig := [i32], code := .sext 32 64, args := (a, ()) } k) m := by
  rw [wp_let_sext_eq]; exact hk

private theorem wp_v3nDecOptArrImm {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {rs : List Ty}
    {nst rt baseOff off : BitVec 64} {idx : BitVec 32}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hpre : v2IndDecOptField Γc nst rt off k' m)
    (hOff : baseOff + idx.signExtend 64 * 8#64 = off := by decide)
    (hcont : ∀ (J : Cont []) m1, k' m1 → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m1) :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js =>
      v2Add (.var nst) (.imm baseOff) fun p =>
        .let_ { sig := [i32], code := .sext 32 64, args := (.imm idx, ()) } fun s =>
          .let_ { sig := [i64, i64], code := .mul i64,
                  args := (.var s.1, .imm 8#64, ()) } fun o =>
            v2Add (.var p.1) (.var o.1) fun a => .load i64 (.var a.1) fun v =>
              v2Cmp .ne (.var v) (.imm 0#64)
                (v2Add (.var nst) (.imm baseOff) fun p2 =>
                  .let_ { sig := [i32], code := .sext 32 64, args := (.imm idx, ()) } fun s2 =>
                    .let_ { sig := [i64, i64], code := .mul i64,
                            args := (.var s2.1, .imm 8#64, ()) } fun o2 =>
                      v2Add (.var p2.1) (.var o2.1) fun a2 => .load i64 (.var a2.1) fun v2 =>
                        .call (as := [i64, i64]) (bs := [i32]) "lk_dec" (.var rt, .var v2, ())
                          fun _ => .jump Js.1 ())
                (.jump Js.1 ())) m := by
  rcases hpre with ⟨v, R, hm, hv⟩
  have hAddr : nst + baseOff + idx.signExtend 64 * 8#64 = nst + off := by
    rw [BitVec.add_assoc, hOff]
  refine wp_join_group (ts := []) (fun _ m1 => k' m1) (fun J _ m1 hm1 => hcont J m1 hm1)
    fun _ hJ => wp_v2Add <| wp_v3nSext <| wp_v2Mul <| wp_v2Add <| wp_load_cell64 (hAddr ▸ hm) <|
      wp_v2Ne64 (fun hne => by
          have hne' : v ≠ 0#64 := hne; rw [ite_eq_left hne'] at hv
          exact wp_v2Add <| wp_v3nSext <| wp_v2Mul <| wp_v2Add <| wp_load_cell64 (hAddr ▸ hm) <|
            wp_v2Call hsub hv fun _ m1 hm1 => hJ () m1 hm1)
        (fun h0 => by
          have h0' : v = 0#64 := h0
          rw [ite_eq_right (Classical.not_not.mpr h0')] at hv; exact hJ () m hv)

private theorem wp_v3nWr64ArrImm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {nst baseOff off : BitVec 64} {idx : BitVec 32} {v : Arg Val i64} {k : Expr Val Cont rs}
    {P : Mem 64 → Prop} (h : v2Wr64 (nst + off) v.val P m)
    (hOff : baseOff + idx.signExtend 64 * 8#64 = off := by decide)
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Add (.var nst) (.imm baseOff) fun p =>
      .let_ { sig := [i32], code := .sext 32 64, args := (.imm idx, ()) } fun s =>
        .let_ { sig := [i64, i64], code := .mul i64, args := (.var s.1, .imm 8#64, ()) } fun o =>
          v2Add (.var p.1) (.var o.1) fun a => .store v (.var a.1) k) m := by
  have hAddr : nst + baseOff + idx.signExtend 64 * 8#64 = nst + off := by
    rw [BitVec.add_assoc, hOff]
  exact wp_v2Add <| wp_v3nSext <| wp_v2Mul <| wp_v2Add <| wp_v2Wr64 (hAddr ▸ h) hk

/-- Compiled FrameCalc WP for `lk_v3n_destroy(nst, do_rollback)` (`XPost := False`, `0` leaks). -/
theorem lk_v3n_destroy_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkV3nDestroySpec Γc xs m Q X →
      Func.wp Γ lk_v3n_destroy.body xs m Q X := by
  dsimp [lk_v3n_destroy]; rintro ⟨nst, do_rb, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v3n_destroy_body; dsimp only [lkV3nDestroySpec] at h
  refine wp_v2Rd64 h fun rt h0 => ?_
  let afterRb := v3nDestroyAfterRb Γc nst rt Q
  refine wp_join_group (ts := []) (fun _ m1 => afterRb m1) ?_ ?_
  · rintro _ ⟨⟩ m1 ⟨n0, hn0⟩
    let tail : Mem 64 → Prop :=
      v2IndDecOptField Γc nst rt 5040#64 <| v2IndDecOptField Γc nst rt 5048#64 <|
      v2IndDecOptField Γc nst rt 5024#64 <| v2IndDecOptField Γc nst rt 5016#64 <|
      v2IndDecOptField Γc nst rt 5008#64 <| v2IndDecOptField Γc nst rt 5000#64 <|
      v2IndDecOptField Γc nst rt 4992#64 <| v2IndDecOptField Γc nst rt 4984#64 <|
      v2IndDecOptField Γc nst rt 4976#64 <| v2IndDecOptField Γc nst rt 4968#64 <|
      v2IndDecOptField Γc nst rt 4960#64 <| v2IndDecOptField Γc nst rt 4952#64 <|
      v2Call0 Γc "lk_v2_ind_destroy" [i64, i32] (nst, 0#32, ()) (Q ())
    refine wp_loop_group (ts := [i64])
      (fun n xs ml => v3nDestroyMotivesLoop Γc nst rt tail n xs.1 ml)
      ?_ (fun _ hJ => hJ n0 (0#64, ()) m1 hn0)
    intro _ n ⟨i, ⟨⟩⟩ ml ih hL
    have hStep :
        (∃ n', n' < n ∧ i.ult 3#64 = true ∧
          v3nDecOptArrSlot Γc nst rt 5056#64 i
            (v3nDecOptArrSlot Γc nst rt 5080#64 i
              (v3nDestroyMotivesLoop Γc nst rt tail n' (i + 1#64))) ml) ∨
        (i.ult 3#64 = false ∧ tail ml) := by
      cases n with
      | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hL.1, hL.2⟩
      | succ n' =>
        dsimp only [v3nDestroyMotivesLoop] at hL
        by_cases hc : i.ult 3#64 = true
        · rw [ite_eq_left hc] at hL; exact Or.inl ⟨n', Nat.lt_succ_self _, hc, hL⟩
        · rw [ite_eq_right hc] at hL; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hL⟩
    refine wp_v2Ult64i (fun hlt => ?_) (fun hge => ?_)
    · rcases hStep with ⟨n', hltN, _, hB⟩ | ⟨hbad, _⟩
      · exact wp_v3nDecOptArrSlot hsub hB fun _ _ h1 =>
          wp_v3nDecOptArrSlot hsub h1 fun _ ml' h2 =>
            wp_v2Add <| ih n' (i + 1#64, ()) ml' hltN h2
      · have hlt' : i.ult 3#64 = true := hlt; rw [hlt'] at hbad; cases hbad
    · rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, ht⟩
      · have hge' : i.ult 3#64 = false := hge; rw [hbad] at hge'; cases hge'
      · dsimp only [tail] at ht
        refine wp_v3nDecOptArrImm hsub ht (baseOff := 5032#64) (idx := 1#32) (by decide)
          fun _ _ h1 =>
          wp_v3nDecOptArrImm hsub h1 (baseOff := 5032#64) (idx := 2#32) (by decide)
          fun _ _ h2 => wp_v3nDecOptField hsub h2 fun _ _ h3 =>
          wp_v3nDecOptField hsub h3 fun _ _ h4 => ?_
        refine wp_v3nDecOptField hsub h4 fun _ _ h5 => wp_v3nDecOptField hsub h5 fun _ _ h6 =>
          wp_v3nDecOptField hsub h6 fun _ _ h7 => wp_v3nDecOptField hsub h7 fun _ _ h8 => ?_
        exact wp_v3nDecOptField hsub h8 fun _ _ h9 => wp_v3nDecOptField hsub h9 fun _ _ h10 =>
          wp_v3nDecOptField hsub h10 fun _ _ h11 => wp_v3nDecOptField hsub h11 fun _ _ h12 =>
          wp_v2Call0 hsub h12 fun _ hq => hq
  · intro _ hAfter
    refine wp_v2Ne32 (fun hrb => ?_) (fun hrb0 => by
        have hrb0' : do_rb = 0#32 := hrb0
        rw [ite_eq_right (Classical.not_not.mpr hrb0')] at h0; exact hAfter () m h0)
    have hrb' : do_rb ≠ 0#32 := hrb; rw [ite_eq_left hrb'] at h0
    refine wp_v2Rd64_off h0 fun na ⟨n0, hn0⟩ =>
      wp_loop_group (ts := [i64])
        (fun n xs ml => v2IndDestroyRollbackLoop Γc nst rt afterRb n xs.1 ml)
        ?_ (fun _ hJ => hJ n0 (na, ()) m hn0)
    intro _ n ⟨k, ⟨⟩⟩ ml ih hL
    have hStep :
        (∃ n', n' < n ∧ (0#64 : BitVec 64).ult k = true ∧
          v2Rd64 (nst + 8#64) (fun pool =>
            v2Rd64 (nst + 16#64) (fun env =>
              v2Rd64 (nst + 1040#64 + (k - 1#64) * 8#64) (fun nm =>
                v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, env, nm, ())
                  (fun _ => v2IndDestroyRollbackLoop Γc nst rt afterRb n' (k - 1#64))))) ml) ∨
        ((0#64 : BitVec 64).ult k = false ∧ afterRb ml) := by
      cases n with
      | zero => exact Or.inr ⟨Bool.eq_false_iff.mpr hL.1, hL.2⟩
      | succ n' =>
        dsimp only [v2IndDestroyRollbackLoop] at hL
        by_cases hc : (0#64 : BitVec 64).ult k = true
        · rw [ite_eq_left hc] at hL; exact Or.inl ⟨n', Nat.lt_succ_self _, hc, hL⟩
        · rw [ite_eq_right hc] at hL; exact Or.inr ⟨Bool.eq_false_iff.mpr hc, hL⟩
    refine wp_v2Ugt64 (fun hgt => ?_) (fun hle => ?_)
    · rcases hStep with ⟨n', hlt, _, hB⟩ | ⟨hbad, _⟩
      · exact wp_v2Sub <| wp_v2Rd64_off hB fun pool h1 => wp_v2Rd64_off h1 fun env h2 =>
          wp_v2Rd64_arr h2 fun nm h3 => wp_v2Call hsub h3 fun _ ml' hN =>
            ih n' (k - 1#64, ()) ml' hlt hN
      · have hgt' : (0#64 : BitVec 64).ult k = true := hgt; rw [hgt'] at hbad; cases hbad
    · rcases hStep with ⟨_, _, hbad, _⟩ | ⟨_, ha⟩
      · have hle' : (0#64 : BitVec 64).ult k = false := hle; rw [hbad] at hle'; cases hle'
      · exact hAfter () ml ha

/-- Exact count of non-null handles in a list of optional C0 object pointers. -/
@[expose] def v3nNonNullCount (xs : List (BitVec 64)) : Nat :=
  (xs.filter (fun p => decide (p ≠ 0#64))).length

/-- Exact list of the `18` `LkNestedIndSt` extension pointer offsets drained by `lk_v3n_destroy`
(in exact C0 release order: `motives[0], majors[0], motives[1], majors[1], motives[2], majors[2]`,
followed by `rec_names[1..2]`, `lst_app..list_nm`). -/
@[expose] def v3nExtHandleOffsets : List (BitVec 64) :=
  [ 5056#64, 5080#64, 5064#64, 5088#64, 5072#64, 5096#64
  , 5040#64, 5048#64, 5024#64, 5016#64, 5008#64, 5000#64
  , 4992#64, 4984#64, 4976#64, 4968#64, 4960#64, 4952#64 ]

private theorem v3nExtHandleOffsets_len : v3nExtHandleOffsets.length = 18 := rfl

private theorem v3nNonNullCount_drop_step {xs : List (BitVec 64)} {j : Nat} (hj : j < xs.length) :
    v3nNonNullCount (xs.drop j) =
      (if xs[j] ≠ 0#64 then v3nNonNullCount (xs.drop (j + 1)) + 1
       else v3nNonNullCount (xs.drop (j + 1))) := by
  unfold v3nNonNullCount
  rw [List.drop_eq_getElem_cons hj, List.filter_cons]
  by_cases hne : xs[j] ≠ 0#64
  · rw [ite_eq_left hne, ite_eq_left (decide_eq_true hne), List.length_cons]
  · rw [ite_eq_right hne, ite_eq_right (by simp [hne])]

/-- Stateful atomic rollback + `leaked = 0` ownership-drain theorem for compiled `lk_v3n_destroy`:
parameterized by a stateful invariant `Inv : Nat → List (BitVec 64) → Mem 64 → Prop` tracking live
allocations `leaked` and erased-name log `erased`. Starting from
`Inv (v3nNonNullCount extVals + baseLive) [] m`, stepping compiled `lk_v3n_destroy.body` via
- `hErase`: `(leaked, erased) ↦ (leaked, erased ++ [nm])` for each rollback erasure,
- `hDec`: `(leaked + 1, erased) ↦ (leaked, erased)` for each non-null extension handle `p ≠ 0#64`,
- `hBase`: `(baseLive, erased) ↦ (0, erased)` for `lk_v2_ind_destroy(nst, 0#32)`,
genuinely derives `Inv 0 (if doRb ≠ 0#32 then added.reverse else []) m'` with `XPost := False`. -/
theorem lk_v3n_destroy_atomic_rollback_zero_leak {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {nst rt pool env : BitVec 64} {doRb : BitVec 32}
    {added : List (BitVec 64)} {extVals : List (BitVec 64)} {baseLive : Nat}
    {m : Mem 64} {Inv : Nat → List (BitVec 64) → Mem 64 → Prop}
    (hLenA : added.length < 2 ^ 64)
    (hLenE : extVals.length = 18)
    (hRt : ∀ leaked erased m', Inv leaked erased m' → ∃ F, (cell64 nst rt ⋆ F) m')
    (hPool : ∀ leaked erased m', Inv leaked erased m' → ∃ F, (cell64 (nst + 8#64) pool ⋆ F) m')
    (hEnv : ∀ leaked erased m', Inv leaked erased m' → ∃ F, (cell64 (nst + 16#64) env ⋆ F) m')
    (hNa : ∀ leaked erased m', Inv leaked erased m' →
      ∃ F, (cell64 (nst + 256#64) (BitVec.ofNat 64 added.length) ⋆ F) m')
    (hAdded : ∀ leaked erased m', Inv leaked erased m' →
      ∀ (j : Nat) (hj : j < added.length),
        ∃ F, (cell64 (nst + 1040#64 + BitVec.ofNat 64 j * 8#64) added[j] ⋆ F) m')
    (hExt : ∀ leaked erased m', Inv leaked erased m' →
      ∀ (j : Nat) (hj : j < 18),
        ∃ F, (cell64 (nst + v3nExtHandleOffsets[j]'(by rw [v3nExtHandleOffsets_len]; exact hj))
          (extVals[j]'(by omega)) ⋆ F) m')
    (hErase : ∀ leaked erased nm m' k,
      erased.length < added.length →
      Inv leaked erased m' →
      (∀ m'', Inv leaked (erased ++ [nm]) m'' → k m'') →
      v2Call Γc "lk_env_erase" [i64, i64, i64, i64] [i32] (rt, pool, env, nm, ())
        (fun _ => k) m')
    (hDec : ∀ leaked erased p m' k, p ≠ 0#64 →
      Inv (leaked + 1) erased m' →
      (∀ m'', Inv leaked erased m'' → k m'') →
      v2Call Γc "lk_dec" [i64, i64] [i32] (rt, p, ()) (fun _ => k) m')
    (hBase : ∀ erased m' k,
      Inv baseLive erased m' →
      (∀ m'', Inv 0 erased m'' → k m'') →
      v2Call0 Γc "lk_v2_ind_destroy" [i64, i32] (nst, 0#32, ()) k m')
    (hInit : Inv (v3nNonNullCount extVals + baseLive) [] m) :
    Func.wp Γ lk_v3n_destroy.body (nst, doRb, ()) m
      (fun _ m' => Inv 0 (if doRb ≠ 0#32 then added.reverse else []) m')
      (fun _ _ _ _ => False) := by
  let erasedFinal : List (BitVec 64) := if doRb ≠ 0#32 then added.reverse else []
  let Qpost : Post [] := fun _ m' => Inv 0 erasedFinal m'
  have hStepOpt : ∀ (j : Nat) (hj : j < 18) (mCur : Mem 64) (K : Mem 64 → Prop),
      Inv (v3nNonNullCount (extVals.drop j) + baseLive) erasedFinal mCur →
      (∀ mNext, Inv (v3nNonNullCount (extVals.drop (j + 1)) + baseLive) erasedFinal mNext →
        K mNext) →
      v2IndDecOptField Γc nst rt
        (v3nExtHandleOffsets[j]'(by rw [v3nExtHandleOffsets_len]; exact hj)) K mCur := by
    intro j hj mCur K hInv hK
    obtain ⟨F, hF⟩ := hExt _ _ _ hInv j hj
    refine ⟨extVals[j]'(by omega), F, hF, ?_⟩
    dsimp only
    have hCnt := v3nNonNullCount_drop_step (xs := extVals) (j := j) (by omega)
    by_cases hne : extVals[j]'(by omega) ≠ 0#64
    · rw [ite_eq_left hne]
      rw [ite_eq_left hne] at hCnt
      have hInv' : Inv ((v3nNonNullCount (extVals.drop (j + 1)) + baseLive) + 1)
          erasedFinal mCur := by
        have hArith : v3nNonNullCount (extVals.drop j) + baseLive =
            (v3nNonNullCount (extVals.drop (j + 1)) + baseLive) + 1 := by omega
        exact hArith ▸ hInv
      exact hDec _ _ _ _ K hne hInv' hK
    · rw [ite_eq_right hne]
      rw [ite_eq_right hne] at hCnt
      exact hK mCur (hCnt ▸ hInv)
  have hStepArr : ∀ (j : Nat) (hj : j < 18) (bOff idx : BitVec 64)
      (hOff : bOff + idx * 8#64 =
        v3nExtHandleOffsets[j]'(by rw [v3nExtHandleOffsets_len]; exact hj))
      (mCur : Mem 64) (K : Mem 64 → Prop),
      Inv (v3nNonNullCount (extVals.drop j) + baseLive) erasedFinal mCur →
      (∀ mNext, Inv (v3nNonNullCount (extVals.drop (j + 1)) + baseLive) erasedFinal mNext →
        K mNext) →
      v3nDecOptArrSlot Γc nst rt bOff idx K mCur := by
    intro j hj bOff idx hOff mCur K hInv hK
    obtain ⟨F, hF⟩ := hExt _ _ _ hInv j hj
    have hAddr : nst + bOff + idx * 8#64 =
        nst + v3nExtHandleOffsets[j]'(by rw [v3nExtHandleOffsets_len]; exact hj) := by
      rw [BitVec.add_assoc, hOff]
    refine ⟨extVals[j]'(by omega), F, hAddr ▸ hF, ?_⟩
    dsimp only
    have hCnt := v3nNonNullCount_drop_step (xs := extVals) (j := j) (by omega)
    by_cases hne : extVals[j]'(by omega) ≠ 0#64
    · rw [ite_eq_left hne]
      rw [ite_eq_left hne] at hCnt
      have hInv' : Inv ((v3nNonNullCount (extVals.drop (j + 1)) + baseLive) + 1)
          erasedFinal mCur := by
        have hArith : v3nNonNullCount (extVals.drop j) + baseLive =
            (v3nNonNullCount (extVals.drop (j + 1)) + baseLive) + 1 := by omega
        exact hArith ▸ hInv
      exact hDec _ _ _ _ K hne hInv' hK
    · rw [ite_eq_right hne]
      rw [ite_eq_right hne] at hCnt
      exact hK mCur (hCnt ▸ hInv)
  have hAfter : ∀ m1, Inv (v3nNonNullCount extVals + baseLive) erasedFinal m1 →
      v3nDestroyAfterRb Γc nst rt Qpost m1 := by
    intro m1 hInv0
    have hInvD0 : Inv (v3nNonNullCount (extVals.drop 0) + baseLive) erasedFinal m1 := by
      simpa using hInv0
    refine ⟨3, ?_⟩
    dsimp only [v3nDestroyMotivesLoop]; rw [ite_eq_left (by decide)]
    refine hStepArr 0 (by decide) 5056#64 0#64 (by decide) _ _ hInvD0 fun _ h1 =>
      hStepArr 1 (by decide) 5080#64 0#64 (by decide) _ _ h1 fun _ h2 => ?_
    change v3nDestroyMotivesLoop Γc nst rt _ 2 1#64 _
    dsimp only [v3nDestroyMotivesLoop]; rw [ite_eq_left (by decide)]
    refine hStepArr 2 (by decide) 5056#64 1#64 (by decide) _ _ h2 fun _ h3 =>
      hStepArr 3 (by decide) 5080#64 1#64 (by decide) _ _ h3 fun _ h4 => ?_
    change v3nDestroyMotivesLoop Γc nst rt _ 1 2#64 _
    dsimp only [v3nDestroyMotivesLoop]; rw [ite_eq_left (by decide)]
    refine hStepArr 4 (by decide) 5056#64 2#64 (by decide) _ _ h4 fun _ h5 =>
      hStepArr 5 (by decide) 5080#64 2#64 (by decide) _ _ h5 fun _ h6 =>
      ⟨by decide, ?_⟩
    refine hStepOpt 6 (by decide) _ _ h6 fun _ h7 =>
      hStepOpt 7 (by decide) _ _ h7 fun _ h8 =>
      hStepOpt 8 (by decide) _ _ h8 fun _ h9 =>
      hStepOpt 9 (by decide) _ _ h9 fun _ h10 =>
      hStepOpt 10 (by decide) _ _ h10 fun _ h11 =>
      hStepOpt 11 (by decide) _ _ h11 fun _ h12 =>
      hStepOpt 12 (by decide) _ _ h12 fun _ h13 =>
      hStepOpt 13 (by decide) _ _ h13 fun _ h14 =>
      hStepOpt 14 (by decide) _ _ h14 fun _ h15 =>
      hStepOpt 15 (by decide) _ _ h15 fun _ h16 =>
      hStepOpt 16 (by decide) _ _ h16 fun _ h17 =>
      hStepOpt 17 (by decide) _ _ h17 fun m18 h18 => ?_
    have hBaseInv : Inv baseLive erasedFinal m18 := by
      have hDrop18 : extVals.drop 18 = [] := List.drop_eq_nil_of_le (by omega)
      simpa [hDrop18, v3nNonNullCount] using h18
    exact hBase erasedFinal m18 (Qpost ()) hBaseInv fun _ h0 => h0
  refine lk_v3n_destroy_wp hsub _ _ Qpost _ ?_
  obtain ⟨Frt, hFrt⟩ := hRt _ _ _ hInit
  refine ⟨rt, Frt, hFrt, ?_⟩
  dsimp only
  by_cases hrb : doRb ≠ 0#32
  · rw [ite_eq_left hrb]
    have hEf : erasedFinal = added.reverse := ite_eq_left hrb
    obtain ⟨Fna, hFna⟩ := hNa _ _ _ hInit
    refine ⟨BitVec.ofNat 64 added.length, Fna, hFna, added.length, ?_⟩
    have hRbLoop : ∀ (n : Nat) (hn : n ≤ added.length) (mCur : Mem 64),
        Inv (v3nNonNullCount extVals + baseLive) (added.drop n).reverse mCur →
        v2IndDestroyRollbackLoop Γc nst rt (v3nDestroyAfterRb Γc nst rt Qpost)
          n (BitVec.ofNat 64 n) mCur := by
      intro n
      induction n with
      | zero =>
        intro _ mCur hInvZ
        exact ⟨by decide, hAfter mCur (by simpa [hEf] using hInvZ)⟩
      | succ n ih =>
        intro hn mCur hInvS
        have hlt64 : n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hn hLenA
        have hPos : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (n + 1)) = true := by
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod,
            Nat.mod_eq_of_lt hlt64, decide_eq_true_eq]
          omega
        have hSub : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hlt64)]
          omega
        dsimp only [v2IndDestroyRollbackLoop]; rw [ite_eq_left hPos, hSub]
        obtain ⟨Fp, hFp⟩ := hPool _ _ _ hInvS
        obtain ⟨Fe, hFe⟩ := hEnv _ _ _ hInvS
        obtain ⟨Fa, hFa⟩ := hAdded _ _ _ hInvS n (by omega)
        refine ⟨pool, Fp, hFp, env, Fe, hFe, added[n]'(by omega), Fa, hFa,
          hErase _ _ _ _ _ (by simp; omega) hInvS fun mNext hInvN =>
            ih (Nat.le_of_succ_le hn) mNext ?_⟩
        have hDropStep : (added.drop (n + 1)).reverse ++ [added[n]'(by omega)] =
            (added.drop n).reverse := by
          rw [List.drop_eq_getElem_cons (by omega : n < added.length), List.reverse_cons]
        exact hDropStep ▸ hInvN
    exact hRbLoop added.length (Nat.le_refl _) m
      (by simpa [List.drop_length] using hInit)
  · rw [ite_eq_right hrb]
    have hEf : erasedFinal = [] := ite_eq_right hrb
    exact hAfter m (hEf.symm ▸ hInit)

/-! ## 2. Compiled `Func.wp` for `lk_sf_v3n_add_inductive_budget` (`XPost := False`, `0` Leaks) -/

/-- Finalize step of `lk_sf_v3n_add_inductive_budget`: on `rc = 0`, marks clean induct block and
calls `lk_v3n_destroy(nst, 0u)`; on `rc ≠ 0`, calls `lk_v3n_destroy(nst, 1u)` (atomic rollback),
then `*out_err = rc; return rc`. -/
@[expose] def v3nAdFin (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (mF : Mem 64) : Prop :=
  if rc = 0#32 then
    v2Rd64 (nst + 8#64) (fun p1 =>
      v2Rd64 (nst + 256#64) (fun nadd =>
        v2Call Γc "lk_env_update_clean_induct_block" [i64, i64, i64, i64, i64] [i32]
          (rt, p1, env, nst + 1040#64, nadd, ()) (fun _ mU =>
            v2Call0 Γc "lk_v3n_destroy" [i64, i32] (nst, 0#32, ())
              (v2AdRetErr out_err 0#32 Q) mU))) mF
  else
    v2Call0 Γc "lk_v3n_destroy" [i64, i32] (nst, 1#32, ())
      (v2AdRetErr out_err rc Q) mF

/-- Stage `6/6` continuation (`lk_v3n_declare_and_check_recs`). -/
@[expose] def v3nAdStage6 (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v3n_declare_and_check_recs" [i64] i32 (nst, ())
    (v3nAdFin Γc nst rt env out_err Q) m
  else v3nAdFin Γc nst rt env out_err Q rc m

/-- Stage `5/6` continuation (`lk_v3n_declare_ind_ctors`). -/
@[expose] def v3nAdStage5 (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v3n_declare_ind_ctors" [i64] i32 (nst, ())
    (v3nAdStage6 Γc nst rt env out_err Q) m
  else v3nAdStage6 Γc nst rt env out_err Q rc m

/-- Stage `4/6` continuation (`lk_v3n_check_ctors`, verifying canonical `List`/`Array` + strict
positivity via `lk_v3n_classify_field`). -/
@[expose] def v3nAdStage4 (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v3n_check_ctors" [i64] i32 (nst, ())
    (v3nAdStage5 Γc nst rt env out_err Q) m
  else v3nAdStage5 Γc nst rt env out_err Q rc m

/-- Stage `3/6` continuation (`lk_v3n_init_containers`). -/
@[expose] def v3nAdStage3 (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v3n_init_containers" [i64] i32 (nst, ())
    (v3nAdStage4 Γc nst rt env out_err Q) m
  else v3nAdStage4 Γc nst rt env out_err Q rc m

/-- Stage `2/6` continuation (`lk_v2_ind_check_flags_and_elim`). -/
@[expose] def v3nAdStage2 (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (rc : BitVec 32) (m : Mem 64) : Prop :=
  if rc = 0#32 then v2Call1 Γc "lk_v2_ind_check_flags_and_elim" [i64] i32 (nst, ())
    (v3nAdStage3 Γc nst rt env out_err Q) m
  else v3nAdStage3 Γc nst rt env out_err Q rc m

/-- Full `6`-stage checking/declaration/finalize pipeline of `lk_sf_v3n_add_inductive_budget`. -/
@[expose] def v3nAdPipeline (Γc : Env) (nst rt env out_err : BitVec 64) (Q : Post [i32])
    (m : Mem 64) : Prop :=
  v2Call1 Γc "lk_v2_ind_check_type" [i64] i32 (nst, ())
    (v3nAdStage2 Γc nst rt env out_err Q) m

/-- Zero-initialization of the `23` `LkNestedIndSt` extension fields (`4952..5096`, `5648..5668`),
followed by `lk_lctx_init`, `lk_ngen_init_kernel_fresh` (OOM cleanup with `0` leaks), and the
`6`-stage nested-inductive pipeline. -/
@[expose] def v3nAdInitExt (Γc : Env) (nst rt pool env out_err : BitVec 64)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  v2Wr64 (nst + 4952#64) 0#64 (fun m1 =>
  v2Wr64 (nst + 4960#64) 0#64 (fun m2 =>
  v2Wr64 (nst + 4968#64) 0#64 (fun m3 =>
  v2Wr64 (nst + 4976#64) 0#64 (fun m4 =>
  v2Wr64 (nst + 4984#64) 0#64 (fun m5 =>
  v2Wr64 (nst + 4992#64) 0#64 (fun m6 =>
  v2Wr64 (nst + 5000#64) 0#64 (fun m7 =>
  v2Wr64 (nst + 5008#64) 0#64 (fun m8 =>
  v2Wr64 (nst + 5016#64) 0#64 (fun m9 =>
  v2Wr64 (nst + 5024#64) 0#64 (fun m10 =>
  v2Wr64 (nst + 5032#64) 0#64 (fun m11 =>
  v2Wr64 (nst + 5040#64) 0#64 (fun m12 =>
  v2Wr64 (nst + 5048#64) 0#64 (fun m13 =>
  v2Wr64 (nst + 5056#64) 0#64 (fun m14 =>
  v2Wr64 (nst + 5064#64) 0#64 (fun m15 =>
  v2Wr64 (nst + 5072#64) 0#64 (fun m16 =>
  v2Wr64 (nst + 5080#64) 0#64 (fun m17 =>
  v2Wr64 (nst + 5088#64) 0#64 (fun m18 =>
  v2Wr64 (nst + 5096#64) 0#64 (fun m19 =>
  v2Wr64 (nst + 5648#64) 0#64 (fun m20 =>
  v2Wr64 (nst + 5656#64) 0#64 (fun m21 =>
  v2Wr32 (nst + 5664#64) 0#32 (fun m22 =>
  v2Wr32 (nst + 5668#64) 0#32 (fun m23 =>
  v2Call0 Γc "lk_lctx_init" [i64, i64] (nst + 168#64, pool, ()) (fun m24 =>
  v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, nst + 192#64, ()) (fun ok m25 =>
    if ok = 0#32 then
      v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, nst + 168#64, ()) (fun m26 =>
      v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, nst, ())
        (v2AdRetErr out_err 15#32 Q) m26) m25
    else
      v3nAdPipeline Γc nst rt env out_err Q m25) m24) m23) m22) m21) m20) m19) m18) m17) m16) m15)
    m14) m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

/-- Second half of `LkSimpleIndSt` initialization inside `lk_sf_v3n_add_inductive_budget`,
clamping `parent->max_rec_depth` via `lkSfV3IndClampMrd` (`1..128`) and `parent->fuel` via
`lkSfV3IndClampFuel` (`1..65536`), then continuing with `v3nAdInitExt`. -/
@[expose] def v3nAdInitBudget (Γc : Env) (nst tc_ctx rt pool env out_err : BitVec 64)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  v2Wr64 (nst + 208#64) 0#64 (fun m1 =>
  v2Wr64 (nst + 216#64) 0#64 (fun m2 =>
  v2Wr64 (nst + 224#64) 0#64 (fun m3 =>
  v2Wr64 (nst + 232#64) 0#64 (fun m4 =>
  v2Wr64 (nst + 240#64) 0#64 (fun m5 =>
  v2Wr64 (nst + 248#64) 0#64 (fun m6 =>
  v2Wr64 (nst + 256#64) 0#64 (fun m7 =>
  v2Wr64 (nst + 264#64) 0#64 (fun m8 =>
  v2Rd64 (tc_ctx + 16#64) (fun mrd m9 =>
  v2Rd64 (tc_ctx + 24#64) (fun fl m10 =>
  v2Rd64 tc_ctx (fun pst2 m11 =>
  v2Wr64 (nst + 4912#64) pst2 (fun m12 =>
  v2Wr64 (nst + 4920#64) 0#64 (fun m13 =>
  v2Wr64 (nst + 4928#64) (lkSfV3IndClampMrd mrd) (fun m14 =>
  v2Wr64 (nst + 4936#64) (lkSfV3IndClampFuel fl) (fun m15 =>
  v2Wr32 (nst + 4944#64) 0#32 (fun m16 =>
  v2Wr32 (nst + 4948#64) 0#32
    (v3nAdInitExt Γc nst rt pool env out_err Q)
    m16) m15) m14) m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

/-- First half of `LkNestedIndSt.base` field initialization (`0..164`), then `v3nAdInitBudget`. -/
@[expose] def v3nAdInitFields (Γc : Env)
    (nst tc_ctx rt pool env lps np it ct nc out_err : BitVec 64)
    (Q : Post [i32]) (m : Mem 64) : Prop :=
  v2Wr64 nst rt (fun m1 =>
  v2Wr64 (nst + 8#64) pool (fun m2 =>
  v2Wr64 (nst + 16#64) env (fun m3 =>
  v2Rd64 tc_ctx (fun pst1 m3a =>
  v2Wr64 (nst + 24#64) pst1 (fun m4 =>
  v2Rd64 (tc_ctx + 8#64) (fun phk m4a =>
  v2Wr64 (nst + 32#64) phk (fun m5 =>
  v2Wr64 (nst + 40#64) lps (fun m6 =>
  v2Wr64 (nst + 48#64) np (fun m7 =>
  v2Wr64 (nst + 56#64) it (fun m8 =>
  v2Call1 Γc "lk_indtype_name" [i64] i64 (it, ()) (fun inm m9 =>
  v2Wr64 (nst + 64#64) inm (fun m10 =>
  v2Call1 Γc "lk_indtype_type" [i64] i64 (it, ()) (fun oty m11 =>
  v2Wr64 (nst + 72#64) oty (fun m12 =>
  v2Wr64 (nst + 80#64) ct (fun m13 =>
  v2Wr64 (nst + 88#64) nc (fun m14 =>
  v2Wr64 (nst + 96#64) 0#64 (fun m15 =>
  v2Wr64 (nst + 104#64) 0#64 (fun m16 =>
  v2Wr64 (nst + 112#64) 0#64 (fun m17 =>
  v2Wr64 (nst + 120#64) 0#64 (fun m18 =>
  v2Wr64 (nst + 128#64) 0#64 (fun m19 =>
  v2Wr32 (nst + 136#64) 0#32 (fun m20 =>
  v2Wr32 (nst + 140#64) 0#32 (fun m21 =>
  v2Wr32 (nst + 144#64) 0#32 (fun m22 =>
  v2Wr32 (nst + 148#64) 0#32 (fun m23 =>
  v2Wr32 (nst + 152#64) 0#32 (fun m24 =>
  v2Wr32 (nst + 156#64) 0#32 (fun m25 =>
  v2Wr32 (nst + 160#64) 0#32 (fun m26 =>
  v2Wr32 (nst + 164#64) 0#32
    (v3nAdInitBudget Γc nst tc_ctx rt pool env out_err Q)
    m26) m25) m24) m23) m22) m21) m20) m19) m18) m17) m16) m15) m14) m13) m12) m11) m10) m9)
    m8) m7) m6) m5) m4a) m4) m3a) m3) m2) m1) m

/-- Full CPS total-safety spec for `lk_sf_v3n_add_inductive_budget(tc_ctx, rt, pool, env, decl,
out_err)` (`XPost := False`, `0` leaks on every fast-path, pre-check, OOM, commit, and rollback
exit). -/
@[expose] def lkSfV3nAddInductiveBudgetSpec (Γc : Env) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (tc_ctx, rt, pool, env, decl, out_err, ()) m Q _ =>
    v2Call1 Γc "lk_sf_v3_add_inductive_budget" [i64, i64, i64, i64, i64, i64] i32
      (tc_ctx, rt, pool, env, decl, out_err, ()) (fun rc0 m0 =>
        if rc0 = 0#32 ∨ rc0 = 15#32 then Q (rc0, ()) m0
        else if tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64 then
          v2AdRetErr out_err rc0 Q m0
        else
          v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ()) (fun scD m1 =>
            if scD ≠ 0#32 then v2AdRetErr out_err rc0 Q m1
            else
              v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ()) (fun dk m2 =>
                if dk ≠ 6#32 then v2AdRetErr out_err rc0 Q m2
                else
                  v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ()) (fun iu m3 =>
                    if iu ≠ 0#32 then v2AdRetErr out_err rc0 Q m3
                    else
                      v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ()) (fun lps m4 =>
                        v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ()) (fun npb m5 =>
                          v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ()) (fun tys m6 =>
                            v2Call1 Γc "lk_is_scalar" [i64] i32 (npb, ()) (fun scN m7 =>
                              if scN = 0#32 then v2AdRetErr out_err rc0 Q m7
                              else
                                v2Call1 Γc "lk_is_scalar" [i64] i32 (tys, ()) (fun scT m8 =>
                                  if scT ≠ 0#32 then v2AdRetErr out_err rc0 Q m8
                                  else
                                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tys, 1#32, ())
                                      (fun tl m9 =>
                                        v2Call1 Γc "lk_is_scalar" [i64] i32 (tl, ())
                                          (fun scTl m10 =>
                                          if scTl = 0#32 then v2AdRetErr out_err rc0 Q m10
                                          else
                                            let np := npb >>> 1
                                            if (16#64 : BitVec 64).ult np = true then
                                              v2AdRetErr out_err rc0 Q m10
                                            else
                                              v2Call1 Γc "lk_v2_ind_check_dup_lparams" [i64, i64]
                                                i32 (pool, lps, ()) (fun drc m11 =>
                                                  if drc ≠ 0#32 then v2AdRetErr out_err rc0 Q m11
                                                  else
                                                    v2Call1 Γc "lk_ctor_get" [i64, i32] i64
                                                      (tys, 0#32, ()) (fun it m12 =>
                                                        v2Call1 Γc "lk_indtype_ctors" [i64] i64
                                                          (it, ()) (fun ct m13 =>
                                                            v2Call1 Γc "lk_list_len" [i64] i64
                                                              (ct, ()) (fun nc m14 =>
                                                                if nc = 0#64 ∨
                                                                    (60#64 : BitVec 64).ult nc =
                                                                      true
                                                                then v2AdRetErr out_err rc0 Q m14
                                                                else
                                                                  v2Rd64 tc_ctx (fun pst m15 =>
                                                                    if pst = 0#64 then
                                                                      v2AdRetErr out_err rc0 Q m15
                                                                    else
                                                                      v2Call1 Γc "c0_mheap_malloc"
                                                                        [i64, i64] i64
                                                                        (rt, 5672#64, ())
                                                                        (fun nst m16 =>
                                                                          if nst = 0#64 then
                                                                            v2AdRetErr out_err
                                                                              15#32 Q m16
                                                                          else
                                                                            v3nAdInitFields Γc nst
                                                                              tc_ctx rt pool env
                                                                              lps np it ct nc
                                                                              out_err Q m16)
                                                                        m15) m14) m13) m12) m11)
                                            m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m0) m

private theorem wp_v3nAdRetErr {Γ : Env} {Q : Post [i32]} {X : XPost} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64} (h : v2AdRetErr out_err rc Q m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => .ret (Arg.var (t := i32) rc, ())) Blocks.nil)
      (fun Js => v2Cmp .ne (.var out_err) (.imm 0#64)
        (.store (Arg.var (t := i32) rc) (.var out_err) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  dsimp only [v2AdRetErr] at h
  refine wp_join_group (ts := []) (fun _ m1 => Q (rc, ()) m1) (fun _ _ _ hq => hq) fun _ hJ =>
    wp_v2Ne64 (fun hne => by
        have hne' : out_err ≠ 0#64 := hne; rw [ite_eq_left hne'] at h
        exact wp_v2Wr32 h fun m1 h1 => hJ () m1 h1)
      (fun h0 => by
        have h0' : out_err = 0#64 := h0
        rw [ite_eq_right (Classical.not_not.mpr h0')] at h; exact hJ () m h)

private theorem wp_v3nAdRetErrImm {Γ : Env} {Q : Post [i32]} {X : XPost} {out_err : BitVec 64}
    {rc : BitVec 32} {m : Mem 64} (h : v2AdRetErr out_err rc Q m) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => Blocks.cons (fun _ => .ret (Arg.imm (t := i32) rc, ())) Blocks.nil)
      (fun Js => v2Cmp .ne (.var out_err) (.imm 0#64)
        (.store (Arg.imm (t := i32) rc) (.var out_err) (.jump Js.1 ())) (.jump Js.1 ()))) m := by
  dsimp only [v2AdRetErr] at h
  refine wp_join_group (ts := []) (fun _ m1 => Q (rc, ()) m1) (fun _ _ _ hq => hq) fun _ hJ =>
    wp_v2Ne64 (fun hne => by
        have hne' : out_err ≠ 0#64 := hne; rw [ite_eq_left hne'] at h
        exact wp_v2Wr32 h fun m1 h1 => hJ () m1 h1)
      (fun h0 => by
        have h0' : out_err = 0#64 := h0
        rw [ite_eq_right (Classical.not_not.mpr h0')] at h; exact hJ () m h)

private theorem wp_v3nLshr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val >>> (b.val.toNat % 64), ())) m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .lshr i64, args := (a, b, ()) } k) m := by
  rw [wp_let_lshr_eq]; exact hk

/-- Compiled FrameCalc WP for `lk_sf_v3n_add_inductive_budget` under `hsub : v2EnvSub Γc Γ`:
discharges `Func.wp Γ lk_sf_v3n_add_inductive_budget.body xs m Q X` directly from the CPS
precondition `lkSfV3nAddInductiveBudgetSpec Γc xs m Q X` over `Γc`'s callee and `6`-stage
pipeline specs (including `lk_v3n_destroy` on commit/rollback and `c0_mheap_free` on `ngen` OOM),
ignoring `X` (`XPost := False` safety). -/
theorem lk_sf_v3n_add_inductive_budget_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, lkSfV3nAddInductiveBudgetSpec Γc xs m Q X →
      Func.wp Γ lk_sf_v3n_add_inductive_budget.body xs m Q X := by
  dsimp [lk_sf_v3n_add_inductive_budget]
  rintro ⟨tc_ctx, rt, pool, env, decl, out_err, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v3n_add_inductive_budget_body
  dsimp only [lkSfV3nAddInductiveBudgetSpec] at h
  refine wp_v2Call1 hsub h fun rc0 m0 h0 => ?_
  refine wp_v2Eq32 (fun hEq0 => by
      have hEq0' : rc0 = 0#32 := hEq0
      rw [ite_eq_left (Or.inl hEq0')] at h0; exact h0)
    (fun hNe0 => wp_v2Eq32 (fun hEq15 => by
        have hEq15' : rc0 = 15#32 := hEq15
        rw [ite_eq_left (Or.inr hEq15')] at h0; exact h0)
      fun hNe15 => ?_)
  have hNotFast : ¬ (rc0 = 0#32 ∨ rc0 = 15#32) := by
    rintro (rfl | rfl)
    · exact hNe0 rfl
    · exact hNe15 rfl
  rw [ite_eq_right hNotFast] at h0
  refine wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err rc0 Q m')
    (fun _ _ _ hm => wp_v3nAdRetErr hm) fun _ hErr1 => ?_
  refine wp_v2Eq64 (fun hZ => by
      have hZ' : tc_ctx = 0#64 := hZ; rw [ite_eq_left (Or.inl hZ')] at h0; exact hErr1 () m0 h0)
    (fun htc => wp_v2Eq64 (fun hZ => by
        have hZ' : rt = 0#64 := hZ
        rw [ite_eq_left (Or.inr (Or.inl hZ'))] at h0; exact hErr1 () m0 h0)
      (fun hrt => wp_v2Eq64 (fun hZ => by
          have hZ' : env = 0#64 := hZ
          rw [ite_eq_left (Or.inr (Or.inr (Or.inl hZ')))] at h0; exact hErr1 () m0 h0)
        (fun henv => wp_v2Eq64 (fun hZ => by
            have hZ' : decl = 0#64 := hZ
            rw [ite_eq_left (Or.inr (Or.inr (Or.inr hZ')))] at h0; exact hErr1 () m0 h0)
          fun hdecl => ?_)))
  have hnn : ¬ (tc_ctx = 0#64 ∨ rt = 0#64 ∨ env = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl)
    · exact htc rfl
    · exact hrt rfl
    · exact henv rfl
    · exact hdecl rfl
  rw [ite_eq_right hnn] at h0
  refine wp_v2Call1 hsub h0 fun scD m1 hscD => wp_v2Ne32 (fun h1 => by
      have h1' : scD ≠ 0#32 := h1; rw [ite_eq_left h1'] at hscD; exact hErr1 () m1 hscD)
    fun hsc0 => ?_
  have hsc0' : scD = 0#32 := hsc0; rw [ite_eq_right (Classical.not_not.mpr hsc0')] at hscD
  refine wp_v2Call1 hsub hscD fun dk m2 hdk => wp_v2Ne32 (fun h1 => by
      have h1' : dk ≠ 6#32 := h1; rw [ite_eq_left h1'] at hdk; exact hErr1 () m2 hdk)
    fun hdk6 => ?_
  have hdk6' : dk = 6#32 := hdk6; rw [ite_eq_right (Classical.not_not.mpr hdk6')] at hdk
  refine wp_v2Call1 hsub hdk fun iu m3 hiu => wp_v2Ne32 (fun h1 => by
      have h1' : iu ≠ 0#32 := h1; rw [ite_eq_left h1'] at hiu; exact hErr1 () m3 hiu)
    fun hiu0 => ?_
  have hiu0' : iu = 0#32 := hiu0; rw [ite_eq_right (Classical.not_not.mpr hiu0')] at hiu
  refine wp_v2Call1 hsub hiu fun lps m4 h4 => wp_v2Call1 hsub h4 fun npb m5 h5 =>
    wp_v2Call1 hsub h5 fun tys m6 h6 =>
      wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err rc0 Q m')
        (fun _ _ _ hm => wp_v3nAdRetErr hm) fun _ hErr2 =>
      wp_v2Call1 hsub h6 fun scN m7 hscN => wp_v2Eq32 (fun h1 => by
          have h1' : scN = 0#32 := h1; rw [ite_eq_left h1'] at hscN; exact hErr2 () m7 hscN)
        fun hscNn => ?_
  have hscNn' : scN ≠ 0#32 := hscNn; rw [ite_eq_right hscNn'] at hscN
  refine wp_v2Call1 hsub hscN fun scT m8 hscT => wp_v2Ne32 (fun h1 => by
      have h1' : scT ≠ 0#32 := h1; rw [ite_eq_left h1'] at hscT; exact hErr2 () m8 hscT)
    fun hscT0 => ?_
  have hscT0' : scT = 0#32 := hscT0; rw [ite_eq_right (Classical.not_not.mpr hscT0')] at hscT
  refine wp_v2Call1 hsub hscT fun tl m9 h9 => wp_v2Call1 hsub h9 fun scTl m10 hscTl =>
    wp_v2Eq32 (fun h1 => by
        have h1' : scTl = 0#32 := h1; rw [ite_eq_left h1'] at hscTl; exact hErr2 () m10 hscTl)
      fun hscTln => ?_
  have hscTln' : scTl ≠ 0#32 := hscTln; rw [ite_eq_right hscTln'] at hscTl
  refine wp_v3nLshr <|
    wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err rc0 Q m')
      (fun _ _ _ hm => wp_v3nAdRetErr hm) fun _ hErr3 =>
    wp_v2Ugt64 (fun h1 => by
        have h1' : (16#64 : BitVec 64).ult (npb >>> 1) = true := h1
        rw [ite_eq_left h1'] at hscTl; exact hErr3 () m10 hscTl) fun hle16 => ?_
  have hle16' : (16#64 : BitVec 64).ult (npb >>> 1) = false := hle16
  rw [ite_eq_right (by simp [hle16'])] at hscTl
  refine wp_v2Call1 hsub hscTl fun drc m11 hdrc => wp_v2Ne32 (fun h1 => by
      have h1' : drc ≠ 0#32 := h1; rw [ite_eq_left h1'] at hdrc; exact hErr3 () m11 hdrc)
    fun hdrc0 => ?_
  have hdrc0' : drc = 0#32 := hdrc0; rw [ite_eq_right (Classical.not_not.mpr hdrc0')] at hdrc
  refine wp_v2Call1 hsub hdrc fun it m12 h12 => wp_v2Call1 hsub h12 fun ct m13 h13 =>
    wp_v2Call1 hsub h13 fun nc m14 h14 =>
    wp_join_group (ts := []) (fun _ m' => v2AdRetErr out_err rc0 Q m')
      (fun _ _ _ hm => wp_v3nAdRetErr hm) fun _ hErr4 =>
    wp_v2Eq64 (fun h1 => by
        have h1' : nc = 0#64 := h1
        rw [ite_eq_left (Or.inl h1')] at h14; exact hErr4 () m14 h14)
      (fun hncNe => wp_v2Ugt64 (fun h1 => by
          have h1' : (60#64 : BitVec 64).ult nc = true := h1
          rw [ite_eq_left (Or.inr h1')] at h14; exact hErr4 () m14 h14) fun hle60 => ?_)
  have hle60' : (60#64 : BitVec 64).ult nc = false := hle60
  have hncOk : ¬ (nc = 0#64 ∨ (60#64 : BitVec 64).ult nc = true) := by
    rintro (rfl | hbad)
    · exact hncNe rfl
    · rw [hle60'] at hbad; cases hbad
  rw [ite_eq_right hncOk] at h14
  refine wp_v2Rd64 h14 fun pst h15 => wp_v2Eq64 (fun h1 => by
      have h1' : pst = 0#64 := h1; rw [ite_eq_left h1'] at h15; exact wp_v3nAdRetErr h15)
    fun hpstn => ?_
  have hpstn' : pst ≠ 0#64 := hpstn; rw [ite_eq_right hpstn'] at h15
  refine wp_v2Call1 hsub h15 fun nst m16 h16 => wp_v2Eq64 (fun h1 => by
      have h1' : nst = 0#64 := h1; rw [ite_eq_left h1'] at h16; exact wp_v3nAdRetErrImm h16)
    fun hnstn => ?_
  have hnstn' : nst ≠ 0#64 := hnstn; rw [ite_eq_right hnstn'] at h16
  dsimp only [v3nAdInitFields] at h16
  refine wp_v2Wr64 h16 fun m17 h17 => wp_v2Wr64_off h17 fun m18 h18 =>
    wp_v2Wr64_off h18 fun m19 h19 => wp_v2Rd64 h19 fun pst1 h20 =>
    wp_v2Wr64_off h20 fun m21 h21 => wp_v2Rd64_off h21 fun phk h22 =>
    wp_v2Wr64_off h22 fun m23 h23 => wp_v2Wr64_off h23 fun m24 h24 => ?_
  refine wp_v2Wr64_off h24 fun m25 h25 => wp_v2Wr64_off h25 fun m26 h26 =>
    wp_v2Call1 hsub h26 fun inm m27 h27 => wp_v2Wr64_off h27 fun m28 h28 =>
    wp_v2Call1 hsub h28 fun oty m29 h29 => wp_v2Wr64_off h29 fun m30 h30 =>
    wp_v2Wr64_off h30 fun m31 h31 => wp_v2Wr64_off h31 fun m32 h32 => ?_
  refine wp_v2Wr64_off h32 fun m33 h33 => wp_v2Wr64_off h33 fun m34 h34 =>
    wp_v2Wr64_off h34 fun m35 h35 => wp_v2Wr64_off h35 fun m36 h36 =>
    wp_v2Wr64_off h36 fun m37 h37 => wp_v2Wr32_off h37 fun m38 h38 =>
    wp_v2Wr32_off h38 fun m39 h39 => wp_v2Wr32_off h39 fun m40 h40 => ?_
  refine wp_v2Wr32_off h40 fun m41 h41 => wp_v2Wr32_off h41 fun m42 h42 =>
    wp_v2Wr32_off h42 fun m43 h43 => wp_v2Wr32_off h43 fun m44 h44 =>
    wp_v2Wr32_off h44 fun m45 h45 => ?_
  dsimp only [v3nAdInitBudget] at h45
  refine wp_v2Wr64_off h45 fun m46 h46 => wp_v2Wr64_off h46 fun m47 h47 =>
    wp_v2Wr64_off h47 fun m48 h48 => wp_v2Wr64_off h48 fun m49 h49 =>
    wp_v2Wr64_off h49 fun m50 h50 => wp_v2Wr64_off h50 fun m51 h51 =>
    wp_v2Wr64_off h51 fun m52 h52 => wp_v2Wr64_off h52 fun m53 h53 =>
    wp_v2Rd64_off h53 fun mrd h54 => ?_
  refine wp_join_group (ts := [i64]) (fun r mM => r.1 = lkSfV3IndClampMrd mrd ∧ mM = m53) ?_ ?_
  · rintro _ ⟨mrdC, ⟨⟩⟩ m53a ⟨rfl, rfl⟩
    refine wp_v2Rd64_off h54 fun fl h55 => ?_
    refine wp_join_group (ts := [i64])
        (fun r mF => r.1 = (if fl = 0#64 then 256#64 else fl) ∧ mF = m53a) ?_ ?_
    · rintro _ ⟨fl1, ⟨⟩⟩ m53b ⟨rfl, rfl⟩
      refine wp_join_group (ts := [i64]) (fun r mF => r.1 = lkSfV3IndClampFuel fl ∧ mF = m53b) ?_ ?_
      · rintro _ ⟨flC, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        refine wp_v2Rd64 h55 fun pst2 h56 => wp_v2Wr64_off h56 fun _ h57 =>
          wp_v2Wr64_off h57 fun _ h58 => wp_v2Wr64_off h58 fun _ h59 =>
          wp_v2Wr64_off h59 fun _ h60 => wp_v2Wr32_off h60 fun _ h61 =>
          wp_v2Wr32_off h61 fun _ h62 => ?_
        dsimp only [v3nAdInitExt] at h62
        refine wp_v2Wr64_off h62 fun _ h63 => wp_v2Wr64_off h63 fun _ h64 =>
          wp_v2Wr64_off h64 fun _ h65 => wp_v2Wr64_off h65 fun _ h66 =>
          wp_v2Wr64_off h66 fun _ h67 => wp_v2Wr64_off h67 fun _ h68 =>
          wp_v2Wr64_off h68 fun _ h69 => wp_v2Wr64_off h69 fun _ h70 => ?_
        refine wp_v2Wr64_off h70 fun _ h71 => wp_v2Wr64_off h71 fun _ h72 =>
          wp_v3nWr64ArrImm h72 (baseOff := 5032#64) (idx := 0#32) (by decide) fun _ h73 =>
          wp_v3nWr64ArrImm h73 (baseOff := 5032#64) (idx := 1#32) (by decide) fun _ h74 =>
          wp_v3nWr64ArrImm h74 (baseOff := 5032#64) (idx := 2#32) (by decide) fun _ h75 =>
          wp_v3nWr64ArrImm h75 (baseOff := 5056#64) (idx := 0#32) (by decide) fun _ h76 =>
          wp_v3nWr64ArrImm h76 (baseOff := 5056#64) (idx := 1#32) (by decide) fun _ h77 =>
          wp_v3nWr64ArrImm h77 (baseOff := 5056#64) (idx := 2#32) (by decide) fun _ h78 => ?_
        refine wp_v3nWr64ArrImm h78 (baseOff := 5080#64) (idx := 0#32) (by decide) fun _ h79 =>
          wp_v3nWr64ArrImm h79 (baseOff := 5080#64) (idx := 1#32) (by decide) fun _ h80 =>
          wp_v3nWr64ArrImm h80 (baseOff := 5080#64) (idx := 2#32) (by decide) fun _ h81 =>
          wp_v2Wr64_off h81 fun _ h82 => wp_v2Wr64_off h82 fun _ h83 =>
          wp_v2Wr32_off h83 fun _ h84 => wp_v2Wr32_off h84 fun _ h85 =>
          wp_v2Add <| wp_v2Call0 hsub h85 fun _ h86 =>
          wp_v2Add <| wp_v2Call1 hsub h86 fun ok _ hok => ?_
        refine wp_v2Eq32 (fun h1 => by
            have h1' : ok = 0#32 := h1; rw [ite_eq_left h1'] at hok
            exact wp_v2Add <| wp_v2Call0 hsub hok fun _ h87 =>
              wp_v2Call0 hsub h87 fun _ h88 => wp_v3nAdRetErrImm h88) fun hokn => ?_
        have hokn' : ok ≠ 0#32 := hokn; rw [ite_eq_right hokn'] at hok
        dsimp only [v3nAdPipeline] at hok
        refine wp_v2Call1 hsub hok fun rc1 mA0 hA0 =>
          wp_join_group (ts := [i32]) (fun r mA => v3nAdStage3 Γc nst rt env out_err Q r.1 mA)
            (fun _ r mA hA =>
            wp_join_group (ts := [i32]) (fun r mB => v3nAdStage4 Γc nst rt env out_err Q r.1 mB)
              (fun _ r mB hB =>
              wp_join_group (ts := [i32]) (fun r mC => v3nAdStage5 Γc nst rt env out_err Q r.1 mC)
                (fun _ r mC hC =>
                wp_join_group (ts := [i32]) (fun r mD => v3nAdStage6 Γc nst rt env out_err Q r.1 mD)
                  (fun _ r mD hD =>
                  wp_join_group (ts := [i32]) (fun r mE => v3nAdFin Γc nst rt env out_err Q r.1 mE)
                    (fun _ r mE hE =>
                    wp_join_group (ts := []) (fun _ mF => v2AdRetErr out_err r.1 Q mF)
                      (fun _ _ _ hF => wp_v3nAdRetErr hF) fun _ hDone =>
                    wp_v2Eq32 (fun h0 => by
                        dsimp only [v3nAdFin] at hE
                        have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hE
                        exact wp_v2Rd64_off hE fun p1 hE1 => wp_v2Add <|
                          wp_v2Rd64_off hE1 fun nadd hE2 => wp_v2Call hsub hE2 fun _ mE3 hE3 =>
                            wp_v2Call0 hsub hE3 fun mE4 hE4 => hDone () mE4 (h0'.symm ▸ hE4))
                      (fun hn => by
                        dsimp only [v3nAdFin] at hE
                        have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hE
                        exact wp_v2Call0 hsub hE fun mE3 hE3 => hDone () mE3 hE3))
                    fun _ hJ5 => wp_v2Eq32 (fun h0 => by
                        dsimp only [v3nAdStage6] at hD
                        have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hD
                        exact wp_v2Call1 hsub hD fun rc5 mD1 hD1 => hJ5 (rc5, ()) mD1 hD1)
                      (fun hn => by
                        dsimp only [v3nAdStage6] at hD
                        have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hD
                        exact hJ5 r mD hD))
                  fun _ hJ4 => wp_v2Eq32 (fun h0 => by
                      dsimp only [v3nAdStage5] at hC
                      have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hC
                      exact wp_v2Call1 hsub hC fun rc4 mC1 hC1 => hJ4 (rc4, ()) mC1 hC1)
                    (fun hn => by
                      dsimp only [v3nAdStage5] at hC
                      have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hC
                      exact hJ4 r mC hC))
                fun _ hJ3 => wp_v2Eq32 (fun h0 => by
                    dsimp only [v3nAdStage4] at hB
                    have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hB
                    exact wp_v2Call1 hsub hB fun rc3 mB1 hB1 => hJ3 (rc3, ()) mB1 hB1)
                  (fun hn => by
                    dsimp only [v3nAdStage4] at hB
                    have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hB
                    exact hJ3 r mB hB))
              fun _ hJ2 => wp_v2Eq32 (fun h0 => by
                  dsimp only [v3nAdStage3] at hA
                  have h0' : r.1 = 0#32 := h0; rw [ite_eq_left h0'] at hA
                  exact wp_v2Call1 hsub hA fun rc2 mA1 hA1 => hJ2 (rc2, ()) mA1 hA1)
                (fun hn => by
                  dsimp only [v3nAdStage3] at hA
                  have hn' : r.1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hA
                  exact hJ2 r mA hA))
            fun _ hJ1 => wp_v2Eq32 (fun h0 => by
                dsimp only [v3nAdStage2] at hA0
                have h0' : rc1 = 0#32 := h0; rw [ite_eq_left h0'] at hA0
                exact wp_v2Call1 hsub hA0 fun rc2 mA1 hA1 => hJ1 (rc2, ()) mA1 hA1)
              (fun hn => by
                dsimp only [v3nAdStage2] at hA0
                have hn' : rc1 ≠ 0#32 := hn; rw [ite_eq_right hn'] at hA0
                exact hJ1 (rc1, ()) mA0 hA0)
      · intro _ hJ
        exact wp_v2Ugt64 (fun hgt => hJ (65536#64, ()) m53b ⟨by
            have hgt' :
                (65536#64 : BitVec 64).ult (if fl = 0#64 then 256#64 else fl) = true := hgt
            dsimp only [lkSfV3IndClampFuel]
            by_cases hz : fl = 0#64
            · simp [hz] at hgt'
            · rw [ite_eq_right hz] at hgt' ⊢; rw [ite_eq_left hgt'], rfl⟩)
          (fun hle => hJ ((if fl = 0#64 then 256#64 else fl), ()) m53b ⟨by
            have hle' :
                (65536#64 : BitVec 64).ult (if fl = 0#64 then 256#64 else fl) = false := hle
            dsimp only [lkSfV3IndClampFuel]
            by_cases hz : fl = 0#64
            · simp [hz]
            · rw [ite_eq_right hz] at hle' ⊢; simp [hz, hle'], rfl⟩)
    · intro _ hJ
      exact wp_v2Eq64 (fun hz => hJ (256#64, ()) m53a ⟨by
          have hz' : fl = 0#64 := hz; rw [ite_eq_left hz'], rfl⟩)
        (fun hnz => hJ (fl, ()) m53a ⟨by
          have hnz' : fl ≠ 0#64 := hnz; rw [ite_eq_right hnz'], rfl⟩)
  · intro _ hJ
    exact wp_v2Eq64 (fun hz => hJ (128#64, ()) m53 ⟨by
        have hz' : mrd = 0#64 := hz; simp [lkSfV3IndClampMrd, hz'], rfl⟩)
      (fun hnz => wp_v2Ugt64 (fun hgt => hJ (128#64, ()) m53 ⟨by
          have hgt' : (128#64 : BitVec 64).ult mrd = true := hgt
          simp [lkSfV3IndClampMrd, hgt'], rfl⟩)
        (fun hle => hJ (mrd, ()) m53 ⟨by
          have hnz' : mrd ≠ 0#64 := hnz
          have hle' : (128#64 : BitVec 64).ult mrd = false := hle
          simp [lkSfV3IndClampMrd, hnz', hle'], rfl⟩))

/-! ## 3. `MR 154` `8 MiB` Budget Clamping & `MR 141` `WFStd3CastB` + `Sort 0..8` Bridge -/

/-- Exact `MR 154` `8 MiB` stack-decoupling & budget clamping theorem for
`lk_sf_v3n_add_inductive_budget`: every parent `(mrd, fuel)` clamps into `max_rd ∈ [1, 128]`
(always strictly inside `8 MiB` at `ndCap = 64`) and `fuel ∈ [1, 65536]`! -/
theorem lk_sf_v3n_add_inductive_budget_clamped_8MiB_bounds (mrd fuel : BitVec 64) :
    1 ≤ (lkSfV3IndClampMrd mrd).toNat ∧ (lkSfV3IndClampMrd mrd).toNat ≤ 128 ∧
    1 ≤ (lkSfV3IndClampFuel fuel).toNat ∧ (lkSfV3IndClampFuel fuel).toNat ≤ 65536 ∧
    (sfTcNonRecDepth + kStackBudget 0 128 0 6 0) * 2048 ≤ 8388608 ∧
    (sfTcNonRecDepth + kStackBudget 0 128 64 6 0) * 2048 ≤ 8388608 ∧
    8388608 < sfTcSoundBudgetC 0 * (65536 + 1) * 2048 := by
  obtain ⟨hM1, hM2, _, hF1, hF2, _, _, _⟩ :=
    lk_sf_v3_alloc_tc_budget_clamped_budget_bounds mrd fuel
  obtain ⟨_, _, _, h128_0, h128_64, _, _, hLeg65, _⟩ := sfTcStackFuel_8MiB_v3_stage3_bounds
  exact ⟨hM1, hM2, hF1, hF2, h128_0, h128_64, hLeg65⟩

/-- Canonical container shape soundness linking the compiled C0 container gate predicates
(`LkEnvHasCanonList`, `LkEnvHasCanonArray`) to `MR 141`'s canonical `v3ListIndDecl` /
`v3ArrayIndDecl` structure: verifies exact arity (`numParams = 1`, `numIndices = 0`,
`numNested = 0`, `isUnsafe = false`, `2` constructors for `List`, `1` constructor for `Array`)
matching `MR 141`, and rules out any spoofed container (`isUnsafe = true`, wrong `numParams`,
non-zero `numIndices`/`numNested`, or wrong constructor list). -/
theorem lk_v3n_canon_list_array_match_mr141 {H : LkHeapMap} {d : LkDecodeEnvData}
    {arrNm listNm : LkName} (hCanon : LkEnvHasCanonArray H d arrNm listNm) :
    (∃ ivL, LkEnvHasEntry H d listNm (.inductInfo ivL) ∧
      ivL.isUnsafe = false ∧ ivL.numParams = v3ListIndDecl.params.length ∧
      ivL.numIndices = 0 ∧ ivL.numNested = 0 ∧
      ivL.ctors.length = 2) ∧
    (∃ ivA, LkEnvHasEntry H d arrNm (.inductInfo ivA) ∧
      ivA.isUnsafe = false ∧ ivA.numParams = v3ArrayIndDecl.params.length ∧
      ivA.numIndices = 0 ∧ ivA.numNested = 0 ∧
      ivA.ctors.length = 1) := by
  rcases hCanon with ⟨⟨⟨ivL, hLE, hLC⟩, _, _⟩, ⟨ivA, hAE, hAC⟩, _⟩
  refine ⟨⟨ivL, hLE, hLC.1, ?_, hLC.2.2.1, hLC.2.2.2.1, ?_⟩,
    ⟨ivA, hAE, hAC.1, ?_, hAC.2.2.1, hAC.2.2.2.1, ?_⟩⟩
  · rw [hLC.2.1]; rfl
  · rw [hLC.2.2.2.2.2.1]; rfl
  · rw [hAC.2.1]; rfl
  · rw [hAC.2.2.2.2.2.1]; rfl

/-- **Conjunctive Stage-4 Compiled-WP + `MR 154` Budget + `MR 141` Soundness Package** (`0` ISA
imports, `<= std3`, `XPost := False`):
given explicit preconditions
- `hsub : v2EnvSub Γc Γ` and `hWp : lkSfV3nAddInductiveBudgetSpec Γc ...` (over `Γc`'s callee &
  `6`-stage specs),
- arbitrary `(mrd, fuel)` inputs for `lkSfV3IndClampMrd` / `lkSfV3IndClampFuel`, and
- explicit `MR 141` semantic premises `hwf : WFStd3CastB (· ≤ 8) budSub bud env oc`,
  `hNested : v3NestedIndWFB (· ≤ 8) budSub env rawDecl ...`, `hStd : RespectsStdHooks ...`, and
  `hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩`,
conjunctively packages (1) compiled `Func.wp Γ lk_sf_v3n_add_inductive_budget.body ...` with
`XPost := False`, (2) `MR 154` `8 MiB`-safe clamping bounds (`max_rd ∈ [1, 128]`,
`fuel ∈ [1, 65536]`), and (3) `MR 141`'s `v3ElimNestedDecl_wfStd3CastB_model_and_consistent`
(`InductWFB`, `WFStd3CastB (· ≤ 8)`, `EnvModel boundedHierarchy8` + hooks/defeq/one-ctor, and
`Sort 0..8` consistency). Note: this theorem packages the compiled and semantic components
conjunctively; it does not derive `v3NestedIndWFB` from `rc = 0` or take canonical gate premises. -/
theorem lk_sf_v3n_add_inductive_budget_mr141_sound
    {Γ Γc : Env} (hsub : v2EnvSub Γc Γ)
    {tc_ctx rt pool envPtr decl out_err mrd fuel : BitVec 64} {m : Mem 64} {Q : Post [i32]}
    (hWp : lkSfV3nAddInductiveBudgetSpec Γc (tc_ctx, rt, pool, envPtr, decl, out_err, ()) m Q
      (fun _ _ _ _ => False))
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {rawDecl : VInductDecl} {okInd : List Nat → Prop}
    {listNm arrayNm listAuxNm arrayAuxNm : VName} {containerLvl : VLevel} {useArray useList : Bool}
    (hwf : WFStd3CastB (fun k => k ≤ 8) budSub bud env oc)
    (hNested : v3NestedIndWFB (fun k => k ≤ 8) budSub env rawDecl okInd
      listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList)
    (hStd : RespectsStdHooks (.induct
      (v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm containerLvl useArray useList)))
    (hFalse : env.constants stdFalseName = some ⟨0, .sort .zero⟩) :
    let declAux := v3ElimNestedDecl rawDecl listNm arrayNm listAuxNm arrayAuxNm
      containerLvl useArray useList
    let budSub' := addInductBudget (InBound := fun k => k ≤ 8) budSub declAux okInd
    let bud' := addInductBudget (InBound := fun k => k ≤ 8) bud declAux okInd
    let env' := declAux.addInduct env
    let oc' := fun I np ni nf nrecs curIdx =>
      oc I np ni nf nrecs curIdx ∨ DeclOneCtorField (.induct declAux) I np ni nf nrecs curIdx
    Func.wp Γ lk_sf_v3n_add_inductive_budget.body
      (tc_ctx, rt, pool, envPtr, decl, out_err, ()) m Q (fun _ _ _ _ => False) ∧
    (1 ≤ (lkSfV3IndClampMrd mrd).toNat ∧ (lkSfV3IndClampMrd mrd).toNat ≤ 128 ∧
     1 ≤ (lkSfV3IndClampFuel fuel).toNat ∧ (lkSfV3IndClampFuel fuel).toNat ≤ 65536 ∧
     (sfTcNonRecDepth + kStackBudget 0 128 64 6 0) * 2048 ≤ 8388608) ∧
    InductWFB (fun k => k ≤ 8) budSub env declAux okInd ∧
    WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
    (∃ M : ConstInterp boundedHierarchy8,
      EnvModel boundedHierarchy8 bud' env' M ∧ DefEqSubtermOk boundedHierarchy8 budSub' env' M ∧
      HasAllStdHooks boundedHierarchy8 env' M ∧ DefEqSemHasType boundedHierarchy8 bud' env' M ∧
      OneCtorProjSem boundedHierarchy8 bud' env' M oc') ∧
    ¬ ∃ t, HasTypeCastB (fun k => k ≤ 8) bud' env' oc' 0 (fun _ => 0) [] t
      (.const stdFalseName []) := by
  have hExec := lk_sf_v3n_add_inductive_budget_wp hsub _ _ _ _ hWp
  obtain ⟨hM1, hM2, hF1, hF2, _, h8M, _⟩ :=
    lk_sf_v3n_add_inductive_budget_clamped_8MiB_bounds mrd fuel
  obtain ⟨hInd, hWf', hMod, hCons⟩ :=
    v3ElimNestedDecl_wfStd3CastB_model_and_consistent hwf hNested hStd hFalse
  exact ⟨hExec, ⟨hM1, hM2, hF1, hF2, h8M⟩, hInd, hWf', hMod, hCons⟩

/-- Certifies `lkSfV3NestedIndMod` (`53` functions from `SimpleInductV3Nested.lean`): well-formed,
acyclic, duplicate-free, and contains all `7` compiled C0 functions verified across
`UnivV3NestedIndWpGates`, `UnivV3NestedIndWpCanon`, and `UnivV3NestedIndWpTop`. -/
theorem lkSfV3NestedIndMod_verified_gates_mem :
    lkSfV3NestedIndMod.fns.length = 53 ∧
    (∀ f ∈ lkSfV3NestedIndMod.fns, f.Wf) ∧
    lkSfV3NestedIndMod.checkAcyclicTrie = true ∧
    (lkSfV3NestedIndMod.fns.map Fn.name).Nodup ∧
    lk_v3n_is_type_param ∈ lkSfV3NestedIndMod.fns ∧
    lk_v3n_is_c1_bvar ∈ lkSfV3NestedIndMod.fns ∧
    lk_v3n_env_has_canon_list ∈ lkSfV3NestedIndMod.fns ∧
    lk_v3n_env_has_canon_array ∈ lkSfV3NestedIndMod.fns ∧
    lk_v3n_classify_field ∈ lkSfV3NestedIndMod.fns ∧
    lk_v3n_destroy ∈ lkSfV3NestedIndMod.fns ∧
    lk_sf_v3n_add_inductive_budget ∈ lkSfV3NestedIndMod.fns := by
  have hMemCanon : ∀ f ∈ lkSfV3nCanonSrc_fns, f ∈ lkSfV3NestedIndMod.fns := fun f hf =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hf))))
  have hMemEntry : ∀ f ∈ lkSfV3nEntrySrc_fns, f ∈ lkSfV3NestedIndMod.fns := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ hf)
  refine ⟨by t_kernel_rfl, lkSfV3NestedInd_fns_wf, lkSfV3NestedIndMod_checkAcyclic,
    lkSfV3NestedInd_names_nodup,
    hMemCanon _ (by simp [lkSfV3nCanonSrc_fns]),
    hMemCanon _ (by simp [lkSfV3nCanonSrc_fns]),
    hMemCanon _ (by simp [lkSfV3nCanonSrc_fns]),
    hMemCanon _ (by simp [lkSfV3nCanonSrc_fns]),
    hMemCanon _ (by simp [lkSfV3nCanonSrc_fns]),
    hMemEntry _ (by simp [lkSfV3nEntrySrc_fns]),
    hMemEntry _ (by simp [lkSfV3nEntrySrc_fns])⟩

end

#assert_std3 v3nDecOptArrSlot
#assert_std3 v3nDestroyMotivesLoop
#assert_std3 v3nDestroyAfterRb
#assert_std3 lkV3nDestroySpec
#assert_std3 lkV3nDestroySpec_mono
#assert_std3 lk_v3n_destroy_wp
#assert_std3 v3nNonNullCount
#assert_std3 v3nExtHandleOffsets
#assert_std3 lk_v3n_destroy_atomic_rollback_zero_leak
#assert_std3 v3nAdFin
#assert_std3 v3nAdStage6
#assert_std3 v3nAdStage5
#assert_std3 v3nAdStage4
#assert_std3 v3nAdStage3
#assert_std3 v3nAdStage2
#assert_std3 v3nAdPipeline
#assert_std3 v3nAdInitExt
#assert_std3 v3nAdInitBudget
#assert_std3 v3nAdInitFields
#assert_std3 lkSfV3nAddInductiveBudgetSpec
#assert_std3 lk_sf_v3n_add_inductive_budget_wp
#assert_std3 lk_sf_v3n_add_inductive_budget_clamped_8MiB_bounds
#assert_std3 lk_v3n_canon_list_array_match_mr141
#assert_std3 lk_sf_v3n_add_inductive_budget_mr141_sound
#assert_std3 lkSfV3NestedIndMod_verified_gates_mem

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV3NestedIndWpTop
