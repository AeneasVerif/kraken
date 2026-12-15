/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWp.Cert
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Proofs & High-Fidelity Soundness Corollaries (`TypeChecker/Proofs`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`) proofs for all
`6` C++0 functions in `TypeChecker/AccelHook.lean`:
1. `func_wp_to_wpRoInd`: unconditional lift from `Func.wp` into `Func.wpRoInd ro Γ Ψ`.
2. FrameCalc WP proofs:
   - `lk_cpp0_accel_hooks_init_wp` (`Func.wp` & `Func.wpRoInd`),
   - `lk_cpp0_whnf_cache_put_ground_wp` (`Func.wp` & `Func.wpRoInd`),
   - `lk_cpp0_try_reduce_accel_wp` (`Func.wpRoInd` with real 8B `callInd` + RAII
     `ScopedAccelGuard` invariance + `lean::scoped_obj_ref` zero-leak defensive `lk_dec`),
   - `lk_cpp0_whnf_core_accel_wp` (`Func.wpRoInd` composing cache lookup, `try_reduce_accel`,
     ground cache put, and fallback `callInd`),
   - `lk_cpp0_mk_nat_lit_expr_wp` & `lk_cpp0_mk_res_ok_pair_expr_wp` (`Func.wp` & `Func.wpRoInd`
     with full `lean::scoped_obj_ref` RAII zero-leak OOM cleanup).
3. High-fidelity semantic soundness theorems directly against **`Env.Spec.LkWhnfRel env`**,
   **`Env.Spec.LkDefEqRel env`**, and **`Env.Spec.WhnfCacheInv env`** (universally quantified
   over arbitrary local contexts `lctx`, including contradictory `lctx = [(x, False)]`):
   - `lk_cpp0_try_reduce_accel_passthrough`,
   - `lk_cpp0_try_reduce_accel_sound` (incl. non-ground rejection with ZERO callback invocation!),
   - `lk_cpp0_whnf_core_accel_sound`,
   - `lkWp_callbackSound_of_jitWpBackend` & `lk_cpp0_whnf_core_accel_with_jitWpBackend`
     (arch-parametric for BOTH `JitWpA64` and `JitWpX64`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open scoped LeanQbe.T.FC

public section

/-! ## 1. Generic `wp → wpRoInd` Lift & Local Helpers -/

/-- Unconditional lift of any pure `Func.wp` derivation into `Func.wpRoInd ro Γ Ψ`. -/
theorem func_wp_to_wpRoInd {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) :
    Func.wpRoInd ro Γ Ψ f xs m Q X := by
  have h0 : Func.wpRoInd RoState.empty Γ (fun _ _ _ _ _ _ _ => False) f xs m Q X :=
    (wp_iff_wpRoInd_empty (f Val Cont xs) m).mp h
  have hce : RoState.empty.CodeExtends ro :=
    { toExtends :=
        { addr_mono := fun _ _ hp => nomatch hp
          mem_mono := fun _ _ hm => by
            simp only [RoState.empty, Std.ExtHashMap.getElem?_empty] at hm
            exact nomatch hm }
      codeAddr_mono := fun _ _ hc => nomatch hc }
  exact wpRoInd_conseq hce (fun _ _ _ _ _ _ _ g => g) (fun _ _ _ _ _ _ _ hf => False.elim hf)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) (f Val Cont xs) m h0

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

private theorem wpRoInd_call_of_spec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Γ f as bs (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem lkIncSpec_mono {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkDecCoreSpec_mono {rt o : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i32]} {X1 X2 : XPost}
    (h : lkDecCoreSpec (rt, o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkDecCoreSpec (rt, o, ()) m Q2 X2 := by
  rcases h with (h1 | h2) | h3
  · left; left
    rcases h1 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, Hh', ms, hH, hlr, hwd, hcap, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, Hh', ms, hH, hlr, hwd, hcap,
        fun m' hc hm' => himp _ _ (hk m' hc hm')⟩)
  · left; right
    rcases h2 with ⟨Hh, Hp, F, hm, hbr⟩
    refine ⟨Hh, Hp, F, hm, ?_⟩
    rcases hbr with ⟨po, hpo, hq⟩ | ⟨hcond, hk⟩ | ⟨eo, st, postH, hH, hlr, hwd, hk⟩
    · exact Or.inl ⟨po, hpo, himp _ _ hq⟩
    · exact Or.inr (Or.inl ⟨hcond, fun m' hm' => himp _ _ (hk m' hm')⟩)
    · exact Or.inr (Or.inr ⟨eo, st, postH, hH, hlr, hwd,
        fun Hh' m' hp hm' => himp _ _ (hk Hh' m' hp hm')⟩)
  · right
    dsimp only [lkDecNonFreeSpec] at h3 ⊢
    by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hskip] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right hskip] at h3 ⊢
      rcases h3 with ⟨hdr, R, hnl, hm, hk⟩
      exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

private theorem lkWhnfCacheLookupSpec_mono {c key : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkWhnfCacheLookupSpec (c, key, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkWhnfCacheLookupSpec (c, key, ()) m Q2 X2 := by
  dsimp only [lkWhnfCacheLookupSpec] at h ⊢
  by_cases hbad : key = 0#64 ∨ isTaggedScalar key = true
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨hdr, d, hobj, hbr⟩
    refine ⟨hdr, d, hobj, ?_⟩
    by_cases hng : lkDataIsGround d = false
    · rw [ite_eq_left hng] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hng] at hbr ⊢
      rcases hbr with ⟨es, cap, len, R, hbr2⟩
      refine ⟨es, cap, len, R, ?_⟩
      by_cases hz : cap = 0#64 ∨ es = 0#64
      · rw [ite_eq_left hz] at hbr2 ⊢; exact ⟨hbr2.1, himp _ _ hbr2.2⟩
      · rw [ite_eq_right hz] at hbr2 ⊢
        rcases hbr2 with ⟨slots, h1, h2, h3, hm, hq⟩
        exact ⟨slots, h1, h2, h3, hm, himp _ _ hq⟩

private theorem lkCpp0WhnfCachePutGroundSpec_mono {c key val : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) m Q2 X2 := by
  dsimp only [lkCpp0WhnfCachePutGroundSpec] at h ⊢
  by_cases hbad : c = 0#64 ∨ key = 0#64 ∨ val = 0#64 ∨
      isTaggedScalar key = true ∨ isTaggedScalar val = true
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨kh, vh, kd, vd, hko, hvo, hbr⟩
    refine ⟨kh, vh, kd, vd, hko, hvo, ?_⟩
    by_cases hng : lkDataIsGround kd = false ∨ lkDataIsGround vd = false
    · rw [ite_eq_left hng] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hng] at hbr ⊢
      rcases hbr with ⟨es, cap, len, R, hbr2⟩
      refine ⟨es, cap, len, R, ?_⟩
      by_cases hfull : cap = 0#64 ∨ es = 0#64 ∨ cap.ule len = true
      · rw [ite_eq_left hfull] at hbr2 ⊢; exact ⟨hbr2.1, himp _ _ hbr2.2⟩
      · rw [ite_eq_right hfull] at hbr2 ⊢
        rcases hbr2 with ⟨slots, h1, h2, h3, hm, hbr3⟩
        refine ⟨slots, h1, h2, h3, hm, ?_⟩
        by_cases hrf : (lkWhnfProbePut slots (cap - 1#64).toNat key val
            (lkHashU64 key &&& (cap - 1#64)).toNat slots.length).2 = false
        · rw [ite_eq_left hrf] at hbr3 ⊢; exact himp _ _ hbr3
        · rw [ite_eq_right hrf] at hbr3 ⊢
          refine lkIncSpec_mono hbr3 fun () m1 h1' =>
            lkIncSpec_mono h1' fun () m2 ⟨R2, hm2, hk⟩ =>
              ⟨R2, hm2, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩

private theorem lkExprMkAppSpec_mono {rt fn arg : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkAppSpec (rt, fn, arg, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkAppSpec (rt, fn, arg, ()) m Q2 X2 := by
  rcases h with ⟨fh, ah, fd, ad, regs, live, rm, R, hfo, hao, hm, hoom, hok⟩
  refine ⟨fh, ah, fd, ad, regs, live, rm, R, hfo, hao, hm, ?_, ?_⟩
  · intro m1 ho hm1
    exact lkDecCoreSpec_mono (hoom m1 ho hm1) fun _ m2 h2 =>
      lkDecCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3
  · intro p m' hp; exact himp _ _ (hok p m' hp)

private theorem lkLitMkSpec_mono {tag : Nat} {rt v : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkLitMkSpec tag (rt, v, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkLitMkSpec tag (rt, v, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, rm, R, hm, hoom, hok⟩
  refine ⟨regs, live, rm, R, hm, ?_, fun p m' hp => himp _ _ (hok p m' hp)⟩
  intro m1 ho hm1
  exact lkDecCoreSpec_mono (hoom m1 ho hm1) fun _ m2 h2 => himp _ _ h2

private theorem lkExprMkLitSpec_mono {rt lit : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkExprMkLitSpec (rt, lit, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkExprMkLitSpec (rt, lit, ()) m Q2 X2 := by
  rcases h with ⟨lh, regs, live, rm, R, hlh, hm, hoom, hok⟩
  refine ⟨lh, regs, live, rm, R, hlh, hm, ?_, fun p m' hp => himp _ _ (hok p m' hp)⟩
  intro m1 ho hm1
  exact lkDecCoreSpec_mono (hoom m1 ho hm1) fun _ m2 h2 => himp _ _ h2

private theorem lkCpp0MkNatLitExprSpec_mono {rt n : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec (rt, n, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec (rt, n, ()) m Q2 X2 := by
  dsimp only [lkCpp0MkNatLitExprSpec] at h ⊢
  refine lkLitMkSpec_mono h fun (lit, ()) m1 h1 => ?_
  by_cases h0 : lit = 0#64
  · rw [ite_eq_left h0] at h1 ⊢; exact himp _ _ h1
  · rw [ite_eq_right h0] at h1 ⊢; exact lkExprMkLitSpec_mono h1 himp

private theorem region48_to_hooks_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    ∃ (w0 w1 w4 w5 w6 : BitVec 64) (u2 u3 : BitVec 32),
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
       cell (t := i32) (p + 16#64) u2 ⋆ cell (t := i32) (p + 20#64) u3 ⋆
       cell64 (p + 24#64) w4 ⋆ cell64 (p + 32#64) w5 ⋆ cell64 (p + 40#64) w6 ⋆ R) m := by
  have hsp : region p 48 = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8) := by
    rw [← region_merge_eq (a := p) (n1 := 8) (n2 := 40) (n := 48) (by decide) (by decide),
      ← region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 32) (n := 40) (by decide) (by decide),
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 16#64) (n1 := 4) (n2 := 28) (n := 32) (by decide) (by decide),
      show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 20#64) (n1 := 4) (n2 := 24) (n := 28) (by decide) (by decide),
      show p + 20#64 + 4#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 24#64) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide),
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      ← region_merge_eq (a := p + 32#64) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide),
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) : (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 4 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ R)) m))
  change (cell64 (p + 8#64) w1 ⋆ _) m at h2
  obtain ⟨u2, h3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h2 (by ac_rfl) : (region (p + 16#64) 4 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      region (p + 20#64) 4 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ R)) m))
  change (cell (t := i32) (p + 16#64) u2 ⋆ _) m at h3
  obtain ⟨u3, h4⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx)
    (sep_cast h3 (by ac_rfl) : (region (p + 20#64) 4 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell (t := i32) (p + 16#64) u2 ⋆ region (p + 24#64) 8 ⋆ region (p + 32#64) 8 ⋆
      region (p + 40#64) 8 ⋆ R)) m))
  change (cell (t := i32) (p + 20#64) u3 ⋆ _) m at h4
  obtain ⟨w4, h5⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h4 (by ac_rfl) : (region (p + 24#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell (t := i32) (p + 16#64) u2 ⋆ cell (t := i32) (p + 20#64) u3 ⋆
      region (p + 32#64) 8 ⋆ region (p + 40#64) 8 ⋆ R)) m))
  change (cell64 (p + 24#64) w4 ⋆ _) m at h5
  obtain ⟨w5, h6⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h5 (by ac_rfl) : (region (p + 32#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell (t := i32) (p + 16#64) u2 ⋆ cell (t := i32) (p + 20#64) u3 ⋆
      cell64 (p + 24#64) w4 ⋆ region (p + 40#64) 8 ⋆ R)) m))
  change (cell64 (p + 32#64) w5 ⋆ _) m at h6
  obtain ⟨w6, h7⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h6 (by ac_rfl) : (region (p + 40#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆
      cell (t := i32) (p + 16#64) u2 ⋆ cell (t := i32) (p + 20#64) u3 ⋆
      cell64 (p + 24#64) w4 ⋆ cell64 (p + 32#64) w5 ⋆ R)) m))
  change (cell64 (p + 40#64) w6 ⋆ _) m at h7
  exact ⟨w0, w1, w4, w5, w6, u2, u3, sep_cast h7 (by ac_rfl)⟩

private theorem lkWhnfEntriesMem_append' (base : BitVec 64) (xs ys : List LkWhnfEntryVal) :
    lkWhnfEntriesMem base (xs ++ ys) =
      (lkWhnfEntriesMem base xs ⋆
       lkWhnfEntriesMem (base + BitVec.ofNat 64 (xs.length * 24)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, lkWhnfEntriesMem]
    rw [show base + BitVec.ofNat 64 0 = base by simp, sep_comm, sep_emp]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, lkWhnfEntriesMem]
    rw [ih (base + 24#64), show base + 24#64 + BitVec.ofNat 64 (xs.length * 24) =
      base + BitVec.ofNat 64 ((xs.length + 1) * 24) by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega]
    ac_rfl

private theorem lkWhnfEntriesMem_split_at' (base : BitVec 64) (slots : List LkWhnfEntryVal)
    (i : Nat) (hi : i < slots.length) :
    lkWhnfEntriesMem base slots =
      (lkWhnfEntriesMem base (slots.take i) ⋆
       slots[i].atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆
       lkWhnfEntriesMem (base + BitVec.ofNat 64 ((i + 1) * 24)) (slots.drop (i + 1))) := by
  have hdecomp : slots = slots.take i ++ slots[i] :: slots.drop (i + 1) := by
    have h1 := List.take_append_drop i slots
    have h2 : slots.drop i = slots[i] :: slots.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2] at h1; exact h1.symm
  conv => lhs; rw [hdecomp]
  rw [lkWhnfEntriesMem_append', List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
    lkWhnfEntriesMem, show base + BitVec.ofNat 64 (i * 24) + 24#64 =
      base + BitVec.ofNat 64 ((i + 1) * 24) by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add]; congr 2; omega]
  ac_rfl

private theorem lkWhnfEntriesMem_set_at (base : BitVec 64) (slots : List LkWhnfEntryVal)
    (i : Nat) (hi : i < slots.length) (ent : LkWhnfEntryVal) :
    lkWhnfEntriesMem base (slots.set i ent) =
      (lkWhnfEntriesMem base (slots.take i) ⋆
       ent.atPtr (base + BitVec.ofNat 64 (i * 24)) ⋆
       lkWhnfEntriesMem (base + BitVec.ofNat 64 ((i + 1) * 24)) (slots.drop (i + 1))) := by
  have hi' : i < (slots.set i ent).length := by simp [hi]
  rw [lkWhnfEntriesMem_split_at' base (slots.set i ent) i hi',
    List.getElem_set_self hi',
    List.take_set_of_le (Nat.le_refl i),
    List.drop_set_of_lt (Nat.lt_succ_self i)]

/-! ## 2. FrameCalc WP Proofs for All 6 C++0 Functions -/

/-- `lk_cpp0_accel_hooks_init` FrameCalc WP proof (`Func.wp`). -/
theorem lk_cpp0_accel_hooks_init_wp (Γ : Env) :
    ∀ xs m Q X, lkCpp0AccelHooksInitSpec xs m Q X →
      Func.wp Γ lk_cpp0_accel_hooks_init.body xs m Q X := by
  dsimp [lk_cpp0_accel_hooks_init]
  rintro ⟨hooks, cb, cbCtx, wpMode, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨w0, w1, w4, w5, w6, u2, u3, hmc⟩ := region48_to_hooks_cells hm
  unfold Func.wp lk_cpp0_accel_hooks_init_body
  sym => fsteps; tactic => rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1

/-- `lk_cpp0_accel_hooks_init` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_accel_hooks_init_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0AccelHooksInitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_accel_hooks_init.body xs m Q X :=
  fun xs m Q X h => func_wp_to_wpRoInd (lk_cpp0_accel_hooks_init_wp Γ xs m Q X h)

/-- `lk_cpp0_whnf_ctx_is_synced` FrameCalc WP proof (`Func.wp`). -/
theorem lk_cpp0_whnf_ctx_is_synced_wp (Γ : Env) :
    ∀ xs m Q X, lkCpp0WhnfCtxIsSyncedSpec xs m Q X →
      Func.wp Γ lk_cpp0_whnf_ctx_is_synced.body xs m Q X := by
  dsimp [lk_cpp0_whnf_ctx_is_synced]
  rintro ⟨ctx, ⟨⟩⟩ m Q X ⟨synced, hsync, hQ⟩
  unfold Func.wp lk_cpp0_whnf_ctx_is_synced_body
  dsimp only [lkWhnfCtxSyncAt] at hsync
  by_cases hc0 : ctx = 0#64
  · rw [ite_eq_left hc0] at hsync; subst hc0; subst hsync; sym => fsteps
  · rw [ite_eq_right hc0] at hsync
    rcases hsync with ⟨env, cachedEnv, cachedVer, Rs, hms, hbr⟩
    unfold lkWhnfCtxSyncCells at hms
    by_cases hne : cachedEnv ≠ env
    · rw [ite_eq_left hne] at hbr; subst hbr; sym => fsteps
    · rw [ite_eq_right hne] at hbr
      have heq : cachedEnv = env := Classical.byContradiction fun h => hne h
      subst cachedEnv; clear hne
      by_cases henv0 : env = 0#64
      · rw [ite_eq_left henv0] at hbr; subst henv0; subst hbr
        by_cases hv0 : cachedVer = 0#64
        · subst hv0; sym => fsteps
        · have hb : (cachedVer == 0#64) = false := beq_false_of_ne hv0
          rw [hb] at hQ; sym => fsteps
      · rw [ite_eq_right henv0] at hbr
        rcases hbr with ⟨envVer, Re, hmev, rfl⟩
        by_cases hveq : cachedVer = envVer
        · subst hveq; simp only [beq_self_eq_true, ↓reduceIte] at hQ; sym => fsteps
        · have hb : (cachedVer == envVer) = false := beq_false_of_ne hveq
          rw [hb] at hQ; sym => fsteps

/-- `lk_cpp0_whnf_ctx_is_synced` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_whnf_ctx_is_synced_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkCpp0WhnfCtxIsSyncedSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_ctx_is_synced.body xs m Q X :=
  fun xs m Q X h => func_wp_to_wpRoInd (lk_cpp0_whnf_ctx_is_synced_wp Γ xs m Q X h)

/-- `lk_cpp0_whnf_cache_put_ground` FrameCalc WP proof (`Func.wp`). -/
theorem lk_cpp0_whnf_cache_put_ground_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkCpp0WhnfCachePutGroundSpec xs m Q X →
      Func.wp Γ lk_cpp0_whnf_cache_put_ground.body xs m Q X := by
  dsimp [lk_cpp0_whnf_cache_put_ground]
  rintro ⟨c, key, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cpp0_whnf_cache_put_ground_body
  dsimp only [lkCpp0WhnfCachePutGroundSpec] at hspec
  by_cases hbad : c = 0#64 ∨ key = 0#64 ∨ val = 0#64 ∨
      isTaggedScalar key = true ∨ isTaggedScalar val = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | rfl | rfl | hks | hvs
    · sym => fsteps
    · by_cases hc0 : c = 0#64
      · subst hc0; sym => fsteps
      · sym => fsteps
    · by_cases hc0 : c = 0#64
      · subst hc0; sym => fsteps
      · by_cases hk0 : key = 0#64
        · subst hk0; sym => fsteps
        · sym => fsteps
    · by_cases hc0 : c = 0#64
      · subst hc0; sym => fsteps
      · by_cases hk0 : key = 0#64
        · subst hk0; sym => fsteps
        · by_cases hv0 : val = 0#64
          · subst hv0; sym => fsteps
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hScal
                dsimp only [vals, Arg.val, lkIsScalarSpec]
                rw [ite_eq_left hks]
                sym => fsteps
    · by_cases hc0 : c = 0#64
      · subst hc0; sym => fsteps
      · by_cases hk0 : key = 0#64
        · subst hk0; sym => fsteps
        · by_cases hv0 : val = 0#64
          · subst hv0; sym => fsteps
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hScal
                dsimp only [vals, Arg.val, lkIsScalarSpec]
                by_cases hks : isTaggedScalar key = true
                · rw [ite_eq_left hks]; sym => fsteps
                · rw [ite_eq_right hks]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hScal
                      dsimp only [vals, Arg.val, lkIsScalarSpec]
                      rw [ite_eq_left hvs]
                      sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have hc0 : c ≠ 0#64 := fun h => hbad (Or.inl h)
    have hk0 : key ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hv0 : val ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
    have hks : isTaggedScalar key ≠ true := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hvs : isTaggedScalar val ≠ true := fun h => hbad (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rcases hspec with ⟨kHdr, vHdr, kData, vData, ⟨Fk, hmk⟩, ⟨Fv, hmv⟩, hbr⟩
    clear hbad
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
        rw [ite_eq_right hks]
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
            rw [ite_eq_right hvs]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hGnd
                dsimp only [vals, Arg.val, lkExprIsGroundSpec, lkExprDataSpec]
                refine ⟨kHdr, kData, Fk, hmk, ?_⟩
                by_cases hkng : lkDataIsGround kData = false
                · rw [ite_eq_left (Or.inl hkng)] at hbr
                  simp only [hkng, Bool.false_eq_true, ↓reduceIte]
                  clear hScal hGnd hHash hInc Fk hmk Fv hmv
                  sym => fsteps
                · have hkg : lkDataIsGround kData = true := bool_eq_true_of_ne_false hkng
                  simp only [hkg, ↓reduceIte]
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hGnd
                      dsimp only [vals, Arg.val, lkExprIsGroundSpec, lkExprDataSpec]
                      refine ⟨vHdr, vData, Fv, hmv, ?_⟩
                      by_cases hvng : lkDataIsGround vData = false
                      · rw [ite_eq_left (Or.inr hvng)] at hbr
                        simp only [hvng, Bool.false_eq_true, ↓reduceIte]
                        clear hScal hGnd hHash hInc Fk hmk Fv hmv
                        sym => fsteps
                      · have hvg : lkDataIsGround vData = true := bool_eq_true_of_ne_false hvng
                        rw [ite_eq_right (by simp [hkg, hvg])] at hbr
                        simp only [hvg, ↓reduceIte]
                        clear hScal hGnd Fk hmk Fv hmv kHdr vHdr kData vData hkng hvng hkg hvg
                          hc0 hk0 hv0 hks hvs
                        rcases hbr with ⟨es, cap, len, R, hbr2⟩
                        by_cases hfull : cap = 0#64 ∨ es = 0#64 ∨ cap.ule len = true
                        · rw [ite_eq_left hfull] at hbr2
                          rcases hbr2 with ⟨hm, hQ⟩
                          unfold lkWhnfCacheMem at hm
                          rcases hfull with rfl | rfl | hle
                          · sym => fsteps
                          · by_cases hc0' : cap = 0#64
                            · subst hc0'; sym => fsteps
                            · sym => fsteps
                          · by_cases hc0' : cap = 0#64
                            · subst hc0'; sym => fsteps
                            · by_cases he0' : es = 0#64
                              · subst he0'; sym => fsteps
                              · have hult : len.ult cap = false := by
                                  unfold BitVec.ule at hle; unfold BitVec.ult
                                  simp only [decide_eq_true_eq] at hle
                                  exact decide_eq_false (by omega)
                                sym => fsteps
                        · rw [ite_eq_right hfull] at hbr2
                          have hcap0 : cap ≠ 0#64 := fun h => hfull (Or.inl h)
                          have hes0 : es ≠ 0#64 := fun h => hfull (Or.inr (Or.inl h))
                          have hnle : cap.ule len ≠ true := fun h => hfull (Or.inr (Or.inr h))
                          have hult_lc : len.ult cap = true := by
                            unfold BitVec.ule at hnle; unfold BitVec.ult
                            have hlt : ¬ cap.toNat ≤ len.toNat := fun h =>
                              hnle (decide_eq_true h)
                            exact decide_eq_true (by omega)
                          have hule_cl : cap.ule len = false := Bool.eq_false_iff.mpr hnle
                          clear hfull hnle
                          rcases hbr2 with ⟨slots, hcap_eq, hlen_pos, hlen_lt, hm, hbr3⟩
                          unfold lkWhnfCacheMem at hm
                          have hmask_tn : (cap - 1#64).toNat = slots.length - 1 := by
                            rw [BitVec.toNat_sub_of_le
                              (by rw [BitVec.le_def, hcap_eq]; change 1 ≤ _; omega),
                              hcap_eq, show (1#64 : BitVec 64).toNat = 1 from rfl]
                          have hland_lt : ∀ x : BitVec 64,
                              (x &&& (cap - 1#64)).toNat < slots.length := fun x => by
                            rw [BitVec.toNat_and]
                            have hle := Nat.and_le_right (n := x.toNat) (m := (cap - 1#64).toNat)
                            omega
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec; apply hHash
                              dsimp only [vals, Arg.val, lkHashU64Spec]
                              clear hHash hcap0 hes0 hult_lc hule_cl
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_while_record (ts := [i64, i64])
                                    (α := BitVec 64 × BitVec 64)
                                    (fun s => (s.1, s.2, ()))
                                    (fun s => slots.length - s.2.toNat)
                                    (fun s => s.1.toNat < slots.length ∧
                                      s.2.toNat ≤ slots.length ∧
                                      lkWhnfProbePut slots (cap - 1#64).toNat key val s.1.toNat
                                        (slots.length - s.2.toNat) =
                                        lkWhnfProbePut slots (cap - 1#64).toNat key val
                                          (lkHashU64 key &&& (cap - 1#64)).toNat slots.length)
                                    (fun _ => Eq m) emp
                                    (fun _L hL => hL (lkHashU64 key &&& (cap - 1#64), 0#64) m
                                      ⟨hland_lt _, Nat.zero_le _, by simp⟩ (by rw [sep_emp]))
                                    fun _L ⟨idx, step⟩ m1 ⟨hidx_lt, hstep_le, hput_eq⟩ hm1 ih => ?_
                                  rw [sep_emp] at hm1; subst hm1
                                  dsimp only [Blocks.get] at hidx_lt hstep_le hput_eq ⊢
                                  by_cases hslt : step.toNat < slots.length
                                  · have hstep_ult : step.ult cap = true := by
                                      unfold BitVec.ult; rw [hcap_eq]; simp [hslt]
                                    have hrem : slots.length - step.toNat =
                                        (slots.length - (step.toNat + 1)) + 1 := by omega
                                    have hget : slots[idx.toNat]? = some slots[idx.toNat] :=
                                      List.getElem?_eq_getElem hidx_lt
                                    have hm_sp := hm
                                    rw [lkWhnfEntriesMem_split_at' es slots idx.toNat hidx_lt]
                                      at hm_sp
                                    unfold LkWhnfEntryVal.atPtr at hm_sp
                                    have hmul : idx * 24#64 =
                                        BitVec.ofNat 64 (idx.toNat * 24) := by
                                      apply BitVec.eq_of_toNat_eq
                                      rw [BitVec.toNat_mul,
                                        show (24#64 : BitVec 64).toNat = 24 from rfl,
                                        BitVec.toNat_ofNat]
                                    rw [← hmul] at hm_sp
                                    by_cases hst0 : slots[idx.toNat].state = 0#64
                                    · rw [hrem] at hput_eq
                                      conv at hput_eq => lhs; unfold lkWhnfProbePut
                                      rw [hget] at hput_eq; dsimp only at hput_eq
                                      rw [ite_eq_left hst0] at hput_eq
                                      rw [← hput_eq] at hbr3
                                      simp only [Bool.true_eq_false, ↓reduceIte] at hbr3
                                      clear ih hland_lt hmask_tn hstep_le hslt hrem hget hput_eq hm
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hInc
                                          dsimp only [vals, Arg.val]
                                          refine lkIncSpec_mono hbr3 fun () m2 hinc2 => ?_
                                          clear hm_sp hst0 hstep_ult
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_call_of_spec; apply hInc
                                              dsimp only [vals, Arg.val]
                                              refine lkIncSpec_mono hinc2
                                                fun () m3 ⟨R2, hm3, hQ3⟩ => ?_
                                              clear hInc
                                              unfold lkWhnfCacheMem at hm3
                                              rw [lkWhnfEntriesMem_split_at' es slots idx.toNat
                                                hidx_lt] at hm3
                                              unfold LkWhnfEntryVal.atPtr at hm3
                                              rw [← hmul] at hm3
                                              sym =>
                                                fsteps
                                                tactic =>
                                                  rename_i hm4
                                                  unfold lkWhnfCacheMem
                                                  rw [lkWhnfEntriesMem_set_at es slots idx.toNat
                                                    hidx_lt ⟨key, val, 1#64⟩]
                                                  unfold LkWhnfEntryVal.atPtr
                                                  rw [← hmul]
                                                  framecalc using hm4
                                    · by_cases hhit : slots[idx.toNat].state = 1#64 ∧
                                          slots[idx.toNat].key = key
                                      · rw [hrem] at hput_eq
                                        conv at hput_eq => lhs; unfold lkWhnfProbePut
                                        rw [hget] at hput_eq; dsimp only at hput_eq
                                        rw [ite_eq_right hst0, ite_eq_left hhit] at hput_eq
                                        rw [← hput_eq] at hbr3
                                        simp only [↓reduceIte] at hbr3
                                        have hs1 := hhit.1; have hk1 := hhit.2
                                        clear ih hland_lt hmask_tn hInc hm hhit hput_eq
                                        sym => fsteps
                                      · rw [hrem] at hput_eq
                                        conv at hput_eq => lhs; unfold lkWhnfProbePut
                                        rw [hget] at hput_eq; dsimp only at hput_eq
                                        rw [ite_eq_right hst0, ite_eq_right hhit] at hput_eq
                                        have hstep1 : (step + 1#64).toNat = step.toNat + 1 := by
                                          rw [BitVec.toNat_add,
                                            show (1#64 : BitVec 64).toNat = 1 from rfl,
                                            Nat.mod_eq_of_lt (by omega)]
                                        have hnext_idx :
                                            ((idx + 1#64) &&& (cap - 1#64)).toNat =
                                              (idx.toNat + 1) &&& (cap - 1#64).toNat := by
                                          rw [BitVec.toNat_and, BitVec.toNat_add,
                                            show (1#64 : BitVec 64).toNat = 1 from rfl,
                                            Nat.mod_eq_of_lt (by omega)]
                                        by_cases hs1 : slots[idx.toNat].state = 1#64
                                        · have hkne : slots[idx.toNat].key ≠ key :=
                                            fun hk => hhit ⟨hs1, hk⟩
                                          clear hInc hbr3 hhit hget hrem hm
                                          sym =>
                                            fsteps
                                            tactic =>
                                              exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                                                m (by dsimp only; rw [hstep1]; omega)
                                                ⟨hland_lt _, by rw [hstep1]; omega,
                                                 by dsimp only; rw [hstep1, hnext_idx]
                                                    exact hput_eq⟩
                                                (by rw [sep_emp])
                                        · clear hInc hbr3 hhit hget hrem hm
                                          sym =>
                                            fsteps
                                            tactic =>
                                              exact ih ((idx + 1#64) &&& (cap - 1#64), step + 1#64)
                                                m (by dsimp only; rw [hstep1]; omega)
                                                ⟨hland_lt _, by rw [hstep1]; omega,
                                                 by dsimp only; rw [hstep1, hnext_idx]
                                                    exact hput_eq⟩
                                                (by rw [sep_emp])
                                  · have hstep_ult : step.ult cap = false := by
                                      unfold BitVec.ult; rw [hcap_eq]; simp [hslt]
                                    have hzero' : slots.length - step.toNat = 0 := by omega
                                    rw [hzero'] at hput_eq
                                    conv at hput_eq => lhs; unfold lkWhnfProbePut
                                    rw [← hput_eq] at hbr3
                                    simp only [↓reduceIte] at hbr3
                                    clear ih hland_lt hmask_tn hInc hm
                                    sym => fsteps

/-- `lk_cpp0_whnf_cache_put_ground` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_whnf_cache_put_ground_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hHash : Γ.Has "lk_hash_u64" lkHashU64Spec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkCpp0WhnfCachePutGroundSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_cache_put_ground.body xs m Q X :=
  fun xs m Q X h =>
    func_wp_to_wpRoInd (lk_cpp0_whnf_cache_put_ground_wp Γ hScal hGnd hHash hInc xs m Q X h)

/-- Generic `lk_cpp0_try_reduce_accel` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`) over any
`decS` supporting scalar no-op and postcondition monotonicity (instantiated at `lkDecCoreSpec`
and `lkDecNonFreeSpec`). -/
theorem lk_cpp0_try_reduce_accel_wp_gen (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32])
    (hDecScalar : ∀ rt o m P E, isTaggedScalar o = true → P (0#32, ()) m → decS (rt, o, ()) m P E)
    (hDecMono : ∀ rt o m (P1 P2 : Post [i32]) E1 E2,
      decS (rt, o, ()) m P1 E1 → (∀ r m', P1 r m' → P2 r m') → decS (rt, o, ()) m P2 E2)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" decS) :
    ∀ xs m Q X, lkCpp0TryReduceAccelSpecGen Ψ decS xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel.body xs m Q X := by
  dsimp [lk_cpp0_try_reduce_accel]
  rintro ⟨rt, ctx, hooks, e, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd lk_cpp0_try_reduce_accel_body
  dsimp only [lkCpp0TryReduceAccelSpecGen] at hspec
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0] at hspec; subst hh0; sym => fsteps
  · rw [ite_eq_right hh0] at hspec
    rcases hspec with ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, R, hm, hbr⟩
    unfold lkAccelHooksMem at hm
    by_cases hpass : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
    · rw [ite_eq_left hpass] at hbr
      clear hScal hTag hGnd hGet hDec
      rcases hpass with rfl | rfl | hin
      · sym => fsteps
      · by_cases hcb0 : cb = 0#64
        · subst hcb0; sym => fsteps
        · sym => fsteps
      · by_cases hcb0 : cb = 0#64
        · subst hcb0; sym => fsteps
        · by_cases hwp0 : wpMode = 0#32
          · subst hwp0; sym => fsteps
          · sym => fsteps
    · rw [ite_eq_right hpass] at hbr
      have hcb_ne : cb ≠ 0#64 := fun h => hpass (Or.inl h)
      have hwp_ne : wpMode ≠ 0#32 := fun h => hpass (Or.inr (Or.inl h))
      have hin0 : inHook = 0#32 :=
        Classical.byContradiction fun hne => hpass (Or.inr (Or.inr hne))
      subst hin0; clear hpass
      by_cases hebad : e = 0#64 ∨ isTaggedScalar e = true
      · rw [ite_eq_left hebad] at hbr
        clear hTag hGnd hGet hDec
        rcases hebad with rfl | hesc
        · sym => fsteps; tactic => rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
        · by_cases he0 : e = 0#64
          · subst he0
            sym => fsteps; tactic => rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
          · sym =>
              fsteps_nogrp
              ftactic =>
                apply wpRoInd_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
                rw [ite_eq_left hesc]; clear hScal
                sym => fsteps; tactic => rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
      · rw [ite_eq_right hebad] at hbr
        have he0 : e ≠ 0#64 := fun h => hebad (Or.inl h)
        have hesc_ne : isTaggedScalar e ≠ true := fun h => hebad (Or.inr h)
        clear hebad
        rcases hbr with ⟨eHdr, Re, hme, hbr2⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wpRoInd_call_of_spec; apply hScal; dsimp only [vals, Arg.val, lkIsScalarSpec]
            rw [ite_eq_right hesc_ne]
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wpRoInd_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right hesc_ne]
                refine ⟨eHdr, Re, hme, ?_⟩
                clear hTag Re hme
                by_cases htag : eHdr.tag ≠ 5#8
                · rw [ite_eq_left htag] at hbr2
                  have htne : eHdr.tag.setWidth 32 ≠ 5#32 := fun he =>
                    htag (BitVec.eq_of_toNat_eq (by
                      have h1 := congrArg BitVec.toNat he
                      have hlt := eHdr.tag.isLt
                      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at h1
                      exact h1))
                  clear hScal hGnd hGet hDec htag
                  sym =>
                    fsteps
                    tactic => rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
                · rw [ite_eq_right htag] at hbr2
                  have ht5 : eHdr.tag = 5#8 :=
                    Classical.byContradiction fun hne => htag hne
                  have ht32 : eHdr.tag.setWidth 32 = 5#32 := by rw [ht5]; rfl
                  clear htag ht5
                  rcases hbr2 with ⟨eData, ⟨Fed, hmed⟩, hbr3⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wpRoInd_call_of_spec; apply hGnd
                      dsimp only [vals, Arg.val, lkExprIsGroundSpec, lkExprDataSpec]
                      refine ⟨eHdr, eData, Fed, hmed, ?_⟩
                      clear Fed hmed ht32
                      by_cases heng : lkDataIsGround eData = false
                      · rw [ite_eq_left heng] at hbr3
                        simp only [heng, Bool.false_eq_true, ↓reduceIte]
                        clear hScal hGnd hGet hDec eData heng
                        sym =>
                          fsteps
                          tactic => rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
                      · have heg : lkDataIsGround eData = true := bool_eq_true_of_ne_false heng
                        rw [ite_eq_right heng] at hbr3
                        simp only [heg, ↓reduceIte]
                        clear eData heng heg
                        rcases hbr3 with ⟨argPtr, Ra, hma, hbr4⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wpRoInd_call_of_spec; apply hGet
                            dsimp only [vals, Arg.val, lkCtorGetSpec]
                            have ha1 : e + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) =
                                e + 16#64 := by rw [BitVec.add_assoc]; rfl
                            refine ⟨argPtr, Ra, by rw [ha1]; exact hma, ?_⟩
                            clear hGet Ra hma ha1
                            by_cases habad : argPtr = 0#64 ∨ isTaggedScalar argPtr = true
                            · rw [ite_eq_left habad] at hbr4
                              clear hGnd hDec
                              rcases habad with rfl | hasc
                              · clear hScal
                                sym =>
                                  fsteps
                                  tactic =>
                                    rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
                              · by_cases ha0 : argPtr = 0#64
                                · subst ha0; clear hScal
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
                                · sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wpRoInd_call_of_spec; apply hScal
                                      dsimp only [vals, Arg.val, lkIsScalarSpec]
                                      rw [ite_eq_left hasc]; clear hScal
                                      sym =>
                                        fsteps
                                        tactic =>
                                          rename_i hm1; unfold lkAccelHooksMem; framecalc using hm1
                            · rw [ite_eq_right habad] at hbr4
                              have ha0 : argPtr ≠ 0#64 := fun h => habad (Or.inl h)
                              have hasc_ne : isTaggedScalar argPtr ≠ true :=
                                fun h => habad (Or.inr h)
                              clear habad
                              rcases hbr4 with ⟨aHdr, aData, ⟨Fad, hmad⟩, hbr5⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  apply wpRoInd_call_of_spec; apply hScal
                                  dsimp only [vals, Arg.val, lkIsScalarSpec]
                                  rw [ite_eq_right hasc_ne]
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wpRoInd_call_of_spec; apply hGnd
                                      dsimp only [vals, Arg.val, lkExprIsGroundSpec,
                                        lkExprDataSpec]
                                      refine ⟨aHdr, aData, Fad, hmad, ?_⟩
                                      clear Fad hmad aHdr ha0 hasc_ne
                                      by_cases hang : lkDataIsGround aData = false
                                      · rw [ite_eq_left hang] at hbr5
                                        simp only [hang, Bool.false_eq_true, ↓reduceIte]
                                        clear hScal hGnd hDec aData hang
                                        sym =>
                                          fsteps
                                          tactic =>
                                            rename_i hm1
                                            unfold lkAccelHooksMem; framecalc using hm1
                                      · have hag : lkDataIsGround aData = true :=
                                          bool_eq_true_of_ne_false hang
                                        rw [ite_eq_right hang] at hbr5
                                        simp only [hag, ↓reduceIte]
                                        clear aData hang hag hh0 hcb_ne hwp_ne he0 hesc_ne
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rename_i m1 hm1
                                            have hm1' :
                                                (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode
                                                  hits misses rej ⋆ R) m1 := by
                                              unfold lkAccelHooksMem; framecalc using hm1
                                            clear hm hm1
                                            refine ⟨_, _, hbr5 m1 hm1', ?_,
                                              fun _ _ _ _ hf => False.elim hf⟩
                                            clear hbr5 hm1' m1 R cbCtx hits misses rej
                                            rintro ⟨rawR, ⟨⟩⟩ m2
                                              ⟨cb', cbCtx', inH', wpM', hits', misses', rej',
                                               R2, hm2, hcbPost⟩
                                            unfold lkAccelHooksMem at hm2
                                            by_cases hr0 : rawR = 0#64
                                            · rw [ite_eq_left hr0] at hcbPost; subst hr0
                                              clear hScal hGnd hDec
                                              by_cases hctx0 : ctx = 0#64
                                              · rw [ite_eq_left hctx0] at hcbPost; subst hctx0
                                                sym =>
                                                  fsteps
                                                  tactic =>
                                                    rename_i hm3
                                                    unfold lkAccelHooksMem; framecalc using hm3
                                              · rw [ite_eq_right hctx0] at hcbPost
                                                rcases hcbPost with ⟨err2, Re2, hmErr2, herrBr⟩
                                                by_cases herr0 : err2 = 0#32
                                                · rw [ite_eq_left herr0] at herrBr; subst herr0
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      rename_i hm3
                                                      unfold lkAccelHooksMem; framecalc using hm3
                                                · rw [ite_eq_right herr0] at herrBr
                                                  sym =>
                                                    fsteps
                                                    tactic =>
                                                      rename_i hm3
                                                      unfold lkAccelHooksMem; framecalc using hm3
                                            · rw [ite_eq_right hr0] at hcbPost
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wpRoInd_call_of_spec; apply hScal
                                                  dsimp only [vals, Arg.val, lkIsScalarSpec]
                                                  by_cases hrsc : isTaggedScalar rawR = true
                                                  · rw [ite_eq_left hrsc] at hcbPost ⊢
                                                    clear hScal hGnd
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        rename_i m3 hm3
                                                        apply wpRoInd_call_of_spec; apply hDec
                                                        dsimp only [vals, Arg.val]
                                                        refine hDecScalar _ _ _ _ _ hrsc ?_
                                                        clear hDec hDecScalar hDecMono hr0 hrsc hm2
                                                        sym =>
                                                          fsteps
                                                          tactic =>
                                                            rename_i hm4
                                                            unfold lkAccelHooksMem
                                                            framecalc using hm4
                                                  · rw [ite_eq_right hrsc] at hcbPost ⊢
                                                    clear hScal
                                                    rcases hcbPost with
                                                      ⟨rHdr, rData, ⟨Frd, hmrd⟩, hbrR⟩
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        apply wpRoInd_call_of_spec; apply hGnd
                                                        dsimp only [vals, Arg.val,
                                                          lkExprIsGroundSpec, lkExprDataSpec]
                                                        refine ⟨rHdr, rData, Frd, hmrd, ?_⟩
                                                        clear hGnd Frd hmrd rHdr
                                                        by_cases hrng : lkDataIsGround rData = false
                                                        · rw [ite_eq_left hrng] at hbrR
                                                          simp only [hrng, Bool.false_eq_true,
                                                            ↓reduceIte]
                                                          clear rData hrng hr0 hrsc
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              rename_i m3 hm3
                                                              have hm3' :
                                                                  (lkAccelHooksMem hooks cb' cbCtx'
                                                                    inH' wpM' hits' misses'
                                                                    (rej' + 1#64) ⋆ R2) m3 := by
                                                                unfold lkAccelHooksMem
                                                                framecalc using hm3
                                                              clear hm2 hm3
                                                              apply wpRoInd_call_of_spec
                                                              apply hDec
                                                              dsimp only [vals, Arg.val]
                                                              refine hDecMono _ _ _ _ _ _ _
                                                                (hbrR m3 hm3')
                                                                fun _ m4 ⟨inH4, R4, hm4, hQ4⟩ => ?_
                                                              clear hDec hDecScalar hDecMono hbrR
                                                                hm3' m3 R2 cb' cbCtx' inH' wpM'
                                                                hits' misses' rej'
                                                              sym =>
                                                                fsteps
                                                                tactic =>
                                                                  rename_i hm5
                                                                  framecalc using hm5
                                                        · have hrg : lkDataIsGround rData = true :=
                                                            bool_eq_true_of_ne_false hrng
                                                          rw [ite_eq_right hrng] at hbrR
                                                          simp only [hrg, ↓reduceIte]
                                                          clear rData hrng hrg hr0 hrsc
                                                          sym =>
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              apply wpRoInd_call_of_spec
                                                              apply hDec
                                                              dsimp only [vals, Arg.val]
                                                              refine hDecScalar _ _ _ _ _
                                                                (by decide :
                                                                 isTaggedScalar (1 : BitVec 64) =
                                                                   true)
                                                                ?_
                                                              clear hDec hDecScalar hDecMono
                                                              sym =>
                                                                fsteps
                                                                tactic =>
                                                                  rename_i hm4
                                                                  unfold lkAccelHooksMem
                                                                  framecalc using hm4

/-- `lk_cpp0_try_reduce_accel` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`, `lkDecCoreSpec`). -/
theorem lk_cpp0_try_reduce_accel_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec) :
    ∀ xs m Q X, lkCpp0TryReduceAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel.body xs m Q X :=
  lk_cpp0_try_reduce_accel_wp_gen ro Γ Ψ lkDecCoreSpec
    (fun _ _ _ _ _ hsc hp => Or.inr (by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr hsc)]; exact hp))
    (fun _ _ _ _ _ _ _ h himp => lkDecCoreSpec_mono h himp)
    hScal hTag hGnd hGet hDec

/-- `lk_cpp0_try_reduce_accel` FrameCalc WP proof over `lkDecNonFreeSpec`. -/
theorem lk_cpp0_try_reduce_accel_wp_nonfree (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" lkDecNonFreeSpec) :
    ∀ xs m Q X, lkCpp0TryReduceAccelSpecGen Ψ lkDecNonFreeSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel.body xs m Q X :=
  lk_cpp0_try_reduce_accel_wp_gen ro Γ Ψ lkDecNonFreeSpec
    (fun _ _ _ _ _ hsc hp => by
      dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr hsc)]; exact hp)
    (fun _ o m _ _ _ _ h himp => by
      dsimp only [lkDecNonFreeSpec] at h ⊢
      by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
      · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
      · rw [ite_eq_right hskip] at h ⊢
        rcases h with ⟨hdr, R, hnl, hm, hk⟩
        exact ⟨hdr, R, hnl, hm, fun m' hm' => himp _ _ (hk m' hm')⟩)
    hScal hTag hGnd hGet hDec

/-- `lk_cpp0_try_reduce_accel_gated` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`, polymorphic in
`decS`). -/
theorem lk_cpp0_try_reduce_accel_gated_wp_gen (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32])
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpecGen Ψ decS)) :
    ∀ xs m Q X, lkCpp0TryReduceAccelGatedSpecGen Ψ decS xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel_gated.body xs m Q X := by
  dsimp [lk_cpp0_try_reduce_accel_gated]
  rintro ⟨rt, ctx, hooks, e, flags, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd lk_cpp0_try_reduce_accel_gated_body
  dsimp only [lkCpp0TryReduceAccelGatedSpecGen] at hspec
  by_cases hskip : (flags &&& 1#32) = 0#32 ∨ (flags &&& 6#32) ≠ 0#32
  · rw [ite_eq_left hskip] at hspec
    rcases hskip with hd0 | hch
    · sym => fsteps
    · by_cases hd0 : (flags &&& 1#32) = 0#32
      · sym => fsteps
      · sym => fsteps
  · rw [ite_eq_right hskip] at hspec
    have hdNe : (flags &&& 1#32) ≠ 0#32 := fun h => hskip (Or.inl h)
    have hch0 : (flags &&& 6#32) = 0#32 :=
      Classical.byContradiction fun h => hskip (Or.inr h)
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wpRoInd_call_of_spec
        refine hTry (rt, ctx, hooks, e, ()) m Q X hspec

/-- `lk_cpp0_try_reduce_accel_gated` FrameCalc WP proof (`lkDecCoreSpec`). -/
theorem lk_cpp0_try_reduce_accel_gated_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ)) :
    ∀ xs m Q X, lkCpp0TryReduceAccelGatedSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel_gated.body xs m Q X :=
  lk_cpp0_try_reduce_accel_gated_wp_gen ro Γ Ψ lkDecCoreSpec hTry

/-- `lk_cpp0_whnf_core_accel` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`, polymorphic in `decS`). -/
theorem lk_cpp0_whnf_core_accel_wp_gen (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32])
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" decS)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpecGen Ψ decS))
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec) :
    ∀ xs m Q X, lkCpp0WhnfCoreAccelSpecGen Ψ decS xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body xs m Q X := by
  dsimp [lk_cpp0_whnf_core_accel]
  rintro ⟨rt, ctx, hooks, e, fbCb, fbCtx, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd lk_cpp0_whnf_core_accel_body
  dsimp only [lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore] at hspec
  by_cases he0 : e = 0#64
  · rw [ite_eq_left he0] at hspec; subst he0; sym => fsteps
  · rw [ite_eq_right he0] at hspec
    let runFallback (mF : Mem 64) : Prop :=
      if fbCb = 0#64 then Q (0#64, ()) mF
      else Ψ fbCb [i64, i64, i64, i64] [i64] (rt, ctx, e, fbCtx, ()) mF Q (fun _ _ _ _ => False)
    let afterErr (accelR : BitVec 64) (mB : Mem 64) : Prop :=
      if accelR ≠ 0#64 then
        if ctx = 0#64 then Q (accelR, ()) mB
        else ∃ (ucB : BitVec 32) (RcB : Mem 64 → Prop),
          (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          if ucB = 0#32 then Q (accelR, ()) mB
          else lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, e, accelR, ()) mB
            (fun _ mC => Q (accelR, ()) mC) (fun _ _ _ _ => False)
      else runFallback mB
    let afterPost : Post [i64] := fun (accelR, ()) mB =>
      if ctx = 0#64 then afterErr accelR mB
      else ∃ (errB : BitVec 32) (ReB : Mem 64 → Prop),
        (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        if errB ≠ 0#32 then
          if accelR ≠ 0#64 then
            decS (rt, accelR, ()) mB (fun _ mC => Q (0#64, ()) mC) (fun _ _ _ _ => False)
          else Q (0#64, ()) mB
        else afterErr accelR mB
    let afterLookup (mA : Mem 64) : Prop :=
      lkCpp0TryReduceAccelSpecGen Ψ decS (rt, ctx, hooks, e, ()) mA afterPost
        (fun _ _ _ _ => False)
    sym =>
      fstep
      fstep
      ftactic =>
        intro Js hJs
        have hAfter : ∀ mA, afterLookup mA → Js.1 () mA := fun mA hA => by
          apply hJs.1 () mA
          clear hJs Js hspec hLookup hInc
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨afterPost, fun _ _ _ _ => False,
                hTry (rt, ctx, hooks, e, ()) mA afterPost (fun _ _ _ _ => False) hA,
                ?_, fun _ _ _ _ hf => False.elim hf⟩
              rintro ⟨accelR, ⟨⟩⟩ mB hpost
              intro Je hJe
              have hAfterErr : afterErr accelR mB → Je.1 () mB := fun hAE => by
                apply hJe.1 () mB
                clear hJe Je hpost hDec
                by_cases ha0 : accelR = 0#64
                · subst ha0
                  simp only [afterErr, not_true_eq_false, ↓reduceIte, runFallback] at hAE
                  by_cases hfb0 : fbCb = 0#64
                  · rw [ite_eq_left hfb0] at hAE; subst hfb0; sym => fsteps
                  · rw [ite_eq_right hfb0] at hAE
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨Q, fun _ _ _ _ => False, hAE, fun (r, ()) m' hq => hq,
                          fun _ _ _ _ hf => False.elim hf⟩
                · simp only [afterErr, ha0, not_false_eq_true, ↓reduceIte] at hAE
                  by_cases hctx0 : ctx = 0#64
                  · rw [ite_eq_left hctx0] at hAE; subst hctx0; sym => fsteps
                  · rw [ite_eq_right hctx0] at hAE
                    rcases hAE with ⟨ucB, RcB, hucB, hbrB⟩
                    by_cases hucB0 : ucB = 0#32
                    · rw [ite_eq_left hucB0] at hbrB; subst hucB0; sym => fsteps
                    · rw [ite_eq_right hucB0] at hbrB
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wpRoInd_call_of_spec; apply hPut; dsimp only [vals, Arg.val]
                          refine lkCpp0WhnfCachePutGroundSpec_mono hbrB fun (cok, ()) mC hQ' => ?_
                          by_cases hcok : cok = 0#64
                          · subst hcok; sym => fsteps
                          · sym => fsteps
              clear hJe hPut
              dsimp only [afterPost] at hpost
              by_cases hctx0 : ctx = 0#64
              · rw [ite_eq_left hctx0] at hpost; subst hctx0
                sym => fsteps; tactic => exact hAfterErr hpost
              · rw [ite_eq_right hctx0] at hpost
                rcases hpost with ⟨errB, ReB, hmErrB, herrBr⟩
                by_cases herr0 : errB = 0#32
                · subst herr0
                  simp only [not_true_eq_false, ↓reduceIte] at herrBr
                  sym => fsteps; tactic => exact hAfterErr herrBr
                · rw [ite_eq_left herr0] at herrBr
                  clear hAfterErr
                  by_cases ha0 : accelR = 0#64
                  · subst ha0
                    simp only [not_true_eq_false, ↓reduceIte] at herrBr
                    sym => fsteps
                  · rw [ite_eq_left ha0] at herrBr
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i _J hJ _
                        exact ⟨fun _ mC => Q (0#64, ()) mC, fun _ _ _ _ => False,
                          hDec (rt, accelR, ()) mB (fun _ mC => Q (0#64, ()) mC)
                            (fun _ _ _ _ => False) herrBr,
                          fun _ mC hQC => hJ () mC hQC, fun _ _ _ _ hf => False.elim hf⟩
        clear hJs hTry hPut hDec
        by_cases hctx0 : ctx = 0#64
        · rw [ite_eq_left hctx0] at hspec; subst hctx0
          sym => fsteps; tactic => exact hAfter m hspec
        · rw [ite_eq_right hctx0] at hspec
          rcases hspec with ⟨uc, Rc, huc, hbr⟩
          by_cases huc0 : uc = 0#32
          · rw [ite_eq_left huc0] at hbr; subst huc0
            sym => fsteps; tactic => exact hAfter m hbr
          · rw [ite_eq_right huc0] at hbr
            rcases hbr with ⟨synced, hsync, hsyncBr⟩
            dsimp only [lkWhnfCtxSyncAt] at hsync
            rw [ite_eq_right hctx0] at hsync
            rcases hsync with ⟨env, cachedEnv, cachedVer, Rs, hms, hsyncEq⟩
            unfold lkWhnfCtxSyncCells at hms
            have hLookupRun : synced = true →
                wpRoInd ro Γ Ψ Q X
                  (Expr.call (as := [i64, i64]) (bs := [i64]) (rs := [i64]) "lk_whnf_cache_lookup"
                    (Arg.var (ctx + 8#64), Arg.var e, PUnit.unit) fun (p : Tup Val [i64]) =>
                    Expr.let_
                      { sig := [Ty.bits 64, Ty.bits 64]
                        code := OpCode.cmp CmpOp.ne (Ty.bits 64) Ty.bool (by decide)
                        args := (Arg.var p.1, Arg.imm 0, PUnit.unit) }
                      fun p_1 =>
                      Expr.jnz (Arg.var p_1.1)
                        (Expr.call (as := [i64]) (bs := []) (rs := [i64]) "lk_inc"
                          (Arg.var p.1, PUnit.unit) fun _ =>
                          Expr.ret (rs := [i64]) (Arg.var p.1, PUnit.unit))
                        (Expr.jump Js.1 PUnit.unit))
                  m := fun hst => by
              rw [ite_eq_right (by simp [hst])] at hsyncBr
              apply wpRoInd_call_of_spec; apply hLookup; dsimp only [vals, Arg.val]
              refine lkWhnfCacheLookupSpec_mono hsyncBr fun (hit, ()) m1 hpost1 => ?_
              dsimp only at hpost1
              by_cases hhit0 : hit = 0#64
              · subst hhit0
                simp only [not_true_eq_false, ↓reduceIte] at hpost1
                sym => fsteps; tactic => exact hAfter m1 hpost1
              · rw [ite_eq_left hhit0] at hpost1
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wpRoInd_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                    refine lkIncSpec_mono hpost1 fun () m2 hQ2 => ?_
                    exact hQ2
            have hFbRun : synced = false →
                (if fbCb = 0#64 then Q (0#64, ()) m
                 else Ψ fbCb [i64, i64, i64, i64] [i64] (rt, ctx, e, fbCtx, ()) m Q
                   (fun _ _ _ _ => False)) := fun hsf => by
              rw [ite_eq_left hsf] at hsyncBr; exact hsyncBr
            clear hLookup hInc hAfter hsyncBr
            by_cases hceNe : cachedEnv ≠ env
            · rw [ite_eq_left hceNe] at hsyncEq
              have hfb := hFbRun hsyncEq
              by_cases hfb0 : fbCb = 0#64
              · rw [ite_eq_left hfb0] at hfb; subst hfb0; sym => fsteps
              · rw [ite_eq_right hfb0] at hfb
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact ⟨Q, fun _ _ _ _ => False, hfb, fun (r, ()) m' hq => hq,
                      fun _ _ _ _ hf => False.elim hf⟩
            · rw [ite_eq_right hceNe] at hsyncEq
              have hceEq : cachedEnv = env := Classical.byContradiction fun h => hceNe h
              subst cachedEnv; clear hceNe
              by_cases henv0 : env = 0#64
              · rw [ite_eq_left henv0] at hsyncEq; subst henv0
                by_cases hcv0 : cachedVer = 0#64
                · subst hcv0
                  have hst : synced = true := by simpa using hsyncEq
                  sym => fsteps_nogrp; ftactic => exact hLookupRun hst
                · have hsf : synced = false := by rw [hsyncEq]; exact beq_false_of_ne hcv0
                  have hfb := hFbRun hsf
                  by_cases hfb0 : fbCb = 0#64
                  · rw [ite_eq_left hfb0] at hfb; subst hfb0; sym => fsteps
                  · rw [ite_eq_right hfb0] at hfb
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨Q, fun _ _ _ _ => False, hfb, fun (r, ()) m' hq => hq,
                          fun _ _ _ _ hf => False.elim hf⟩
              · rw [ite_eq_right henv0] at hsyncEq
                rcases hsyncEq with ⟨envVer, Re, hmev, hsyncEq⟩
                by_cases hveq : cachedVer = envVer
                · subst hveq
                  have hst : synced = true := by simpa using hsyncEq
                  sym => fsteps_nogrp; ftactic => exact hLookupRun hst
                · have hsf : synced = false := by rw [hsyncEq]; exact beq_false_of_ne hveq
                  have hfb := hFbRun hsf
                  by_cases hfb0 : fbCb = 0#64
                  · rw [ite_eq_left hfb0] at hfb; subst hfb0; sym => fsteps
                  · rw [ite_eq_right hfb0] at hfb
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨Q, fun _ _ _ _ => False, hfb, fun (r, ()) m' hq => hq,
                          fun _ _ _ _ hf => False.elim hf⟩

/-- `lk_cpp0_whnf_core_accel` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`, `lkDecCoreSpec`). -/
theorem lk_cpp0_whnf_core_accel_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ))
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec) :
    ∀ xs m Q X, lkCpp0WhnfCoreAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body xs m Q X :=
  lk_cpp0_whnf_core_accel_wp_gen ro Γ Ψ lkDecCoreSpec hLookup hInc hDec hTry hPut

/-- `lk_cpp0_mk_nat_lit_expr` FrameCalc WP proof (`Func.wp`). -/
theorem lk_cpp0_mk_nat_lit_expr_wp (Γ : Env)
    (hLit : Γ.Has "lk_lit_mk_nat" (lkLitMkSpec 0))
    (hELit : Γ.Has "lk_expr_mk_lit" lkExprMkLitSpec) :
    ∀ xs m Q X, lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec xs m Q X →
      Func.wp Γ lk_cpp0_mk_nat_lit_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_nat_lit_expr]
  rintro ⟨rt, natObj, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cpp0_mk_nat_lit_expr_body
  dsimp only [lkCpp0MkNatLitExprSpec] at hspec
  apply wp_call_of_spec; apply hLit; dsimp only [vals, Arg.val]
  refine lkLitMkSpec_mono hspec fun (lit, ()) m1 h1 => ?_
  by_cases hl0 : lit = 0#64
  · rw [ite_eq_left hl0] at h1; subst hl0; sym => fsteps
  · rw [ite_eq_right hl0] at h1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hELit; dsimp only [vals, Arg.val]
        refine lkExprMkLitSpec_mono h1 fun (r, ()) m2 h2 => ?_
        sym => fsteps

/-- `lk_cpp0_mk_nat_lit_expr` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_mk_nat_lit_expr_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLit : Γ.Has "lk_lit_mk_nat" (lkLitMkSpec 0))
    (hELit : Γ.Has "lk_expr_mk_lit" lkExprMkLitSpec) :
    ∀ xs m Q X, lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_mk_nat_lit_expr.body xs m Q X :=
  fun xs m Q X h => func_wp_to_wpRoInd (lk_cpp0_mk_nat_lit_expr_wp Γ hLit hELit xs m Q X h)

private theorem lkCpp0MkProdNatNatExprSpec_mono {rt head rc out : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec)
      (rt, head, rc, out, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec)
      (rt, head, rc, out, ()) m Q2 X2 := by
  dsimp only [lkCpp0MkProdNatNatExprSpec] at h ⊢
  refine lkCpp0MkNatLitExprSpec_mono h fun (rcE, ()) m1 h1 => ?_
  by_cases hrc0 : rcE = 0#64
  · rw [ite_eq_left hrc0] at h1 ⊢; exact lkDecCoreSpec_mono h1 fun _ m2 h2 => himp _ _ h2
  · rw [ite_eq_right hrc0] at h1 ⊢
    refine lkCpp0MkNatLitExprSpec_mono h1 fun (outE, ()) m2 h2 => ?_
    by_cases hout0 : outE = 0#64
    · rw [ite_eq_left hout0] at h2 ⊢; exact lkDecCoreSpec_mono h2 fun _ m3 h3 => himp _ _ h3
    · rw [ite_eq_right hout0] at h2 ⊢
      refine lkIncSpec_mono h2 fun () m3 h3 =>
        lkExprMkAppSpec_mono h3 fun (p1, ()) m4 h4 => ?_
      by_cases hp1 : p1 = 0#64
      · rw [ite_eq_left hp1] at h4 ⊢; exact lkDecCoreSpec_mono h4 fun _ m5 h5 => himp _ _ h5
      · rw [ite_eq_right hp1] at h4 ⊢; exact lkExprMkAppSpec_mono h4 himp

/-- `lk_cpp0_mk_prod_nat_nat_expr` FrameCalc WP proof (`Func.wp`), verifying automatic
`lean::scoped_obj_ref` RAII zero-leak OOM cleanup on every failure path! -/
theorem lk_cpp0_mk_prod_nat_nat_expr_wp (Γ : Env)
    (hNatLit : Γ.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec))
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X,
      lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec) xs m Q X →
      Func.wp Γ lk_cpp0_mk_prod_nat_nat_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_prod_nat_nat_expr]
  rintro ⟨rt, prodMkHead, rcNat, outNat, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cpp0_mk_prod_nat_nat_expr_body
  dsimp only [lkCpp0MkProdNatNatExprSpec] at hspec
  have hdec1 : ∀ (m0 : Mem 64) (P : Post [i32]) (E : XPost), P (0#32, ()) m0 →
      lkDecCoreSpec (rt, 1#64, ()) m0 P E := fun m0 P _ hp => by
    right; dsimp only [lkDecNonFreeSpec]
    rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))]; exact hp
  apply wp_call_of_spec; apply hNatLit; dsimp only [vals, Arg.val]
  refine lkCpp0MkNatLitExprSpec_mono hspec fun (rcE, ()) m1 h1 => ?_
  by_cases hrc0 : rcE = 0#64
  · rw [ite_eq_left hrc0] at h1; subst hrc0
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
        refine lkDecCoreSpec_mono h1 fun _ m2 hQ2 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
            exact hdec1 m2 _ _ (by sym => fsteps)
  · rw [ite_eq_right hrc0] at h1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hNatLit; dsimp only [vals, Arg.val]
        refine lkCpp0MkNatLitExprSpec_mono h1 fun (outE, ()) m2 h2 => ?_
        by_cases hout0 : outE = 0#64
        · rw [ite_eq_left hout0] at h2; subst hout0
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
              refine lkDecCoreSpec_mono h2 fun _ m3 hQ3 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                  refine hdec1 m3 _ _ ?_
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                      exact hdec1 m3 _ _ (by sym => fsteps)
        · rw [ite_eq_right hout0] at h2
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
              refine lkIncSpec_mono h2 fun () m3 h3 => ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val]
                  refine lkExprMkAppSpec_mono h3 fun (p1, ()) m4 h4 => ?_
                  by_cases hp1 : p1 = 0#64
                  · rw [ite_eq_left hp1] at h4; subst hp1
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                        refine lkDecCoreSpec_mono h4 fun _ m5 hQ5 => ?_
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine hdec1 m5 _ _ ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine hdec1 m5 _ _ ?_
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hDec
                                    dsimp only [vals, Arg.val]
                                    exact hdec1 m5 _ _ (by sym => fsteps)
                  · rw [ite_eq_right hp1] at h4
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val]
                        refine lkExprMkAppSpec_mono h4 fun (pairE, ()) m5 hQ5 => ?_
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                            refine hdec1 m5 _ _ ?_
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                refine hdec1 m5 _ _ ?_
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
                                    refine hdec1 m5 _ _ ?_
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hDec
                                        dsimp only [vals, Arg.val]
                                        exact hdec1 m5 _ _ (by sym => fsteps)

/-- `lk_cpp0_mk_prod_nat_nat_expr` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_mk_prod_nat_nat_expr_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hNatLit : Γ.Has "lk_cpp0_mk_nat_lit_expr"
      (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec))
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X,
      lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec) xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_mk_prod_nat_nat_expr.body xs m Q X :=
  fun xs m Q X h =>
    func_wp_to_wpRoInd (lk_cpp0_mk_prod_nat_nat_expr_wp Γ hNatLit hInc hDec hApp xs m Q X h)

/-- `lk_cpp0_mk_res_ok_pair_expr` FrameCalc WP proof (`Func.wp`), delegating pair construction to
`lk_cpp0_mk_prod_nat_nat_expr` and wrapping `Res.ok` with zero-leak OOM cleanup! -/
theorem lk_cpp0_mk_res_ok_pair_expr_wp (Γ : Env)
    (hProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec)))
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X,
      lkCpp0MkResOkPairExprSpec
        (lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec))
        xs m Q X →
      Func.wp Γ lk_cpp0_mk_res_ok_pair_expr.body xs m Q X := by
  dsimp [lk_cpp0_mk_res_ok_pair_expr]
  rintro ⟨rt, resOkHead, prodMkHead, rcNat, outNat, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cpp0_mk_res_ok_pair_expr_body
  dsimp only [lkCpp0MkResOkPairExprSpec] at hspec
  apply wp_call_of_spec; apply hProd; dsimp only [vals, Arg.val]
  refine lkCpp0MkProdNatNatExprSpec_mono hspec fun (pairE, ()) m1 h1 => ?_
  by_cases hpe0 : pairE = 0#64
  · rw [ite_eq_left hpe0] at h1; subst hpe0; sym => fsteps
  · rw [ite_eq_right hpe0] at h1
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        refine lkIncSpec_mono h1 fun () m2 h2 => ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hApp; dsimp only [vals, Arg.val]
            refine lkExprMkAppSpec_mono h2 fun (resE, ()) m3 hQ3 => ?_
            sym => fsteps

/-- `lk_cpp0_mk_res_ok_pair_expr` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_mk_res_ok_pair_expr_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hProd : Γ.Has "lk_cpp0_mk_prod_nat_nat_expr"
      (lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec)))
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hApp : Γ.Has "lk_expr_mk_app" lkExprMkAppSpec) :
    ∀ xs m Q X,
      lkCpp0MkResOkPairExprSpec
        (lkCpp0MkProdNatNatExprSpec (lkCpp0MkNatLitExprSpec (lkLitMkSpec 0) lkExprMkLitSpec))
        xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_mk_res_ok_pair_expr.body xs m Q X :=
  fun xs m Q X h =>
    func_wp_to_wpRoInd (lk_cpp0_mk_res_ok_pair_expr_wp Γ hProd hInc hApp xs m Q X h)

/-! ## 3. High-Fidelity Soundness Against Exact `Env/Spec.lean` & `JitWpBackend` -/

/-- **Zero-Overhead Pass-Through Theorem (`<= std3`):**
When `hooks == nullptr`, `accel_cb == nullptr`, `wp_mode_enabled == 0`, or `in_accel_hook != 0`,
`lk_cpp0_try_reduce_accel` returns `0#64` with `m' = m` and NEVER invokes any callback! -/
theorem lk_cpp0_try_reduce_accel_passthrough (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    {rt ctx hooks e : BitVec 64} {m : Mem 64}
    (hdis : hooks = 0#64 ∨
      ∃ (cb cbCtx : BitVec 64) (inHook wpMode : BitVec 32)
        (hits misses rej : BitVec 64) (R : Mem 64 → Prop),
        (lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆ R) m ∧
        (cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32)) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel.body (rt, ctx, hooks, e, ()) m
      (fun (r, ()) m' => r = 0#64 ∧ m' = m)
      (fun _ _ _ _ => False) := by
  dsimp only [lk_cpp0_try_reduce_accel]
  apply lk_cpp0_try_reduce_accel_wp ro Γ Ψ hScal hTag hGnd hGet hDec
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen]
  by_cases hh0 : hooks = 0#64
  · rw [ite_eq_left hh0]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right hh0]
    rcases hdis with rfl | ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, R, hm, hcond⟩
    · exact absurd rfl hh0
    · refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, R, hm, ?_⟩
      rw [ite_eq_left hcond]; exact ⟨rfl, rfl⟩

/-- **High-Fidelity Soundness & RAII Invariance of `lk_cpp0_try_reduce_accel` (`<= std3`):**
Universally quantified over ANY caller local context `_lctx : LkLocalCtx` (including
contradictory `lctx = [(x, False)]`!):
- On non-ground `e` (e.g. containing `False.elim (fvar x)` from contradictory `lctx`), rejects
  BEFORE calling `cb` (zero native execution!), restores `in_accel_hook = 0#32`, and returns `0#64`!
- On ground `e`, invokes `cb` under `LkWpAccelCallbackSound env P Ψ cb cbCtx`, ALWAYS restores
  `hooks->in_accel_hook = 0#32` via `~ScopedAccelGuard()`, and whenever returning `r ≠ 0#64`:
  `lkExprIsGround e = true ∧ ∃ H_out e', LkHeapMono H_in H_out ∧ lkExprIsGround e' = true ∧
  e'.Realizes H_out P r ∧ Env.Spec.LkWhnfRel env e e' ∧ Env.Spec.LkDefEqRel env e e'`! -/
theorem lk_cpp0_try_reduce_accel_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    {env : LkEnv} (_lctx : LkLocalCtx)
    {H_in : LkHeapMap} {P : LkPersistMap}
    {CbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    {rt ctx hooks ePtr cb cbCtx : BitVec 64} {wpMode : BitVec 32}
    {hits misses rej : BitVec 64} {e : LkExpr}
    {eHdr : LeanObjHdr} {R Re : Mem 64 → Prop} {m : Mem 64}
    (hhNe : hooks ≠ 0#64) (hcbNe : cb ≠ 0#64) (hwpNe : wpMode ≠ 0#32)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hreal : e.Realizes H_in P ePtr) (hbv : e.BVarRangeBounded)
    (hcbSound : LkWpAccelCallbackSound env P Ψ cb cbCtx CbMem)
    (hmHooks :
      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ CbMem rt ctx H_in ⋆ R) m)
    (hmHdr : (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) m)
    (hmData : eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data m)
    (hmArg : eHdr.tag = 5#8 → lkDataIsGround e.data = true →
      ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
        e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
        (cell64 (ePtr + 16#64) argPtr ⋆ Ra) m ∧
        lkExprObjDataAt argPtr aHdr a.data m)
    (herr : ctx ≠ 0#64 → ∀ m2, (CbMem rt ctx H_in ⋆ R) m2 →
      ∃ (err2 : BitVec 32) (Re2 : Mem 64 → Prop),
        (cell (t := i32) (ctx + 64#64) err2 ⋆ Re2) m2) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_try_reduce_accel.body (rt, ctx, hooks, ePtr, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∧
          ∃ (h' m'' r' : BitVec 64),
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' m'' r' ⋆ CbMem rt ctx H_in ⋆ R) m') ∨
        (r ≠ 0#64 ∧
          lkExprIsGround e = true ∧
          ∃ (H_out : LkHeapMap) (e' : LkExpr),
            LkHeapMono H_in H_out ∧
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
              CbMem rt ctx H_out ⋆ R) m' ∧
            lkExprIsGround e' = true ∧
            e'.Realizes H_out P r ∧
            LkWhnfRel env e e' ∧
            LkDefEqRel env e e'))
      (fun _ _ _ _ => False) := by
  dsimp only [lk_cpp0_try_reduce_accel]
  apply lk_cpp0_try_reduce_accel_wp ro Γ Ψ hScal hTag hGnd hGet hDec
  dsimp only [lkCpp0TryReduceAccelSpec, lkCpp0TryReduceAccelSpecGen]
  rw [ite_eq_right hhNe]
  refine ⟨cb, cbCtx, 0#32, wpMode, hits, misses, rej, CbMem rt ctx H_in ⋆ R,
    sep_cast hmHooks (by ac_rfl), ?_⟩
  rw [ite_eq_right (by simp [hcbNe, hwpNe])]
  rw [ite_eq_right (by simp [heNe, heNs])]
  refine ⟨eHdr, Re, hmHdr, ?_⟩
  by_cases htag : eHdr.tag ≠ 5#8
  · rw [ite_eq_left htag]
    intro m' hm'
    exact Or.inl ⟨rfl, hits, misses, rej + 1#64, sep_cast hm' (by ac_rfl)⟩
  · rw [ite_eq_right htag]
    have ht5 : eHdr.tag = 5#8 := Classical.byContradiction fun h => htag h
    refine ⟨e.data, hmData ht5, ?_⟩
    by_cases hng : lkDataIsGround e.data = false
    · rw [ite_eq_left hng]
      intro m' hm'
      exact Or.inl ⟨rfl, hits, misses, rej + 1#64, sep_cast hm' (by ac_rfl)⟩
    · rw [ite_eq_right hng]
      have hdg : lkDataIsGround e.data = true := bool_eq_true_of_ne_false hng
      have heg : lkExprIsGround e = true := (lkExpr_data_isGround_iff e hbv).mp hdg
      obtain ⟨f, a, argPtr, aHdr, Ra, heApp, haNe, haNs, hma, hmad⟩ := hmArg ht5 hdg
      refine ⟨argPtr, Ra, hma, ?_⟩
      rw [ite_eq_right (by simp [haNe, haNs])]
      refine ⟨aHdr, a.data, hmad, ?_⟩
      have hag : lkExprIsGround a = true := by
        rw [heApp] at heg; exact ((lkExprIsGround_app_iff f a).mp heg).2
      have habv : a.BVarRangeBounded := by rw [heApp] at hbv; exact hbv.2
      have hadg : lkDataIsGround a.data = true := (lkExpr_data_isGround_iff a habv).mpr hag
      rw [ite_eq_right (by simp [hadg])]
      intro m1 hm1
      refine hcbSound rt ctx hooks ePtr H_in e wpMode hits misses rej R m1 _ heg hreal
        (sep_cast hm1 (by ac_rfl)) ?_
      intro rawR m2 hres
      rcases hres with ⟨rfl, hm2⟩ |
          ⟨hrNe, hrNs, H_out, e', rHdr, rData, hmono, hm2, he'g, he'real, hro, hrdg, hwhnf, hdef⟩
      · refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, CbMem rt ctx H_in ⋆ R,
          sep_cast hm2 (by ac_rfl), ?_⟩
        rw [ite_eq_left rfl]
        by_cases hctx0 : ctx = 0#64
        · rw [ite_eq_left hctx0]
          intro m3 hm3
          exact Or.inl ⟨rfl, hits, misses + 1#64, rej, sep_cast hm3 (by ac_rfl)⟩
        · rw [ite_eq_right hctx0]
          obtain ⟨mH2, mCR2, hu2, hd2, hH2, hCR2⟩ := sep_iff.mp
            (sep_cast hm2 (by ac_rfl) :
              (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
                (CbMem rt ctx H_in ⋆ R)) m2)
          obtain ⟨err2, Re2, hErr2⟩ := herr hctx0 mCR2 hCR2
          have hErrM2 : (cell (t := i32) (ctx + 64#64) err2 ⋆
              (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ Re2)) m2 :=
            sep_cast (sep_iff.mpr ⟨mH2, mCR2, hu2, hd2, hH2, hErr2⟩) (by ac_rfl)
          refine ⟨err2, _, hErrM2, ?_⟩
          by_cases he2 : err2 = 0#32
          · rw [ite_eq_left he2]
            intro m3 hm3
            exact Or.inl ⟨rfl, hits, misses + 1#64, rej, sep_cast hm3 (by ac_rfl)⟩
          · rw [ite_eq_right he2]
            intro m3 hm3
            exact Or.inl ⟨rfl, hits, misses, rej, sep_cast hm3 (by ac_rfl)⟩
      · refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, CbMem rt ctx H_out ⋆ R,
          sep_cast hm2 (by ac_rfl), ?_⟩
        rw [ite_eq_right hrNe, ite_eq_right (by simp [hrNs])]
        refine ⟨rHdr, rData, hro, ?_⟩
        rw [ite_eq_right (by simp [hrdg])]
        intro m3 hm3
        exact Or.inr ⟨hrNe, heg, H_out, e', hmono, sep_cast hm3 (by ac_rfl),
          he'g, he'real, hwhnf, hdef⟩

/-- **End-to-End High-Fidelity `lk_cpp0_whnf_core_accel` Soundness Theorem (`<= std3`):**
Universally quantified over arbitrary local contexts `lctx : LkLocalCtx` (including
contradictory `lctx = [(x, False)]`), composes:
1. Ground `lk_whnf_cache_lookup` (`Env/ProofsWhnf.lean:lkWhnfProbeLookup_sound`),
2. `lk_cpp0_try_reduce_accel` (`LkWpAccelCallbackSound` + `ScopedAccelGuard` RAII!),
3. `lk_cpp0_whnf_cache_put_ground` (non-vacuous `hputSafe` carrying `hm3` + `WhnfCacheInv`!),
4. Vanilla fallback `LkFallbackWhnfSound` (parameterized by explicit `FbMem`):
Proves on EVERY exit path:
- EVERY returned `r ≠ 0#64` realizes `e'` in **EXACT `Env.Spec.LkWhnfRel env e e'`** and
  **`Env.Spec.LkDefEqRel env e e'`**,
- `hooks->in_accel_hook = 0#32` is preserved whenever `hooks ≠ 0#64 ∧ inHook = 0#32`, and
- `Env.Spec.WhnfCacheInv` is preserved! -/
theorem lk_cpp0_whnf_core_accel_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ))
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec)
    {env : LkEnv} (_lctx : LkLocalCtx)
    {H_in H_cache : LkHeapMap} {P : LkPersistMap}
    {CbMem FbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    {rt ctx hooks ePtr cb cbCtx fbCb fbCtx : BitVec 64}
    {es cap len : BitVec 64} {slots : List LkWhnfEntryVal}
    {inHook wpMode useCache : BitVec 32} {hits misses rej : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rc Rwc Rh Re : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_cache P slots)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hreal : e.Realizes H_in P ePtr) (hbv : e.BVarRangeBounded)
    (hcbSound : cb ≠ 0#64 → LkWpAccelCallbackSound env P Ψ cb cbCtx CbMem)
    (hfbSound : fbCb ≠ 0#64 → LkFallbackWhnfSound env P Ψ fbCb fbCtx FbMem)
    (hfbMem0 : hooks = 0#64 → fbCb ≠ 0#64 → ∃ F0, (FbMem rt ctx H_in ⋆ F0) m)
    (hfbMemH : hooks ≠ 0#64 → fbCb ≠ 0#64 →
      ∀ mC, CbMem rt ctx H_in mC → ∃ F1, (FbMem rt ctx H_in ⋆ F1) mC)
    (hctx : ctx = 0#64 ∨
      ((cell (t := i32) (ctx + 68#64) useCache ⋆ Rc) m ∧
       (hooks = 0#64 → ∃ err0 Re0, (cell (t := i32) (ctx + 64#64) err0 ⋆ Re0) m) ∧
       (hooks ≠ 0#64 → ∀ mB, (CbMem rt ctx H_in ⋆ Rh) mB →
         ∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB) ∧
       (useCache ≠ 0#32 →
         ∃ synced : Bool,
           lkWhnfCtxSyncAt ctx synced m ∧
           (synced = true →
             lkExprObjDataAt ePtr eHdr e.data m ∧
             cap.toNat = slots.length ∧ slots.length < 2 ^ 64 ∧
             (lkWhnfCacheMem (ctx + 8#64) es cap len ⋆ lkWhnfEntriesMem es slots ⋆ Rwc) m ∧
             (∀ hit, hit ≠ 0#64 → hit = lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
               (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length →
               ∃ (hHdr : LeanObjHdr) (Rinc : Mem 64 → Prop),
                 (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆ Rinc) m ∧
                 (hooks ≠ 0#64 → inHook = 0#32 →
                   ∃ Rinc',
                     (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc') m))))))
    (hhooks : hooks = 0#64 ∨
      ((lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
        CbMem rt ctx H_in ⋆ Rh) m ∧
       (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
         (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) m ∧
         (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data m) ∧
         (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
           ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
             e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
             (cell64 (ePtr + 16#64) argPtr ⋆ Ra) m ∧
             lkExprObjDataAt argPtr aHdr a.data m))))
    (hputSafe : ∀ (r : BitVec 64) (H_out : LkHeapMap) (e' : LkExpr) (mB : Mem 64),
      ctx ≠ 0#64 → r ≠ 0#64 → isTaggedScalar r = false →
      LkHeapMono H_in H_out → lkExprIsGround e' = true → e'.Realizes H_out P r →
      LkWhnfRel env e e' → LkDefEqRel env e e' →
      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
        CbMem rt ctx H_out ⋆ Rh) mB →
      (∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        (errB ≠ 0#32 →
          lkDecCoreSpec (rt, r, ()) mB
            (fun _ mC =>
              (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                (hits + 1#64) misses rej ⋆ Fh) mC) ∧
              (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
            (fun _ _ _ _ => False)) ∧
        (errB = 0#32 →
          ∃ ucB RcB, (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          (ucB ≠ 0#32 →
            lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨
         ∃ (H_out : LkHeapMap) (e' : LkExpr),
           e'.Realizes H_out P r ∧
           LkWhnfRel env e e' ∧
           LkDefEqRel env e e') ∧
        (hooks ≠ 0#64 → inHook = 0#32 →
          ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
        (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
          WhnfCacheInv env H_in H_c P slots'))
      (fun _ _ _ _ => False) := by
  let postQ : Post [i64] := fun r m' =>
    (r.1 = 0#64 ∨
     ∃ (H_out : LkHeapMap) (e' : LkExpr),
       e'.Realizes H_out P r.1 ∧ LkWhnfRel env e e' ∧ LkDefEqRel env e e') ∧
    (hooks ≠ 0#64 → inHook = 0#32 →
      ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
        (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
    (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
      WhnfCacheInv env H_in H_c P slots')
  change Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
    postQ (fun _ _ _ _ => False)
  apply lk_cpp0_whnf_core_accel_wp ro Γ Ψ hLookup hInc hDec hTry hPut
  dsimp only [lkCpp0WhnfCoreAccelSpec, lkCpp0WhnfCoreAccelSpecGen, lkCpp0WhnfAccelSpecCore]
  rw [ite_eq_right heNe]
  let runFallback (mF : Mem 64) : Prop :=
    if fbCb = 0#64 then postQ (0#64, ()) mF
    else Ψ fbCb [i64, i64, i64, i64] [i64] (rt, ctx, ePtr, fbCtx, ()) mF postQ
      (fun _ _ _ _ => False)
  let afterErr (accelR : BitVec 64) (mB : Mem 64) : Prop :=
    if accelR ≠ 0#64 then
      if ctx = 0#64 then postQ (accelR, ()) mB
      else ∃ (ucB : BitVec 32) (RcB : Mem 64 → Prop),
        (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
        if ucB = 0#32 then postQ (accelR, ()) mB
        else lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, ePtr, accelR, ()) mB
          (fun _ mC => postQ (accelR, ()) mC) (fun _ _ _ _ => False)
    else runFallback mB
  let afterPost : Post [i64] := fun (accelR, ()) mB =>
    if ctx = 0#64 then afterErr accelR mB
    else ∃ (errB : BitVec 32) (ReB : Mem 64 → Prop),
      (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
      if errB ≠ 0#32 then
        if accelR ≠ 0#64 then
          lkDecCoreSpec (rt, accelR, ()) mB (fun _ mC => postQ (0#64, ()) mC)
            (fun _ _ _ _ => False)
        else postQ (0#64, ()) mB
      else afterErr accelR mB
  have hrunFb0 : hooks = 0#64 → runFallback m := fun hh0 => by
    dsimp only [runFallback]
    by_cases hfb0 : fbCb = 0#64
    · rw [ite_eq_left hfb0]
      exact ⟨Or.inl rfl, fun h => absurd hh0 h, H_cache, slots, hinv⟩
    · rw [ite_eq_right hfb0]
      obtain ⟨F0, hmF0⟩ := hfbMem0 hh0 hfb0
      refine hfbSound hfb0 rt ctx ePtr H_in e F0 m postQ hreal hmF0 fun r m' hr => ?_
      rcases hr with ⟨rfl, _⟩ | ⟨H_out, e', _, _, hre', hwh, hde⟩
      · exact ⟨Or.inl rfl, fun h => absurd hh0 h, H_cache, slots, hinv⟩
      · exact ⟨Or.inr ⟨H_out, e', hre', hwh, hde⟩, fun h => absurd hh0 h, H_cache, slots, hinv⟩
  have hrunFbH : ∀ (h' mi' rj' : BitVec 64) (mB : Mem 64),
      hooks ≠ 0#64 →
      (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ CbMem rt ctx H_in ⋆ Rh) mB →
      runFallback mB := fun h' mi' rj' mB hhNe hmB => by
    dsimp only [runFallback]
    by_cases hfb0 : fbCb = 0#64
    · rw [ite_eq_left hfb0]
      refine ⟨Or.inl rfl, fun _ hin0 => ?_, H_cache, slots, hinv⟩
      rw [hin0] at hmB
      exact ⟨h', mi', rj', CbMem rt ctx H_in ⋆ Rh, sep_cast hmB (by ac_rfl)⟩
    · rw [ite_eq_right hfb0]
      obtain ⟨m12, mRh, hu0, hd0, h12, hRh⟩ := sep_iff.mp hmB
      obtain ⟨mH, mC, hu1, hd1, hH, hC⟩ := sep_iff.mp h12
      obtain ⟨F1, hFbC⟩ := hfbMemH hhNe hfb0 mC hC
      have hmFb : (FbMem rt ctx H_in ⋆
          (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ F1 ⋆ Rh)) mB := by
        have h1 : ((lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆
            (FbMem rt ctx H_in ⋆ F1)) ⋆ Rh) mB :=
          sep_iff.mpr ⟨m12, mRh, hu0, hd0, sep_iff.mpr ⟨mH, mC, hu1, hd1, hH, hFbC⟩, hRh⟩
        exact sep_cast h1 (by ac_rfl)
      refine hfbSound hfb0 rt ctx ePtr H_in e _ mB postQ hreal hmFb fun r m' hr => ?_
      rcases hr with ⟨rfl, hm'⟩ | ⟨H_out, e', _, hm', hre', hwh, hde⟩
      · refine ⟨Or.inl rfl, fun _ hin0 => ?_, H_cache, slots, hinv⟩
        rw [hin0] at hm'
        exact ⟨h', mi', rj', FbMem rt ctx H_in ⋆ F1 ⋆ Rh, sep_cast hm' (by ac_rfl)⟩
      · refine ⟨Or.inr ⟨H_out, e', hre', hwh, hde⟩, fun _ hin0 => ?_, H_cache, slots, hinv⟩
        rw [hin0] at hm'
        exact ⟨h', mi', rj', FbMem rt ctx H_out ⋆ F1 ⋆ Rh, sep_cast hm' (by ac_rfl)⟩
  have hfbObl0 : hooks = 0#64 → afterPost (0#64, ()) m := fun hh0 => by
    dsimp only [afterPost, afterErr]
    by_cases hctx0 : ctx = 0#64
    · rw [ite_eq_left hctx0, ite_eq_right (by intro h; exact h rfl)]; exact hrunFb0 hh0
    · rw [ite_eq_right hctx0]
      rcases hctx with h0 | ⟨_, herr0, _, _⟩
      · exact absurd h0 hctx0
      · obtain ⟨err0, Re0, hmE0⟩ := herr0 hh0
        refine ⟨err0, Re0, hmE0, ?_⟩
        by_cases he0' : err0 ≠ 0#32
        · rw [ite_eq_left he0', ite_eq_right (by intro h; exact h rfl)]
          exact ⟨Or.inl rfl, fun h => absurd hh0 h, H_cache, slots, hinv⟩
        · rw [ite_eq_right he0', ite_eq_right (by intro h; exact h rfl)]; exact hrunFb0 hh0
  have hfbOblH : ∀ (h' mi' rj' : BitVec 64) (mB : Mem 64),
      hooks ≠ 0#64 →
      (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ CbMem rt ctx H_in ⋆ Rh) mB →
      afterPost (0#64, ()) mB := fun h' mi' rj' mB hhNe hmB => by
    dsimp only [afterPost, afterErr]
    by_cases hctx0 : ctx = 0#64
    · rw [ite_eq_left hctx0, ite_eq_right (by intro h; exact h rfl)]
      exact hrunFbH h' mi' rj' mB hhNe hmB
    · rw [ite_eq_right hctx0]
      rcases hctx with h0 | ⟨_, _, herrH, _⟩
      · exact absurd h0 hctx0
      · obtain ⟨mH, mCR, hu, hd, hH, hCR⟩ := sep_iff.mp
          (sep_cast hmB (by ac_rfl) :
            (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆
              (CbMem rt ctx H_in ⋆ Rh)) mB)
        obtain ⟨errB, ReB, hmEB⟩ := herrH hhNe mCR hCR
        refine ⟨errB, lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ ReB,
          sep_cast (sep_iff.mpr ⟨mH, mCR, hu, hd, hH, hmEB⟩) (by ac_rfl), ?_⟩
        by_cases heB : errB ≠ 0#32
        · rw [ite_eq_left heB, ite_eq_right (by intro h; exact h rfl)]
          refine ⟨Or.inl rfl, fun _ hin0 => ?_, H_cache, slots, hinv⟩
          rw [hin0] at hmB
          exact ⟨h', mi', rj', CbMem rt ctx H_in ⋆ Rh, sep_cast hmB (by ac_rfl)⟩
        · rw [ite_eq_right heB, ite_eq_right (by intro h; exact h rfl)]
          exact hrunFbH h' mi' rj' mB hhNe hmB
  have hTryObl : lkCpp0TryReduceAccelSpecGen Ψ lkDecCoreSpec (rt, ctx, hooks, ePtr, ()) m afterPost
      (fun _ _ _ _ => False) := by
    dsimp only [lkCpp0TryReduceAccelSpecGen]
    by_cases hh0 : hooks = 0#64
    · rw [ite_eq_left hh0]; exact hfbObl0 hh0
    · rw [ite_eq_right hh0]
      rcases hhooks with rfl | ⟨hmH, hactive⟩
      · exact absurd rfl hh0
      · refine ⟨cb, cbCtx, inHook, wpMode, hits, misses, rej, CbMem rt ctx H_in ⋆ Rh,
          sep_cast hmH (by ac_rfl), ?_⟩
        by_cases hpass : cb = 0#64 ∨ wpMode = 0#32 ∨ inHook ≠ 0#32
        · rw [ite_eq_left hpass]; exact hfbOblH hits misses rej m hh0 hmH
        · rw [ite_eq_right hpass]
          have hcbNe : cb ≠ 0#64 := fun h => hpass (Or.inl h)
          have hwpNe : wpMode ≠ 0#32 := fun h => hpass (Or.inr (Or.inl h))
          have hin0 : inHook = 0#32 :=
            Classical.byContradiction fun h => hpass (Or.inr (Or.inr h))
          subst hin0
          obtain ⟨hmHdr, hmData, hmArg⟩ := hactive hcbNe hwpNe rfl
          rw [ite_eq_right (by simp [heNe, heNs])]
          refine ⟨eHdr, Re, hmHdr, ?_⟩
          by_cases htag : eHdr.tag ≠ 5#8
          · rw [ite_eq_left htag]
            intro m' hm'
            exact hfbOblH hits misses (rej + 1#64) m' hh0 (sep_cast hm' (by ac_rfl))
          · rw [ite_eq_right htag]
            have ht5 : eHdr.tag = 5#8 := Classical.byContradiction fun h => htag h
            refine ⟨e.data, hmData ht5, ?_⟩
            by_cases hng : lkDataIsGround e.data = false
            · rw [ite_eq_left hng]
              intro m' hm'
              exact hfbOblH hits misses (rej + 1#64) m' hh0 (sep_cast hm' (by ac_rfl))
            · rw [ite_eq_right hng]
              have hdg : lkDataIsGround e.data = true := bool_eq_true_of_ne_false hng
              have heg : lkExprIsGround e = true := (lkExpr_data_isGround_iff e hbv).mp hdg
              obtain ⟨f, a, argPtr, aHdr, Ra, heApp, haNe, haNs, hma, hmad⟩ := hmArg ht5 hdg
              refine ⟨argPtr, Ra, hma, ?_⟩
              rw [ite_eq_right (by simp [haNe, haNs])]
              refine ⟨aHdr, a.data, hmad, ?_⟩
              have hag : lkExprIsGround a = true := by
                rw [heApp] at heg; exact ((lkExprIsGround_app_iff f a).mp heg).2
              have habv : a.BVarRangeBounded := by rw [heApp] at hbv; exact hbv.2
              have hadg : lkDataIsGround a.data = true := (lkExpr_data_isGround_iff a habv).mpr hag
              rw [ite_eq_right (by simp [hadg])]
              intro m1 hm1
              refine hcbSound hcbNe rt ctx hooks ePtr H_in e wpMode hits misses rej Rh m1 _
                heg hreal (sep_cast hm1 (by ac_rfl)) ?_
              intro rawR m2 hres
              rcases hres with ⟨rfl, hm2⟩ |
                  ⟨hrNe, hrNs, H_out, e', rHdr, rData, hmono, hm2,
                   he'g, he'real, hro, hrdg, hwhnf, hdef⟩
              · refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, CbMem rt ctx H_in ⋆ Rh,
                  sep_cast hm2 (by ac_rfl), ?_⟩
                rw [ite_eq_left rfl]
                by_cases hctx0 : ctx = 0#64
                · rw [ite_eq_left hctx0]
                  intro m3 hm3
                  exact hfbOblH hits (misses + 1#64) rej m3 hh0 (sep_cast hm3 (by ac_rfl))
                · rw [ite_eq_right hctx0]
                  rcases hctx with h0 | ⟨_, _, herrH, _⟩
                  · exact absurd h0 hctx0
                  · obtain ⟨mH2, mCR2, hu2, hd2, hH2, hCR2⟩ := sep_iff.mp
                      (sep_cast hm2 (by ac_rfl) :
                        (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
                          (CbMem rt ctx H_in ⋆ Rh)) m2)
                    obtain ⟨err2, Re2, hmE2⟩ := herrH hh0 mCR2 hCR2
                    refine ⟨err2, lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ Re2,
                      sep_cast (sep_iff.mpr ⟨mH2, mCR2, hu2, hd2, hH2, hmE2⟩) (by ac_rfl), ?_⟩
                    by_cases he2 : err2 = 0#32
                    · rw [ite_eq_left he2]
                      intro m3 hm3
                      exact hfbOblH hits (misses + 1#64) rej m3 hh0 (sep_cast hm3 (by ac_rfl))
                    · rw [ite_eq_right he2]
                      intro m3 hm3
                      exact hfbOblH hits misses rej m3 hh0 (sep_cast hm3 (by ac_rfl))
              · refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, CbMem rt ctx H_out ⋆ Rh,
                  sep_cast hm2 (by ac_rfl), ?_⟩
                rw [ite_eq_right hrNe, ite_eq_right (by simp [hrNs])]
                refine ⟨rHdr, rData, hro, ?_⟩
                rw [ite_eq_right (by simp [hrdg])]
                intro m3 hm3
                have hm3' : (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
                    CbMem rt ctx H_out ⋆ Rh) m3 := sep_cast hm3 (by ac_rfl)
                dsimp only [afterPost, afterErr]
                by_cases hctx0 : ctx = 0#64
                · rw [ite_eq_left hctx0, ite_eq_left hrNe, ite_eq_left hctx0]
                  exact ⟨Or.inr ⟨H_out, e', he'real, hwhnf, hdef⟩,
                    fun _ _ => ⟨hits + 1#64, misses, rej, CbMem rt ctx H_out ⋆ Rh, hm3⟩,
                    H_cache, slots, hinv⟩
                · rw [ite_eq_right hctx0]
                  obtain ⟨errB, ReB, herrB, herrNe, herrZero⟩ :=
                    hputSafe rawR H_out e' m3 hctx0 hrNe hrNs hmono he'g he'real hwhnf hdef hm3'
                  refine ⟨errB, ReB, herrB, ?_⟩
                  by_cases heB : errB ≠ 0#32
                  · rw [ite_eq_left heB, ite_eq_left hrNe]
                    exact lkDecCoreSpec_mono (herrNe heB)
                      fun _ mC ⟨⟨Fh, hmFh⟩, H_c, slots', hinvC⟩ =>
                        ⟨Or.inl rfl, fun _ _ => ⟨hits + 1#64, misses, rej, Fh, hmFh⟩,
                         H_c, slots', hinvC⟩
                  · rw [ite_eq_right heB, ite_eq_left hrNe, ite_eq_right hctx0]
                    have heB0 : errB = 0#32 := Classical.byContradiction fun h => heB h
                    obtain ⟨ucB, RcB, hucB, hputB⟩ := herrZero heB0
                    refine ⟨ucB, RcB, hucB, ?_⟩
                    by_cases hucB0 : ucB = 0#32
                    · rw [ite_eq_left hucB0]
                      exact ⟨Or.inr ⟨H_out, e', he'real, hwhnf, hdef⟩,
                        fun _ _ => ⟨hits + 1#64, misses, rej, CbMem rt ctx H_out ⋆ Rh, hm3⟩,
                        H_cache, slots, hinv⟩
                    · rw [ite_eq_right hucB0]
                      exact lkCpp0WhnfCachePutGroundSpec_mono (hputB hucB0)
                        fun _ mC ⟨⟨Fh, hmFh⟩, H_c, slots', hinvC⟩ =>
                          ⟨Or.inr ⟨H_out, e', he'real, hwhnf, hdef⟩,
                           fun _ _ => ⟨hits + 1#64, misses, rej, Fh, hmFh⟩,
                           H_c, slots', hinvC⟩
  by_cases hctx0 : ctx = 0#64
  · rw [ite_eq_left hctx0]; exact hTryObl
  · rw [ite_eq_right hctx0]
    rcases hctx with h0 | ⟨hucCell, _, _, hucActive⟩
    · exact absurd h0 hctx0
    · refine ⟨useCache, Rc, hucCell, ?_⟩
      by_cases huc0 : useCache = 0#32
      · rw [ite_eq_left huc0]; exact hTryObl
      · rw [ite_eq_right huc0]
        obtain ⟨synced, hsyncAt, hsyncActive⟩ := hucActive huc0
        refine ⟨synced, hsyncAt, ?_⟩
        by_cases hsf : synced = false
        · rw [ite_eq_left hsf]
          rcases hhooks with hh0 | ⟨hmH, _⟩
          · exact hrunFb0 hh0
          · by_cases hh0 : hooks = 0#64
            · exact hrunFb0 hh0
            · exact hrunFbH hits misses rej m hh0 hmH
        · have hst : synced = true := bool_eq_true_of_ne_false hsf
          rw [ite_eq_right hsf]
          obtain ⟨hobj, hcap_eq, hlen_lt, hmWc, hincHit⟩ := hsyncActive hst
          dsimp only [lkWhnfCacheLookupSpec]
          rw [ite_eq_right (by simp [heNe, heNs])]
          refine ⟨eHdr, e.data, hobj, ?_⟩
          by_cases hng : lkDataIsGround e.data = false
          · rw [ite_eq_left hng]
            rw [ite_eq_right (by intro h; exact h rfl)]
            exact hTryObl
          · rw [ite_eq_right hng]
            by_cases hzero : cap = 0#64 ∨ es = 0#64
            · refine ⟨es, cap, len, lkWhnfEntriesMem es slots ⋆ Rwc, ?_⟩
              rw [ite_eq_left hzero]
              refine ⟨sep_cast hmWc (by ac_rfl), ?_⟩
              rw [ite_eq_right (by intro h; exact h rfl)]
              exact hTryObl
            · refine ⟨es, cap, len, Rwc, ?_⟩
              rw [ite_eq_right hzero]
              have hlen_pos : 0 < slots.length := by
                have hc0 : cap ≠ 0#64 := (not_or.mp hzero).1
                have hnz : cap.toNat ≠ 0 := fun hz => hc0 (BitVec.eq_of_toNat_eq hz)
                omega
              refine ⟨slots, hcap_eq, hlen_pos, hlen_lt, hmWc, ?_⟩
              generalize hhit_eq : lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
                (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length = hit
              by_cases hhit0 : hit = 0#64
              · subst hhit0
                rw [ite_eq_right (by intro h; exact h rfl)]
                exact hTryObl
              · rw [ite_eq_left hhit0]
                have hhit_ne : lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
                    (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length ≠ 0#64 :=
                  hhit_eq ▸ hhit0
                have ⟨_, e', hr', hwhnf⟩ :=
                  lkWhnfProbeLookup_sound (twoZoneWf_of_inv htz) hinv hreal
                    (cap - 1#64).toNat (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length hhit_ne
                rw [hhit_eq] at hr'
                dsimp only [lkIncSpec]
                by_cases hhs : hit = 0#64 ∨ isTaggedScalar hit = true
                · rw [ite_eq_left hhs]
                  refine ⟨Or.inr ⟨H_cache, e', hr', hwhnf, lkDefEqRel_of_whnf hwhnf⟩,
                    fun hhNe hin0 => ?_, H_cache, slots, hinv⟩
                  rcases hhooks with rfl | ⟨hmH, _⟩
                  · exact absurd rfl hhNe
                  · rw [hin0] at hmH
                    exact ⟨hits, misses, rej, CbMem rt ctx H_in ⋆ Rh, sep_cast hmH (by ac_rfl)⟩
                · rw [ite_eq_right hhs]
                  obtain ⟨hHdr, Rinc, hmHit, hmHitH⟩ := hincHit hit hhit0 hhit_eq.symm
                  by_cases hGuard : hooks ≠ 0#64 ∧ inHook = 0#32
                  · obtain ⟨Rinc', hmHit'⟩ := hmHitH hGuard.1 hGuard.2
                    refine ⟨hHdr,
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc',
                      sep_cast hmHit' (by ac_rfl), fun m2 hm2 => ?_⟩
                    exact ⟨Or.inr ⟨H_cache, e', hr', hwhnf, lkDefEqRel_of_whnf hwhnf⟩,
                      fun _ _ => ⟨hits, misses, rej,
                        LeanObjHdr.bytesRep.atPtr hit (lkIncRcN hHdr 1) ⋆ Rinc',
                        sep_cast hm2 (by ac_rfl)⟩,
                      H_cache, slots, hinv⟩
                  · refine ⟨hHdr, Rinc, hmHit, fun _ _ => ?_⟩
                    exact ⟨Or.inr ⟨H_cache, e', hr', hwhnf, lkDefEqRel_of_whnf hwhnf⟩,
                      fun hhNe hin0 => absurd ⟨hhNe, hin0⟩ hGuard,
                      H_cache, slots, hinv⟩

/-- **Arch-Parametric Mode-V `JitWpBackend` Composition Theorem (`<= std3`, `0` ISA imports!):**
Given ANY Mode-V zero-SFI, zero-fuel `JitWpBackend` `B` (instantiable with BOTH `jitWpA64Backend`
and `jitWpX64Backend`!), `LkEnvPinnedForLqb0 ns env`, and `LkKernelStd3Sound ns env gate`:
any C++0 callback `cb` over `CbMem` that recognizes `lkMkRunSafeLqb0WpApp`, checks `gate h`,
runs `B.compileMod m = .ok img` under `B.sem`, and marshals `decodeJitWpOk` into
`lkMkResOkPairExpr` unconditionally satisfies `LkWpAccelCallbackSound env P Ψ cb cbCtx CbMem`! -/
theorem lkWp_callbackSound_of_jitWpBackend {ns : LkAccelNames} {env : LkEnv}
    {gate : LkExpr → LkExpr → Prop} {P : LkPersistMap} {Ψ : CodeSpecEnv}
    {cb cbCtx : BitVec 64}
    {CbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    (B : JitWpBackend)
    (himpl :
      ∀ (rt ctx hooks ePtr : BitVec 64) (H_in : LkHeapMap) (e : LkExpr)
        (wpMode : BitVec 32) (hits misses rej : BitVec 64)
        (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
        lkExprIsGround e = true →
        e.Realizes H_in P ePtr →
        (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ CbMem rt ctx H_in ⋆ F) m →
        (∀ rawR m',
          ((rawR = 0#64 ∧
            (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
              CbMem rt ctx H_in ⋆ F) m') ∨
           (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
            ∃ (prog : Nat) (mod0 : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
              (h : LkExpr) (img : CodeImage) (obs : NativeObs)
              (H_out : LkHeapMap) (rHdr : LeanObjHdr),
              e = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h ∧
              decodeMod0 prog = some mod0 ∧
              B.compileMod mod0 = .ok img ∧
              gate h (lkMkCallSafeWithinType ns prog (encodeBytesU8 inBs) scrLen fuel) ∧
              img.Returns B.sem jitWpEntrySym
                (jitWpAbi inBs.length mod0.outLen scrLen mod0.maxDepth) #[inBs] obs ∧
              LkHeapMono H_in H_out ∧
              (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
                CbMem rt ctx H_out ⋆ F) m' ∧
              let res := decodeJitWpOk inBs.length mod0.outLen obs
              (lkMkResOkPairExpr ns res.1 res.2).Realizes H_out P rawR ∧
              lkExprObjDataAt rawR rHdr (lkMkResOkPairExpr ns res.1 res.2).data m')) →
          Q (rawR, ()) m') →
        Ψ cb [i64, i64, i64, i64] [i64] (rt, ctx, ePtr, cbCtx, ()) m Q (fun _ _ _ _ => False)) :
    LkWpAccelCallbackSound env P Ψ cb cbCtx CbMem := by
  intro rt ctx hooks ePtr H_in e wpMode hits misses rej F m Q heg hreal hm hQ
  refine himpl rt ctx hooks ePtr H_in e wpMode hits misses rej F m Q heg hreal hm ?_
  intro rawR m' hres
  apply hQ rawR m'
  rcases hres with ⟨rfl, hm'⟩ |
      ⟨hrNe, hrNs, prog, mod0, inBs, scrLen, fuel, h, img, obs, H_out, rHdr,
       heEq, hdec, hcomp, hgate, hret, hmono, hm', hrealR, hobjR⟩
  · exact Or.inl ⟨rfl, hm'⟩
  · right
    subst heEq
    have ⟨hwhnf, hdef, _, he'g⟩ :=
      lkWp_jitBackend_returns_whnfRel hpin hsound B hdec hcomp hgate hret
    let res := decodeJitWpOk inBs.length mod0.outLen obs
    exact ⟨hrNe, hrNs, H_out, lkMkResOkPairExpr ns res.1 res.2, rHdr,
      (lkMkResOkPairExpr ns res.1 res.2).data, hmono, hm', he'g, hrealR, hobjR,
      lkMkResOkPairExpr_data_isGround ns res.1 res.2, hwhnf, hdef⟩

/-- **Formal Bridge from Mutation-Tested `LkWhnfAccelTopSpec` / `lkVerifiedAccelKernel` to
`LkWpAccelCallbackSound` (`<= std3`):**
Any compiled C++0 callback `cb` implementing a kernel `K : LkAccelKernelModel` satisfying
`LkWhnfAccelTopSpec K` (in particular `lkVerifiedAccelKernel ns gate B.toSoundInterp`, whose weak
mutations are formally refuted in `TypeChecker/MutationTest.lean`!) unconditionally satisfies
`LkWpAccelCallbackSound env P Ψ cb cbCtx CbMem` for ANY arbitrary caller local context `lctx`! -/
theorem lkWp_callbackSound_of_topSpecKernel {K : LkAccelKernelModel}
    (htop : LkWhnfAccelTopSpec K)
    {env : LkEnv} (lctx : LkLocalCtx)
    {P : LkPersistMap} {Ψ : CodeSpecEnv} {cb cbCtx : BitVec 64}
    {CbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    (himpl :
      ∀ (rt ctx hooks ePtr : BitVec 64) (H_in : LkHeapMap) (e : LkExpr)
        (wpMode : BitVec 32) (hits misses rej : BitVec 64)
        (F : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]),
        lkExprIsGround e = true →
        e.Realizes H_in P ePtr →
        (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ CbMem rt ctx H_in ⋆ F) m →
        (∀ rawR m',
          ((rawR = 0#64 ∧
            (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
              CbMem rt ctx H_in ⋆ F) m') ∨
           (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
            ∃ (H_out : LkHeapMap) (e' : LkExpr) (rHdr : LeanObjHdr) (rData : BitVec 64),
              K.reducesTo env lctx true e e' ∧
              LkHeapMono H_in H_out ∧
              (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
                CbMem rt ctx H_out ⋆ F) m' ∧
              e'.Realizes H_out P rawR ∧
              lkExprObjDataAt rawR rHdr rData m' ∧
              lkDataIsGround rData = true)) →
          Q (rawR, ()) m') →
        Ψ cb [i64, i64, i64, i64] [i64] (rt, ctx, ePtr, cbCtx, ()) m Q (fun _ _ _ _ => False)) :
    LkWpAccelCallbackSound env P Ψ cb cbCtx CbMem := by
  intro rt ctx hooks ePtr H_in e wpMode hits misses rej F m Q heg hreal hm hQ
  refine himpl rt ctx hooks ePtr H_in e wpMode hits misses rej F m Q heg hreal hm ?_
  intro rawR m' hres
  apply hQ rawR m'
  rcases hres with ⟨rfl, hm'⟩ |
      ⟨hrNe, hrNs, H_out, e', rHdr, rData, hred, hmono, hm', hrealR, hobjR, hrdg⟩
  · exact Or.inl ⟨rfl, hm'⟩
  · have ⟨_, hwhnf, hdef, _, he'g⟩ := htop.reduces_sound env lctx true e e' hred
    exact Or.inr ⟨hrNe, hrNs, H_out, e', rHdr, rData, hmono, hm', he'g, hrealR, hobjR, hrdg,
      hwhnf, hdef⟩

/-- **End-to-End Arch-Parametric `lk_cpp0_whnf_core_accel` × `JitWpBackend` Theorem (`<= std3`):**
Composes `lk_cpp0_whnf_core_accel_sound` with `lkWp_callbackSound_of_jitWpBackend` for ANY
Mode-V zero-SFI `JitWpBackend` `B` (instantiated for BOTH `jitWpA64Backend` and `jitWpX64Backend`!)
and ANY arbitrary caller local context `lctx` (including contradictory `lctx = [(x, False)]`),
preserving `LkWhnfRel`/`LkDefEqRel`, `in_accel_hook = 0#32`, and `WhnfCacheInv`! -/
theorem lk_cpp0_whnf_core_accel_with_jitWpBackend (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ))
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec)
    {ns : LkAccelNames} {env : LkEnv} (lctx : LkLocalCtx)
    {gate : LkExpr → LkExpr → Prop}
    (hpin : LkEnvPinnedForLqb0 ns env)
    (hsound : LkKernelStd3Sound ns env gate)
    (B : JitWpBackend)
    {H_in H_cache : LkHeapMap} {P : LkPersistMap}
    {CbMem FbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    {rt ctx hooks ePtr cb cbCtx fbCb fbCtx : BitVec 64}
    {es cap len : BitVec 64} {slots : List LkWhnfEntryVal}
    {inHook wpMode useCache : BitVec 32} {hits misses rej : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rc Rwc Rh Re : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_cache P slots)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hreal : e.Realizes H_in P ePtr) (hbv : e.BVarRangeBounded)
    (hjitCb : cb ≠ 0#64 →
      ∀ (rt' ctx' hooks' ePtr' : BitVec 64) (H0 : LkHeapMap) (e0 : LkExpr)
        (wpM' : BitVec 32) (h0 m0 r0 : BitVec 64)
        (F : Mem 64 → Prop) (mS : Mem 64) (Q : Post [i64]),
        lkExprIsGround e0 = true →
        e0.Realizes H0 P ePtr' →
        (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) mS →
        (∀ rawR m',
          ((rawR = 0#64 ∧
            (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) m') ∨
           (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
            ∃ (prog : Nat) (mod0 : FlatMod0) (inBs : List UInt8) (scrLen fuel : Nat)
              (h : LkExpr) (img : CodeImage) (obs : NativeObs)
              (H_out : LkHeapMap) (rHdr : LeanObjHdr),
              e0 = lkMkRunSafeLqb0WpApp ns prog (encodeBytesU8 inBs) scrLen fuel h ∧
              decodeMod0 prog = some mod0 ∧
              B.compileMod mod0 = .ok img ∧
              gate h (lkMkCallSafeWithinType ns prog (encodeBytesU8 inBs) scrLen fuel) ∧
              img.Returns B.sem jitWpEntrySym
                (jitWpAbi inBs.length mod0.outLen scrLen mod0.maxDepth) #[inBs] obs ∧
              LkHeapMono H0 H_out ∧
              (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆
                CbMem rt' ctx' H_out ⋆ F) m' ∧
              let res := decodeJitWpOk inBs.length mod0.outLen obs
              (lkMkResOkPairExpr ns res.1 res.2).Realizes H_out P rawR ∧
              lkExprObjDataAt rawR rHdr (lkMkResOkPairExpr ns res.1 res.2).data m')) →
          Q (rawR, ()) m') →
        Ψ cb [i64, i64, i64, i64] [i64] (rt', ctx', ePtr', cbCtx, ()) mS Q (fun _ _ _ _ => False))
    (hfbSound : fbCb ≠ 0#64 → LkFallbackWhnfSound env P Ψ fbCb fbCtx FbMem)
    (hfbMem0 : hooks = 0#64 → fbCb ≠ 0#64 → ∃ F0, (FbMem rt ctx H_in ⋆ F0) m)
    (hfbMemH : hooks ≠ 0#64 → fbCb ≠ 0#64 →
      ∀ mC, CbMem rt ctx H_in mC → ∃ F1, (FbMem rt ctx H_in ⋆ F1) mC)
    (hctx : ctx = 0#64 ∨
      ((cell (t := i32) (ctx + 68#64) useCache ⋆ Rc) m ∧
       (hooks = 0#64 → ∃ err0 Re0, (cell (t := i32) (ctx + 64#64) err0 ⋆ Re0) m) ∧
       (hooks ≠ 0#64 → ∀ mB, (CbMem rt ctx H_in ⋆ Rh) mB →
         ∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB) ∧
       (useCache ≠ 0#32 →
         ∃ synced : Bool,
           lkWhnfCtxSyncAt ctx synced m ∧
           (synced = true →
             lkExprObjDataAt ePtr eHdr e.data m ∧
             cap.toNat = slots.length ∧ slots.length < 2 ^ 64 ∧
             (lkWhnfCacheMem (ctx + 8#64) es cap len ⋆ lkWhnfEntriesMem es slots ⋆ Rwc) m ∧
             (∀ hit, hit ≠ 0#64 → hit = lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
               (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length →
               ∃ (hHdr : LeanObjHdr) (Rinc : Mem 64 → Prop),
                 (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆ Rinc) m ∧
                 (hooks ≠ 0#64 → inHook = 0#32 →
                   ∃ Rinc',
                     (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc') m))))))
    (hhooks : hooks = 0#64 ∨
      ((lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
        CbMem rt ctx H_in ⋆ Rh) m ∧
       (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
         (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) m ∧
         (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data m) ∧
         (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
           ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
             e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
             (cell64 (ePtr + 16#64) argPtr ⋆ Ra) m ∧
             lkExprObjDataAt argPtr aHdr a.data m))))
    (hputSafe : ∀ (r : BitVec 64) (H_out : LkHeapMap) (e' : LkExpr) (mB : Mem 64),
      ctx ≠ 0#64 → r ≠ 0#64 → isTaggedScalar r = false →
      LkHeapMono H_in H_out → lkExprIsGround e' = true → e'.Realizes H_out P r →
      LkWhnfRel env e e' → LkDefEqRel env e e' →
      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
        CbMem rt ctx H_out ⋆ Rh) mB →
      (∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        (errB ≠ 0#32 →
          lkDecCoreSpec (rt, r, ()) mB
            (fun _ mC =>
              (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                (hits + 1#64) misses rej ⋆ Fh) mC) ∧
              (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
            (fun _ _ _ _ => False)) ∧
        (errB = 0#32 →
          ∃ ucB RcB, (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          (ucB ≠ 0#32 →
            lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨
         ∃ (H_out : LkHeapMap) (e' : LkExpr),
           e'.Realizes H_out P r ∧
           LkWhnfRel env e e' ∧
           LkDefEqRel env e e') ∧
        (hooks ≠ 0#64 → inHook = 0#32 →
          ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
        (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
          WhnfCacheInv env H_in H_c P slots'))
      (fun _ _ _ _ => False) :=
  lk_cpp0_whnf_core_accel_sound ro Γ Ψ hLookup hInc hDec hTry hPut lctx
    htz hinv heNe heNs hreal hbv
    (fun hcb => lkWp_callbackSound_of_jitWpBackend hpin hsound B (hjitCb hcb))
    hfbSound hfbMem0 hfbMemH hctx hhooks hputSafe

/-- **End-to-End Link Between Mutation-Tested `lkVerifiedAccelKernel` and Compiled C++0
`lk_cpp0_whnf_core_accel` (`<= std3`):**
Composes `lkVerifiedAccelKernel_satisfies_topSpec` + `lkWp_callbackSound_of_topSpecKernel` +
`lk_cpp0_whnf_core_accel_sound` for ANY `SoundInterp` `I` and ANY arbitrary local context `lctx`!
-/
theorem lk_cpp0_whnf_core_accel_of_verifiedKernel (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTry : Γ.Has "lk_cpp0_try_reduce_accel" (lkCpp0TryReduceAccelSpec Ψ))
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec)
    {ns : LkAccelNames} {env : LkEnv} (lctx : LkLocalCtx)
    {gate : LkEnv → LkExpr → LkExpr → Prop}
    (hsound : ∀ env', LkEnvPinnedForLqb0 ns env' → LkKernelStd3Sound ns env' (gate env'))
    (I : SoundInterp)
    {H_in H_cache : LkHeapMap} {P : LkPersistMap}
    {CbMem FbMem : BitVec 64 → BitVec 64 → LkHeapMap → Mem 64 → Prop}
    {rt ctx hooks ePtr cb cbCtx fbCb fbCtx : BitVec 64}
    {es cap len : BitVec 64} {slots : List LkWhnfEntryVal}
    {inHook wpMode useCache : BitVec 32} {hits misses rej : BitVec 64}
    {e : LkExpr} {eHdr : LeanObjHdr}
    {Rc Rwc Rh Re : Mem 64 → Prop} {m m_in : Mem 64}
    (htz : LkTwoZoneInv rt H_in P m_in)
    (hinv : WhnfCacheInv env H_in H_cache P slots)
    (heNe : ePtr ≠ 0#64) (heNs : isTaggedScalar ePtr = false)
    (hreal : e.Realizes H_in P ePtr) (hbv : e.BVarRangeBounded)
    (hkerCb : cb ≠ 0#64 →
      ∀ (rt' ctx' hooks' ePtr' : BitVec 64) (H0 : LkHeapMap) (e0 : LkExpr)
        (wpM' : BitVec 32) (h0 m0 r0 : BitVec 64)
        (F : Mem 64 → Prop) (mS : Mem 64) (Q : Post [i64]),
        lkExprIsGround e0 = true →
        e0.Realizes H0 P ePtr' →
        (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) mS →
        (∀ rawR m',
          ((rawR = 0#64 ∧
            (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆ CbMem rt' ctx' H0 ⋆ F) m') ∨
           (rawR ≠ 0#64 ∧ isTaggedScalar rawR = false ∧
            ∃ (H_out : LkHeapMap) (e' : LkExpr) (rHdr : LeanObjHdr) (rData : BitVec 64),
              (lkVerifiedAccelKernel ns gate I).reducesTo env lctx true e0 e' ∧
              LkHeapMono H0 H_out ∧
              (lkAccelHooksMem hooks' cb cbCtx 1#32 wpM' h0 m0 r0 ⋆
                CbMem rt' ctx' H_out ⋆ F) m' ∧
              e'.Realizes H_out P rawR ∧
              lkExprObjDataAt rawR rHdr rData m' ∧
              lkDataIsGround rData = true)) →
          Q (rawR, ()) m') →
        Ψ cb [i64, i64, i64, i64] [i64] (rt', ctx', ePtr', cbCtx, ()) mS Q (fun _ _ _ _ => False))
    (hfbSound : fbCb ≠ 0#64 → LkFallbackWhnfSound env P Ψ fbCb fbCtx FbMem)
    (hfbMem0 : hooks = 0#64 → fbCb ≠ 0#64 → ∃ F0, (FbMem rt ctx H_in ⋆ F0) m)
    (hfbMemH : hooks ≠ 0#64 → fbCb ≠ 0#64 →
      ∀ mC, CbMem rt ctx H_in mC → ∃ F1, (FbMem rt ctx H_in ⋆ F1) mC)
    (hctx : ctx = 0#64 ∨
      ((cell (t := i32) (ctx + 68#64) useCache ⋆ Rc) m ∧
       (hooks = 0#64 → ∃ err0 Re0, (cell (t := i32) (ctx + 64#64) err0 ⋆ Re0) m) ∧
       (hooks ≠ 0#64 → ∀ mB, (CbMem rt ctx H_in ⋆ Rh) mB →
         ∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB) ∧
       (useCache ≠ 0#32 →
         ∃ synced : Bool,
           lkWhnfCtxSyncAt ctx synced m ∧
           (synced = true →
             lkExprObjDataAt ePtr eHdr e.data m ∧
             cap.toNat = slots.length ∧ slots.length < 2 ^ 64 ∧
             (lkWhnfCacheMem (ctx + 8#64) es cap len ⋆ lkWhnfEntriesMem es slots ⋆ Rwc) m ∧
             (∀ hit, hit ≠ 0#64 → hit = lkWhnfProbeLookup slots (cap - 1#64).toNat ePtr
               (lkHashU64 ePtr &&& (cap - 1#64)).toNat slots.length →
               ∃ (hHdr : LeanObjHdr) (Rinc : Mem 64 → Prop),
                 (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆ Rinc) m ∧
                 (hooks ≠ 0#64 → inHook = 0#32 →
                   ∃ Rinc',
                     (LeanObjHdr.bytesRep.atPtr hit hHdr ⋆
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc') m))))))
    (hhooks : hooks = 0#64 ∨
      ((lkAccelHooksMem hooks cb cbCtx inHook wpMode hits misses rej ⋆
        CbMem rt ctx H_in ⋆ Rh) m ∧
       (cb ≠ 0#64 → wpMode ≠ 0#32 → inHook = 0#32 →
         (LeanObjHdr.bytesRep.atPtr ePtr eHdr ⋆ Re) m ∧
         (eHdr.tag = 5#8 → lkExprObjDataAt ePtr eHdr e.data m) ∧
         (eHdr.tag = 5#8 → lkDataIsGround e.data = true →
           ∃ (f a : LkExpr) (argPtr : BitVec 64) (aHdr : LeanObjHdr) (Ra : Mem 64 → Prop),
             e = .app f a ∧ argPtr ≠ 0#64 ∧ isTaggedScalar argPtr = false ∧
             (cell64 (ePtr + 16#64) argPtr ⋆ Ra) m ∧
             lkExprObjDataAt argPtr aHdr a.data m))))
    (hputSafe : ∀ (r : BitVec 64) (H_out : LkHeapMap) (e' : LkExpr) (mB : Mem 64),
      ctx ≠ 0#64 → r ≠ 0#64 → isTaggedScalar r = false →
      LkHeapMono H_in H_out → lkExprIsGround e' = true → e'.Realizes H_out P r →
      LkWhnfRel env e e' → LkDefEqRel env e e' →
      (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
        CbMem rt ctx H_out ⋆ Rh) mB →
      (∃ errB ReB, (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        (errB ≠ 0#32 →
          lkDecCoreSpec (rt, r, ()) mB
            (fun _ mC =>
              (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                (hits + 1#64) misses rej ⋆ Fh) mC) ∧
              (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
            (fun _ _ _ _ => False)) ∧
        (errB = 0#32 →
          ∃ ucB RcB, (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          (ucB ≠ 0#32 →
            lkCpp0WhnfCachePutGroundSpec (ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_core_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
      (fun (r, ()) m' =>
        (r = 0#64 ∨
         ∃ (H_out : LkHeapMap) (e' : LkExpr),
           e'.Realizes H_out P r ∧
           LkWhnfRel env e e' ∧
           LkDefEqRel env e e') ∧
        (hooks ≠ 0#64 → inHook = 0#32 →
          ∃ (h' mi' rj' : BitVec 64) (Fh : Mem 64 → Prop),
            (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode h' mi' rj' ⋆ Fh) m') ∧
        (∃ (H_c : LkHeapMap) (slots' : List LkWhnfEntryVal),
          WhnfCacheInv env H_in H_c P slots'))
      (fun _ _ _ _ => False) :=
  lk_cpp0_whnf_core_accel_sound ro Γ Ψ hLookup hInc hDec hTry hPut lctx
    htz hinv heNe heNs hreal hbv
    (fun hcb => lkWp_callbackSound_of_topSpecKernel
      (lkVerifiedAccelKernel_satisfies_topSpec ns gate hsound I) lctx (hkerCb hcb))
    hfbSound hfbMem0 hfbMemH hctx hhooks hputSafe

end

end LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
