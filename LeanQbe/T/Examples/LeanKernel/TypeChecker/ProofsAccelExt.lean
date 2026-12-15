/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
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
# Extended FrameCalc WP Proofs for Cold-Cache Put & `type_checker::whnf` Entry (`ProofsAccelExt`)

Architecture-free (`0` ISA imports, `XPost := False`, `<= std3`, `0` `sorry`) WP proofs for the
extended C++0 acceleration entrypoints added in `TypeChecker/AccelHook.lean`:
1. `lk_cpp0_whnf_cache_put_ground_alloc_wp` (`Func.wp` & `Func.wpRoInd`): verifies cold-cache
   16-slot `c0_mheap_malloc` allocation, 16-slot zero-initialization, and ground insert.
2. `lk_cpp0_whnf_accel_wp_gen` & `lk_cpp0_whnf_accel_wp` (`Func.wpRoInd`): verifies the
   `type_checker::whnf` entry wrapper composing `lk_cpp0_whnf_ctx_is_synced`,
   `lk_whnf_cache_lookup`, `lk_cpp0_try_reduce_accel_gated(..., LK_WHNF_FLAG_DELTA)`,
   `lk_cpp0_whnf_cache_put_ground_alloc`, `ctx->last_err` OOM abort, and `fallback_cb`.
3. `whnfCacheInv_replicate_empty`: proves fresh zero-initialized `LkWhnfCache` slots trivially
   satisfy `Env.Spec.WhnfCacheInv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsWhnf
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.JitCommon
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.AccelHook
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Proofs
open scoped LeanQbe.T.FC

private theorem wpRoInd_call_of_spec {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Γ f as bs (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, h, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

private theorem bool_eq_true_of_ne_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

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

private theorem c0MheapMallocSpec_mono {mh sz : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : c0MheapMallocSpec (mh, sz, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    c0MheapMallocSpec (mh, sz, ()) m Q2 X2 := by
  rcases h with ⟨regs, live, R, hm, hq⟩
  exact ⟨regs, live, R, hm, fun p m' hp => himp _ _ (hq p m' hp)⟩

private theorem lkWhnfEntriesMem_append (base : BitVec 64) (xs ys : List LkWhnfEntryVal) :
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

private theorem replicate_snoc {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change x :: List.replicate (k + 1) x = x :: (List.replicate k x ++ [x])
    rw [ih]

private theorem lkWhnfEntriesMem_snoc (base : BitVec 64) (xs : List LkWhnfEntryVal)
    (e : LkWhnfEntryVal) :
    lkWhnfEntriesMem base (xs ++ [e]) =
      (lkWhnfEntriesMem base xs ⋆ e.atPtr (base + BitVec.ofNat 64 (xs.length * 24))) := by
  rw [lkWhnfEntriesMem_append]
  dsimp only [lkWhnfEntriesMem]
  rw [sep_emp]

private theorem region24_to_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ R) m := by
  have hsp : region p 24 = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) := by
    rw [← region_merge_eq (a := p) (n1 := 8) (n2 := 16) (n := 24) (by decide) (by decide),
      ← region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := 8) (n := 16) (by decide) (by decide),
      show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  rw [hsp] at hm
  obtain ⟨w0, h1⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast hm (by ac_rfl) :
      (region p 8 ⋆ (region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ R)) m))
  change (cell64 p w0 ⋆ _) m at h1
  obtain ⟨w1, h2⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h1 (by ac_rfl) :
      (region (p + 8#64) 8 ⋆ (cell64 p w0 ⋆ region (p + 16#64) 8 ⋆ R)) m))
  change (cell64 (p + 8#64) w1 ⋆ _) m at h2
  obtain ⟨w2, h3⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx)
    (sep_cast h2 (by ac_rfl) :
      (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ R)) m))
  change (cell64 (p + 16#64) w2 ⋆ _) m at h3
  exact ⟨w0, w1, w2, sep_cast h3 (by ac_rfl)⟩

private theorem lkCpp0WhnfCachePutGroundSpec_mono' {c key val : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) m Q2 X2 := by
  have hinc : ∀ {o : BitVec 64} {m0 : Mem 64} {P1 P2 : Post []} {E1 E2 : XPost},
      lkIncSpec (o, ()) m0 P1 E1 → (∀ r m', P1 r m' → P2 r m') → lkIncSpec (o, ()) m0 P2 E2 := by
    intro o m0 P1 P2 E1 E2 hi hp
    dsimp only [lkIncSpec] at hi ⊢
    by_cases hs : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hs] at hi ⊢; exact hp _ _ hi
    · rw [ite_eq_right hs] at hi ⊢
      rcases hi with ⟨hdr, R, hm, hk⟩
      exact ⟨hdr, R, hm, fun m' hm' => hp _ _ (hk m' hm')⟩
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
          refine hinc hbr3 fun () m1 h1' =>
            hinc h1' fun () m2 ⟨R2, hm2, hk⟩ => ⟨R2, hm2, fun m3 hm3 => himp _ _ (hk m3 hm3)⟩

private theorem lkCpp0WhnfCachePutGroundAllocSpec_mono {rt c key val : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : lkCpp0WhnfCachePutGroundAllocSpec (rt, c, key, val, ()) m Q1 X1)
    (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkCpp0WhnfCachePutGroundAllocSpec (rt, c, key, val, ()) m Q2 X2 := by
  dsimp only [lkCpp0WhnfCachePutGroundAllocSpec] at h ⊢
  by_cases hbad : c = 0#64 ∨ key = 0#64 ∨ val = 0#64 ∨
      isTaggedScalar key = true ∨ isTaggedScalar val = true
  · rw [ite_eq_left hbad] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨kh, vh, kd, vd, hko, hvo, hbr⟩
    refine ⟨kh, vh, kd, vd, hko, hvo, ?_⟩
    by_cases hng : lkDataIsGround kd = false ∨ lkDataIsGround vd = false
    · rw [ite_eq_left hng] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hng] at hbr ⊢
      rcases hbr with ⟨es, cap, len, Rc, hm, hbr2⟩
      refine ⟨es, cap, len, Rc, hm, ?_⟩
      by_cases hcold : cap = 0#64 ∧ es = 0#64
      · rw [ite_eq_left hcold] at hbr2 ⊢
        by_cases hrt0 : rt = 0#64
        · rw [ite_eq_left hrt0] at hbr2 ⊢; exact himp _ _ hbr2
        · rw [ite_eq_right hrt0] at hbr2 ⊢
          refine c0MheapMallocSpec_mono hbr2 fun (raw, ()) m1 h1 => ?_
          by_cases hr0 : raw = 0#64
          · rw [ite_eq_left hr0] at h1 ⊢; exact himp _ _ h1
          · rw [ite_eq_right hr0] at h1 ⊢
            rcases h1 with ⟨R1, hm1, hk⟩
            exact ⟨R1, hm1, fun m2 hm2 => lkCpp0WhnfCachePutGroundSpec_mono' (hk m2 hm2) himp⟩
      · rw [ite_eq_right hcold] at hbr2 ⊢
        exact lkCpp0WhnfCachePutGroundSpec_mono' hbr2 himp

private theorem lkWhnfCacheLookupSpec_mono' {c key : BitVec 64} {m : Mem 64}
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

private theorem lkIncSpec_mono' {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []} {X1 X2 : XPost}
    (h : lkIncSpec (o, ()) m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    lkIncSpec (o, ()) m Q2 X2 := by
  dsimp only [lkIncSpec] at h ⊢
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hskip] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hskip] at h ⊢
    rcases h with ⟨hdr, R, hm, hk⟩
    exact ⟨hdr, R, hm, fun m' hm' => himp _ _ (hk m' hm')⟩

public section

/-- Any list of empty (`state = 0`) cache slots trivially satisfies `Env.Spec.WhnfCacheInv`. -/
theorem whnfCacheInv_replicate_empty (env : LkEnv) (H_in H_out : LkHeapMap) (P : LkPersistMap)
    (n : Nat) :
    WhnfCacheInv env H_in H_out P (List.replicate n ⟨0#64, 0#64, 0#64⟩) := by
  intro ent hmem hst
  have heq := List.eq_of_mem_replicate hmem
  subst heq; cases hst

/-- `lk_cpp0_whnf_cache_put_ground_alloc` FrameCalc WP proof (`Func.wp`):
allocates a fresh 16-slot `LkWhnfCache` via `c0_mheap_malloc(&rt->mh, 384)` on cold cache
(`cap == 0 && entries == nullptr`), zero-initializes all 16 slots, and delegates to
`lk_cpp0_whnf_cache_put_ground`! -/
theorem lk_cpp0_whnf_cache_put_ground_alloc_wp (Γ : Env)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec) :
    ∀ xs m Q X, lkCpp0WhnfCachePutGroundAllocSpec xs m Q X →
      Func.wp Γ lk_cpp0_whnf_cache_put_ground_alloc.body xs m Q X := by
  dsimp [lk_cpp0_whnf_cache_put_ground_alloc]
  rintro ⟨rt, c, key, val, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_cpp0_whnf_cache_put_ground_alloc_body
  dsimp only [lkCpp0WhnfCachePutGroundAllocSpec] at hspec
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
                rw [ite_eq_left hks]; sym => fsteps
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
                      rw [ite_eq_left hvs]; sym => fsteps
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
                  clear hScal hGnd hMalloc hPut Fk hmk Fv hmv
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
                        clear hScal hGnd hMalloc hPut Fk hmk Fv hmv
                        sym => fsteps
                      · have hvg : lkDataIsGround vData = true := bool_eq_true_of_ne_false hvng
                        rw [ite_eq_right (by simp [hkg, hvg])] at hbr
                        simp only [hvg, ↓reduceIte]
                        clear hScal hGnd Fk hmk Fv hmv kHdr vHdr kData vData hkng hvng hkg hvg
                          hc0 hk0 hv0 hks hvs
                        rcases hbr with ⟨es, cap, len, Rc, hm, hbr2⟩
                        unfold lkWhnfCacheMem at hm
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            intro Js hJs
                            have hTail : ∀ mT,
                                lkCpp0WhnfCachePutGroundSpec (c, key, val, ()) mT Q
                                  (fun _ _ _ _ => False) → Js.1 () mT := fun mT hT => by
                              apply hJs.1 () mT
                              apply wp_call_of_spec; apply hPut; dsimp only [vals, Arg.val]
                              exact lkCpp0WhnfCachePutGroundSpec_mono' hT fun (r, ()) m2 hQ2 => hQ2
                            clear hJs hPut
                            by_cases hcold : cap = 0#64 ∧ es = 0#64
                            · rw [ite_eq_left hcold] at hbr2
                              rcases hcold with ⟨rfl, rfl⟩
                              by_cases hrt0 : rt = 0#64
                              · rw [ite_eq_left hrt0] at hbr2; subst hrt0; sym => fsteps
                              · rw [ite_eq_right hrt0] at hbr2
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; apply hMalloc
                                    dsimp only [vals, Arg.val]
                                    refine c0MheapMallocSpec_mono hbr2 fun (raw, ()) m1 h1 => ?_
                                    by_cases hr0 : raw = 0#64
                                    · rw [ite_eq_left hr0] at h1; subst hr0; sym => fsteps
                                    · rw [ite_eq_right hr0] at h1
                                      rcases h1 with ⟨R1, hm1, hk2⟩
                                      clear hMalloc hrt0 hm Rc
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_while_record (ts := [i64])
                                            (α := BitVec 64)
                                            (fun i => (i, ()))
                                            (fun i => 16 - i.toNat)
                                            (fun i => i.toNat ≤ 16)
                                            (fun i =>
                                              lkWhnfEntriesMem raw
                                                (List.replicate i.toNat ⟨0#64, 0#64, 0#64⟩) ⋆
                                              region (raw + BitVec.ofNat 64 (i.toNat * 24))
                                                ((16 - i.toNat) * 24))
                                            (lkWhnfCacheMem c 0#64 0#64 len ⋆ R1)
                                            (fun _L hL => hL 0#64 m1 (Nat.zero_le 16) (by
                                              simp only [BitVec.toNat_ofNat, Nat.zero_mod,
                                                Nat.zero_mul, Nat.sub_zero, List.replicate_zero,
                                                lkWhnfEntriesMem, emp_sep,
                                                show raw + BitVec.ofNat 64 0 = raw by simp]
                                              framecalc using hm1))
                                            fun _L i mI hi hmI ih => ?_
                                          dsimp only [Blocks.get] at hi ⊢
                                          by_cases hilt : i.toNat < 16
                                          · have hi_ult : i.ult 16#64 = true := by
                                              unfold BitVec.ult; simp [hilt]
                                            have hrem_eq : (16 - i.toNat) * 24 =
                                                24 + (16 - (i.toNat + 1)) * 24 := by omega
                                            have hmSp :
                                                (lkWhnfEntriesMem raw
                                                   (List.replicate i.toNat ⟨0#64, 0#64, 0#64⟩) ⋆
                                                 region (raw + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆
                                                 region (raw + BitVec.ofNat 64 ((i.toNat + 1) * 24))
                                                   ((16 - (i.toNat + 1)) * 24) ⋆
                                                 (lkWhnfCacheMem c 0#64 0#64 len ⋆ R1)) mI := by
                                              rw [hrem_eq,
                                                ← region_merge_eq
                                                  (a := raw + BitVec.ofNat 64 (i.toNat * 24))
                                                  (n1 := 24) (n2 := (16 - (i.toNat + 1)) * 24)
                                                  (by omega) (by omega),
                                                show raw + BitVec.ofNat 64 (i.toNat * 24) +
                                                    BitVec.ofNat 64 24 =
                                                  raw + BitVec.ofNat 64 ((i.toNat + 1) * 24) by
                                                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                                                  congr 2; omega] at hmI
                                              exact sep_cast hmI (by ac_rfl)
                                            obtain ⟨w0, w1, w2, hmC⟩ := region24_to_cells
                                              (by framecalc using hmSp :
                                                (region (raw + BitVec.ofNat 64 (i.toNat * 24)) 24 ⋆
                                                 (lkWhnfEntriesMem raw
                                                    (List.replicate i.toNat ⟨0#64, 0#64, 0#64⟩) ⋆
                                                  region (raw +
                                                      BitVec.ofNat 64 ((i.toNat + 1) * 24))
                                                    ((16 - (i.toNat + 1)) * 24) ⋆
                                                  lkWhnfCacheMem c 0#64 0#64 len ⋆ R1)) mI)
                                            have hmul : i * 24#64 =
                                                BitVec.ofNat 64 (i.toNat * 24) := by
                                              apply BitVec.eq_of_toNat_eq
                                              rw [BitVec.toNat_mul,
                                                show (24#64 : BitVec 64).toNat = 24 from rfl,
                                                BitVec.toNat_ofNat]
                                            rw [← hmul] at hmC
                                            have hi1 : (i + 1).toNat = i.toNat + 1 := by
                                              rw [BitVec.toNat_add,
                                                show (1 : BitVec 64).toNat = 1 from rfl,
                                                Nat.mod_eq_of_lt (by omega)]
                                            clear hmI hmSp
                                            sym =>
                                              fsteps
                                              tactic => rw [hi1]; omega
                                              tactic => rw [hi1]; omega
                                              tactic =>
                                                rename_i hmI'
                                                rw [hi1, replicate_snoc, lkWhnfEntriesMem_snoc,
                                                  List.length_replicate, ← hmul]
                                                unfold LkWhnfEntryVal.atPtr
                                                framecalc using hmI'
                                          · have hi_ult : i.ult 16#64 = false := by
                                              unfold BitVec.ult; simp [hilt]
                                            have hi16 : i.toNat = 16 := by omega
                                            rw [hi16] at hmI
                                            simp only [Nat.sub_self, Nat.zero_mul, region_zero,
                                              sep_emp] at hmI
                                            unfold lkWhnfCacheMem at hmI
                                            clear ih hi hilt hi16 hm1 hr0
                                            sym =>
                                              fsteps
                                              tactic =>
                                                rename_i m2 hm2
                                                have hm2' :
                                                    (lkWhnfCacheMem c raw 16#64 0#64 ⋆
                                                     lkWhnfEntriesMem raw
                                                       (List.replicate 16 ⟨0#64, 0#64, 0#64⟩) ⋆
                                                     R1) m2 := by
                                                  unfold lkWhnfCacheMem; framecalc using hm2
                                                exact hTail m2 (hk2 m2 hm2')
                            · rw [ite_eq_right hcold] at hbr2
                              by_cases hcap0 : cap = 0#64
                              · subst hcap0
                                have hesNe : es ≠ 0#64 := fun h => hcold ⟨rfl, h⟩
                                clear hcold hMalloc
                                sym => fsteps; tactic => exact hTail m hbr2
                              · clear hcold hMalloc
                                sym => fsteps; tactic => exact hTail m hbr2

/-- `lk_cpp0_whnf_cache_put_ground_alloc` lifted unconditionally to `Func.wpRoInd`. -/
theorem lk_cpp0_whnf_cache_put_ground_alloc_wpRoInd (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hScal : Γ.Has "lk_is_scalar" lkIsScalarSpec)
    (hGnd : Γ.Has "lk_expr_is_ground" lkExprIsGroundSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hPut : Γ.Has "lk_cpp0_whnf_cache_put_ground" lkCpp0WhnfCachePutGroundSpec) :
    ∀ xs m Q X, lkCpp0WhnfCachePutGroundAllocSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_cache_put_ground_alloc.body xs m Q X :=
  fun xs m Q X h =>
    func_wp_to_wpRoInd
      (lk_cpp0_whnf_cache_put_ground_alloc_wp Γ hScal hGnd hMalloc hPut xs m Q X h)

/-- `lk_cpp0_whnf_accel` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`, polymorphic in `decS`):
certifies the `type_checker::whnf` entry wrapper composing `lk_cpp0_whnf_ctx_is_synced`,
`lk_whnf_cache_lookup`, `lk_cpp0_try_reduce_accel_gated(..., LK_WHNF_FLAG_DELTA)`,
`lk_cpp0_whnf_cache_put_ground_alloc`, `ctx->last_err` OOM abort, and `fallback_cb`! -/
theorem lk_cpp0_whnf_accel_wp_gen (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (decS : Spec [i64, i64] [i32])
    (hSynced : Γ.Has "lk_cpp0_whnf_ctx_is_synced" lkCpp0WhnfCtxIsSyncedSpec)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" decS)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpecGen Ψ decS))
    (hPutAlloc : Γ.Has "lk_cpp0_whnf_cache_put_ground_alloc" lkCpp0WhnfCachePutGroundAllocSpec) :
    ∀ xs m Q X, lkCpp0WhnfAccelSpecGen Ψ decS xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body xs m Q X := by
  dsimp [lk_cpp0_whnf_accel]
  rintro ⟨rt, ctx, hooks, e, fbCb, fbCtx, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd lk_cpp0_whnf_accel_body
  dsimp only [lkCpp0WhnfAccelSpecGen, lkCpp0WhnfAccelSpecCore] at hspec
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
          else lkCpp0WhnfCachePutGroundAllocSpec (rt, ctx + 8#64, e, accelR, ()) mB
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
    have hFlagPass : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32) := by decide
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
          clear hJs Js hspec hSynced hLookup hInc
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨afterPost, fun _ _ _ _ => False,
                hTryGated (rt, ctx, hooks, e, 1#32, ()) mA afterPost (fun _ _ _ _ => False)
                  (by dsimp only [lkCpp0TryReduceAccelGatedSpecGen]
                      rw [ite_eq_right hFlagPass]; exact hA),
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
                          apply wpRoInd_call_of_spec; apply hPutAlloc; dsimp only [vals, Arg.val]
                          refine lkCpp0WhnfCachePutGroundAllocSpec_mono hbrB
                            fun (cok, ()) mC hQ' => ?_
                          by_cases hcok : cok = 0#64
                          · subst hcok; sym => fsteps
                          · sym => fsteps
              clear hJe hPutAlloc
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
        clear hJs hTryGated hPutAlloc hDec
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
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wpRoInd_call_of_spec; apply hSynced
                dsimp only [vals, Arg.val, lkCpp0WhnfCtxIsSyncedSpec]
                refine ⟨synced, hsync, ?_⟩
                by_cases hsf : synced = false
                · subst hsf
                  simp only [Bool.false_eq_true, ↓reduceIte] at hsyncBr ⊢
                  by_cases hfb0 : fbCb = 0#64
                  · rw [ite_eq_left hfb0] at hsyncBr; subst hfb0; sym => fsteps
                  · rw [ite_eq_right hfb0] at hsyncBr
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact ⟨Q, fun _ _ _ _ => False, hsyncBr, fun (r, ()) m' hq => hq,
                          fun _ _ _ _ hf => False.elim hf⟩
                · have hst : synced = true := bool_eq_true_of_ne_false hsf
                  subst hst
                  simp only [Bool.true_eq_false, ↓reduceIte] at hsyncBr ⊢
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wpRoInd_call_of_spec; apply hLookup; dsimp only [vals, Arg.val]
                      refine lkWhnfCacheLookupSpec_mono' hsyncBr fun (hit, ()) m1 hpost1 => ?_
                      by_cases hhit0 : hit = 0#64
                      · subst hhit0
                        simp only [not_true_eq_false, ↓reduceIte] at hpost1
                        sym => fsteps; tactic => exact hAfter m1 hpost1
                      · rw [ite_eq_left hhit0] at hpost1
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            apply wpRoInd_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
                            refine lkIncSpec_mono' hpost1 fun () m2 hQ2 => ?_
                            sym => fsteps

/-- `lk_cpp0_whnf_accel` FrameCalc WP proof (`Func.wpRoInd ro Γ Ψ`, `lkDecCoreSpec`). -/
theorem lk_cpp0_whnf_accel_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSynced : Γ.Has "lk_cpp0_whnf_ctx_is_synced" lkCpp0WhnfCtxIsSyncedSpec)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    (hPutAlloc : Γ.Has "lk_cpp0_whnf_cache_put_ground_alloc" lkCpp0WhnfCachePutGroundAllocSpec) :
    ∀ xs m Q X, lkCpp0WhnfAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body xs m Q X :=
  lk_cpp0_whnf_accel_wp_gen ro Γ Ψ lkDecCoreSpec hSynced hLookup hInc hDec hTryGated hPutAlloc

/-- **End-to-End Semantic Soundness of `LK_WHNF_FLAG_DELTA`-Gated `lk_cpp0_whnf_accel` (`<= std3`)**
Composes `lk_cpp0_whnf_accel_wp` (which invokes `lk_cpp0_try_reduce_accel_gated` with
`LK_WHNF_FLAG_DELTA = 1u`, cold-cache `lk_cpp0_whnf_cache_put_ground_alloc`, and `ctx->last_err`
OOM abort) with `LkWpAccelCallbackSound` and `LkFallbackWhnfSound`, certifying on EVERY exit path:
- every non-null return realizes `e'` in exact `Env.Spec.LkWhnfRel env e e'` & `LkDefEqRel`,
- `hooks->in_accel_hook = 0#32` is preserved whenever `hooks ≠ 0#64 ∧ inHook = 0#32`, and
- `Env.Spec.WhnfCacheInv` is preserved! -/
theorem lk_cpp0_whnf_accel_sound (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSynced : Γ.Has "lk_cpp0_whnf_ctx_is_synced" lkCpp0WhnfCtxIsSyncedSpec)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    (hPutAlloc : Γ.Has "lk_cpp0_whnf_cache_put_ground_alloc" lkCpp0WhnfCachePutGroundAllocSpec)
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
            lkCpp0WhnfCachePutGroundAllocSpec (rt, ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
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
  change Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
    postQ (fun _ _ _ _ => False)
  apply lk_cpp0_whnf_accel_wp ro Γ Ψ hSynced hLookup hInc hDec hTryGated hPutAlloc
  dsimp only [lkCpp0WhnfAccelSpec, lkCpp0WhnfAccelSpecGen, lkCpp0WhnfAccelSpecCore]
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
        else lkCpp0WhnfCachePutGroundAllocSpec (rt, ctx + 8#64, ePtr, accelR, ()) mB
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
      exact ⟨h', mi', rj', CbMem rt ctx H_in ⋆ Rh, by framecalc using hmB⟩
    · rw [ite_eq_right hfb0]
      obtain ⟨m12, mRh, hu0, hd0, h12, hRh⟩ := sep_iff.mp hmB
      obtain ⟨mH, mC, hu1, hd1, hH, hC⟩ := sep_iff.mp h12
      obtain ⟨F1, hFbC⟩ := hfbMemH hhNe hfb0 mC hC
      have hmFb : (FbMem rt ctx H_in ⋆
          (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ F1 ⋆ Rh)) mB := by
        have h1 : ((lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆
            (FbMem rt ctx H_in ⋆ F1)) ⋆ Rh) mB :=
          sep_iff.mpr ⟨m12, mRh, hu0, hd0, sep_iff.mpr ⟨mH, mC, hu1, hd1, hH, hFbC⟩, hRh⟩
        framecalc using h1
      refine hfbSound hfb0 rt ctx ePtr H_in e _ mB postQ hreal hmFb fun r m' hr => ?_
      rcases hr with ⟨rfl, hm'⟩ | ⟨H_out, e', _, hm', hre', hwh, hde⟩
      · refine ⟨Or.inl rfl, fun _ hin0 => ?_, H_cache, slots, hinv⟩
        rw [hin0] at hm'
        exact ⟨h', mi', rj', FbMem rt ctx H_in ⋆ F1 ⋆ Rh, by framecalc using hm'⟩
      · refine ⟨Or.inr ⟨H_out, e', hre', hwh, hde⟩, fun _ hin0 => ?_, H_cache, slots, hinv⟩
        rw [hin0] at hm'
        exact ⟨h', mi', rj', FbMem rt ctx H_out ⋆ F1 ⋆ Rh, by framecalc using hm'⟩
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
          (show (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆
              (CbMem rt ctx H_in ⋆ Rh)) mB by framecalc using hmB)
        obtain ⟨errB, ReB, hmEB⟩ := herrH hhNe mCR hCR
        have hsep : (cell (t := i32) (ctx + 64#64) errB ⋆
            (lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ ReB)) mB := by
          have h1 := sep_iff.mpr ⟨mH, mCR, hu, hd, hH, hmEB⟩
          framecalc using h1
        refine ⟨errB, lkAccelHooksMem hooks cb cbCtx inHook wpMode h' mi' rj' ⋆ ReB, hsep, ?_⟩
        by_cases heB : errB ≠ 0#32
        · rw [ite_eq_left heB, ite_eq_right (by intro h; exact h rfl)]
          refine ⟨Or.inl rfl, fun _ hin0 => ?_, H_cache, slots, hinv⟩
          rw [hin0] at hmB
          exact ⟨h', mi', rj', CbMem rt ctx H_in ⋆ Rh, by framecalc using hmB⟩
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
          by framecalc using hmH, ?_⟩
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
            exact hfbOblH hits misses (rej + 1#64) m' hh0 (by framecalc using hm')
          · rw [ite_eq_right htag]
            have ht5 : eHdr.tag = 5#8 := Classical.byContradiction fun h => htag h
            refine ⟨e.data, hmData ht5, ?_⟩
            by_cases hng : lkDataIsGround e.data = false
            · rw [ite_eq_left hng]
              intro m' hm'
              exact hfbOblH hits misses (rej + 1#64) m' hh0 (by framecalc using hm')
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
                heg hreal (by framecalc using hm1) ?_
              intro rawR m2 hres
              rcases hres with ⟨rfl, hm2⟩ |
                  ⟨hrNe, hrNs, H_out, e', rHdr, rData, hmono, hm2,
                   he'g, he'real, hro, hrdg, hwhnf, hdef⟩
              · refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, CbMem rt ctx H_in ⋆ Rh,
                  by framecalc using hm2, ?_⟩
                rw [ite_eq_left rfl]
                by_cases hctx0 : ctx = 0#64
                · rw [ite_eq_left hctx0]
                  intro m3 hm3
                  exact hfbOblH hits (misses + 1#64) rej m3 hh0 (by framecalc using hm3)
                · rw [ite_eq_right hctx0]
                  rcases hctx with h0 | ⟨_, _, herrH, _⟩
                  · exact absurd h0 hctx0
                  · obtain ⟨mH2, mCR2, hu2, hd2, hH2, hCR2⟩ := sep_iff.mp
                      (show (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆
                          (CbMem rt ctx H_in ⋆ Rh)) m2 by framecalc using hm2)
                    obtain ⟨err2, Re2, hmE2⟩ := herrH hh0 mCR2 hCR2
                    have hsep2 : (cell (t := i32) (ctx + 64#64) err2 ⋆
                        (lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ Re2)) m2 := by
                      have h1 := sep_iff.mpr ⟨mH2, mCR2, hu2, hd2, hH2, hmE2⟩
                      framecalc using h1
                    refine ⟨err2, lkAccelHooksMem hooks cb cbCtx 1#32 wpMode hits misses rej ⋆ Re2,
                      hsep2, ?_⟩
                    by_cases he2 : err2 = 0#32
                    · rw [ite_eq_left he2]
                      intro m3 hm3
                      exact hfbOblH hits (misses + 1#64) rej m3 hh0 (by framecalc using hm3)
                    · rw [ite_eq_right he2]
                      intro m3 hm3
                      exact hfbOblH hits misses rej m3 hh0 (by framecalc using hm3)
              · refine ⟨cb, cbCtx, 1#32, wpMode, hits, misses, rej, CbMem rt ctx H_out ⋆ Rh,
                  by framecalc using hm2, ?_⟩
                rw [ite_eq_right hrNe, ite_eq_right (by simp [hrNs])]
                refine ⟨rHdr, rData, hro, ?_⟩
                rw [ite_eq_right (by simp [hrdg])]
                intro m3 hm3
                have hm3' : (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode (hits + 1#64) misses rej ⋆
                    CbMem rt ctx H_out ⋆ Rh) m3 := by framecalc using hm3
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
                      exact lkCpp0WhnfCachePutGroundAllocSpec_mono (hputB hucB0)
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
          · rw [ite_eq_left hng, ite_eq_right (by intro h; exact h rfl)]
            exact hTryObl
          · rw [ite_eq_right hng]
            by_cases hzero : cap = 0#64 ∨ es = 0#64
            · refine ⟨es, cap, len, lkWhnfEntriesMem es slots ⋆ Rwc, ?_⟩
              rw [ite_eq_left hzero]
              refine ⟨by framecalc using hmWc, ?_⟩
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
                    exact ⟨hits, misses, rej, CbMem rt ctx H_in ⋆ Rh, by framecalc using hmH⟩
                · rw [ite_eq_right hhs]
                  obtain ⟨hHdr, Rinc, hmHit, hmHitH⟩ := hincHit hit hhit0 hhit_eq.symm
                  by_cases hGuard : hooks ≠ 0#64 ∧ inHook = 0#32
                  · obtain ⟨Rinc', hmHit'⟩ := hmHitH hGuard.1 hGuard.2
                    refine ⟨hHdr,
                      lkAccelHooksMem hooks cb cbCtx 0#32 wpMode hits misses rej ⋆ Rinc',
                      by framecalc using hmHit', fun m2 hm2 => ?_⟩
                    exact ⟨Or.inr ⟨H_cache, e', hr', hwhnf, lkDefEqRel_of_whnf hwhnf⟩,
                      fun _ _ => ⟨hits, misses, rej,
                        LeanObjHdr.bytesRep.atPtr hit (lkIncRcN hHdr 1) ⋆ Rinc',
                        by framecalc using hm2⟩,
                      H_cache, slots, hinv⟩
                  · refine ⟨hHdr, Rinc, hmHit, fun _ _ => ?_⟩
                    exact ⟨Or.inr ⟨H_cache, e', hr', hwhnf, lkDefEqRel_of_whnf hwhnf⟩,
                      fun hhNe hin0 => absurd ⟨hhNe, hin0⟩ hGuard,
                      H_cache, slots, hinv⟩

/-- **End-to-End Arch-Parametric `LK_WHNF_FLAG_DELTA`-Gated `lk_cpp0_whnf_accel` × `JitWpBackend`
Theorem (`<= std3`):**
Composes `lk_cpp0_whnf_accel_sound` with `lkWp_callbackSound_of_jitWpBackend` for ANY Mode-V
zero-SFI `JitWpBackend` `B` (both `jitWpA64Backend` and `jitWpX64Backend`) and ANY caller
local context `lctx` (including contradictory `lctx = [(x, False)]`)! -/
theorem lk_cpp0_whnf_accel_sound_with_jitWpBackend (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSynced : Γ.Has "lk_cpp0_whnf_ctx_is_synced" lkCpp0WhnfCtxIsSyncedSpec)
    (hLookup : Γ.Has "lk_whnf_cache_lookup" lkWhnfCacheLookupSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    (hPutAlloc : Γ.Has "lk_cpp0_whnf_cache_put_ground_alloc" lkCpp0WhnfCachePutGroundAllocSpec)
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
            lkCpp0WhnfCachePutGroundAllocSpec (rt, ctx + 8#64, ePtr, r, ()) mB
              (fun _ mC =>
                (∃ Fh, (lkAccelHooksMem hooks cb cbCtx 0#32 wpMode
                  (hits + 1#64) misses rej ⋆ Fh) mC) ∧
                (∃ H_c slots', WhnfCacheInv env H_in H_c P slots'))
              (fun _ _ _ _ => False))))) :
    Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body (rt, ctx, hooks, ePtr, fbCb, fbCtx, ()) m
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
  lk_cpp0_whnf_accel_sound ro Γ Ψ hSynced hLookup hInc hDec hTryGated hPutAlloc lctx
    htz hinv heNe heNs hreal hbv
    (fun hcb => lkWp_callbackSound_of_jitWpBackend hpin hsound B (hjitCb hcb))
    hfbSound hfbMem0 hfbMemH hctx hhooks hputSafe

end

end LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
