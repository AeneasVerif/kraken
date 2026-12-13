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
    let afterPost : Post [i64] := fun (accelR, ()) mB =>
      if accelR ≠ 0#64 then
        if ctx = 0#64 then Q (accelR, ()) mB
        else ∃ (ucB : BitVec 32) (RcB : Mem 64 → Prop),
          (cell (t := i32) (ctx + 68#64) ucB ⋆ RcB) mB ∧
          if ucB = 0#32 then Q (accelR, ()) mB
          else lkCpp0WhnfCachePutGroundAllocSpec (rt, ctx + 8#64, e, accelR, ()) mB
            (fun _ mC => Q (accelR, ()) mC) (fun _ _ _ _ => False)
      else if ctx = 0#64 then runFallback mB
      else ∃ (errB : BitVec 32) (ReB : Mem 64 → Prop),
        (cell (t := i32) (ctx + 64#64) errB ⋆ ReB) mB ∧
        if errB ≠ 0#32 then Q (0#64, ()) mB else runFallback mB
    have hFlagPass : ¬ ((1#32 &&& 1#32) = 0#32 ∨ (1#32 &&& 6#32) ≠ 0#32) := by decide
    by_cases hctx0 : ctx = 0#64
    · rw [ite_eq_left hctx0] at hspec; subst hctx0
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨afterPost, fun _ _ _ _ => False,
            hTryGated (rt, 0#64, hooks, e, 1#32, ()) m afterPost (fun _ _ _ _ => False)
              (by dsimp only [lkCpp0TryReduceAccelGatedSpecGen]
                  rw [ite_eq_right hFlagPass]; exact hspec),
            ?_, fun _ _ _ _ hf => False.elim hf⟩
          rintro ⟨accelR, ⟨⟩⟩ mB hpost
          by_cases ha0 : accelR = 0#64
          · subst ha0
            simp only [afterPost, runFallback, not_true_eq_false, ↓reduceIte] at hpost
            by_cases hfb0 : fbCb = 0#64
            · rw [ite_eq_left hfb0] at hpost; subst hfb0; sym => fsteps
            · rw [ite_eq_right hfb0] at hpost
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨Q, fun _ _ _ _ => False, hpost, fun (r, ()) m' hq => hq,
                    fun _ _ _ _ hf => False.elim hf⟩
          · simp only [afterPost, ha0, not_false_eq_true, ↓reduceIte] at hpost
            sym => fsteps
    · rw [ite_eq_right hctx0] at hspec
      rcases hspec with ⟨uc, Rc, huc, hbr⟩
      by_cases huc0 : uc = 0#32
      · rw [ite_eq_left huc0] at hbr; subst huc0
        sym =>
          fsteps_nogrp
          ftactic =>
            refine ⟨afterPost, fun _ _ _ _ => False,
              hTryGated (rt, ctx, hooks, e, 1#32, ()) m afterPost (fun _ _ _ _ => False)
                (by dsimp only [lkCpp0TryReduceAccelGatedSpecGen]
                    rw [ite_eq_right hFlagPass]; exact hbr),
              ?_, fun _ _ _ _ hf => False.elim hf⟩
            rintro ⟨accelR, ⟨⟩⟩ mB hpost
            by_cases ha0 : accelR = 0#64
            · subst ha0
              simp only [afterPost, not_true_eq_false, ↓reduceIte, hctx0] at hpost
              rcases hpost with ⟨errB, ReB, hmErrB, herrBr⟩
              by_cases herr0 : errB = 0#32
              · subst herr0
                simp only [not_true_eq_false, ↓reduceIte, runFallback] at herrBr
                by_cases hfb0 : fbCb = 0#64
                · rw [ite_eq_left hfb0] at herrBr; subst hfb0; sym => fsteps
                · rw [ite_eq_right hfb0] at herrBr
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨Q, fun _ _ _ _ => False, herrBr, fun (r, ()) m' hq => hq,
                        fun _ _ _ _ hf => False.elim hf⟩
              · rw [ite_eq_left herr0] at herrBr; sym => fsteps
            · simp only [afterPost, ha0, not_false_eq_true, ↓reduceIte, hctx0] at hpost
              rcases hpost with ⟨ucB, RcB, hucB, hbrB⟩
              by_cases hucB0 : ucB = 0#32
              · rw [ite_eq_left hucB0] at hbrB; subst hucB0; sym => fsteps
              · rw [ite_eq_right hucB0] at hbrB
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    apply wpRoInd_call_of_spec; apply hPutAlloc; dsimp only [vals, Arg.val]
                    refine lkCpp0WhnfCachePutGroundAllocSpec_mono hbrB fun (cok, ()) mC hQ' => ?_
                    by_cases hcok : cok = 0#64
                    · subst hcok; sym => fsteps
                    · sym => fsteps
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
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine ⟨afterPost, fun _ _ _ _ => False,
                          hTryGated (rt, ctx, hooks, e, 1#32, ()) m1 afterPost
                            (fun _ _ _ _ => False)
                            (by dsimp only [lkCpp0TryReduceAccelGatedSpecGen]
                                rw [ite_eq_right hFlagPass]; exact hpost1),
                          ?_, fun _ _ _ _ hf => False.elim hf⟩
                        rintro ⟨accelR, ⟨⟩⟩ mB hpost
                        by_cases ha0 : accelR = 0#64
                        · subst ha0
                          simp only [afterPost, not_true_eq_false, ↓reduceIte, hctx0] at hpost
                          rcases hpost with ⟨errB, ReB, hmErrB, herrBr⟩
                          by_cases herr0 : errB = 0#32
                          · subst herr0
                            simp only [not_true_eq_false, ↓reduceIte, runFallback] at herrBr
                            by_cases hfb0 : fbCb = 0#64
                            · rw [ite_eq_left hfb0] at herrBr; subst hfb0; sym => fsteps
                            · rw [ite_eq_right hfb0] at herrBr
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨Q, fun _ _ _ _ => False, herrBr, fun (r, ()) m' hq => hq,
                                    fun _ _ _ _ hf => False.elim hf⟩
                          · rw [ite_eq_left herr0] at herrBr; sym => fsteps
                        · simp only [afterPost, ha0, not_false_eq_true, ↓reduceIte, hctx0] at hpost
                          rcases hpost with ⟨ucB, RcB, hucB, hbrB⟩
                          by_cases hucB0 : ucB = 0#32
                          · rw [ite_eq_left hucB0] at hbrB; subst hucB0; sym => fsteps
                          · rw [ite_eq_right hucB0] at hbrB
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wpRoInd_call_of_spec; apply hPutAlloc
                                dsimp only [vals, Arg.val]
                                refine lkCpp0WhnfCachePutGroundAllocSpec_mono hbrB
                                  fun (cok, ()) mC hQ' => ?_
                                by_cases hcok : cok = 0#64
                                · subst hcok; sym => fsteps
                                · sym => fsteps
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
    (hTryGated : Γ.Has "lk_cpp0_try_reduce_accel_gated" (lkCpp0TryReduceAccelGatedSpec Ψ))
    (hPutAlloc : Γ.Has "lk_cpp0_whnf_cache_put_ground_alloc" lkCpp0WhnfCachePutGroundAllocSpec) :
    ∀ xs m Q X, lkCpp0WhnfAccelSpec Ψ xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_cpp0_whnf_accel.body xs m Q X :=
  lk_cpp0_whnf_accel_wp_gen ro Γ Ψ lkDecCoreSpec hSynced hLookup hInc hTryGated hPutAlloc

end

end LeanQbe.T.Examples.LeanKernel.TypeChecker.ProofsAccelExt
