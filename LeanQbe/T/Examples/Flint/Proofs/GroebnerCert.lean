/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Groebner
public import LeanQbe.T.Examples.Flint.Spec.Groebner
public import LeanQbe.T.Examples.Flint.Proofs.GroebnerMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proofs for Proof-Carrying Gröbner Checkers (`Flint/Proofs/GroebnerCert.lean`)

`Γ`-parametric FrameCalc WP soundness (`<= std3`, `0` `sorry`) for Layer 2A proof-carrying
checkers:
* `gb_check_ideal_mem_wp`: proves `gb_check_ideal_mem` satisfies `gbCheckIdealMemSpec` (returning
  `1` unconditionally certifies `IdealMemCert.Valid Gs F ⟨d, Qs⟩`).
* `gb_check_ideal_mem_complex_zero_sound`: end-to-end corollary bridging `gb_check_ideal_mem`
  directly to `evalMpolyC F v = (0, 0)` on `V(Gs)` via `GroebnerMath.idealMemCert_sound`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Groebner
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

theorem fmpzMpolyArrayAt_all_canonical {st : PoolState} {p : BitVec 64}
    {Qs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyArrayAt st p Qs ⋆ R) m) :
    ∀ q ∈ Qs, mpolyIsCanonical q := by
  induction Qs generalizing p R with
  | nil => intro _ h; cases h
  | cons q qs ih =>
    simp only [FmpzMpolyArrayAt] at hm
    intro q' hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · obtain ⟨m1, _, _, _, hq, _⟩ :=
        sep_iff.mp (by framecalc using hm : (FmpzMpolyAt st p q' ⋆ _) m)
      obtain ⟨_, _, _, _, _, hcan, _⟩ := hq
      exact hcan
    · exact ih (by framecalc using hm : (FmpzMpolyArrayAt st (p + 40#64) qs ⋆ _) m) q' htl

theorem fmpzMpolyAtCap_to_at_sep {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {alloc : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (FmpzMpolyAtCap st p P alloc ⋆ R) m) : (FmpzMpolyAt st p P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, fmpzMpolyAtCap_to_at h1, h2⟩

theorem fmpzMpolyArrayAt_mono_sep {st st' : PoolState} {p : BitVec 64}
    {Gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : st.Extends st') (h : (FmpzMpolyArrayAt st p Gs ⋆ R) m) :
    (FmpzMpolyArrayAt st' p Gs ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact sep_iff.mpr ⟨m1, m2, hu, hd, FmpzMpolyArrayAt.mono hExt h1, h2⟩

theorem gb_retire_withDom {ctxPtr poolPtr arenaPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {P R : Mem 64 → Prop} {D : BitVec 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ WithDom P D ⋆ R) m) :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.retire D) ⋆ R) m := by
  have hm1 : (FlintArenaAt arenaPtr ar ⋆ MemDom D ⋆
      (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆ R)) m := by
    have h0 := withDom_toMemDom (by framecalc using hm : (WithDom P D ⋆ _) m)
    have h1 := mpolyCtxPtrs_unpack (by framecalc using h0 :
      (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
    framecalc using h1
  have hm2 := arena_absorb_memDom hm1
  have hm3 := mpolyCtxPtrs_pack (by framecalc using hm2 :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr (ar.retire D) ⋆ R) m)
  framecalc using hm3

theorem gb_retire_region40 {ctxPtr poolPtr arenaPtr p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ region p 40 ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.retire D) ⋆ R) m := by
  refine ⟨inRange p 40, ?_⟩
  rw [region_eq_memDom (a := p) (n := 40) (by decide)] at hm
  have h1 := mpolyCtxPtrs_unpack (by framecalc using hm :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have h2 := arena_absorb_memDom (by framecalc using h1 :
    (FlintArenaAt arenaPtr ar ⋆ MemDom (inRange p 40) ⋆ _) m)
  have h3 := mpolyCtxPtrs_pack (by framecalc using h2 :
    (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      FlintArenaAt arenaPtr (ar.retire (inRange p 40)) ⋆ R) m)
  framecalc using h3

private theorem gb_init_empty_slot {p : BitVec 64} {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnv : nv < 2 ^ 64)
    (hm : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) 0#64 ⋆
      cell64 (p + 24#64) 0#64 ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ R) m) :
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzMpolySlotCapNv p nv 0) D ⋆ R) m := by
  have hbuf : (FmpzMpolyBufAt p nv 0 [] [] ⋆ R) m := by
    have h0 : (cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆
        cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆ array64 0#64 [] ⋆
        array (t := i32) 0#64 [] ⋆ R) m := by
      simp only [array64, array, sep_emp]; framecalc using hm
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by framecalc using h0 :
      ((cell64 p 0#64 ⋆ cell64 (p + 8#64) 0#64 ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 0) ⋆
        cell64 (p + 24#64) (BitVec.ofNat 64 0) ⋆ cell64 (p + 32#64) (BitVec.ofNat 64 nv) ⋆
        array64 0#64 [] ⋆ array (t := i32) 0#64 []) ⋆ R) m)
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨0#64, 0#64, Nat.le_refl _, by decide, hnv, by simp, h1⟩, h2⟩
  have hslot : (FmpzMpolySlotCapNv p nv 0 ⋆ R) m := by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hbuf
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨0, [], [], rfl, h1⟩, h2⟩
  exact withDom_intro hslot

theorem gb_store_hdr5 {p w0 w1 w2 w3 w4 : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64)
    (hm : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
      cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ R) m) :
    let m1 := storeMem m i64 p 0#64
    let m2 := storeMem m1 i64 (p + 8#64) 0#64
    let m3 := storeMem m2 i64 (p + 16#64) 0#64
    let m4 := storeMem m3 i64 (p + 24#64) 0#64
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧
    ∃ D : BitVec 64 → Prop, (WithDom (FmpzMpolySlotCapNv p nv 0) D ⋆ R) m5 := by
  obtain ⟨h0, hm1⟩ := store_cell64 (a := p) (m := m) 0#64 (by framecalc using hm)
  obtain ⟨h1, hm2⟩ := store_cell64 (a := p + 8#64) (m := storeMem m i64 p 0#64) 0#64
    (by framecalc using hm1)
  obtain ⟨h2, hm3⟩ := store_cell64 (a := p + 16#64)
    (m := storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) 0#64
    (by framecalc using hm2)
  obtain ⟨h3, hm4⟩ := store_cell64 (a := p + 24#64)
    (m := storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64) i64 (p + 16#64) 0#64)
    0#64 (by framecalc using hm3)
  obtain ⟨h4, hm5⟩ := store_cell64 (a := p + 32#64)
    (m := storeMem (storeMem (storeMem (storeMem m i64 p 0#64) i64 (p + 8#64) 0#64)
      i64 (p + 16#64) 0#64) i64 (p + 24#64) 0#64)
    (BitVec.ofNat 64 nv) (by framecalc using hm4)
  exact ⟨h0, h1, h2, h3, h4, gb_init_empty_slot (m := _) hnv (by framecalc using hm5)⟩

theorem gb_store_hdr5_pair {p1 p2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : BitVec 64} {nv : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hnv : nv < 2 ^ 64)
    (hm : (cell64 p1 a0 ⋆ cell64 (p1 + 8#64) a1 ⋆ cell64 (p1 + 16#64) a2 ⋆
      cell64 (p1 + 24#64) a3 ⋆ cell64 (p1 + 32#64) a4 ⋆
      cell64 p2 b0 ⋆ cell64 (p2 + 8#64) b1 ⋆ cell64 (p2 + 16#64) b2 ⋆
      cell64 (p2 + 24#64) b3 ⋆ cell64 (p2 + 32#64) b4 ⋆ R) m) :
    let m1 := storeMem m i64 p1 0#64
    let m2 := storeMem m1 i64 (p1 + 8#64) 0#64
    let m3 := storeMem m2 i64 (p1 + 16#64) 0#64
    let m4 := storeMem m3 i64 (p1 + 24#64) 0#64
    let m5 := storeMem m4 i64 (p1 + 32#64) (BitVec.ofNat 64 nv)
    let m6 := storeMem m5 i64 p2 0#64
    let m7 := storeMem m6 i64 (p2 + 8#64) 0#64
    let m8 := storeMem m7 i64 (p2 + 16#64) 0#64
    let m9 := storeMem m8 i64 (p2 + 24#64) 0#64
    let m10 := storeMem m9 i64 (p2 + 32#64) (BitVec.ofNat 64 nv)
    storeOk m i64 p1 ∧ storeOk m1 i64 (p1 + 8#64) ∧ storeOk m2 i64 (p1 + 16#64) ∧
    storeOk m3 i64 (p1 + 24#64) ∧ storeOk m4 i64 (p1 + 32#64) ∧
    storeOk m5 i64 p2 ∧ storeOk m6 i64 (p2 + 8#64) ∧ storeOk m7 i64 (p2 + 16#64) ∧
    storeOk m8 i64 (p2 + 24#64) ∧ storeOk m9 i64 (p2 + 32#64) ∧
    ∃ D1 D2 : BitVec 64 → Prop,
      (WithDom (FmpzMpolySlotCapNv p1 nv 0) D1 ⋆
       WithDom (FmpzMpolySlotCapNv p2 nv 0) D2 ⋆ R) m10 := by
  obtain ⟨h0, h1, h2, h3, h4, D1, hm5⟩ :=
    gb_store_hdr5 (p := p1) (m := m) hnv (by framecalc using hm)
  obtain ⟨h5, h6, h7, h8, h9, D2, hm10⟩ :=
    gb_store_hdr5 (p := p2)
      (m := storeMem (storeMem (storeMem (storeMem (storeMem m i64 p1 0#64)
        i64 (p1 + 8#64) 0#64) i64 (p1 + 16#64) 0#64) i64 (p1 + 24#64) 0#64)
        i64 (p1 + 32#64) (BitVec.ofNat 64 nv))
      hnv (by framecalc using hm5)
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, D1, D2, by framecalc using hm10⟩

/-- **Layer 2A Proof-Carrying Ideal-Membership Checker WP Soundness (`<= std3`):**
`gb_check_ideal_mem` satisfies `gbCheckIdealMemSpec`: returning `1` unconditionally certifies
`IdealMemCert.Valid Gs F ⟨d, Qs⟩`. -/
theorem gb_check_ideal_mem_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec)
    (hComb : Γ.Has "gb_linear_comb" gbLinearCombSpec)
    (hEq : Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualSpec) :
    ∀ xs m Q X, gbCheckIdealMemSpec xs m Q X → Func.wp Γ gb_check_ideal_mem.body xs m Q X := by
  rintro ⟨ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ⟨⟩⟩ m Q X
    ⟨st, ar, F, Gs, Qs, d, R, hst, har, hnvF56, hGsLen, hQsLen, hGsNv, hQsNv, hScDen, hm, hQ⟩
  have hnvF : F.nvars < 2 ^ 64 := by omega
  have hQsCanon : ∀ q ∈ Qs, mpolyIsCanonical q :=
    fmpzMpolyArrayAt_all_canonical (by framecalc using hm : (FmpzMpolyArrayAt st qsPtr Qs ⋆ _) m)
  have hGsCanon : ∀ g ∈ Gs, mpolyIsCanonical g :=
    fmpzMpolyArrayAt_all_canonical (by framecalc using hm : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
  have hLcNv : (gbLinearComb F.nvars Qs Gs).nvars = F.nvars :=
    (gbLinearComb_isCanonical F.nvars Qs Gs
      (fun q hq => ⟨hQsNv q hq, hQsCanon q hq⟩)
      (fun g hg => ⟨hGsNv g hg, hGsCanon g hg⟩)).1
  obtain ⟨poolPtr, arenaPtr, hmCtx⟩ := mpolyCtxAt_to_ptrs
    (by framecalc using hm : (FlintPolyCtxAt ctxPtr st ar ⋆ _) m)
  have hmUnp := mpolyCtxPtrs_unpack (by framecalc using hmCtx :
    (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆ _) m)
  have hldPool : loadVal m i64 ctxPtr = some poolPtr :=
    loadVal_cell64 (by framecalc using hmUnp)
  dsimp only [Func.wp, gb_check_ideal_mem, gb_check_ideal_mem_body]
  wp_unfold; refine ⟨poolPtr, hldPool, ?_⟩
  -- Step 1: `bi_cmp(pool, scale, BI_ZERO)`
  refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, d, 0,
    cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
    FmpzMpolyAt st fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R,
    hst, hScDen, Or.inl ⟨by unfold isInlineInt; omega, rfl⟩, by framecalc using hmUnp, ?_⟩
  dsimp only
  fbranch hLeZero hPos
  · -- `d <= 0` → return `0`
    exact hQ 0#64 st ar m (Or.inl rfl) hst (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (fun h => absurd h (by decide)) hm
  · have hdPos : 0 < d := by
      by_cases h1 : d < 0
      · simp only [cmpInt64, h1, ↓reduceIte] at hPos
        exact absurd hPos (by decide)
      · by_cases h2 : d = 0
        · subst h2; exact absurd hPos (by decide)
        · omega
    -- Load `nv = f->nvars` and `arena = ctx->arena`
    obtain ⟨mFA, mFB, huF, hdFsep, hFA, hFB⟩ := sep_iff.mp
      (by framecalc using hmUnp : (FmpzMpolyAt st fPtr F ⋆ _) m)
    obtain ⟨allocF, hCapFA⟩ := fmpzMpolyAt_to_atCap hnvF hFA
    have hmCapF : (FmpzMpolyAtCap st fPtr F allocF ⋆ _) m :=
      sep_iff.mpr ⟨mFA, mFB, huF, hdFsep, hCapFA, hFB⟩
    obtain ⟨dF, hmDomF⟩ := withDom_intro
      (by framecalc using hmCapF : (FmpzMpolyAtCap st fPtr F allocF ⋆ _) m)
    have hldNv : loadVal m i64 (fPtr + 32#64) = some (BitVec.ofNat 64 F.nvars) := by
      obtain ⟨_, cPtr, ePtr, hs, cTail, eTail, _, _, _, _, _, _, _, _, hcs⟩ := hCapFA
      have h0 : (cell64 (fPtr + 32#64) (BitVec.ofNat 64 F.nvars) ⋆
          (cell64 fPtr cPtr ⋆ cell64 (fPtr + 8#64) ePtr ⋆
           cell64 (fPtr + 16#64) (BitVec.ofNat 64 F.terms.length) ⋆
           cell64 (fPtr + 24#64) (BitVec.ofNat 64 allocF) ⋆
           array64 cPtr (hs ++ cTail) ⋆
           array (t := i32) ePtr (mpolyEncodeExps F.terms ++ eTail))) mFA := by
        framecalc using hcs
      exact loadVal_cell64 (by
        have h1 := sep_iff.mpr ⟨mFA, mFB, huF, hdFsep, h0, hFB⟩
        framecalc using h1)
    have hldArena : loadVal m i64 (ctxPtr + 8#64) = some arenaPtr :=
      loadVal_cell64 (by framecalc using hmUnp)
    wp_unfold; refine ⟨BitVec.ofNat 64 F.nvars, hldNv, arenaPtr, hldArena, ?_⟩
    -- Step 2: `lhs = fmpz_mpoly_arena_alloc(arena, 40)`
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar,
      cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
      WithDom (FmpzMpolyAtCap st fPtr F allocF) dF ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R,
      har, by framecalc using hmDomF, ?_⟩
    dsimp only; intro lhsPtr m1 hAlloc1
    have hal40 : ((if BitVec.toNat (40 : BitVec 64) = 0 then 8
        else BitVec.toNat (40 : BitVec 64)) + 7) / 8 * 8 = 40 := by decide
    -- Step 3: `rhs = fmpz_mpoly_arena_alloc(arena, 40)`
    rcases hAlloc1 with ⟨rfl, hm1⟩ | ⟨_, hLhsNe, h40L, hwfAr1, hExtAr1, hm1⟩
    · -- `lhs == 0` → second alloc still runs in C0 (`lhs` and `rhs` both allocated before `if`)
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar,
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        WithDom (FmpzMpolyAtCap st fPtr F allocF) dF ⋆
        FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R,
        har, by framecalc using hm1, ?_⟩
      dsimp only; intro rhsPtr m2 hAlloc2
      have hRet0 : ∀ ar2 m2', ar2.Wf → ar.Extends ar2 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆
           WithDom (FmpzMpolyAtCap st fPtr F allocF) dF ⋆
           FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R) m2' →
          Q (0#64, ()) m2' := fun ar2 m2' hwf2 hExt2 hm2' => by
        have hmF := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hm2' :
          (WithDom (FmpzMpolyAtCap st fPtr F allocF) dF ⋆ _) m2'))
        have hmCtx2 := mpolyCtxPtrs_to_at (by framecalc using hmF :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ar2 ⋆ _) m2')
        exact hQ 0#64 st ar2 m2' (Or.inl rfl) hst (PoolState.Extends.refl st) hwf2 hExt2
          (fun h => absurd h (by decide)) (by framecalc using hmCtx2)
      rcases hAlloc2 with ⟨rfl, hm2⟩ | ⟨_, _, _, hwfAr2, hExtAr2, hm2⟩
      · fbranch h1 h2
        · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
              FlintArenaAt arenaPtr ar ⋆ _) m2)
          exact hRet0 ar m2 har (ArenaState.Extends.refl ar) (by framecalc using hmP)
        · exact absurd rfl h2
      · rw [hal40] at hwfAr2 hExtAr2 hm2
        fbranch h1 h2
        · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
            (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
              FlintArenaAt arenaPtr (ar.bump 40) ⋆ _) m2)
          obtain ⟨Dr, hmR⟩ := gb_retire_region40 (by framecalc using hmP :
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.bump 40) ⋆ region rhsPtr 40 ⋆ _) m2)
          exact hRet0 ((ar.bump 40).retire Dr) m2 (ArenaState.Wf.retire hwfAr2)
            (ArenaState.Extends.trans hExtAr2 (ArenaState.Extends.retire _ _))
            (by framecalc using hmR)
        · exact absurd rfl h2
    · rw [hal40] at h40L hwfAr1 hExtAr1 hm1
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.bump 40,
        region lhsPtr 40 ⋆
        cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
        WithDom (FmpzMpolyAtCap st fPtr F allocF) dF ⋆
        FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R,
        hwfAr1, by framecalc using hm1, ?_⟩
      dsimp only; intro rhsPtr m2 hAlloc2
      have hRet0 : ∀ st2 ar2 m2', st2.Wf → st.Extends st2 → ar2.Wf → ar.Extends ar2 →
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆
           WithDom (FmpzMpolyAtCap st2 fPtr F allocF) dF ⋆
           FmpzMpolyArrayAt st2 gensPtr Gs ⋆ FmpzMpolyArrayAt st2 qsPtr Qs ⋆ R) m2' →
          Q (0#64, ()) m2' := fun st2 ar2 m2' hst2 hExtSt2 hwf2 hExt2 hm2' => by
        have hmF := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hm2' :
          (WithDom (FmpzMpolyAtCap st2 fPtr F allocF) dF ⋆ _) m2'))
        have hmCtx2 := mpolyCtxPtrs_to_at (by framecalc using hmF :
          (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st2 ar2 ⋆ _) m2')
        exact hQ 0#64 st2 ar2 m2' (Or.inl rfl) hst2 hExtSt2 hwf2 hExt2
          (fun h => absurd h (by decide)) (by framecalc using hmCtx2)
      rcases hAlloc2 with ⟨rfl, hm2⟩ | ⟨_, hRhsNe, h40R, hwfAr2, hExtAr2, hm2⟩
      · -- `rhs == 0` → retire `lhs` and return `0`
        fbranch h1 h2
        · exact absurd h1 hLhsNe
        · fbranch h3 h4
          · have hmP := mpolyCtxPtrs_pack (by framecalc using hm2 :
              (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
                FlintArenaAt arenaPtr (ar.bump 40) ⋆ _) m2)
            obtain ⟨Dl, hmL⟩ := gb_retire_region40 (by framecalc using hmP :
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st (ar.bump 40) ⋆ region lhsPtr 40 ⋆ _) m2)
            exact hRet0 st ((ar.bump 40).retire Dl) m2 hst (PoolState.Extends.refl st)
              (ArenaState.Wf.retire hwfAr1)
              (ArenaState.Extends.trans hExtAr1 (ArenaState.Extends.retire _ _))
              (by framecalc using hmL)
          · exact absurd rfl h4
      · rw [hal40] at h40R hwfAr2 hExtAr2 hm2
        have hExtAr02 : ar.Extends ((ar.bump 40).bump 40) :=
          ArenaState.Extends.trans hExtAr1 hExtAr2
        -- Both `lhs ≠ 0` and `rhs ≠ 0`: initialize both 40-byte headers
        obtain ⟨l0, l1, l2, l3, l4, hmL⟩ := region_to_fmpzMpolyHdr_sep
          (by framecalc using hm2 : (region lhsPtr 40 ⋆ _) m2)
        obtain ⟨r0, r1, r2, r3, r4, hmLR⟩ := region_to_fmpzMpolyHdr_sep
          (by framecalc using hmL : (region rhsPtr 40 ⋆ _) m2)
        have hLhsNeF : lhsPtr ≠ fPtr := by
          intro hEqF
          subst hEqF
          have h2' := withDom_elim (by framecalc using hmLR :
            (WithDom (FmpzMpolyAtCap st lhsPtr F allocF) dF ⋆ _) m2)
          obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by framecalc using h2' :
            (FmpzMpolyAtCap st lhsPtr F allocF ⋆ (cell64 lhsPtr l0 ⋆ _)) m2)
          obtain ⟨_, cPtr, ePtr, hs, cTail, eTail, _, _, _, _, _, _, _, _, hcs⟩ := hA
          have hA1 : (cell64 lhsPtr cPtr ⋆
              (cell64 (lhsPtr + 8#64) ePtr ⋆
               cell64 (lhsPtr + 16#64) (BitVec.ofNat 64 F.terms.length) ⋆
               cell64 (lhsPtr + 24#64) (BitVec.ofNat 64 allocF) ⋆
               cell64 (lhsPtr + 32#64) (BitVec.ofNat 64 F.nvars) ⋆
               array64 cPtr (hs ++ cTail) ⋆
               array (t := i32) ePtr (mpolyEncodeExps F.terms ++ eTail))) mA := by
            framecalc using hcs
          have hBoth := sep_iff.mpr ⟨mA, mB, hu, hd, hA1, hB⟩
          exact cell64_sep_ne (by framecalc using hBoth :
            (cell64 lhsPtr cPtr ⋆ cell64 lhsPtr l0 ⋆ _) m2) rfl
        fbranch h1 h2
        · exact absurd h1 hLhsNe
        fbranch h3 h4
        · exact absurd h3 hRhsNe
        wp_unfold
        have hmLRP := mpolyCtxPtrs_pack (m := m2) (by framecalc using hmLR :
          (cell64 ctxPtr poolPtr ⋆ cell64 (ctxPtr + 8#64) arenaPtr ⋆ BiPool.At poolPtr st ⋆
            FlintArenaAt arenaPtr ((ar.bump 40).bump 40) ⋆ _) m2)
        obtain ⟨hsL0, hsL1, hsL2, hsL3, hsL4, hsR0, hsR1, hsR2, hsR3, hsR4,
          dLhs, dRhs, hmP12⟩ :=
          gb_store_hdr5_pair (p1 := lhsPtr) (p2 := rhsPtr) (m := m2) hnvF
            (by framecalc using hmLRP)
        refine ⟨hsL0, hsL1, hsL2, hsL3, hsL4, hsR0, hsR1, hsR2, hsR3, hsR4, ?_⟩
        -- Step 4: `fmpz_mpoly_scalar_mul_fmpz(ctx, lhs, f, scale)`
        refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, arenaPtr, st, (ar.bump 40).bump 40, F, d, F.nvars, 0, allocF, dLhs, dF,
          WithDom (FmpzMpolySlotCapNv rhsPtr F.nvars 0) dRhs ⋆
          FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R,
          hst, hwfAr2, hnvF56, hScDen, ?_, ?_⟩
        · simp only [FmpzMpolyUnaryCapPre, hLhsNeF, ↓reduceIte, sep_assoc]
          simp only [sep_assoc] at hmP12
          rw [sep_comm_l (WithDom (FmpzMpolySlotCapNv rhsPtr F.nvars 0) dRhs)
            (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ((ar.bump 40).bump 40)),
            sep_comm_l (WithDom (FmpzMpolySlotCapNv lhsPtr F.nvars 0) dLhs)
              (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st ((ar.bump 40).bump 40)),
            sep_comm_l (WithDom (FmpzMpolySlotCapNv rhsPtr F.nvars 0) dRhs)
              (WithDom (FmpzMpolyAtCap st fPtr F allocF) dF)] at hmP12
          exact hmP12
        · dsimp only
          intro rcSc st3 ar3 allocL' dLhs' m13 hrcSc hst3 hExtSt3 hwfAr3 hExtAr3
          have hExtAr03 : ar.Extends ar3 := ArenaState.Extends.trans hExtAr02 hExtAr3
          refine ⟨fun h1 hm13 => ?_, fun h0 hm13 => ?_⟩
          · subst h1
            simp only [FmpzMpolyUnaryCapPost, FmpzMpolyUnaryCapRest, hLhsNeF, ↓reduceIte] at hm13
            fbranch hEqZ hNeZ
            · exact absurd hEqZ (by decide)
            -- Step 5: `gb_linear_comb(ctx, rhs, qs, gens, ngens)`
            have hmRhsNv : (WithDom (FmpzMpolySlotNv rhsPtr F.nvars) dRhs ⋆ _) m13 :=
              withDom_mono_pred (fun _ h => ⟨0, h⟩) (by framecalc using hm13 :
                (WithDom (FmpzMpolySlotCapNv rhsPtr F.nvars 0) dRhs ⋆ _) m13)
            have hmGs3 := fmpzMpolyArrayAt_mono_sep hExtSt3 (by framecalc using hmRhsNv :
              (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m13)
            have hmQs3 := fmpzMpolyArrayAt_mono_sep hExtSt3 (by framecalc using hmGs3 :
              (FmpzMpolyArrayAt st qsPtr Qs ⋆ _) m13)
            refine wp_call_spec hComb ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, st3, ar3, F.nvars, Qs, Gs, dRhs,
              WithDom (FmpzMpolyAtCap st3 lhsPtr (gbScale d F) allocL') dLhs' ⋆
              WithDom (FmpzMpolyAtCap st3 fPtr F allocF) dF ⋆ R,
              hst3, hwfAr3, hnvF, hQsLen, hGsLen, hQsNv, hGsNv,
              by framecalc using hmQs3, ?_⟩
            dsimp only
            intro rcCb st4 ar4 dRhs' m14 hrcCb hst4 hExtSt4 hwfAr4 hExtAr4
            have hExtSt04 : st.Extends st4 := PoolState.Extends.trans hExtSt3 hExtSt4
            have hExtAr04 : ar.Extends ar4 := ArenaState.Extends.trans hExtAr03 hExtAr4
            refine ⟨fun h1c hm14 => ?_, fun h0c hm14 => ?_⟩
            · subst h1c
              fbranch hEqZc hNeZc
              · exact absurd hEqZc (by decide)
              -- Step 6: `fmpz_mpoly_equal(pool, lhs, rhs)`
              have hmL4 := withDom_mono_pred (fun _ h => FmpzMpolyAtCap.mono hExtSt4 h)
                (by framecalc using hm14 :
                  (WithDom (FmpzMpolyAtCap st3 lhsPtr (gbScale d F) allocL') dLhs' ⋆ _) m14)
              have hmF4 := withDom_mono_pred (fun _ h => FmpzMpolyAtCap.mono hExtSt4 h)
                (by framecalc using hmL4 :
                  (WithDom (FmpzMpolyAtCap st3 fPtr F allocF) dF ⋆ _) m14)
              have hUnp4 := mpolyCtxPtrs_unpack (by framecalc using hmF4 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 ar4 ⋆ _) m14)
              have hLAt := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hUnp4 :
                (WithDom (FmpzMpolyAtCap st4 lhsPtr (gbScale d F) allocL') dLhs' ⋆ _) m14))
              have hRAt := withDom_elim (by framecalc using hLAt :
                (WithDom (FmpzMpolyAt st4 rhsPtr (gbLinearComb F.nvars Qs Gs)) dRhs' ⋆ _) m14)
              rw [sep_comm_l (FmpzMpolyAt st4 rhsPtr (gbLinearComb F.nvars Qs Gs))
                (FmpzMpolyAt st4 lhsPtr (gbScale d F)),
                sep_comm_l (cell64 (ctxPtr + 8#64) arenaPtr) (BiPool.At poolPtr st4),
                sep_comm_l (cell64 ctxPtr poolPtr) (BiPool.At poolPtr st4),
                sep_comm_l (FmpzMpolyAt st4 rhsPtr (gbLinearComb F.nvars Qs Gs))
                  (BiPool.At poolPtr st4),
                sep_comm_l (FmpzMpolyAt st4 lhsPtr (gbScale d F))
                  (BiPool.At poolPtr st4),
                ← sep_assoc (BiPool.At poolPtr st4),
                ← sep_assoc (BiPool.At poolPtr st4 ⋆ FmpzMpolyAt st4 lhsPtr (gbScale d F))] at hRAt
              refine wp_call_spec hEq ?_; dsimp only [vals, Arg.val]
              refine Or.inl ⟨st4, gbScale d F, gbLinearComb F.nvars Qs Gs, _, hst4,
                hnvF, by rw [hLcNv]; exact hnvF, hRAt, ?_⟩
              dsimp only
              -- Retire `lhs` and `rhs` using `hmF4` (still has `WithDom ... dLhs'` & `dRhs'`)
              have hmR1 := gb_retire_withDom (by framecalc using hmF4 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 ar4 ⋆
                  WithDom (FmpzMpolyAtCap st4 lhsPtr (gbScale d F) allocL') dLhs' ⋆ _) m14)
              have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 (ar4.retire dLhs') ⋆
                  WithDom (FmpzMpolyAt st4 rhsPtr (gbLinearComb F.nvars Qs Gs)) dRhs' ⋆ _) m14)
              have hmFAt := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmR2 :
                (WithDom (FmpzMpolyAtCap st4 fPtr F allocF) dF ⋆ _) m14))
              have hmFin := mpolyCtxPtrs_to_at (by framecalc using hmFAt :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4
                  ((ar4.retire dLhs').retire dRhs') ⋆ _) m14)
              by_cases hEqPoly : gbScale d F = gbLinearComb F.nvars Qs Gs
              · simp only [hEqPoly, ↓reduceIte]
                exact hQ 1#64 st4 ((ar4.retire dLhs').retire dRhs') m14 (Or.inr rfl) hst4 hExtSt04
                  (ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr4))
                  (ArenaState.Extends.trans hExtAr04
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.retire _ _)))
                  (fun _ => ⟨hdPos, hQsLen.trans hGsLen.symm,
                    fun q hq => ⟨hQsNv q hq, hQsCanon q hq⟩, hEqPoly⟩)
                  (by framecalc using hmFin)
              · simp only [hEqPoly, ↓reduceIte]
                exact hQ 0#64 st4 ((ar4.retire dLhs').retire dRhs') m14 (Or.inl rfl) hst4 hExtSt04
                  (ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr4))
                  (ArenaState.Extends.trans hExtAr04
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.retire _ _)))
                  (fun h => absurd h (by decide))
                  (by framecalc using hmFin)
            · subst h0c
              fbranch hEqZc hNeZc
              · have hmF4 := withDom_mono_pred (fun _ h => FmpzMpolyAtCap.mono hExtSt4 h)
                  (by framecalc using hm14 :
                    (WithDom (FmpzMpolyAtCap st3 fPtr F allocF) dF ⋆ _) m14)
                have hmR1 := gb_retire_withDom (by framecalc using hmF4 :
                  (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 ar4 ⋆
                    WithDom (FmpzMpolyAtCap st3 lhsPtr (gbScale d F) allocL') dLhs' ⋆ _) m14)
                have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
                  (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4 (ar4.retire dLhs') ⋆
                    WithDom (FmpzMpolySlot rhsPtr) dRhs' ⋆ _) m14)
                have hmFAt := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmR2 :
                  (WithDom (FmpzMpolyAtCap st4 fPtr F allocF) dF ⋆ _) m14))
                have hmFin := mpolyCtxPtrs_to_at (by framecalc using hmFAt :
                  (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st4
                    ((ar4.retire dLhs').retire dRhs') ⋆ _) m14)
                exact hQ 0#64 st4 ((ar4.retire dLhs').retire dRhs') m14 (Or.inl rfl) hst4 hExtSt04
                  (ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr4))
                  (ArenaState.Extends.trans hExtAr04
                    (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                      (ArenaState.Extends.retire _ _)))
                  (fun h => absurd h (by decide)) (by framecalc using hmFin)
              · exact absurd rfl hNeZc
          · subst h0
            simp only [FmpzMpolyUnaryCapFail, FmpzMpolyUnaryCapRest, hLhsNeF, ↓reduceIte] at hm13
            fbranch hEqZ hNeZ
            · have hmGs3 := fmpzMpolyArrayAt_mono_sep hExtSt3 (by framecalc using hm13 :
                (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m13)
              have hmQs3 := fmpzMpolyArrayAt_mono_sep hExtSt3 (by framecalc using hmGs3 :
                (FmpzMpolyArrayAt st qsPtr Qs ⋆ _) m13)
              have hmR1 := gb_retire_withDom (by framecalc using hmQs3 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st3 ar3 ⋆
                  WithDom (FmpzMpolySlotCap lhsPtr allocL') dLhs' ⋆ _) m13)
              have hmR2 := gb_retire_withDom (by framecalc using hmR1 :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st3 (ar3.retire dLhs') ⋆
                  WithDom (FmpzMpolySlotCapNv rhsPtr F.nvars 0) dRhs ⋆ _) m13)
              have hmFAt := fmpzMpolyAtCap_to_at_sep (withDom_elim (by framecalc using hmR2 :
                (WithDom (FmpzMpolyAtCap st3 fPtr F allocF) dF ⋆ _) m13))
              have hmFin := mpolyCtxPtrs_to_at (by framecalc using hmFAt :
                (MpolyCtxPtrs ctxPtr poolPtr arenaPtr st3
                  ((ar3.retire dLhs').retire dRhs) ⋆ _) m13)
              exact hQ 0#64 st3 ((ar3.retire dLhs').retire dRhs) m13 (Or.inl rfl) hst3 hExtSt3
                (ArenaState.Wf.retire (ArenaState.Wf.retire hwfAr3))
                (ArenaState.Extends.trans hExtAr03
                  (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                    (ArenaState.Extends.retire _ _)))
                (fun h => absurd h (by decide)) (by framecalc using hmFin)
            · exact absurd rfl hNeZ

/-- **End-to-End Complex Zero-Vanishing Soundness of `gb_check_ideal_mem` (`<= std3`):**
Whenever `gb_check_ideal_mem` returns `1`, `F` vanishes at every complex common root `v` of `Gs`. -/
theorem gb_check_ideal_mem_complex_zero_sound (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hScale : Γ.Has "fmpz_mpoly_scalar_mul_fmpz" fmpzMpolyScalarMulSpec)
    (hComb : Γ.Has "gb_linear_comb" gbLinearCombSpec)
    (hEq : Γ.Has "fmpz_mpoly_equal" fmpzMpolyEqualSpec)
    (ctxPtr fPtr gensPtr qsPtr ngens scaleH : Val i64) (m : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (st : PoolState) (ar : ArenaState) (F : FmpzMpoly) (Gs Qs : List FmpzMpoly)
    (d : Int) (v : Nat → CComplex) (R : Mem 64 → Prop)
    (hst : st.Wf) (har : ar.Wf) (hnvF : F.nvars < 2 ^ 56)
    (hGsLen : Gs.length = ngens.toNat) (hQsLen : Qs.length = ngens.toNat)
    (hGsNv : ∀ g ∈ Gs, g.nvars = F.nvars ∧ evalMpolyC g v = (0, 0))
    (hQsNv : ∀ q ∈ Qs, q.nvars = F.nvars)
    (hScDen : BigInt.Denotes st scaleH d)
    (hm : (FlintPolyCtxAt ctxPtr st ar ⋆ FmpzMpolyAt st fPtr F ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ FmpzMpolyArrayAt st qsPtr Qs ⋆ R) m)
    (hQ : ∀ rc st' ar' m',
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → InIdealQ Gs F ∧ evalMpolyC F v = (0, 0)) →
      (FlintPolyCtxAt ctxPtr st' ar' ⋆ FmpzMpolyAt st' fPtr F ⋆
        FmpzMpolyArrayAt st' gensPtr Gs ⋆ FmpzMpolyArrayAt st' qsPtr Qs ⋆ R) m' →
      Q (rc, ()) m') :
    Func.wp Γ gb_check_ideal_mem.body (ctxPtr, fPtr, gensPtr, qsPtr, ngens, scaleH, ()) m Q X := by
  have hGsCanon := fmpzMpolyArrayAt_all_canonical
    (by framecalc using hm : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
  refine gb_check_ideal_mem_wp Γ hCmp hAlloc hScale hComb hEq _ m Q X
    ⟨st, ar, F, Gs, Qs, d, R, hst, har, hnvF, hGsLen, hQsLen,
      fun g hg => (hGsNv g hg).1, hQsNv, hScDen, hm,
      fun rc st' ar' m' hrc hst' hExt' har' hAr' hV hm' =>
        hQ rc st' ar' m' hrc hst' hExt' har' hAr' (fun h1 => by
          have hS := idealMemCert_sound Gs F ⟨d, Qs⟩ (hV h1)
          exact ⟨hS.1, hS.2 v (fun g hg => ⟨(hGsNv g hg).1, hGsCanon g hg, (hGsNv g hg).2⟩)⟩) hm'⟩

#assert_std3 gb_check_ideal_mem_wp
#assert_std3 gb_check_ideal_mem_complex_zero_sound

end

end LeanQbe.T.Examples.Flint.Proofs
