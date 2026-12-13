/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdealBody
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# FLINT `fmpz_mpoly`: Monic Ideal Reduction WP Proof (`29`)

Weakest-precondition proof (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `29` `fmpz_mpoly_divrem_ideal_monic` — dual-mode (disjoint ∨ in-place `r = f`, `q = NULL`)
  multivariate division with remainder modulo monic generators `gens[0..ngens)`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section


/-! ## 1. Unified Core & Dual-Mode `fmpz_mpoly_divrem_ideal_monic` (`29`) WP Proofs -/

private theorem sep_emp_intro {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : (emp ⋆ P) m := by
  rw [emp_sep]; exact h

private def idealCtxPost (qPtr ctx pool arena : BitVec 64)
    (st : PoolState) (ar : ArenaState) : Mem 64 → Prop :=
  if qPtr = 0#64 then MpolyCtxPtrs ctx pool arena st ar else FlintPolyCtxAt ctx st ar

private theorem idealCtxPost_pack {qPtr ctx pool arena : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ R) m) :
    (idealCtxPost qPtr ctx pool arena st ar ⋆ R) m := by
  unfold idealCtxPost
  by_cases hq : qPtr = 0#64
  · simp only [hq, ↓reduceIte]
    exact mpolyCtxPtrs_pack (by framecalc using hm)
  · simp only [hq, ↓reduceIte]
    exact flintPolyCtx_pack_mem (ctx := ctx) (pool := pool) (arena := arena) (m := m) hm

private def fmpzMpolyDivremIdealCoreSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (F : FmpzMpoly)
      (Gs : List FmpzMpoly) (nvR alR : Nat) (dQ dR : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ F.nvars < 2 ^ 64 ∧ Gs.length = ngens.toNat ∧
      (∀ g ∈ Gs, g.nvars = F.nvars) ∧
      (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ ⋆
       FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs Rem F Gs →
          (idealCtxPost qPtr ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolyArrayAt st' qPtr Qs) dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (idealCtxPost qPtr ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')

private theorem ideal_fail_pre
    {ctx pool arena qPtr rPtr fPtr gensPtr : BitVec 64}
    {st : PoolState} {ar arF' : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {nvR alR : Nat} {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {dQ dR dDead : BitVec 64 → Prop} {R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (_hwfSt : st.Wf) (_hwfAr : ar.Wf)
    (hqSlots0 : qPtr = 0#64 → qSlots = []) (hqSlots1 : qPtr ≠ 0#64 → qSlots.length = Gs.length)
    (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hwfF' : arF'.Wf) (hExtF' : ar.clearRetired.Extends arF')
    (hConsF' : ar.clearRetired.Conserves arF' (fun _ => False) dDead)
    (hmF : (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆
      FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ R) mF)
    (hQ0 : ∀ (dQ' : BitVec 64 → Prop),
      ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR k) →
      (idealCtxPost qPtr ctx pool arena st ar ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
       FmpzMpolyIdealFailRF st rPtr fPtr F dR ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk mF i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hcov : ∀ k, (dDead k ∨ arF'.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF'.top - ar.top) k := by
    intro k; have hc := hConsF' k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arF') (m := mF) hwfF' hExtF'.1 hExtF'.2.1 hExtF'.2.2.1 hcov (by framecalc using hmF)
  have hCtx' := idealCtxPost_pack (qPtr := qPtr) (ctx := ctx) (pool := pool) (arena := arena)
    (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hmRel)
  have hQPack := optQSlots_pack
    (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hqSlots0 hqSlots1
    (by framecalc using hCtx' :
      (FmpzMpolyArrSlots qPtr qSlots ⋆ _) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hRF := sep_mono (P' := FmpzMpolyIdealFailRF st rPtr fPtr F dR)
    (fun _ h => fmpzMpolyIdealFailRF_of_slot_rest (by
      have h1 := fmpzMpolyIdealRF_to_slot_rest h
      exact sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR)
        (fun _ hw => ⟨fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1), hw.2⟩) h1))
    (by framecalc using hQPack :
      (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hConsEq : ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => arrSlotsDom qSlots k ∨ dR k) :=
    arena_conserves_congr (fun _ => Iff.rfl) (fun k =>
          by rw [hdQEq k]) (ArenaState.Conserves.refl ar _)
  exact ⟨hstTop, hQ0 (arrSlotsDom qSlots) hConsEq (by framecalc using hRF)⟩

private theorem ideal_fail_loop
    {ctx pool arena qPtr rPtr fPtr gensPtr qexp qtmp : BitVec 64}
    {stF : PoolState} {ar arF' : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {nvR alR : Nat} {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpF : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dQ dR dQexp dPF dRemF dProdF : BitVec 64 → Prop}
    {qexpWsF : List (BitVec 32)} {PP PRem PProd R : Mem 64 → Prop} {mF : Mem 64} {Q : Post [i64]}
    (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hqSlots0 : qPtr = 0#64 → qSlots = []) (hqSlots1 : qPtr ≠ 0#64 → qSlots.length = Gs.length)
    (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hdQexpIff : ∀ k, dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k)
    (hwfArF' : arF'.Wf) (hExtArF' : ar.clearRetired.Extends arF')
    (hqeLenF : qexpWsF.length = F.nvars)
    (hConsF' : ar.clearRetired.Conserves arF' (fun _ => False)
      (fun k => arrCapDom qTmpF k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k))
    (hmF : (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
      WithDom PP dPF ⋆ WithDom PRem dRemF ⋆ WithDom PProd dProdF ⋆
      optExpArrayAt qexp F.nvars qexpWsF ⋆ FmpzMpolyArrAtCap stF qtmp qTmpF ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
      optFmpzMpolyRest stF rPtr fPtr F ⋆ FmpzMpolyArrayAt stF gensPtr Gs ⋆ R) mF)
    (hQ0 : ∀ (dQ' : BitVec 64 → Prop),
      ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR k) →
      (idealCtxPost qPtr ctx pool arena stF ar ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
       FmpzMpolyIdealFailRF stF rPtr fPtr F dR ⋆ FmpzMpolyArrayAt stF gensPtr Gs ⋆ R)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk mF i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := withDom_sep_to_memDom (by framecalc using hmF : (WithDom PP dPF ⋆ _) mF)
  have h2 := withDom_sep_to_memDom (by framecalc using h1 : (WithDom PRem dRemF ⋆ _) mF)
  have h3 := withDom_sep_to_memDom (by framecalc using h2 : (WithDom PProd dProdF ⋆ _) mF)
  have h4 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLenF (Nat.le_of_lt h4nvLt)
    (by framecalc using h3 : (optExpArrayAt qexp F.nvars qexpWsF ⋆ _) mF)
  have h5 := sep_mono (P' := MemDom (arrCapDom qTmpF)) (fun _ h => fmpzMpolyArrAtCap_to_memDom h)
    (by framecalc using h4 : (FmpzMpolyArrAtCap stF qtmp qTmpF ⋆ _) mF)
  have hmA := memDom_merge (by framecalc using h5 : (MemDom dRemF ⋆ MemDom dPF ⋆ _) mF)
  have hmB := memDom_merge (by framecalc using hmA :
    (MemDom dProdF ⋆ MemDom (fun k => dRemF k ∨ dPF k) ⋆ _) mF)
  have hmC := memDom_merge (by framecalc using hmB :
    (MemDom dQexp ⋆ MemDom (fun k => dProdF k ∨ dRemF k ∨ dPF k) ⋆ _) mF)
  have hmD := memDom_merge (by framecalc using hmC :
    (MemDom (arrCapDom qTmpF) ⋆ MemDom (fun k => dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) ⋆ _) mF)
  have hcov : ∀ k, ((arrCapDom qTmpF k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) ∨ arF'.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF'.top - ar.top) k := by
    intro k; have hc := hConsF' k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arF') (m := mF) hwfArF' hExtArF'.1 hExtArF'.2.1 hExtArF'.2.2.1 hcov
    (by framecalc using hmD)
  have hCtx' := idealCtxPost_pack (qPtr := qPtr) (ctx := ctx) (pool := pool) (arena := arena)
    (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hmRel)
  have hQPack := optQSlots_pack
    (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) hqSlots0 hqSlots1
    (by framecalc using hCtx' :
      (FmpzMpolyArrSlots qPtr qSlots ⋆ _) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hRSl := sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR)
    (fun _ hw => ⟨fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1), hw.2⟩)
    (by framecalc using hQPack :
      (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ _)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hRF := sep_mono (P' := FmpzMpolyIdealFailRF stF rPtr fPtr F dR)
    (fun _ h => fmpzMpolyIdealFailRF_of_slot_rest h)
    (by framecalc using hRSl :
      ((WithDom (FmpzMpolySlot rPtr) dR ⋆ optFmpzMpolyRest stF rPtr fPtr F) ⋆ _)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hConsEq : ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => arrSlotsDom qSlots k ∨ dR k) :=
    arena_conserves_congr (fun _ => Iff.rfl) (fun k =>
          by rw [hdQEq k]) (ArenaState.Conserves.refl ar _)
  exact ⟨hstTop, hQ0 (arrSlotsDom qSlots) hConsEq (by framecalc using hRF)⟩

private theorem ideal_wb_end_q0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp kept' : Val i64}
    {st stl : PoolState} {ar : ArenaState} {F Rem : FmpzMpoly} {Gs Qs : List FmpzMpoly}
    {dQ dR dQexp : BitVec 64 → Prop} {R : Mem 64 → Prop} {mWb' : Mem 64}
    (hwfAr : ar.Wf) (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hdQexpIff : ∀ k, dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k)
    (hqt0 : qtmp = 0#64)
    (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hRemSpec : mpolyDivremIdealSpec Qs Rem F Gs)
    (hWbEnd : IdealWbState arena ctx pool pPtr remPtr prodPtr qexp 0#64 qtmp rPtr fPtr gensPtr
      st stl ar F Rem Qs dQ dR R Gs dQexp kept' 0 mWb')
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs' : List FmpzMpoly) (Rem' : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs' Rem' F Gs →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (optFmpzMpolyArrayAt st' 0#64 Qs') dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem' alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolySlotsAt 0#64 Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (idealWbEndExpr arena (BitVec.ofNat 64 ar.top) kept') mWb' := by
  dsimp only [idealWbEndExpr, idealWbRemExpr, idealMainLoopExpr, idealQtmpGroup, idealAfterVal,
    idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body,
    idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  refine wp_join0 (fun mEnd => Q (1#64, ()) mEnd)
    (fun _ _ h => by wp_unfold; exact h) (fun _ hJEnd => ?_)
  wp_unfold
  rcases hWbEnd with ⟨arCur, alR', dR', qDone, qTodo, hwfCur, _, hqd0, _, hCase0 | hCase1⟩
  · rcases hCase0 with ⟨rfl, alPF, alRemF, alProdF, dPF, dRemF, dProdF,
      qTmpAll, qexpWsF, _, _, hqeLenF, hExtCur, hdREq, hdQSp, hConsCur, hmCur⟩
    have htodoNil : qTodo = [] := (hqd0 rfl).2
    rw [htodoNil] at hmCur hdQSp; unfold FmpzMpolyArrSlots at hmCur
    fbranch hkeptEq hkeptNe
    · have h1 := withDom_sep_to_memDom (by framecalc using hmCur :
        (WithDom (FmpzMpolyAtCap stl pPtr (mpolyZero F.nvars) alPF) dPF ⋆ _) mWb')
      have h2 := withDom_sep_to_memDom (by framecalc using h1 :
        (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemF) dRemF ⋆ _) mWb')
      have h3 := withDom_sep_to_memDom (by framecalc using h2 :
        (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdF) dProdF ⋆ _) mWb')
      have h4 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLenF (Nat.le_of_lt h4nvLt)
        (by framecalc using h3 : (optExpArrayAt qexp F.nvars qexpWsF ⋆ _) mWb')
      have h5 := sep_mono (P' := MemDom (arrCapDom qTmpAll))
        (fun _ h => fmpzMpolyArrAtCap_to_memDom h)
        (by framecalc using h4 : (FmpzMpolyArrAtCap stl qtmp qTmpAll ⋆ _) mWb')
      have hmA := memDom_merge (by framecalc using h5 : (MemDom dRemF ⋆ MemDom dPF ⋆ _) mWb')
      have hmB := memDom_merge (by framecalc using hmA :
        (MemDom dProdF ⋆ MemDom (fun k => dRemF k ∨ dPF k) ⋆ _) mWb')
      have hmC := memDom_merge (by framecalc using hmB :
        (MemDom dQexp ⋆ MemDom (fun k => dProdF k ∨ dRemF k ∨ dPF k) ⋆ _) mWb')
      have hmD := memDom_merge (by framecalc using hmC :
        (MemDom (arrCapDom qTmpAll) ⋆
          MemDom (fun k => dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) ⋆ _) mWb')
      have hcov : ∀ k, ((arrCapDom qTmpAll k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) ∨
          arCur.retired k) ↔
          inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arCur.top - ar.top) k := by
        intro k; have hc := hConsCur k
        dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
        simp only [false_or] at hc ⊢; exact hc
      obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
        (arF := arCur) (m := mWb') hwfCur hExtCur.1 hExtCur.2.1 hExtCur.2.2.1 hcov
        (by framecalc using hmD)
      have hCtx' := mpolyCtxPtrs_pack
        (m := storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
        (by framecalc using hmRel)
      have hOutRF := sep_mono (P' := FmpzMpolyIdealOutRF stl rPtr fPtr F Rem alR' dR')
        (fun _ h => fmpzMpolyIdealOutRF_of_at_rest h)
        (by framecalc using hCtx' :
          ((WithDom (FmpzMpolyAtCap stl rPtr Rem alR') dR' ⋆
            optFmpzMpolyRest stl rPtr fPtr F) ⋆ _)
            (storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
      have hOutQ := optQArr_pack (Qs := Qs)
        (m := storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
        (fun h => (hqd0 h).1) (fun h => absurd rfl h)
        (by framecalc using hOutRF :
          (FmpzMpolyArrAtCap stl 0#64 qDone ⋆ _)
            (storeMem mWb' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
      have hConsOut : ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => arrCapDom qDone k ∨ dR' k) :=
        arena_conserves_congr (fun _ => Iff.rfl)
          (fun k => by rw [hdQSp k, hdREq k]; simp [arrSlotsDom])
          (ArenaState.Conserves.refl ar _)
      exact ⟨hstTop, hJEnd _ ((hQ 1#64 stl ar (arrCapDom qDone) dR' _ (Or.inr rfl) hwfL hExtL
        hwfAr (ArenaState.Extends.refl ar) hConsOut).1 rfl Qs Rem alR' hRemSpec
        (by framecalc using hOutQ))⟩
    · exact absurd rfl hkeptNe
  · rcases hCase1 with ⟨rfl, qTmpTodo, hqtL0, _, hExtCur, hConsCur, hmCur⟩
    fbranch hkeptEq hkeptNe
    · exact absurd hkeptEq (by decide)
    · have htodoNil : qTodo = [] := (hqd0 rfl).2
      have hqtmpNil : qTmpTodo = [] := hqtL0 hqt0
      rw [htodoNil, hqtmpNil] at hmCur hConsCur
      rw [show FmpzMpolyArrSlots (0#64 + BitVec.ofNat 64 (40 * 0)) [] = emp from rfl,
          show FmpzMpolyArrAtCap stl (qtmp + BitVec.ofNat 64 (40 * 0)) [] = emp from rfl] at hmCur
      have hCtx' := mpolyCtxPtrs_pack (m := mWb') (by framecalc using hmCur)
      have hOutRF := sep_mono (P' := FmpzMpolyIdealOutRF stl rPtr fPtr F Rem alR' dR')
        (fun _ h => fmpzMpolyIdealOutRF_of_at_rest h)
        (by framecalc using hCtx' :
          ((WithDom (FmpzMpolyAtCap stl rPtr Rem alR') dR' ⋆
            optFmpzMpolyRest stl rPtr fPtr F) ⋆ _) mWb')
      have hOutQ := optQArr_pack (Qs := Qs) (m := mWb') (fun h => (hqd0 h).1)
        (fun h => absurd rfl h)
        (by framecalc using hOutRF : (FmpzMpolyArrAtCap stl 0#64 qDone ⋆ _) mWb')
      have hConsOut : ar.Conserves arCur (fun k => dQ k ∨ dR k)
          (fun k => arrCapDom qDone k ∨ dR' k) :=
        arena_conserves_congr (fun _ => Iff.rfl) (fun k => by
          simp only [arrSlotsDom, arrCapDom, List.not_mem_nil, false_and,
            exists_false, or_false]; exact or_comm) hConsCur
      exact hJEnd _ ((hQ 1#64 stl arCur (arrCapDom qDone) dR' _ (Or.inr rfl) hwfL hExtL
        hwfCur hExtCur hConsOut).1 rfl Qs Rem alR' hRemSpec (by framecalc using hOutQ))

private theorem ideal_zero_f_q0_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx pool arena rPtr fPtr gensPtr ngens k : Val i64}
    {st : PoolState} {ar : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {nvR alR : Nat} {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {dQ dR : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hnvF : F.nvars < 2 ^ 64)
    (hGsOk : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g)
    (hcanF : mpolyIsCanonical F)
    (hqSlots0 : qSlots = []) (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hFLenNat : (BitVec.ofNat 64 F.terms.length).toNat = F.terms.length)
    (hfZero : BitVec.ofNat 64 F.terms.length = 0#64)
    (hm1 : (FmpzMpolyArrSlots 0#64 qSlots ⋆
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆
       FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs Rem F Gs →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆ WithDom (optFmpzMpolyArrayAt st' 0#64 Qs) dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolySlotsAt 0#64 Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (idealZeroFExpr 0#64 rPtr ngens (BitVec.ofNat 64 F.nvars) k) m := by
  dsimp only [idealZeroFExpr, idealAfterVal, idealEThen, idealEElse, idealEGrp1Body,
    idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  have hFterms0 : F.terms = [] := List.eq_nil_of_length_eq_zero (by
    have h1 := congrArg BitVec.toNat hfZero; rw [hFLenNat] at h1; exact h1)
  have hFzero : F = mpolyZero F.nvars := by
    cases hF : F; simp only [hF] at hFterms0; subst hFterms0; rfl
  have hmRF := sep_mono
    (P' := WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ optFmpzMpolyRest st rPtr fPtr F)
    (fun _ h => fmpzMpolyIdealRF_to_slot_rest h)
    (by framecalc using hm1 : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m)
  obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_zero_reset (m := m) (arena := arena)
    (p := rPtr) (nvOld := nvR) (nvNew := F.nvars) hwfAr hnvF (by framecalc using hmRF)
  have hnvRNat : (BitVec.ofNat 64 nvR).toNat = nvR := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  have hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvF]
  refine wp_join0 (fun mR =>
      ∃ (arR : ArenaState) (alR' : Nat) (dR' : BitVec 64 → Prop),
        arR.Wf ∧ ar.Extends arR ∧ ar.Conserves arR dR dR' ∧
        storeOk mR i64 (rPtr + 16#64) ∧
        (FlintArenaAt arena arR ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         BiPool.At pool st ⋆ WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
         optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
         FmpzMpolyArrSlots 0#64 qSlots ⋆ R) (storeMem mR i64 (rPtr + 16#64) 0#64))
    (fun _ mR ⟨arR, alR', dR', hwfR, hExtR, hConsR, hstRL, hmR⟩ => ?_) (fun Jr hJr => ?_)
  · wp_unfold; refine ⟨hstRL, ?_⟩
    fjoin_vars (inv := fun kQ mQ =>
      (FlintArenaAt arena arR ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
       optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆
       FmpzMpolyArrAtCap st 0#64 [] ⋆ R) mQ)
    · intro hmQ; wp_unfold
      have hCtxQ := mpolyCtxPtrs_pack (m := mQ) (by framecalc using hmQ)
      have hOutRF :=
        sep_mono (P' := FmpzMpolyIdealOutRF st rPtr fPtr F (mpolyZero F.nvars) alR' dR')
        (fun _ h => fmpzMpolyIdealOutRF_of_at_rest h)
        (by framecalc using hCtxQ :
          ((WithDom (FmpzMpolyAtCap st rPtr (mpolyZero F.nvars) alR') dR' ⋆
            optFmpzMpolyRest st rPtr fPtr F) ⋆ _) mQ)
      have hOutQ := optQArr_pack (Qs := List.replicate Gs.length (mpolyZero F.nvars))
        (fun _ => rfl) (fun h => absurd rfl h)
        (by framecalc using hOutRF : (FmpzMpolyArrAtCap st 0#64 [] ⋆ _) mQ)
      have hSpec0 : mpolyDivremIdealSpec (List.replicate Gs.length (mpolyZero F.nvars))
          (mpolyZero F.nvars) F Gs := by
        refine ⟨by simp, rfl, mpolyZero_isCanonical F.nvars,
          fun q hq => by
            have h := List.eq_of_mem_replicate hq; subst h
            exact ⟨rfl, mpolyZero_isCanonical F.nvars⟩,
          (fun _ ht => by cases ht), ?_⟩
        rw [mpolyCanon_of_isCanonical hcanF, hFzero]
        exact (mpolyIdealSum_zeros F.nvars Gs (mpolyZero F.nvars)
          (mpolyZero_isCanonical F.nvars) rfl
          (fun g hg => let h := hGsOk g hg; ⟨fun t ht => (h.2.1.1 t ht).2, h.1⟩)).symm
      have hConsQ : ar.Conserves arR (fun k => dQ k ∨ dR k) (fun k => arrCapDom [] k ∨ dR' k) := by
        intro x; dsimp only; rw [hdQEq x, hqSlots0]
        simp only [arrSlotsDom, arrCapDom, List.not_mem_nil, false_and, exists_false, false_or]
        exact hConsR x
      exact (hQ 1#64 st arR (arrCapDom []) dR' mQ (Or.inr rfl) hwfSt
        (PoolState.Extends.refl st) hwfR hExtR hConsQ).1 rfl _ _ alR' hSpec0
        (by framecalc using hOutQ)
    · fbranch hqNz hqZ
      · exact absurd rfl hqNz
      · rw [hqSlots0] at hmR
        exact hJ k _ (by
          unfold FmpzMpolyArrSlots at hmR; unfold FmpzMpolyArrAtCap; framecalc using hmR)
  · refine ⟨BitVec.ofNat 64 nvR, hldNvR, ?_⟩
    fbranch hnvNe hnvEq
    · have hne : nvR ≠ F.nvars := fun h => hnvNe (by rw [h])
      obtain ⟨hs0, hs1, hs2, arR, dR', hwfR, hExtR, hConsR, hmR⟩ := hDiffR hne
      have hstR := hmR st
      refine ⟨hs0, hs1, ?_⟩; wp_unfold
      exact hJr _ ⟨arR, 0, dR', hwfR, hExtR, hConsR, hs2, by framecalc using hstR⟩
    · have heq : nvR = F.nvars := by
        have h := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hFNvNat] at h; exact h
      obtain ⟨hstL, hmR⟩ := hSameR heq
      have hstR := hmR st
      exact hJr m ⟨ar, alR, dR, hwfAr, ArenaState.Extends.refl ar,
        ArenaState.Conserves.refl ar dR, hstL, by framecalc using hstR⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem ideal_wb_rem_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp qtmp kMain : Val i64}
    {st stl : PoolState} {ar arl : ArenaState} {F P Rem : FmpzMpoly}
    {Gs Qs : List FmpzMpoly} {nvR alR alPL alRemL alProdL : Nat}
    {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpL : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dQ dR dQexp dPL dRemL dProdL : BitVec 64 → Prop} {qexpWsL : List (BitVec 32)}
    {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfAr : ar.Wf) (hGsLen : Gs.length = ngens.toNat) (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hcanF : mpolyIsCanonical F)
    (hqSlots0 : qPtr = 0#64 → qSlots = []) (hqSlots1 : qPtr ≠ 0#64 → qSlots.length = Gs.length)
    (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hdQexpIff : ∀ k, dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k)
    (hqt0 : (qPtr = 0#64 ∨ Gs.length = 0) → qtmp = 0#64 ∧ True)
    (hqt1 : (qPtr ≠ 0#64 ∧ 0 < Gs.length) → qtmp ≠ 0#64 ∧ True)
    (hwfL : stl.Wf) (hExtL : st.Extends stl) (hwfArL : arl.Wf)
    (hExtArL : ar.clearRetired.Extends arl)
    (hPNv : P.nvars = F.nvars) (hRemNv : Rem.nvars = F.nvars) (hQsLen : Qs.length = Gs.length)
    (hcanQs : ∀ q ∈ Qs, q.nvars = F.nvars ∧ mpolyIsCanonical q)
    (hqtL0 : qtmp = 0#64 → qTmpL = []) (hqtL1 : qtmp ≠ 0#64 → qTmpL.map Prod.fst = Qs)
    (hqeLenL : qexpWsL.length = F.nvars)
    (hIndivR : ∀ t ∈ Rem.terms, ∀ g ∈ Gs,
      match g.terms with | lt :: _ => mpolyExpDivides t.exp lt.exp = false | [] => True)
    (hInvEq : mpolyIdealSum Qs Gs (mpolyAdd Rem P) = F)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => arrCapDom qTmpL k ∨ dQexp k ∨ dProdL k ∨ dRemL k ∨ dPL k))
    (hcanRem : mpolyIsCanonical Rem)
    (hPLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length)
    (hpZero : (BitVec.ofNat 64 P.terms.length).toNat ≤ (0#64 : BitVec 64).toNat)
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
      WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
      optExpArrayAt qexp F.nvars qexpWsL ⋆ FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
      optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs' : List FmpzMpoly) (Rem' : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs' Rem' F Gs →
          (idealCtxPost qPtr ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolyArrayAt st' qPtr Qs') dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem' alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (idealCtxPost qPtr ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (idealWbRemExpr qPtr rPtr ngens (BitVec.ofNat 64 F.nvars) arena kMain
      (BitVec.ofNat 64 ar.top) remPtr qtmp) ml := by
  dsimp only [idealWbRemExpr, idealMainLoopExpr, idealQtmpGroup, idealAfterVal,
    idealEThen, idealEElse, idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body,
    idealECall64, idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  have hPterms0 : P.terms = [] := List.eq_nil_of_length_eq_zero (by
    rw [hPLenNat] at hpZero; have : P.terms.length ≤ 0 := by simpa using hpZero
    omega)
  have hPzero : P = mpolyZero F.nvars := by
    cases hP : P; simp only [hP] at hPterms0 hPNv; subst hPterms0; subst hPNv; rfl
  have hRemSpec : mpolyDivremIdealSpec Qs Rem F Gs := by
    refine ⟨hQsLen, hRemNv, hcanRem, hcanQs, hIndivR, ?_⟩
    dsimp only [mpolyIdealSum] at hInvEq
    rw [mpolyCanon_of_isCanonical hcanF, ← hInvEq, hPzero, ← hRemNv, mpolyAdd_zero hcanRem]
  -- Write rem into r (either copy or steal)
  have hBufR : ∃ nR csR esR, csR.length = alR ∧
      (WithDom (FmpzMpolyBufAt rPtr nvR nR csR esR) dR ⋆
       (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
        WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆
        WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆
        WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆
        optExpArrayAt qexp F.nvars qexpWsL ⋆
        FmpzMpolyArrAtCap stl qtmp qTmpL ⋆
        FmpzMpolyArrSlots qPtr qSlots ⋆
        optFmpzMpolyRest stl rPtr fPtr F ⋆ FmpzMpolyArrayAt stl gensPtr Gs ⋆ R)) ml := by
    rcases sep_iff.mp (by framecalc using hml :
        (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆ _) ml)
      with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlR, hbR⟩, hdR⟩, hr⟩
    exact ⟨nR, csR, esR, hlR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbR, hdR⟩,
      by framecalc using hr⟩⟩
  obtain ⟨nR, csR, esR, hcsRLen, hmBufR⟩ := hBufR
  obtain ⟨_, _, _, hcsRLt, hnvRLt, _, _, _, hflR⟩ := fmpzMpolyBufAt_withDom_unpack hmBufR
  have hnvRNat : (BitVec.ofNat 64 nvR).toNat = nvR := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  have halRNat : (BitVec.ofNat 64 alR).toNat = alR := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldNvR : loadVal ml i64 (rPtr + 32#64) = some (BitVec.ofNat 64 nvR) :=
    loadVal_cell64 (by framecalc using hflR)
  have hldAlR : loadVal ml i64 (rPtr + 24#64) = some (BitVec.ofNat 64 alR) := by
    rw [hcsRLen] at hflR; exact loadVal_cell64 (by framecalc using hflR)
  obtain ⟨_, _, _, _, _, _, _, _, hlenRem, halRem, hltRem, _, _, _, _, hflRem⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (by framecalc using hml : (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆ _) ml))
  have hRemLenNat : (BitVec.ofNat 64 Rem.terms.length).toNat = Rem.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldLenRem : loadVal ml i64 (remPtr + 16#64) =
      some (BitVec.ofNat 64 Rem.terms.length) :=
    loadVal_cell64 (by framecalc using hflRem)
  -- Join after writing r into IdealWbState at k = 0
  fjoin_vars (inv := fun kept mWb =>
    IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
      st stl ar F Rem Qs dQ dR R Gs dQexp kept 0 mWb)
  · intro hWb0
    -- Now `if ((u64)q != 0ULL) { k = 0; while (k < ngens) { ... } }`
    fjoin_vars (inv := fun kEnd kept' mWb' =>
      IdealWbState arena ctx pool pPtr remPtr prodPtr qexp qPtr qtmp rPtr fPtr gensPtr
        st stl ar F Rem Qs dQ dR R Gs dQexp kept' (if qPtr = 0#64 then 0 else Gs.length) mWb')
    · intro hWbEnd
      -- Final `if (kept_arena == 0ULL) { arena->top = saved_top; } return 1ULL;`
      by_cases hq0 : qPtr = 0#64
      · subst hq0
        simp only [idealCtxPost, ↓reduceIte] at hQ hWbEnd
        exact ideal_wb_end_q0_wp hwfAr h4nvLt hdQexpIff (hqt0 (Or.inl rfl)).1
          hwfL hExtL hRemSpec hWbEnd hQ
      · simp only [idealCtxPost, hq0, ↓reduceIte] at hQ
        exact ideal_wb_end_wp hwfAr h4nvLt hdQexpIff (fun h => (hqt0 h).1)
          hwfL hExtL hQsLen hRemSpec hWbEnd hQ
    · exact ideal_wb_q_loop_wp (kMain := kMain) hSet hwfAr hGsLen h4nvLt hFNvNat hdQexpIff
        (fun h => (hqt1 h).1) hwfL hExtL hQsLen hcanQs hWb0 hJ
  · -- Evaluate `if (r->nvars == nv && r->alloc >= rem->length) set else steal`
    refine wp_join0_same (nvR ≠ F.nvars ∨ alR < Rem.terms.length)
      (fun _ _ => by
        wp_unfold
        obtain ⟨hwfFull, hExtFull, hConsFull, hmFull⟩ :=
          arena_restore_retired (m := ml) hwfArL hExtArL hConsL (by framecalc using hml)
        have h1 := withDom_sep_to_memDom (by framecalc using hmFull :
          (WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆ _) ml)
        have h2 := withDom_sep_to_memDom (by framecalc using h1 :
          (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProdL) dProdL ⋆ _) ml)
        have h3 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLenL (Nat.le_of_lt h4nvLt)
          (by framecalc using h2 : (optExpArrayAt qexp F.nvars qexpWsL ⋆ _) ml)
        have hmA1 := arena_absorb_memDom (by framecalc using h3 :
          (FlintArenaAt arena _ ⋆ MemDom dPL ⋆ _) ml)
        have hmA2 := arena_absorb_memDom (by framecalc using hmA1 :
          (FlintArenaAt arena _ ⋆ MemDom dProdL ⋆ _) ml)
        have hmA3 := arena_absorb_memDom (by framecalc using hmA2 :
          (FlintArenaAt arena _ ⋆ MemDom dQexp ⋆ _) ml)
        let arRet := (((arl.retire ar.retired).retire dPL).retire dProdL).retire dQexp
        have hwfRet : arRet.Wf :=
          ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire hwfFull))
        have hExtRet : ar.Extends arRet :=
          ArenaState.Extends.trans hExtFull
            (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
              (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
                (ArenaState.Extends.retire _ _)))
        have hConsRet0 : ar.Conserves arRet (fun _ => False)
            (fun x => dRemL x ∨ arrCapDom qTmpL x) := by
          have hc1 :=
            arena_conserves_retire_dom (arena_conserves_iff (fun x =>
                  or_reord5_5 _ _ _ _ _) hConsFull)
          have hc2 :=
            arena_conserves_retire_dom (arena_conserves_iff (fun x => or_reord4_3 _ _ _ _) hc1)
          have hc3 := arena_conserves_retire_dom (arena_conserves_iff
            (fun x => (by simp only [or_left_comm] :
              (arrCapDom qTmpL x ∨ dQexp x ∨ dRemL x) ↔ (dQexp x ∨ arrCapDom qTmpL x ∨
                    dRemL x))) hc2)
          exact arena_conserves_iff (fun x => or_comm) hc3
        obtain ⟨cT, eT, arSt, dR', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
          hwfSt', hExtSt', hConsSt', hmSt⟩ :=
          fmpzMpolySlotCapNv_steal_live (m := ml) hwfRet (by framecalc using hmA3)
        rw [hRemNv] at hmSt
        have hConsAll : ar.Conserves arSt (fun x => dQ x ∨ dR x)
            (fun x => dR' x ∨ arrCapDom ([] : List (FmpzMpoly × Nat × (BitVec 64 → Prop))) x ∨
              arrSlotsDom qSlots x ∨ arrCapDom qTmpL x) := by
          have hPre : ar.Conserves arRet (fun x => (dQ x ∨ dR x) ∨ False)
              (fun x => (dR x ∨ dRemL x) ∨ (arrSlotsDom qSlots x ∨ arrCapDom qTmpL x)) :=
            arena_conserves_congr (fun _ => Iff.rfl) (fun x => by
              rw [hdQEq x]; grind)
              (arena_conserves_add_orig (dAdd := fun x => dQ x ∨ dR x) hConsRet0)
          have hPost := arena_conserves_update_any hExtRet hExtSt' hwfSt' hPre hConsSt'
          exact arena_conserves_congr (fun x => by simp)
            (fun x => by simp only [arrCapDom, List.not_mem_nil, false_and, exists_false]; grind)
            hPost
        refine ⟨cT, h0, hs0, eT, h1, hs1, BitVec.ofNat 64 Rem.terms.length, h2, hs2,
          BitVec.ofNat 64 alRemL, h3, hs3, hs4, ?_⟩
        exact hJ 1#64 _ ⟨arSt, alRemL, dR', [], qSlots, hwfSt', rfl,
          fun h => ⟨rfl, hqSlots0 h⟩, fun h => ⟨by simp [hqSlots1 h], rfl⟩,
          Or.inr ⟨rfl, qTmpL, hqtL0, fun h => by simp [hqtL1 h],
            ArenaState.Extends.trans hExtRet hExtSt', hConsAll,
            by simp only [FmpzMpolyArrAtCap, Nat.mul_zero, BitVec.add_zero]
               framecalc using hmSt⟩⟩)
      (fun JstR hJstR => ?_)
    refine ⟨BitVec.ofNat 64 nvR, hldNvR, ?_⟩
    fbranch hnvEq hnvNe
    · have hnvREq : nvR = F.nvars := by
        have h := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hFNvNat] at h; exact h
      refine ⟨BitVec.ofNat 64 alR, hldAlR, BitVec.ofNat 64 Rem.terms.length, hldLenRem, ?_⟩
      fbranch halGe halLt
      · have halGeN : Rem.terms.length ≤ alR := by
          rw [halRNat, hRemLenNat] at halGe; omega
        have hNeRR : rPtr ≠ remPtr := fmpzMpolySlotCapNv_atCap_ne (m := ml) (by framecalc using hml)
        have hSetPreR := fmpzMpolyUnaryCapPre_disj_pub hNeRR
          (by framecalc using hml :
            (WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
             WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆ _) ml)
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, arl, Rem, nvR, alR, alRemL, dR, dRemL, _,
          hwfL, hwfArL, by framecalc using hSetPreR, ?_⟩
        dsimp only; intro rcR arR alR' dR' mR' _ _ _ _ hNoRealloc
        have ⟨hrc1, harEq, hdEq, halEq⟩ := hNoRealloc (Or.inr ⟨by rw [hRemNv, hnvREq], halGeN⟩)
        refine ⟨fun _ hmR' => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
        subst arR; subst dR'; subst alR'; wp_unfold
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        have hmR'1 := fmpzMpolyUnaryCapPost_disj_pub hNeRR
          (by framecalc using hmR' : (FmpzMpolyUnaryCapPost stl rPtr remPtr Rem Rem alR alRemL dR
                dRemL ⋆ _) mR')
        rw [hPzero] at hmR'1
        exact hJ 0#64 mR' ⟨arl, alR, dR, [], qSlots, hwfArL, rfl,
          fun h => ⟨rfl, hqSlots0 h⟩, fun h => ⟨by simp [hqSlots1 h], rfl⟩,
          Or.inl ⟨rfl, alPL, alRemL, alProdL, dPL, dRemL, dProdL, qTmpL, qexpWsL,
            hqtL0, hqtL1, hqeLenL, hExtArL, fun _ => Iff.rfl,
            fun x => by simp [arrCapDom, hdQEq x], hConsL,
            by simp only [FmpzMpolyArrAtCap, Nat.mul_zero, BitVec.add_zero]
               framecalc using hmR'1⟩⟩
      · exact hJstR (Or.inr (by rw [halRNat, hRemLenNat] at halLt; omega))
    · exact hJstR (Or.inl (fun h => hnvNe (by rw [h])))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
private theorem ideal_main_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp qtmp kQt : Val i64}
    {st : PoolState} {ar ar6 : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {nvR alR alP6 alRem alProd : Nat}
    {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpInit : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dQ dR dQexp dP6 dRem dProd : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m6 : Mem 64}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hnvF : F.nvars < 2 ^ 64)
    (hGsLen : Gs.length = ngens.toNat) (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hGsOk : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g)
    (hcanF : mpolyIsCanonical F)
    (hqSlots0 : qPtr = 0#64 → qSlots = []) (hqSlots1 : qPtr ≠ 0#64 → qSlots.length = Gs.length)
    (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars)
    (hqeLen : qexpWs.length = F.nvars)
    (hdQexpIff : ∀ k, dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k)
    (hqt0 : (qPtr = 0#64 ∨ Gs.length = 0) → qtmp = 0#64 ∧ qTmpInit = [])
    (hqt1 : (qPtr ≠ 0#64 ∧ 0 < Gs.length) →
      qtmp ≠ 0#64 ∧ qTmpInit.map Prod.fst = List.replicate Gs.length (mpolyZero F.nvars))
    (hwf6 : ar6.Wf) (hExt06 : ar.clearRetired.Extends ar6)
    (hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
      (fun k => arrCapDom qTmpInit k ∨ dQexp k ∨ dProd k ∨ dRem k ∨ dP6 k))
    (hm6a : (FlintArenaAt arena ar6 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzMpolyAtCap st pPtr F alP6) dP6 ⋆
      WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ FmpzMpolyArrAtCap st qtmp qTmpInit ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
      optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m6)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState)
        (dQ' dR' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR' k) →
        (rc = 1#64 → ∀ (Qs : List FmpzMpoly) (Rem : FmpzMpoly) (alR' : Nat),
          mpolyDivremIdealSpec Qs Rem F Gs →
          (idealCtxPost qPtr ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolyArrayAt st' qPtr Qs) dQ' ⋆
           FmpzMpolyIdealOutRF st' rPtr fPtr F Rem alR' dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (idealCtxPost qPtr ctx pool arena st' ar' ⋆
           WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
           FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆
           FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (idealMainLoopExpr ctx qPtr rPtr gensPtr ngens (BitVec.ofNat 64 F.nvars) arena kQt
      (BitVec.ofNat 64 ar.top) pPtr remPtr prodPtr qexp qtmp) m6 := by
  have hFailLoop : ∀ (stF : PoolState) (arF' : ArenaState)
      (dPF dRemF dProdF : BitVec 64 → Prop)
      (qTmpF : List (FmpzMpoly × Nat × (BitVec 64 → Prop)))
      (qexpWsF : List (BitVec 32)) (PP PRem PProd : Mem 64 → Prop) (mF : Mem 64),
      stF.Wf → st.Extends stF → arF'.Wf → ar.clearRetired.Extends arF' →
      qexpWsF.length = F.nvars →
      ar.clearRetired.Conserves arF' (fun _ => False)
        (fun k => arrCapDom qTmpF k ∨ dQexp k ∨ dProdF k ∨ dRemF k ∨ dPF k) →
      (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom PP dPF ⋆ WithDom PRem dRemF ⋆ WithDom PProd dProdF ⋆
       optExpArrayAt qexp F.nvars qexpWsF ⋆ FmpzMpolyArrAtCap stF qtmp qTmpF ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
       optFmpzMpolyRest stF rPtr fPtr F ⋆ FmpzMpolyArrayAt stF gensPtr Gs ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stF arF' dPF dRemF dProdF qTmpF qexpWsF _ _ _ mF h1 h2 h3 h4 h5 h6 h7 =>
      ideal_fail_loop h4nvLt hqSlots0 hqSlots1 hdQEq hdQexpIff h3 h4 h5 h6 h7
        (fun dQ' hCons => (hQ 0#64 stF ar dQ' dR _ (Or.inl rfl) h1 h2 hwfAr
          (ArenaState.Extends.refl ar) hCons).2 rfl)
  dsimp only [idealMainLoopExpr, idealQtmpGroup, idealAfterVal, idealEThen, idealEElse,
    idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Body, idealECall64, idealELoad64,
    idealELet0, fmpz_mpoly_divrem_ideal_monic, fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  refine wp_loop_group
    (idealMainInv ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp
      st ar F Gs nvR alR qSlots dR dQexp R)
    (fun Jmain meas ⟨kMain, ⟨⟩⟩ ml hBackM hInvM => ?_) (fun Jmain hJmain => ?_)
  ·
    · wp_unfold
      rcases hInvM with ⟨stl, arl, P, Rem, Qs, qTmpL, alPL, alRemL, alProdL,
        dPL, dRemL, dProdL, qexpWsL, hMeas, hwfL, hExtL, hwfArL, hExtArL,
        hPNv, hRemNv, hQsLen, hcanQs, hqtL0, hqtL1, hqeLenL, hIndivR, hInvEq,
        hOrderQ, hOrderR, hConsL, hml⟩
      have hcanP : mpolyIsCanonical P := by
        rcases sep_iff.mp (by framecalc using hml :
            (WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆ _) ml)
          with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
      have hcanRem : mpolyIsCanonical Rem := by
        rcases sep_iff.mp (by framecalc using hml :
            (WithDom (FmpzMpolyAtCap stl remPtr Rem alRemL) dRemL ⋆ _) ml)
          with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
      obtain ⟨cP, eP, hsP, cTailP, eTailP, hlenEP, hu32P, hnvPLt, hlenP, halP,
          hltP, hetP, hbytesP, hdenP, hDP, hflP⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
          (by framecalc using hml : (WithDom (FmpzMpolyAtCap stl pPtr P alPL) dPL ⋆ _) ml))
      have hPLenNat : (BitVec.ofNat 64 P.terms.length).toNat = P.terms.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hldLenP : loadVal ml i64 (pPtr + 16#64) = some (BitVec.ofNat 64 P.terms.length) :=
        loadVal_cell64 (by framecalc using hflP)
      refine ⟨BitVec.ofNat 64 P.terms.length, hldLenP, ?_⟩
      fbranch hpPos hpZero
      · -- Loop body: p->length > 0
        have hPne : P.terms ≠ [] := fun h => by
          rw [hPLenNat] at hpPos; rw [h] at hpPos; simp at hpPos
        rcases hPHead : P.terms with _ | ⟨p0, pRest⟩
        · exact absurd hPHead hPne
        have hp0Mem : p0 ∈ P.terms := by rw [hPHead]; exact List.mem_cons_self ..
        have hcanGs : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsCanonical g ∧ mpolyIsMonic g :=
          fun g hg => let h := hGsOk g hg; ⟨h.1, h.2.1, h.2⟩
        -- Inner search loop: while (k < ngens) with break
        let SrchBrk := fun (xs : Tup Val [i64, i64]) (mS : Mem 64) =>
          let hit := xs.2.1
          mS = ml ∧
          ((∃ hlt : hit.toNat < Gs.length,
            ∀ g0 gr, (Gs[hit.toNat]'hlt).terms = g0 :: gr →
              mpolyExpDivides p0.exp g0.exp = true) ∨
           (hit = ngens ∧
            ∀ j (hj : j < Gs.length), ∀ g0 gr, (Gs[j]'hj).terms = g0 :: gr →
              mpolyExpDivides p0.exp g0.exp = false))
        let SrchInv := fun (rem_ : Nat) (xs : Tup Val [i64]) (mS : Mem 64) =>
          let k := xs.1
          Gs.length - k.toNat = rem_ ∧ mS = ml ∧
          ∃ hkLe : k.toNat ≤ Gs.length,
          (∀ j (hj : j < k.toNat), ∀ g0 gr,
            (Gs[j]'(Nat.lt_of_lt_of_le hj hkLe)).terms = g0 :: gr →
            mpolyExpDivides p0.exp g0.exp = false)
        refine wp_loop_break_group SrchBrk SrchInv
          (fun Bcont ⟨kOut, hit, ⟨⟩⟩ mS hBrk => ?_)
          (fun Bcont Lcont rem_ ⟨k, ⟨⟩⟩ mS hBrk hBackS hInvS => ?_)
          (fun Bcont Lcont _ hL => ?_)
        · -- After search: if (hit < ngens) hit branch else miss branch
          wp_unfold
          dsimp only [SrchBrk] at hBrk
          rcases hBrk with ⟨hmSEq, hSrchRes⟩; rcases hmSEq.symm with rfl
          refine wp_join0 (fun mNext => Jmain (kOut, ()) mNext)
            (fun _ _ h => by wp_unfold; exact h) (fun Jhm hJhm => ?_)
          fbranch hhitLt hhitGe
          · exact ideal_hit_branch_wp (cP := cP) (eP := eP) (eTailP := eTailP) (ml :=
              ml) hExpSub hPush hMulTerm hSubCap hnvF hGsLen hGsOk hcanF hFNvNat hMeas hwfL hExtL
                hwfArL hExtArL hPNv hRemNv hQsLen hcanQs hqtL0 hqtL1 hqeLenL hIndivR hInvEq hOrderQ
                  hOrderR hConsL hcanP hcanRem hu32P hnvPLt hlenP halP hltP hetP hdenP hDP hPHead
                    hp0Mem hcanGs hhitLt hSrchRes
                      (by framecalc using hflP) hml hJhm hBackM hFailLoop
          · exact ideal_miss_branch_wp (cP := cP) (eP := eP) (eTailP := eTailP) (ml :=
              ml) hPush hExpCopy hGsLen hcanF hFNvNat hMeas hwfL hExtL hwfArL hExtArL hPNv hRemNv
                hQsLen hcanQs hqtL0 hqtL1 hqeLenL hIndivR hInvEq hOrderQ hOrderR hcanP hcanRem
                  hlenEP hu32P hnvPLt hlenP halP hltP hetP hbytesP hdenP hDP hPLenNat hPHead hcanGs
                    hhitGe hSrchRes hConsL (by framecalc using hflP) hJhm hBackM hFailLoop
        · -- Inner search loop body: while (k < ngens)
          wp_unfold
          dsimp only [SrchInv] at hInvS
          rcases hInvS with ⟨hremEq, hmSEq, hkLe, hallPrev⟩
          rcases hmSEq.symm with rfl
          fbranch hkLt hkGe
          · have hkLtN : k.toNat < Gs.length := by omega
            have hgkOk := hGsOk (Gs[k.toNat]'hkLtN) (List.getElem_mem hkLtN)
            have hgkNe : (Gs[k.toNat]'hkLtN).terms ≠ [] := by
              have hmon := hgkOk.2.2; cases ht : (Gs[k.toNat]'hkLtN).terms with
              | nil => rw [ht] at hmon; exact False.elim hmon
              | cons _ _ => simp
            rcases hGHead : (Gs[k.toNat]'hkLtN).terms with _ | ⟨g0, gRest⟩
            · exact absurd hGHead hgkNe
            have hHitBreak : mpolyExpDivides p0.exp g0.exp = true → Bcont (k, k, ()) ml :=
              fun hdiv => hBrk (k, k, ()) ml ⟨rfl, Or.inl ⟨hkLtN, fun g0' gr' h => by
                rw [hGHead] at h; cases h; exact hdiv⟩⟩
            fbranch hnvZ hnvNz
            · have hnv0 : F.nvars = 0 := by
                have h : BitVec.ofNat 64 F.nvars = 0#64 := hnvZ
                have h1 := congrArg BitVec.toNat h; rw [hFNvNat] at h1; exact h1
              have hp0E : p0.exp = [] :=
                List.eq_nil_of_length_eq_zero ((hcanP.1 p0 hp0Mem).2.trans (hPNv.trans hnv0))
              have hg0E : g0.exp = [] := List.eq_nil_of_length_eq_zero
                ((hgkOk.2.1.1 g0 (by rw [hGHead]; exact List.mem_cons_self ..)).2.trans
                  (hgkOk.1.trans hnv0))
              exact hHitBreak (by rw [hp0E, hg0E]; rfl)
            · have hldEP : loadVal ml i64 (pPtr + 8#64) = some eP :=
                loadVal_cell64 (by framecalc using hflP)
              obtain ⟨_, hspP, hlenRP, hdecRP⟩ := array32_lead_row_focus (ePtr := eP)
                (eTail := eTailP) hcanP hu32P hPHead
              have hflP' := hflP; rw [hspP] at hflP'
              obtain ⟨Rg, hAtGFull, _⟩ := fmpzMpolyArrayAt_focus_k_sep hkLtN
                (by framecalc using hflP' : (FmpzMpolyArrayAt stl gensPtr Gs ⋆ _) ml)
              obtain ⟨alG, dG, hCapG⟩ := fmpzMpolyAt_to_cap_withDom
                (by rw [hgkOk.1]; exact hnvF)
                (by framecalc using hAtGFull : (FmpzMpolyAt stl (gensPtr + k * 40#64) _ ⋆ _) ml)
              obtain ⟨_, eG, _, _, eTailG, _, hu32G, _, _, _, _, _, _, _, _, hflG⟩ :=
                fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapG)
              have hldEG : loadVal ml i64 (gensPtr + k * 40#64 + 8#64) = some eG :=
                loadVal_cell64 (by framecalc using hflG)
              obtain ⟨_, hspG, hlenRG, hdecRG⟩ := array32_lead_row_focus (ePtr := eG)
                (eTail := eTailG) hgkOk.2.1 hu32G hGHead
              have hmDiv := hflG; rw [hspG] at hmDiv
              refine ⟨eP, hldEP, eG, hldEG, ?_⟩
              refine wp_call_spec hExpDiv ?_; dsimp only [vals, Arg.val]
              refine ⟨p0.exp.map (BitVec.ofNat 32), g0.exp.map (BitVec.ofNat 32), _,
                by rw [hlenRP, hPNv, hFNvNat], by rw [hlenRG, hgkOk.1, hFNvNat],
                by framecalc using hmDiv, ?_⟩
              rw [hdecRP, hdecRG]
              cases hdv : mpolyExpDivides p0.exp g0.exp
              · simp only [Bool.false_eq_true, ↓reduceIte]
                wp_unfold; fbranch hdvNz hdvZ
                · exact absurd rfl hdvNz
                · have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  exact hBackS (Gs.length - (k.toNat + 1)) (k + 1#64, ()) ml
                    (by omega) ⟨by rw [hk1], rfl, by rw [hk1]; omega, fun j hj g0' gr' hg' => by
                      rw [hk1] at hj
                      by_cases hjeq : j = k.toNat
                      · subst hjeq; rw [hGHead] at hg'; cases hg'; exact hdv
                      · exact hallPrev j (by omega) g0' gr' hg'⟩
              · simp only [↓reduceIte]
                wp_unfold; fbranch hdvNz hdvZ
                · exact hHitBreak hdv
                · exact absurd hdvZ (by decide)
          · have hkEq : k.toNat = Gs.length := by omega
            exact hBrk (k, ngens, ()) ml ⟨rfl, Or.inr ⟨rfl, fun j hj => hallPrev j (by omega)⟩⟩
        · -- Inner search loop entry
          wp_unfold
          exact hL (Gs.length) (0#64, ()) ml ⟨by simp, rfl, Nat.zero_le _,
            fun _ hj => by simp at hj⟩
      · exact ideal_wb_rem_wp hSet hwfAr hGsLen h4nvLt hcanF hqSlots0 hqSlots1 hdQEq hFNvNat
          hdQexpIff (fun h => ⟨(hqt0 h).1, trivial⟩) (fun h => ⟨(hqt1 h).1,
                trivial⟩) hwfL hExtL hwfArL hExtArL hPNv hRemNv hQsLen hcanQs hqtL0 hqtL1 hqeLenL
                  hIndivR hInvEq hConsL hcanRem hPLenNat hpZero hml hQ
  ·
    wp_unfold
    exact hJmain (mpolyLeadMeasure F) (kQt, ()) m6
      ⟨st, ar6, F, mpolyZero F.nvars, List.replicate Gs.length (mpolyZero F.nvars),
       qTmpInit, alP6, alRem, alProd, dP6, dRem, dProd, qexpWs, rfl,
       hwfSt, PoolState.Extends.refl st, hwf6, hExt06, rfl, rfl,
       by simp, fun q hq => by
         have h := List.eq_of_mem_replicate hq; subst h
         exact ⟨rfl, mpolyZero_isCanonical F.nvars⟩,
       fun h => by
         by_cases hq0 : qPtr = 0#64 ∨ Gs.length = 0
         · exact (hqt0 hq0).2
         · exact absurd h (hqt1 ⟨fun hq => hq0 (Or.inl hq),
               Nat.pos_of_ne_zero (fun hg => hq0 (Or.inr hg))⟩).1,
       fun h => by
         by_cases hq0 : qPtr = 0#64 ∨ Gs.length = 0
         · exact absurd (hqt0 hq0).1 h
         · exact (hqt1 ⟨fun hq => hq0 (Or.inl hq),
               Nat.pos_of_ne_zero (fun hg => hq0 (Or.inr hg))⟩).2,
       hqeLen, (fun _ ht => by cases ht),
       (by rw [mpolyZero_add hcanF]
           exact mpolyIdealSum_zeros F.nvars Gs F hcanF rfl
             (fun g hg => let h := hGsOk g hg; ⟨fun t ht => (h.2.1.1 t ht).2, h.1⟩)),
       (fun k hk t ht => by
         rw [List.getElem_replicate] at ht; cases ht),
       (fun _ ht => by cases ht),
       hCons06, by framecalc using hm6a⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2048 in
private theorem ideal_qtmp_init_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    {ctx pool arena qPtr rPtr fPtr gensPtr ngens pPtr remPtr prodPtr qexp k : Val i64}
    {Jqt : Cont [i64, i64]}
    {st : PoolState} {ar ar4 : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {nvR alR alP alRem alProd : Nat}
    {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {dR dP dRem dProd dQexp : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (hnvF : F.nvars < 2 ^ 64) (hGsLen : Gs.length = ngens.toNat)
    (hGsBound : 40 * Gs.length < 2 ^ 64) (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hwf4 : ar4.Wf) (hExt04 : ar.clearRetired.Extends ar4)
    (hCons04 : ar.clearRetired.Conserves ar4 (fun _ => False)
      (fun x => dQexp x ∨ dProd x ∨ dRem x ∨ dP x))
    (hqeLen : qexpWs.length = F.nvars)
    (hdQexpIff : ∀ x, dQexp x ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) x)
    (hmLive : (FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
      WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
      FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m4)
    (hJ : ∀ kQt qtmp m5,
      (∃ (ar5 : ArenaState) (qTmpInit : List (FmpzMpoly × Nat × (BitVec 64 → Prop))),
        ar5.Wf ∧ ar.clearRetired.Extends ar5 ∧
        ((qPtr = 0#64 ∨ Gs.length = 0) → qtmp = 0#64 ∧ qTmpInit = []) ∧
        ((qPtr ≠ 0#64 ∧ 0 < Gs.length) →
          qtmp ≠ 0#64 ∧ qTmpInit.map Prod.fst = List.replicate Gs.length (mpolyZero F.nvars)) ∧
        ar.clearRetired.Conserves ar5 (fun _ => False)
          (fun x => arrCapDom qTmpInit x ∨ dQexp x ∨ dProd x ∨ dRem x ∨ dP x) ∧
        (FlintArenaAt arena ar5 ⋆ MemDom ar.retired ⋆
         WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
         WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
         WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
         optExpArrayAt qexp F.nvars qexpWs ⋆ FmpzMpolyArrAtCap st qtmp qTmpInit ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FmpzMpolyArrSlots qPtr qSlots ⋆ FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
         FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m5) → Jqt (kQt, qtmp, ()) m5)
    (hFailPre : ∀ (arF' : ArenaState) (dDead : BitVec 64 → Prop) (mF : Mem 64),
      arF'.Wf → ar.clearRetired.Extends arF' →
      ar.clearRetired.Conserves arF' (fun _ => False) dDead →
      (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
       FmpzMpolyArrSlots qPtr qSlots ⋆ FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
       FmpzMpolyArrayAt st gensPtr Gs ⋆ R) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (idealQtmpInitExpr qPtr ngens (BitVec.ofNat 64 F.nvars) arena k
      (BitVec.ofNat 64 ar.top) Jqt) m4 := by
  dsimp only [idealQtmpInitExpr, idealQtmpGroup, idealAfterVal, idealEThen, idealEElse,
    idealEGrp0Body, idealEGrp0Entry, idealEGrp1Body, idealEGrp2Entry, idealECall64,
    idealELoad64, idealELet0, fmpz_mpoly_divrem_ideal_monic,
    fmpz_mpoly_divrem_ideal_monic_body, Blocks.get]
  have hJQt := hJ
  fbranch hqNz hqZ
  · fbranch hngPos hngZ
    · have hngGt0 : 0 < Gs.length := by omega
      have h40ng : (ngens * 40#64).toNat = 40 * Gs.length := by
        rw [BitVec.toNat_mul, show (40#64 : BitVec 64).toNat = 40 from rfl,
          ← hGsLen, Nat.mul_comm, Nat.mod_eq_of_lt hGsBound]
      have h40al : ((if (ngens * 40#64).toNat = 0 then 8 else (ngens * 40#64).toNat) + 7) / 8 * 8 =
          40 * Gs.length := by rw [h40ng]; split <;> omega
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar4, _, hwf4, by framecalc using hmLive, ?_⟩
      dsimp only; intro qtPtr m5 hqtRes
      fbranch hqt0 hqtNz
      · rcases hqtRes with ⟨_, hm5⟩ | ⟨_, hne, _⟩
        · have h1 := withDom_sep_to_memDom (by framecalc using hm5 :
            (WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆ _) m5)
          have h2 := withDom_sep_to_memDom (by framecalc using h1 :
            (WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆ _) m5)
          have h3 := withDom_sep_to_memDom (by framecalc using h2 :
            (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆ _) m5)
          have h4 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLen (Nat.le_of_lt h4nvLt)
            (by framecalc using h3 : (optExpArrayAt qexp F.nvars qexpWs ⋆ _) m5)
          have hmA := memDom_merge (by framecalc using h4 : (MemDom dRem ⋆ MemDom dP ⋆ _) m5)
          have hmB :=
            memDom_merge (by framecalc using hmA : (MemDom dProd ⋆ MemDom (fun k =>
              dRem k ∨ dP k) ⋆ _) m5)
          have hmC :=
            memDom_merge (by framecalc using hmB : (MemDom dQexp ⋆ MemDom (fun k =>
              dProd k ∨ dRem k ∨ dP k) ⋆ _) m5)
          exact hFailPre ar4 _ m5 hwf4 hExt04 hCons04 (by framecalc using hmC)
        · exact absurd hqt0 hne
      · rcases hqtRes with ⟨h0, _⟩ | ⟨hqtEq, hqtNe0, hqtLe, hwf5, hExt45, hm5⟩
        · exact absurd h0 hqtNz
        generalize hSzDef : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
          x1 && x2) i64
            ngens 40#64) = 0 then 8
          else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2) i64
            ngens 40#64)) + 7) / 8 * 8 = qtAlSz at hqtLe hwf5 hExt45 hm5
        have hSzEq : qtAlSz = 40 * Gs.length := by rw [← hSzDef]; exact h40al
        subst hSzEq
        -- Initialize qtmp[0..ngens) loop!
        fwhile_vars (μ := fun k => Gs.length - k.toNat)
          (inv := fun k mlI =>
            ∃ (qDone : List (FmpzMpoly × Nat × (BitVec 64 → Prop))),
              k.toNat ≤ Gs.length ∧ qDone.length = k.toNat ∧
              qDone.map Prod.fst = List.replicate k.toNat (mpolyZero F.nvars) ∧
              (∀ x, arrCapDom qDone x ↔ inRange qtPtr (40 * k.toNat) x) ∧
              (FlintArenaAt arena (ar4.bump (40 * Gs.length)) ⋆ MemDom ar.retired ⋆
               FmpzMpolyArrAtCap st qtPtr qDone ⋆
               region (qtPtr + BitVec.ofNat 64 (40 * k.toNat))
                 (40 * (Gs.length - k.toNat)) ⋆
               WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
               WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
               WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
               optExpArrayAt qexp F.nvars qexpWs ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FmpzMpolyArrSlots qPtr qSlots ⋆
               FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
               FmpzMpolyArrayAt st gensPtr Gs ⋆ R) mlI)
        · rintro ⟨qDone, hkLe, hdoneLen, hdoneMap, hdoneDom, hmlI⟩
          fbranch hkLt hkGe
          · have hkLtN : k.toNat < Gs.length := by omega
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hsplit : 40 * (Gs.length - k.toNat) = 40 + 40 * (Gs.length - (k.toNat + 1)) := by
              omega
            have hsp := region_split (a := qtPtr + BitVec.ofNat 64 (40 * k.toNat))
              (n1 := 40) (n2 := 40 * (Gs.length - (k.toNat + 1))) (by omega)
            rw [hsplit, hsp] at hmlI
            have hptrK : qtPtr + BitVec.ofNat 64 (40 * k.toNat) = qtPtr + k * 40#64 :=
              (bv64_ptr_add_mul40 qtPtr k).symm
            have hptrNext : qtPtr + BitVec.ofNat 64 (40 * k.toNat) + 40#64 =
                qtPtr + BitVec.ofNat 64 (40 * (k.toNat + 1)) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, Nat.mul_add, Nat.add_comm]
            rw [hptrNext, hptrK] at hmlI
            obtain ⟨hs0, hs1, hs2, hs3, hs4, hpackK⟩ :=
              region40_init_empty_mpoly (m := mlI) (p := qtPtr + k * 40#64)
                (nv := F.nvars) hnvF (by framecalc using hmlI)
            have hpkSt := hpackK st
            rw [← hptrK, ← hdoneLen] at hpkSt
            refine ⟨hs0, hs1, hs2, hs3, hs4, ?_⟩; wp_unfold
            have hApp := fmpzMpolyArrAtCap_append_singleton (p := qtPtr)
              (m := storeMem (storeMem (storeMem (storeMem (storeMem mlI i64 (qtPtr +
                k * 40#64) 0#64)
                i64 (qtPtr + k * 40#64 + 8#64) 0#64) i64 (qtPtr + k * 40#64 + 16#64) 0#64)
                i64 (qtPtr + k * 40#64 + 24#64) 0#64) i64 (qtPtr + k * 40#64 + 32#64)
                (BitVec.ofNat 64 F.nvars))
              (by framecalc using hpkSt)
            exact hBack (k + 1#64) _ (by omega)
              ⟨qDone ++ [(mpolyZero F.nvars, 0, inRange (qtPtr + k * 40#64) 40)],
               by omega, by simp [hdoneLen, hk1],
               by rw [List.map_append, hdoneMap, hk1, List.replicate_succ']; rfl,
               fun x => by
                 rw [arrCapDom_append_singleton, hdoneDom x, ← hptrK]; dsimp only
                 rw [hk1, show 40 * (k.toNat + 1) = 40 * k.toNat + 40 by omega]
                 exact (inRange_add_iff (a := qtPtr) (n1 := 40 * k.toNat) (n2 :=
                   40) (by omega)).symm,
               by rw [hk1]; framecalc using hApp⟩
          · have hkEq : k.toNat = Gs.length := by omega
            rw [hkEq, Nat.sub_self, Nat.mul_zero, region_zero] at hmlI
            have hCons45 : ar4.Conserves (ar4.bump (40 * Gs.length)) (fun _ =>
              False) (arrCapDom qDone) := by
              intro x; rw [hdoneDom x, hkEq, hqtEq]
              dsimp only [ArenaState.bump, ArenaState.Delta]
              simp only [Nat.add_sub_cancel_left, false_or]; exact or_comm
            have hCons05 := arena_conserves_add_temp hExt04 hExt45 hwf5 hCons04 hCons45
            exact hJQt k qtPtr _
              ⟨ar4.bump (40 * Gs.length), qDone, hwf5, ArenaState.Extends.trans hExt04 hExt45,
               fun h => by rcases h with h | h; exact absurd h hqNz; omega,
               fun _ => ⟨hqtNe0, by rw [hdoneMap, hkEq]⟩, hCons05, by framecalc using hmlI⟩
        · wp_unfold
          exact hJ 0#64 m5 ⟨[], Nat.zero_le _, rfl, rfl, fun x => by simp [arrCapDom, inRange_zero],
            by simp only [FmpzMpolyArrAtCap, BitVec.toNat_ofNat, Nat.zero_mod,
                Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; framecalc using hm5⟩
    · have hng0 : Gs.length = 0 := by
        have h : ngens.toNat ≤ 0 := by simpa using hngZ
        omega
      exact hJQt k 0#64 m4 ⟨ar4, [], hwf4, hExt04, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd hng0 (Nat.ne_of_gt h.2),
        arena_conserves_iff (fun x => by simp [arrCapDom]) hCons04,
        by unfold FmpzMpolyArrAtCap; framecalc using hmLive⟩
  · exact hJQt k 0#64 m4 ⟨ar4, [], hwf4, hExt04, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd hqZ h.1,
      arena_conserves_iff (fun x => by simp [arrCapDom]) hCons04,
      by unfold FmpzMpolyArrAtCap; framecalc using hmLive⟩

private theorem ideal_fail_set_p
    {ctx pool arena qPtr rPtr fPtr gensPtr pPtr remPtr prodPtr qexp qtmp : BitVec 64}
    {st : PoolState} {ar ar6 : ArenaState} {F : FmpzMpoly} {Gs : List FmpzMpoly}
    {alP6 alRem alProd : Nat} {qSlots : List (Nat × Nat × (BitVec 64 → Prop))}
    {qTmpInit : List (FmpzMpoly × Nat × (BitVec 64 → Prop))}
    {dQ dR dQexp dP6 dRem dProd : BitVec 64 → Prop} {qexpWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m6 : Mem 64} {Q : Post [i64]}
    (h4nvLt : 4 * F.nvars < 2 ^ 64)
    (hqSlots0 : qPtr = 0#64 → qSlots = []) (hqSlots1 : qPtr ≠ 0#64 → qSlots.length = Gs.length)
    (hdQEq : ∀ k, dQ k ↔ arrSlotsDom qSlots k)
    (hqeLen : qexpWs.length = F.nvars)
    (hdQexpIff : ∀ k, dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k)
    (hwf6 : ar6.Wf) (hExt06 : ar.clearRetired.Extends ar6)
    (hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
      (fun k => arrCapDom qTmpInit k ∨ dQexp k ∨ dProd k ∨ dRem k ∨ dP6 k))
    (hm6a : (FlintArenaAt arena ar6 ⋆ MemDom ar.retired ⋆
      WithDom (FmpzMpolySlotCap pPtr alP6) dP6 ⋆
      WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
      WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
      optExpArrayAt qexp F.nvars qexpWs ⋆ FmpzMpolyArrAtCap st qtmp qTmpInit ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyArrSlots qPtr qSlots ⋆ WithDom (FmpzMpolySlot rPtr) dR ⋆
      optFmpzMpolyRest st rPtr fPtr F ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m6)
    (hQ0 : ∀ (dQ' : BitVec 64 → Prop),
      ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => dQ' k ∨ dR k) →
      (idealCtxPost qPtr ctx pool arena st ar ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ' ⋆
       FmpzMpolyIdealFailRF st rPtr fPtr F dR ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R)
        (storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk m6 i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 :=
    withDom_sep_to_memDom (by framecalc using hm6a : (WithDom (FmpzMpolySlotCap pPtr alP6) dP6 ⋆
          _) m6)
  have h2 :=
    withDom_sep_to_memDom
      (by framecalc using h1 : (WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
            _) m6)
  have h3 :=
    withDom_sep_to_memDom
      (by framecalc using h2 : (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆ _) m6)
  have h4 := optExpArrayAt_to_memDom_ideal hdQexpIff hqeLen (Nat.le_of_lt h4nvLt)
    (by framecalc using h3 : (optExpArrayAt qexp F.nvars qexpWs ⋆ _) m6)
  have h5 := sep_mono (P' := MemDom (arrCapDom qTmpInit)) (fun _ h => fmpzMpolyArrAtCap_to_memDom h)
    (by framecalc using h4 : (FmpzMpolyArrAtCap st qtmp qTmpInit ⋆ _) m6)
  have hmA := memDom_merge (by framecalc using h5 : (MemDom dRem ⋆ MemDom dP6 ⋆ _) m6)
  have hmB :=
    memDom_merge (by framecalc using hmA : (MemDom dProd ⋆ MemDom (fun k => dRem k ∨ dP6 k) ⋆ _) m6)
  have hmC :=
    memDom_merge (by framecalc using hmB : (MemDom dQexp ⋆ MemDom (fun k =>
      dProd k ∨ dRem k ∨ dP6 k) ⋆ _) m6)
  have hmD := memDom_merge (by framecalc using hmC :
    (MemDom (arrCapDom qTmpInit) ⋆ MemDom (fun k => dQexp k ∨ dProd k ∨ dRem k ∨ dP6 k) ⋆ _) m6)
  have hcov : ∀ k, ((arrCapDom qTmpInit k ∨ dQexp k ∨ dProd k ∨ dRem k ∨ dP6 k) ∨ ar6.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar6.top - ar.top) k := by
    intro k; have hc := hCons06 k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc; simp only [false_or] at hc ⊢;
    exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := ar6) (m := m6) hwf6 hExt06.1 hExt06.2.1 hExt06.2.2.1 hcov (by framecalc using hmD)
  have hCtx' := idealCtxPost_pack (qPtr := qPtr) (ctx := ctx) (pool := pool) (arena := arena)
    (m := storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by framecalc using hmRel)
  have hQPack := optQSlots_pack (m := storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
    hqSlots0 hqSlots1
    (by framecalc using hCtx' : (FmpzMpolyArrSlots qPtr qSlots ⋆
          _) (storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hRF := sep_mono (P' := FmpzMpolyIdealFailRF st rPtr fPtr F dR)
    (fun _ h => fmpzMpolyIdealFailRF_of_slot_rest h)
    (by framecalc using hQPack :
      ((WithDom (FmpzMpolySlot rPtr) dR ⋆ optFmpzMpolyRest st rPtr fPtr F) ⋆ _)
        (storeMem m6 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)))
  have hConsEq : ar.Conserves ar (fun k => dQ k ∨ dR k) (fun k => arrSlotsDom qSlots k ∨ dR k) :=
    arena_conserves_congr (fun _ => Iff.rfl) (fun k =>
          by rw [hdQEq k]) (ArenaState.Conserves.refl ar _)
  exact ⟨hstTop, hQ0 (arrSlotsDom qSlots) hConsEq (by framecalc using hRF)⟩

set_option maxHeartbeats 3200000 in
/-- Unified core WP for `fmpz_mpoly_divrem_ideal_monic` covering both disjoint (`r ≠ f`) and
in-place (`r = f`, `q = NULL`) modes. -/
private theorem fmpz_mpoly_divrem_ideal_core_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec) :
    ∀ xs m Q X, fmpzMpolyDivremIdealCoreSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_divrem_ideal_monic.body xs m Q X := by
  rintro ⟨ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, F, Gs, nvR, alR, dQ, dR, R, hwfSt, hwfAr, hnvF, hGsLen, hGsNv, hm, hQ⟩
  have hm0 : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ ⋆
      FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m := by
    have h := mpolyCtxPtrs_unpack
      (by framecalc using hm : (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
    framecalc using h
  have hGsBound : 40 * Gs.length < 2 ^ 64 :=
    fmpzMpolyArrayAt_len_bound (by framecalc using hm0 : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
  obtain ⟨qSlots, hqSlots0, hqSlots1, hdQEq, hm1⟩ := optQSlots_unpack
    (by framecalc using hm0 : (WithDom (optFmpzMpolySlotsAt qPtr Gs.length) dQ ⋆ _) m)
  obtain ⟨hcanF, hFLenLt, hldLenF, hldNvF⟩ := fmpzMpolyIdealRF_read_f hnvF
    (by framecalc using hm1 : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m)
  have hFLenNat : (BitVec.ofNat 64 F.terms.length).toNat = F.terms.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFLenLt]
  have hFNvNat : (BitVec.ofNat 64 F.nvars).toNat = F.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvF]
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hm1)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hm1)
  have hExpCopyDisj : Γ.Has "mpoly_exp_copy" mpolyExpCopyDisjSpec := hExpCopy.of_le Spec.le_or_left
  have hFailNow0 : Q (0#64, ()) m := by
    have hCtx := idealCtxPost_pack (qPtr := qPtr) (ctx := ctx) (pool := pool) (arena := arena)
      (m := m) (by framecalc using hm0)
    have hRF := sep_mono (P' := FmpzMpolyIdealFailRF st rPtr fPtr F dR)
      (fun _ h => fmpzMpolyIdealFailRF_of_slot_rest (by
        have h1 := fmpzMpolyIdealRF_to_slot_rest h
        exact sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR)
          (fun _ hw => ⟨fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1), hw.2⟩) h1))
      (by framecalc using hCtx : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m)
    exact (hQ 0#64 st ar dQ dR m (Or.inl rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl (by framecalc using hRF)
  dsimp only [Func.wp, fmpz_mpoly_divrem_ideal_monic, fmpz_mpoly_divrem_ideal_monic_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 F.nvars, hldNvF, pool, hldPool, arena, hldAr, ?_⟩
  -- Loop 1: validate gens[0..ngens) are monic with nvars = F.nvars (return 0 cleanly if not)
  fwhile_vars (μ := fun k => Gs.length - k.toNat)
    (inv := fun k ml => ml = m ∧ k.toNat ≤ Gs.length ∧
      ∀ j (hj : j < k.toNat) (hjG : j < Gs.length), mpolyIsMonic (Gs[j]'hjG))
  · rintro ⟨hmlEq, hkLe, hMonPrev⟩
    rcases hmlEq.symm with rfl
    fbranch hkLt hkGe
    · have hkLtN : k.toNat < Gs.length := by omega
      have hgkNv : (Gs[k.toNat]'hkLtN).nvars = F.nvars := hGsNv _ (List.getElem_mem hkLtN)
      obtain ⟨Rg, hAtG, _⟩ := fmpzMpolyArrayAt_focus_k hkLtN
        (by framecalc using hm1 : (FmpzMpolyArrayAt st gensPtr Gs ⋆ _) m)
      have hgkCan : mpolyIsCanonical (Gs[k.toNat]'hkLtN) := by
        rcases sep_iff.mp hAtG with ⟨_, _, _, _, ⟨_, _, _, _, _, hcan, _⟩, _⟩; exact hcan
      obtain ⟨_, _, hCapG⟩ := fmpzMpolyAt_to_cap_withDom (by rw [hgkNv]; exact hnvF) hAtG
      obtain ⟨cG, _, hsG, cTailG, _, _, _, _, hlenG, halG, hltG, _, _, hdenG, _, hflG⟩ :=
        fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2) hCapG)
      have hldNvG : loadVal m i64 (gensPtr + k * 40#64 + 32#64) = some (BitVec.ofNat 64 F.nvars) :=
        by
        rw [hgkNv] at hflG; exact loadVal_cell64 (by framecalc using hflG)
      have hldLenG : loadVal m i64 (gensPtr + k * 40#64 + 16#64) =
          some (BitVec.ofNat 64 (Gs[k.toNat]'hkLtN).terms.length) :=
        loadVal_cell64 (by framecalc using hflG)
      refine ⟨BitVec.ofNat 64 F.nvars, hldNvG, ?_⟩
      fbranch hneNv heqNv
      · exact absurd rfl hneNv
      · refine ⟨BitVec.ofNat 64 (Gs[k.toNat]'hkLtN).terms.length, hldLenG, ?_⟩
        fbranch hlenZ hlenNz
        · exact hFailNow0
        · have hGne : (Gs[k.toNat]'hkLtN).terms ≠ [] := fun h => hlenNz (by rw [h]; rfl)
          rcases hGHead : (Gs[k.toNat]'hkLtN).terms with _ | ⟨g0, gRest⟩
          · exact absurd hGHead hGne
          have hldCG : loadVal m i64 (gensPtr + k * 40#64) = some cG :=
            loadVal_cell64 (by framecalc using hflG)
          have hldC0 : loadVal m i64 (cG + 0#64 * 8#64) =
              some (hsG[0]'(by rw [hlenG, hGHead]; simp)) := by
            have h := array64_load_idx_mp (m := m) (a := cG) (xs := hsG ++ cTailG) (i := 0#64)
              (by rw [List.length_append, hlenG, hGHead]; simp; omega) (by framecalc using hflG)
            simp only [BitVec.toNat_ofNat, Nat.zero_mod,
              List.getElem_append_left (by rw [hlenG, hGHead]; simp : 0 < hsG.length)] at h; exact h
          have hdC0 : BigInt.Denotes st (hsG[0]'(by rw [hlenG, hGHead]; simp)) g0.coeff := by
            have h := BigIntListDenotes.getElem hdenG 0
              (by rw [hlenG, hGHead]; simp) (by simp [hGHead])
            simpa [hGHead, List.getElem_map] using h
          refine ⟨cG, hldCG, hsG[0]'(by rw [hlenG, hGHead]; simp), hldC0, ?_⟩
          refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
          refine ⟨st, g0.coeff, 1, _, hwfSt, hdC0, BigInt.Denotes.one st,
            by framecalc using hm1, ?_⟩
          fbranch hcmpNe hcmpEq
          · exact hFailNow0
          · have hg0One : g0.coeff = 1 := (cmpInt64_eq_zero_iff_kit g0.coeff 1).mp hcmpEq
            have hgkMon : mpolyIsMonic (Gs[k.toNat]'hkLtN) :=
              ⟨hgkCan, by rw [hGHead]; exact hg0One⟩
            have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
            exact hBack (k + 1#64) m (by omega) ⟨rfl, by omega, fun j hj hjG => by
              rw [hk1] at hj
              by_cases hjeq : j = k.toNat
              · subst hjeq; exact hgkMon
              · exact hMonPrev j (by omega) hjG⟩
    · -- Validation passed: all generators are monic with nvars = F.nvars
      have hkEq : k.toNat = Gs.length := by omega
      have hGsOk : ∀ g ∈ Gs, g.nvars = F.nvars ∧ mpolyIsMonic g := fun g hg => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
        exact ⟨hGsNv _ (List.getElem_mem hj), hMonPrev j (hkEq ▸ hj) hj⟩
      refine ⟨BitVec.ofNat 64 F.terms.length, hldLenF, ?_⟩
      fbranch hfZero hfNz
      · by_cases hq0 : qPtr = 0#64
        · subst hq0
          simp only [idealCtxPost, ↓reduceIte] at hQ
          exact ideal_zero_f_q0_wp (ctx := ctx) (pool := pool) (arena := arena) (rPtr := rPtr)
            (fPtr := fPtr) (gensPtr := gensPtr) (ngens := ngens) (nvR := nvR) (alR := alR)
            (dR := dR) (R := R) (k := k) (m := m) hwfSt hwfAr hnvF hGsOk hcanF
            (hqSlots0 rfl) hdQEq hFLenNat hfZero (by framecalc using hm1) hQ
        · simp only [idealCtxPost, hq0, ↓reduceIte] at hQ
          exact ideal_zero_f_wp (ctx := ctx) (pool := pool) (arena := arena) (rPtr := rPtr)
            (fPtr := fPtr) (gensPtr := gensPtr) (nvR := nvR) (alR := alR) (dR := dR) (R := R)
            (k := k) (m := m) hwfSt hwfAr hnvF hGsLen hGsOk hcanF hGsBound hqSlots0 hqSlots1
            hdQEq hFLenNat hFNvNat hfZero (by framecalc using hm1) hQ
      · -- Nonzero F path!
        have hFne : F.terms ≠ [] := fun h => hfNz (by rw [h]; rfl)
        have h4nvLt : 4 * F.nvars < 2 ^ 64 := fmpzMpolyIdealRF_nvars_mul4_lt hnvF hFne
          (by framecalc using hm1 : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m)
        have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
          loadVal_cell64 (by unfold FlintArenaAt at hm1; framecalc using hm1)
        have hmFrm := arena_enter_frame (by framecalc using hm1 : (FlintArenaAt arena ar ⋆ _) m)
        have hwfClr : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
        refine ⟨BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 F.terms.length, hldLenF, ?_⟩
        -- Alloc p, rem, prod, qexp
        refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
        refine fmpzMpolyAllocTempSpec_opt hwfClr (by framecalc using hmFrm)
          fun pPtr ar1 dP alP m1 hwf1 hExt01 hCons01 hm1a => ?_
        rw [hFNvNat] at hm1a
        refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
        refine fmpzMpolyAllocTempSpec_zero_opt (st := st) hwf1 (by framecalc using hm1a)
          fun remPtr ar2 dRem alRem m2 hwf2 hExt12 hCons12 hm2 => ?_
        rw [hFNvNat] at hm2
        have hExt02 := ArenaState.Extends.trans hExt01 hExt12
        have hCons02 : ar.clearRetired.Conserves ar2 (fun _ => False) (fun k => dRem k ∨ dP k) :=
          arena_conserves_add_temp hExt01 hExt12 hwf2 hCons01 hCons12
        refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
        refine fmpzMpolyAllocTempSpec_opt hwf2 (by framecalc using hm2)
          fun prodPtr ar3 dProd alProd m3 hwf3 hExt23 hCons23 hm3 => ?_
        rw [hFNvNat] at hm3
        have hExt03 := ArenaState.Extends.trans hExt02 hExt23
        have hCons03 : ar.clearRetired.Conserves ar3 (fun _ => False)
            (fun k => dProd k ∨ dRem k ∨ dP k) :=
          arena_conserves_add_temp hExt02 hExt23 hwf3 hCons02 hCons23
        -- qexp = (nv > 0) ? arena_alloc(arena, nv * 4) : 0
        fjoin_vars (inv := fun qexp m4 =>
          ∃ (ar4 : ArenaState) (qexpWs : List (BitVec 32)) (dQexp : BitVec 64 → Prop),
            ar4.Wf ∧ ar.clearRetired.Extends ar4 ∧
            (F.nvars = 0 → qexp = 0#64 ∧ qexpWs = [] ∧ ∀ k, dQexp k ↔ False) ∧
            (0 < F.nvars → qexp = 0#64 → ∀ k, dQexp k ↔ False) ∧
            (0 < F.nvars → qexp ≠ 0#64 → qexpWs.length = F.nvars ∧
              ∀ k, dQexp k ↔ inRange qexp (4 * F.nvars) k) ∧
            ar.clearRetired.Conserves ar4 (fun _ => False)
              (fun k => dQexp k ∨ dProd k ∨ dRem k ∨ dP k) ∧
            (FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆
             OptDom pPtr (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
             OptDom remPtr (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
             OptDom prodPtr (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
             OptDom qexp (optExpArrayAt qexp F.nvars qexpWs) dQexp ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FmpzMpolyArrSlots qPtr qSlots ⋆
             FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
             FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m4)
        · rintro ⟨ar4, qexpWs, dQexp, hwf4, hExt04, hqe0, hqeNull, hqeOk, hCons04, hm4⟩
          have hFailPre : ∀ (arF' : ArenaState) (dDead : BitVec 64 → Prop) (mF : Mem 64),
              arF'.Wf → ar.clearRetired.Extends arF' →
              ar.clearRetired.Conserves arF' (fun _ => False) dDead →
              (FlintArenaAt arena arF' ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FmpzMpolyArrSlots qPtr qSlots ⋆
               FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
               FmpzMpolyArrayAt st gensPtr Gs ⋆ R) mF →
              storeOk mF i64 (arena + 8#64) ∧
              Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
            fun arF' dDead mF h1 h2 h3 h4 =>
              ideal_fail_pre hwfSt hwfAr hqSlots0 hqSlots1 hdQEq h1 h2 h3 h4
                (fun dQ' hCons => (hQ 0#64 st ar dQ' dR _ (Or.inl rfl) hwfSt
                  (PoolState.Extends.refl st) hwfAr (ArenaState.Extends.refl ar) hCons).2 rfl)
          -- Check if (p == 0 || rem == 0 || prod == 0 || (nv > 0 && qexp == 0))
          refine wp_join0_same (pPtr = 0#64 ∨ remPtr = 0#64 ∨ prodPtr = 0#64 ∨ (0 < F.nvars ∧
            qexp = 0#64))
            (fun _ _ => by
              wp_unfold
              have h1 :=
                optDom_sep_to_memDom
                  (by framecalc using hm4 : (OptDom pPtr (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
                        _) m4)
              have h2 :=
                optDom_sep_to_memDom
                  (by framecalc using h1 : (OptDom remPtr
                        (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆ _) m4)
              have h3 :=
                optDom_sep_to_memDom
                  (by framecalc using h2 : (OptDom prodPtr
                        (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆ _) m4)
              have h4 :=
                optDom_sep_to_memDom
                  (by framecalc using h3 : (OptDom qexp (optExpArrayAt qexp F.nvars qexpWs) dQexp ⋆
                        _) m4)
              have hmA := memDom_merge (by framecalc using h4 : (MemDom dRem ⋆ MemDom dP ⋆ _) m4)
              have hmB := memDom_merge (by framecalc using hmA :
                (MemDom dProd ⋆ MemDom (fun k => dRem k ∨ dP k) ⋆ _) m4)
              have hmC := memDom_merge (by framecalc using hmB :
                (MemDom dQexp ⋆ MemDom (fun k => dProd k ∨ dRem k ∨ dP k) ⋆ _) m4)
              exact hFailPre ar4 _ m4 hwf4 hExt04 hCons04 (by framecalc using hmC))
            (fun Joom hJoom => ?_)
          fbranch hpZ hpNz
          · exact hJoom (Or.inl hpZ)
          fbranch hremZ hremNz
          · exact hJoom (Or.inr (Or.inl hremZ))
          fbranch hprodZ hprodNz
          · exact hJoom (Or.inr (Or.inr (Or.inl hprodZ)))
          refine wp_join0 (fun m4' => m4' = m4 ∧ (0 < F.nvars → qexp ≠ 0#64))
            (fun _ m4' ⟨hm4Eq, hqeOkCond⟩ => ?_) (fun Jqe hJqe => ?_)
          · rcases hm4Eq.symm with rfl; wp_unfold
            have hqeLen : qexpWs.length = F.nvars := by
              by_cases h0 : F.nvars = 0
              · rw [(hqe0 h0).2.1, h0]; rfl
              · exact (hqeOk (Nat.pos_of_ne_zero h0) (hqeOkCond (Nat.pos_of_ne_zero h0))).1
            have hdQexpIff : ∀ k,
              dQexp k ↔ if F.nvars = 0 then False else inRange qexp (4 * F.nvars) k := by
              intro k; by_cases h0 : F.nvars = 0
              · simp only [h0, ↓reduceIte]; exact (hqe0 h0).2.2 k
              · simp only [h0, ↓reduceIte]
                exact (hqeOk (Nat.pos_of_ne_zero h0) (hqeOkCond (Nat.pos_of_ne_zero h0))).2 k
            have hmLive : (FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆
                WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
                WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
                WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
                optExpArrayAt qexp F.nvars qexpWs ⋆
                cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                FmpzMpolyArrSlots qPtr qSlots ⋆
                FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
                FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m4 := by
              have h1 :=
                optDom_unwrap hpNz
                  (by framecalc using hm4 : (OptDom pPtr (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
                        _) m4)
              have h2 :=
                optDom_unwrap hremNz
                  (by framecalc using h1 : (OptDom remPtr
                        (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆ _) m4)
              have h3 :=
                optDom_unwrap hprodNz
                  (by framecalc using h2 : (OptDom prodPtr
                        (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆ _) m4)
              have h4 : (optExpArrayAt qexp F.nvars qexpWs ⋆
                  (WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
                   WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
                   WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
                   FlintArenaAt arena ar4 ⋆ MemDom ar.retired ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                   FmpzMpolyArrSlots qPtr qSlots ⋆
                   FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
                   FmpzMpolyArrayAt st gensPtr Gs ⋆ R)) m4 := by
                by_cases h0 : F.nvars = 0
                · have hq0 := (hqe0 h0).1; subst hq0
                  have hnil :=
                    optDom_nil_elim
                      (by framecalc using h3 : (OptDom 0#64
                            (optExpArrayAt 0#64 F.nvars qexpWs) dQexp ⋆ _) m4)
                  unfold optExpArrayAt; simp only [h0, ↓reduceIte, emp_sep]; framecalc using hnil
                · have hqNz := hqeOkCond (Nat.pos_of_ne_zero h0)
                  have hnz :=
                    optDom_unwrap hqNz
                      (by framecalc using h3 : (OptDom qexp
                            (optExpArrayAt qexp F.nvars qexpWs) dQexp ⋆ _) m4)
                  have hnz' :=
                    sep_mono (P' := optExpArrayAt qexp F.nvars qexpWs) (fun _ hw => hw.1) hnz
                  framecalc using hnz'
              framecalc using h4
            -- Allocate & initialize qtmp if q != 0 && ngens > 0
            fjoin_vars (inv := fun kQt qtmp m5 =>
              ∃ (ar5 : ArenaState) (qTmpInit : List (FmpzMpoly × Nat × (BitVec 64 → Prop))),
                ar5.Wf ∧ ar.clearRetired.Extends ar5 ∧
                ((qPtr = 0#64 ∨ Gs.length = 0) → qtmp = 0#64 ∧ qTmpInit = []) ∧
                ((qPtr ≠ 0#64 ∧ 0 < Gs.length) →
                  qtmp ≠ 0#64 ∧
                    qTmpInit.map Prod.fst = List.replicate Gs.length (mpolyZero F.nvars)) ∧
                ar.clearRetired.Conserves ar5 (fun _ => False)
                  (fun k => arrCapDom qTmpInit k ∨ dQexp k ∨ dProd k ∨ dRem k ∨ dP k) ∧
                (FlintArenaAt arena ar5 ⋆ MemDom ar.retired ⋆
                 WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
                 WithDom (FmpzMpolyAtCap st remPtr (mpolyZero F.nvars) alRem) dRem ⋆
                 WithDom (FmpzMpolySlotCapNv prodPtr F.nvars alProd) dProd ⋆
                 optExpArrayAt qexp F.nvars qexpWs ⋆
                 FmpzMpolyArrAtCap st qtmp qTmpInit ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FmpzMpolyArrSlots qPtr qSlots ⋆
                 FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆
                 FmpzMpolyArrayAt st gensPtr Gs ⋆ R) m5)
            · rintro ⟨ar5, qTmpInit, hwf5, hExt05, hqt0, hqt1, hCons05, hm5⟩
              -- Call fmpz_mpoly_set(arena, p, f)
              obtain ⟨alF, dF, Rf, hSetPre, hSetPost,
                    hSetFail⟩ := fmpzMpolyIdealRF_focus_set_ar hnvF
                (by framecalc using hm5 :
                  (FlintArenaAt arena ar5 ⋆ WithDom (FmpzMpolySlotCapNv pPtr F.nvars alP) dP ⋆
                   FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m5)
              refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
              refine ⟨st, ar5, F, F.nvars, alP, alF, dP, dF, _, hwfSt, hwf5,
                by framecalc using hSetPre, ?_⟩
              dsimp only; intro rcSet ar6 alP6 dP6 m6 _ hwf6 hExt56 hCons56 _
              have hExt06 := ArenaState.Extends.trans hExt05 hExt56
              have hCons06 : ar.clearRetired.Conserves ar6 (fun _ => False)
                  (fun k => arrCapDom qTmpInit k ∨ dQexp k ∨ dProd k ∨ dRem k ∨ dP6 k) :=
                arena_conserves_iff (fun _ => (or_reord5_5 _ _ _ _ _).symm)
                  (arena_conserves_update_left hExt05 hExt56 hwf6
                    (arena_conserves_iff (fun _ => or_reord5_5 _ _ _ _ _) hCons05) hCons56)
              refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
              · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                have hm6a := hSetPost ar6 st alP6 dP6 m6 (PoolState.Extends.refl st)
                  (by framecalc using hm6)
                exact ideal_main_loop_wp (ctx := ctx) (pool := pool) (arena := arena)
                  (rPtr := rPtr) (fPtr := fPtr) (gensPtr := gensPtr) (pPtr := pPtr)
                  (remPtr := remPtr) (prodPtr := prodPtr) (nvR := nvR) (alR := alR)
                  (alP6 := alP6) (alRem := alRem) (alProd := alProd) (dR := dR) (R := R)
                  (kQt := kQt) (m6 := m6) hSet hExpDiv hExpSub hPush hMulTerm hSubCap hExpCopy
                  hwfSt hwfAr hnvF hGsLen h4nvLt hGsOk hcanF hqSlots0 hqSlots1 hdQEq hFNvNat
                  hqeLen hdQexpIff hqt0 hqt1 hwf6 hExt06 hCons06 (by framecalc using hm6a) hQ
              · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                have hm6a :=
                  hSetFail ar6 st alP6 dP6 m6 (PoolState.Extends.refl st) (by framecalc using hm6)
                exact ideal_fail_set_p (m6 := m6) h4nvLt hqSlots0 hqSlots1 hdQEq hqeLen hdQexpIff
                  hwf6 hExt06 hCons06 (by framecalc using hm6a)
                  (fun dQ' hCons => (hQ 0#64 st ar dQ' dR _ (Or.inl rfl) hwfSt
                    (PoolState.Extends.refl st) hwfAr (ArenaState.Extends.refl ar) hCons).2 rfl)
            · exact ideal_qtmp_init_wp (k := k) hAlloc hnvF hGsLen hGsBound h4nvLt hwf4 hExt04
                hCons04 hqeLen hdQexpIff hmLive hJ hFailPre
          · -- Evaluate `nv > 0 && qexp == 0`
            fbranch hnvPos hnvZ
            · have hnvGt0 : 0 < F.nvars := by rw [← hFNvNat]; exact hnvPos
              fbranch hqeZ hqeNz
              · exact hJoom (Or.inr (Or.inr (Or.inr ⟨hnvGt0, hqeZ⟩)))
              · exact hJqe m4 ⟨rfl, fun _ => hqeNz⟩
            · have hnv0 : F.nvars = 0 := by
                have h : BitVec.ofNat 64 F.nvars = 0#64 :=
                  BitVec.eq_of_toNat_eq (by simpa using hnvZ)
                have h1 := congrArg BitVec.toNat h; rw [hFNvNat] at h1; exact h1
              exact hJqe m4 ⟨rfl, fun h => by omega⟩
        · -- Evaluate `qexp = (nv > 0ULL) ? fmpz_mpoly_arena_alloc(arena, nv * 4ULL) : 0ULL`
          fbranch hnvPos hnvZ
          · have hnvGt0 : 0 < F.nvars := by rw [← hFNvNat]; exact hnvPos
            have h4nvBv : (BitVec.ofNat 64 F.nvars * 4#64).toNat = 4 * F.nvars := by
              rw [BitVec.toNat_mul, hFNvNat, show (4#64 : BitVec 64).toNat = 4 from rfl,
                Nat.mul_comm, Nat.mod_eq_of_lt h4nvLt]
            refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨ar3, _, hwf3, by framecalc using hm3, ?_⟩
            dsimp only; intro qePtr m4 hqeRes
            rcases hqeRes with ⟨rfl, hm4⟩ | ⟨hqeEq, hqeNe0, hqeLe, hwf3b, hExt3b, hm4⟩
            · have hOpt0 :=
                sep_mono (P' := OptDom 0#64 (optExpArrayAt 0#64 F.nvars []) (fun _ => False))
                (fun _ he => by unfold OptDom; simp only [↓reduceIte]; exact ⟨fun _ h => h, he⟩)
                (sep_emp_intro hm4)
              exact hJ 0#64 m4 ⟨ar3, [], fun _ => False, hwf3, hExt03, fun h => by omega,
                fun _ _ _ => Iff.rfl, fun _ h => absurd rfl h,
                arena_conserves_iff (fun _ => by simp) hCons03, by framecalc using hOpt0⟩
            · have h4nvAl : ((if (BitVec.ofNat 64 F.nvars * 4#64).toNat = 0 then 8
                  else (BitVec.ofNat 64 F.nvars * 4#64).toNat) + 7) / 8 * 8 =
                    align8 (4 * F.nvars) := by
                rw [h4nvBv]; unfold align8; split <;> omega
              generalize hSzDef : ((if BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 =>
                x1 && x2) i64
                  (BitVec.ofNat 64 F.nvars) 4#64) = 0 then 8
                else BitVec.toNat (lift2 (fun {n} x1 x2 => x1 * x2) (fun x1 x2 => x1 && x2) i64
                  (BitVec.ofNat 64 F.nvars) 4#64)) + 7) / 8 * 8 = qeAlSz at hqeLe hwf3b hExt3b hm4
              have hSzEq : qeAlSz = align8 (4 * F.nvars) := by rw [← hSzDef]; exact h4nvAl
              subst hSzEq
              have hpadLe : 4 * F.nvars ≤ align8 (4 * F.nvars) := by unfold align8; omega
              have halLt : align8 (4 * F.nvars) < 2 ^ 58 := by have := hwf3.2.1; omega
              have hsp := region_split (a := qePtr)
                (n1 := 4 * F.nvars) (n2 := align8 (4 * F.nvars) - 4 * F.nvars) (by omega)
              rw [show align8 (4 * F.nvars) =
                  4 * F.nvars + (align8 (4 * F.nvars) - 4 * F.nvars) by omega,
                hsp] at hm4
              obtain ⟨ws, hwsLen, hmArr⟩ := region_to_array32_sep (n := F.nvars) (by omega)
                (by framecalc using hm4 : (region qePtr (4 * F.nvars) ⋆ _) m4)
              have hmAbs :=
                arena_absorb_region (by omega : align8 (4 * F.nvars) - 4 * F.nvars ≤ 2 ^ 64)
                (by framecalc using hmArr :
                  (FlintArenaAt arena (ar3.bump (align8 (4 * F.nvars))) ⋆
                   region (qePtr + BitVec.ofNat 64 (4 * F.nvars))
                     (align8 (4 * F.nvars) - 4 * F.nvars) ⋆ _) m4)
              let ar4 := (ar3.bump (align8 (4 * F.nvars))).retire
                (inRange (qePtr + BitVec.ofNat 64 (4 * F.nvars))
                  (align8 (4 * F.nvars) - 4 * F.nvars))
              have hwf4 : ar4.Wf := ArenaState.Wf.retire hwf3b
              have hExt34 : ar3.Extends ar4 :=
                ArenaState.Extends.trans hExt3b (ArenaState.Extends.retire _ _)
              have hCons34 : ar3.Conserves ar4 (fun _ => False) (inRange qePtr (4 * F.nvars)) := by
                intro k; dsimp only [ar4, ArenaState.retire, ArenaState.bump, ArenaState.Delta]
                simp only [Nat.add_sub_cancel_left, false_or]; rw [← hqeEq]
                have hadd := inRange_add_iff (a := qePtr)
                  (n1 := 4 * F.nvars) (n2 := align8 (4 * F.nvars) - 4 * F.nvars) (by omega) (k := k)
                rw [show 4 * F.nvars + (align8 (4 * F.nvars) - 4 * F.nvars) =
                    align8 (4 * F.nvars) by omega] at hadd
                grind
              have hCons04 := arena_conserves_add_temp hExt03 hExt34 hwf4 hCons03 hCons34
              have hOptQ :=
                sep_mono (P' :=
                      OptDom qePtr (optExpArrayAt qePtr F.nvars ws) (inRange qePtr (4 * F.nvars)))
                (fun _ ha => by
                  unfold OptDom; simp only [hqeNe0, ↓reduceIte]
                  exact ⟨by unfold optExpArrayAt; simp only [show F.nvars ≠ 0 by omega,
                        ↓reduceIte]; exact ha,
                    by have hr := array_bits_to_region (b := 4) (by rw [hwsLen]; omega) ha
                       rw [hwsLen, region_eq_memDom (Nat.le_of_lt h4nvLt)] at hr; exact hr⟩)
                (by framecalc using hmAbs : (array (t := i32) qePtr ws ⋆ _) m4)
              exact hJ qePtr m4
                ⟨ar4, ws, inRange qePtr (4 * F.nvars),
                 hwf4, ArenaState.Extends.trans hExt03 hExt34, fun h => by omega,
                 fun _ h => absurd h hqeNe0, fun _ _ => ⟨hwsLen, fun _ => Iff.rfl⟩,
                 hCons04, by framecalc using hOptQ⟩
          · have hnv0 : F.nvars = 0 := by
              have h : BitVec.ofNat 64 F.nvars = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hnvZ)
              have h1 := congrArg BitVec.toNat h; rw [hFNvNat] at h1; exact h1
            have hOpt0 :=
              sep_mono (P' := OptDom 0#64 (optExpArrayAt 0#64 F.nvars []) (fun _ => False))
              (fun _ he => by unfold OptDom; simp only [↓reduceIte]; exact ⟨fun _ h => h, he⟩)
              (sep_emp_intro hm3)
            exact hJ 0#64 m3 ⟨ar3, [], fun _ => False, hwf3, hExt03,
              fun _ => ⟨rfl, rfl, fun _ => Iff.rfl⟩, fun h => by omega, fun h => by omega,
              arena_conserves_iff (fun _ => by simp) hCons03, by framecalc using hOpt0⟩
  · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩

private theorem idealCtxPost_to_flintPolyCtx {qPtr ctx pool arena : BitVec 64}
    {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (idealCtxPost qPtr ctx pool arena st ar ⋆ R) m) :
    (FlintPolyCtxAt ctx st ar ⋆ R) m := by
  unfold idealCtxPost at hm
  by_cases hq : qPtr = 0#64
  · simp only [hq, ↓reduceIte] at hm
    have h0 := mpolyCtxPtrs_unpack hm
    exact sep_mono (P' := FlintPolyCtxAt ctx st ar) (fun _ h => ⟨pool, arena, h⟩)
      (by framecalc using h0 : ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool st ⋆ FlintArenaAt arena ar) ⋆ R) m)
  · simp only [hq, ↓reduceIte] at hm; exact hm

private theorem fmpzMpolyArrayAt_all_can {st : PoolState} :
    ∀ {p : BitVec 64} {gs : List FmpzMpoly} {R : Mem 64 → Prop} {m : Mem 64},
      (FmpzMpolyArrayAt st p gs ⋆ R) m → ∀ g ∈ gs, mpolyIsCanonical g
  | _, [], _, _, _, _, hg => nomatch hg
  | p, g :: gs, R, m, hm, g', hg' => by
    unfold FmpzMpolyArrayAt at hm
    rcases List.mem_cons.mp hg' with rfl | hmem
    · rcases sep_iff.mp (by framecalc using hm : (FmpzMpolyAt st p g' ⋆ _) m)
        with ⟨_, _, _, _, ⟨_, _, _, _, _, hcan, _⟩, _⟩
      exact hcan
    · exact fmpzMpolyArrayAt_all_can (by framecalc using hm :
        (FmpzMpolyArrayAt st (p + 40#64) gs ⋆ _) m) g' hmem

/-- `fmpz_mpoly_divrem_ideal_monic(ctx, q, r, f, gens, ngens) -> {0, 1}`: dual-mode
(disjoint ∨ in-place `r = f`, `q = NULL`) WP proof. -/
theorem fmpz_mpoly_divrem_ideal_monic_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec) :
    ∀ xs m Q X, fmpzMpolyDivremIdealMonicFullSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_divrem_ideal_monic.body xs m Q X := by
  rintro ⟨ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ⟨⟩⟩ m Q X (hDisj | hInpl)
  · rcases hDisj with ⟨st, ar, F, Gs, dQ, dR, R, hwfSt, hwfAr, hnvF, hGsLen, hGsOk, hm, hQ⟩
    rcases sep_iff.mp (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
      with ⟨m1, m2, hu, hd, ⟨pool, arena, hctx⟩, hr⟩
    have hmPtrs := mpolyCtxPtrs_pack (m := m)
      (by have h := sep_iff.mpr ⟨m1, m2, hu, hd, hctx, hr⟩; framecalc using h)
    obtain ⟨alR, hm1⟩ := fmpzMpolySlot_withDom_to_cap
      (by framecalc using hmPtrs : (WithDom (FmpzMpolySlot rPtr) dR ⋆ _) m)
    obtain ⟨nvR, hm2⟩ := fmpzMpolySlotCap_withDom_to_nv hm1
    obtain ⟨alF, dF, hm3⟩ := fmpzMpolyAt_to_cap_withDom hnvF
      (by framecalc using hm2 : (FmpzMpolyAt st fPtr F ⋆ _) m)
    have hNeRF : rPtr ≠ fPtr := fmpzMpolySlotCapNv_atCap_ne (m := m) (by framecalc using hm3)
    have hmRF : (FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR ⋆ _) m :=
      sep_mono (P' := FmpzMpolyIdealRF st rPtr fPtr F nvR alR dR) (fun _ h => Or.inl ⟨hNeRF, h⟩)
        (by framecalc using hm2 : ((WithDom (FmpzMpolySlotCapNv rPtr nvR alR) dR ⋆
              FmpzMpolyAt st fPtr F) ⋆ _) m)
    refine fmpz_mpoly_divrem_ideal_core_wp Γ hCmp hAlloc hAllocTemp hSet hExpDiv hExpSub
      hPush hMulTerm hSubCap hExpCopy (ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ()) m Q X
      ⟨pool, arena, st, ar, F, Gs, nvR, alR, dQ, dR, R, hwfSt, hwfAr, hnvF, hGsLen,
       fun g hg => (hGsOk g hg).1, by framecalc using hmRF, ?_⟩
    intro rc st' ar' dQ' dR' m' hrc hwf' hExt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Qs Rem alR' hSpec hm' => ?_, fun h0 hm' => ?_⟩
    · have hm'c := idealCtxPost_to_flintPolyCtx
        (by framecalc using hm' : (idealCtxPost qPtr ctx pool arena st' ar' ⋆ _) m')
      have hOut :=
        sep_mono (P' :=
              WithDom (FmpzMpolyAt st' rPtr Rem) dR' ⋆ FmpzMpolyAt st' fPtr F) (fun _ h => by
        rcases h with ⟨_, hA⟩ | ⟨hEq, _⟩
        · exact sep_mono (P' :=
              WithDom (FmpzMpolyAt st' rPtr Rem) dR') (fun _ hw => ⟨fmpzMpolyAtCap_to_at hw.1,
                hw.2⟩) hA
        · exact absurd hEq hNeRF)
        (by framecalc using hm'c : (FmpzMpolyIdealOutRF st' rPtr fPtr F Rem alR' dR' ⋆ _) m')
      exact (hQ rc st' ar' dQ' dR' m' hrc hwf' hExt' hwfAr' hExtAr' hCons').1 h1 Qs Rem hSpec
        (by framecalc using hOut)
    · have hm'c := idealCtxPost_to_flintPolyCtx
        (by framecalc using hm' : (idealCtxPost qPtr ctx pool arena st' ar' ⋆ _) m')
      have hFail :=
        sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR' ⋆ FmpzMpolyAt st' fPtr F) (fun _ h => by
        rcases h with ⟨_, hA⟩ | ⟨hEq, _⟩
        · exact hA
        · exact absurd hEq hNeRF)
        (by framecalc using hm'c : (FmpzMpolyIdealFailRF st' rPtr fPtr F dR' ⋆ _) m')
      exact (hQ rc st' ar' dQ' dR' m' hrc hwf' hExt' hwfAr' hExtAr' hCons').2 h0
        (by framecalc using hFail)
  · rcases hInpl with ⟨st, ar, F, Gs, dF, R, rfl, rfl, hwfSt, hwfAr, hnvF, hGsLen, hGsOk, hm, hQ⟩
    rcases sep_iff.mp (by framecalc using hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
      with ⟨m1, m2, hu, hd, ⟨pool, arena, hctx⟩, hr⟩
    have hmPtrs := mpolyCtxPtrs_pack (m := m)
      (by have h := sep_iff.mpr ⟨m1, m2, hu, hd, hctx, hr⟩; framecalc using h)
    have hmCap : ∃ alF, (WithDom (FmpzMpolyAtCap st rPtr F alF) dF ⋆
        (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyArrayAt st gensPtr Gs ⋆ R)) m := by
      rcases sep_iff.mp (by framecalc using hmPtrs : (WithDom (FmpzMpolyAt st rPtr F) dF ⋆ _) m)
        with ⟨m1', m2', hu', hd', ⟨hAt, hdom⟩, hr'⟩
      obtain ⟨alF, hCap⟩ := fmpzMpolyAt_to_atCap hnvF hAt
      exact ⟨alF, sep_iff.mpr ⟨m1', m2', hu', hd', ⟨hCap, hdom⟩, by framecalc using hr'⟩⟩
    obtain ⟨alF, hm1⟩ := hmCap
    have hmRF : (FmpzMpolyIdealRF st rPtr rPtr F F.nvars alF dF ⋆ _) m :=
      sep_mono (P' := FmpzMpolyIdealRF st rPtr rPtr F F.nvars alF dF)
        (fun _ h => Or.inr ⟨rfl, rfl, h⟩) hm1
    have hmQ0 := sep_mono (P' := WithDom (optFmpzMpolySlotsAt 0#64 Gs.length) (fun _ => False))
      (fun _ he => ⟨by unfold optFmpzMpolySlotsAt; simp only [↓reduceIte]; exact he,
        by rw [memDom_empty]; exact he⟩) (sep_emp_intro hmRF)
    refine fmpz_mpoly_divrem_ideal_core_wp Γ hCmp hAlloc hAllocTemp hSet hExpDiv hExpSub
      hPush hMulTerm hSubCap hExpCopy (ctx, 0#64, rPtr, rPtr, gensPtr, ngens, ()) m Q X
      ⟨pool, arena, st, ar, F, Gs, F.nvars, alF, fun _ => False, dF, R, hwfSt, hwfAr, hnvF,
       hGsLen, fun g hg => (hGsOk g hg).1, by framecalc using hmQ0, ?_⟩
    intro rc st' ar' dQ' dR' m' hrc hwf' hExt' hwfAr' hExtAr' hCons'
    refine ⟨fun h1 Qs Rem alR' hSpec hm' => ?_, fun h0 hm' => ?_⟩
    · have hm'c := idealCtxPost_to_flintPolyCtx
        (by framecalc using hm' : (idealCtxPost 0#64 ctx pool arena st' ar' ⋆ _) m')
      have hdQ0 : ∀ k, dQ' k ↔ False := by
        rcases sep_iff.mp (by
            framecalc using hm'c : (WithDom (optFmpzMpolyArrayAt st' 0#64 Qs) dQ' ⋆
              _) m')
          with ⟨m1', _, _, _, ⟨he, hdom⟩, _⟩
        unfold optFmpzMpolyArrayAt at he; simp only [↓reduceIte] at he
        intro k; have hmE : MemDom (fun _ => False) m1' := by rw [memDom_empty]; exact he
        rw [← hdom k]; exact hmE k
      have hConsF : ar.Conserves ar' dF dR' := fun k => by
        have hc := hCons' k; simp [hdQ0 k] at hc; exact hc
      have hmNoQ : (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyIdealOutRF st' rPtr rPtr F Rem alR' dR' ⋆
          FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' := by
        have h0 := sep_mono (P' := emp) (fun _ hw => by
          have h := hw.1; unfold optFmpzMpolyArrayAt at h; simp only [↓reduceIte] at h; exact h)
          (by framecalc using hm'c : (WithDom (optFmpzMpolyArrayAt st' 0#64 Qs) dQ' ⋆ _) m')
        rw [emp_sep] at h0; framecalc using h0
      have hOut := sep_mono (P' := WithDom (FmpzMpolyAt st' rPtr Rem) dR') (fun _ h => by
        rcases h with ⟨hne, _⟩ | ⟨_, hA⟩; exact absurd rfl hne;
        exact ⟨fmpzMpolyAtCap_to_at hA.1, hA.2⟩)
        (by framecalc using hmNoQ : (FmpzMpolyIdealOutRF st' rPtr rPtr F Rem alR' dR' ⋆ _) m')
      exact (hQ rc st' ar' dR' m' hrc hwf' hExt' hwfAr' hExtAr' hConsF).1 h1 Qs Rem hSpec
        (by framecalc using hOut)
    · have hm'c := idealCtxPost_to_flintPolyCtx
        (by framecalc using hm' : (idealCtxPost 0#64 ctx pool arena st' ar' ⋆ _) m')
      have hdQ0 : ∀ k, dQ' k ↔ False := by
        rcases sep_iff.mp
          (by framecalc using hm'c : (WithDom (optFmpzMpolySlotsAt 0#64 Gs.length) dQ' ⋆ _) m')
          with ⟨m1', _, _, _, ⟨he, hdom⟩, _⟩
        unfold optFmpzMpolySlotsAt at he; simp only [↓reduceIte] at he
        intro k; have hmE : MemDom (fun _ => False) m1' := by rw [memDom_empty]; exact he
        rw [← hdom k]; exact hmE k
      have hConsF : ar.Conserves ar' dF dR' := fun k => by
        have hc := hCons' k; simp [hdQ0 k] at hc; exact hc
      have hmNoQ : (FlintPolyCtxAt ctx st' ar' ⋆ FmpzMpolyIdealFailRF st' rPtr rPtr F dR' ⋆
          FmpzMpolyArrayAt st' gensPtr Gs ⋆ R) m' := by
        have h0 := sep_mono (P' := emp) (fun _ hw => by
          have h := hw.1; unfold optFmpzMpolySlotsAt at h; simp only [↓reduceIte] at h; exact h)
          (by framecalc using hm'c : (WithDom (optFmpzMpolySlotsAt 0#64 Gs.length) dQ' ⋆ _) m')
        rw [emp_sep] at h0; framecalc using h0
      have hFail := sep_mono (P' := WithDom (FmpzMpolySlot rPtr) dR') (fun _ h => by
        rcases h with ⟨hne, _⟩ | ⟨_, hA⟩; exact absurd rfl hne; exact hA)
        (by framecalc using hmNoQ : (FmpzMpolyIdealFailRF st' rPtr rPtr F dR' ⋆ _) m')
      exact (hQ rc st' ar' dR' m' hrc hwf' hExt' hwfAr' hExtAr' hConsF).2 h0
        (by framecalc using hFail)

/-- Calcium-dependency WP proof for `fmpz_mpoly_divrem_ideal_monic` (`CaPolyCtxPtrs`-preserving,
handling non-monic generators cleanly via `rc = 0`, and proving complex ideal evaluation
preservation). -/
theorem fmpz_mpoly_divrem_ideal_ca_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    (hExpCopy : Γ.Has "mpoly_exp_copy" mpolyExpCopySpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyDivremIdealSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_divrem_ideal_monic.body xs m Q X := by
  rintro ⟨ctx, qPtr, rPtr, fPtr, gensPtr, ngens, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, F, gs, R, rfl, rfl, hwfSt, hwfAr, hnvF, hgsLen, hgsNv, hm, hQ⟩
  have hgsCan : ∀ g ∈ gs, mpolyIsCanonical g :=
    fmpzMpolyArrayAt_all_can (by framecalc using hm : (FmpzMpolyArrayAt st gensPtr gs ⋆ _) m)
  obtain ⟨alF, dF, hm1⟩ := fmpzMpolyAt_to_cap_withDom hnvF
    (by framecalc using hm : (FmpzMpolyAt st rPtr F ⋆ _) m)
  have hmRF : (FmpzMpolyIdealRF st rPtr rPtr F F.nvars alF dF ⋆ _) m :=
    sep_mono (P' := FmpzMpolyIdealRF st rPtr rPtr F F.nvars alF dF)
      (fun _ h => Or.inr ⟨rfl, rfl, h⟩) hm1
  have hmQ0 := sep_mono (P' := WithDom (optFmpzMpolySlotsAt 0#64 gs.length) (fun _ => False))
    (fun _ he => ⟨by unfold optFmpzMpolySlotsAt; simp only [↓reduceIte]; exact he,
      by rw [memDom_empty]; exact he⟩) (sep_emp_intro hmRF)
  have hmQ0' : (WithDom (optFmpzMpolySlotsAt 0#64 gs.length) (fun _ => False) ⋆
      FmpzMpolyIdealRF st rPtr rPtr F F.nvars alF dF ⋆
      MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyArrayAt st gensPtr gs ⋆ R) m := by
    change (WithDom (optFmpzMpolySlotsAt 0#64 gs.length) (fun _ => False) ⋆
      FmpzMpolyIdealRF st rPtr rPtr F F.nvars alF dF ⋆
      CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyArrayAt st gensPtr gs ⋆ R) m
    framecalc using hmQ0
  refine fmpz_mpoly_divrem_ideal_core_wp Γ hCmp hAlloc hAllocTemp hSet hExpDiv hExpSub
    hPush hMulTerm hSubCap hExpCopy (ctx, 0#64, rPtr, rPtr, gensPtr, ngens, ()) m Q X
    ⟨pool, arena, st, ar, F, gs, F.nvars, alF, fun _ => False, dF, R, hwfSt, hwfAr, hnvF,
     hgsLen, hgsNv, by framecalc using hmQ0', ?_⟩
  intro rc st' ar' dQ' dR' m' hrc hwf' hExt' hwfAr' hExtAr' _
  simp only [idealCtxPost, ↓reduceIte]
  refine ⟨fun h1 Qs Rem alR' hSpec hm' => ?_, fun h0 hm' => ?_⟩
  · have hmNoQ : (MpolyCtxPtrs ctx pool arena st' ar' ⋆
        FmpzMpolyIdealOutRF st' rPtr rPtr F Rem alR' dR' ⋆
        FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m' := by
      have h0 := sep_mono (P' := emp) (fun _ hw => by
        have h := hw.1; unfold optFmpzMpolyArrayAt at h; simp only [↓reduceIte] at h; exact h)
        (by framecalc using hm' : (WithDom (optFmpzMpolyArrayAt st' 0#64 Qs) dQ' ⋆ _) m')
      rw [emp_sep] at h0; framecalc using h0
    have hOut := sep_mono (P' := FmpzMpolyAt st' rPtr Rem) (fun _ h => by
      rcases h with ⟨hne, _⟩ | ⟨_, hA⟩
      · exact absurd rfl hne
      · exact fmpzMpolyAtCap_to_at hA.1)
      (by framecalc using hmNoQ : (FmpzMpolyIdealOutRF st' rPtr rPtr F Rem alR' dR' ⋆ _) m')
    have hOutCa : (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyAt st' rPtr Rem ⋆
        FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m' := by
      change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyAt st' rPtr Rem ⋆
        FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m'
      framecalc using hOut
    have hEval : ∀ v : Nat → CComplex, (∀ g ∈ gs, evalMpolyC g v = (0, 0)) →
        evalMpolyC Rem v = evalMpolyC F v := fun v hvan => by
      rw [evalMpolyC_eq, evalMpolyC_eq]
      exact (mpolyDivremIdeal_eval_eq hSpec
        (fun g hg => ⟨hgsNv g hg, fun t ht => ((hgsCan g hg).1 t ht).2⟩)
        (fun g hg => by rw [← evalMpolyC_eq]; exact hvan g hg)).symm
    exact (hQ rc st' ar' Rem m' hrc ⟨hwf', hExt', hwfAr', hExtAr'⟩).1 h1 hSpec.2.1 hEval hOutCa
  · have hmNoQ : (MpolyCtxPtrs ctx pool arena st' ar' ⋆
        FmpzMpolyIdealFailRF st' rPtr rPtr F dR' ⋆
        FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m' := by
      have h0 := sep_mono (P' := emp) (fun _ hw => by
        have h := hw.1; unfold optFmpzMpolySlotsAt at h; simp only [↓reduceIte] at h; exact h)
        (by framecalc using hm' : (WithDom (optFmpzMpolySlotsAt 0#64 gs.length) dQ' ⋆ _) m')
      rw [emp_sep] at h0; framecalc using h0
    have hFail := sep_mono (P' := FmpzMpolySlot rPtr) (fun _ h => by
      rcases h with ⟨hne, _⟩ | ⟨_, hA⟩
      · exact absurd rfl hne
      · exact hA.1)
      (by framecalc using hmNoQ : (FmpzMpolyIdealFailRF st' rPtr rPtr F dR' ⋆ _) m')
    have hFailCa : (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolySlot rPtr ⋆
        FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m' := by
      change (MpolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolySlot rPtr ⋆
        FmpzMpolyArrayAt st' gensPtr gs ⋆ R) m'
      framecalc using hFail
    exact (hQ rc st' ar' F m' hrc ⟨hwf', hExt', hwfAr', hExtAr'⟩).2 h0 hFailCa

#assert_std3 fmpz_mpoly_divrem_ideal_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
