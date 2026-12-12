/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarRoots
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmCore
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import Lean
meta import LeanQbe.T.Logic.FrameCalc.Repack
meta import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.FrameCalcExt.MonoPool

/-!
# FrameCalc WP Proof for `qqbar_roots_fmpq_poly_real_cert` (Fn 12) Helper Phases
(`Proofs/QqbarRootsSturmBody.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 12: `qqbar_roots_fmpq_poly_real_cert` (`qqbarRootsFmpqPolyRealCertFullSpec`)

Proves full optional-NULL (`roots_out` / `ivals_out`) safety, full `RealRootCert` mathematical
soundness (strictly ascending disjoint IVT intervals + certified `QqbarIsoAt` unique real roots
exhausting all real roots of `P`), and complete arena/scratch frame reclamation.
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
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private Optional-NULL, Interval-Copy, Arena-Frame, & Math Helpers -/

theorem rc_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

theorem rc_conserves_merge {ar0 ar1 ar2 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (h12 : ar0.Extends ar1) (h23 : ar1.Extends ar2)
    (hc1 : ar0.Conserves ar1 d0 d1)
    (hc2 : ar1.Conserves ar2 (fun _ => False) d2) :
    ar0.Conserves ar2 d0 (fun k => d1 k ∨ d2 k) := by
  intro k
  have h1 := hc1 k; have h2 := hc2 k
  have hcap2 : ar2.top < 2 ^ 58 := by have := hwf2.1; have := hwf2.2.1; omega
  have hd : ar0.Delta ar2 k ↔ ar0.Delta ar1 k ∨ ar1.Delta ar2 k := by
    unfold ArenaState.Delta
    have hbuf1 : ar1.bufPtr = ar0.bufPtr := h12.1
    have htop1 : ar0.top ≤ ar1.top := h12.2.2.1
    have htop2 : ar1.top ≤ ar2.top := h23.2.2.1
    rw [hbuf1]
    have hsum : ar2.top - ar0.top = (ar1.top - ar0.top) + (ar2.top - ar1.top) := by omega
    rw [hsum, inRange_add_iff (by omega)]
    have hadd : ar0.bufPtr + BitVec.ofNat 64 ar0.top + BitVec.ofNat 64 (ar1.top - ar0.top) =
        ar0.bufPtr + BitVec.ofNat 64 ar1.top := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hadd]
  grind

theorem rc_conserves_sub_step {ar0 ar1 ar2 : ArenaState}
    {d0 dRest dSlot dSlot' : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 d0 (fun k => dRest k ∨ dSlot k))
    (hC12 : ar1.Conserves ar2 dSlot dSlot') :
    ar0.Conserves ar2 d0 (fun k => dRest k ∨ dSlot' k) := by
  have hC12' : ar1.Conserves ar2 (fun k => dRest k ∨ dSlot k) (fun k => dRest k ∨ dSlot' k) := by
    intro k; have h := hC12 k; grind
  exact ArenaState.Conserves.trans hExt01 hExt12 hwf2 hC01 hC12'

theorem rc_conserves_rhs_iff {ar0 ar1 : ArenaState} {d0 d1 d2 : BitVec 64 → Prop}
    (hc : ar0.Conserves ar1 d0 d1) (hiff : ∀ k, d1 k ↔ d2 k) :
    ar0.Conserves ar1 d0 d2 := fun k => by rw [← hiff k]; exact hc k

theorem rc_qqbarCtx_enter_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ R) m) :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆
     MemDom ar.retired ⋆ R) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack hm
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := by unfold FlintPolyCtxPtrs; framecalc using hu
  have hE := flintPolyCtxPtrs_enter_frame (by framecalc using hP :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ _) m)
  unfold FlintPolyCtxPtrs at hE
  have hPk := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hE :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar.clearRetired ⋆ region scrPtr scrCap ⋆ (MemDom ar.retired ⋆ R)) m)
  framecalc using hPk

theorem rc_qqbarCtx_release_frame {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar0 ar1 : ArenaState} {dDead : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf1 : ar1.Wf) (hExt : ar0.clearRetired.Extends ar1)
    (hCons : ar0.clearRetired.Conserves ar1 (fun _ => False) dDead)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
      MemDom dDead ⋆ MemDom ar0.retired ⋆ R) m) :
    storeOk m i64 (arenaPtr + 8#64) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar0 scrPtr scrCap ⋆ R)
      (storeMem m i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar0.top)) := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆ _) m)
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := by unfold FlintPolyCtxPtrs; framecalc using hu
  have hcov : ∀ k, (dDead k ∨ ar1.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k := fun k => by
    have hc := hCons k; unfold ArenaState.Delta ArenaState.clearRetired at hc
    simp only [false_or] at hc
    exact hc
  obtain ⟨hs, mRel⟩ := flintPolyCtxPtrs_release_frame (ctx := polyPtr) (pool := poolPtr)
    (arena := arenaPtr) (ar0 := ar0) (arF := ar1) hwf1
    hExt.1 hExt.2.1 hExt.2.2.1 hcov (by framecalc using hP :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         region scrPtr scrCap ⋆ R)) m)
  unfold FlintPolyCtxPtrs at mRel
  exact ⟨hs, qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using mRel :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar0 ⋆ region scrPtr scrCap ⋆ _) _)⟩

theorem rc_optHdrSlots_to_anySlots {p : BitVec 64} {cap : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (OptQqbarHdrSlotsAt p cap d ⋆ R) m) : (OptQqbarAnySlotsAt p cap d ⋆ R) m := by
  unfold OptQqbarHdrSlotsAt at hm; unfold OptQqbarAnySlotsAt
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    exact sep_mono (P := WithDom (QqbarHdrSlotsAt p cap) d)
      (P' := WithDom (QqbarAnySlotsAt p cap) d)
      (fun _ ⟨h1, h2⟩ => ⟨qqbarHdrSlotsAt_to_anySlots h1, h2⟩) hm

theorem rc_optHdrSlots_to_nilTail {st : PoolState} {p : BitVec 64} {cap : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (OptQqbarHdrSlotsAt p cap d ⋆ R) m) :
    (OptQqbarIsoTailAt st p [] cap d ⋆ R) m := by
  unfold OptQqbarHdrSlotsAt at hm; unfold OptQqbarIsoTailAt
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    simp only [List.length_nil, QqbarIsoArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
    exact sep_mono (P := WithDom (QqbarHdrSlotsAt p cap) d)
      (P' := WithDom (emp ⋆ QqbarHdrSlotsAt p cap) d)
      (fun _ ⟨h1, h2⟩ => ⟨by framecalc using h1, h2⟩) hm

theorem rc_optIvSlots_to_nilTail {st : PoolState} {p : BitVec 64} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (OptQqbarIsoIntervalSlotsAt p cap ⋆ R) m) :
    (OptQqbarIsoIntervalTailAt st p [] cap ⋆ R) m := by
  unfold OptQqbarIsoIntervalSlotsAt at hm; unfold OptQqbarIsoIntervalTailAt
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    simp only [List.length_nil, QqbarIsoIntervalArrayAt, Nat.mul_zero, Nat.sub_zero,
      BitVec.add_zero]
    framecalc using hm

theorem rc_optIvTail_to_slots {st : PoolState} {p : BitVec 64}
    {ivals : List (Rat × Rat)} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : ivals.length ≤ cap)
    (hm : (OptQqbarIsoIntervalTailAt st p ivals cap ⋆ R) m) :
    (OptQqbarIsoIntervalSlotsAt p cap ⋆ R) m := by
  unfold OptQqbarIsoIntervalTailAt at hm; unfold OptQqbarIsoIntervalSlotsAt
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    have h1 := sep_mono (P := QqbarIsoIntervalArrayAt st p ivals)
      (P' := QqbarIsoIntervalSlotsAt p ivals.length)
      (fun _ h => qqbarIsoIntervalArrayAt_to_slots h)
      (by framecalc using hm : (QqbarIsoIntervalArrayAt st p ivals ⋆ _) m)
    have hApp :=
      (qqbarIsoIntervalSlotsAt_append p ivals.length (cap - ivals.length) (R := R) (m := m)).mp
      (by framecalc using h1)
    rw [show ivals.length + (cap - ivals.length) = cap by omega] at hApp
    exact hApp

theorem rc_region64_to_bigRatSlots4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 64 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ R) m := by
  have h1 := region_to_bigRatSlotsAtR 4 p (by decide)
    (by framecalc using hm : (region p (16 * 4) ⋆ R) m)
  simp only [BigRatSlotsAt] at h1
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2, a3] at h1; framecalc using h1

theorem rc_bigRatSlots4_to_region64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ R) m) : (region p 64 ⋆ R) m := by
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : (BigRatSlotsAt p 4 ⋆ R) m := by
    simp only [BigRatSlotsAt]; rw [a2, a3]; framecalc using hm
  exact bigRatSlotsAt_to_regionR 4 p (by decide) h1

theorem rc_copy_bigRat_slot {st : PoolState} {dst src : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot dst ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧ storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  obtain ⟨w0, w1, h1⟩ := bigRatSlot_unpack (by framecalc using hm : (BigRat.Slot dst ⋆ _) m)
  obtain ⟨hn, hd, hdn, hdd, h2⟩ :=
    bigRatAtRat_unpack (by framecalc using h1 : (BigRat.AtRat st src q ⋆ _) m)
  have hldN : loadVal m i64 src = some hn := loadVal_cell64 (by framecalc using h2)
  obtain ⟨hs1, m1⟩ := store_cell64 hn (by framecalc using h2 : (cell64 dst w0 ⋆ _) m)
  have hldD : loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd :=
    loadVal_cell64 (by framecalc using m1)
  obtain ⟨hs2, m2⟩ := store_cell64 hd
    (by framecalc using m1 : (cell64 (dst + 8#64) w1 ⋆ _) (storeMem m i64 dst hn))
  have hp1 := bigRatAtRat_pack hdn hdd (by framecalc using m2 :
    (cell64 dst hn ⋆ cell64 (dst + 8#64) hd ⋆ _)
      (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  have hp2 := bigRatAtRat_pack hdn hdd (by framecalc using hp1 :
    (cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ _)
      (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  exact ⟨hn, hd, hldN, hs1, hldD, hs2, by framecalc using hp2⟩

theorem rc_bigRat_ne_of_sep {st : PoolState} {p q : BitVec 64} {qp qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p qp ⋆ BigRat.AtRat st q qq ⋆ R) m) :
    p ≠ q := by
  intro heq; subst heq
  obtain ⟨hn1, _, _, _, h1⟩ :=
    bigRatAtRat_unpack (by framecalc using hm : (BigRat.AtRat st p qp ⋆ _) m)
  obtain ⟨hn2, _, _, _, h2⟩ :=
    bigRatAtRat_unpack (by framecalc using h1 : (BigRat.AtRat st p qq ⋆ _) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p hn1 ⋆ cell64 p hn2 ⋆ _) m) rfl

theorem rc_bigRat_slot_at_ne {st : PoolState} {p q : BitVec 64} {qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ BigRat.AtRat st q qq ⋆ R) m) :
    p ≠ q := by
  intro heq; subst heq
  obtain ⟨w0, _, h1⟩ := bigRatSlot_unpack (by framecalc using hm : (BigRat.Slot p ⋆ _) m)
  obtain ⟨hn, _, _, _, h2⟩ :=
    bigRatAtRat_unpack (by framecalc using h1 : (BigRat.AtRat st p qq ⋆ _) m)
  exact cell64_sep_ne (by framecalc using h2 : (cell64 p w0 ⋆ cell64 p hn ⋆ _) m) rfl

theorem rc_br_bin_disj_call {rs : List Ty} {Γ : Env} {nm : Sym}
    {op : Rat → Rat → Rat}
    (hOp : Γ.Has (as := [i64, i64, i64, i64]) (bs := [i64]) nm (fun (pool, out, a, b, ()) m Q _ =>
      ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
        st.Wf ∧ (BiPool.At pool st ⋆ RootsBigRatBinPre st out a b qa qb ⋆ R) m ∧
        ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
          (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
          (rc = 1#64 → (BiPool.At pool st' ⋆ RootsBigRatBinPost st' out a b qa qb (op qa qb) ⋆
            R) m' → Q (1#64, ()) m') ∧
          (rc = 0#64 → (BiPool.At pool st' ⋆ RootsBigRatBinFail st' out a b qa qb ⋆
            R) m' → Q (0#64, ()) m')))
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr outPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' outPtr (op qa qb) ⋆ BigRat.AtRat st' aPtr qa ⋆
        BigRat.AtRat st' bPtr qb ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot outPtr ⋆ BigRat.AtRat st' aPtr qa ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) nm
      (Arg.var poolPtr, Arg.var outPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have h1 : outPtr ≠ aPtr :=
    rc_bigRat_slot_at_ne (by
    framecalc using hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ _) m)
  have h2 : outPtr ≠ bPtr :=
    rc_bigRat_slot_at_ne (by
    framecalc using hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  have h3 : aPtr ≠ bPtr :=
    rc_bigRat_ne_of_sep (by
    framecalc using hm : (BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  obtain ⟨hc1, hc2, hc3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, by
    unfold RootsBigRatBinPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hu,
    fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

theorem rc_const_realRootCert {P : FmpqPoly} (hNorm : qPolyIsNormal P) (hLen : P.length = 1) :
    RealRootCert P [] [] := by
  have hNoRoot : ∀ z : CComplex, evalQPolyC P z ≠ (0, 0) := by
    cases hP : P with
    | nil => rw [hP] at hLen; simp at hLen
    | cons c0 tl =>
      cases tl with
      | nil =>
        have hne : c0 ≠ 0 := by
          have h1 := qPolyIsNormal_last_ne_zero hNorm (by rw [hP]; simp)
          simpa [hP] using h1
        intro z h0; unfold evalQPolyC at h0
        have hfst := congrArg Prod.fst h0
        change CReal.ofRat c0 + (z.1 * 0 - z.2 * 0) = 0 at hfst
        exact hne (CReal.ofRat_inj.mp (by grind : CReal.ofRat c0 = CReal.ofRat 0))
      | cons _ _ => rw [hP] at hLen; simp at hLen
  have h1NoRoot : ∀ z : CComplex, evalZPolyC [1] z ≠ (0, 0) := fun z h0 => by
    unfold evalZPolyC at h0
    have hfst := congrArg Prod.fst h0
    change CReal.ofRat (1 : Rat) + (z.1 * 0 - z.2 * 0) = 0 at hfst
    have : (1 : Rat) = 0 := CReal.ofRat_inj.mp (by grind : CReal.ofRat (1 : Rat) = CReal.ofRat 0)
    exact absurd this (by decide)
  refine ⟨[1], by simp, rfl, by simp; omega, fun z hz => absurd hz (h1NoRoot z),
    fun z => ⟨fun h => absurd h (h1NoRoot z), fun h => absurd h (hNoRoot z)⟩, rfl, Nat.zero_le _,
    fun _ hr => absurd hr (by simp), fun _ _ hi => absurd hi (by simp),
    fun _ _ hi => absurd hi (by simp), fun r hr => absurd hr (hNoRoot (r, 0))⟩

theorem rc_dfs_to_realRootCert {P : FmpqPoly} {Psf : FmpzPoly}
    {ivals : List (Rat × Rat)} {rs : List CReal} {roots : List (FmpzPoly × CComplex)}
    (hPsfNe : Psf ≠ []) (hPsfNorm : zPolyIsNormal Psf) (hPsfLeP : Psf.length ≤ P.length)
    (hSimp : ZPolySimpleRoots Psf)
    (hEquiv : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hivLen : ivals.length = rs.length) (hrLen : roots.length = rs.length)
    (hMap : roots.map Prod.snd = rs.map (fun r => (r, 0)))
    (hleDeg : rs.length ≤ Psf.length - 1)
    (hEach : ∀ (i : Nat) (hi : i < rs.length),
      let iv := ivals[i]'(by omega)
      let r := rs[i]'hi
      iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r))
    (hAsc : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1)
    (hComp : ∀ r : CReal, evalZPolyC Psf (r, 0) = (0, 0) →
      ∃ (i : Nat) (hi : i < rs.length), rs[i]'hi = r) :
    RealRootCert P ivals roots := by
  have hSndAt : ∀ (i : Nat) (hi : i < roots.length),
      (roots[i]'hi).2 = (rs[i]'(by omega), 0) := fun i hi => by
    have h1 : (roots.map Prod.snd)[i]'(by simp [hi]) = (rs.map (fun r => (r, 0)))[i]'(by
      simp; omega) := by
      simp only [hMap]
    simpa only [List.getElem_map] using h1
  refine ⟨Psf, hPsfNe, hPsfNorm, hPsfLeP, hSimp, hEquiv, by omega, by omega, ?_, hAsc, ?_, ?_⟩
  · intro i hr hi
    have hE := hEach i (by omega)
    rw [hSndAt i hr]
    exact ⟨hE.1, hE.2.1, (hEquiv _).mp hE.2.2.2.2.1, rfl, hE.2.2.1, hE.2.2.2.1,
      fun r2 h1 h2 hr2 => hE.2.2.2.2.2 r2 h1 h2 ((hEquiv _).mpr hr2)⟩
  · intro i j hi hj hne heq
    rw [hSndAt i hi, hSndAt j hj] at heq
    have hrEq : rs[i]'(by omega) = rs[j]'(by omega) := congrArg Prod.fst heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := (hEach i (by omega)).2.2.2.1
      have h2 := (hEach j (by omega)).2.2.1
      have h3 : CReal.ofRat (ivals[i]'(by omega)).2 < CReal.ofRat (ivals[j]'(by omega)).1 :=
        (CReal.ofRat_lt_iff _ _).mpr (hAsc i j (by omega) (by omega) hlt)
      rw [hrEq] at h1; grind
    · have h1 := (hEach j (by omega)).2.2.2.1
      have h2 := (hEach i (by omega)).2.2.1
      have h3 : CReal.ofRat (ivals[j]'(by omega)).2 < CReal.ofRat (ivals[i]'(by omega)).1 :=
        (CReal.ofRat_lt_iff _ _).mpr (hAsc j i (by omega) (by omega) hgt)
      rw [← hrEq] at h1; grind
  · intro r hr
    obtain ⟨i, hi, heq⟩ := hComp r ((hEquiv _).mpr hr)
    exact ⟨i, by omega, by rw [hSndAt i (by omega), heq]⟩

theorem rc_bigIntListDenotes_take_set {st : PoolState} {ws : List (BitVec 64)}
    {cs : FmpzPoly} {i : Nat} {h : BitVec 64}
    (hi : i < cs.length) (hw : i < ws.length)
    (hprev : BigIntListDenotes st (ws.take i) (cs.take i))
    (hcur : BigInt.Denotes st h (cs[i]'hi)) :
    BigIntListDenotes st ((ws.set i h).take (i + 1)) (cs.take (i + 1)) := by
  have h1 : (ws.set i h).take (i + 1) = ws.take i ++ [h] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_set_self]
    have htakeEq : (ws.set i h).take i = ws.take i := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2; simp only [List.getElem_take, List.getElem_set]
      have hne : i ≠ k := by simp at hk1; omega
      simp [hne]
    rw [htakeEq]
  have h2 : cs.take (i + 1) = cs.take i ++ [cs[i]'hi] := List.take_succ_eq_append_getElem hi
  rw [h1, h2]
  exact BigIntListDenotes.append hprev ⟨hcur, trivial⟩

theorem rc_withDom_sep_pack {P Q : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom P d1 ⋆ WithDom Q d2 ⋆ R) m) :
    (WithDom (P ⋆ Q) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h0 : ((WithDom P d1 ⋆ WithDom Q d2) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h12, hR⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, huab, hdab, ⟨hP, hda⟩, ⟨hQ, hdb⟩⟩ := sep_iff.mp h12
  refine sep_iff.mpr ⟨m1, m2, hu, hd, ⟨sep_iff.mpr ⟨ma, mb, huab, hdab, hP, hQ⟩, fun k => ?_⟩, hR⟩
  rw [← huab, union_eq, mem_union_iff, hda k, hdb k]

theorem rc_withDom_iff {P : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hiff : ∀ k, d1 k ↔ d2 k)
    (hm : (WithDom P d1 ⋆ R) m) : (WithDom P d2 ⋆ R) m :=
  sep_mono (P := WithDom P d1) (P' := WithDom P d2)
    (fun _ ⟨hP, hd⟩ => ⟨hP, fun k => (hd k).trans (hiff k)⟩) hm

theorem rc_qqbarHdrSlotsAt_split_one {p : BitVec 64} {n : Nat} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hn : 1 ≤ n)
    (hm : (WithDom (QqbarHdrSlotsAt p n) d ⋆ R) m) :
    ∃ dH dTail : BitVec 64 → Prop, (∀ k, d k ↔ dH k ∨ dTail k) ∧
      (WithDom (QqbarHdrSlot p) dH ⋆
       WithDom (QqbarHdrSlotsAt (p + 104#64) (n - 1)) dTail ⋆ R) m := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hS, hdom⟩, hR⟩ := sep_iff.mp hm
  rw [show n = (n - 1) + 1 by omega] at hS
  obtain ⟨mH, mT, huHT, hdHT, hH, hT⟩ := sep_iff.mp hS
  refine ⟨fun k => k ∈ mH, fun k => k ∈ mT, fun k => ?_, ?_⟩
  · rw [← hdom k, ← huHT, union_eq, mem_union_iff]
  · have h1 : (WithDom (QqbarHdrSlot p) (fun k => k ∈ mH) ⋆
        WithDom (QqbarHdrSlotsAt (p + 104#64) (n - 1)) (fun k => k ∈ mT)) m1 :=
      sep_iff.mpr ⟨mH, mT, huHT, hdHT, ⟨hH, fun _ => Iff.rfl⟩, ⟨hT, fun _ => Iff.rfl⟩⟩
    have h2 := sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩
    framecalc using h2

theorem rc_qqbarEmptySlot_to_buf {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) :
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hE, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := by
    have ha : array64 p [cPtr, 0#64, 0#64] mP := by unfold array64; framecalc using hcP
    simpa using array64_to_region (by simp) ha
  have hBuf : WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) mP :=
    ⟨⟨cPtr, by simp only [array64]; framecalc using hcP⟩, region_to_memDom (by decide) hPr⟩
  have h1 : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, hBuf, hAcb⟩
  have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
  framecalc using h2

theorem rc_qqbarEmptySlot_split {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarEmptySlot p) d ⋆ R) m) :
    (∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k) ∧
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hE, hdom⟩, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := by
    have ha : array64 p [cPtr, 0#64, 0#64] mP := by unfold array64; framecalc using hcP
    simpa using array64_to_region (by simp) ha
  have hAr : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hAcb
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k := fun k => by
    rw [← hdom k, ← huPA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hPr k, region_to_memDom (by decide) hAr k]
  have hBuf : FmpzPolyBufAt p 0 [] mP :=
    ⟨cPtr, Nat.zero_le _, by decide, by unfold array64; framecalc using hcP⟩
  have hW : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, ⟨hBuf, region_to_memDom (by decide) hPr⟩, hAcb⟩
  have hAll : ((WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩
  exact ⟨hdEq, by framecalc using hAll⟩

theorem rc_qqbarEmptySlot_to_slot {p : BitVec 64} {dP : BitVec 64 → Prop}
    {n : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64) ⋆ R) m) :
    (WithDom (QqbarSlot p) (fun k => dP k ∨ inRange (p + 24#64) 80 k) ⋆ R) m := by
  have h0 : ((WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64)) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mP, mA, huPA, hdPA, ⟨hBuf, hdP⟩, hAcb⟩ := sep_iff.mp h1
  have hAr : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hAcb
  have hSlot : QqbarSlot p m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, ⟨ws.length, n, ws, rfl, hBuf⟩, hAcb⟩
  have hDom : MemDom (fun k => dP k ∨ inRange (p + 24#64) 80 k) m1 := fun k => by
    rw [← huPA, union_eq, mem_union_iff, hdP k, region_to_memDom (by decide) hAr k]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hSlot, hDom⟩, hR⟩

theorem rc_fmpzPolyBufAt_unpack {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) d ⋆ R) m) :
    ∃ cPtr : BitVec 64, n ≤ ws.length ∧ ws.length < 2 ^ 58 ∧
      (∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨⟨cPtr, hle, hlt, hsep⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h0 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := by
    framecalc using hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h0
  have hHr : region p 24 mH := by
    have ha : array64 p [cPtr, BitVec.ofNat 64 n, BitVec.ofNat 64 ws.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAr : region cPtr (8 * ws.length) mA := array64_to_region (by omega) hA
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHr k, region_to_memDom (by omega) hAr k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩
  exact ⟨cPtr, hle, hlt, hdEq, by framecalc using hflat⟩

theorem rc_pack_qqbarIsoAt_withDom {st : PoolState} {p cPtr : BitVec 64}
    {P : FmpzPoly} {ws : List (BitVec 64)} {enc : AcbVal} {z0 : CComplex}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hNorm : zPolyIsNormal P) (hPne : P ≠ []) (hle : P.length ≤ ws.length)
    (hlt : ws.length < 2 ^ 58) (hden : BigIntListDenotes st (ws.take P.length) P)
    (hRoot : evalZPolyC P z0 = (0, 0)) (hCont : enc.contains z0)
    (hUni : ∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hdP : ∀ k, dP k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws ⋆
      AcbAt st (p + 24#64) enc ⋆ R) m) :
    (WithDom (QqbarIsoAt st p P z0) (fun k => dP k ∨ inRange (p + 24#64) 80 k) ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆
      AcbAt st (p + 24#64) enc) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mP, mA, huPA, hdPA, hPsep, hAcb⟩ := sep_iff.mp h1
  have htl : (ws.take P.length).length = P.length := by simp [hle]
  have hsum : (ws.take P.length).length + (ws.drop P.length).length = ws.length := by
    rw [← List.length_append, List.take_append_drop]
  have hPsep' : (cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ((ws.take P.length).length + (ws.drop P.length).length)) ⋆
      array64 cPtr (ws.take P.length ++ ws.drop P.length)) mP := by
    rw [hsum, List.take_append_drop]; exact hPsep
  have hDomP : MemDom dP mP := by
    have h0' : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 P.length) ⋆
        cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) mP := by
          framecalc using hPsep
    obtain ⟨mH, mAr, huH, _, hH, hAr⟩ := sep_iff.mp h0'
    have hHr : region p 24 mH := by
      have ha : array64 p [cPtr, BitVec.ofNat 64 P.length, BitVec.ofNat 64 ws.length] mH := by
        unfold array64; framecalc using hH
      simpa using array64_to_region (by simp) ha
    have hArr : region cPtr (8 * ws.length) mAr := array64_to_region (by omega) hAr
    intro k; rw [hdP k, ← huH, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHr k, region_to_memDom (by omega) hArr k]
  have hDomA : MemDom (inRange (p + 24#64) 80) mA :=
    region_to_memDom (by decide) (q_acbSlot_to_region80 (q_acbAt_to_slot hAcb))
  have hIso : QqbarIsoAt st p P z0 m1 :=
    ⟨enc, hPne, hRoot, hCont, hUni,
      sep_iff.mpr ⟨mP, mA, huPA, hdPA,
        ⟨hNorm, cPtr, ws.take P.length, ws.drop P.length, htl, by omega, hden, hPsep'⟩, hAcb⟩⟩
  have hDom : MemDom (fun k => dP k ∨ inRange (p + 24#64) 80 k) m1 := fun k => by
    rw [← huPA, union_eq, mem_union_iff, hDomP k, hDomA k]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hIso, hDom⟩, hR⟩

theorem rc_region_to_array64_sep (n : Nat) (p : BitVec 64) (hlt : n < 2 ^ 58)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (8 * n) ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨ws, hlen, harr⟩ := region_to_array64 (k := n) (by omega) h1
  exact ⟨ws, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, harr, h2⟩⟩

theorem rc_array64_to_region_sep {p : BitVec 64} {ws : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : ws.length < 2 ^ 58)
    (hm : (array64 p ws ⋆ R) m) : (region p (8 * ws.length) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, array64_to_region (by omega) h1, h2⟩

theorem rc_mkNorm_val {zn zd : Int} (hzd : zd ≠ 0) :
    (BigRat.mkNorm zn zd hzd).toRat = (zn : Rat) / (zd : Rat) := by
  have h1 := BigRat.toRat_mkNorm zn zd hzd
  rw [h1, Rat.divInt_eq_div]

theorem rc_withDom_sep_split {P Q R : Mem 64 → Prop} {d : BitVec 64 → Prop} {m : Mem 64}
    (hm : (WithDom (P ⋆ Q) d ⋆ R) m) :
    ∃ dP dQ : BitVec 64 → Prop,
      (WithDom P dP ⋆ WithDom Q dQ ⋆ R) m ∧ ∀ k, d k ↔ dP k ∨ dQ k := by
  obtain ⟨m1, m2, hu12, hd12, ⟨hPQ, hdom⟩, hR⟩ := sep_iff.mp hm
  obtain ⟨mP, mQ, huPQ, hdPQ, hP, hQ⟩ := sep_iff.mp hPQ
  refine ⟨fun k => k ∈ mP, fun k => k ∈ mQ, ?_, fun k => ?_⟩
  · have h1 : (WithDom P (fun k => k ∈ mP) ⋆ WithDom Q (fun k => k ∈ mQ)) m1 :=
      sep_iff.mpr ⟨mP, mQ, huPQ, hdPQ, ⟨hP, fun _ => Iff.rfl⟩, ⟨hQ, fun _ => Iff.rfl⟩⟩
    have h2 := sep_iff.mpr ⟨m1, m2, hu12, hd12, h1, hR⟩
    framecalc using h2
  · rw [← hdom k, ← huPQ, union_eq, mem_union_iff]

theorem rc_append_iso_withDom {st : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {r : FmpzPoly × CComplex}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoArrayAt st p rs) d1 ⋆
      WithDom (QqbarIsoAt st (p + BitVec.ofNat 64 (104 * rs.length)) r.1 r.2) d2 ⋆ R) m) :
    (WithDom (QqbarIsoArrayAt st p (rs ++ [r])) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have hP1 := rc_withDom_sep_pack hm
  exact sep_mono (fun m0 ⟨h1, h2⟩ => ⟨by
    have hAp := (qqbarIsoArrayAt_append_one rs p r (R := emp) (m := m0)).mp (by framecalc using h1)
    framecalc using hAp, h2⟩) hP1

theorem rc_region_to_fmpzPolyHdrSlotsAt_withDom (n : Nat) (p : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 24 * n ≤ 2 ^ 64)
    (hm : (region p (24 * n) ⋆ R) m) :
    (WithDom (FmpzPolyHdrSlotsAt p n) (inRange p (24 * n)) ⋆ R) m := by
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  have hSl := region_to_fmpzPolyHdrSlotsAt n p hfit (R := emp) (m := mA) (by framecalc using hA)
  have hSl' : FmpzPolyHdrSlotsAt p n mA := by framecalc using hSl
  exact sep_iff.mpr ⟨mA, mB, hu, hd, ⟨hSl', region_to_memDom hfit hA⟩, hB⟩


/-! ## Factored Phase Helpers for `qqbar_roots_fmpq_poly_real_cert` -/

@[expose] def RcRealCertPost
    (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr : BitVec 64)
    (scrCap cap : Nat) (st : PoolState) (ar : ArenaState) (P : FmpqPoly)
    (dRoots : BitVec 64 → Prop) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (cnt : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dRoots' : BitVec 64 → Prop)
    (m' : Mem 64),
    st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
    ar.Conserves ar' (optDom rootsPtr dRoots) (optDom rootsPtr dRoots') →
    (cnt ≠ qqbarErrCount →
      ∀ (roots : List (FmpzPoly × CComplex)) (ivals : List (Rat × Rat)),
        P ≠ [] →
        roots.length = cnt.toNat → ivals.length = cnt.toNat → cnt.toNat ≤ cap →
        RealRootCert P ivals roots →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
         OptQqbarIsoTailAt st' rootsPtr roots cap dRoots' ⋆
         OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
         FmpqPolyAt st' pPtr P ⋆ R) m' → Q (cnt, ()) m') ∧
    (cnt = qqbarErrCount →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
       OptQqbarAnySlotsAt rootsPtr cap dRoots' ⋆
       OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
       FmpqPolyAt st' pPtr P ⋆ R) m' → Q (qqbarErrCount, ()) m')

@[expose] def rcRootsElemInitExpr {rs : List Ty}
    (ctxPtr arenaPtr rootsPtr pbuf ebuf iL k plenBv : BitVec 64)
    (JBackK : Cont [i64, i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64, i64]]) (fun _Js_2 => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var k, Arg.imm 1,
      ()) } fun p_16 =>
    Expr.jump JBackK (Arg.var p.fst, Arg.var p.snd.fst, Arg.var p_16.fst,
    ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 104,
      ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_16.fst,
      ()) } fun p_17 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_poly_fit_length" (Arg.var arenaPtr,
    Arg.var p_17.fst, Arg.var plenBv, ()) fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_18.fst, Arg.imm 0, ()) } fun p_19 =>
    Expr.jnz (Arg.var p_19.fst) (Expr.jump Js.fst (Arg.var iL, Arg.imm 0, ()))
    (Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_20.fst, Arg.var plenBv, ()) } fun p_21 =>
    Expr.jnz (Arg.var p_21.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 104,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_22.fst,
      ()) } fun p_23 => Expr.load i64 (Arg.var p_23.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_20.fst, Arg.imm 8,
      ()) } fun p_24 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_24.fst,
      ()) } fun p_25 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_20.fst, Arg.imm 8,
      ()) } fun p_26 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pbuf, Arg.var p_26.fst,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_25.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_20.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js_2.fst (Arg.var p.fst, ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 104,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var plenBv) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 104,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 24,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 80,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ebuf, Arg.var p_22.fst,
      ()) } fun p_23 =>
    Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var p.fst, Arg.var p_23.fst,
    ()) fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var k, Arg.imm 104,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_simplify_poly" (Arg.var ctxPtr,
    Arg.var p.fst, ()) fun p =>
    Expr.jump Js.fst (Arg.var p_20.fst, Arg.var p.fst, ())))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ()))

set_option maxHeartbeats 600000 in
private theorem rc_roots_elem_init_wp {rs : List Ty} {Γ : Env}
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pbuf ebuf
      found iL k : BitVec 64}
    {scrCap cap plen deg : Nat} {st stL : PoolState} {ar arL : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {ivals : List (Rat × Rat)} {encs : List AcbVal} {rs0 : List CReal}
    {rPre : List (FmpzPoly × CComplex)}
    {dRoots dRootsL dArrL dSlot dTail2 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mIn : Mem 64} {Q : Post rs} {X : XPost}
    {JBackK : Cont [i64, i64, i64]}
    (_hcapLt : cap < 2 ^ 54) (hdegCap : P.length - 1 ≤ cap)
    (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ [])
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hwsL : wsPb.length = plen) (hivL : ivals.length = found.toNat)
    (henL : encs.length = found.toNat) (hrsL : rs0.length = found.toNat)
    (hfLeDeg : found.toNat ≤ deg) (hkNat : k.toNat < found.toNat)
    (hk104 : k * 104 = BitVec.ofNat 64 (104 * k.toNat))
    (hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat))
    (hrpL : rPre.length = k.toNat)
    (hrpM : rPre.map Prod.snd = (rs0.take k.toNat).map (fun r => (r, 0)))
    (hEach : ∀ (i : Nat) (hi : i < found.toNat),
      let iv := ivals[i]'(by omega)
      let r := rs0[i]'(by omega)
      let enc := encs[i]'(by omega)
      iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r) ∧
      enc.contains (r, 0) ∧
        (∀ w : CComplex, enc.contains w → evalZPolyC Psf w = (0, 0) → w = (r, 0)))
    (hdenPbL : BigIntListDenotes stL wsPb Psf)
    (hwfL : stL.Wf) (hExt0L : st.Extends stL) (harL : arL.Wf) (hExtAr0L : ar.Extends arL)
    (hCons0L : ar.Conserves arL dRoots dRootsL)
    (hdRL : ∀ k0, dRootsL k0 ↔ dArrL k0 ∨ dSlot k0 ∨ dTail2 k0)
    (hdSlotEq : ∀ k0, dSlot k0 ↔
      inRange (rootsPtr + BitVec.ofNat 64 (104 * k.toNat)) 24 k0 ∨
      inRange (rootsPtr + BitVec.ofNat 64 (104 * k.toNat) + 24#64) 80 k0)
    (hmBuf : (WithDom (FmpzPolyBufAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat)) 0 [])
        (inRange (rootsPtr + BitVec.ofNat 64 (104 * k.toNat)) 24) ⋆
      AcbSlot (rootsPtr + BitVec.ofNat 64 (104 * k.toNat) + 24#64) ⋆
      WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat) + 104#64)
        (cap - k.toNat - 1)) dTail2 ⋆
      WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL
        (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
        (scrCap - (8 * plen + 80 * found.toNat)) ⋆
      array64 pbuf wsPb ⋆ AcbArrayAt stL ebuf encs ⋆
      OptQqbarIsoIntervalTailAt stL ivalsPtr ivals cap ⋆
      FmpqPolyAt stL pPtr P ⋆ R) mIn)
    (hBackK : ∀ i' ok' k' mK, found.toNat - k'.toNat < found.toNat - k.toNat →
      (∃ (stK : PoolState) (arK : ArenaState) (dRootsK : BitVec 64 → Prop),
        (ok' = 0#64 ∨ ok' = 1#64) ∧ k'.toNat ≤ found.toNat ∧
        stK.Wf ∧ st.Extends stK ∧ arK.Wf ∧ ar.Extends arK ∧
        ar.Conserves arK dRoots dRootsK ∧
        (ok' = 1#64 → ∃ (rPre' : List (FmpzPoly × CComplex)),
          rPre'.length = k'.toNat ∧
          rPre'.map Prod.snd = (rs0.take k'.toNat).map (fun r => (r, 0)) ∧
          BigIntListDenotes stK wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           array64 pbuf wsPb ⋆ AcbArrayAt stK ebuf encs ⋆
           WithDom (QqbarIsoArrayAt stK rootsPtr rPre' ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k'.toNat))
               (cap - k'.toNat)) dRootsK ⋆
           OptQqbarIsoIntervalTailAt stK ivalsPtr ivals cap ⋆
           FmpqPolyAt stK pPtr P ⋆ R) mK) ∧
        (ok' = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stK arK
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsK ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stK pPtr P ⋆ R) mK)) → JBackK (i', ok', k', ()) mK) :
    wp Γ Q X (rcRootsElemInitExpr ctxPtr arenaPtr rootsPtr pbuf ebuf iL k
      (BitVec.ofNat 64 plen) JBackK) mIn := by
  let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * k.toNat)
  let dTailL : BitVec 64 → Prop := fun k0 => dSlot k0 ∨ dTail2 k0
  have hdTL : ∀ k0, dTailL k0 ↔ dSlot k0 ∨ dTail2 k0 := fun _ => Iff.rfl
  unfold rcRootsElemInitExpr
  refine wp_join_vars2 (fun _ okN mN =>
    ∃ (stN : PoolState) (arN : ArenaState) (dRootsN : BitVec 64 → Prop),
      (okN = 0#64 ∨ okN = 1#64) ∧ stN.Wf ∧ st.Extends stN ∧
      arN.Wf ∧ ar.Extends arN ∧ ar.Conserves arN dRoots dRootsN ∧
      (okN = 1#64 → ∃ Pnew : FmpzPoly,
        BigIntListDenotes stN wsPb Psf ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN arN
          (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
          (scrCap - (8 * plen + 80 * found.toNat)) ⋆
         array64 pbuf wsPb ⋆ AcbArrayAt stN ebuf encs ⋆
         WithDom (QqbarIsoArrayAt stN rootsPtr (rPre ++ [(Pnew, (rs0[k.toNat]'(by omega), 0))]) ⋆
           QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (k.toNat + 1)))
             (cap - (k.toNat + 1))) dRootsN ⋆
         OptQqbarIsoIntervalTailAt stN ivalsPtr ivals cap ⋆
         FmpqPolyAt stN pPtr P ⋆ R) mN) ∧
      (okN = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN arN
          (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
          (scrCap - (8 * plen + 80 * found.toNat)) ⋆
         array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆
         WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsN ⋆
         OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
         FmpqPolyAt stN pPtr P ⋆ R) mN)) ?_ ?_
  · rintro _ iN okN mN ⟨stN, arN, dRootsN, hokN01, hwfN, hExt0N,
      harN, hExtAr0N, hCons0N, hNOk, hNFl⟩
    have hk1 : (k + 1#64).toNat = k.toNat + 1 := q_bv64_add1_toNat (by omega)
    wp_unfold
    refine hBackK iN okN (k + 1#64) mN (by rw [hk1]; omega)
      ⟨stN, arN, dRootsN, hokN01, by rw [hk1]; omega,
       hwfN, hExt0N, harN, hExtAr0N, hCons0N, fun h1 => ?_, hNFl⟩
    obtain ⟨Pnew, hdenN, hmNOk⟩ := hNOk h1
    refine ⟨rPre ++ [(Pnew, (rs0[k.toNat]'(by omega), 0))],
      by simp [hrpL, hk1], ?_, hdenN, by rw [hk1]; exact hmNOk⟩
    rw [List.map_append, hrpM, List.map_singleton, hk1,
      List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton]
  · intro _ hJ32
    obtain ⟨h1L, h2L, h3L, huBuf⟩ := qqbarCtxPtrs_unpack
      (by
        framecalc using hmBuf : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL _ _ ⋆
        _) mIn)
    wp_unfold; rw [hk104]
    refine wp_call_spec hFitLen ?_; dsimp only [vals, Arg.val]
    refine ⟨arL, 0, [], inRange slotPtr 24, _, harL, by framecalc using huBuf,
      fun rcF arF wsF dPolyF mF _ harF hExtLF hConsLF _ => ⟨?_, ?_⟩⟩
    · rintro rfl _ hplenWs _ hmF
      have hExtAr0F := ArenaState.Extends.trans hExtAr0L hExtLF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (by framecalc using hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * found.toNat))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arF ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
           (scrCap - (8 * plen + 80 * found.toNat)) ⋆ _) mF)
      fbranch hfitZ hfitNz
      · exact absurd hfitZ (by decide)
      · obtain ⟨cSl, _, hwsFLt, hdPolyF, hmFl⟩ := rc_fmpzPolyBufAt_unpack
          (by framecalc using hctxF : (WithDom (FmpzPolyBufAt slotPtr 0 wsF) dPolyF ⋆ _) mF)
        rw [hplenBv] at hplenWs
        -- Copy loop `J34(1)`: `roots_out[k].poly.coeffs[0..plen) := pbuf[0..plen)`
        refine wp_loop_vars1 (fun i => plen - i.toNat) (fun i mCp =>
          ∃ wsC : List (BitVec 64), i.toNat ≤ plen ∧ wsC.length = wsF.length ∧
            wsC.take i.toNat = wsPb.take i.toNat ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arF
              (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
              (scrCap - (8 * plen + 80 * found.toNat)) ⋆
             cell64 slotPtr cSl ⋆ cell64 (slotPtr + 8#64) 0#64 ⋆
             cell64 (slotPtr + 16#64) (BitVec.ofNat 64 wsF.length) ⋆
             array64 cSl wsC ⋆ AcbSlot (slotPtr + 24#64) ⋆
             array64 pbuf wsPb ⋆ AcbArrayAt stL ebuf encs ⋆
             WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
             WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1)) dTail2 ⋆
             OptQqbarIsoIntervalTailAt stL ivalsPtr ivals cap ⋆
             FmpqPolyAt stL pPtr P ⋆ R) mCp) ?_ ?_
        · rintro _ i mCp hBackCp ⟨wsC, hiLe, hwsCL, htkC, hmCp⟩
          fbranch hiltC higeC
          · have hiNat : i.toNat < plen := by rw [hplenBv] at hiltC; exact hiltC
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hldCSl : loadVal mCp i64 slotPtr = some cSl :=
              loadVal_cell64 (by framecalc using hmCp)
            have hldPb : loadVal mCp i64 (pbuf + BitVec.ofNat 64 (8 * i.toNat)) =
                some (wsPb[i.toNat]'(by omega)) :=
              loadVal_array64 (by omega) (by framecalc using hmCp)
            obtain ⟨hsSt, hmSt⟩ := store_array64 (wsPb[i.toNat]'(by omega))
              (by omega : i.toNat < wsC.length)
              (by framecalc using hmCp : (array64 cSl wsC ⋆ _) mCp)
            wp_unfold; rw [hk104, hi8]
            refine ⟨cSl, hldCSl, wsPb[i.toNat]'(by omega), hldPb, hsSt, ?_⟩
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
            have htk' := q_list_take_set_eq htkC (by omega : i.toNat < wsPb.length) rfl (by omega)
            exact hBackCp (i + 1#64) _ (by rw [hi1]; omega)
              ⟨wsC.set i.toNat (wsPb[i.toNat]'(by omega)),
                by rw [hi1]; omega, by simp [hwsCL], by rw [hi1]; exact htk',
                by framecalc using hmSt⟩
          · have hiEq : i.toNat = plen := by rw [hplenBv] at higeC; omega
            rw [hiEq, List.take_of_length_le (l := wsPb) (by omega)] at htkC
            obtain ⟨hsLen, mL1⟩ := store_cell64 (BitVec.ofNat 64 plen)
              (by framecalc using hmCp : (cell64 (slotPtr + 8#64) 0#64 ⋆ _) mCp)
            wp_unfold; rw [hk104]; refine ⟨hsLen, ?_⟩
            generalize storeMem mCp i64 (slotPtr + 8#64) (BitVec.ofNat 64 plen) = memL1 at mL1 ⊢
            have hebSp :=
              (acbArrayAt_split_at (st := stL) encs ebuf k.toNat (by omega) (m := memL1)).mp
              (by framecalc using mL1)
            rw [hk80]
            refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
            refine ⟨stL, encs[k.toNat]'(by omega), _, hwfL, by
              framecalc using hebSp, fun mS1 hmS1 => ?_⟩
            have hebBack :=
              (acbArrayAt_split_at (st := stL) encs ebuf k.toNat (by omega) (m := mS1)).mpr
              (by framecalc using hmS1)
            have hEk := hEach k.toNat hkNat
            have hdenWsC : BigIntListDenotes stL (wsC.take plen) Psf := by rw [htkC]; exact hdenPbL
            have hIsoPack := rc_pack_qqbarIsoAt_withDom (p := slotPtr) (cPtr := cSl)
              (P := Psf) (ws := wsC) (enc := encs[k.toNat]'(by omega))
              (z0 := (rs0[k.toNat]'(by omega), 0)) (dP := dPolyF) (m := mS1)
              hPsfNorm hPsfNe (by omega) (by omega) (by rw [← hplenEq]; exact hdenWsC)
              hEk.2.2.2.2.1 hEk.2.2.2.2.2.2.1 hEk.2.2.2.2.2.2.2
              (by rw [hwsCL]; exact hdPolyF)
              (by rw [hwsCL, ← hplenEq]; framecalc using hebBack)
            let dSlotF : BitVec 64 → Prop := fun k0 => dPolyF k0 ∨ inRange (slotPtr + 24#64) 80 k0
            have hConsSlotF : arL.Conserves arF dSlot dSlotF := fun k0 => by
              have h1 := hConsLF k0; have h2 := hdSlotEq k0; dsimp only [dSlotF]; grind
            have hCons0F : ar.Conserves arF dRoots (fun k0 => (dArrL k0 ∨ dTail2 k0) ∨ dSlotF k0) :=
              rc_conserves_sub_step hExtAr0L hExtLF harF
                (rc_conserves_rhs_iff hCons0L fun k0 => by
                  have h1 := hdRL k0; have h2 := hdTL k0; grind)
                hConsSlotF
            wp_unfold; rw [hk104]
            refine wp_call_spec hSimplify ?_; dsimp only [vals, Arg.val]
            refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
              scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat),
              scrCap - (8 * plen + 80 * found.toNat), stL, arF, Psf,
              (rs0[k.toNat]'(by omega), 0), dSlotF, _, hwfL, harF,
              by framecalc using hIsoPack,
              fun rcS stS arS dSlotS mS2 _ hwfS hExtLS harS hExtFS hConsFS => ⟨?_, ?_⟩⟩
            · rintro rfl Pnew hmS2
              have hExt0S := PoolState.Extends.trans hExt0L hExtLS
              have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
              have hCons0S := rc_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
              have hmS2a := sep_mono (P' := AcbArrayAt stS ebuf encs)
                (fun _ h => AcbArrayAt.mono hExtLS h)
                (by framecalc using hmS2 : (AcbArrayAt stL ebuf encs ⋆ _) mS2)
              have hmS2b := sep_mono (P' := WithDom (QqbarIsoArrayAt stS rootsPtr rPre) dArrL)
                (fun _ ⟨h1, h2⟩ => ⟨QqbarIsoArrayAt.mono hExtLS h1, h2⟩)
                (by
                  framecalc using hmS2a : (WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
                  _) mS2)
              have hmS2c := sep_mono (P' := OptQqbarIsoIntervalTailAt stS ivalsPtr ivals cap)
                (fun _ h => OptQqbarIsoIntervalTailAt.mono hExtLS h)
                (by
                  framecalc using hmS2b : (OptQqbarIsoIntervalTailAt stL ivalsPtr ivals cap ⋆
                  _) mS2)
              have hmS2d := sep_mono (P' := FmpqPolyAt stS pPtr P)
                (fun _ h => FmpqPolyAt.mono hExtLS h)
                (by framecalc using hmS2c : (FmpqPolyAt stL pPtr P ⋆ _) mS2)
              have hAppW := rc_append_iso_withDom (rs := rPre)
                (r := (Pnew, (rs0[k.toNat]'(by omega), 0)))
                (by rw [hrpL]; framecalc using hmS2d :
                  (WithDom (QqbarIsoArrayAt stS rootsPtr rPre) dArrL ⋆
                   WithDom (QqbarIsoAt stS (rootsPtr + BitVec.ofNat 64 (104 * rPre.length))
                     Pnew (rs0[k.toNat]'(by omega), 0)) dSlotS ⋆ _) mS2)
              have hStep104 : slotPtr + 104#64 = rootsPtr + BitVec.ofNat 64 (104 * (k.toNat + 1)) :=
                by
                dsimp only [slotPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
              have hSub104 : cap - k.toNat - 1 = cap - (k.toNat + 1) := by omega
              rw [hStep104, hSub104] at hAppW
              have hAllPack := rc_withDom_sep_pack (by framecalc using hAppW :
                (WithDom (QqbarIsoArrayAt stS rootsPtr (rPre ++ [(Pnew, (rs0[k.toNat]'(by
                  omega), 0))]))
                  (fun k0 => dArrL k0 ∨ dSlotS k0) ⋆
                 WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (k.toNat + 1)))
                   (cap - (k.toNat + 1))) dTail2 ⋆ _) mS2)
              exact hJ32 i 1#64 mS2 ⟨stS, arS, fun k0 => (dArrL k0 ∨ dSlotS k0) ∨ dTail2 k0,
                Or.inr rfl, hwfS, hExt0S, harS, hExtAr0S,
                rc_conserves_rhs_iff hCons0S (fun k0 => by grind),
                fun _ => ⟨Pnew, BigIntListDenotes.mono hExtLS hdenPbL, by framecalc using hAllPack⟩,
                fun h => absurd h (by decide)⟩
            · rintro rfl hmS2
              have hExt0S := PoolState.Extends.trans hExt0L hExtLS
              have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
              have hCons0S := rc_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
              have hmS2d := sep_mono (P' := FmpqPolyAt stS pPtr P)
                (fun _ h => FmpqPolyAt.mono hExtLS h)
                (by framecalc using hmS2 : (FmpqPolyAt stL pPtr P ⋆ _) mS2)
              have hEbSl' :=
                sep_mono (P := AcbArrayAt stL ebuf encs) (P' := AcbSlotsAt ebuf found.toNat)
                (fun _ ha => henL ▸ acbArrayAt_to_slots ha)
                (by framecalc using hmS2d : (AcbArrayAt stL ebuf encs ⋆ _) mS2)
              have hIvSl := rc_optIvTail_to_slots (by omega)
                (by
                  framecalc using hEbSl' : (OptQqbarIsoIntervalTailAt stL ivalsPtr ivals cap ⋆
                  _) mS2)
              have hAny1 := rc_withDom_sep_pack (by framecalc using hIvSl :
                (WithDom (QqbarSlot slotPtr) dSlotS ⋆
                 WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1)) dTail2 ⋆ _) mS2)
              have hAny2 := rc_withDom_sep_pack (by framecalc using hAny1 :
                (WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
                 WithDom (QqbarSlot slotPtr ⋆
                   QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1))
                   (fun k0 => dSlotS k0 ∨ dTail2 k0) ⋆ _) mS2)
              have hAnyAll := sep_mono (P := WithDom _ (fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0))
                (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) (fun k0 => dArrL k0 ∨ dSlotS k0 ∨
                  dTail2 k0))
                (fun m0 ⟨h1, h2⟩ => ⟨by
                  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
                  obtain ⟨mb1, mb2, hu2, hd2, hb1, hb2⟩ := sep_iff.mp hb
                  have hTailA : QqbarAnySlotsAt slotPtr (cap - k.toNat) mb := by
                    rw [show cap - k.toNat = (cap - k.toNat - 1) + 1 by omega]
                    exact sep_iff.mpr ⟨mb1, mb2, hu2, hd2, Or.inl hb1,
                      qqbarHdrSlotsAt_to_anySlots hb2⟩
                  have hPreA : QqbarAnySlotsAt rootsPtr k.toNat ma := by
                    have := qqbarIsoArrayAt_to_anySlots ha; rwa [hrpL] at this
                  have hAp :=
                    (qqbarAnySlotsAt_append rootsPtr k.toNat (cap - k.toNat) (R := emp) (m :=
                    m0)).mp
                    (by have h := sep_iff.mpr ⟨ma, mb, hu1, hd1, hPreA, hTailA⟩; framecalc using h)
                  rw [show k.toNat + (cap - k.toNat) = cap by
                    omega] at hAp; framecalc using hAp, h2⟩) hAny2
              exact hJ32 i 0#64 mS2 ⟨stS, arS, fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0,
                Or.inl rfl, hwfS, hExt0S, harS, hExtAr0S,
                rc_conserves_rhs_iff hCons0S (fun k0 => by grind),
                fun h => absurd h (by decide), fun _ => by framecalc using hAnyAll⟩
        · intro _ hJ; wp_unfold
          exact hJ 0#64 mF ⟨wsF, Nat.zero_le _, rfl, by simp, by framecalc using hmFl⟩
    · rintro rfl _ _ hmF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (by framecalc using hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * found.toNat))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arL ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
           (scrCap - (8 * plen + 80 * found.toNat)) ⋆ _) mF)
      have hSl0 := rc_qqbarEmptySlot_to_slot (by framecalc using hctxF :
        (WithDom (FmpzPolyBufAt slotPtr 0 []) (inRange slotPtr 24) ⋆ AcbSlot (slotPtr + 24#64) ⋆
          _) mF)
      have hSl0' := rc_withDom_iff (fun k0 => (hdSlotEq k0).symm) hSl0
      have hEbSl' := sep_mono (P := AcbArrayAt stL ebuf encs) (P' := AcbSlotsAt ebuf found.toNat)
        (fun _ ha => henL ▸ acbArrayAt_to_slots ha)
        (by framecalc using hSl0' : (AcbArrayAt stL ebuf encs ⋆ _) mF)
      have hIvSl := rc_optIvTail_to_slots (by omega)
        (by framecalc using hEbSl' : (OptQqbarIsoIntervalTailAt stL ivalsPtr ivals cap ⋆ _) mF)
      have hAny1 := rc_withDom_iff (fun k0 => (hdTL k0).symm)
        (rc_withDom_sep_pack (by framecalc using hIvSl :
          (WithDom (QqbarSlot slotPtr) dSlot ⋆
           WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1)) dTail2 ⋆ _) mF))
      have hAny2 := rc_withDom_iff (fun k0 => (hdRL k0).symm)
        (rc_withDom_sep_pack (by framecalc using hAny1 :
          (WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
           WithDom (QqbarSlot slotPtr ⋆
             QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1)) dTailL ⋆ _) mF))
      have hAnyAll := sep_mono (P := WithDom _ dRootsL)
        (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsL)
        (fun m0 ⟨h1, h2⟩ => ⟨by
          obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp h1
          obtain ⟨mb1, mb2, hu2, hd2, hb1, hb2⟩ := sep_iff.mp hb
          have hTailA : QqbarAnySlotsAt slotPtr (cap - k.toNat) mb := by
            rw [show cap - k.toNat = (cap - k.toNat - 1) + 1 by omega]
            exact sep_iff.mpr ⟨mb1, mb2, hu2, hd2, Or.inl hb1, qqbarHdrSlotsAt_to_anySlots hb2⟩
          have hPreA : QqbarAnySlotsAt rootsPtr k.toNat ma := by
            have := qqbarIsoArrayAt_to_anySlots ha; rwa [hrpL] at this
          have hAp :=
            (qqbarAnySlotsAt_append rootsPtr k.toNat (cap - k.toNat) (R := emp) (m := m0)).mp
            (by have h := sep_iff.mpr ⟨ma, mb, hu1, hd1, hPreA, hTailA⟩; framecalc using h)
          rw [show k.toNat + (cap - k.toNat) = cap by omega] at hAp; framecalc using hAp, h2⟩) hAny2
      fbranch hfitZ hfitNz
      · exact hJ32 iL 0#64 mF ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
          harL, hExtAr0L, hCons0L, fun h => absurd h (by decide),
          fun _ => by framecalc using hAnyAll⟩
      · exact absurd rfl hfitNz

@[expose] def rcRootsLoopExpr (ctxPtr arbPtr arenaPtr rootsPtr pbuf ebuf found
    scrPtr scrCapBv plenBv jInit : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64]]) (fun Js => Blocks.cons (fun p_10 =>
    Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var scrPtr) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var scrCapBv) (Arg.var p.fst)
    (Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.ret (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_10.snd.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var found, ()))
    (Expr.jump Js.fst (Arg.imm 18446744073709551615, ()))))) Blocks.nil) fun Js_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_10.snd.snd.fst, Arg.var found, ()) } fun p_11 =>
    Expr.jnz (Arg.var p_11.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_10.snd.fst, Arg.imm 0, ()) } fun p_12 =>
    Expr.jnz (Arg.var p_12.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_10.snd.snd.fst,
      Arg.imm 104, ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rootsPtr, Arg.var p_13.fst,
      ()) } fun p_14 =>
    Expr.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var p_14.fst, ()) fun _p_15 =>
    rcRootsElemInitExpr ctxPtr arenaPtr rootsPtr pbuf ebuf p_10.fst p_10.snd.snd.fst plenBv
    Js.fst) (Expr.jump Js_1.fst ())) (Expr.jump Js_1.fst ())) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.var jInit, Arg.imm 1, Arg.imm 0, ())

private theorem rc_roots_loop_wp {Γ : Env}
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pbuf ebuf
      found j : BitVec 64}
    {scrCap cap plen deg : Nat} {st st7 : PoolState} {ar : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly} {wsPb : List (BitVec 64)}
    {ivals : List (Rat × Rat)} {encs : List AcbVal} {rs0 : List CReal}
    {dRoots : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR0 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hu12Le : 8 * plen + 80 * found.toNat ≤ scrCap)
    (hpbufEq : pbuf = scrPtr) (hebufEq : ebuf = scrPtr + BitVec.ofNat 64 (8 * plen))
    (hrtNe : rootsPtr ≠ 0#64) (hPne : P ≠ [])
    (hcapLt : cap < 2 ^ 54) (hdegCap : P.length - 1 ≤ cap)
    (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ []) (hSimpPsf : ZPolySimpleRoots Psf)
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hwsL : wsPb.length = plen) (hdenPb : BigIntListDenotes st7 wsPb Psf)
    (hfOk : found ≠ qqbarErrCount) (hfLeDeg : found.toNat ≤ deg)
    (hivL : ivals.length = found.toNat) (henL : encs.length = found.toNat)
    (hrsL : rs0.length = found.toNat)
    (hEach : ∀ (i : Nat) (hi : i < found.toNat),
      let iv := ivals[i]'(by omega)
      let r := rs0[i]'(by omega)
      let enc := encs[i]'(by omega)
      iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r) ∧
      enc.contains (r, 0) ∧
        (∀ w : CComplex, enc.contains w → evalZPolyC Psf w = (0, 0) → w = (r, 0)))
    (hAsc : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1)
    (hComp : ∀ r : CReal, evalZPolyC Psf (r, 0) = (0, 0) →
      ∃ (i : Nat) (hi : i < rs0.length), rs0[i]'hi = r)
    (hwf7 : st7.Wf) (hExt07 : st.Extends st7) (har : ar.Wf)
    (hmRel : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar
      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
      (scrCap - (8 * plen + 80 * found.toNat)) ⋆
      array64 pbuf wsPb ⋆ AcbArrayAt st7 ebuf encs ⋆
      WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
      OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
      FmpqPolyAt st7 pPtr P ⋆ R) mR0)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcRootsLoopExpr ctxPtr arbPtr arenaPtr rootsPtr pbuf ebuf found
      scrPtr (BitVec.ofNat 64 scrCap) (BitVec.ofNat 64 plen) j) mR0 := by
  unfold rcRootsLoopExpr
  refine wp_loop_vars3 (fun _ _ k => found.toNat - k.toNat)
    (fun _ okL k mL =>
      ∃ (stL : PoolState) (arL : ArenaState) (dRootsL : BitVec 64 → Prop),
        (okL = 0#64 ∨ okL = 1#64) ∧ k.toNat ≤ found.toNat ∧
        stL.Wf ∧ st.Extends stL ∧ arL.Wf ∧ ar.Extends arL ∧
        ar.Conserves arL dRoots dRootsL ∧
        (okL = 1#64 → ∃ (rPre : List (FmpzPoly × CComplex)),
          rPre.length = k.toNat ∧
          rPre.map Prod.snd = (rs0.take k.toNat).map (fun r => (r, 0)) ∧
          BigIntListDenotes stL wsPb Psf ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           array64 pbuf wsPb ⋆ AcbArrayAt stL ebuf encs ⋆
           WithDom (QqbarIsoArrayAt stL rootsPtr rPre ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat))
               (cap - k.toNat)) dRootsL ⋆
           OptQqbarIsoIntervalTailAt stL ivalsPtr ivals cap ⋆
           FmpqPolyAt stL pPtr P ⋆ R) mL) ∧
        (okL = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsL ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stL pPtr P ⋆ R) mL)) ?_ ?_
  · rintro _ iL okL k mL hBackK ⟨stL, arL, dRootsL, hokL01, hkLe,
      hwfL, hExt0L, harL, hExtAr0L, hCons0L, hOkL, hFlL⟩
    refine wp_join0 (fun mEx =>
      ∃ (stE : PoolState) (arE : ArenaState) (dRootsE : BitVec 64 → Prop),
        stE.Wf ∧ st.Extends stE ∧ arE.Wf ∧ ar.Extends arE ∧
        ar.Conserves arE dRoots dRootsE ∧
        (okL = 1#64 → ∃ rAll : List (FmpzPoly × CComplex),
          rAll.length = found.toNat ∧
          rAll.map Prod.snd = rs0.map (fun r => (r, 0)) ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           region scrPtr (8 * plen + 80 * found.toNat) ⋆
           WithDom (QqbarIsoArrayAt stE rootsPtr rAll ⋆
             QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * found.toNat))
               (cap - found.toNat)) dRootsE ⋆
           OptQqbarIsoIntervalTailAt stE ivalsPtr ivals cap ⋆
           FmpqPolyAt stE pPtr P ⋆ R) mEx) ∧
        (okL = 0#64 →
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           region scrPtr (8 * plen + 80 * found.toNat) ⋆
           WithDom (QqbarAnySlotsAt rootsPtr cap) dRootsE ⋆
           OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
           FmpqPolyAt stE pPtr P ⋆ R) mEx)) ?_ ?_
    · -- `J30(0)`: restore scratch (`s1, c1`), `J34(1)` returns `(ok != 0) ? found : ERR`!
      rintro _ mEx ⟨stE, arE, dRootsE, hwfE, hExt0E, harE, hExtAr0E, hCons0E, hEOk, hEFl⟩
      have hConsOpt : ar.Conserves arE (optDom rootsPtr dRoots) (optDom rootsPtr dRootsE) := by
        intro k0; have hc := hCons0E k0; unfold optDom; grind
      rcases hokL01 with rfl | rfl
      · have hmE0 := hEFl rfl
        have hArbE := qqbarCtxPtrs_to_arbCtx (by framecalc using hmE0 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE _ _ ⋆ _) mEx)
        obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
          (by framecalc using hArbE : (ArbCtxPtrs arbPtr poolPtr stE _ _ ⋆ region scrPtr _ ⋆ _) mEx)
        wp_unfold; refine ⟨hs1, hs2, ?_⟩
        generalize storeMem (storeMem mEx i64 (arbPtr + 8#64) scrPtr) i64
          (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mExR at hmR ⊢
        have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
          (ArbCtxPtrs arbPtr poolPtr stE scrPtr scrCap ⋆ _) mExR)
        refine wp_join_vars1 (fun ret mRet => ret = qqbarErrCount ∧ mExR = mRet)
          (fun _ _ _ ⟨hEq, hM⟩ => by
            subst hEq; subst hM
            exact (hQ qqbarErrCount stE arE dRootsE mExR hwfE hExt0E harE hExtAr0E hConsOpt).2 rfl
              (by unfold OptQqbarAnySlotsAt; simp only [hrtNe, ↓reduceIte]; framecalc using hctxR))
          (fun _ hJ34 => ?_)
        fbranch h0Nz h0Z
        · exact absurd rfl h0Nz
        · exact hJ34 qqbarErrCount mExR ⟨rfl, rfl⟩
      · obtain ⟨rAll, hrAllL, hrAllM, hmE1⟩ := hEOk rfl
        have hArbE := qqbarCtxPtrs_to_arbCtx (by framecalc using hmE1 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE _ _ ⋆ _) mEx)
        obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
          (by framecalc using hArbE : (ArbCtxPtrs arbPtr poolPtr stE _ _ ⋆ region scrPtr _ ⋆ _) mEx)
        wp_unfold; refine ⟨hs1, hs2, ?_⟩
        generalize storeMem (storeMem mEx i64 (arbPtr + 8#64) scrPtr) i64
          (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mExR at hmR ⊢
        have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hmR :
          (ArbCtxPtrs arbPtr poolPtr stE scrPtr scrCap ⋆ _) mExR)
        have hCert := rc_dfs_to_realRootCert hPsfNe hPsfNorm hPsfLeP hSimpPsf hEquivPsf
          (by omega) (by omega) hrAllM (by omega)
          (fun idx hidx => by
            have h := hEach idx (by omega)
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
          hAsc hComp
        refine wp_join_vars1 (fun ret mRet => ret = found ∧ mRet = mExR)
          (fun ret mRet _ ⟨hEq, hM⟩ => by
            rw [hEq, hM]
            exact (hQ found stE arE dRootsE mExR hwfE hExt0E harE hExtAr0E hConsOpt).1
              hfOk rAll ivals hPne hrAllL hivL (by omega) hCert
              (by
                unfold OptQqbarIsoTailAt; simp only [hrtNe,
                ↓reduceIte]; rw [hrAllL]; framecalc using hctxR))
          (fun _ hJ34 => ?_)
        fbranch h1Nz h1Z
        · exact hJ34 found mExR ⟨rfl, rfl⟩
        · exact absurd h1Z (by decide)
    · intro _ hJ30
      fbranch hkLt hkGe
      · fbranch hokLNz hokLZ
        · have hkNat : k.toNat < found.toNat := hkLt
          have hokL1 : okL = 1#64 := by
            rcases hokL01 with h0 | h1; exact absurd h0 hokLNz; exact h1
          obtain ⟨rPre, hrpL, hrpM, hdenPbL, hmL1⟩ := hOkL hokL1
          have hk104 : k * 104 = BitVec.ofNat 64 (104 * k.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
              show (104 : BitVec 64).toNat = 104 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hk80 : k * 80 = BitVec.ofNat 64 (80 * k.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
              show (80 : BitVec 64).toNat = 80 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          obtain ⟨dArrL, dTailL, hm1, hdRL⟩ := rc_withDom_sep_split
            (by framecalc using hmL1 :
              (WithDom (QqbarIsoArrayAt stL rootsPtr rPre ⋆
                QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat))
                  (cap - k.toNat)) dRootsL ⋆ _) mL)
          obtain ⟨dSlot, dTail2, hdTL, hm2⟩ := rc_qqbarHdrSlotsAt_split_one (by omega)
            (by framecalc using hm1 :
              (WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat))
                (cap - k.toNat)) dTailL ⋆ _) mL)
          let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * k.toNat)
          obtain ⟨mSl, mRestSl, huSl, hdSl, ⟨hHdrSl, hdomSl⟩, hRestSl⟩ := sep_iff.mp
            (by framecalc using hm2 : (WithDom (QqbarHdrSlot slotPtr) dSlot ⋆ _) mL)
          wp_unfold; rw [hk104]
          refine wp_call_spec hQqbarInit ?_; dsimp only [vals, Arg.val]
          refine ⟨_, sep_iff.mpr ⟨mSl, mRestSl, huSl, hdSl, hHdrSl, hRestSl⟩, fun mIn hmIn => ?_⟩
          have hdSlotEq : ∀ k0, dSlot k0 ↔ inRange slotPtr 24 k0 ∨
            inRange (slotPtr + 24#64) 80 k0 := by
            obtain ⟨ma, mb, hua, _, ⟨w0, w1, w2, hH⟩, hAcb⟩ := sep_iff.mp hHdrSl
            have hHr : region slotPtr 24 ma := by
              have ha : array64 slotPtr [w0, w1, w2] ma := by unfold array64; framecalc using hH
              simpa using array64_to_region (by simp) ha
            have hAr : region (slotPtr + 24#64) 80 mb := q_acbSlot_to_region80 hAcb
            intro k0; rw [← hdomSl k0, ← hua, union_eq, mem_union_iff,
              region_to_memDom (by decide) hHr k0, region_to_memDom (by decide) hAr k0]
          have hmBuf := rc_qqbarEmptySlot_to_buf hmIn
          -- Join `J32(2)`: `(i, ok)` after `if (fit_length == 0) ok = 0 else { copy + acb_set +
          -- simplify }`
          exact rc_roots_elem_init_wp hAcbSet hFitLen hSimplify hcapLt hdegCap hPsfNorm
            hPsfNe hPsfLeP hplenEq hdegEq hplenBv hwsL hivL henL hrsL hfLeDeg hkNat hk104
            hk80 hrpL hrpM hEach hdenPbL hwfL hExt0L harL hExtAr0L hCons0L
            (fun k0 => by rw [hdRL k0, hdTL k0]) hdSlotEq (by framecalc using hmBuf) hBackK
        · have hFl0 := hFlL hokLZ
          have hpbR := rc_array64_to_region_sep (by omega : wsPb.length < 2 ^ 58)
            (by framecalc using hFl0 : (array64 pbuf wsPb ⋆ _) mL)
          rw [hwsL, hpbufEq] at hpbR
          have hebR := acbSlotsAt_to_region found.toNat ebuf (by omega)
            (by framecalc using hpbR : (AcbSlotsAt ebuf found.toNat ⋆ _) mL)
          rw [hebufEq] at hebR
          have hMg := region_merge_step (a := 8 * plen) (b := 80 * found.toNat) (by omega)
            (by framecalc using hebR : (region scrPtr (8 * plen) ⋆
              region (scrPtr + BitVec.ofNat 64 (8 * plen)) (80 * found.toNat) ⋆ _) mL)
          exact hJ30 mL ⟨stL, arL, dRootsL, hwfL, hExt0L, harL, hExtAr0L, hCons0L,
            fun h1 => absurd (h1.symm.trans hokLZ) (by decide),
            fun _ => by framecalc using hMg⟩
      · have hkEq : k.toNat = found.toNat := by omega
        rcases hokL01 with rfl | rfl
        · have hFl0 := hFlL rfl
          have hpbR := rc_array64_to_region_sep (by omega : wsPb.length < 2 ^ 58)
            (by framecalc using hFl0 : (array64 pbuf wsPb ⋆ _) mL)
          rw [hwsL, hpbufEq] at hpbR
          have hebR := acbSlotsAt_to_region found.toNat ebuf (by omega)
            (by framecalc using hpbR : (AcbSlotsAt ebuf found.toNat ⋆ _) mL)
          rw [hebufEq] at hebR
          have hMg := region_merge_step (a := 8 * plen) (b := 80 * found.toNat) (by omega)
            (by framecalc using hebR : (region scrPtr (8 * plen) ⋆
              region (scrPtr + BitVec.ofNat 64 (8 * plen)) (80 * found.toNat) ⋆ _) mL)
          exact hJ30 mL ⟨stL, arL, dRootsL, hwfL, hExt0L, harL, hExtAr0L, hCons0L,
            fun h => absurd h (by decide), fun _ => by framecalc using hMg⟩
        · obtain ⟨rPre, hrpL, hrpM, _, hmL1⟩ := hOkL rfl
          rw [hkEq, List.take_of_length_le (by omega)] at hrpM
          rw [hkEq] at hmL1
          have hpbR := rc_array64_to_region_sep (by omega : wsPb.length < 2 ^ 58)
            (by framecalc using hmL1 : (array64 pbuf wsPb ⋆ _) mL)
          rw [hwsL, hpbufEq] at hpbR
          have hebSl' :=
            sep_mono (P := AcbArrayAt stL ebuf encs) (P' := AcbSlotsAt ebuf found.toNat)
            (fun _ ha => henL ▸ acbArrayAt_to_slots ha)
            (by framecalc using hpbR : (AcbArrayAt stL ebuf encs ⋆ _) mL)
          have hebR := acbSlotsAt_to_region found.toNat ebuf (by omega) hebSl'
          rw [hebufEq] at hebR
          have hMg := region_merge_step (a := 8 * plen) (b := 80 * found.toNat) (by omega)
            (by framecalc using hebR : (region scrPtr (8 * plen) ⋆
              region (scrPtr + BitVec.ofNat 64 (8 * plen)) (80 * found.toNat) ⋆ _) mL)
          exact hJ30 mL ⟨stL, arL, dRootsL, hwfL, hExt0L, harL, hExtAr0L, hCons0L,
            fun _ => ⟨rPre, by omega, hrpM, by framecalc using hMg⟩,
            fun h => absurd h (by decide)⟩
  · intro _ hJ; wp_unfold
    exact hJ j 1#64 0#64 mR0 ⟨st7, ar, dRoots, Or.inr rfl, Nat.zero_le _,
      hwf7, hExt07, har, ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dRoots,
      fun _ => ⟨[], rfl, rfl, hdenPb, by
        simp only [QqbarIsoArrayAt, Nat.mul_zero, Nat.sub_zero,
          show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
        have hEmp := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
          (P' := WithDom (emp ⋆ QqbarHdrSlotsAt rootsPtr cap) dRoots)
          (fun _ ⟨h1, h2⟩ => ⟨by framecalc using h1, h2⟩)
          (by framecalc using hmRel : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _) mR0)
        framecalc using hEmp⟩,
      fun h => absurd h (by decide)⟩

@[expose] def rcRootsAllocCopyExpr (ctxPtr arbPtr arenaPtr rootsPtr pSf tmpEnc found
    arTopBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld_1 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSf, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var ld_2, Arg.imm 8,
      ()) } fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (Arg.var arbPtr, Arg.var p.fst,
    ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var found, Arg.imm 80,
      ()) } fun p_1 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc" (Arg.var arbPtr,
    Arg.var p_1.fst, ()) fun p_2 => Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 8,
      ()) } fun p => Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arbPtr, Arg.imm 16,
      ()) } fun p => Expr.store (t := i64) (Arg.var ld_1) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.imm 18446744073709551615, ()))))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_3 => Expr.jnz (Arg.var p_3.fst) (Expr.jump Js.fst ()) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_2.fst,
      Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst) (Expr.jump Js.fst ()) (Expr.group (sig := [[i64]]) (fun Js =>
    Blocks.cons (fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_5.fst, Arg.var ld_2, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_5.fst, Arg.imm 8,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.var p_7.fst,
      ()) } fun p => Expr.load i64 (Arg.var pSf) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_5.fst, Arg.imm 8,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.load i64 (Arg.var p_9.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_5.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))) (Expr.group (sig := [[i64]]) (fun Js =>
    Blocks.cons (fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
      args := (Arg.var p_7.fst, Arg.var found, ()) } fun p_8 =>
    Expr.jnz (Arg.var p_8.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_2.fst, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_7.fst, Arg.imm 80,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpEnc, Arg.var p_9.fst,
      ()) } fun p_10 =>
    Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var p.fst, Arg.var p_10.fst,
    ()) fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.imm 1,
      ()) } fun p => Expr.jump Js.fst (Arg.var p.fst, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p_9 =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p_9.fst) (rcRootsLoopExpr ctxPtr arbPtr
    arenaPtr rootsPtr p.fst p_2.fst found ld ld_1 ld_2 p_7.fst))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())))

set_option maxHeartbeats 600000 in
private theorem rc_roots_alloc_copy_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf tmpIv tmpEnc
      found : BitVec 64}
    {scrCap cap plen deg : Nat} {st st7 : PoolState} {ar ar6 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly}
    {ivals : List (Rat × Rat)} {encs : List AcbVal} {rs0 : List CReal}
    {dRoots dDead7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m8 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hrtNz : rootsPtr ≠ 0#64) (hfPos : 0 < found.toNat) (hPne : P ≠ [])
    (hcapLt : cap < 2 ^ 54) (hdegCap : P.length - 1 ≤ cap) (hPlenLt : P.length < 2 ^ 54)
    (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ []) (hSimpPsf : ZPolySimpleRoots Psf)
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hfOk : found ≠ qqbarErrCount) (hfLeDeg : found.toNat ≤ deg)
    (hivL : ivals.length = found.toNat) (henL : encs.length = found.toNat)
    (hrsL : rs0.length = found.toNat)
    (hEach : ∀ (i : Nat) (hi : i < found.toNat),
      let iv := ivals[i]'(by omega)
      let r := rs0[i]'(by omega)
      let enc := encs[i]'(by omega)
      iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r) ∧
      enc.contains (r, 0) ∧
        (∀ w : CComplex, enc.contains w → evalZPolyC Psf w = (0, 0) → w = (r, 0)))
    (hAsc : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1)
    (hComp : ∀ r : CReal, evalZPolyC Psf (r, 0) = (0, 0) →
      ∃ (i : Nat) (hi : i < rs0.length), rs0[i]'hi = r)
    (hwf7 : st7.Wf) (hExt07 : st.Extends st7) (har : ar.Wf) (har6 : ar6.Wf)
    (hExtAr06 : ar.clearRetired.Extends ar6)
    (hCons7 : ar.clearRetired.Conserves ar6 (fun _ => False)
      (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dDead7 k0 ∨
        inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0))
    (hReleaseSimple : ∀ mX,
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
       MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
       AcbArrayAt st7 tmpEnc encs ⋆
       AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
       MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
       OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
       FmpqPolyAt st7 pPtr P ⋆ R) mX →
      storeOk mX i64 (arenaPtr + 8#64) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar scrPtr scrCap ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
       OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
       FmpqPolyAt st7 pPtr P ⋆ R)
        (storeMem mX i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
    (hm8 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
      MemDom dDead7 ⋆
      MemDom (inRange tmpIv (32 * deg)) ⋆
      AcbArrayAt st7 tmpEnc encs ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
      OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
      FmpqPolyAt st7 pPtr P ⋆ R) m8)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcRootsAllocCopyExpr ctxPtr arbPtr arenaPtr rootsPtr pSf tmpEnc found
      (BitVec.ofNat 64 ar.top)) m8 := by
  unfold rcRootsAllocCopyExpr
  have hfGt0 : 0 < found.toNat := hfPos
  have hrtNe : rootsPtr ≠ 0#64 := hrtNz
  unfold OptQqbarHdrSlotsAt at hm8; simp only [hrtNe, ↓reduceIte] at hm8
  obtain ⟨_, _, _, _, _, _, _, _, hPsfFlat8⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (by framecalc using hm8 :
      (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) m8))
  have hldPlen8 : loadVal m8 i64 (pSf + 8#64) = some (BitVec.ofNat 64 plen) :=
    loadVal_cell64 (by framecalc using hPsfFlat8)
  obtain ⟨_, _, _, hu8⟩ := qqbarCtxPtrs_unpack (by framecalc using hm8 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
     (MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
      AcbArrayAt st7 tmpEnc encs ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
      OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
      FmpqPolyAt st7 pPtr P ⋆ R)) m8)
  have hldS1 : loadVal m8 i64 (arbPtr + 8#64) = some scrPtr :=
    loadVal_cell64 (by framecalc using hu8)
  have hldC1 : loadVal m8 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (by framecalc using hu8)
  have halP8 : (((if (BitVec.ofNat 64 plen * 8).toNat = 0 then 8
      else (BitVec.ofNat 64 plen * 8).toNat) + 7) / 8) * 8 = 8 * plen := by
    have h1 : (BitVec.ofNat 64 plen * 8).toNat = 8 * plen := by
      rw [BitVec.toNat_mul, hplenBv, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]; split <;> omega
  have halF80 : (((if (found * 80).toNat = 0 then 8
      else (found * 80).toNat) + 7) / 8) * 8 = 80 * found.toNat := by
    have h1 : (found * 80).toNat = 80 * found.toNat := by
      rw [BitVec.toNat_mul, show (80 : BitVec 64).toNat = 80 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]; split <;> omega
  wp_unfold
  refine ⟨scrPtr, hldS1, BitVec.ofNat 64 scrCap, hldC1, BitVec.ofNat 64 plen, hldPlen8, ?_⟩
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hu8,
    fun pbuf m9 hpbRes => ?_⟩
  dsimp only; rw [halP8] at hpbRes
  have hPbU : ∃ u1 : Nat, u1 ≤ scrCap ∧ (pbuf ≠ 0#64 → u1 = 8 * plen ∧ pbuf = scrPtr) ∧
      (ArbCtxPtrs arbPtr poolPtr st7 (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
       region scrPtr u1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar6 ⋆ MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
       AcbArrayAt st7 tmpEnc encs ⋆
       AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
       MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
       OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
       FmpqPolyAt st7 pPtr P ⋆ R) m9 := by
    rcases hpbRes with ⟨h0, hm9⟩ | ⟨hEq, _, hle, hm9⟩
    · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      have hA :=
        acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (by unfold AcbCtxPtrs; framecalc using hm9 :
        (AcbCtxPtrs arbPtr poolPtr st7 scrPtr scrCap ⋆ _) m9)
      framecalc using hA
    · refine ⟨8 * plen, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
      have hA :=
        acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2 (by unfold AcbCtxPtrs; framecalc using hm9 :
        (AcbCtxPtrs arbPtr poolPtr st7 (scrPtr + BitVec.ofNat 64 (8 * plen)) (scrCap - 8 * plen) ⋆
          _) m9)
      rw [← hEq]; framecalc using hA
  obtain ⟨u1, hu1Le, hPbT, hm9⟩ := hPbU
  obtain ⟨h1_9, h2_9, h3_9, hAcb9⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm9 :
    (ArbCtxPtrs arbPtr poolPtr st7 (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
     (region scrPtr u1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr ar6 ⋆ MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
      AcbArrayAt st7 tmpEnc encs ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
      OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
      FmpqPolyAt st7 pPtr P ⋆ R)) m9)
  unfold AcbCtxPtrs at hAcb9
  wp_unfold
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 u1, scrCap - u1, _, h1_9, h2_9, h3_9,
    by framecalc using hAcb9, fun ebuf m10 hebRes => ?_⟩
  dsimp only; rw [halF80] at hebRes
  have hEbU : ∃ u2 : Nat, u1 + u2 ≤ scrCap ∧
      (ebuf ≠ 0#64 → u2 = 80 * found.toNat ∧ ebuf = scrPtr + BitVec.ofNat 64 u1) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
        (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
       region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
       AcbArrayAt st7 tmpEnc encs ⋆
       AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
       MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
       WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
       OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
       FmpqPolyAt st7 pPtr P ⋆ R) m10 := by
    rcases hebRes with ⟨h0, hm10⟩ | ⟨hEq, _, hle, hm10⟩
    · refine ⟨0, by omega, fun h => absurd h0 h, ?_⟩
      simp only [Nat.add_zero, region_zero]
      have hpk := qqbarCtxPtrs_pack h1_9 h2_9 h3_9 (by framecalc using hm10 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 u1) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - u1)) ⋆ BiPool.At poolPtr st7 ⋆
         FlintArenaAt arenaPtr ar6 ⋆
         region (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m10)
      framecalc using hpk
    · refine ⟨80 * found.toNat, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub :=
        arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + 80 * found.toNat ≤ scrCap)
      have hadd : scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64 (80 * found.toNat) =
          scrPtr + BitVec.ofNat 64 (u1 + 80 * found.toNat) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, show scrCap - u1 - 80 * found.toNat = scrCap - (u1 + 80 * found.toNat) by
        omega] at hm10
      have hctx := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hm10 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + 80 * found.toNat)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + 80 * found.toNat))) ⋆
         BiPool.At poolPtr st7 ⋆ FlintArenaAt arenaPtr ar6 ⋆
         region (scrPtr + BitVec.ofNat 64 (u1 + 80 * found.toNat))
           (scrCap - (u1 + 80 * found.toNat)) ⋆ _) m10)
      rw [← hEq]; framecalc using hctx
  obtain ⟨u2, hu12Le, hEbT, hm10⟩ := hEbU
  -- Join `J16(0)`: restore scratch + release arena + return ERR!
  refine wp_join0 (fun mF =>
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
      (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
     region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
     MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
     AcbArrayAt st7 tmpEnc encs ⋆
     AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
     MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
     WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
     OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
     FmpqPolyAt st7 pPtr P ⋆ R) mF) ?_ ?_
  · intro _ mF hmF
    have hM := region_merge_step (a := u1) (b := u2) (by omega)
      (by framecalc using hmF : (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ _) mF)
    have hArb := qqbarCtxPtrs_to_arbCtx (by framecalc using hM :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 _ _ ⋆ _) mF)
    obtain ⟨hs1, hs2, hmR1⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
      (by
        framecalc using hArb : (ArbCtxPtrs arbPtr poolPtr st7 _ _ ⋆ region scrPtr (u1 + u2) ⋆ _) mF)
    wp_unfold; refine ⟨hs1, hs2, ?_⟩
    generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
      (BitVec.ofNat 64 scrCap) = mR1 at hmR1 ⊢
    have hctxR1 :=
      qqbarCtxPtrs_of_arbCtx (by
      framecalc using hmR1 : (ArbCtxPtrs arbPtr poolPtr st7 scrPtr scrCap ⋆ _) mR1)
    have hOptH := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
      (P' := OptQqbarHdrSlotsAt rootsPtr cap dRoots)
      (fun _ h => by
        unfold OptQqbarHdrSlotsAt
        simp only [show rootsPtr ≠ 0#64 from hrtNz, ↓reduceIte]
        exact h)
      (by framecalc using hctxR1 : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _) mR1)
    obtain ⟨hsRel, hmRel⟩ := hReleaseSimple mR1 (by framecalc using hOptH)
    refine ⟨hsRel, ?_⟩
    generalize storeMem mR1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mRel at hmRel ⊢
    have hAny :=
      rc_optHdrSlots_to_anySlots (by
      framecalc using hmRel : (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) mRel)
    have hIvSl :=
      rc_optIvTail_to_slots (by omega) (by
      framecalc using hAny : (OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆ _) mRel)
    exact (hQ qqbarErrCount st7 ar dRoots mRel hwf7 hExt07 har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl
      (by framecalc using hIvSl)
  · intro _ hJ16
    fbranch hpb0 hpbNz
    · exact hJ16 m10 hm10
    · fbranch heb0 hebNz
      · exact hJ16 m10 hm10
      · obtain ⟨rfl, hpbufEq⟩ := hPbT hpbNz
        obtain ⟨rfl, hebufEq⟩ := hEbT hebNz
        obtain ⟨wsPb0, hwsPbL, hmPb⟩ := rc_region_to_array64_sep plen pbuf (by omega)
          (by rw [hpbufEq]; framecalc using hm10 : (region pbuf (8 * plen) ⋆ _) m10)
        have hEbSl := region_to_acbSlotsAt found.toNat ebuf (by omega)
          (by rw [hebufEq]; framecalc using hmPb : (region ebuf (80 * found.toNat) ⋆ _) m10)
        -- Copy loop `J18(1)`: `pbuf[0..plen) := p_sf->coeffs[0..plen)`
        refine wp_loop_vars1 (fun i => plen - i.toNat) (fun i mI =>
          ∃ wsPb : List (BitVec 64), i.toNat ≤ plen ∧ wsPb.length = plen ∧
            BigIntListDenotes st7 (wsPb.take i.toNat) (Psf.take i.toNat) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
              (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
              (scrCap - (8 * plen + 80 * found.toNat)) ⋆
             array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆
             MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
             AcbArrayAt st7 tmpEnc encs ⋆
             AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
             MemDom ar.retired ⋆
             WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
             WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
             OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
             FmpqPolyAt st7 pPtr P ⋆ R) mI) ?_ ?_
        · rintro _ i mI hBackI ⟨wsPb, hiLe, hwsL, hdenPb, hmI⟩
          fbranch hilt hige
          · have hiNat : i.toNat < plen := by rw [hplenBv] at hilt; exact hilt
            have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            obtain ⟨cP', hsP', tailP', _, hhsP', _, _, hdenP', hFlatI⟩ :=
              fmpzPolyAtCap_unpack (withDom_elim (by framecalc using hmI :
                (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
                  _) mI))
            have hldCP' : loadVal mI i64 pSf = some cP' :=
              loadVal_cell64 (by framecalc using hFlatI)
            have hiLt' : i.toNat < (hsP' ++ tailP').length := by simp [hhsP']; omega
            have hldEl : loadVal mI i64 (cP' + BitVec.ofNat 64 (8 * i.toNat)) =
                some (hsP'[i.toNat]'(by omega)) := by
              have heq : (hsP' ++ tailP')[i.toNat]'hiLt' = hsP'[i.toNat]'(by omega) :=
                List.getElem_append_left (by omega)
              rw [← heq]; exact loadVal_array64 hiLt' (by framecalc using hFlatI)
            obtain ⟨hsSt, hmSt⟩ := store_array64 (hsP'[i.toNat]'(by omega))
              (by omega : i.toNat < wsPb.length) (by
                framecalc using hmI : (array64 pbuf wsPb ⋆ _) mI)
            wp_unfold; rw [hi8]
            refine ⟨cP', hldCP', hsP'[i.toNat]'(by omega), hldEl, hsSt, ?_⟩
            have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
            have hcurD := BigIntListDenotes.getElem hdenP' i.toNat (by omega) (by omega)
            have hden' := rc_bigIntListDenotes_take_set (by omega) (by omega) hdenPb hcurD
            exact hBackI (i + 1#64) _ (by rw [hi1]; omega)
              ⟨wsPb.set i.toNat (hsP'[i.toNat]'(by omega)),
                by rw [hi1]; omega, by simp [hwsL], by rw [hi1]; exact hden',
                by framecalc using hmSt⟩
          · have hiEq : i.toNat = plen := by rw [hplenBv] at hige; omega
            rw [hiEq, List.take_of_length_le (by omega),
              List.take_of_length_le (by omega)] at hdenPb
            -- Copy loop `J22(1)`: `ebuf[0..found) := tmp_enc[0..found)` via `acb_set`!
            refine wp_loop_vars1 (fun j => found.toNat - j.toNat) (fun j mJ =>
              j.toNat ≤ found.toNat ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
                (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
                (scrCap - (8 * plen + 80 * found.toNat)) ⋆
               array64 pbuf wsPb ⋆
               AcbArrayAt st7 ebuf (encs.take j.toNat) ⋆
               AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * j.toNat)) (found.toNat - j.toNat) ⋆
               MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
               AcbArrayAt st7 tmpEnc encs ⋆
               AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
               MemDom ar.retired ⋆
               WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
               WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
               OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
               FmpqPolyAt st7 pPtr P ⋆ R) mJ) ?_ ?_
            · rintro _ j mJ hBackJ ⟨hjLe, hmJ⟩
              fbranch hjLt hjGe
              · have hjNat : j.toNat < found.toNat := hjLt
                have hj80 : j * 80 = BitVec.ofNat 64 (80 * j.toNat) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
                    show (80 : BitVec 64).toNat = 80 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                have hsp :=
                  (acbArrayAt_split_at (st := st7) encs tmpEnc j.toNat (by omega) (m := mJ)).mp
                  (by framecalc using hmJ)
                have hsl : AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * j.toNat)) (found.toNat -
                  j.toNat) =
                    (AcbSlot (ebuf + BitVec.ofNat 64 (80 * j.toNat)) ⋆
                     AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * (j.toNat + 1))) (found.toNat -
                       (j.toNat + 1))) := by
                  have hn : found.toNat - j.toNat = (found.toNat - (j.toNat + 1)) + 1 := by omega
                  conv => lhs; rw [hn]
                  change AcbSlot (ebuf + BitVec.ofNat 64 (80 * j.toNat)) ⋆
                    AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * j.toNat) + 80#64)
                      (found.toNat - (j.toNat + 1)) = _
                  rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
                    ← BitVec.ofNat_add, show 80 * j.toNat + 80 = 80 * (j.toNat + 1) by omega]
                rw [hsl] at hsp
                wp_unfold; rw [hj80]
                refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
                refine ⟨st7, encs[j.toNat]'(by omega), _, hwf7, by
                  framecalc using hsp, fun mJ' hmJ' => ?_⟩
                have hj1 : (j + 1#64).toNat = j.toNat + 1 := q_bv64_add1_toNat (by omega)
                have hApp := (acbArrayAt_append_one (st := st7) (vs := encs.take j.toNat)
                  (v := encs[j.toNat]'(by omega)) (p := ebuf) (m := mJ')).mp
                  (by rw [List.length_take, Nat.min_eq_left (by omega)]; framecalc using hmJ')
                rw [← List.take_succ_eq_append_getElem (by omega)] at hApp
                have hEncBack :=
                  (acbArrayAt_split_at (st := st7) encs tmpEnc j.toNat (by omega) (m := mJ')).mpr
                  (by framecalc using hApp)
                exact hBackJ (j + 1#64) mJ' (by rw [hj1]; omega)
                  ⟨by rw [hj1]; omega, by rw [hj1]; framecalc using hEncBack⟩
              · -- Exit `ebuf` copy! Release arena, then init `roots_out[0..found)` (`J26(3)`)!
                have hjEq : j.toNat = found.toNat := by omega
                rw [hjEq, Nat.sub_self, List.take_of_length_le (by omega)] at hmJ
                simp only [AcbSlotsAt] at hmJ
                -- Release arena frame (`p_sf, sturm, tmp_iv, tmp_enc`) back to `ar`!
                have hEnSl :=
                  sep_mono (P := AcbArrayAt st7 tmpEnc encs) (P' := AcbSlotsAt tmpEnc found.toNat)
                  (fun _ ha => henL ▸ acbArrayAt_to_slots ha)
                  (by framecalc using hmJ : (AcbArrayAt st7 tmpEnc encs ⋆ _) mJ)
                have hEnAll :=
                  (acbSlotsAt_append tmpEnc found.toNat (deg - found.toNat) (m := mJ)).mp
                  (by framecalc using hEnSl)
                rw [show found.toNat + (deg - found.toNat) = deg by omega] at hEnAll
                have hEnR := acbSlotsAt_to_region deg tmpEnc (by omega) hEnAll
                have hEnM :=
                  sep_mono (P := region tmpEnc (80 * deg)) (P' :=
                  MemDom (inRange tmpEnc (80 * deg)))
                  (fun _ hr => region_to_memDom (by omega) hr) hEnR
                have hPsfM := withDom_toMemDom (by framecalc using hEnM :
                  (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
                    _) mJ)
                have hM1 := memDom_merge (by framecalc using hPsfM :
                  (MemDom (inRange tmpIv (32 * deg)) ⋆ MemDom (inRange tmpEnc (80 * deg)) ⋆ _) mJ)
                have hM2 := memDom_merge (by framecalc using hM1 :
                  (MemDom dDead7 ⋆
                    MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆
                    _) mJ)
                have hM3 := memDom_merge (by framecalc using hM2 :
                  (MemDom (inRange pSf (24 + 8 * P.length)) ⋆
                   MemDom (fun k0 => dDead7 k0 ∨ inRange tmpIv (32 * deg) k0 ∨
                     inRange tmpEnc (80 * deg) k0) ⋆ _) mJ)
                obtain ⟨hsRel, hmRel⟩ := rc_qqbarCtx_release_frame har6 hExtAr06 hCons7
                  (by framecalc using hM3 :
                    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
                      (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
                      (scrCap - (8 * plen + 80 * found.toNat)) ⋆
                     MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dDead7 k0 ∨
                       inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆
                     MemDom ar.retired ⋆
                     (array64 pbuf wsPb ⋆ AcbArrayAt st7 ebuf encs ⋆
                      WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
                      OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
                      FmpqPolyAt st7 pPtr P ⋆ R)) mJ)
                wp_unfold; refine ⟨hsRel, ?_⟩
                generalize storeMem mJ i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) =
                  mR0 at hmRel ⊢
                -- Loop `J26(3)`: `(i, ok, k)` for `k = 0..found` initializing `roots_out[k]`!
                exact rc_roots_loop_wp hQqbarInit hAcbSet hFitLen hSimplify hcap58 hscrPos
                  hscrFit hu12Le hpbufEq hebufEq hrtNe hPne hcapLt hdegCap hPsfNorm hPsfNe
                  hSimpPsf hPsfLeP hplenEq hdegEq hplenBv hEquivPsf hwsL hdenPb hfOk hfLeDeg hivL
                  henL hrsL hEach hAsc hComp hwf7 hExt07 har (by framecalc using hmRel) hQ
            · intro _ hJ; wp_unfold
              exact hJ 0#64 mI ⟨Nat.zero_le _, by
                simp only [List.take_zero, AcbArrayAt, Nat.mul_zero, Nat.sub_zero,
                  show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
                framecalc using hmI⟩
        · intro _ hJ; wp_unfold
          exact hJ 0#64 m10 ⟨wsPb0, Nat.zero_le _, hwsPbL, trivial, by framecalc using hEbSl⟩

@[expose] def rcFoundPostExpr (ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf tmpIv tmpEnc
    found arTopBv : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p =>
    Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var arenaPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (t := i64) (Arg.var arTopBv) (Arg.var p.fst)
    (Expr.ret (Arg.var found, ()))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var rootsPtr, Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool rfl, args := (Arg.var found,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst)
      (rcRootsAllocCopyExpr ctxPtr arbPtr arenaPtr rootsPtr pSf tmpEnc found arTopBv)
      (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var ivalsPtr, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.group (sig := [[i64]]) (fun Js_1 => Blocks.cons (fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var found, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_2 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_2.fst,
      ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIv, Arg.var p_4.fst,
      ()) } fun p_5 => Expr.load i64 (Arg.var p_5.fst) fun ld =>
    Expr.store (t := i64) (Arg.var ld) (Arg.var p_3.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_6.fst,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIv, Arg.var p_8.fst,
      ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_9.fst, Arg.imm 8,
      ()) } fun p_10 => Expr.load i64 (Arg.var p_10.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_7.fst, Arg.imm 8,
      ()) } fun p_11 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_11.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_12.fst,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_14 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIv, Arg.var p_14.fst,
      ()) } fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_15.fst, Arg.imm 16,
      ()) } fun p_16 => Expr.load i64 (Arg.var p_16.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_13.fst, Arg.imm 16,
      ()) } fun p_17 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_17.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ivalsPtr, Arg.var p_18.fst,
      ()) } fun p_19 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 32,
      ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var tmpIv, Arg.var p_20.fst,
      ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_21.fst, Arg.imm 24,
      ()) } fun p_22 => Expr.load i64 (Arg.var p_22.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_19.fst, Arg.imm 24,
      ()) } fun p_23 => Expr.store (t := i64) (Arg.var ld) (Arg.var p_23.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 1,
      ()) } fun p =>
    Expr.jump Js_1.fst (Arg.var p.fst, ())))))) (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())) (Expr.jump Js.fst ())

set_option maxHeartbeats 600000 in
theorem rc_found_post_wp {Γ : Env}
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hQqbarInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hFitLen : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hSimplify : Γ.Has "qqbar_simplify_poly" qqbarSimplifyPolyFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr pSf tmpIv tmpEnc
      found : BitVec 64}
    {scrCap cap plen deg : Nat} {st st7 : PoolState} {ar ar6 : ArenaState}
    {P : FmpqPoly} {Psf : FmpzPoly}
    {ivals : List (Rat × Rat)} {encs : List AcbVal} {rs0 : List CReal}
    {dRoots dDead7 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hPne : P ≠ []) (hcapLt : cap < 2 ^ 54) (hdegCap : P.length - 1 ≤ cap)
    (hPlenLt : P.length < 2 ^ 54)
    (hPsfNorm : zPolyIsNormal Psf) (hPsfNe : Psf ≠ []) (hSimpPsf : ZPolySimpleRoots Psf)
    (hPsfLeP : Psf.length ≤ P.length) (hplenEq : plen = Psf.length) (hdegEq : deg = plen - 1)
    (hplenBv : (BitVec.ofNat 64 plen).toNat = plen)
    (hEquivPsf : ∀ z : CComplex, evalZPolyC Psf z = (0, 0) ↔ evalQPolyC P z = (0, 0))
    (hfOk : found ≠ qqbarErrCount) (hfLeDeg : found.toNat ≤ deg)
    (hivL : ivals.length = found.toNat) (henL : encs.length = found.toNat)
    (hrsL : rs0.length = found.toNat)
    (hEach : ∀ (i : Nat) (hi : i < found.toNat),
      let iv := ivals[i]'(by omega)
      let r := rs0[i]'(by omega)
      let enc := encs[i]'(by omega)
      iv.1 < iv.2 ∧ evalZPoly Psf iv.1 * evalZPoly Psf iv.2 < 0 ∧
      CReal.ofRat iv.1 < r ∧ r < CReal.ofRat iv.2 ∧ evalZPolyC Psf (r, 0) = (0, 0) ∧
      (∀ r2 : CReal, CReal.ofRat iv.1 ≤ r2 → r2 ≤ CReal.ofRat iv.2 →
        evalZPolyC Psf (r2, 0) = (0, 0) → r2 = r) ∧
      enc.contains (r, 0) ∧
        (∀ w : CComplex, enc.contains w → evalZPolyC Psf w = (0, 0) → w = (r, 0)))
    (hAsc : ∀ (i j : Nat) (hi : i < ivals.length) (hj : j < ivals.length),
      i < j → (ivals[i]'hi).2 < (ivals[j]'hj).1)
    (hComp : ∀ r : CReal, evalZPolyC Psf (r, 0) = (0, 0) →
      ∃ (i : Nat) (hi : i < rs0.length), rs0[i]'hi = r)
    (hwf7 : st7.Wf) (hExt07 : st.Extends st7) (har : ar.Wf) (har6 : ar6.Wf)
    (hExtAr06 : ar.clearRetired.Extends ar6)
    (hCons7 : ar.clearRetired.Conserves ar6 (fun _ => False)
      (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dDead7 k0 ∨
        inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0))
    (hm7 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
      MemDom dDead7 ⋆
      QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
      QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
      AcbArrayAt st7 tmpEnc encs ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
      FmpqPolyAt st7 pPtr P ⋆ R) m7)
    (hQ : RcRealCertPost ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr rootsPtr ivalsPtr pPtr
      scrCap cap st ar P dRoots R Q) :
    wp Γ Q X (rcFoundPostExpr ctxPtr arbPtr arenaPtr rootsPtr ivalsPtr pSf tmpIv tmpEnc
      found (BitVec.ofNat 64 ar.top)) m7 := by
  unfold rcFoundPostExpr
  refine wp_join0 (fun m8 =>
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
     MemDom dDead7 ⋆
     MemDom (inRange tmpIv (32 * deg)) ⋆
     AcbArrayAt st7 tmpEnc encs ⋆
     AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
     MemDom ar.retired ⋆
     WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
     OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
     OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
     FmpqPolyAt st7 pPtr P ⋆ R) m8) ?_ ?_
  · -- `J14(0)`: `if (roots_out != 0 && found > 0)` else release arena & return `found`!
    intro _ m8 hm8
    have hReleaseSimple : ∀ (mX : Mem 64),
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
         MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
         AcbArrayAt st7 tmpEnc encs ⋆
         AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
         MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
         OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
         FmpqPolyAt st7 pPtr P ⋆ R) mX →
        storeOk mX i64 (arenaPtr + 8#64) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar scrPtr scrCap ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
         OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
         FmpqPolyAt st7 pPtr P ⋆ R)
          (storeMem mX i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := fun mX hmX => by
      have hEnSl := sep_mono (P := AcbArrayAt st7 tmpEnc encs) (P' := AcbSlotsAt tmpEnc found.toNat)
        (fun _ ha => henL ▸ acbArrayAt_to_slots ha)
        (by framecalc using hmX : (AcbArrayAt st7 tmpEnc encs ⋆ _) mX)
      have hEnAll := (acbSlotsAt_append tmpEnc found.toNat (deg - found.toNat) (m := mX)).mp
        (by framecalc using hEnSl)
      rw [show found.toNat + (deg - found.toNat) = deg by omega] at hEnAll
      have hEnR := acbSlotsAt_to_region deg tmpEnc (by omega) hEnAll
      have hEnM :=
        sep_mono (P := region tmpEnc (80 * deg)) (P' := MemDom (inRange tmpEnc (80 * deg)))
        (fun _ hr => region_to_memDom (by omega) hr) hEnR
      have hPsfM := withDom_toMemDom (by framecalc using hEnM :
        (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) mX)
      have hM1 := memDom_merge (by framecalc using hPsfM :
        (MemDom (inRange tmpIv (32 * deg)) ⋆ MemDom (inRange tmpEnc (80 * deg)) ⋆ _) mX)
      have hM2 := memDom_merge (by framecalc using hM1 :
        (MemDom dDead7 ⋆
          MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆ _) mX)
      have hM3 := memDom_merge (by framecalc using hM2 :
        (MemDom (inRange pSf (24 + 8 * P.length)) ⋆
         MemDom (fun k0 => dDead7 k0 ∨ inRange tmpIv (32 * deg) k0 ∨
           inRange tmpEnc (80 * deg) k0) ⋆ _) mX)
      obtain ⟨hs, mR⟩ := rc_qqbarCtx_release_frame har6 hExtAr06 hCons7 (by framecalc using hM3 :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
         MemDom (fun k0 => inRange pSf (24 + 8 * P.length) k0 ∨ dDead7 k0 ∨
           inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆
         MemDom ar.retired ⋆
         (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
          OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆
          FmpqPolyAt st7 pPtr P ⋆ R)) mX)
      exact ⟨hs, by framecalc using mR⟩
    refine wp_join0 (fun mS => mS = m8 ∧ (rootsPtr = 0#64 ∨ found = 0#64)) ?_ ?_
    · rintro _ mS ⟨rfl, hRtOr0⟩
      obtain ⟨hsRel, hmRel⟩ := hReleaseSimple mS hm8
      wp_unfold; refine ⟨hsRel, ?_⟩
      rcases hRtOr0 with hrtZ | hf0
      · let witRoots : List (FmpzPoly × CComplex) := rs0.map (fun r => (Psf, (r, 0)))
        have hCert :=
          rc_dfs_to_realRootCert (roots := witRoots) hPsfNe hPsfNorm hPsfLeP hSimpPsf hEquivPsf
          (by omega) (by exact List.length_map _)
          (by rw [List.map_map]; rfl) (by omega)
          (fun i hi => by
            have h := hEach i (by omega)
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
          hAsc hComp
        unfold OptQqbarHdrSlotsAt at hmRel; simp only [hrtZ, ↓reduceIte] at hmRel
        exact (hQ found st7 ar dRoots _ hwf7 hExt07 har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
          hfOk witRoots ivals hPne (by simp [witRoots, hrsL]) hivL (by omega) hCert
          (by unfold OptQqbarIsoTailAt; simp only [hrtZ, ↓reduceIte]; framecalc using hmRel)
      · subst hf0
        have hIvNil : ivals = [] := List.eq_nil_of_length_eq_zero (by simpa using hivL)
        have hRsNil : rs0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hrsL)
        subst hIvNil; subst hRsNil
        have hCert :=
          rc_dfs_to_realRootCert (roots := []) hPsfNe hPsfNorm hPsfLeP hSimpPsf hEquivPsf
          rfl rfl rfl (Nat.zero_le _)
          (fun _ hi => absurd hi (by simp)) hAsc hComp
        have hRtNil := rc_optHdrSlots_to_nilTail (st := st7)
          (by framecalc using hmRel : (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _)
            (storeMem mS i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
        exact (hQ 0#64 st7 ar dRoots _ hwf7 hExt07 har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
          (by decide) [] [] hPne rfl rfl (Nat.zero_le _) hCert
          (by framecalc using hRtNil)
    · intro _ hJ14
      fbranch hrtNz hrtZ
      · fbranch hfPos hfZ
        · exact rc_roots_alloc_copy_wp hScrAlloc hQqbarInit hAcbSet hFitLen hSimplify
            hcap58 hscrPos hscrFit hrtNz hfPos hPne hcapLt hdegCap hPlenLt hPsfNorm
            hPsfNe hSimpPsf hPsfLeP hplenEq hdegEq hplenBv hEquivPsf hfOk hfLeDeg hivL henL
            hrsL hEach hAsc hComp hwf7 hExt07 har har6 hExtAr06 hCons7 hReleaseSimple
            (by framecalc using hm8) hQ
        · exact hJ14 m8 ⟨rfl, Or.inr (by
            apply BitVec.eq_of_toNat_eq; show found.toNat = 0
            rw [show (0 : BitVec 64).toNat = 0 from rfl] at hfZ; omega)⟩
      · exact hJ14 m8 ⟨rfl, Or.inl hrtZ⟩
  · -- Body of `if (ivals_out != 0)` (`J12(1)` copying `tmp_iv[0..found)` -> `ivals_out`)
    intro _ hJ10
    have hCollapseTmpIv : ∀ {mX : Mem 64} {PX : Mem 64 → Prop},
        (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
           PX) mX →
        (MemDom (inRange tmpIv (32 * deg)) ⋆ PX) mX := fun {mX PX} hmX => by
      have hSl := sep_mono (P := QqbarIsoIntervalArrayAt st7 tmpIv ivals)
        (P' := QqbarIsoIntervalSlotsAt tmpIv found.toNat)
        (fun _ ha => hivL ▸ qqbarIsoIntervalArrayAt_to_slots ha)
        (by framecalc using hmX : (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆ _) mX)
      have hAll :=
        (qqbarIsoIntervalSlotsAt_append tmpIv found.toNat (deg - found.toNat) (m := mX)).mp
        (by framecalc using hSl)
      rw [show found.toNat + (deg - found.toNat) = deg by omega] at hAll
      have hR := qqbarIsoIntervalSlotsAt_to_region deg tmpIv (by omega) hAll
      exact sep_mono (P := region tmpIv (32 * deg)) (P' := MemDom (inRange tmpIv (32 * deg)))
        (fun _ hr => region_to_memDom (by omega) hr) hR
    fbranch hivNz hivZ
    · have hivNe : ivalsPtr ≠ 0#64 := hivNz
      unfold OptQqbarIsoIntervalSlotsAt at hm7; simp only [hivNe, ↓reduceIte] at hm7
      refine wp_loop_vars1 (fun k => found.toNat - k.toNat) (fun k mK =>
        k.toNat ≤ found.toNat ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
         MemDom dDead7 ⋆
         QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
         AcbArrayAt st7 tmpEnc encs ⋆
         AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
         MemDom ar.retired ⋆
         WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
         OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
         QqbarIsoIntervalArrayAt st7 ivalsPtr (ivals.take k.toNat) ⋆
         QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) (cap - k.toNat) ⋆
         FmpqPolyAt st7 pPtr P ⋆ R) mK) ?_ ?_
      · rintro _ k mK hBackK ⟨hkLe, hmK⟩
        fbranch hkLt hkGe
        · have hkNat : k.toNat < found.toNat := hkLt
          have hk32 : k * 32 = BitVec.ofNat 64 (32 * k.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hsp :=
            (qqbarIsoIntervalArrayAt_split_at (st := st7) ivals tmpIv k.toNat (by
            omega) (m := mK)).mp
            (by framecalc using hmK)
          unfold QqbarIsoIntervalAt at hsp
          have hsl : QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) (cap -
            k.toNat) =
              ((BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) ⋆
                BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64)) ⋆
               QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * (k.toNat + 1))) (cap -
                 (k.toNat + 1))) := by
            have hn : cap - k.toNat = (cap - (k.toNat + 1)) + 1 := by omega
            conv => lhs; rw [hn]
            change QqbarIsoIntervalSlot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) ⋆
              QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 32#64)
                (cap - (k.toNat + 1)) = _
            unfold QqbarIsoIntervalSlot
            have ha32 : ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 32#64 =
                ivalsPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)) := by
              rw [BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
                ← BitVec.ofNat_add, show 32 * k.toNat + 32 = 32 * (k.toNat + 1) by omega]
            rw [ha32]
          rw [hsl] at hsp
          obtain ⟨hnL, hdL, hlLn, hsL1, hlLd, hsL2, hmC1⟩ := rc_copy_bigRat_slot
            (by framecalc using hsp : (BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) ⋆
              BigRat.AtRat st7 (tmpIv + BitVec.ofNat 64 (32 * k.toNat)) (ivals[k.toNat]'(by
                omega)).1 ⋆ _) mK)
          wp_unfold; rw [hk32]
          refine ⟨hnL, hlLn, hsL1, hdL, hlLd, hsL2, ?_⟩
          generalize storeMem (storeMem mK i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) hnL)
            i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 8#64) hdL = mK1 at hmC1 ⊢
          obtain ⟨hnH, hdH, hlHn, hsH1, hlHd, hsH2, hmC2⟩ := rc_copy_bigRat_slot
            (by
              framecalc using hmC1 : (BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) +
              16#64) ⋆
              BigRat.AtRat st7 (tmpIv + BitVec.ofNat 64 (32 * k.toNat) + 16#64) (ivals[k.toNat]'(by
                omega)).2 ⋆ _) mK1)
          have ha24t : tmpIv + BitVec.ofNat 64 (32 * k.toNat) + 16#64 + 8#64 =
              tmpIv + BitVec.ofNat 64 (32 * k.toNat) + 24#64 := by rw [BitVec.add_assoc]; rfl
          have ha24o : ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64 + 8#64 =
              ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 24#64 := by rw [BitVec.add_assoc]; rfl
          rw [ha24t] at hlHd; rw [ha24o] at hsH2 hmC2
          refine ⟨hnH, hlHn, hsH1, hdH, hlHd, hsH2, ?_⟩
          generalize storeMem (storeMem mK1 i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) +
            16#64) hnH)
            i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 24#64) hdH = mK2 at hmC2 ⊢
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := q_bv64_add1_toNat (by omega)
          have hTmpBack :=
            (qqbarIsoIntervalArrayAt_split_at (st := st7) ivals tmpIv k.toNat (by
            omega) (m := mK2)).mpr
            (by unfold QqbarIsoIntervalAt; framecalc using hmC2)
          have hOutApp :=
            (qqbarIsoIntervalArrayAt_append_one (st := st7) (ivs := ivals.take k.toNat)
            (iv := ivals[k.toNat]'(by omega)) (p := ivalsPtr) (m := mK2)).mp
            (by
              rw [List.length_take, Nat.min_eq_left (by
              omega)]; unfold QqbarIsoIntervalAt; framecalc using hTmpBack)
          rw [← List.take_succ_eq_append_getElem (by omega)] at hOutApp
          exact hBackK (k + 1#64) mK2 (by rw [hk1]; omega)
            ⟨by rw [hk1]; omega, by rw [hk1]; framecalc using hOutApp⟩
        · have hkEq : k.toNat = found.toNat := by omega
          rw [hkEq, List.take_of_length_le (by omega)] at hmK
          have hM := hCollapseTmpIv (by framecalc using hmK :
            (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
             QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg -
               found.toNat) ⋆ _) mK)
          exact hJ10 mK (by
            unfold OptQqbarIsoIntervalTailAt; simp only [hivNe, ↓reduceIte]
            rw [hivL]; framecalc using hM)
      · intro _ hJ; wp_unfold
        exact hJ 0#64 m7 ⟨Nat.zero_le _, by
          simp only [List.take_zero, QqbarIsoIntervalArrayAt, Nat.mul_zero, Nat.sub_zero,
            show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
          framecalc using hm7⟩
    · have hivEq : ivalsPtr = 0#64 := hivZ
      unfold OptQqbarIsoIntervalSlotsAt at hm7; simp only [hivEq, ↓reduceIte] at hm7
      have hM := hCollapseTmpIv (by framecalc using hm7 :
        (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
           _) m7)
      exact hJ10 m7 (by
        unfold OptQqbarIsoIntervalTailAt; simp only [hivEq, ↓reduceIte]; framecalc using hM)

end

end LeanQbe.T.Examples.Flint.Proofs
