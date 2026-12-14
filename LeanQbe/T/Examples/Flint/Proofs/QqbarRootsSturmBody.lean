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
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega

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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.QqbarRootsDeps
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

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
      region scrPtr scrCap ⋆ R) m := fperm% [FlintPolyCtxPtrs] hu
  have hE := flintPolyCtxPtrs_enter_frame (fperm% hP :
    (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar ⋆ _) m)
  unfold FlintPolyCtxPtrs at hE
  have hPk := qqbarCtxPtrs_pack h1 h2 h3 (fperm% hE :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
     FlintArenaAt arenaPtr ar.clearRetired ⋆ region scrPtr scrCap ⋆ (MemDom ar.retired ⋆ R)) m)
  exact fperm% hPk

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
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆ _) m)
  have hP : (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      region scrPtr scrCap ⋆ R) m := fperm% [FlintPolyCtxPtrs] hu
  have hcov : ∀ k, (dDead k ∨ ar1.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (ar1.top - ar0.top) k := fun k => by
    have hc := hCons k; unfold ArenaState.Delta ArenaState.clearRetired at hc
    simp only [false_or] at hc; exact hc
  obtain ⟨hs, mRel⟩ := flintPolyCtxPtrs_release_frame (ctx := polyPtr) (pool := poolPtr)
    (arena := arenaPtr) (ar0 := ar0) (arF := ar1) hwf1
    hExt.1 hExt.2.1 hExt.2.2.1 hcov (fperm% hP :
      (FlintPolyCtxPtrs polyPtr poolPtr arenaPtr st ar1 ⋆ MemDom dDead ⋆ MemDom ar0.retired ⋆
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
         region scrPtr scrCap ⋆ R)) m)
  unfold FlintPolyCtxPtrs at mRel
  exact ⟨hs, qqbarCtxPtrs_pack h1 h2 h3 (fperm% mRel :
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
      (fun _ ⟨h1, h2⟩ => ⟨fperm% h1, h2⟩) hm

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
    exact fperm% hm

theorem rc_optIvTail_to_slots {st : PoolState} {p : BitVec 64}
    {ivals : List (Rat × Rat)} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : ivals.length ≤ cap)
    (hm : (OptQqbarIsoIntervalTailAt st p ivals cap ⋆ R) m) :
    (OptQqbarIsoIntervalSlotsAt p cap ⋆ R) m := by
  unfold OptQqbarIsoIntervalTailAt at hm; unfold OptQqbarIsoIntervalSlotsAt
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm ⊢; exact hm
  · simp only [hp, ↓reduceIte] at hm ⊢
    fsep_apply [qqbarIsoIntervalArrayAt_to_slots] at hm
    have hApp :=
      (qqbarIsoIntervalSlotsAt_append p ivals.length (cap - ivals.length) (R := R) (m := m)).mp
      (fperm% hm)
    rw [show ivals.length + (cap - ivals.length) = cap by omega] at hApp
    exact hApp

theorem rc_region64_to_bigRatSlots4 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 64 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ R) m := by
  have h1 := region_to_bigRatSlotsAtR 4 p (by decide)
    (fperm% hm : (region p (16 * 4) ⋆ R) m)
  simp only [BigRatSlotsAt] at h1
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  rw [a2, a3] at h1; exact fperm% h1

theorem rc_bigRatSlots4_to_region64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ R) m) : (region p 64 ⋆ R) m := by
  have a2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : (BigRatSlotsAt p 4 ⋆ R) m := by
    simp only [BigRatSlotsAt]; rw [a2, a3]; exact fperm% hm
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
  obtain ⟨w0, w1, h1⟩ := bigRatSlot_unpack (fperm% hm : (BigRat.Slot dst ⋆ _) m)
  obtain ⟨hn, hd, hdn, hdd, h2⟩ :=
    bigRatAtRat_unpack (fperm% h1 : (BigRat.AtRat st src q ⋆ _) m)
  have hldN : loadVal m i64 src = some hn := loadVal_cell64 (fperm% h2)
  obtain ⟨hs1, m1⟩ := store_cell64 hn (fperm% h2 : (cell64 dst w0 ⋆ _) m)
  have hldD : loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd :=
    loadVal_cell64 (fperm% m1)
  obtain ⟨hs2, m2⟩ := store_cell64 hd
    (fperm% m1 : (cell64 (dst + 8#64) w1 ⋆ _) (storeMem m i64 dst hn))
  have hp1 := bigRatAtRat_pack hdn hdd (fperm% m2 :
    (cell64 dst hn ⋆ cell64 (dst + 8#64) hd ⋆ _)
      (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  have hp2 := bigRatAtRat_pack hdn hdd (fperm% hp1 :
    (cell64 src hn ⋆ cell64 (src + 8#64) hd ⋆ _)
      (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  exact ⟨hn, hd, hldN, hs1, hldD, hs2, fperm% hp2⟩

theorem rc_bigRat_ne_of_sep {st : PoolState} {p q : BitVec 64} {qp qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p qp ⋆ BigRat.AtRat st q qq ⋆ R) m) :
    p ≠ q := by
  intro heq; subst heq
  obtain ⟨hn1, _, _, _, h1⟩ :=
    bigRatAtRat_unpack (fperm% hm : (BigRat.AtRat st p qp ⋆ _) m)
  obtain ⟨hn2, _, _, _, h2⟩ :=
    bigRatAtRat_unpack (fperm% h1 : (BigRat.AtRat st p qq ⋆ _) m)
  exact cell64_sep_ne (fperm% h2 : (cell64 p hn1 ⋆ cell64 p hn2 ⋆ _) m) rfl

theorem rc_bigRat_slot_at_ne {st : PoolState} {p q : BitVec 64} {qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ BigRat.AtRat st q qq ⋆ R) m) :
    p ≠ q := by
  intro heq; subst heq
  obtain ⟨w0, _, h1⟩ := bigRatSlot_unpack (fperm% hm : (BigRat.Slot p ⋆ _) m)
  obtain ⟨hn, _, _, _, h2⟩ :=
    bigRatAtRat_unpack (fperm% h1 : (BigRat.AtRat st p qq ⋆ _) m)
  exact cell64_sep_ne (fperm% h2 : (cell64 p w0 ⋆ cell64 p hn ⋆ _) m) rfl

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
    rc_bigRat_slot_at_ne (fperm% hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ _) m)
  have h2 : outPtr ≠ bPtr :=
    rc_bigRat_slot_at_ne (fperm% hm : (BigRat.Slot outPtr ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  have h3 : aPtr ≠ bPtr :=
    rc_bigRat_ne_of_sep (fperm% hm : (BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  obtain ⟨hc1, hc2, hc3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hOp ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, by
    unfold RootsBigRatBinPre; simp only [h1, h2, h3, ↓reduceIte]; exact fperm% hu,
    fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (fperm% hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (fperm% hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'; simp only [h1, h2, h3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack hc1 hc2 hc3 (fperm% hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (fperm% hctx)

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
  have h0 : ((WithDom P d1 ⋆ WithDom Q d2) ⋆ R) m := fperm% hm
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
    exact fperm% h2

private theorem rc_cells3_to_region24 {p a b c : BitVec 64} {m : Mem 64}
    (hm : (cell64 p a ⋆ cell64 (p + 8#64) b ⋆ cell64 (p + 16#64) c) m) : region p 24 m := by
  have ha : array64 p [a, b, c] m := by
    simp only [array64]
    rw [BitVec.add_assoc, show (8 : BitVec 64) + 8 = 16#64 from rfl]
    exact fperm% hm
  simpa using array64_to_region (by simp) ha

theorem rc_qqbarEmptySlot_to_buf {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) :
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hE, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := rc_cells3_to_region24 hcP
  have hBuf : WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) mP :=
    ⟨⟨cPtr, Nat.zero_le _, by decide, by simp only [array64]; exact fperm% hcP⟩,
      region_to_memDom (by decide) hPr⟩
  have h1 : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, hBuf, hAcb⟩
  have h2 := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
  exact fperm% h2

theorem rc_qqbarEmptySlot_split {p : BitVec 64} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarEmptySlot p) d ⋆ R) m) :
    (∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k) ∧
    (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hE, hdom⟩, hR⟩ := sep_iff.mp hm
  unfold QqbarEmptySlot at hE
  obtain ⟨mP, mA, huPA, hdPA, ⟨cPtr, hcP⟩, hAcb⟩ := sep_iff.mp hE
  have hPr : region p 24 mP := rc_cells3_to_region24 hcP
  have hAr : region (p + 24#64) 80 mA := q_acbSlot_to_region80 hAcb
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange (p + 24#64) 80 k := fun k => by
    rw [← hdom k, ← huPA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hPr k, region_to_memDom (by decide) hAr k]
  have hBuf : FmpzPolyBufAt p 0 [] mP :=
    ⟨cPtr, Nat.zero_le _, by decide, by simp only [array64]; exact fperm% hcP⟩
  have hW : (WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) m1 :=
    sep_iff.mpr ⟨mP, mA, huPA, hdPA, ⟨hBuf, region_to_memDom (by decide) hPr⟩, hAcb⟩
  have hAll : ((WithDom (FmpzPolyBufAt p 0 []) (inRange p 24) ⋆ AcbSlot (p + 24#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hW, hR⟩
  exact ⟨hdEq, fperm% hAll⟩

theorem rc_qqbarEmptySlot_to_slot {p : BitVec 64} {dP : BitVec 64 → Prop}
    {n : Nat} {ws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64) ⋆ R) m) :
    (WithDom (QqbarSlot p) (fun k => dP k ∨ inRange (p + 24#64) 80 k) ⋆ R) m := by
  have h0 : ((WithDom (FmpzPolyBufAt p n ws) dP ⋆ AcbSlot (p + 24#64)) ⋆ R) m := fperm% hm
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
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) m1 := fperm% hsep
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h0
  have hHr : region p 24 mH := rc_cells3_to_region24 hH
  have hAr : region cPtr (8 * ws.length) mA := array64_to_region (by omega) hA
  have hdEq : ∀ k, d k ↔ inRange p 24 k ∨ inRange cPtr (8 * ws.length) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHr k, region_to_memDom (by omega) hAr k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hsep, hR⟩
  exact ⟨cPtr, hle, hlt, hdEq, fperm% hflat⟩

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
      AcbAt st (p + 24#64) enc) ⋆ R) m := fperm% hm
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
        cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 cPtr ws) mP := fperm% hPsep
    obtain ⟨mH, mAr, huH, _, hH, hAr⟩ := sep_iff.mp h0'
    have hHr : region p 24 mH := rc_cells3_to_region24 hH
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
    exact fperm% h2
  · rw [← hdom k, ← huPQ, union_eq, mem_union_iff]

theorem rc_append_iso_withDom {st : PoolState} {p : BitVec 64}
    {rs : List (FmpzPoly × CComplex)} {r : FmpzPoly × CComplex}
    {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (QqbarIsoArrayAt st p rs) d1 ⋆
      WithDom (QqbarIsoAt st (p + BitVec.ofNat 64 (104 * rs.length)) r.1 r.2) d2 ⋆ R) m) :
    (WithDom (QqbarIsoArrayAt st p (rs ++ [r])) (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have hP1 := rc_withDom_sep_pack hm
  exact sep_mono (fun m0 ⟨h1, h2⟩ => ⟨by
    have hAp := (qqbarIsoArrayAt_append_one rs p r (R := emp) (m := m0)).mp (fperm% h1)
    exact fperm% hAp, h2⟩) hP1

theorem rc_region_to_fmpzPolyHdrSlotsAt_withDom (n : Nat) (p : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 24 * n ≤ 2 ^ 64)
    (hm : (region p (24 * n) ⋆ R) m) :
    (WithDom (FmpzPolyHdrSlotsAt p n) (inRange p (24 * n)) ⋆ R) m := by
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  have hSl := region_to_fmpzPolyHdrSlotsAt n p hfit (R := emp) (m := mA) (fperm% hA)
  have hSl' : FmpzPolyHdrSlotsAt p n mA := fperm% hSl
  exact sep_iff.mpr ⟨mA, mB, hu, hd, ⟨hSl', region_to_memDom hfit hA⟩, hB⟩


private theorem rc_conserves_slotF {arL arF : ArenaState} {slotPtr : BitVec 64}
    {dSlot dPolyF : BitVec 64 → Prop}
    (hConsLF : arL.Conserves arF (inRange slotPtr 24) dPolyF)
    (hdSlotEq : ∀ k0, dSlot k0 ↔ inRange slotPtr 24 k0 ∨ inRange (slotPtr + 24#64) 80 k0) :
    arL.Conserves arF dSlot (fun k0 => dPolyF k0 ∨ inRange (slotPtr + 24#64) 80 k0) := by
  intro k0
  have h1 := hConsLF k0; have h2 := hdSlotEq k0
  constructor
  · rintro ((hP | hA) | hRet)
    · rcases h1.mp (Or.inl hP) with h24 | hR
      · exact Or.inl (h2.mpr (Or.inl h24))
      · exact Or.inr hR
    · exact Or.inl (h2.mpr (Or.inr hA))
    · rcases h1.mp (Or.inr hRet) with h24 | hR
      · exact Or.inl (h2.mpr (Or.inl h24))
      · exact Or.inr hR
  · rintro (hS | hR)
    · rcases h2.mp hS with h24 | hA
      · rcases h1.mpr (Or.inl h24) with hP | hRet
        · exact Or.inl (Or.inl hP)
        · exact Or.inr hRet
      · exact Or.inl (Or.inr hA)
    · rcases h1.mpr (Or.inr hR) with hP | hRet
      · exact Or.inl (Or.inl hP)
      · exact Or.inr hRet

private theorem rc_conserves_optDom {ar arE : ArenaState} {rootsPtr : BitVec 64}
    {dRoots dRootsE : BitVec 64 → Prop}
    (hCons : ar.Conserves arE dRoots dRootsE) (hrtNe : rootsPtr ≠ 0#64) :
    ar.Conserves arE (optDom rootsPtr dRoots) (optDom rootsPtr dRootsE) := by
  intro k0; simp only [optDom, iff_true_intro hrtNe, true_and]; exact hCons k0

private theorem rc_qqbarIsoSlotHdr_to_anySlots {st : PoolState} {rootsPtr : BitVec 64}
    {rPre : List (FmpzPoly × CComplex)} {k cap : Nat}
    {dArr dSlot dTail : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hrpL : rPre.length = k) (hkCap : k < cap)
    (hm : (WithDom (QqbarIsoArrayAt st rootsPtr rPre) dArr ⋆
      WithDom (QqbarSlot (rootsPtr + BitVec.ofNat 64 (104 * k))) dSlot ⋆
      WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k) + 104#64)
        (cap - k - 1)) dTail ⋆ R) m) :
    (WithDom (QqbarAnySlotsAt rootsPtr cap) (fun k0 => dArr k0 ∨ dSlot k0 ∨ dTail k0) ⋆ R) m := by
  have h1 := rc_withDom_sep_pack (fperm% hm :
    (WithDom (QqbarSlot (rootsPtr + BitVec.ofNat 64 (104 * k))) dSlot ⋆
     WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k) + 104#64)
       (cap - k - 1)) dTail ⋆ _) m)
  have h2 := rc_withDom_sep_pack (fperm% h1 :
    (WithDom (QqbarIsoArrayAt st rootsPtr rPre) dArr ⋆
     WithDom (QqbarSlot (rootsPtr + BitVec.ofNat 64 (104 * k)) ⋆
       QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k) + 104#64) (cap - k - 1))
       (fun k0 => dSlot k0 ∨ dTail k0) ⋆ _) m)
  refine sep_mono (P := WithDom _ (fun k0 => dArr k0 ∨ dSlot k0 ∨ dTail k0))
    (P' := WithDom (QqbarAnySlotsAt rootsPtr cap) (fun k0 => dArr k0 ∨ dSlot k0 ∨ dTail k0))
    (fun m0 ⟨ha0, hd0⟩ => ⟨?_, hd0⟩) h2
  obtain ⟨ma, mb, hu1, hd1, ha, hb⟩ := sep_iff.mp ha0
  obtain ⟨mb1, mb2, hu2, hd2, hb1, hb2⟩ := sep_iff.mp hb
  have hTailA : QqbarAnySlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k)) (cap - k) mb := by
    rw [show cap - k = (cap - k - 1) + 1 by omega]
    exact sep_iff.mpr ⟨mb1, mb2, hu2, hd2, Or.inl hb1, qqbarHdrSlotsAt_to_anySlots hb2⟩
  have hPreA : QqbarAnySlotsAt rootsPtr k ma := by
    have := qqbarIsoArrayAt_to_anySlots ha; rwa [hrpL] at this
  have hAp := (qqbarAnySlotsAt_append rootsPtr k (cap - k) (R := emp) (m := m0)).mp
    (fperm% (sep_iff.mpr ⟨ma, mb, hu1, hd1, hPreA, hTailA⟩ :
      (QqbarAnySlotsAt rootsPtr k ⋆
        QqbarAnySlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k)) (cap - k)) m0))
  rw [show k + (cap - k) = cap by omega] at hAp
  exact fperm% hAp

private theorem rc_collapse_pbuf_ebuf {scrPtr pbuf ebuf : BitVec 64} {plen foundN : Nat}
    {wsPb : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hwsL : wsPb.length = plen) (hpbufEq : pbuf = scrPtr)
    (hebufEq : ebuf = scrPtr + BitVec.ofNat 64 (8 * plen))
    (hfit1 : plen < 2 ^ 58) (hfit2 : 80 * foundN ≤ 2 ^ 64)
    (hfit3 : 8 * plen + 80 * foundN ≤ 2 ^ 64)
    (hm : (array64 pbuf wsPb ⋆ AcbSlotsAt ebuf foundN ⋆ R) m) :
    (region scrPtr (8 * plen + 80 * foundN) ⋆ R) m := by
  have hpbR := rc_array64_to_region_sep (by omega : wsPb.length < 2 ^ 58)
    (fperm% hm : (array64 pbuf wsPb ⋆ _) m)
  rw [hwsL, hpbufEq] at hpbR
  have hebR := acbSlotsAt_to_region foundN ebuf hfit2 (fperm% hpbR : (AcbSlotsAt ebuf foundN ⋆ _) m)
  rw [hebufEq] at hebR
  have hMg := region_merge_step (a := 8 * plen) (b := 80 * foundN) hfit3
    (fperm% hebR : (region scrPtr (8 * plen) ⋆
      region (scrPtr + BitVec.ofNat 64 (8 * plen)) (80 * foundN) ⋆ _) m)
  exact fperm% hMg

private theorem rc_release_tmpEnc_frame
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr pSf tmpIv tmpEnc : BitVec 64}
    {scrCap foundN deg plenP : Nat} {st7 : PoolState} {ar ar6 : ArenaState}
    {Psf : FmpzPoly} {encs : List AcbVal} {dDead7 : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mX : Mem 64}
    (hfLeDeg : foundN ≤ deg) (hdegFit : 80 * deg ≤ 2 ^ 64) (henL : encs.length = foundN)
    (har6 : ar6.Wf) (hExtAr06 : ar.clearRetired.Extends ar6)
    (hCons7 : ar.clearRetired.Conserves ar6 (fun _ => False)
      (fun k0 => inRange pSf (24 + 8 * plenP) k0 ∨ dDead7 k0 ∨
        inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0))
    (hmX : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
      MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
      AcbArrayAt st7 tmpEnc encs ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * foundN)) (deg - foundN) ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pSf Psf plenP) (inRange pSf (24 + 8 * plenP)) ⋆ R) mX) :
    storeOk mX i64 (arenaPtr + 8#64) ∧
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar scrPtr scrCap ⋆ R)
      (storeMem mX i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have hToSl : ∀ m0, AcbArrayAt st7 tmpEnc encs m0 → AcbSlotsAt tmpEnc foundN m0 :=
    fun _ ha => henL ▸ acbArrayAt_to_slots ha
  fsep_apply [hToSl] at hmX
  have hEnAll := (acbSlotsAt_append tmpEnc foundN (deg - foundN) (m := mX)).mp
    (fperm% hmX : (AcbSlotsAt tmpEnc foundN ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * foundN)) (deg - foundN) ⋆ _) mX)
  rw [show foundN + (deg - foundN) = deg by omega] at hEnAll
  have hEnR := sep_mono (P := region tmpEnc (80 * deg))
    (fun _ hr => region_to_memDom hdegFit hr) (acbSlotsAt_to_region deg tmpEnc hdegFit hEnAll)
  have hPsfM := withDom_toMemDom (fperm% hEnR :
    (WithDom (FmpzPolyAtCap st7 pSf Psf plenP) (inRange pSf (24 + 8 * plenP)) ⋆ _) mX)
  have hM1 := memDom_merge (fperm% hPsfM :
    (MemDom (inRange tmpIv (32 * deg)) ⋆ MemDom (inRange tmpEnc (80 * deg)) ⋆ _) mX)
  have hM2 := memDom_merge (fperm% hM1 :
    (MemDom dDead7 ⋆
      MemDom (fun k0 => inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆ _) mX)
  have hM3 := memDom_merge (fperm% hM2 :
    (MemDom (inRange pSf (24 + 8 * plenP)) ⋆
      MemDom (fun k0 => dDead7 k0 ∨ inRange tmpIv (32 * deg) k0 ∨
        inRange tmpEnc (80 * deg) k0) ⋆ _) mX)
  obtain ⟨hs, mR⟩ := rc_qqbarCtx_release_frame har6 hExtAr06 hCons7 (fperm% hM3 :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
      MemDom (fun k0 => inRange pSf (24 + 8 * plenP) k0 ∨ dDead7 k0 ∨
        inRange tmpIv (32 * deg) k0 ∨ inRange tmpEnc (80 * deg) k0) ⋆
      MemDom ar.retired ⋆ R) mX)
  exact ⟨hs, fperm% mR⟩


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
  have hkLtE : k.toNat < encs.length := by omega
  have hkLtR : k.toNat < rs0.length := by omega
  have hkCap : k.toNat < cap := by omega
  have hivLeCap : ivals.length ≤ cap := by omega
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
         WithDom (QqbarIsoArrayAt stN rootsPtr (rPre ++ [(Pnew, (rs0[k.toNat]'hkLtR, 0))]) ⋆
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
    fsteps_straight
    refine hBackK iN okN (k + 1#64) mN (by rw [hk1]; omega)
      ⟨stN, arN, dRootsN, hokN01, by rw [hk1]; omega,
       hwfN, hExt0N, harN, hExtAr0N, hCons0N, fun h1 => ?_, hNFl⟩
    obtain ⟨Pnew, hdenN, hmNOk⟩ := hNOk h1
    refine ⟨rPre ++ [(Pnew, (rs0[k.toNat]'hkLtR, 0))],
      by simp [hrpL, hk1], ?_, hdenN, by rw [hk1]; exact hmNOk⟩
    rw [List.map_append, hrpM, List.map_singleton, hk1,
      List.take_succ_eq_append_getElem hkLtR, List.map_append, List.map_singleton]
  · intro _ hJ32
    obtain ⟨h1L, h2L, h3L, huBuf⟩ := qqbarCtxPtrs_unpack
      (fperm% hmBuf : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL arL _ _ ⋆ _) mIn)
    fsteps_straight; rw [hk104]
    refine wp_call_spec hFitLen ?_; dsimp only [vals, Arg.val]
    refine ⟨arL, 0, [], inRange slotPtr 24, _, harL, by fperm huBuf,
      fun rcF arF wsF dPolyF mF _ harF hExtLF hConsLF _ => ⟨?_, ?_⟩⟩
    · rintro rfl _ hplenWs _ hmF
      have hExtAr0F := ArenaState.Extends.trans hExtAr0L hExtLF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (fperm% hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * found.toNat))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arF ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
           (scrCap - (8 * plen + 80 * found.toNat)) ⋆ _) mF)
      fguard
      obtain ⟨cSl, _, hwsFLt, hdPolyF, hmFl⟩ := rc_fmpzPolyBufAt_unpack
        (fperm% hctxF : (WithDom (FmpzPolyBufAt slotPtr 0 wsF) dPolyF ⋆ _) mF)
      rw [hplenBv] at hplenWs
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
        fguard_split hiltC higeC
        · have hiNat : i.toNat < plen := by rw [hplenBv] at hiltC; exact hiltC
          have hiLtPb : i.toNat < wsPb.length := by omega
          have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          have hldCSl : loadVal mCp i64 slotPtr = some cSl := loadVal_cell64 (fperm% hmCp)
          have hldPb : loadVal mCp i64 (pbuf + BitVec.ofNat 64 (8 * i.toNat)) =
              some (wsPb[i.toNat]'hiLtPb) := loadVal_array64 hiLtPb (fperm% hmCp)
          obtain ⟨hsSt, hmSt⟩ := store_array64 (wsPb[i.toNat]'hiLtPb)
            (by omega : i.toNat < wsC.length) (fperm% hmCp : (array64 cSl wsC ⋆ _) mCp)
          fsteps_straight; rw [hk104]; refine ⟨cSl, hldCSl, ?_⟩
          fsteps_straight; rw [hi8]; refine ⟨wsPb[i.toNat]'hiLtPb, hldPb, ?_⟩
          fsteps_straight; refine ⟨hsSt, ?_⟩; fsteps_straight; dsimp only [Arg.val]
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
          have htk' := q_list_take_set_eq htkC hiLtPb rfl (by omega)
          exact hBackCp (i + 1#64) _ (by rw [hi1]; omega)
            ⟨wsC.set i.toNat (wsPb[i.toNat]'hiLtPb),
              by rw [hi1]; omega, by simp [hwsCL], by rw [hi1]; exact htk', fperm% hmSt⟩
        · have hiEq : i.toNat = plen := by rw [hplenBv] at higeC; omega
          rw [hiEq, List.take_of_length_le (l := wsPb) (by omega)] at htkC
          obtain ⟨hsLen, mL1⟩ := store_cell64 (BitVec.ofNat 64 plen)
            (fperm% hmCp : (cell64 (slotPtr + 8#64) 0#64 ⋆ _) mCp)
          fsteps_straight; rw [hk104]; refine ⟨hsLen, ?_⟩
          fsteps_straight; dsimp only [Arg.val]
          generalize storeMem mCp i64 (slotPtr + 8#64) (BitVec.ofNat 64 plen) = memL1 at mL1 ⊢
          have hebSp := (acbArrayAt_split_at (st := stL) encs ebuf k.toNat hkLtE (m := memL1)).mp
            (fperm% mL1)
          rw [hk104, hk80]
          refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
          refine ⟨stL, encs[k.toNat]'hkLtE, _, hwfL, by fperm hebSp, fun mS1 hmS1 => ?_⟩
          have hebBack := (acbArrayAt_split_at (st := stL) encs ebuf k.toNat hkLtE (m := mS1)).mpr
            (fperm% hmS1)
          have hEk := hEach k.toNat hkNat
          have hdenWsC : BigIntListDenotes stL (wsC.take plen) Psf := by rw [htkC]; exact hdenPbL
          have hIsoPack := rc_pack_qqbarIsoAt_withDom (p := slotPtr) (cPtr := cSl)
            (P := Psf) (ws := wsC) (enc := encs[k.toNat]'hkLtE)
            (z0 := (rs0[k.toNat]'hkLtR, 0)) (dP := dPolyF) (m := mS1)
            hPsfNorm hPsfNe (by omega) (by omega) (by rw [← hplenEq]; exact hdenWsC)
            hEk.2.2.2.2.1 hEk.2.2.2.2.2.2.1 hEk.2.2.2.2.2.2.2
            (by rw [hwsCL]; exact hdPolyF)
            (by rw [hwsCL, ← hplenEq]; exact fperm% hebBack)
          let dSlotF : BitVec 64 → Prop := fun k0 => dPolyF k0 ∨ inRange (slotPtr + 24#64) 80 k0
          have hCons0F : ar.Conserves arF dRoots (fun k0 => (dArrL k0 ∨ dTail2 k0) ∨ dSlotF k0) :=
            rc_conserves_sub_step hExtAr0L hExtLF harF
              (rc_conserves_rhs_iff hCons0L fun k0 => by
                rw [hdRL k0]
                exact ⟨fun h => by
                    rcases h with h | h | h
                    · exact Or.inl (Or.inl h)
                    · exact Or.inr h
                    · exact Or.inl (Or.inr h),
                  fun h => by
                    rcases h with (h | h) | h
                    · exact Or.inl h
                    · exact Or.inr (Or.inr h)
                    · exact Or.inr (Or.inl h)⟩)
              (rc_conserves_slotF hConsLF hdSlotEq)
          fsteps_straight; rw [hk104]
          refine wp_call_spec hSimplify ?_; dsimp only [vals, Arg.val]
          refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr,
            scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat),
            scrCap - (8 * plen + 80 * found.toNat), stL, arF, Psf,
            (rs0[k.toNat]'hkLtR, 0), dSlotF, _, hwfL, harF, by fperm hIsoPack,
            fun rcS stS arS dSlotS mS2 _ hwfS hExtLS harS hExtFS hConsFS => ⟨?_, ?_⟩⟩
          · rintro rfl Pnew hmS2
            have hExt0S := PoolState.Extends.trans hExt0L hExtLS
            have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
            have hCons0S := rc_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
            have hArrMono : ∀ m0, WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL m0 →
                WithDom (QqbarIsoArrayAt stS rootsPtr rPre) dArrL m0 :=
              fun _ ⟨h1, h2⟩ => ⟨QqbarIsoArrayAt.mono hExtLS h1, h2⟩
            fsep_apply [AcbArrayAt.mono hExtLS, hArrMono,
              OptQqbarIsoIntervalTailAt.mono hExtLS, FmpqPolyAt.mono hExtLS] at hmS2
            have hAppW := rc_append_iso_withDom (rs := rPre)
              (r := (Pnew, (rs0[k.toNat]'hkLtR, 0)))
              (by rw [hrpL]; exact fperm% hmS2 :
                (WithDom (QqbarIsoArrayAt stS rootsPtr rPre) dArrL ⋆
                 WithDom (QqbarIsoAt stS (rootsPtr + BitVec.ofNat 64 (104 * rPre.length))
                   Pnew (rs0[k.toNat]'hkLtR, 0)) dSlotS ⋆ _) mS2)
            have hStep104 : slotPtr + 104#64 = rootsPtr + BitVec.ofNat 64 (104 * (k.toNat + 1)) :=
              by dsimp only [slotPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
            have hSub104 : cap - k.toNat - 1 = cap - (k.toNat + 1) := by omega
            rw [hStep104, hSub104] at hAppW
            have hAllPack := rc_withDom_sep_pack (fperm% hAppW :
              (WithDom (QqbarIsoArrayAt stS rootsPtr (rPre ++ [(Pnew, (rs0[k.toNat]'hkLtR, 0))]))
                (fun k0 => dArrL k0 ∨ dSlotS k0) ⋆
               WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * (k.toNat + 1)))
                 (cap - (k.toNat + 1))) dTail2 ⋆ _) mS2)
            fsteps_straight
            exact hJ32 i 1#64 mS2 ⟨stS, arS, fun k0 => (dArrL k0 ∨ dSlotS k0) ∨ dTail2 k0,
              Or.inr rfl, hwfS, hExt0S, harS, hExtAr0S,
              rc_conserves_rhs_iff hCons0S (fun k0 => ⟨fun h => by
                  rcases h with (h | h) | h
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr h
                  · exact Or.inl (Or.inr h),
                fun h => by
                  rcases h with (h | h) | h
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr h
                  · exact Or.inl (Or.inr h)⟩),
              fun _ => ⟨Pnew, BigIntListDenotes.mono hExtLS hdenPbL, fperm% hAllPack⟩,
              fun h => absurd h (by decide)⟩
          · rintro rfl hmS2
            have hExt0S := PoolState.Extends.trans hExt0L hExtLS
            have hExtAr0S := ArenaState.Extends.trans hExtAr0F hExtFS
            have hCons0S := rc_conserves_sub_step hExtAr0F hExtFS harS hCons0F hConsFS
            have hEbToSl : ∀ m0, AcbArrayAt stL ebuf encs m0 → AcbSlotsAt ebuf found.toNat m0 :=
              fun _ ha => henL ▸ acbArrayAt_to_slots ha
            fsep_apply [FmpqPolyAt.mono hExtLS, hEbToSl, rc_optIvTail_to_slots hivLeCap] at hmS2
            have hAnyAll := rc_qqbarIsoSlotHdr_to_anySlots hrpL hkCap (fperm% hmS2 :
              (WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
               WithDom (QqbarSlot slotPtr) dSlotS ⋆
               WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1)) dTail2 ⋆ _) mS2)
            fsteps_straight
            exact hJ32 i 0#64 mS2 ⟨stS, arS, fun k0 => dArrL k0 ∨ dSlotS k0 ∨ dTail2 k0,
              Or.inl rfl, hwfS, hExt0S, harS, hExtAr0S,
              rc_conserves_rhs_iff hCons0S (fun k0 => ⟨fun h => by
                  rcases h with (h | h) | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inr h)
                  · exact Or.inr (Or.inl h),
                fun h => by
                  rcases h with h | h | h
                  · exact Or.inl (Or.inl h)
                  · exact Or.inr h
                  · exact Or.inl (Or.inr h)⟩),
              fun h => absurd h (by decide), fun _ => fperm% hAnyAll⟩
      · intro _ hJ; fsteps_straight
        exact hJ 0#64 mF ⟨wsF, Nat.zero_le _, rfl, by simp, fperm% hmFl⟩
    · rintro rfl _ _ hmF
      have hctxF := qqbarCtxPtrs_pack h1L h2L h3L (fperm% hmF :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (8 * plen + 80 * found.toNat))) ⋆
         BiPool.At poolPtr stL ⋆ FlintArenaAt arenaPtr arL ⋆
         region (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
           (scrCap - (8 * plen + 80 * found.toNat)) ⋆ _) mF)
      have hSl0 := rc_withDom_iff (fun k0 => (hdSlotEq k0).symm) (rc_qqbarEmptySlot_to_slot
        (fperm% hctxF :
          (WithDom (FmpzPolyBufAt slotPtr 0 []) (inRange slotPtr 24) ⋆
            AcbSlot (slotPtr + 24#64) ⋆ _) mF))
      have hEbToSl : ∀ m0, AcbArrayAt stL ebuf encs m0 → AcbSlotsAt ebuf found.toNat m0 :=
        fun _ ha => henL ▸ acbArrayAt_to_slots ha
      fsep_apply [hEbToSl, rc_optIvTail_to_slots hivLeCap] at hSl0
      have hAnyAll := rc_withDom_iff (fun k0 => (hdRL k0).symm)
        (rc_qqbarIsoSlotHdr_to_anySlots hrpL hkCap (fperm% hSl0 :
          (WithDom (QqbarIsoArrayAt stL rootsPtr rPre) dArrL ⋆
           WithDom (QqbarSlot slotPtr) dSlot ⋆
           WithDom (QqbarHdrSlotsAt (slotPtr + 104#64) (cap - k.toNat - 1)) dTail2 ⋆ _) mF))
      fguard; fsteps_straight
      exact hJ32 iL 0#64 mF ⟨stL, arL, dRootsL, Or.inl rfl, hwfL, hExt0L,
        harL, hExtAr0L, hCons0L, fun h => absurd h (by decide), fun _ => fperm% hAnyAll⟩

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
    · rintro _ mEx ⟨stE, arE, dRootsE, hwfE, hExt0E, harE, hExtAr0E, hCons0E, hEOk, hEFl⟩
      have hConsOpt := rc_conserves_optDom hCons0E hrtNe
      rcases hokL01 with rfl | rfl
      · have hmE0 := hEFl rfl
        have hArbE := qqbarCtxPtrs_to_arbCtx (fperm% hmE0 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE _ _ ⋆ _) mEx)
        obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
          (fperm% hArbE : (ArbCtxPtrs arbPtr poolPtr stE _ _ ⋆ region scrPtr _ ⋆ _) mEx)
        fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩
        fsteps_straight; dsimp only [Arg.val]
        generalize storeMem (storeMem mEx i64 (arbPtr + 8#64) scrPtr) i64
          (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mExR at hmR ⊢
        have hctxR := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
        refine wp_join_vars1 (fun ret mRet => ret = qqbarErrCount ∧ mExR = mRet)
          (fun _ _ _ ⟨hEq, hM⟩ => by
            subst hEq; subst hM; fsteps_straight
            exact (hQ qqbarErrCount stE arE dRootsE mExR hwfE hExt0E harE hExtAr0E hConsOpt).2 rfl
              (by unfold OptQqbarAnySlotsAt; simp only [hrtNe, ↓reduceIte]; exact fperm% hctxR))
          (fun _ hJ34 => by fguard; fsteps_straight; exact hJ34 qqbarErrCount mExR ⟨rfl, rfl⟩)
      · obtain ⟨rAll, hrAllL, hrAllM, hmE1⟩ := hEOk rfl
        have hArbE := qqbarCtxPtrs_to_arbCtx (fperm% hmE1 :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE arE _ _ ⋆ _) mEx)
        obtain ⟨hs1, hs2, hmR⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
          (fperm% hArbE : (ArbCtxPtrs arbPtr poolPtr stE _ _ ⋆ region scrPtr _ ⋆ _) mEx)
        fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩
        fsteps_straight; dsimp only [Arg.val]
        generalize storeMem (storeMem mEx i64 (arbPtr + 8#64) scrPtr) i64
          (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mExR at hmR ⊢
        have hctxR := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
        have hCert := rc_dfs_to_realRootCert hPsfNe hPsfNorm hPsfLeP hSimpPsf hEquivPsf
          (by omega) (by omega) hrAllM (by omega)
          (fun idx hidx => by
            have h := hEach idx (by omega)
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
          hAsc hComp
        refine wp_join_vars1 (fun ret mRet => ret = found ∧ mRet = mExR)
          (fun ret mRet _ ⟨hEq, hM⟩ => by
            rw [hEq, hM]; fsteps_straight
            exact (hQ found stE arE dRootsE mExR hwfE hExt0E harE hExtAr0E hConsOpt).1
              hfOk rAll ivals hPne hrAllL hivL (by omega) hCert
              (by
                unfold OptQqbarIsoTailAt; simp only [hrtNe, ↓reduceIte]
                rw [hrAllL]; exact fperm% hctxR))
          (fun _ hJ34 => by fguard; fsteps_straight; exact hJ34 found mExR ⟨rfl, rfl⟩)
    · intro _ hJ30
      have hfit1 : plen < 2 ^ 58 := by omega
      have hfit2 : 80 * found.toNat ≤ 2 ^ 64 := by omega
      have hfit3 : 8 * plen + 80 * found.toNat ≤ 2 ^ 64 := by omega
      fguard_split hkLt hkGe
      · fguard_split hokLNz hokLZ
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
          obtain ⟨dArrL, dTailL, hm1, hdRL⟩ := rc_withDom_sep_split (fperm% hmL1 :
            (WithDom (QqbarIsoArrayAt stL rootsPtr rPre ⋆
              QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat))
                (cap - k.toNat)) dRootsL ⋆ _) mL)
          obtain ⟨dSlot, dTail2, hdTL, hm2⟩ := rc_qqbarHdrSlotsAt_split_one (by omega)
            (fperm% hm1 : (WithDom (QqbarHdrSlotsAt (rootsPtr + BitVec.ofNat 64 (104 * k.toNat))
              (cap - k.toNat)) dTailL ⋆ _) mL)
          let slotPtr : BitVec 64 := rootsPtr + BitVec.ofNat 64 (104 * k.toNat)
          obtain ⟨mSl, mRestSl, huSl, hdSl, ⟨hHdrSl, hdomSl⟩, hRestSl⟩ := sep_iff.mp
            (fperm% hm2 : (WithDom (QqbarHdrSlot slotPtr) dSlot ⋆ _) mL)
          fsteps_straight; rw [hk104]
          refine wp_call_spec hQqbarInit ?_; dsimp only [vals, Arg.val]
          refine ⟨_, sep_iff.mpr ⟨mSl, mRestSl, huSl, hdSl, hHdrSl, hRestSl⟩, fun mIn hmIn => ?_⟩
          have hdSlotEq : ∀ k0, dSlot k0 ↔ inRange slotPtr 24 k0 ∨
              inRange (slotPtr + 24#64) 80 k0 := by
            obtain ⟨ma, mb, hua, _, ⟨w0, w1, w2, hH⟩, hAcb⟩ := sep_iff.mp hHdrSl
            have hHr : region slotPtr 24 ma := rc_cells3_to_region24 hH
            have hAr : region (slotPtr + 24#64) 80 mb := q_acbSlot_to_region80 hAcb
            intro k0; rw [← hdomSl k0, ← hua, union_eq, mem_union_iff,
              region_to_memDom (by decide) hHr k0, region_to_memDom (by decide) hAr k0]
          have hmBuf := rc_qqbarEmptySlot_to_buf hmIn
          exact rc_roots_elem_init_wp hAcbSet hFitLen hSimplify hcapLt hdegCap hPsfNorm
            hPsfNe hPsfLeP hplenEq hdegEq hplenBv hwsL hivL henL hrsL hfLeDeg hkNat hk104
            hk80 hrpL hrpM hEach hdenPbL hwfL hExt0L harL hExtAr0L hCons0L
            (fun k0 => by rw [hdRL k0, hdTL k0]) hdSlotEq (fperm% hmBuf) hBackK
        · have hMg := rc_collapse_pbuf_ebuf hwsL hpbufEq hebufEq hfit1 hfit2 hfit3
            (fperm% (hFlL hokLZ) : (array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆ _) mL)
          fsteps_straight
          exact hJ30 mL ⟨stL, arL, dRootsL, hwfL, hExt0L, harL, hExtAr0L, hCons0L,
            fun h1 => absurd (h1.symm.trans hokLZ) (by decide), fun _ => fperm% hMg⟩
      · have hkEq : k.toNat = found.toNat := by omega
        fsteps_straight
        rcases hokL01 with rfl | rfl
        · have hMg := rc_collapse_pbuf_ebuf hwsL hpbufEq hebufEq hfit1 hfit2 hfit3
            (fperm% (hFlL rfl) : (array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆ _) mL)
          exact hJ30 mL ⟨stL, arL, dRootsL, hwfL, hExt0L, harL, hExtAr0L, hCons0L,
            fun h => absurd h (by decide), fun _ => fperm% hMg⟩
        · obtain ⟨rPre, hrpL, hrpM, _, hmL1⟩ := hOkL rfl
          rw [hkEq, List.take_of_length_le (by omega)] at hrpM; rw [hkEq] at hmL1
          have hEbToSl : ∀ m0, AcbArrayAt stL ebuf encs m0 → AcbSlotsAt ebuf found.toNat m0 :=
            fun _ ha => henL ▸ acbArrayAt_to_slots ha
          fsep_apply [hEbToSl] at hmL1
          have hMg := rc_collapse_pbuf_ebuf hwsL hpbufEq hebufEq hfit1 hfit2 hfit3
            (fperm% hmL1 : (array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆ _) mL)
          exact hJ30 mL ⟨stL, arL, dRootsL, hwfL, hExt0L, harL, hExtAr0L, hCons0L,
            fun _ => ⟨rPre, by omega, hrpM, fperm% hMg⟩, fun h => absurd h (by decide)⟩
  · intro _ hJ; fsteps_straight
    exact hJ j 1#64 0#64 mR0 ⟨st7, ar, dRoots, Or.inr rfl, Nat.zero_le _,
      hwf7, hExt07, har, ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dRoots,
      fun _ => ⟨[], rfl, rfl, hdenPb, by
        simp only [QqbarIsoArrayAt, Nat.mul_zero, Nat.sub_zero,
          show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
        have hEmp := sep_mono (P := WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots)
          (P' := WithDom (emp ⋆ QqbarHdrSlotsAt rootsPtr cap) dRoots)
          (fun _ ⟨h1, h2⟩ => ⟨fperm% h1, h2⟩)
          (fperm% hmRel : (WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆ _) mR0)
        exact fperm% hEmp⟩,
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
  have hrtNe : rootsPtr ≠ 0#64 := hrtNz
  have hivLeCap : ivals.length ≤ cap := by omega
  unfold OptQqbarHdrSlotsAt at hm8; simp only [hrtNe, ↓reduceIte] at hm8
  let restTail : Mem 64 → Prop :=
    MemDom dDead7 ⋆ MemDom (inRange tmpIv (32 * deg)) ⋆
    AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
    MemDom ar.retired ⋆ WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots ⋆
    OptQqbarIsoIntervalTailAt st7 ivalsPtr ivals cap ⋆ FmpqPolyAt st7 pPtr P ⋆ R
  let tailHeap : Mem 64 → Prop :=
    AcbArrayAt st7 tmpEnc encs ⋆
    WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ restTail
  have hm8T : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
      tailHeap) m8 := by dsimp only [tailHeap, restTail]; exact fperm% hm8
  obtain ⟨_, _, _, _, _, _, _, _, hPsfFlat8⟩ := fmpzPolyAtCap_unpack
    (withDom_elim (fperm% hm8 :
      (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆ _) m8))
  have hldPlen8 : loadVal m8 i64 (pSf + 8#64) = some (BitVec.ofNat 64 plen) := by
    rw [hplenEq]; exact loadVal_cell64 (fperm% hPsfFlat8)
  obtain ⟨_, _, _, hu8⟩ := qqbarCtxPtrs_unpack hm8T
  have hldS1 : loadVal m8 i64 (arbPtr + 8#64) = some scrPtr := loadVal_cell64 (fperm% hu8)
  have hldC1 : loadVal m8 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (fperm% hu8)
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
  fsteps_straight; refine ⟨scrPtr, hldS1, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 scrCap, hldC1, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 plen, hldPlen8, ?_⟩
  fsteps_straight
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by fperm hu8,
    fun pbuf m9 hpbRes => ?_⟩
  dsimp only; rw [halP8] at hpbRes
  have hPbU : ∃ u1 : Nat, u1 ≤ scrCap ∧ (pbuf ≠ 0#64 → u1 = 8 * plen ∧ pbuf = scrPtr) ∧
      (ArbCtxPtrs arbPtr poolPtr st7 (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
       region scrPtr u1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
       FlintArenaAt arenaPtr ar6 ⋆ tailHeap) m9 := by
    rcases hpbRes with ⟨h0, hm9⟩ | ⟨hEq, _, hle, hm9⟩
    · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (fperm% [AcbCtxPtrs] hm9 :
        (AcbCtxPtrs arbPtr poolPtr st7 scrPtr scrCap ⋆ _) m9)
      exact fperm% hA
    · refine ⟨8 * plen, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
      have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2 (fperm% [AcbCtxPtrs] hm9 :
        (AcbCtxPtrs arbPtr poolPtr st7 (scrPtr + BitVec.ofNat 64 (8 * plen))
          (scrCap - 8 * plen) ⋆ _) m9)
      exact fperm% hA
  obtain ⟨u1, hu1Le, hPbT, hm9⟩ := hPbU
  obtain ⟨h1_9, h2_9, h3_9, hAcb9⟩ := arbCtxPtrs_to_acbCtx (fperm% hm9 :
    (ArbCtxPtrs arbPtr poolPtr st7 (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m9)
  unfold AcbCtxPtrs at hAcb9
  fsteps_straight
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 u1, scrCap - u1, _, h1_9, h2_9, h3_9,
    by fperm hAcb9, fun ebuf m10 hebRes => ?_⟩
  dsimp only; rw [halF80] at hebRes
  have hEbU : ∃ u2 : Nat, u1 + u2 ≤ scrCap ∧
      (ebuf ≠ 0#64 → u2 = 80 * found.toNat ∧ ebuf = scrPtr + BitVec.ofNat 64 u1) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
        (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
       region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ tailHeap) m10 := by
    rcases hebRes with ⟨h0, hm10⟩ | ⟨hEq, _, hle, hm10⟩
    · refine ⟨0, by omega, fun h => absurd h0 h, ?_⟩
      simp only [Nat.add_zero, region_zero]
      have hpk := qqbarCtxPtrs_pack h1_9 h2_9 h3_9 (fperm% hm10 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 u1) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - u1)) ⋆ BiPool.At poolPtr st7 ⋆
         FlintArenaAt arenaPtr ar6 ⋆
         region (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m10)
      exact fperm% hpk
    · refine ⟨80 * found.toNat, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub :=
        arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + 80 * found.toNat ≤ scrCap)
      have hadd : scrPtr + BitVec.ofNat 64 u1 + BitVec.ofNat 64 (80 * found.toNat) =
          scrPtr + BitVec.ofNat 64 (u1 + 80 * found.toNat) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, show scrCap - u1 - 80 * found.toNat = scrCap - (u1 + 80 * found.toNat) by
        omega] at hm10
      have hctx := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (fperm% hm10 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + 80 * found.toNat)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + 80 * found.toNat))) ⋆
         BiPool.At poolPtr st7 ⋆ FlintArenaAt arenaPtr ar6 ⋆
         region (scrPtr + BitVec.ofNat 64 (u1 + 80 * found.toNat))
           (scrCap - (u1 + 80 * found.toNat)) ⋆ _) m10)
      exact fperm% hctx
  obtain ⟨u2, hu12Le, hEbT, hm10⟩ := hEbU
  refine wp_join0 (fun mF =>
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
      (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
     region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ tailHeap) mF) ?_ ?_
  · intro _ mF hmF
    have hM := region_merge_step (a := u1) (b := u2) (by omega)
      (fperm% hmF : (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ _) mF)
    have hArb := qqbarCtxPtrs_to_arbCtx (fperm% hM :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 _ _ ⋆ _) mF)
    obtain ⟨hs1, hs2, hmR1⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
      (fperm% hArb : (ArbCtxPtrs arbPtr poolPtr st7 _ _ ⋆ region scrPtr (u1 + u2) ⋆ _) mF)
    fsteps_straight; refine ⟨hs1, ?_⟩; fsteps_straight; refine ⟨hs2, ?_⟩
    fsteps_straight; dsimp only [Arg.val]
    generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
      (BitVec.ofNat 64 scrCap) = mR1 at hmR1 ⊢
    have hctxR1 := qqbarCtxPtrs_of_arbCtx (fperm% hmR1)
    dsimp only [tailHeap, restTail] at hctxR1
    have hToOpt : ∀ m0, WithDom (QqbarHdrSlotsAt rootsPtr cap) dRoots m0 →
        OptQqbarHdrSlotsAt rootsPtr cap dRoots m0 := fun _ h => by
      unfold OptQqbarHdrSlotsAt; simp only [hrtNe, ↓reduceIte]; exact h
    fsep_apply [hToOpt] at hctxR1
    obtain ⟨hsRel, hmRel⟩ := hReleaseSimple mR1 (fperm% hctxR1)
    refine ⟨hsRel, ?_⟩; fsteps_straight; dsimp only [Arg.val]
    generalize storeMem mR1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mRel at hmRel ⊢
    fsep_apply [rc_optHdrSlots_to_anySlots, rc_optIvTail_to_slots hivLeCap] at hmRel
    exact (hQ qqbarErrCount st7 ar dRoots mRel hwf7 hExt07 har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl (fperm% hmRel)
  · intro _ hJ16
    fguard_split hpb0 hpbNz; · fsteps_straight; exact hJ16 m10 hm10
    fguard_split heb0 hebNz; · fsteps_straight; exact hJ16 m10 hm10
    obtain ⟨rfl, hpbufEq⟩ := hPbT hpbNz
    obtain ⟨rfl, hebufEq⟩ := hEbT hebNz
    obtain ⟨wsPb0, hwsPbL, hmPb⟩ := rc_region_to_array64_sep plen pbuf (by omega)
      (by rw [hpbufEq]; exact fperm% hm10 : (region pbuf (8 * plen) ⋆ _) m10)
    have hEbSl := region_to_acbSlotsAt found.toNat ebuf (by omega)
      (by rw [hebufEq]; exact fperm% hmPb : (region ebuf (80 * found.toNat) ⋆ _) m10)
    refine wp_loop_vars1 (fun i => plen - i.toNat) (fun i mI =>
      ∃ wsPb : List (BitVec 64), i.toNat ≤ plen ∧ wsPb.length = plen ∧
        BigIntListDenotes st7 (wsPb.take i.toNat) (Psf.take i.toNat) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
          (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
          (scrCap - (8 * plen + 80 * found.toNat)) ⋆
         array64 pbuf wsPb ⋆ AcbSlotsAt ebuf found.toNat ⋆ tailHeap) mI) ?_ ?_
    · rintro _ i mI hBackI ⟨wsPb, hiLe, hwsL, hdenPb, hmI⟩
      fguard_split hilt hige
      · have hiNat : i.toNat < plen := by rw [hplenBv] at hilt; exact hilt
        have hi8 : i * 8 = BitVec.ofNat 64 (8 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hmIUnf := hmI; dsimp only [tailHeap] at hmIUnf
        obtain ⟨cP', hsP', tailP', _, hhsP', _, _, hdenP', hFlatI⟩ :=
          fmpzPolyAtCap_unpack (withDom_elim (fperm% hmIUnf :
            (WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
              _) mI))
        have hldCP' : loadVal mI i64 pSf = some cP' := loadVal_cell64 (fperm% hFlatI)
        have hiLt' : i.toNat < (hsP' ++ tailP').length := by simp [hhsP']; omega
        have hiLtH : i.toNat < hsP'.length := by omega
        have hldEl : loadVal mI i64 (cP' + BitVec.ofNat 64 (8 * i.toNat)) =
            some (hsP'[i.toNat]'hiLtH) := by
          have heq : (hsP' ++ tailP')[i.toNat]'hiLt' = hsP'[i.toNat]'hiLtH :=
            List.getElem_append_left hiLtH
          rw [← heq]; exact loadVal_array64 hiLt' (fperm% hFlatI)
        obtain ⟨hsSt, hmSt⟩ := store_array64 (hsP'[i.toNat]'hiLtH)
          (by omega : i.toNat < wsPb.length) (fperm% hmI : (array64 pbuf wsPb ⋆ _) mI)
        fsteps_straight; refine ⟨cP', hldCP', ?_⟩
        fsteps_straight; rw [hi8]; refine ⟨hsP'[i.toNat]'hiLtH, hldEl, ?_⟩
        fsteps_straight; refine ⟨hsSt, ?_⟩; fsteps_straight; dsimp only [Arg.val]
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
        have hcurD := BigIntListDenotes.getElem hdenP' i.toNat hiLtH (by omega)
        have hden' := rc_bigIntListDenotes_take_set (by omega) (by omega) hdenPb hcurD
        exact hBackI (i + 1#64) _ (by rw [hi1]; omega)
          ⟨wsPb.set i.toNat (hsP'[i.toNat]'hiLtH),
            by rw [hi1]; omega, by simp [hwsL], by rw [hi1]; exact hden', fperm% hmSt⟩
      · have hiEq : i.toNat = plen := by rw [hplenBv] at hige; omega
        rw [hiEq, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hdenPb
        dsimp only [tailHeap] at hmI
        refine wp_loop_vars1 (fun j => found.toNat - j.toNat) (fun j mJ =>
          j.toNat ≤ found.toNat ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6
            (scrPtr + BitVec.ofNat 64 (8 * plen + 80 * found.toNat))
            (scrCap - (8 * plen + 80 * found.toNat)) ⋆
           array64 pbuf wsPb ⋆
           AcbArrayAt st7 ebuf (encs.take j.toNat) ⋆
           AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * j.toNat)) (found.toNat - j.toNat) ⋆
           AcbArrayAt st7 tmpEnc encs ⋆
           WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
           restTail) mJ) ?_ ?_
        · rintro _ j mJ hBackJ ⟨hjLe, hmJ⟩
          fguard_split hjLt hjGe
          · have hjNat : j.toNat < found.toNat := hjLt
            have hjLtE : j.toNat < encs.length := by omega
            have hj80 : j * 80 = BitVec.ofNat 64 (80 * j.toNat) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (80 : BitVec 64).toNat = 80 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            have hsp := (acbArrayAt_split_at (st := st7) encs tmpEnc j.toNat hjLtE (m := mJ)).mp
              (fperm% hmJ)
            have hsl : AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * j.toNat)) (found.toNat - j.toNat) =
                (AcbSlot (ebuf + BitVec.ofNat 64 (80 * j.toNat)) ⋆
                 AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * (j.toNat + 1)))
                   (found.toNat - (j.toNat + 1))) := by
              have hn : found.toNat - j.toNat = (found.toNat - (j.toNat + 1)) + 1 := by omega
              conv => lhs; rw [hn]
              change AcbSlot (ebuf + BitVec.ofNat 64 (80 * j.toNat)) ⋆
                AcbSlotsAt (ebuf + BitVec.ofNat 64 (80 * j.toNat) + 80#64)
                  (found.toNat - (j.toNat + 1)) = _
              rw [BitVec.add_assoc, show (80#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl,
                ← BitVec.ofNat_add, show 80 * j.toNat + 80 = 80 * (j.toNat + 1) by omega]
            rw [hsl] at hsp
            fsteps_straight; rw [hj80]
            refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
            refine ⟨st7, encs[j.toNat]'hjLtE, _, hwf7, by fperm hsp, fun mJ' hmJ' => ?_⟩
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := q_bv64_add1_toNat (by omega)
            have hApp := (acbArrayAt_append_one (st := st7) (vs := encs.take j.toNat)
              (v := encs[j.toNat]'hjLtE) (p := ebuf) (m := mJ')).mp
              (by rw [List.length_take, Nat.min_eq_left (by omega)]; exact fperm% hmJ')
            rw [← List.take_succ_eq_append_getElem hjLtE] at hApp
            have hEncBack := (acbArrayAt_split_at (st := st7) encs tmpEnc j.toNat hjLtE
              (m := mJ')).mpr (fperm% hApp)
            fsteps_straight
            exact hBackJ (j + 1#64) mJ' (by rw [hj1]; omega)
              ⟨by rw [hj1]; omega, by rw [hj1]; exact fperm% hEncBack⟩
          · have hjEq : j.toNat = found.toNat := by omega
            rw [hjEq, Nat.sub_self, List.take_of_length_le (by omega)] at hmJ
            simp only [AcbSlotsAt] at hmJ
            dsimp only [restTail] at hmJ
            obtain ⟨hsRel, hmRel⟩ := rc_release_tmpEnc_frame hfLeDeg (by omega) henL har6
              hExtAr06 hCons7 (fperm% hmJ)
            fsteps_straight; refine ⟨hsRel, ?_⟩; dsimp only [Arg.val]
            generalize storeMem mJ i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mR0 at hmRel ⊢
            exact rc_roots_loop_wp hQqbarInit hAcbSet hFitLen hSimplify hcap58 hscrPos
              hscrFit hu12Le hpbufEq hebufEq hrtNe hPne hcapLt hdegCap hPsfNorm hPsfNe
              hSimpPsf hPsfLeP hplenEq hdegEq hplenBv hEquivPsf hwsL hdenPb hfOk hfLeDeg hivL
              henL hrsL hEach hAsc hComp hwf7 hExt07 har (fperm% hmRel) hQ
        · intro _ hJ; fsteps_straight
          exact hJ 0#64 mI ⟨Nat.zero_le _, by
            simp only [List.take_zero, AcbArrayAt, Nat.mul_zero, Nat.sub_zero,
              show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
            exact fperm% hmI⟩
    · intro _ hJ; fsteps_straight
      exact hJ 0#64 m10 ⟨wsPb0, Nat.zero_le _, hwsPbL, trivial, fperm% hEbSl⟩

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
  · intro _ m8 hm8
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
          (storeMem mX i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := fun mX hmX =>
      let ⟨hs, hm⟩ := rc_release_tmpEnc_frame hfLeDeg (by omega) henL har6 hExtAr06 hCons7
        (fperm% hmX)
      ⟨hs, fperm% hm⟩
    refine wp_join0 (fun mS => mS = m8 ∧ (rootsPtr = 0#64 ∨ found = 0#64)) ?_ ?_
    · rintro _ mS ⟨rfl, hRtOr0⟩
      obtain ⟨hsRel, hmRel⟩ := hReleaseSimple mS hm8
      fsteps_straight; refine ⟨hsRel, ?_⟩; fsteps_straight; dsimp only [Arg.val]
      rcases hRtOr0 with hrtZ | hf0
      · let witRoots : List (FmpzPoly × CComplex) := rs0.map (fun r => (Psf, (r, 0)))
        have hCert :=
          rc_dfs_to_realRootCert (roots := witRoots) hPsfNe hPsfNorm hPsfLeP hSimpPsf hEquivPsf
          (by omega) (by exact List.length_map _) (by rw [List.map_map]; rfl) (by omega)
          (fun i hi => by
            have h := hEach i (by omega)
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
          hAsc hComp
        unfold OptQqbarHdrSlotsAt at hmRel; simp only [hrtZ, ↓reduceIte] at hmRel
        exact (hQ found st7 ar dRoots _ hwf7 hExt07 har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
          hfOk witRoots ivals hPne (by simp [witRoots, hrsL]) hivL (by omega) hCert
          (by unfold OptQqbarIsoTailAt; simp only [hrtZ, ↓reduceIte]; exact fperm% hmRel)
      · subst hf0
        have hIvNil : ivals = [] := List.eq_nil_of_length_eq_zero (by simpa using hivL)
        have hRsNil : rs0 = [] := List.eq_nil_of_length_eq_zero (by simpa using hrsL)
        subst hIvNil; subst hRsNil
        have hCert :=
          rc_dfs_to_realRootCert (roots := []) hPsfNe hPsfNorm hPsfLeP hSimpPsf hEquivPsf
          rfl rfl rfl (Nat.zero_le _) (fun _ hi => absurd hi (by simp)) hAsc hComp
        fsep_apply [rc_optHdrSlots_to_nilTail (st := st7)] at hmRel
        exact (hQ 0#64 st7 ar dRoots _ hwf7 hExt07 har
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
          (by decide) [] [] hPne rfl rfl (Nat.zero_le _) hCert (fperm% hmRel)
    · intro _ hJ14
      fguard_split hrtNz hrtZ; rotate_left; · fsteps_straight; exact hJ14 m8 ⟨rfl, Or.inl hrtZ⟩
      fguard_split hfPos hfZ; rotate_left
      · fsteps_straight
        exact hJ14 m8 ⟨rfl, Or.inr (BitVec.eq_of_toNat_eq (by show found.toNat = 0; omega))⟩
      exact rc_roots_alloc_copy_wp hScrAlloc hQqbarInit hAcbSet hFitLen hSimplify
        hcap58 hscrPos hscrFit hrtNz hfPos hPne hcapLt hdegCap hPlenLt hPsfNorm
        hPsfNe hSimpPsf hPsfLeP hplenEq hdegEq hplenBv hEquivPsf hfOk hfLeDeg hivL henL
        hrsL hEach hAsc hComp hwf7 hExt07 har har6 hExtAr06 hCons7 hReleaseSimple
        (fperm% hm8) hQ
  · intro _ hJ10
    have hCollapseTmpIv : ∀ {mX : Mem 64} {PX : Mem 64 → Prop},
        (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
           PX) mX →
        (MemDom (inRange tmpIv (32 * deg)) ⋆ PX) mX := fun {mX PX} hmX => by
      have hIvToSl : ∀ m0, QqbarIsoIntervalArrayAt st7 tmpIv ivals m0 →
          QqbarIsoIntervalSlotsAt tmpIv found.toNat m0 :=
        fun _ ha => hivL ▸ qqbarIsoIntervalArrayAt_to_slots ha
      fsep_apply [hIvToSl] at hmX
      have hAll :=
        (qqbarIsoIntervalSlotsAt_append tmpIv found.toNat (deg - found.toNat) (m := mX)).mp
        (fperm% hmX)
      rw [show found.toNat + (deg - found.toNat) = deg by omega] at hAll
      have hR := qqbarIsoIntervalSlotsAt_to_region deg tmpIv (by omega) hAll
      exact sep_mono (P := region tmpIv (32 * deg)) (P' := MemDom (inRange tmpIv (32 * deg)))
        (fun _ hr => region_to_memDom (by omega) hr) hR
    fguard_split hivNz hivZ; rotate_left
    · have hivEq : ivalsPtr = 0#64 := hivZ
      unfold OptQqbarIsoIntervalSlotsAt at hm7; simp only [hivEq, ↓reduceIte] at hm7
      have hM := hCollapseTmpIv (fperm% hm7 :
        (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
         QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
           _) m7)
      fsteps_straight
      exact hJ10 m7 (by
        unfold OptQqbarIsoIntervalTailAt; simp only [hivEq, ↓reduceIte]; exact fperm% hM)
    have hivNe : ivalsPtr ≠ 0#64 := hivNz
    unfold OptQqbarIsoIntervalSlotsAt at hm7; simp only [hivNe, ↓reduceIte] at hm7
    let ivRest : Mem 64 → Prop :=
      QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st7 ar6 scrPtr scrCap ⋆
      MemDom dDead7 ⋆
      QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat) ⋆
      AcbArrayAt st7 tmpEnc encs ⋆
      AcbSlotsAt (tmpEnc + BitVec.ofNat 64 (80 * found.toNat)) (deg - found.toNat) ⋆
      MemDom ar.retired ⋆
      WithDom (FmpzPolyAtCap st7 pSf Psf P.length) (inRange pSf (24 + 8 * P.length)) ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ FmpqPolyAt st7 pPtr P ⋆ R
    refine wp_loop_vars1 (fun k => found.toNat - k.toNat) (fun k mK =>
      k.toNat ≤ found.toNat ∧
      (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
       QqbarIsoIntervalArrayAt st7 ivalsPtr (ivals.take k.toNat) ⋆
       QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) (cap - k.toNat) ⋆
       ivRest) mK) ?_ ?_
    · rintro _ k mK hBackK ⟨hkLe, hmK⟩
      fguard_split hkLt hkGe
      · have hkNat : k.toNat < found.toNat := hkLt
        have hkLtIv : k.toNat < ivals.length := by omega
        have hk32 : k * 32 = BitVec.ofNat 64 (32 * k.toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (32 : BitVec 64).toNat = 32 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hsp := (qqbarIsoIntervalArrayAt_split_at (st := st7) ivals tmpIv k.toNat hkLtIv
          (m := mK)).mp (fperm% hmK)
        unfold QqbarIsoIntervalAt at hsp
        have hsl : QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat))
            (cap - k.toNat) =
            ((BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) ⋆
              BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64)) ⋆
             QqbarIsoIntervalSlotsAt (ivalsPtr + BitVec.ofNat 64 (32 * (k.toNat + 1)))
               (cap - (k.toNat + 1))) := by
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
          (fperm% hsp : (BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) ⋆
            BigRat.AtRat st7 (tmpIv + BitVec.ofNat 64 (32 * k.toNat)) (ivals[k.toNat]'hkLtIv).1 ⋆
            _) mK)
        fsteps_straight; rw [hk32]; refine ⟨hnL, hlLn, ?_⟩
        fsteps_straight; refine ⟨hsL1, ?_⟩
        fsteps_straight; rw [hk32]; refine ⟨hdL, hlLd, ?_⟩
        fsteps_straight; refine ⟨hsL2, ?_⟩
        fsteps_straight; dsimp only [Arg.val]
        generalize storeMem (storeMem mK i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat)) hnL)
          i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 8#64) hdL = mK1 at hmC1 ⊢
        obtain ⟨hnH, hdH, hlHn, hsH1, hlHd, hsH2, hmC2⟩ := rc_copy_bigRat_slot
          (fperm% hmC1 : (BigRat.Slot (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64) ⋆
            BigRat.AtRat st7 (tmpIv + BitVec.ofNat 64 (32 * k.toNat) + 16#64)
              (ivals[k.toNat]'hkLtIv).2 ⋆ _) mK1)
        have ha24t : tmpIv + BitVec.ofNat 64 (32 * k.toNat) + 16#64 + 8#64 =
            tmpIv + BitVec.ofNat 64 (32 * k.toNat) + 24#64 := by rw [BitVec.add_assoc]; rfl
        have ha24o : ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64 + 8#64 =
            ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 24#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha24t] at hlHd; rw [ha24o] at hsH2 hmC2
        rw [hk32]; refine ⟨hnH, hlHn, ?_⟩
        fsteps_straight; refine ⟨hsH1, ?_⟩
        fsteps_straight; rw [hk32]; refine ⟨hdH, hlHd, ?_⟩
        fsteps_straight; refine ⟨hsH2, ?_⟩
        fsteps_straight; dsimp only [Arg.val]
        generalize storeMem (storeMem mK1 i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 16#64)
          hnH) i64 (ivalsPtr + BitVec.ofNat 64 (32 * k.toNat) + 24#64) hdH = mK2 at hmC2 ⊢
        have hk1 : (k + 1#64).toNat = k.toNat + 1 := q_bv64_add1_toNat (by omega)
        have hTmpBack := (qqbarIsoIntervalArrayAt_split_at (st := st7) ivals tmpIv k.toNat hkLtIv
          (m := mK2)).mpr (fperm% [QqbarIsoIntervalAt] hmC2)
        have hOutApp := (qqbarIsoIntervalArrayAt_append_one (st := st7) (ivs := ivals.take k.toNat)
          (iv := ivals[k.toNat]'hkLtIv) (p := ivalsPtr) (m := mK2)).mp
          (by rw [List.length_take, Nat.min_eq_left (by omega)]
              exact fperm% [QqbarIsoIntervalAt] hTmpBack)
        rw [← List.take_succ_eq_append_getElem hkLtIv] at hOutApp
        exact hBackK (k + 1#64) mK2 (by rw [hk1]; omega)
          ⟨by rw [hk1]; omega, by rw [hk1]; exact fperm% hOutApp⟩
      · have hkEq : k.toNat = found.toNat := by omega
        rw [hkEq, List.take_of_length_le (by omega)] at hmK
        dsimp only [ivRest] at hmK
        have hM := hCollapseTmpIv (fperm% hmK :
          (QqbarIsoIntervalArrayAt st7 tmpIv ivals ⋆
           QqbarIsoIntervalSlotsAt (tmpIv + BitVec.ofNat 64 (32 * found.toNat)) (deg - found.toNat)
             ⋆ _) mK)
        fsteps_straight
        exact hJ10 mK (by
          unfold OptQqbarIsoIntervalTailAt; simp only [hivNe, ↓reduceIte]
          rw [hivL]; exact fperm% hM)
    · intro _ hJ; fsteps_straight
      exact hJ 0#64 m7 ⟨Nat.zero_le _, by
        simp only [List.take_zero, QqbarIsoIntervalArrayAt, Nat.mul_zero, Nat.sub_zero,
          show (0#64 : BitVec 64).toNat = 0 from rfl, BitVec.add_zero]
        dsimp only [ivRest]; exact fperm% hm7⟩

end

end LeanQbe.T.Examples.Flint.Proofs
