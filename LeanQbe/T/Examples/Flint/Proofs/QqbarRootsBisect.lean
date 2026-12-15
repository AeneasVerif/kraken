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
# Exact Real Bisection & Enclosure Refinement WP Proof (`Proofs/QqbarRootsBisect.lean`)

Verified FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for:
- Fn 9: `qqbar_bisect_refine_real` (strictly shrinks `(lo0, hi0)` inward, certifies IVT sign
  change `evalZPoly P lo' * evalZPoly P hi' < 0`, unique root `r ∈ (lo', hi')`, and refined
  isolating `AcbAt` enclosure).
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
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

/-! ## Private Region Carve, BigRat Copy, & Math Helpers -/

private theorem qb_region96_to_bigRatSlots6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆ R) m := by
  have h1 := region_to_bigRatSlotsAtR 6 p (by decide) (fperm% hm : (region p (16 * 6) ⋆ R) m)
  simp only [BigRatSlotsAt] at h1
  exact fperm!% h1

private theorem qb_bigRatSlots6_to_region96 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆ R) m) :
    (region p 96 ⋆ R) m :=
  bigRatSlotsAt_to_regionR 6 p (by decide) (by simp only [BigRatSlotsAt]; exact fperm!% hm)

private theorem qb_region80_to_arbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (80 : Nat) = 40 + 40 from rfl, region_split (by omega)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region40_to_arbSlot ha, q_region40_to_arbSlot hb⟩, h2⟩
  exact fperm% h12

private theorem qb_arbSlots2_to_region80 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 80 m1 := by
    rw [show (80 : Nat) = 40 + 40 from rfl, region_split (by omega)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_arbSlot_to_region40 ha, q_arbSlot_to_region40 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem qb_region160_to_acbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 160 ⋆ R) m) : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (160 : Nat) = 80 + 80 from rfl, region_split (by omega)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region80_to_acbSlot ha, q_region80_to_acbSlot hb⟩, h2⟩
  exact fperm% h12

private theorem qb_acbSlots2_to_region160 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m) : (region p 160 ⋆ R) m := by
  have h0 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m := fperm% hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 160 m1 := by
    rw [show (160 : Nat) = 80 + 80 from rfl, region_split (by omega)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_acbSlot_to_region80 ha, q_acbSlot_to_region80 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem qb_copy_bigRat_slot {st : PoolState} {dst src : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot dst ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      storeOk m i64 dst ∧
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

private theorem qb_copy_bigRat_over {st : PoolState} {dst src : BitVec 64} {qOld qNew : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st dst qOld ⋆ BigRat.AtRat st src qNew ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      storeOk m i64 dst ∧
      loadVal (storeMem m i64 dst hn) i64 (src + 8#64) = some hd ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst qNew ⋆ BigRat.Slot src ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  fsep_apply [q_bigRatAtRat_to_slot (p := dst)] at hm
  obtain ⟨hn, hd, h1, h2, h3, h4, h5⟩ := qb_copy_bigRat_slot (fperm% hm)
  fsep_apply [q_bigRatAtRat_to_slot (p := src)] at h5
  exact ⟨hn, hd, h1, h2, h3, h4, fperm% h5⟩

private theorem qb_br_mono {st st' : PoolState} {p : BitVec 64} {q : Rat}
    {m : Mem 64} (hExt : st.Extends st') (h : BigRat.AtRat st p q m) :
    BigRat.AtRat st' p q m := BigRat.At.mono hExt h

private theorem qb_sgn_opp_mul_neg {P : FmpzPoly} {a b : Rat}
    (ha : zPolySgnRat P a = -1 ∨ zPolySgnRat P a = 1)
    (hb : zPolySgnRat P b = -1 ∨ zPolySgnRat P b = 1)
    (hne : zPolySgnRat P a ≠ zPolySgnRat P b) :
    evalZPoly P a * evalZPoly P b < 0 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hne
  · have h1 := (zPolySgnRat_neg_iff P a).mp ha
    have h2 := (zPolySgnRat_pos_iff P b).mp hb
    have h3 : (0 : Rat) < (-evalZPoly P a) * evalZPoly P b := Rat.mul_pos (by grind) h2
    grind
  · have h1 := (zPolySgnRat_pos_iff P a).mp ha
    have h2 := (zPolySgnRat_neg_iff P b).mp hb
    have h3 : (0 : Rat) < evalZPoly P a * (-evalZPoly P b) := Rat.mul_pos h1 (by grind)
    grind
  · exact absurd (ha.trans hb.symm) hne

private theorem qb_sgn_cases (P : FmpzPoly) (x : Rat) :
    zPolySgnRat P x = -1 ∨ zPolySgnRat P x = 0 ∨ zPolySgnRat P x = 1 := by
  unfold zPolySgnRat
  by_cases h1 : evalZPoly P x < 0
  · simp [h1]
  · by_cases h2 : 0 < evalZPoly P x
    · simp [h1, h2]
    · simp [h1, h2]

private theorem qb_sgn_eq_of_bv64 {P : FmpzPoly} {x : Rat} {s : Int}
    (hs : s = -1 ∨ s = 1) (h : BitVec.ofInt 64 (zPolySgnRat P x) = BitVec.ofInt 64 s) :
    zPolySgnRat P x = s := by
  rcases qb_sgn_cases P x with h1 | h1 | h1 <;> rcases hs with h2 | h2 <;>
    subst h2 <;> rw [h1] at h ⊢ <;> first | rfl | exact absurd h (by decide)

private theorem qb_sgn_nonzero_of_bv64 {P : FmpzPoly} {x : Rat}
    (h : BitVec.ofInt 64 (zPolySgnRat P x) ≠ 0#64) :
    zPolySgnRat P x = -1 ∨ zPolySgnRat P x = 1 := by
  rcases qb_sgn_cases P x with h1 | h1 | h1
  · exact Or.inl h1
  · rw [h1] at h; exact absurd rfl h
  · exact Or.inr h1

private theorem qb_sgn_zero_of_bv64 {P : FmpzPoly} {x : Rat}
    (h : BitVec.ofInt 64 (zPolySgnRat P x) = 0#64) :
    evalZPoly P x = 0 := by
  apply (zPolySgnRat_zero_iff P x).mp
  rcases qb_sgn_cases P x with h1 | h1 | h1
  · rw [h1] at h; exact absurd h (by decide)
  · exact h1
  · rw [h1] at h; exact absurd h (by decide)

private theorem qb_eval_sgn_ctx_call {rs : List Ty} {Γ : Env}
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr tmpPtr pSfPtr xPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {P : FmpzPoly} {allocP : Nat}
    {dP : BitVec 64 → Prop} {x : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.Slot tmpPtr ⋆ WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆
      BigRat.AtRat st xPtr x ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      st'.Wf → st.Extends st' →
      (rc = BitVec.ofInt 64 (-2) ∨ rc = BitVec.ofInt 64 (zPolySgnRat P x)) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot tmpPtr ⋆ WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆
        BigRat.AtRat st' xPtr x ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn"
      (Arg.var poolPtr, Arg.var tmpPtr, Arg.var pSfPtr, Arg.var xPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm)
  refine wp_call_spec hEvalSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, P, allocP, dP, x, _, hwf, fperm% hu, fun rc st' m' hwf' hExt' hres hm' => ?_⟩
  have hctx := qqbarCtxPtrs_pack h1 h2 h3 (fperm% hm' :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
     FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' hwf' hExt' hres (fperm% hctx)

private theorem qb_br_mid_ctx_disj_call {rs : List Ty} {Γ : Env}
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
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
        BigRat.AtRat st' outPtr ((qa + qb) / 2) ⋆ BigRat.AtRat st' aPtr qa ⋆
        BigRat.AtRat st' bPtr qb ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 → (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.Slot outPtr ⋆ BigRat.AtRat st' aPtr qa ⋆ BigRat.AtRat st' bPtr qb ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_br_mid"
      (Arg.var poolPtr, Arg.var outPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm)
  obtain ⟨hne1, hne2, hne3, hPre⟩ := rootsBigRatBinPre_disj (fperm% hu :
    (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  refine wp_call_spec hBrMid ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, fperm% hPre, fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (fperm% hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (fperm% hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (fperm% hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (fperm% hctx)

private theorem qb_pull_ctx_call {rs : List Ty} {Γ : Env}
    (hPull : Γ.Has "qqbar_pull_endpoint" qqbarPullEndpointSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr endpPtr otherPtr pSfPtr sgnEnd : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState} {qe qo : Rat} {P : FmpzPoly}
    {allocP : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hsgn : sgnEnd = BitVec.ofInt 64 (-1) ∨ sgnEnd = 1#64)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      BigRat.AtRat st endpPtr qe ⋆ BigRat.AtRat st otherPtr qo ⋆
      BigRat.Slot (otherPtr + 16#64) ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
      WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m)
    (hK : ∀ (pulled : BitVec 64) (st' : PoolState) (qe' : Rat) (m' : Mem 64),
      (pulled = 0#64 ∨ pulled = 1#64) → st'.Wf → st.Extends st' →
      (pulled = 1#64 → (qe < qo → qe < qe' ∧ qe' < qo) ∧ (qo < qe → qo < qe' ∧ qe' < qe) ∧
        BitVec.ofInt 64 (zPolySgnRat P qe') = sgnEnd) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        BigRat.AtRat st' endpPtr qe' ⋆ BigRat.AtRat st' otherPtr qo ⋆
        BigRat.Slot (otherPtr + 16#64) ⋆ BigRat.Slot (otherPtr + 32#64) ⋆
        WithDom (FmpzPolyAtCap st' pSfPtr P allocP) dP ⋆ R) m' →
        wp Γ Q X (k (pulled, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_pull_endpoint"
      (Arg.var poolPtr, Arg.var endpPtr, Arg.var otherPtr, Arg.var pSfPtr, Arg.var sgnEnd,
        ()) k) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (fperm% hm)
  refine wp_call_spec hPull ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qe, qo, P, allocP, dP, _, hwf, hsgn, fperm% hu,
    fun rc st' qe' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hlt hgt hsgn' hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (fperm% hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact hK 1#64 st' qe' m' h01 hwf' hExt' (fun _ => ⟨hlt, hgt, hsgn'⟩) (fperm% hctx)
  · rintro rfl hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (fperm% hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact hK 0#64 st' qe m' h01 hwf' hExt' (fun h => by cases h) (fperm% hctx)

/-! ## Shared Bisection Loop & Exit Invariants -/

private def QbBrkInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr
    pSfPtr rw aw zw : BitVec 64) (scrCap allocP : Nat) (st : PoolState) (ar : ArenaState)
    (lo0 hi0 : Rat) (P : FmpzPoly) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (ok : BitVec 64) (mBrk : Mem 64) : Prop :=
  ∃ (stB : PoolState) (loB hiB : Rat),
    (ok = 0#64 ∨ ok = 1#64) ∧ stB.Wf ∧ st.Extends stB ∧
    (ok = 1#64 → ∃ zw0 : AcbVal,
      P ≠ [] ∧ lo0 < loB ∧ loB < hiB ∧ hiB < hi0 ∧
      evalZPoly P loB * evalZPoly P hiB < 0 ∧
      (∃ r : CReal, CReal.ofRat loB < r ∧ r < CReal.ofRat hiB ∧
        evalZPolyC P (r, 0) = (0, 0) ∧
        (∀ r2 : CReal, CReal.ofRat loB ≤ r2 → r2 ≤ CReal.ofRat hiB →
          evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
        zw0.contains (r, 0) ∧
        (∀ w : CComplex, zw0.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar
        (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
       BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbAt stB zw zw0 ⋆ AcbSlot (zw + 80#64) ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat stB loPtr loB ⋆ BigRat.AtRat stB hiPtr hiB ⋆
       WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆ R) mBrk) ∧
    (ok = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar
        (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
       BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat stB loPtr loB ⋆ BigRat.AtRat stB hiPtr hiB ⋆
       WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆ R) mBrk)

private def QbOuterInv (ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr
    pSfPtr : BitVec 64) (scrCap allocP u1 u2 u3 : Nat) (st : PoolState) (ar : ArenaState)
    (lo0 hi0 : Rat) (P : FmpzPoly) (dP : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (ok : BitVec 64) (mF : Mem 64) : Prop :=
  ∃ (stF : PoolState), (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
    (ok = 1#64 → ∃ (lo' hi' : Rat) (enc : AcbVal),
      P ≠ [] ∧ lo0 < lo' ∧ lo' < hi' ∧ hi' < hi0 ∧ evalZPoly P lo' * evalZPoly P hi' < 0 ∧
      (∃ r : CReal, CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' ∧ evalZPolyC P (r, 0) = (0, 0) ∧
        (∀ r2 : CReal, CReal.ofRat lo' ≤ r2 → r2 ≤ CReal.ofRat hi' →
          evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
        enc.contains (r, 0) ∧
        (∀ w : CComplex, enc.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
        (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆
       region scrPtr (u1 + u2 + u3) ⋆ AcbAt stF encOutPtr enc ⋆
       BigRat.AtRat stF loPtr lo' ⋆ BigRat.AtRat stF hiPtr hi' ⋆
       WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF) ∧
    (ok = 0#64 →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
        (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆
       region scrPtr (u1 + u2 + u3) ⋆ AcbSlot encOutPtr ⋆
       BigRat.Slot loPtr ⋆ BigRat.Slot hiPtr ⋆
       WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF)

/-! ## Fn 9: `qqbar_bisect_refine_real` -/

private noncomputable def qbBisectStepExpr {rs : List Ty}
    (poolPtr arbPtr loPtr hiPtr pSfPtr rw zw slo round wpPrec : BitVec 64)
    (JBrk : Cont [i64, i64]) (JBack : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_br_mid" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var loPtr, Arg.var hiPtr, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var round, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn" (Arg.var poolPtr, Arg.var rw, Arg.var pSfPtr,
    Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 2, ()) } fun p_1 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_1.fst, ()) } fun p_2 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var p_2.fst, ()) } fun p_3 =>
    Expr.jnz (Arg.var p_3.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var round, ()))
    (Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var round, Arg.imm 1,
      ()) } fun p => Expr.jump JBack (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_4 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var p_4.fst, ()) } fun p_5 => Expr.jnz (Arg.var p_5.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 4, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_6.fst, Arg.imm 16,
      ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_7.fst,
      ()) } fun p_8 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_br_mid" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var loPtr, Arg.var p_8.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var round, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 5, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 16,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 3, ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_9.fst, Arg.imm 16,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_10.fst,
      ()) } fun p_11 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_br_mid" (Arg.var poolPtr,
    Arg.var p.fst, Arg.var p_11.fst, Arg.var hiPtr, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var round, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 4, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.store (Arg.var ld) (Arg.var loPtr) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 4, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var loPtr, Arg.imm 8,
      ()) } fun p => Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 5, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.store (Arg.var ld) (Arg.var hiPtr) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 5, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hiPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ())))))))
    (Expr.group (sig := [[]]) (fun _Js_1 => Blocks.cons (fun _p =>
    Expr.jump Js.fst ()) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var slo, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.store (Arg.var ld) (Arg.var loPtr) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var loPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ()))) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld =>
    Expr.store (Arg.var ld) (Arg.var hiPtr) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 3, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p => Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hiPtr, Arg.imm 8,
      ()) } fun p =>
    Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.jump Js.fst ()))))))) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_poly_deriv_acb" (Arg.var arbPtr, Arg.var p.fst,
    Arg.var pSfPtr, Arg.var zw, Arg.var wpPrec, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p.fst,
      ()) } fun p =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "acb_contains_zero" (Arg.var poolPtr,
    Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump JBrk (Arg.imm 1, Arg.var round, ()))
    (Expr.jump Js.fst ())) (Expr.jump Js.fst ())

private theorem qb_bisect_step_mid_wp {rs : List Ty} {Γ : Env}
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hEvalDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hContainsZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr rw aw zw
      slo round wpPrec : BitVec 64}
    {scrCap allocP : Nat} {st stC : PoolState} {ar : ArenaState}
    {lo0 hi0 qLo qHi : Rat} {P : FmpzPoly} {vLo vHi vHull : ArbVal}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {mZ : Mem 64}
    {Q : Post rs} {X : XPost}
    {JBrk : Cont [i64, i64]} {JBack : Cont [i64]}
    (hwfC : stC.Wf) (hExt0C : st.Extends stC) (hroundLt80 : round.toNat < 80)
    (hlo0L : lo0 < qLo) (hloHiL : qLo < qHi) (hhiHi0L : qHi < hi0)
    (hsloInt : zPolySgnRat P lo0 = -1 ∨ zPolySgnRat P lo0 = 1)
    (hshiInt : zPolySgnRat P hi0 = -1 ∨ zPolySgnRat P hi0 = 1)
    (hsloEq : slo = BitVec.ofInt 64 (zPolySgnRat P lo0))
    (hsgnOpp : zPolySgnRat P lo0 ≠ zPolySgnRat P hi0)
    (hbrInv : (zPolySgnRat P qLo = zPolySgnRat P lo0 ∧ zPolySgnRat P qHi = zPolySgnRat P hi0) ∨
      evalZPoly P ((qLo + qHi) / 2) = 0)
    (hvLo : vLo.contains (CReal.ofRat qLo)) (hvHi : vHi.contains (CReal.ofRat qHi))
    (hHullLo : ∀ r, vLo.contains r → vHull.contains r)
    (hHullHi : ∀ r, vHi.contains r → vHull.contains r)
    (hzw0Pack : (ArbCtxPtrs arbPtr poolPtr stC (scrPtr + BitVec.ofNat 64 (96 + 80 + 160))
      (scrCap - (96 + 80 + 160)) ⋆
      cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
      BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbAt stC zw (vHull, .ball (RatBall.point 0)) ⋆
      AcbSlot (zw + 80#64) ⋆ AcbSlot encOutPtr ⋆ BigRat.AtRat stC loPtr qLo ⋆
      BigRat.AtRat stC hiPtr qHi ⋆ WithDom (FmpzPolyAtCap stC pSfPtr P allocP) dP ⋆ R) mZ)
    (hBrk : ∀ ok r' mBrk,
      QbBrkInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr
        rw aw zw scrCap allocP st ar lo0 hi0 P dP R ok mBrk → JBrk (ok, r', ()) mBrk)
    (hBack : ∀ r' mN, 80 - r'.toNat < 80 - round.toNat →
      (∃ (stL : PoolState) (qLo' qHi' : Rat),
        r'.toNat ≤ 80 ∧ stL.Wf ∧ st.Extends stL ∧
        (∀ _ : (1#64 : BitVec 64) = 1#64, lo0 < qLo' ∧ qLo' < qHi' ∧ qHi' < hi0 ∧
          ((zPolySgnRat P qLo' = zPolySgnRat P lo0 ∧ zPolySgnRat P qHi' = zPolySgnRat P hi0) ∨
           evalZPoly P ((qLo' + qHi') / 2) = 0)) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
          (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
         BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
         BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         AcbSlot encOutPtr ⋆ BigRat.AtRat stL loPtr qLo' ⋆ BigRat.AtRat stL hiPtr qHi' ⋆
         WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mN) → JBack (r', ()) mN) :
    wp Γ Q X (qbBisectStepExpr poolPtr arbPtr loPtr hiPtr pSfPtr rw zw slo round wpPrec
      JBrk JBack) mZ := by
  have h80_1 : (1#64 : BitVec 64) * 80 = 80#64 := rfl
  have h16_3 : (3#64 : BitVec 64) * 16 = 48#64 := rfl
  have h16_4 : (4#64 : BitVec 64) * 16 = 64#64 := rfl
  have h16_5 : (5#64 : BitVec 64) * 16 = 80#64 := rfl
  unfold qbBisectStepExpr
  refine wp_join0 (fun mBis =>
    ∃ stD : PoolState, stD.Wf ∧ st.Extends stD ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
        (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
       BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat stD loPtr qLo ⋆ BigRat.AtRat stD hiPtr qHi ⋆
       WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ R) mBis) ?_ ?_
  · rintro _ mBis ⟨stD, hwfD, hExt0D, hmBis⟩
    fsteps_straight; rw [h16_3]
    refine qb_br_mid_ctx_disj_call hBrMid hwfD (fperm% hmBis)
      (fun rM stM mM _ hwfM hExtDM => ⟨?_, ?_⟩)
    · rintro rfl hmM
      have hExt0M := PoolState.Extends.trans hExt0D hExtDM
      fsep_apply [q_fmpzPolyAtCap_withDom_mono hExtDM] at hmM
      fguard; fsteps_straight; rw [h16_3]
      refine qb_eval_sgn_ctx_call hEvalSgn hwfM (fperm% hmM)
        (fun sm stS mS hwfS hExtMS hsm hmS => ?_)
      have hExt0S := PoolState.Extends.trans hExt0M hExtMS
      fsep_apply [qb_br_mono (p := loPtr) hExtMS, qb_br_mono (p := hiPtr) hExtMS] at hmS
      fguard_split hsmOom hsmOk
      · fsep_apply [q_bigRatAtRat_to_slot (p := rw + 48#64)] at hmS
        fsteps_straight
        exact hBrk 0#64 round mS ⟨stS, qLo, qHi, Or.inl rfl, hwfS, hExt0S,
          (fun h => by cases h), fun _ => fperm% hmS⟩
      · rcases hsm with h2 | hsmEq; · exact absurd h2 hsmOk
        obtain ⟨hloMid, hmidHi⟩ := rat_mid_strict_between hloHiL
        refine wp_join0 (fun mNext =>
          ∃ (stN : PoolState) (qLo' qHi' : Rat),
            stN.Wf ∧ st.Extends stN ∧
            lo0 < qLo' ∧ qLo' < qHi' ∧ qHi' < hi0 ∧
            ((zPolySgnRat P qLo' = zPolySgnRat P lo0 ∧ zPolySgnRat P qHi' = zPolySgnRat P hi0) ∨
             evalZPoly P ((qLo' + qHi') / 2) = 0) ∧
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stN ar
              (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
             BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
             BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
             ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
             AcbSlot encOutPtr ⋆ BigRat.AtRat stN loPtr qLo' ⋆ BigRat.AtRat stN hiPtr qHi' ⋆
             WithDom (FmpzPolyAtCap stN pSfPtr P allocP) dP ⋆ R) mNext) ?_ ?_
        · rintro _ mNext ⟨stN, qLo', qHi', hwfN, hExt0N, h1, h2, h3, h4, hmN⟩
          fsteps_straight
          exact hBack (round + 1#64) mNext (by rw [q_bv64_add1_toNat (by omega)]; omega)
            ⟨stN, qLo', qHi', by rw [q_bv64_add1_toNat (by omega)]; omega,
              hwfN, hExt0N, fun _ => ⟨h1, h2, h3, h4⟩, hmN⟩
        · intro Jnext hJnext
          fguard_split hsm0 hsmNz
          · have hmidZero : evalZPoly P ((qLo + qHi) / 2) = 0 :=
              qb_sgn_zero_of_bv64 (hsmEq.symm.trans hsm0)
            fsteps_straight; rw [h16_4, h16_3]
            refine qb_br_mid_ctx_disj_call hBrMid hwfS (fperm% hmS)
              (fun r4 st4 m4 _ hwf4 hExtS4 => ⟨?_, ?_⟩)
            · rintro rfl hm4
              have hExt04 := PoolState.Extends.trans hExt0S hExtS4
              fsep_apply [qb_br_mono (p := hiPtr) hExtS4,
                q_fmpzPolyAtCap_withDom_mono hExtS4] at hm4
              fguard; fsteps_straight; rw [h16_5, h16_3]
              refine qb_br_mid_ctx_disj_call hBrMid hwf4 (fperm% hm4)
                (fun r5 st5 m5 _ hwf5 hExt45 => ⟨?_, ?_⟩)
              · rintro rfl hm5
                have hExt05 := PoolState.Extends.trans hExt04 hExt45
                fsep_apply [qb_br_mono (p := loPtr) hExt45,
                  qb_br_mono (p := rw + 64#64) hExt45,
                  q_fmpzPolyAtCap_withDom_mono hExt45] at hm5
                fguard
                obtain ⟨hn4, hd4, hl4n, hs4n, hl4d, hs4d, hmCp4⟩ := qb_copy_bigRat_over
                  (fperm% hm5 : (BigRat.AtRat st5 loPtr qLo ⋆
                    BigRat.AtRat st5 (rw + 64#64) _ ⋆ _) m5)
                fsteps_straight; refine ⟨hn4, hl4n, ?_⟩
                fsteps_straight; refine ⟨hs4n, ?_⟩
                fsteps_straight; refine ⟨hd4, hl4d, ?_⟩
                fsteps_straight; refine ⟨hs4d, ?_⟩; dsimp only [Arg.val]
                generalize storeMem (storeMem m5 i64 loPtr hn4) i64 (loPtr + 8#64) hd4 =
                  m5a at hmCp4 ⊢
                obtain ⟨hn5, hd5, hl5n, hs5n, hl5d, hs5d, hmCp5⟩ := qb_copy_bigRat_over
                  (fperm% hmCp4 : (BigRat.AtRat st5 hiPtr qHi ⋆
                    BigRat.AtRat st5 (rw + 80#64) _ ⋆ _) m5a)
                fsteps_straight; refine ⟨hn5, hl5n, ?_⟩
                fsteps_straight; refine ⟨hs5n, ?_⟩
                fsteps_straight; refine ⟨hd5, hl5d, ?_⟩
                fsteps_straight; refine ⟨hs5d, ?_⟩; dsimp only [Arg.val]
                generalize storeMem (storeMem m5a i64 hiPtr hn5) i64 (hiPtr + 8#64) hd5 =
                  m5b at hmCp5 ⊢
                fsep_apply [q_bigRatAtRat_to_slot (p := rw + 48#64)] at hmCp5
                obtain ⟨h1a, h1b⟩ := rat_mid_strict_between hloMid
                obtain ⟨h2a, h2b⟩ := rat_mid_strict_between hmidHi
                fsteps_straight
                exact hJnext m5b ⟨st5, (qLo + (qLo + qHi) / 2) / 2, ((qLo + qHi) / 2 + qHi) / 2,
                  hwf5, hExt05, by grind, by grind, by grind,
                  Or.inr (by rw [rat_mid_bisect_zero_inv]; exact hmidZero), fperm% hmCp5⟩
              · rintro rfl hm5
                have hExt05 := PoolState.Extends.trans hExt04 hExt45
                fsep_apply [qb_br_mono (p := loPtr) hExt45,
                  q_bigRatAtRat_to_slot (p := rw + 48#64),
                  q_bigRatAtRat_to_slot (p := rw + 64#64),
                  q_fmpzPolyAtCap_withDom_mono hExt45] at hm5
                fguard; fsteps_straight
                exact hBrk 0#64 round m5 ⟨st5, qLo, qHi, Or.inl rfl, hwf5, hExt05,
                  (fun h => by cases h), fun _ => fperm% hm5⟩
            · rintro rfl hm4
              have hExt04 := PoolState.Extends.trans hExt0S hExtS4
              fsep_apply [qb_br_mono (p := hiPtr) hExtS4,
                q_bigRatAtRat_to_slot (p := rw + 48#64),
                q_fmpzPolyAtCap_withDom_mono hExtS4] at hm4
              fguard; fsteps_straight
              exact hBrk 0#64 round m4 ⟨st4, qLo, qHi, Or.inl rfl, hwf4, hExt04,
                (fun h => by cases h), fun _ => fperm% hm4⟩
          · have hsmInt := qb_sgn_nonzero_of_bv64 (by rwa [← hsmEq])
            have hbrSgn : zPolySgnRat P qLo = zPolySgnRat P lo0 ∧
                zPolySgnRat P qHi = zPolySgnRat P hi0 := by
              rcases hbrInv with h | h0
              · exact h
              · exfalso; have h0' := (zPolySgnRat_zero_iff P _).mpr h0
                rcases hsmInt with h1 | h1 <;> rw [h0'] at h1 <;> omega
            refine wp_join0 (fun mX => Jnext () mX) (fun _ _ h => h) (fun _ hJnext2 => ?_)
            fguard_split hsmEqLo hsmNeLo
            · have hsmLo : zPolySgnRat P ((qLo + qHi) / 2) = zPolySgnRat P lo0 :=
                qb_sgn_eq_of_bv64 hsloInt (hsmEq.symm.trans (hsmEqLo.trans hsloEq))
              obtain ⟨hn3, hd3, hl3n, hs3n, hl3d, hs3d, hmCp3⟩ := qb_copy_bigRat_over
                (fperm% hmS : (BigRat.AtRat stS loPtr qLo ⋆
                  BigRat.AtRat stS (rw + 48#64) ((qLo + qHi) / 2) ⋆ _) mS)
              fsteps_straight; refine ⟨hn3, hl3n, ?_⟩
              fsteps_straight; refine ⟨hs3n, ?_⟩
              fsteps_straight; refine ⟨hd3, hl3d, ?_⟩
              fsteps_straight; refine ⟨hs3d, ?_⟩
              fsteps_straight; dsimp only [Arg.val]
              exact hJnext2 _ (hJnext _ ⟨stS, (qLo + qHi) / 2, qHi, hwfS, hExt0S,
                by grind, hmidHi, hhiHi0L, Or.inl ⟨hsmLo, hbrSgn.2⟩, fperm% hmCp3⟩)
            · have hsmHi : zPolySgnRat P ((qLo + qHi) / 2) = zPolySgnRat P hi0 := by
                have hneLo : zPolySgnRat P ((qLo + qHi) / 2) ≠ zPolySgnRat P lo0 := fun h =>
                  hsmNeLo (hsmEq.trans (by rw [h, ← hsloEq]))
                omega
              obtain ⟨hn3, hd3, hl3n, hs3n, hl3d, hs3d, hmCp3⟩ := qb_copy_bigRat_over
                (fperm% hmS : (BigRat.AtRat stS hiPtr qHi ⋆
                  BigRat.AtRat stS (rw + 48#64) ((qLo + qHi) / 2) ⋆ _) mS)
              fsteps_straight; refine ⟨hn3, hl3n, ?_⟩
              fsteps_straight; refine ⟨hs3n, ?_⟩
              fsteps_straight; refine ⟨hd3, hl3d, ?_⟩
              fsteps_straight; refine ⟨hs3d, ?_⟩
              fsteps_straight; dsimp only [Arg.val]
              exact hJnext2 _ (hJnext _ ⟨stS, qLo, (qLo + qHi) / 2, hwfS, hExt0S,
                hlo0L, hloMid, by grind, Or.inl ⟨hbrSgn.1, hsmHi⟩, fperm% hmCp3⟩)
    · rintro rfl hmM
      have hExt0M := PoolState.Extends.trans hExt0D hExtDM
      fsep_apply [q_fmpzPolyAtCap_withDom_mono hExtDM] at hmM
      fguard; fsteps_straight
      exact hBrk 0#64 round mM ⟨stM, qLo, qHi, Or.inl rfl, hwfM, hExt0M,
        (fun h => by cases h), fun _ => fperm% hmM⟩
  · intro _ hJbis
    fsteps_straight; rw [h80_1]
    refine wp_call_spec hEvalDeriv ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160),
      scrCap - (96 + 80 + 160), stC, P, allocP, dP,
      (vHull, .ball (RatBall.point 0)), _, hwfC, fperm% hzw0Pack,
      fun rD stD vD mD _ hwfD hExtCD => ⟨?_, ?_⟩⟩
    · rintro rfl hvD hmD
      have hExt0D := PoolState.Extends.trans hExt0C hExtCD
      fsep_apply [qb_br_mono (p := loPtr) hExtCD, qb_br_mono (p := hiPtr) hExtCD] at hmD
      have hctxD := qqbarCtxPtrs_of_arbCtx (fperm% hmD)
      fguard
      obtain ⟨_, _, _, huD⟩ := qqbarCtxPtrs_unpack (fperm% hctxD)
      fsteps_straight; rw [h80_1]
      refine wp_call_spec hContainsZero ?_; dsimp only [vals, Arg.val]
      refine ⟨stD, vD, _, hwfD, fperm% huD, fun cz _ hczSound => ?_⟩
      fsep_apply [q_acbAt_to_slot_sep (p := zw + 80#64)] at hctxD
      fguard_split hcz0 hczNz
      · have hbrOr : evalZPoly P qLo * evalZPoly P qHi < 0 ∨
            evalZPoly P ((qLo + qHi) / 2) = 0 := by
          rcases hbrInv with ⟨h1, h2⟩ | h0
          · exact Or.inl (qb_sgn_opp_mul_neg (h1 ▸ hsloInt) (h2 ▸ hshiInt) (by
              rw [h1, h2]; exact hsgnOpp))
          · exact Or.inr h0
        obtain ⟨hPne', hmulNeg', hRootEx⟩ := zPoly_bisect_cert_sound
          hloHiL hbrOr (hHullLo _ hvLo) (hHullHi _ hvHi) hvD (hczSound hcz0)
        fsteps_straight
        exact hBrk 1#64 round mD ⟨stD, qLo, qHi, Or.inr rfl, hwfD, hExt0D,
          fun _ => ⟨(vHull, .ball (RatBall.point 0)), hPne', hlo0L, hloHiL,
            hhiHi0L, hmulNeg', hRootEx, fperm% hctxD⟩, fun h => by cases h⟩
      · fsep_apply [q_acbAt_to_slot_sep (p := zw)] at hctxD
        fsteps_straight; exact hJbis mD ⟨stD, hwfD, hExt0D, fperm% hctxD⟩
    · rintro rfl hmD
      have hExt0D := PoolState.Extends.trans hExt0C hExtCD
      fsep_apply [qb_br_mono (p := loPtr) hExtCD, qb_br_mono (p := hiPtr) hExtCD,
        q_acbAt_to_slot_sep (p := zw)] at hmD
      have hctxD := qqbarCtxPtrs_of_arbCtx (fperm% hmD)
      fguard; fsteps_straight; exact hJbis mD ⟨stD, hwfD, hExt0D, fperm% hctxD⟩

private noncomputable def qbBisectRoundLoopExpr {rs : List Ty}
    (poolPtr arbPtr loPtr hiPtr pSfPtr rw aw zw slo pulled2 wpPrec : BitVec 64)
    (JBrk : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var pulled2,
      Arg.imm 0, ()) } fun p_1 => Expr.jnz (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 80, ()) } fun p_2 =>
    Expr.jnz (Arg.var p_2.fst)
    (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_fmpq" (Arg.var arbPtr,
    Arg.var aw, Arg.var loPtr, Arg.var wpPrec, ()) fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_3.fst,
      Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var p.fst, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_5.fst, Arg.imm 40,
      ()) } fun p_6 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_6.fst,
      ()) } fun p_7 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_fmpq" (Arg.var arbPtr,
    Arg.var p_7.fst, Arg.var hiPtr, Arg.var wpPrec, ()) fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl, args := (Arg.var p_8.fst,
      Arg.imm 0, ()) } fun p_9 =>
    Expr.jnz (Arg.var p_9.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var p.fst, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 80,
      ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p_10.fst,
      ()) } fun p_11 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_12 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_12.fst, Arg.imm 40,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var aw, Arg.var p_13.fst,
      ()) } fun p_14 =>
    Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "qqbar_arb_hull" (Arg.var arbPtr,
    Arg.var p_11.fst, Arg.var aw, Arg.var p_14.fst, Arg.var wpPrec, ()) fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_15.fst, Arg.imm 0, ()) } fun p_16 =>
    Expr.jnz (Arg.var p_16.fst) (Expr.jump JBrk (Arg.imm 0, Arg.var p.fst, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 80,
      ()) } fun p_17 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p_17.fst,
      ()) } fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_18.fst, Arg.imm 40,
      ()) } fun p_19 =>
    Expr.call (as := [i64]) (bs := []) "arb_zero" (Arg.var p_19.fst, ()) fun _p_20 =>
    qbBisectStepExpr poolPtr arbPtr loPtr hiPtr pSfPtr rw zw slo p.fst wpPrec JBrk Js.fst))))
    (Expr.jump JBrk (Arg.imm 0, Arg.var p.fst, ())))
    (Expr.jump JBrk (Arg.imm 0, Arg.var p.fst, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

private theorem qb_bisect_round_loop_wp {rs : List Ty} {Γ : Env}
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hSetFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec)
    (hArbHull : Γ.Has "qqbar_arb_hull" qqbarArbHullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hEvalDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hContainsZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr rw aw zw
      slo pulled2 wpPrec : BitVec 64}
    {scrCap allocP : Nat} {st st4 : PoolState} {ar : ArenaState}
    {lo0 hi0 qLo1 hi1 : Rat} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post rs} {X : XPost} {JBrk : Cont [i64, i64]}
    (hp201 : pulled2 = 0#64 ∨ pulled2 = 1#64) (hwf4 : st4.Wf) (hExt04 : st.Extends st4)
    (hp2Ok : pulled2 = 1#64 → lo0 < qLo1 ∧ qLo1 < hi1 ∧ hi1 < hi0 ∧
      zPolySgnRat P qLo1 = zPolySgnRat P lo0 ∧ zPolySgnRat P hi1 = zPolySgnRat P hi0)
    (hsloInt : zPolySgnRat P lo0 = -1 ∨ zPolySgnRat P lo0 = 1)
    (hshiInt : zPolySgnRat P hi0 = -1 ∨ zPolySgnRat P hi0 = 1)
    (hsloEq : slo = BitVec.ofInt 64 (zPolySgnRat P lo0))
    (hsgnOpp : zPolySgnRat P lo0 ≠ zPolySgnRat P hi0)
    (hm7 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar
      (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
      BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
      BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
      AcbSlot encOutPtr ⋆ BigRat.AtRat st4 loPtr qLo1 ⋆ BigRat.AtRat st4 hiPtr hi1 ⋆
      WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆ R) m7)
    (hBrk : ∀ ok r' mBrk,
      QbBrkInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr
        rw aw zw scrCap allocP st ar lo0 hi0 P dP R ok mBrk → JBrk (ok, r', ()) mBrk) :
    wp Γ Q X (qbBisectRoundLoopExpr poolPtr arbPtr loPtr hiPtr pSfPtr rw aw zw slo pulled2
      wpPrec JBrk) m7 := by
  have h40_1 : (1#64 : BitVec 64) * 40 = 40#64 := rfl
  unfold qbBisectRoundLoopExpr
  refine wp_loop_vars1 (fun round => 80 - round.toNat)
    (fun round mL =>
      ∃ (stL : PoolState) (qLo qHi : Rat),
        round.toNat ≤ 80 ∧ stL.Wf ∧ st.Extends stL ∧
        (pulled2 = 1#64 → lo0 < qLo ∧ qLo < qHi ∧ qHi < hi0 ∧
          ((zPolySgnRat P qLo = zPolySgnRat P lo0 ∧ zPolySgnRat P qHi = zPolySgnRat P hi0) ∨
           evalZPoly P ((qLo + qHi) / 2) = 0)) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
          (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
         BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
         BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         AcbSlot encOutPtr ⋆ BigRat.AtRat stL loPtr qLo ⋆ BigRat.AtRat stL hiPtr qHi ⋆
         WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ R) mL) ?_ ?_
  · rintro _ round mL hBack ⟨stL, qLo, qHi, hrLe, hwfL, hExt0L, hInvL, hmL⟩
    fguard_split hpulledNz hpulledZ; rotate_left
    · fsteps_straight
      exact hBrk 0#64 round mL ⟨stL, qLo, qHi, Or.inl rfl, hwfL, hExt0L,
        (fun h => by cases h), fun _ => hmL⟩
    have hp2Eq1 : pulled2 = 1#64 := by
      rcases hp201 with h0 | h1; exact absurd h0 hpulledNz; exact h1
    obtain ⟨hlo0L, hloHiL, hhiHi0L, hbrInv⟩ := hInvL hp2Eq1
    fguard_split hroundLt80 hroundGe; rotate_left
    · fsteps_straight
      exact hBrk 0#64 round mL ⟨stL, qLo, qHi, Or.inl rfl, hwfL, hExt0L,
        (fun h => by cases h), fun _ => hmL⟩
    have hAC := qqbarCtxPtrs_to_arbCtx (fperm% hmL)
    fsteps_straight; refine wp_call_spec hSetFmpq ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160), stL,
      scrCap - (96 + 80 + 160), qLo, _, hwfL, fperm% hAC,
      fun rA stA vLo mA _ hwfA hExtLA => ⟨?_, ?_⟩⟩
    · rintro rfl hvLo hmA
      have hExt0A := PoolState.Extends.trans hExt0L hExtLA
      fsep_apply [qb_br_mono (p := hiPtr) hExtLA,
        q_fmpzPolyAtCap_withDom_mono hExtLA] at hmA
      fguard; fsteps_straight; rw [h40_1]
      refine wp_call_spec hSetFmpq ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160), stA,
        scrCap - (96 + 80 + 160), qHi, _, hwfA, fperm% hmA,
        fun rB stB vHi mB _ hwfB hExtAB => ⟨?_, ?_⟩⟩
      · rintro rfl hvHi hmB
        have hExt0B := PoolState.Extends.trans hExt0A hExtAB
        fsep_apply [qb_br_mono (p := loPtr) hExtAB, q_arbAt_mono (p := aw) hExtAB,
          q_fmpzPolyAtCap_withDom_mono hExtAB] at hmB
        fguard
        have hzwU := q_acbSlot_unpack (fperm% hmB : (AcbSlot zw ⋆ _) mB)
        fsteps_straight; rw [h40_1]
        refine wp_call_spec hArbHull ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160),
          scrCap - (96 + 80 + 160), stB, vLo, vHi, _, hwfB,
          fperm!% hzwU, fun rC stC vHull mC _ hwfC hExtBC => ⟨?_, ?_⟩⟩
        · rintro rfl hHullLo hHullHi hmC
          have hExt0C := PoolState.Extends.trans hExt0B hExtBC
          fsep_apply [qb_br_mono (p := loPtr) hExtBC, qb_br_mono (p := hiPtr) hExtBC,
            q_fmpzPolyAtCap_withDom_mono hExtBC, q_arbAt_to_slot_sep (p := aw),
            q_arbAt_to_slot_sep (p := aw + 40#64)] at hmC
          fguard; fsteps_straight
          refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
          refine ⟨stC, _, hwfC, fperm!% hmC, fun mZ hmZ => ?_⟩
          have hzw0Pack := q_acbAt_pack (p := zw) (fperm!% hmZ :
            (ArbAt stC zw vHull ⋆ ArbAt stC (zw + 40#64) (.ball (RatBall.point 0)) ⋆ _) mZ)
          dsimp only
          exact qb_bisect_step_mid_wp hEvalSgn hEvalDeriv hContainsZero hBrMid
            hwfC hExt0C hroundLt80 hlo0L hloHiL hhiHi0L hsloInt hshiInt hsloEq
            hsgnOpp hbrInv hvLo hvHi hHullLo hHullHi (fperm% hzw0Pack) hBrk
            (fun r' mN hlt ⟨stL, qLo', qHi', hrLe', hwfL', hExt0L', hInv', hmN⟩ =>
              hBack r' mN hlt ⟨stL, qLo', qHi', hrLe', hwfL', hExt0L',
                fun _ => hInv' rfl, hmN⟩)
        · rintro rfl hmC
          have hExt0C := PoolState.Extends.trans hExt0B hExtBC
          fsep_apply [qb_br_mono (p := loPtr) hExtBC, qb_br_mono (p := hiPtr) hExtBC,
            q_fmpzPolyAtCap_withDom_mono hExtBC, q_arbAt_to_slot_sep (p := aw),
            q_arbAt_to_slot_sep (p := aw + 40#64)] at hmC
          have hzwP := q_acbSlot_pack (p := zw) (fperm!% hmC :
            (ArbSlot zw ⋆ ArbSlot (zw + 40#64) ⋆ _) mC)
          have hctxC := qqbarCtxPtrs_of_arbCtx (fperm% hzwP)
          fguard; fsteps_straight
          exact hBrk 0#64 round mC ⟨stC, qLo, qHi, Or.inl rfl, hwfC, hExt0C,
            (fun h => by cases h), fun _ => fperm% hctxC⟩
      · rintro rfl hmB
        have hExt0B := PoolState.Extends.trans hExt0A hExtAB
        fsep_apply [qb_br_mono (p := loPtr) hExtAB, q_arbAt_to_slot_sep (p := aw),
          q_fmpzPolyAtCap_withDom_mono hExtAB] at hmB
        have hctxB := qqbarCtxPtrs_of_arbCtx (fperm% hmB)
        fguard; fsteps_straight
        exact hBrk 0#64 round mB ⟨stB, qLo, qHi, Or.inl rfl, hwfB, hExt0B,
          (fun h => by cases h), fun _ => fperm% hctxB⟩
    · rintro rfl hmA
      have hExt0A := PoolState.Extends.trans hExt0L hExtLA
      fsep_apply [qb_br_mono (p := hiPtr) hExtLA,
        q_fmpzPolyAtCap_withDom_mono hExtLA] at hmA
      have hctxA := qqbarCtxPtrs_of_arbCtx (fperm% hmA)
      fguard; fsteps_straight
      exact hBrk 0#64 round mA ⟨stA, qLo, qHi, Or.inl rfl, hwfA, hExt0A,
        (fun h => by cases h), fun _ => fperm% hctxA⟩
  · intro _ hJlp; fsteps_straight
    exact hJlp 0#64 m7 ⟨st4, qLo1, hi1, Nat.zero_le _, hwf4, hExt04, fun h1 => by
      obtain ⟨hlo0lt1, hlo1hi1, hhi1hi0, hslo1, hshi1⟩ := hp2Ok h1
      exact ⟨hlo0lt1, hlo1hi1, hhi1hi0, Or.inl ⟨hslo1, hshi1⟩⟩, hm7⟩

private noncomputable def qbBisectMainBodyExpr {rs : List Ty}
    (poolPtr arbPtr encOutPtr loPtr hiPtr pSfPtr rw aw zw : BitVec 64)
    (J : Cont [i64]) : Expr Val Cont rs :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var rw,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var aw,
      Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var zw,
      Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn" (Arg.var poolPtr, Arg.var rw, Arg.var pSfPtr,
    Arg.var loPtr, ()) fun p =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_eval_zpoly_sgn" (Arg.var poolPtr, Arg.var rw, Arg.var pSfPtr,
    Arg.var hiPtr, ()) fun p_1 => Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p =>
    Expr.jump J (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 2, ()) } fun p_2 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_2.fst, ()) } fun p_3 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var p_3.fst, ()) } fun p_4 => Expr.jnz (Arg.var p_4.fst) (Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 2, ()) } fun p_5 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_5.fst, ()) } fun p_6 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_1.fst,
      Arg.var p_6.fst, ()) } fun p_7 => Expr.jnz (Arg.var p_7.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var p_8.fst, ()) } fun p_9 => Expr.jnz (Arg.var p_9.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_10 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p_1.fst,
      Arg.var p_10.fst, ()) } fun p_11 => Expr.jnz (Arg.var p_11.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.var p_1.fst, ()) } fun p_12 => Expr.jnz (Arg.var p_12.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 16,
      ()) } fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_13.fst,
      ()) } fun p_14 => Expr.load i64 (Arg.var hiPtr) fun ld =>
    Expr.store (Arg.var ld) (Arg.var p_14.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 16,
      ()) } fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p_15.fst,
      ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hiPtr, Arg.imm 8,
      ()) } fun p_17 => Expr.load i64 (Arg.var p_17.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_16.fst, Arg.imm 8,
      ()) } fun p_18 =>
    Expr.store (Arg.var ld) (Arg.var p_18.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_pull_endpoint" (Arg.var poolPtr, Arg.var loPtr, Arg.var rw,
    Arg.var pSfPtr, Arg.var p.fst, ()) fun p_19 => Expr.group (sig := [[i64]]) (fun _Js_1 =>
    Blocks.cons (fun p_20 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "qqbar_poly_max_bits" (Arg.var poolPtr,
    Arg.var pSfPtr, ()) fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.imm 128, Arg.var p_21.fst,
      ()) } fun p_22 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var pSfPtr, Arg.imm 8,
      ()) } fun p_23 => Expr.load i64 (Arg.var p_23.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 2, Arg.var ld,
      ()) } fun p_24 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_22.fst, Arg.var p_24.fst,
      ()) } fun p_25 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p_25.fst, Arg.imm 32,
      ()) } fun p_26 => Expr.group (sig := [[i64, i64]]) (fun _Js_2 => Blocks.cons (fun p =>
    Expr.group (sig := [[i64]]) (fun _Js_3 => Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl, args := (Arg.var p.fst,
      Arg.imm 0, ()) } fun p_27 =>
    Expr.jnz (Arg.var p_27.fst)
    (Expr.call (as := [i64, i64]) (bs := []) "acb_set" (Arg.var encOutPtr, Arg.var zw,
    ()) fun _p =>
    Expr.call (as := [i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_refine_enclosure" (Arg.var arbPtr, Arg.var encOutPtr,
    Arg.var pSfPtr, Arg.imm 128, ()) fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ()))
    (Expr.jump Js.fst (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
    qbBisectRoundLoopExpr poolPtr arbPtr loPtr hiPtr pSfPtr rw aw zw p.fst p_20.fst p_26.fst
    Js.fst) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_19.fst, Arg.imm 0, ()) } fun p => Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.load i64 (Arg.var loPtr) fun ld =>
    Expr.store (Arg.var ld) (Arg.var p.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 16, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var rw, Arg.var p.fst,
      ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var loPtr, Arg.imm 8,
      ()) } fun p_20 => Expr.load i64 (Arg.var p_20.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var p.fst, Arg.imm 8,
      ()) } fun p =>
    Expr.store (Arg.var ld) (Arg.var p.fst)
    (Expr.call (as := [i64, i64, i64, i64,
    i64]) (bs := [i64]) "qqbar_pull_endpoint" (Arg.var poolPtr, Arg.var hiPtr, Arg.var rw,
    Arg.var pSfPtr, Arg.var p_1.fst, ()) fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())))) (Expr.jump Js.fst (Arg.var p_19.fst, ())))))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump J (Arg.imm 0, ())))
    (Expr.jump J (Arg.imm 0, ()))) (Expr.jump J (Arg.imm 0, ()))

private theorem qb_bisect_main_body_wp {rs : List Ty} {Γ : Env}
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPull : Γ.Has "qqbar_pull_endpoint" qqbarPullEndpointSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hSetFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec)
    (hArbHull : Γ.Has "qqbar_arb_hull" qqbarArbHullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hEvalDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hContainsZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr rw aw zw :
      BitVec 64}
    {scrCap allocP u1 u2 u3 : Nat} {st : PoolState} {ar : ArenaState}
    {lo0 hi0 : Rat} {P : FmpzPoly} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop}
    {m3 : Mem 64} {Q : Post rs} {X : XPost} {J : Cont [i64]}
    (hwf : st.Wf) (hlo0hi0 : lo0 < hi0)
    (hRwT : rw ≠ 0#64 → u1 = 96 ∧ rw = scrPtr)
    (hAwT : aw ≠ 0#64 → u2 = 80 ∧ aw = scrPtr + BitVec.ofNat 64 u1)
    (hZwT : zw ≠ 0#64 → u3 = 160 ∧ zw = scrPtr + BitVec.ofNat 64 (u1 + u2))
    (hMergeAll : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ PX) mX →
      (region scrPtr (u1 + u2 + u3) ⋆ PX) mX)
    (hm3 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar
      (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆
      region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
      region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆
      AcbSlot encOutPtr ⋆ BigRat.AtRat st loPtr lo0 ⋆ BigRat.AtRat st hiPtr hi0 ⋆
      WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m3)
    (hJ : ∀ ok mF,
      QbOuterInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr
        scrCap allocP u1 u2 u3 st ar lo0 hi0 P dP R ok mF → J (ok, ()) mF) :
    wp Γ Q X (qbBisectMainBodyExpr poolPtr arbPtr encOutPtr loPtr hiPtr pSfPtr rw aw zw J) m3 := by
  unfold qbBisectMainBodyExpr
  have hFailInit : ∀ {stX : PoolState} {mX : Mem 64}, stX.Wf → st.Extends stX →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar
        (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆
       region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat stX loPtr lo0 ⋆ BigRat.AtRat stX hiPtr hi0 ⋆
       WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX → J (0#64, ()) mX := by
    intro stX mX hwfX hExtX hmX
    have hM := hMergeAll (fperm% hmX :
      (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ _) mX)
    fsep_apply [q_bigRatAtRat_to_slot (p := loPtr), q_bigRatAtRat_to_slot (p := hiPtr)] at hM
    exact hJ 0#64 mX ⟨stX, Or.inl rfl, hwfX, hExtX, (fun h => by cases h), fun _ => fperm% hM⟩
  have hFI0 := hFailInit hwf (PoolState.Extends.refl st) hm3
  fguard_split hrwNz _; rotate_left; · fsteps_straight; exact hFI0
  fguard_split hawNz _; rotate_left; · fsteps_straight; exact hFI0
  fguard_split hzwNz _; rotate_left; · fsteps_straight; exact hFI0
  obtain ⟨hu1Eq, hrwEq⟩ := hRwT hrwNz
  obtain ⟨hu2Eq, hawEq⟩ := hAwT hawNz
  obtain ⟨hu3Eq, hzwEq⟩ := hZwT hzwNz
  subst hu1Eq; subst hu2Eq; subst hu3Eq
  have hR6 := qb_region96_to_bigRatSlots6 (by rw [hrwEq]; exact fperm% hm3 : (region rw 96 ⋆ _) m3)
  have hA2 := qb_region80_to_arbSlots2 (by rw [hawEq]; exact fperm% hR6 : (region aw 80 ⋆ _) m3)
  have hZ2 := qb_region160_to_acbSlots2 (by rw [hzwEq]; exact fperm% hA2 : (region zw 160 ⋆ _) m3)
  have hCollapse336 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ PX) mX →
      (region scrPtr (96 + 80 + 160) ⋆ PX) mX := fun {PX mX} h => by
    have h1 := qb_bigRatSlots6_to_region96 (fperm% h : (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆
      BigRat.Slot (rw + 32#64) ⋆ BigRat.Slot (rw + 48#64) ⋆
      BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆ _) mX)
    have h2 := qb_arbSlots2_to_region80 (fperm% h1 : (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ _) mX)
    have h3 := qb_acbSlots2_to_region160 (fperm% h2 : (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mX)
    rw [hrwEq, hawEq, hzwEq] at h3
    exact hMergeAll (fperm% h3 :
      (region scrPtr 96 ⋆ region (scrPtr + BitVec.ofNat 64 96) 80 ⋆
       region (scrPtr + BitVec.ofNat 64 (96 + 80)) 160 ⋆ _) mX)
  fsteps_straight
  refine qb_eval_sgn_ctx_call hEvalSgn hwf (fperm% hZ2)
    (fun slo st1 m4 hwf1 hExt1 hslo hm4 => ?_)
  fsep_apply [qb_br_mono (p := hiPtr) hExt1] at hm4
  fsteps_straight
  refine qb_eval_sgn_ctx_call hEvalSgn hwf1 (fperm% hm4)
    (fun shi st2 m5 hwf2 hExt12 hshi hm5 => ?_)
  have hExt02 := PoolState.Extends.trans hExt1 hExt12
  fsep_apply [qb_br_mono (p := loPtr) hExt12] at hm5
  refine wp_join_vars1 (fun ok mJ => J (ok, ()) mJ) (fun _ _ _ h => h) (fun J2 hJ2 => ?_)
  let hJ : ∀ v mX, _ → J2 (v, ()) mX := fun v mX h => hJ2 v mX (hJ v mX h)
  have hFailSlots : ∀ {stX : PoolState} {mX : Mem 64}, stX.Wf → st.Extends stX →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar
        (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
       BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
       AcbSlot encOutPtr ⋆ BigRat.Slot loPtr ⋆ BigRat.Slot hiPtr ⋆
       WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX → J2 (0#64, ()) mX := by
    intro stX mX hwfX hExtX hmX
    have hC := hCollapse336 (fperm% hmX :
      (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mX)
    exact hJ 0#64 mX ⟨stX, Or.inl rfl, hwfX, hExtX, (fun h => by cases h), fun _ => fperm% hC⟩
  have hFailAt : ∀ {stX : PoolState} {qL qH : Rat} {mX : Mem 64}, stX.Wf → st.Extends stX →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar
        (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
       BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
       BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat stX loPtr qL ⋆ BigRat.AtRat stX hiPtr qH ⋆
       WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX → J2 (0#64, ()) mX := by
    intro stX qL qH mX hwfX hExtX hmX
    fsep_apply [q_bigRatAtRat_to_slot (p := loPtr), q_bigRatAtRat_to_slot (p := hiPtr)] at hmX
    exact hFailSlots hwfX hExtX (fperm% hmX)
  have hFail5 := hFailAt hwf2 hExt02 (fperm% hm5)
  fguard_split hsloNe2 _; rotate_left; · fsteps_straight; exact hFail5
  fguard_split hshiNe2 _; rotate_left; · fsteps_straight; exact hFail5
  fguard_split hsloNz _; rotate_left; · fsteps_straight; exact hFail5
  fguard_split hshiNz _; rotate_left; · fsteps_straight; exact hFail5
  fguard_split hsloNeShi _; rotate_left; · fsteps_straight; exact hFail5
  rcases hslo with h2 | hsloEq; · exact absurd h2 hsloNe2
  rcases hshi with h2 | hshiEq; · exact absurd h2 hshiNe2
  have hsloInt := qb_sgn_nonzero_of_bv64 (by rwa [← hsloEq])
  have hshiInt := qb_sgn_nonzero_of_bv64 (by rwa [← hshiEq])
  have hsloBv : slo = BitVec.ofInt 64 (-1) ∨ slo = 1#64 := by
    rcases hsloInt with h | h <;> rw [h] at hsloEq
    · exact Or.inl hsloEq
    · exact Or.inr (hsloEq.trans rfl)
  have hshiBv : shi = BitVec.ofInt 64 (-1) ∨ shi = 1#64 := by
    rcases hshiInt with h | h <;> rw [h] at hshiEq
    · exact Or.inl hshiEq
    · exact Or.inr (hshiEq.trans rfl)
  have hsgnOpp : zPolySgnRat P lo0 ≠ zPolySgnRat P hi0 := fun heq => by
    rw [heq] at hsloEq; exact hsloNeShi (hsloEq.trans hshiEq.symm)
  obtain ⟨hnH, hdH, hldHn, hsH1, hldHd, hsH2, hmCp1⟩ := qb_copy_bigRat_slot
    (fperm% hm5 : (BigRat.Slot rw ⋆ BigRat.AtRat st2 hiPtr hi0 ⋆ _) m5)
  have hrw0 : rw + (0 : BitVec 64) * 16 = rw := BitVec.add_zero rw
  fsteps_straight; refine ⟨hnH, hldHn, ?_⟩
  fsteps_straight; rw [hrw0]; refine ⟨hsH1, ?_⟩
  fsteps_straight; refine ⟨hdH, hldHd, ?_⟩
  fsteps_straight; rw [hrw0]; refine ⟨hsH2, ?_⟩; dsimp only [Arg.val]
  generalize storeMem (storeMem m5 i64 rw hnH) i64 (rw + 8#64) hdH = m5' at hmCp1 ⊢
  fsteps_straight
  refine qb_pull_ctx_call hPull hwf2 hsloBv (fperm% hmCp1)
    (fun pulled1 st3 qLo1 m6 hp101 hwf3 hExt23 hp1Res hm6 => ?_)
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  fsep_apply [qb_br_mono (p := hiPtr) hExt23] at hm6
  have hp1Ok : pulled1 = 1#64 →
      lo0 < qLo1 ∧ qLo1 < hi0 ∧ zPolySgnRat P qLo1 = zPolySgnRat P lo0 := by
    intro h1
    obtain ⟨hlt, _, hslo1⟩ := hp1Res h1
    obtain ⟨hlo0lt1, hlo1lthi0⟩ := hlt hlo0hi0
    exact ⟨hlo0lt1, hlo1lthi0, qb_sgn_eq_of_bv64 hsloInt (hslo1.trans hsloEq)⟩
  refine wp_join_vars1 (fun pulled2 m7 =>
      ∃ (st4 : PoolState) (hi1 : Rat),
        (pulled2 = 0#64 ∨ pulled2 = 1#64) ∧ st4.Wf ∧ st.Extends st4 ∧
        (pulled2 = 1#64 → lo0 < qLo1 ∧ qLo1 < hi1 ∧ hi1 < hi0 ∧
          zPolySgnRat P qLo1 = zPolySgnRat P lo0 ∧ zPolySgnRat P hi1 = zPolySgnRat P hi0) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar
          (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
         BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
         BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         AcbSlot encOutPtr ⋆ BigRat.AtRat st4 loPtr qLo1 ⋆ BigRat.AtRat st4 hiPtr hi1 ⋆
         WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆ R) m7) ?_ ?_
  · rintro _ pulled2 m7 ⟨st4, hi1, hp201, hwf4, hExt04, hp2Ok, hm7⟩
    obtain ⟨_, _, _, hu7⟩ := qqbarCtxPtrs_unpack (fperm% hm7)
    fsteps_straight; refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, P, allocP, dP, _, hwf4, fperm% hu7, fun mb => ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, hPfl7⟩ := fmpzPolyAtCap_unpack (withDom_elim (fperm% hu7))
    have hldPlen7 : loadVal m7 i64 (pSfPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
      loadVal_cell64 (fperm% hPfl7)
    fsteps_straight; refine ⟨BitVec.ofNat 64 P.length, hldPlen7, ?_⟩
    fsteps_straight
    refine wp_join_vars2 (fun ok _ mBrk =>
      QbBrkInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr
        rw aw zw scrCap allocP st ar lo0 hi0 P dP R ok mBrk) ?_ ?_
    · rintro _ ok _ mBrk ⟨stB, loB, hiB, hokB, hwfB, hExt0B, hOkB, hFlB⟩
      refine wp_join_vars1 (fun ok2 mJ => J2 (ok2, ()) mJ) (fun _ _ _ h => h) (fun J3 hJ3 => ?_)
      fguard_split hokNz hokZ; rotate_left
      · rcases hokB with rfl | rfl
        · fsteps_straight; exact hJ3 0#64 mBrk (hFailAt hwfB hExt0B (hFlB rfl))
        · exact absurd hokZ (by decide)
      rcases hokB with h0 | rfl; · exact absurd h0 hokNz
      obtain ⟨zw0, hPne, h1, h2, h3, h4, ⟨r, hr1, hr2, hrr, hru, hrc, hruC⟩, hmOkB⟩ := hOkB rfl
      fsteps_straight; refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
      refine ⟨stB, zw0, _, hwfB, fperm% hmOkB, fun mS hmS => ?_⟩
      fsep_apply [q_acbAt_to_slot_sep (p := zw)] at hmS
      have hACB := qqbarCtxPtrs_to_arbCtx (fperm% hmS)
      fsteps_straight; refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160), scrCap - (96 + 80 + 160),
        stB, P, allocP, dP, zw0, (r, 0), _, hwfB, hPne, hrr, hrc, hruC,
        fperm% hACB, fun rcR stR encR mR hrcR hwfR hExtBR => ⟨?_, ?_⟩⟩
      · rintro rfl hcR huR hmR
        have hExt0R := PoolState.Extends.trans hExt0B hExtBR
        fsep_apply [qb_br_mono (p := loPtr) hExtBR,
          qb_br_mono (p := hiPtr) hExtBR] at hmR
        have hctxR := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
        have hC := hCollapse336 (fperm% hctxR :
          (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
           BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mR)
        fsteps_straight
        exact hJ3 1#64 mR (hJ 1#64 mR ⟨stR, Or.inr rfl, hwfR, hExt0R,
          fun _ => ⟨loB, hiB, encR, hPne, h1, h2, h3, h4,
            ⟨r, hr1, hr2, hrr, hru, hcR, huR⟩, fperm% hC⟩, fun h => by cases h⟩)
      · rintro rfl hmR
        have hExt0R := PoolState.Extends.trans hExt0B hExtBR
        fsep_apply [q_bigRatAtRat_to_slot (p := loPtr),
          q_bigRatAtRat_to_slot (p := hiPtr)] at hmR
        have hctxR := qqbarCtxPtrs_of_arbCtx (fperm% hmR)
        fsteps_straight; exact hJ3 0#64 mR (hFailSlots hwfR hExt0R (fperm% hctxR))
    · intro _ hBrk
      exact qb_bisect_round_loop_wp hEvalSgn hSetFmpq hArbHull hArbZero
        hEvalDeriv hContainsZero hBrMid hp201 hwf4 hExt04 hp2Ok hsloInt
        hshiInt hsloEq hsgnOpp hm7 hBrk
  · intro _ hJpull
    fguard_split hp1Nz hp1Z; rotate_left
    · fsep_apply [q_bigRatAtRat_to_slot (p := rw)] at hm6
      fsteps_straight; rw [hp1Z]
      exact hJpull 0#64 m6 ⟨st3, hi0, Or.inl rfl, hwf3, hExt03,
        (fun h => by cases h), fperm% hm6⟩
    have hp1Eq1 : pulled1 = 1#64 := by
      rcases hp101 with h0 | h1; exact absurd h0 hp1Nz; exact h1
    obtain ⟨hlo0lt1, hlo1lthi0, hslo1Int⟩ := hp1Ok hp1Eq1
    fsep_apply [q_bigRatAtRat_to_slot (p := rw)] at hm6
    obtain ⟨hnL', hdL', hlLn', hsL1', hlLd', hsL2', hmCp2'⟩ := qb_copy_bigRat_slot
      (fperm% hm6 : (BigRat.Slot rw ⋆ BigRat.AtRat st3 loPtr qLo1 ⋆ _) m6)
    fsteps_straight; refine ⟨hnL', hlLn', ?_⟩
    fsteps_straight; rw [hrw0]; refine ⟨hsL1', ?_⟩
    fsteps_straight; refine ⟨hdL', hlLd', ?_⟩
    fsteps_straight; rw [hrw0]; refine ⟨hsL2', ?_⟩; dsimp only [Arg.val]
    generalize storeMem (storeMem m6 i64 rw hnL') i64 (rw + 8#64) hdL' = m6' at hmCp2' ⊢
    fsteps_straight
    refine qb_pull_ctx_call hPull hwf3 hshiBv (fperm% hmCp2')
      (fun pulled2 st4 hi1 m7 hp201 hwf4 hExt34 hp2Res hm7 => ?_)
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    fsep_apply [qb_br_mono (p := loPtr) hExt34, q_bigRatAtRat_to_slot (p := rw)] at hm7
    fsteps_straight
    exact hJpull pulled2 m7 ⟨st4, hi1, hp201, hwf4, hExt04, fun h1 => by
      obtain ⟨_, hgtHi1, hshi1⟩ := hp2Res h1
      obtain ⟨hlo1ltHi1, hhi1ltHi0⟩ := hgtHi1 hlo1lthi0
      exact ⟨hlo0lt1, hlo1ltHi1, hhi1ltHi0, hslo1Int,
        qb_sgn_eq_of_bv64 hshiInt (hshi1.trans hshiEq)⟩, fperm% hm7⟩

theorem qqbar_bisect_refine_real_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hEvalSgn : Γ.Has "qqbar_eval_zpoly_sgn" qqbarEvalZpolySgnSpec)
    (hPull : Γ.Has "qqbar_pull_endpoint" qqbarPullEndpointSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hSetFmpq : Γ.Has "arb_set_fmpq" arbSetFmpqFullSpec)
    (hArbHull : Γ.Has "qqbar_arb_hull" qqbarArbHullSpec)
    (hArbZero : Γ.Has "arb_zero" arbZeroSpec)
    (hEvalDeriv : Γ.Has "qqbar_eval_poly_deriv_acb" qqbarEvalPolyDerivAcbFullSpec)
    (hContainsZero : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec)
    (hBrMid : Γ.Has "qqbar_br_mid" qqbarBrMidSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarBisectRefineRealSpec xs m Q X →
      Func.wp Γ qqbar_bisect_refine_real.body xs m Q X := by
  rintro ⟨ctxPtr, encOutPtr, loPtr, hiPtr, pSfPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, lo0, hi0, P, allocP, dP, R,
      hwf, har, hlo0hi0, hm, hQ⟩
  dsimp only [Func.wp, qqbar_bisect_refine_real, qqbar_bisect_refine_real_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu0⟩ := qqbarCtxPtrs_unpack (fperm% hm)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr := loadVal_cell64 (fperm% hu0)
  have hldPool : loadVal m i64 polyPtr = some poolPtr := loadVal_cell64 (fperm% hu0)
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr := loadVal_cell64 (fperm% hu0)
  have hldS0 : loadVal m i64 (arbPtr + 8#64) = some scrPtr := loadVal_cell64 (fperm% hu0)
  have hldC0 : loadVal m i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (fperm% hu0)
  fsteps_straight; refine ⟨polyPtr, hldPoly, ?_⟩
  fsteps_straight; refine ⟨poolPtr, hldPool, ?_⟩
  fsteps_straight; refine ⟨arbPtr, hldArb, ?_⟩
  fsteps_straight; refine ⟨scrPtr, hldS0, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 scrCap, hldC0, ?_⟩
  have hal96 : (((if (6#64 * 16#64 : BitVec 64).toNat =
    0 then 8 else (6#64 * 16#64 : BitVec 64).toNat) + 7) / 8) * 8 = 96 := rfl
  have hal80 : (((if (2#64 * 40#64 : BitVec 64).toNat =
    0 then 8 else (2#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := rfl
  have hal160 : (((if (2#64 * 80#64 : BitVec 64).toNat =
    0 then 8 else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := rfl
  fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, fperm% hu0,
    fun rw m1 hrwRes => ?_⟩
  dsimp only; rw [show (6 : BitVec 64) * 16 = 6#64 * 16#64 from rfl, hal96] at hrwRes
  have hRwU : ∃ u1 : Nat, u1 ≤ scrCap ∧ (rw ≠ 0#64 → u1 = 96 ∧ rw = scrPtr) ∧
      (ArbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆
       region scrPtr u1 ⋆ cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat st loPtr lo0 ⋆ BigRat.AtRat st hiPtr hi0 ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m1 := by
    rcases hrwRes with ⟨h0, hm1⟩ | ⟨hEq, _, hle, hm1⟩
    · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, ?_⟩
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero, region_zero]
      have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit (fperm% [AcbCtxPtrs] hm1)
      exact fperm% hA
    · refine ⟨96, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
      have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2 (fperm% [AcbCtxPtrs] hm1)
      exact fperm% hA
  obtain ⟨u1, hu1Le, hRwT, hm1⟩ := hRwU
  have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu1Le
  obtain ⟨_, _, _, ha1⟩ := arbCtxPtrs_to_acbCtx (fperm% hm1)
  fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 u1, scrCap - u1, _, hsub1.1, hsub1.2.1, hsub1.2.2,
    fperm% [AcbCtxPtrs] ha1, fun aw m2 hawRes => ?_⟩
  dsimp only; rw [show (2 : BitVec 64) * 40 = 2#64 * 40#64 from rfl, hal80] at hawRes
  have hAwU : ∃ u2 : Nat, u1 + u2 ≤ scrCap ∧
      (aw ≠ 0#64 → u2 = 80 ∧ aw = scrPtr + BitVec.ofNat 64 u1) ∧
      (ArbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆
       region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat st loPtr lo0 ⋆ BigRat.AtRat st hiPtr hi0 ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m2 := by
    rcases hawRes with ⟨h0, hm2⟩ | ⟨hEq, _, hle, hm2⟩
    · refine ⟨0, by omega, fun h => absurd h0 h, ?_⟩
      simp only [Nat.add_zero, region_zero]
      have hA := acbCtxPtrs_to_arbCtx hsub1.1 hsub1.2.1 hsub1.2.2 (fperm% [AcbCtxPtrs] hm2)
      exact fperm% hA
    · refine ⟨80, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + 80 ≤ scrCap)
      have hadd : scrPtr + BitVec.ofNat 64 u1 + 80#64 = scrPtr + BitVec.ofNat 64 (u1 + 80) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, show scrCap - u1 - 80 = scrCap - (u1 + 80) by omega] at hm2
      have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2 (fperm% [AcbCtxPtrs] hm2)
      exact fperm% hA
  obtain ⟨u2, hu12Le, hAwT, hm2⟩ := hAwU
  have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu12Le
  obtain ⟨_, _, _, ha2⟩ := arbCtxPtrs_to_acbCtx (fperm% hm2)
  fsteps_straight; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (u1 + u2), scrCap - (u1 + u2), _,
    hsub2.1, hsub2.2.1, hsub2.2.2, fperm% [AcbCtxPtrs] ha2, fun zw m3 hzwRes => ?_⟩
  dsimp only; rw [show (2 : BitVec 64) * 80 = 2#64 * 80#64 from rfl, hal160] at hzwRes
  have hZwU : ∃ u3 : Nat, u1 + u2 + u3 ≤ scrCap ∧
      (zw ≠ 0#64 → u3 = 160 ∧ zw = scrPtr + BitVec.ofNat 64 (u1 + u2)) ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar
        (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆
       region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆
       AcbSlot encOutPtr ⋆ BigRat.AtRat st loPtr lo0 ⋆ BigRat.AtRat st hiPtr hi0 ⋆
       WithDom (FmpzPolyAtCap st pSfPtr P allocP) dP ⋆ R) m3 := by
    rcases hzwRes with ⟨h0, hm3⟩ | ⟨hEq, _, hle, hm3⟩
    · refine ⟨0, by omega, fun h => absurd h0 h, ?_⟩
      simp only [Nat.add_zero, region_zero]
      have hctx := qqbarCtxPtrs_pack hsub2.1 hsub2.2.1 hsub2.2.2 (fperm% hm3 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + u2)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + u2))) ⋆
         BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
         region (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆ _) m3)
      exact fperm% hctx
    · refine ⟨160, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + u2 + 160 ≤ scrCap)
      have hadd : scrPtr + BitVec.ofNat 64 (u1 + u2) + 160#64 =
          scrPtr + BitVec.ofNat 64 (u1 + u2 + 160) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, show scrCap - (u1 + u2) - 160 = scrCap - (u1 + u2 + 160) by omega] at hm3
      have hctx := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2 (fperm% hm3 :
        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
         cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
         cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + u2 + 160)) ⋆
         cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + u2 + 160))) ⋆
         BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
         region (scrPtr + BitVec.ofNat 64 (u1 + u2 + 160)) (scrCap - (u1 + u2 + 160)) ⋆ _) m3)
      exact fperm% hctx
  obtain ⟨u3, hu123Le, hZwT, hm3⟩ := hZwU
  have hMergeAll : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ PX) mX →
      (region scrPtr (u1 + u2 + u3) ⋆ PX) mX := fun {PX mX} h => by
    have h1 := region_merge_step (a := u1) (b := u2) (by omega)
      (fperm% h : (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ _) mX)
    have h2 := region_merge_step (a := u1 + u2) (b := u3) (by omega)
      (fperm% h1 :
        (region scrPtr (u1 + u2) ⋆ region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ _) mX)
    exact fperm% h2
  refine wp_join_vars1 (fun ok mF =>
    QbOuterInv ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr encOutPtr loPtr hiPtr pSfPtr
      scrCap allocP u1 u2 u3 st ar lo0 hi0 P dP R ok mF) ?_ ?_
  · rintro _ ok mF ⟨stF, hok01, hwfF, hExtF, hOkF, hFlF⟩
    rcases hok01 with rfl | rfl
    · have hArbF := qqbarCtxPtrs_to_arbCtx (fperm% (hFlF rfl))
      obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu123Le
        (fperm% hArbF : (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3))
          (scrCap - (u1 + u2 + u3)) ⋆ region scrPtr (u1 + u2 + u3) ⋆ _) mF)
      fsteps_straight; refine ⟨hok1, ?_⟩; fsteps_straight; refine ⟨hok2, ?_⟩; fsteps_straight
      have hctxF := qqbarCtxPtrs_of_arbCtx (fperm% hmRest :
        (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (AcbSlot encOutPtr ⋆ BigRat.Slot loPtr ⋆ BigRat.Slot hiPtr ⋆
            WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R))) _)
      dsimp only [Arg.val]
      exact (hQ 0#64 stF lo0 hi0 (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl (fperm% hctxF)
    · obtain ⟨lo', hi', enc, hPne, h1, h2, h3, h4, h5, hmOk⟩ := hOkF rfl
      have hArbF := qqbarCtxPtrs_to_arbCtx (fperm% hmOk)
      obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu123Le
        (fperm% hArbF : (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3))
          (scrCap - (u1 + u2 + u3)) ⋆ region scrPtr (u1 + u2 + u3) ⋆ _) mF)
      fsteps_straight; refine ⟨hok1, ?_⟩; fsteps_straight; refine ⟨hok2, ?_⟩; fsteps_straight
      have hctxF := qqbarCtxPtrs_of_arbCtx (fperm% hmRest :
        (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (AcbAt stF encOutPtr enc ⋆ BigRat.AtRat stF loPtr lo' ⋆ BigRat.AtRat stF hiPtr hi' ⋆
            WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R))) _)
      dsimp only [Arg.val]
      exact (hQ 1#64 stF lo' hi' enc _ (Or.inr rfl) hwfF hExtF).1 rfl hPne h1 h2 h3 h4 h5
        (fperm% hctxF)
  · intro J hJ
    exact qb_bisect_main_body_wp hEvalSgn hPull hMaxBits hSetFmpq hArbHull hArbZero
      hEvalDeriv hContainsZero hBrMid hAcbSet hRefine hwf hlo0hi0 hRwT hAwT hZwT
      hMergeAll hm3 hJ

end

end LeanQbe.T.Examples.Flint.Proofs
