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
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.QqbarRoots
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## Private Region Carve, BigRat Copy, & Math Helpers -/

private theorem qb_region96_to_bigRatSlots6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 96 ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆ R) m := by
  have h1 :=
    region_to_bigRatSlotsAtR 6 p (by decide) (by framecalc using hm : (region p (16 * 6) ⋆ R) m)
  simp only [BigRatSlotsAt] at h1
  have ha2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : p + 64#64 + 16#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha2, ha3, ha4, ha5] at h1; framecalc using h1

private theorem qb_bigRatSlots6_to_region96 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
     BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆ R) m) :
    (region p 96 ⋆ R) m := by
  have ha2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : p + 64#64 + 16#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h1 : (BigRatSlotsAt p 6 ⋆ R) m := by
    simp only [BigRatSlotsAt]; rw [ha2, ha3, ha4, ha5]; framecalc using hm
  exact bigRatSlotsAt_to_regionR 6 p (by decide) h1

private theorem qb_region80_to_arbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region40_to_arbSlot ha, q_region40_to_arbSlot hb⟩, h2⟩
  framecalc using h12

private theorem qb_arbSlots2_to_region80 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 80 m1 := by
    rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_arbSlot_to_region40 ha, q_arbSlot_to_region40 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem qb_region160_to_acbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 160 ⋆ R) m) : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region80_to_acbSlot ha, q_region80_to_acbSlot hb⟩, h2⟩
  framecalc using h12

private theorem qb_acbSlots2_to_region160 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ AcbSlot (p + 80#64) ⋆ R) m) : (region p 160 ⋆ R) m := by
  have h0 : ((AcbSlot p ⋆ AcbSlot (p + 80#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 160 m1 := by
    rw [show (160 : Nat) = 80 + 80 by decide, region_split (by decide)]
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
  have hs := sep_mono (P := BigRat.AtRat st dst qOld) (P' := BigRat.Slot dst)
    (fun _ h => q_bigRatAtRat_to_slot h) (by framecalc using hm : (BigRat.AtRat st dst qOld ⋆ _) m)
  obtain ⟨hn, hd, h1, h2, h3, h4, h5⟩ := qb_copy_bigRat_slot
    (by framecalc using hs : (BigRat.Slot dst ⋆ BigRat.AtRat st src qNew ⋆ R) m)
  have h6 := sep_mono (P := BigRat.AtRat st src qNew) (P' := BigRat.Slot src)
    (fun _ h => q_bigRatAtRat_to_slot h)
    (by framecalc using h5 :
      (BigRat.AtRat st src qNew ⋆ _) (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd))
  exact ⟨hn, hd, h1, h2, h3, h4, by framecalc using h6⟩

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
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hEvalSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, P, allocP, dP, x, _, hwf, by
    framecalc using hu, fun rc st' m' hwf' hExt' hres hm' => ?_⟩
  have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
    (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
     cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
     cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
     FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' hwf' hExt' hres (by framecalc using hctx)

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
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨hne1, hne2, hne3, hPre⟩ := rootsBigRatBinPre_disj (by framecalc using hu :
    (BigRat.Slot outPtr ⋆ BigRat.AtRat st aPtr qa ⋆ BigRat.AtRat st bPtr qb ⋆ _) m)
  refine wp_call_spec hBrMid ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, _, hwf, by framecalc using hPre, fun rc st' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hm'
    unfold RootsBigRatBinPost RootsBigRatBinRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' m' h01 hwf' hExt').1 rfl (by framecalc using hctx)
  · rintro rfl hm'
    unfold RootsBigRatBinFail RootsBigRatBinRest at hm'
    simp only [hne1, hne2, hne3, ↓reduceIte] at hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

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
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hPull ?_; dsimp only [vals, Arg.val]
  refine ⟨st, qe, qo, P, allocP, dP, _, hwf, hsgn, by framecalc using hu,
    fun rc st' qe' m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hlt hgt hsgn' hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact hK 1#64 st' qe' m' h01 hwf' hExt' (fun _ => ⟨hlt, hgt, hsgn'⟩) (by framecalc using hctx)
  · rintro rfl hm'
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hm' :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact hK 0#64 st' qe m' h01 hwf' hExt' (fun h => absurd h (by decide)) (by framecalc using hctx)

/-! ## Fn 9: `qqbar_bisect_refine_real` -/

private def qbBisectStepExpr {rs : List Ty}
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
    (h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64)
    (h16_3 : BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64)
    (h16_4 : BitVec.signExtend 64 (4 : BitVec 32) * 16 = 64#64)
    (h16_5 : BitVec.signExtend 64 (5 : BitVec 32) * 16 = 80#64)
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
      (∃ (stB : PoolState) (loB hiB : Rat),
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
           WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆ R) mBrk)) → JBrk (ok, r', ()) mBrk)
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
    wp_unfold; rw [h16_3]
    refine qb_br_mid_ctx_disj_call hBrMid hwfD (by framecalc using hmBis)
      (fun rM stM mM _ hwfM hExtDM => ⟨?_, ?_⟩)
    · rintro rfl hmM
      have hExt0M := PoolState.Extends.trans hExt0D hExtDM
      have hPM := sep_mono (P' := WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtDM h)
        (by framecalc using hmM : (WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ _) mM)
      fbranch hrMfail hrMok
      · exact absurd hrMfail (by decide)
      · wp_unfold; rw [h16_3]
        refine qb_eval_sgn_ctx_call hEvalSgn hwfM (by framecalc using hPM)
          (fun sm stS mS hwfS hExtMS hsm hmS => ?_)
        have hExt0S := PoolState.Extends.trans hExt0M hExtMS
        have hloS :=
          sep_mono (P' := BigRat.AtRat stS loPtr qLo) (fun _ h => BigRat.At.mono hExtMS h)
          (by framecalc using hmS : (BigRat.AtRat stM loPtr qLo ⋆ _) mS)
        have hhiS :=
          sep_mono (P' := BigRat.AtRat stS hiPtr qHi) (fun _ h => BigRat.At.mono hExtMS h)
          (by framecalc using hloS : (BigRat.AtRat stM hiPtr qHi ⋆ _) mS)
        fbranch hsmOom hsmOk
        · have hmidS :=
            sep_mono (P' := BigRat.Slot (rw + 48#64)) (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hhiS : (BigRat.AtRat stS (rw + 48#64) ((qLo + qHi) / 2) ⋆ _) mS)
          wp_unfold
          exact hBrk 0#64 round mS ⟨stS, qLo, qHi, Or.inl rfl, hwfS, hExt0S,
            fun h => absurd h (by decide), fun _ => by framecalc using hmidS⟩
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
            wp_unfold
            exact hBack (round + 1#64) mNext (by rw [q_bv64_add1_toNat (by omega)]; omega)
              ⟨stN, qLo', qHi', by rw [q_bv64_add1_toNat (by omega)]; omega,
                hwfN, hExt0N, fun _ => ⟨h1, h2, h3, h4⟩, hmN⟩
          · intro Jnext hJnext
            fbranch hsm0 hsmNz
            · have hmidZero : evalZPoly P ((qLo + qHi) / 2) = 0 := by
                apply (zPolySgnRat_zero_iff P _).mp
                rcases qb_sgn_cases P ((qLo + qHi) / 2) with h | h | h
                · rw [h] at hsmEq; rw [hsmEq] at hsm0; exact absurd hsm0 (by decide)
                · exact h
                · rw [h] at hsmEq; rw [hsmEq] at hsm0; exact absurd hsm0 (by decide)
              wp_unfold; rw [h16_4, h16_3]
              refine qb_br_mid_ctx_disj_call hBrMid hwfS (by framecalc using hhiS)
                (fun r4 st4 m4 _ hwf4 hExtS4 => ⟨?_, ?_⟩)
              · rintro rfl hm4
                have hExt04 := PoolState.Extends.trans hExt0S hExtS4
                have hhi4 :=
                  sep_mono (P' := BigRat.AtRat st4 hiPtr qHi) (fun _ h => BigRat.At.mono hExtS4 h)
                  (by framecalc using hm4 : (BigRat.AtRat stS hiPtr qHi ⋆ _) m4)
                have hP4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP)
                  (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtS4 h)
                  (by
                    framecalc using hhi4 : (WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP ⋆ _) m4)
                fbranch hr4fail hr4ok
                · exact absurd hr4fail (by decide)
                · wp_unfold; rw [h16_5, h16_3]
                  refine qb_br_mid_ctx_disj_call hBrMid hwf4 (by framecalc using hP4)
                    (fun r5 st5 m5 _ hwf5 hExt45 => ⟨?_, ?_⟩)
                  · rintro rfl hm5
                    have hExt05 := PoolState.Extends.trans hExt04 hExt45
                    have hlo5 :=
                      sep_mono (P' := BigRat.AtRat st5 loPtr qLo) (fun _ h =>
                      BigRat.At.mono hExt45 h)
                      (by framecalc using hm5 : (BigRat.AtRat st4 loPtr qLo ⋆ _) m5)
                    have hrw4_5 :=
                      sep_mono (P' := BigRat.AtRat st5 (rw + 64#64) ((qLo + (qLo + qHi) / 2) / 2))
                      (fun _ h => BigRat.At.mono hExt45 h)
                      (by framecalc using hlo5 : (BigRat.AtRat st4 (rw + 64#64) _ ⋆ _) m5)
                    have hP5 := sep_mono (P' := WithDom (FmpzPolyAtCap st5 pSfPtr P allocP) dP)
                      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt45 h)
                      (by
                        framecalc using hrw4_5 : (WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆
                        _) m5)
                    fbranch hr5fail hr5ok
                    · exact absurd hr5fail (by decide)
                    · obtain ⟨hn4, hd4, hl4n, hs4n, hl4d, hs4d, hmCp4⟩ := qb_copy_bigRat_over
                        (by framecalc using hP5 : (BigRat.AtRat st5 loPtr qLo ⋆
                          BigRat.AtRat st5 (rw + 64#64) _ ⋆ _) m5)
                      wp_unfold; refine ⟨hn4, hl4n, hs4n, hd4, hl4d, hs4d, ?_⟩
                      generalize storeMem (storeMem m5 i64 loPtr hn4) i64 (loPtr + 8#64) hd4 =
                        m5a at hmCp4 ⊢
                      obtain ⟨hn5, hd5, hl5n, hs5n, hl5d, hs5d, hmCp5⟩ := qb_copy_bigRat_over
                        (by framecalc using hmCp4 : (BigRat.AtRat st5 hiPtr qHi ⋆
                          BigRat.AtRat st5 (rw + 80#64) _ ⋆ _) m5a)
                      refine ⟨hn5, hl5n, hs5n, hd5, hl5d, hs5d, ?_⟩
                      generalize storeMem (storeMem m5a i64 hiPtr hn5) i64 (hiPtr + 8#64) hd5 =
                        m5b at hmCp5 ⊢
                      have hmidS :=
                        sep_mono (P' := BigRat.Slot (rw + 48#64)) (fun _ h =>
                        q_bigRatAtRat_to_slot h)
                        (by framecalc using hmCp5 : (BigRat.AtRat st5 (rw + 48#64) _ ⋆ _) m5b)
                      obtain ⟨h1a, h1b⟩ := rat_mid_strict_between hloMid
                      obtain ⟨h2a, h2b⟩ := rat_mid_strict_between hmidHi
                      exact hJnext m5b ⟨st5, (qLo + (qLo + qHi) / 2) / 2,
                        ((qLo + qHi) / 2 + qHi) / 2,
                        hwf5, hExt05, by grind, by grind, by grind,
                        Or.inr (by rw [rat_mid_bisect_zero_inv]; exact hmidZero),
                        by framecalc using hmidS⟩
                  · rintro rfl hm5
                    have hExt05 := PoolState.Extends.trans hExt04 hExt45
                    have hlo5 :=
                      sep_mono (P' := BigRat.AtRat st5 loPtr qLo) (fun _ h =>
                      BigRat.At.mono hExt45 h)
                      (by framecalc using hm5 : (BigRat.AtRat st4 loPtr qLo ⋆ _) m5)
                    have hmidS :=
                      sep_mono (P' := BigRat.Slot (rw + 48#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                      (by framecalc using hlo5 : (BigRat.AtRat st5 (rw + 48#64) _ ⋆ _) m5)
                    have hr4S :=
                      sep_mono (P' := BigRat.Slot (rw + 64#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                      (by framecalc using hmidS : (BigRat.AtRat st4 (rw + 64#64) _ ⋆ _) m5)
                    have hP5 := sep_mono (P' := WithDom (FmpzPolyAtCap st5 pSfPtr P allocP) dP)
                      (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt45 h)
                      (by
                        framecalc using hr4S : (WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆
                        _) m5)
                    fbranch hr5fail hr5ok
                    · wp_unfold
                      exact hBrk 0#64 round m5 ⟨st5, qLo, qHi, Or.inl rfl, hwf5, hExt05,
                        fun h => absurd h (by decide), fun _ => by framecalc using hP5⟩
                    · exact absurd rfl hr5ok
              · rintro rfl hm4
                have hExt04 := PoolState.Extends.trans hExt0S hExtS4
                have hhi4 :=
                  sep_mono (P' := BigRat.AtRat st4 hiPtr qHi) (fun _ h => BigRat.At.mono hExtS4 h)
                  (by framecalc using hm4 : (BigRat.AtRat stS hiPtr qHi ⋆ _) m4)
                have hmidS :=
                  sep_mono (P' := BigRat.Slot (rw + 48#64)) (fun _ h => q_bigRatAtRat_to_slot h)
                  (by framecalc using hhi4 : (BigRat.AtRat st4 (rw + 48#64) _ ⋆ _) m4)
                have hP4 := sep_mono (P' := WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP)
                  (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtS4 h)
                  (by
                    framecalc using hmidS : (WithDom (FmpzPolyAtCap stS pSfPtr P allocP) dP ⋆ _) m4)
                fbranch hr4fail hr4ok
                · wp_unfold
                  exact hBrk 0#64 round m4 ⟨st4, qLo, qHi, Or.inl rfl, hwf4, hExt04,
                    fun h => absurd h (by decide), fun _ => by framecalc using hP4⟩
                · exact absurd rfl hr4ok
            · have hsmInt : zPolySgnRat P ((qLo + qHi) / 2) = -1 ∨
                zPolySgnRat P ((qLo + qHi) / 2) = 1 := by
                rcases qb_sgn_cases P ((qLo + qHi) / 2) with h | h | h
                · exact Or.inl h
                · rw [h] at hsmEq; exact absurd (hsmEq.trans (by decide)) hsmNz
                · exact Or.inr h
              have hbrSgn : zPolySgnRat P qLo = zPolySgnRat P lo0 ∧
                  zPolySgnRat P qHi = zPolySgnRat P hi0 := by
                rcases hbrInv with h | h0
                · exact h
                · exfalso; have h0' := (zPolySgnRat_zero_iff P _).mpr h0
                  rcases hsmInt with h1 | h1 <;> rw [h0'] at h1 <;> omega
              refine wp_join0 (fun mX => Jnext () mX) (fun _ _ h => h) (fun _ hJnext2 => ?_)
              fbranch hsmEqLo hsmNeLo
              · have hsmLo : zPolySgnRat P ((qLo + qHi) / 2) = zPolySgnRat P lo0 := by
                  rcases hsmInt with h1 | h1 <;> rcases hsloInt with h2 | h2 <;>
                    rw [h1] at hsmEq <;> rw [h2] at hsloEq <;> (try exact h1.trans h2.symm)
                  all_goals rw [hsmEq, hsloEq] at hsmEqLo; exact absurd hsmEqLo (by decide)
                obtain ⟨hn3, hd3, hl3n, hs3n, hl3d, hs3d, hmCp3⟩ := qb_copy_bigRat_over
                  (by framecalc using hhiS : (BigRat.AtRat stS loPtr qLo ⋆
                    BigRat.AtRat stS (rw + 48#64) ((qLo + qHi) / 2) ⋆ _) mS)
                wp_unfold; rw [show (3 : BitVec 64) * 16 = 48#64 from by decide]
                refine ⟨hn3, hl3n, hs3n, hd3, hl3d, hs3d, ?_⟩
                exact hJnext2 _ (hJnext _ ⟨stS, (qLo + qHi) / 2, qHi, hwfS, hExt0S,
                  by grind, hmidHi, hhiHi0L, Or.inl ⟨hsmLo, hbrSgn.2⟩,
                  by framecalc using hmCp3⟩)
              · have hsmHi : zPolySgnRat P ((qLo + qHi) / 2) = zPolySgnRat P hi0 := by
                  rcases hsmInt with h1 | h1 <;> rcases hsloInt with h2 | h2 <;>
                    rcases hshiInt with h3 | h3 <;>
                    (try exact absurd (h2.trans h3.symm) hsgnOpp) <;>
                    (try exact h1.trans h3.symm)
                  all_goals rw [h1] at hsmEq; rw [h2] at hsloEq
                  all_goals exact absurd (hsmEq.trans hsloEq.symm) hsmNeLo
                obtain ⟨hn3, hd3, hl3n, hs3n, hl3d, hs3d, hmCp3⟩ := qb_copy_bigRat_over
                  (by framecalc using hhiS : (BigRat.AtRat stS hiPtr qHi ⋆
                    BigRat.AtRat stS (rw + 48#64) ((qLo + qHi) / 2) ⋆ _) mS)
                wp_unfold; rw [show (3 : BitVec 64) * 16 = 48#64 from by decide]
                refine ⟨hn3, hl3n, hs3n, hd3, hl3d, hs3d, ?_⟩
                exact hJnext2 _ (hJnext _ ⟨stS, qLo, (qLo + qHi) / 2, hwfS, hExt0S,
                  hlo0L, hloMid, by grind, Or.inl ⟨hbrSgn.1, hsmHi⟩,
                  by framecalc using hmCp3⟩)
    · rintro rfl hmM
      have hExt0M := PoolState.Extends.trans hExt0D hExtDM
      have hPM := sep_mono (P' := WithDom (FmpzPolyAtCap stM pSfPtr P allocP) dP)
        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtDM h)
        (by framecalc using hmM : (WithDom (FmpzPolyAtCap stD pSfPtr P allocP) dP ⋆ _) mM)
      fbranch hrMfail hrMok
      · wp_unfold
        exact hBrk 0#64 round mM ⟨stM, qLo, qHi, Or.inl rfl, hwfM, hExt0M,
          fun h => absurd h (by decide), fun _ => by framecalc using hPM⟩
      · exact absurd rfl hrMok
  · intro _ hJbis
    wp_unfold; rw [h80_1]
    refine wp_call_spec hEvalDeriv ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160),
      scrCap - (96 + 80 + 160), stC, P, allocP, dP,
      (vHull, .ball (RatBall.point 0)), _, hwfC,
      by framecalc using hzw0Pack, fun rD stD vD mD _ hwfD hExtCD => ⟨?_, ?_⟩⟩
    · rintro rfl hvD hmD
      have hExt0D := PoolState.Extends.trans hExt0C hExtCD
      have hloD := sep_mono (P' := BigRat.AtRat stD loPtr qLo) (fun _ h => BigRat.At.mono hExtCD h)
        (by framecalc using hmD : (BigRat.AtRat stC loPtr qLo ⋆ _) mD)
      have hhiD := sep_mono (P' := BigRat.AtRat stD hiPtr qHi) (fun _ h => BigRat.At.mono hExtCD h)
        (by framecalc using hloD : (BigRat.AtRat stC hiPtr qHi ⋆ _) mD)
      have hctxD := qqbarCtxPtrs_of_arbCtx (by framecalc using hhiD :
        (ArbCtxPtrs arbPtr poolPtr stD (scrPtr + BitVec.ofNat 64 (96 + 80 + 160))
          (scrCap - (96 + 80 + 160)) ⋆ _) mD)
      fbranch hrDok hrDfail
      · obtain ⟨_, _, _, huD⟩ := qqbarCtxPtrs_unpack (by framecalc using hctxD :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆ _) mD)
        wp_unfold; rw [h80_1]
        refine wp_call_spec hContainsZero ?_; dsimp only [vals, Arg.val]
        refine ⟨stD, vD, _, hwfD, by framecalc using huD, fun cz _ hczSound => ?_⟩
        have hzw1S :=
          q_acbAt_to_slot_sep (by framecalc using hctxD : (AcbAt stD (zw + 80#64) vD ⋆ _) mD)
        fbranch hcz0 hczNz
        · have hbrOr : evalZPoly P qLo * evalZPoly P qHi < 0 ∨
              evalZPoly P ((qLo + qHi) / 2) = 0 := by
            rcases hbrInv with ⟨h1, h2⟩ | h0
            · exact Or.inl (qb_sgn_opp_mul_neg (h1 ▸ hsloInt) (h2 ▸ hshiInt) (by
                rw [h1, h2]; exact hsgnOpp))
            · exact Or.inr h0
          obtain ⟨hPne', hmulNeg', hRootEx⟩ := zPoly_bisect_cert_sound
            hloHiL hbrOr (hHullLo _ hvLo) (hHullHi _ hvHi) hvD (hczSound hcz0)
          wp_unfold
          exact hBrk 1#64 round mD ⟨stD, qLo, qHi, Or.inr rfl, hwfD, hExt0D,
            fun _ => ⟨(vHull, .ball (RatBall.point 0)), hPne', hlo0L, hloHiL,
              hhiHi0L, hmulNeg', hRootEx, by framecalc using hzw1S⟩,
            fun h => absurd h (by decide)⟩
        · have hzw0S := q_acbAt_to_slot_sep (by framecalc using hzw1S :
            (AcbAt stD zw (vHull, .ball (RatBall.point 0)) ⋆ _) mD)
          wp_unfold; exact hJbis mD ⟨stD, hwfD, hExt0D, by framecalc using hzw0S⟩
      · exact absurd hrDfail (by decide)
    · rintro rfl hmD
      have hExt0D := PoolState.Extends.trans hExt0C hExtCD
      have hloD := sep_mono (P' := BigRat.AtRat stD loPtr qLo) (fun _ h => BigRat.At.mono hExtCD h)
        (by framecalc using hmD : (BigRat.AtRat stC loPtr qLo ⋆ _) mD)
      have hhiD := sep_mono (P' := BigRat.AtRat stD hiPtr qHi) (fun _ h => BigRat.At.mono hExtCD h)
        (by framecalc using hloD : (BigRat.AtRat stC hiPtr qHi ⋆ _) mD)
      have hzw0S := q_acbAt_to_slot_sep (by framecalc using hhiD :
        (AcbAt stD zw (vHull, .ball (RatBall.point 0)) ⋆ _) mD)
      have hctxD := qqbarCtxPtrs_of_arbCtx (by framecalc using hzw0S :
        (ArbCtxPtrs arbPtr poolPtr stD (scrPtr + BitVec.ofNat 64 (96 + 80 + 160))
          (scrCap - (96 + 80 + 160)) ⋆ _) mD)
      fbranch hrDok hrDfail
      · exact absurd rfl hrDok
      · wp_unfold; exact hJbis mD ⟨stD, hwfD, hExt0D, by framecalc using hctxD⟩

private def qbBisectRoundLoopExpr {rs : List Ty}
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
      (∃ (stB : PoolState) (loB hiB : Rat),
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
           WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆ R) mBrk)) → JBrk (ok, r', ()) mBrk) :
    wp Γ Q X (qbBisectRoundLoopExpr poolPtr arbPtr loPtr hiPtr pSfPtr rw aw zw slo pulled2
      wpPrec JBrk) m7 := by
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
    fbranch hpulledNz hpulledZ
    · have hp2Eq1 : pulled2 = 1#64 := by
        rcases hp201 with h0 | h1; exact absurd h0 hpulledNz; exact h1
      obtain ⟨hlo0L, hloHiL, hhiHi0L, hbrInv⟩ := hInvL hp2Eq1
      fbranch hroundLt hroundGe
      · have hroundLt80 : round.toNat < 80 := by
          rw [show (80 : BitVec 64).toNat = 80 from rfl] at hroundLt; exact hroundLt
        have h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 := by decide
        have h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 := by decide
        have h16_3 : BitVec.signExtend 64 (3 : BitVec 32) * 16 = 48#64 := by decide
        have h16_4 : BitVec.signExtend 64 (4 : BitVec 32) * 16 = 64#64 := by decide
        have h16_5 : BitVec.signExtend 64 (5 : BitVec 32) * 16 = 80#64 := by decide
        have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hmL :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
            (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆ _) mL)
        refine wp_call_spec hSetFmpq ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160), stL,
          scrCap - (96 + 80 + 160), qLo, _, hwfL, by framecalc using hAC,
          fun rA stA vLo mA _ hwfA hExtLA => ⟨?_, ?_⟩⟩
        · rintro rfl hvLo hmA
          have hExt0A := PoolState.Extends.trans hExt0L hExtLA
          have hhiA :=
            sep_mono (P' := BigRat.AtRat stA hiPtr qHi) (fun _ h => BigRat.At.mono hExtLA h)
            (by framecalc using hmA : (BigRat.AtRat stL hiPtr qHi ⋆ _) mA)
          have hPA := sep_mono (P' := WithDom (FmpzPolyAtCap stA pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLA h)
            (by framecalc using hhiA : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) mA)
          fbranch hrAfail hrAok
          · exact absurd hrAfail (by decide)
          · wp_unfold; rw [h40_1]
            refine wp_call_spec hSetFmpq ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160), stA,
              scrCap - (96 + 80 + 160), qHi, _, hwfA, by framecalc using hPA,
              fun rB stB vHi mB _ hwfB hExtAB => ⟨?_, ?_⟩⟩
            · rintro rfl hvHi hmB
              have hExt0B := PoolState.Extends.trans hExt0A hExtAB
              have hloB :=
                sep_mono (P' := BigRat.AtRat stB loPtr qLo) (fun _ h => BigRat.At.mono hExtAB h)
                (by framecalc using hmB : (BigRat.AtRat stA loPtr qLo ⋆ _) mB)
              have hvLoB := sep_mono (P' := ArbAt stB aw vLo) (fun _ h => q_arbAt_mono hExtAB h)
                (by framecalc using hloB : (ArbAt stA aw vLo ⋆ _) mB)
              have hPB := sep_mono (P' := WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtAB h)
                (by framecalc using hvLoB : (WithDom (FmpzPolyAtCap stA pSfPtr P allocP) dP ⋆ _) mB)
              fbranch hrBfail hrBok
              · exact absurd hrBfail (by decide)
              · have hzwU := q_acbSlot_unpack (by framecalc using hPB : (AcbSlot zw ⋆ _) mB)
                wp_unfold; rw [h40_1]
                refine wp_call_spec hArbHull ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160),
                  scrCap - (96 + 80 + 160), stB, vLo, vHi, _, hwfB,
                  by framecalc using hzwU, fun rC stC vHull mC _ hwfC hExtBC => ⟨?_, ?_⟩⟩
                · rintro rfl hHullLo hHullHi hmC
                  have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                  have hloC :=
                    sep_mono (P' := BigRat.AtRat stC loPtr qLo) (fun _ h => BigRat.At.mono hExtBC h)
                    (by framecalc using hmC : (BigRat.AtRat stB loPtr qLo ⋆ _) mC)
                  have hhiC :=
                    sep_mono (P' := BigRat.AtRat stC hiPtr qHi) (fun _ h => BigRat.At.mono hExtBC h)
                    (by framecalc using hloC : (BigRat.AtRat stB hiPtr qHi ⋆ _) mC)
                  have hPC := sep_mono (P' := WithDom (FmpzPolyAtCap stC pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtBC h)
                    (by
                      framecalc using hhiC : (WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆
                      _) mC)
                  have haw0S :=
                    q_arbAt_to_slot_sep (by framecalc using hPC : (ArbAt stC aw vLo ⋆ _) mC)
                  have haw1S :=
                    q_arbAt_to_slot_sep (by
                    framecalc using haw0S : (ArbAt stC (aw + 40#64) vHi ⋆ _) mC)
                  fbranch hrCfail hrCok
                  · exact absurd hrCfail (by decide)
                  · wp_unfold
                    refine wp_call_spec hArbZero ?_; dsimp only [vals, Arg.val]
                    refine ⟨stC, _, hwfC, by framecalc using haw1S, fun mZ hmZ => ?_⟩
                    have hzw0Pack := q_acbAt_pack (p := zw) (by framecalc using hmZ :
                      (ArbAt stC zw vHull ⋆ ArbAt stC (zw + 40#64) (.ball (RatBall.point 0)) ⋆
                        _) mZ)
                    -- Join after `if (eval_deriv != 0 && contains_zero == 0) { ok = 1; break; }`
                    dsimp only
                    exact qb_bisect_step_mid_wp hEvalSgn hEvalDeriv hContainsZero hBrMid
                      hwfC hExt0C hroundLt80 hlo0L hloHiL hhiHi0L hsloInt hshiInt hsloEq
                      hsgnOpp hbrInv hvLo hvHi hHullLo hHullHi h80_1 h16_3 h16_4 h16_5
                      (by framecalc using hzw0Pack) hBrk
                      (fun r' mN hlt ⟨stL, qLo', qHi', hrLe', hwfL', hExt0L', hInv', hmN⟩ =>
                        hBack r' mN hlt ⟨stL, qLo', qHi', hrLe', hwfL', hExt0L',
                          fun _ => hInv' rfl, hmN⟩)
                · rintro rfl hmC
                  have hExt0C := PoolState.Extends.trans hExt0B hExtBC
                  have hloC :=
                    sep_mono (P' := BigRat.AtRat stC loPtr qLo) (fun _ h => BigRat.At.mono hExtBC h)
                    (by framecalc using hmC : (BigRat.AtRat stB loPtr qLo ⋆ _) mC)
                  have hhiC :=
                    sep_mono (P' := BigRat.AtRat stC hiPtr qHi) (fun _ h => BigRat.At.mono hExtBC h)
                    (by framecalc using hloC : (BigRat.AtRat stB hiPtr qHi ⋆ _) mC)
                  have hPC := sep_mono (P' := WithDom (FmpzPolyAtCap stC pSfPtr P allocP) dP)
                    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtBC h)
                    (by
                      framecalc using hhiC : (WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆
                      _) mC)
                  have haw0S :=
                    q_arbAt_to_slot_sep (by framecalc using hPC : (ArbAt stC aw vLo ⋆ _) mC)
                  have haw1S :=
                    q_arbAt_to_slot_sep (by
                    framecalc using haw0S : (ArbAt stC (aw + 40#64) vHi ⋆ _) mC)
                  have hzwP :=
                    q_acbSlot_pack (p := zw) (by
                    framecalc using haw1S : (ArbSlot zw ⋆ ArbSlot (zw + 40#64) ⋆ _) mC)
                  have hctxC := qqbarCtxPtrs_of_arbCtx (by framecalc using hzwP :
                    (ArbCtxPtrs arbPtr poolPtr stC (scrPtr + BitVec.ofNat 64 (96 + 80 + 160))
                      (scrCap - (96 + 80 + 160)) ⋆ _) mC)
                  fbranch hrCfail hrCok
                  · wp_unfold
                    exact hBrk 0#64 round mC ⟨stC, qLo, qHi, Or.inl rfl, hwfC, hExt0C,
                      fun h => absurd h (by decide), fun _ => by framecalc using hctxC⟩
                  · exact absurd rfl hrCok
            · rintro rfl hmB
              have hExt0B := PoolState.Extends.trans hExt0A hExtAB
              have hloB :=
                sep_mono (P' := BigRat.AtRat stB loPtr qLo) (fun _ h => BigRat.At.mono hExtAB h)
                (by framecalc using hmB : (BigRat.AtRat stA loPtr qLo ⋆ _) mB)
              have haw0S :=
                q_arbAt_to_slot_sep (by framecalc using hloB : (ArbAt stA aw vLo ⋆ _) mB)
              have hPB := sep_mono (P' := WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP)
                (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtAB h)
                (by framecalc using haw0S : (WithDom (FmpzPolyAtCap stA pSfPtr P allocP) dP ⋆ _) mB)
              have hctxB := qqbarCtxPtrs_of_arbCtx (by framecalc using hPB :
                (ArbCtxPtrs arbPtr poolPtr stB (scrPtr + BitVec.ofNat 64 (96 + 80 + 160))
                  (scrCap - (96 + 80 + 160)) ⋆ _) mB)
              fbranch hrBfail hrBok
              · wp_unfold
                exact hBrk 0#64 round mB ⟨stB, qLo, qHi, Or.inl rfl, hwfB, hExt0B,
                  fun h => absurd h (by decide), fun _ => by framecalc using hctxB⟩
              · exact absurd rfl hrBok
        · rintro rfl hmA
          have hExt0A := PoolState.Extends.trans hExt0L hExtLA
          have hhiA :=
            sep_mono (P' := BigRat.AtRat stA hiPtr qHi) (fun _ h => BigRat.At.mono hExtLA h)
            (by framecalc using hmA : (BigRat.AtRat stL hiPtr qHi ⋆ _) mA)
          have hPA := sep_mono (P' := WithDom (FmpzPolyAtCap stA pSfPtr P allocP) dP)
            (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtLA h)
            (by framecalc using hhiA : (WithDom (FmpzPolyAtCap stL pSfPtr P allocP) dP ⋆ _) mA)
          have hctxA := qqbarCtxPtrs_of_arbCtx (by framecalc using hPA :
            (ArbCtxPtrs arbPtr poolPtr stA (scrPtr + BitVec.ofNat 64 (96 + 80 + 160))
              (scrCap - (96 + 80 + 160)) ⋆ _) mA)
          fbranch hrAfail hrAok
          · wp_unfold
            exact hBrk 0#64 round mA ⟨stA, qLo, qHi, Or.inl rfl, hwfA, hExt0A,
              fun h => absurd h (by decide), fun _ => by framecalc using hctxA⟩
          · exact absurd rfl hrAok
      · wp_unfold
        exact hBrk 0#64 round mL ⟨stL, qLo, qHi, Or.inl rfl, hwfL, hExt0L,
          fun h => absurd h (by decide), fun _ => hmL⟩
    · wp_unfold
      exact hBrk 0#64 round mL ⟨stL, qLo, qHi, Or.inl rfl, hwfL, hExt0L,
        fun h => absurd h (by decide), fun _ => hmL⟩
  · intro _ hJlp; wp_unfold
    exact hJlp 0#64 m7 ⟨st4, qLo1, hi1, by decide, hwf4, hExt04, fun h1 => by
      obtain ⟨hlo0lt1, hlo1hi1, hhi1hi0, hslo1, hshi1⟩ := hp2Ok h1
      exact ⟨hlo0lt1, hlo1hi1, hhi1hi0, Or.inl ⟨hslo1, hshi1⟩⟩, hm7⟩

private def qbBisectMainBodyExpr {rs : List Ty}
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
      (∃ (stF : PoolState), (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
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
           WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF)) → J (ok, ()) mF) :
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
    have hM := hMergeAll (by framecalc using hmX :
      (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ _) mX)
    have hl := sep_mono (P' := BigRat.Slot loPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hM : (BigRat.AtRat stX loPtr lo0 ⋆ _) mX)
    have hh := sep_mono (P' := BigRat.Slot hiPtr) (fun _ h => q_bigRatAtRat_to_slot h)
      (by framecalc using hl : (BigRat.AtRat stX hiPtr hi0 ⋆ _) mX)
    exact hJ 0#64 mX ⟨stX, Or.inl rfl, hwfX, hExtX, fun h => absurd h (by decide),
      fun _ => by framecalc using hh⟩
  fbranch hrwNz hrwZ
  · fbranch hawNz hawZ
    · fbranch hzwNz hzwZ
      · -- All 3 scratch regions allocated (`96 + 80 + 160 = 336` B)
        obtain ⟨hu1Eq, hrwEq⟩ := hRwT hrwNz
        obtain ⟨hu2Eq, hawEq⟩ := hAwT hawNz
        obtain ⟨hu3Eq, hzwEq⟩ := hZwT hzwNz
        subst hu1Eq; subst hu2Eq; subst hu3Eq
        have hR6 :=
          qb_region96_to_bigRatSlots6 (by rw [hrwEq]; framecalc using hm3 : (region rw 96 ⋆ _) m3)
        have hA2 :=
          qb_region80_to_arbSlots2 (by rw [hawEq]; framecalc using hR6 : (region aw 80 ⋆ _) m3)
        have hZ2 :=
          qb_region160_to_acbSlots2 (by rw [hzwEq]; framecalc using hA2 : (region zw 160 ⋆ _) m3)
        have hCollapse336 : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
            (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
             BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
             ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ PX) mX →
            (region scrPtr (96 + 80 + 160) ⋆ PX) mX := fun {PX mX} h => by
          have h1 := qb_bigRatSlots6_to_region96
            (by framecalc using h : (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆
              BigRat.Slot (rw + 32#64) ⋆ BigRat.Slot (rw + 48#64) ⋆
              BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆ _) mX)
          have h2 := qb_arbSlots2_to_region80
            (by framecalc using h1 : (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ _) mX)
          have h3 := qb_acbSlots2_to_region160
            (by framecalc using h2 : (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mX)
          rw [hrwEq, hawEq, hzwEq] at h3
          exact hMergeAll (by framecalc using h3 :
            (region scrPtr 96 ⋆ region (scrPtr + BitVec.ofNat 64 96) 80 ⋆
             region (scrPtr + BitVec.ofNat 64 (96 + 80)) 160 ⋆ _) mX)
        -- `slo = qqbar_eval_zpoly_sgn(pool, rw, p_sf, lo)`, `shi = qqbar_eval_zpoly_sgn(pool, rw,
        -- p_sf, hi)`
        refine qb_eval_sgn_ctx_call hEvalSgn hwf (by framecalc using hZ2)
          (fun slo st1 m4 hwf1 hExt1 hslo hm4 => ?_)
        have hm4' := sep_mono (P' := BigRat.AtRat st1 hiPtr hi0) (fun _ h => BigRat.At.mono hExt1 h)
          (by framecalc using hm4 : (BigRat.AtRat st hiPtr hi0 ⋆ _) m4)
        refine qb_eval_sgn_ctx_call hEvalSgn hwf1 (by framecalc using hm4')
          (fun shi st2 m5 hwf2 hExt12 hshi hm5 => ?_)
        have hExt02 := PoolState.Extends.trans hExt1 hExt12
        have hm5' :=
          sep_mono (P' := BigRat.AtRat st2 loPtr lo0) (fun _ h => BigRat.At.mono hExt12 h)
          (by framecalc using hm5 : (BigRat.AtRat st1 loPtr lo0 ⋆ _) m5)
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
          have hC := hCollapse336 (by framecalc using hmX :
            (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
             BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
             ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mX)
          exact hJ 0#64 mX ⟨stX, Or.inl rfl, hwfX, hExtX, fun h => absurd h (by decide),
            fun _ => by framecalc using hC⟩
        have hFailAt : ∀ {stX : PoolState} {qL qH : Rat} {mX : Mem 64}, stX.Wf → st.Extends stX →
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stX ar
              (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
             BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
             BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆ BigRat.Slot (rw + 80#64) ⋆
             ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
             AcbSlot encOutPtr ⋆ BigRat.AtRat stX loPtr qL ⋆ BigRat.AtRat stX hiPtr qH ⋆
             WithDom (FmpzPolyAtCap stX pSfPtr P allocP) dP ⋆ R) mX → J2 (0#64, ()) mX := by
          intro stX qL qH mX hwfX hExtX hmX
          have h1 := sep_mono (P' := BigRat.Slot loPtr) (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using hmX : (BigRat.AtRat stX loPtr qL ⋆ _) mX)
          have h2 := sep_mono (P' := BigRat.Slot hiPtr) (fun _ h => q_bigRatAtRat_to_slot h)
            (by framecalc using h1 : (BigRat.AtRat stX hiPtr qH ⋆ _) mX)
          exact hFailSlots hwfX hExtX (by framecalc using h2)
        -- `if (slo != -2 && shi != -2 && slo != 0 && shi != 0 && slo != shi)`
        wp_unfold; fbranch hsloNe2 hsloEq2
        · fbranch hshiNe2 hshiEq2
          · fbranch hsloNz hsloZ
            · fbranch hshiNz hshiZ
              · fbranch hsloNeShi hsloEqShi
                · -- Valid opposite nonzero signs at `lo0`, `hi0`!
                  rcases hslo with h2 | hsloEq; · exact absurd h2 hsloNe2
                  rcases hshi with h2 | hshiEq; · exact absurd h2 hshiNe2
                  have hsloInt : zPolySgnRat P lo0 = -1 ∨ zPolySgnRat P lo0 = 1 := by
                    rcases qb_sgn_cases P lo0 with h | h | h
                    · exact Or.inl h
                    · rw [h] at hsloEq; exact absurd (hsloEq.trans (by decide)) hsloNz
                    · exact Or.inr h
                  have hshiInt : zPolySgnRat P hi0 = -1 ∨ zPolySgnRat P hi0 = 1 := by
                    rcases qb_sgn_cases P hi0 with h | h | h
                    · exact Or.inl h
                    · rw [h] at hshiEq; exact absurd (hshiEq.trans (by decide)) hshiNz
                    · exact Or.inr h
                  have hsloBv : slo = BitVec.ofInt 64 (-1) ∨ slo = 1#64 := by
                    rcases hsloInt with h | h <;> rw [h] at hsloEq
                    · exact Or.inl hsloEq
                    · exact Or.inr (hsloEq.trans (by decide))
                  have hshiBv : shi = BitVec.ofInt 64 (-1) ∨ shi = 1#64 := by
                    rcases hshiInt with h | h <;> rw [h] at hshiEq
                    · exact Or.inl hshiEq
                    · exact Or.inr (hshiEq.trans (by decide))
                  have hsgnOpp : zPolySgnRat P lo0 ≠ zPolySgnRat P hi0 := fun heq => by
                    rw [heq] at hsloEq; exact hsloNeShi (hsloEq.trans hshiEq.symm)
                  -- Pull `lo` inward toward `hi`, then pull `hi` inward toward `lo`
                  obtain ⟨hnH, hdH, hldHn, hsH1, hldHd, hsH2, hmCp1⟩ := qb_copy_bigRat_slot
                    (by framecalc using hm5' : (BigRat.Slot rw ⋆ BigRat.AtRat st2 hiPtr hi0 ⋆ _) m5)
                  rw [show rw + (0 : BitVec 64) * 16 = rw from by simp]
                  refine ⟨hnH, hldHn, hsH1, hdH, hldHd, hsH2, ?_⟩
                  generalize storeMem (storeMem m5 i64 rw hnH) i64 (rw + 8#64) hdH = m5' at hmCp1 ⊢
                  refine qb_pull_ctx_call hPull hwf2 hsloBv (by framecalc using hmCp1)
                    (fun pulled1 st3 qLo1 m6 hp101 hwf3 hExt23 hp1Res hm6 => ?_)
                  have hExt03 := PoolState.Extends.trans hExt02 hExt23
                  have hhi6 :=
                    sep_mono (P := BigRat.AtRat st2 hiPtr hi0) (P' := BigRat.AtRat st3 hiPtr hi0)
                    (fun _ h => BigRat.At.mono hExt23 h)
                    (by framecalc using hm6 : (BigRat.AtRat st2 hiPtr hi0 ⋆ _) m6)
                  have hp1Ok : pulled1 = 1#64 →
                      lo0 < qLo1 ∧ qLo1 < hi0 ∧ zPolySgnRat P qLo1 = zPolySgnRat P lo0 := by
                    intro h1
                    obtain ⟨hlt, _, hslo1⟩ := hp1Res h1
                    obtain ⟨hlo0lt1, hlo1lthi0⟩ := hlt hlo0hi0
                    have hslo1Int : zPolySgnRat P qLo1 = zPolySgnRat P lo0 := by
                      rcases qb_sgn_cases P qLo1 with h1' | h1' | h1' <;>
                        rcases hsloInt with h2' | h2' <;>
                        rw [h1'] at hslo1 <;> rw [h2'] at hsloEq <;> (try exact h1'.trans h2'.symm)
                      all_goals rw [hsloEq] at hslo1; exact absurd hslo1 (by decide)
                    exact ⟨hlo0lt1, hlo1lthi0, hslo1Int⟩
                  refine wp_join_vars1 (fun pulled2 m7 =>
                      ∃ (st4 : PoolState) (hi1 : Rat),
                        (pulled2 = 0#64 ∨ pulled2 = 1#64) ∧ st4.Wf ∧ st.Extends st4 ∧
                        (pulled2 = 1#64 → lo0 < qLo1 ∧ qLo1 < hi1 ∧ hi1 < hi0 ∧
                          zPolySgnRat P qLo1 = zPolySgnRat P lo0 ∧
                            zPolySgnRat P hi1 = zPolySgnRat P hi0) ∧
                        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar
                          (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
                         BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
                         BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆
                           BigRat.Slot (rw + 80#64) ⋆
                         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
                         AcbSlot encOutPtr ⋆ BigRat.AtRat st4 loPtr qLo1 ⋆
                           BigRat.AtRat st4 hiPtr hi1 ⋆
                         WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆ R) m7) ?_ ?_
                  · rintro _ pulled2 m7 ⟨st4, hi1, hp201, hwf4, hExt04, hp2Ok, hm7⟩
                    obtain ⟨h1d, h2d, h3d, hu7⟩ := qqbarCtxPtrs_unpack (by framecalc using hm7 :
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar
                        (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
                          _) m7)
                    refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
                    refine ⟨st4, P, allocP, dP, _, hwf4, by framecalc using hu7, fun mb => ?_⟩
                    obtain ⟨_, _, _, _, _, _, _, _, hPfl7⟩ := fmpzPolyAtCap_unpack
                      (withDom_elim (by framecalc using hu7 :
                        (WithDom (FmpzPolyAtCap st4 pSfPtr P allocP) dP ⋆ _) m7))
                    have hldPlen7 : loadVal m7 i64 (pSfPtr + 8#64) =
                      some (BitVec.ofNat 64 P.length) :=
                      loadVal_cell64 (by framecalc using hPfl7)
                    wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldPlen7, ?_⟩
                    refine wp_join_vars2 (fun ok _ mBrk =>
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
                            (∀ w : CComplex,
                              zw0.contains w → evalZPolyC P w = (0, 0) → w = (r, 0))) ∧
                          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar
                            (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
                           BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
                           BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆
                             BigRat.Slot (rw + 80#64) ⋆
                           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbAt stB zw zw0 ⋆
                             AcbSlot (zw + 80#64) ⋆
                           AcbSlot encOutPtr ⋆ BigRat.AtRat stB loPtr loB ⋆
                             BigRat.AtRat stB hiPtr hiB ⋆
                           WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆ R) mBrk) ∧
                        (ok = 0#64 →
                          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar
                            (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
                           BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
                           BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆
                             BigRat.Slot (rw + 80#64) ⋆
                           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
                           AcbSlot encOutPtr ⋆ BigRat.AtRat stB loPtr loB ⋆
                             BigRat.AtRat stB hiPtr hiB ⋆
                           WithDom (FmpzPolyAtCap stB pSfPtr P allocP) dP ⋆ R) mBrk)) ?_ ?_
                    · rintro _ ok _ mBrk ⟨stB, loB, hiB, hokB, hwfB, hExt0B, hOkB, hFlB⟩
                      refine wp_join_vars1 (fun ok2 mJ => J2 (ok2,
                        ()) mJ) (fun _ _ _ h => h) (fun J3 hJ3 => ?_)
                      fbranch hokNz hokZ
                      · rcases hokB with h0 | rfl; · exact absurd h0 hokNz
                        obtain ⟨zw0, hPne, h1, h2, h3, h4, ⟨r, hr1, hr2, hrr, hru, hrc, hruC⟩,
                          hmOkB⟩ := hOkB rfl
                        refine wp_call_spec hAcbSet (Or.inl ?_); dsimp only [vals, Arg.val]
                        refine ⟨stB, zw0, _, hwfB, by framecalc using hmOkB, fun mS hmS => ?_⟩
                        have hzwSl :=
                          q_acbAt_to_slot_sep (by framecalc using hmS : (AcbAt stB zw zw0 ⋆ _) mS)
                        have hACB := qqbarCtxPtrs_to_arbCtx (by framecalc using hzwSl :
                          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stB ar
                            (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
                              _) mS)
                        refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
                        refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (96 + 80 + 160),
                          scrCap - (96 + 80 + 160),
                          stB, P, allocP, dP, zw0, (r, 0), _, hwfB, hPne, hrr, hrc, hruC,
                          by framecalc using hACB, fun rcR stR encR mR hrcR hwfR hExtBR => ⟨?_, ?_⟩⟩
                        · rintro rfl hcR huR hmR
                          have hExt0R := PoolState.Extends.trans hExt0B hExtBR
                          have hloR :=
                            sep_mono (P' := BigRat.AtRat stR loPtr loB) (fun _ h =>
                            BigRat.At.mono hExtBR h)
                            (by framecalc using hmR : (BigRat.AtRat stB loPtr loB ⋆ _) mR)
                          have hhiR :=
                            sep_mono (P' := BigRat.AtRat stR hiPtr hiB) (fun _ h =>
                            BigRat.At.mono hExtBR h)
                            (by framecalc using hloR : (BigRat.AtRat stB hiPtr hiB ⋆ _) mR)
                          have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hhiR :
                            (ArbCtxPtrs arbPtr poolPtr stR (scrPtr +
                              BitVec.ofNat 64 (96 + 80 + 160))
                              (scrCap - (96 + 80 + 160)) ⋆ _) mR)
                          have hC := hCollapse336 (by framecalc using hctxR :
                            (BigRat.Slot rw ⋆ BigRat.Slot (rw + 16#64) ⋆ BigRat.Slot (rw + 32#64) ⋆
                             BigRat.Slot (rw + 48#64) ⋆ BigRat.Slot (rw + 64#64) ⋆
                               BigRat.Slot (rw + 80#64) ⋆
                             ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ AcbSlot zw ⋆
                               AcbSlot (zw + 80#64) ⋆ _) mR)
                          exact hJ3 1#64 mR (hJ 1#64 mR ⟨stR, Or.inr rfl, hwfR, hExt0R,
                            fun _ => ⟨loB, hiB, encR, hPne, h1, h2, h3, h4,
                              ⟨r, hr1, hr2, hrr, hru, hcR, huR⟩, by framecalc using hC⟩,
                            fun h => absurd h (by decide)⟩)
                        · rintro rfl hmR
                          have hExt0R := PoolState.Extends.trans hExt0B hExtBR
                          have hloR :=
                            sep_mono (P' := BigRat.Slot loPtr) (fun _ h => q_bigRatAtRat_to_slot h)
                            (by framecalc using hmR : (BigRat.AtRat stB loPtr loB ⋆ _) mR)
                          have hhiR :=
                            sep_mono (P' := BigRat.Slot hiPtr) (fun _ h => q_bigRatAtRat_to_slot h)
                            (by framecalc using hloR : (BigRat.AtRat stB hiPtr hiB ⋆ _) mR)
                          have hctxR := qqbarCtxPtrs_of_arbCtx (by framecalc using hhiR :
                            (ArbCtxPtrs arbPtr poolPtr stR (scrPtr +
                              BitVec.ofNat 64 (96 + 80 + 160))
                              (scrCap - (96 + 80 + 160)) ⋆ _) mR)
                          exact hJ3 0#64 mR (hFailSlots hwfR hExt0R (by framecalc using hctxR))
                      · rcases hokB with rfl | rfl
                        · exact hJ3 0#64 mBrk (hFailAt hwfB hExt0B (hFlB rfl))
                        · exact absurd hokZ (by decide)
                    · intro _ hBrk
                      exact qb_bisect_round_loop_wp hEvalSgn hSetFmpq hArbHull hArbZero
                        hEvalDeriv hContainsZero hBrMid hp201 hwf4 hExt04 hp2Ok hsloInt
                        hshiInt hsloEq hsgnOpp hm7 hBrk
                  · intro _ hJpull
                    fbranch hp1Nz hp1Z
                    · have hp1Eq1 : pulled1 = 1#64 := by
                        rcases hp101 with h0 | h1; exact absurd h0 hp1Nz; exact h1
                      obtain ⟨hlo0lt1, hlo1lthi0, hslo1Int⟩ := hp1Ok hp1Eq1
                      have hrwSl :=
                        sep_mono (P' := BigRat.Slot rw) (fun _ h => q_bigRatAtRat_to_slot h)
                        (by framecalc using hhi6 : (BigRat.AtRat st3 rw hi0 ⋆ _) m6)
                      obtain ⟨hnL', hdL', hlLn', hsL1', hlLd', hsL2', hmCp2'⟩ := qb_copy_bigRat_slot
                        (by
                          framecalc using hrwSl : (BigRat.Slot rw ⋆ BigRat.AtRat st3 loPtr qLo1 ⋆
                          _) m6)
                      wp_unfold; rw [show rw + (0 : BitVec 64) * 16 = rw from by simp]
                      refine ⟨hnL', hlLn', hsL1', hdL', hlLd', hsL2', ?_⟩
                      generalize storeMem (storeMem m6 i64 rw hnL') i64 (rw + 8#64) hdL' =
                        m6' at hmCp2' ⊢
                      obtain ⟨h1e, h2e, h3e, hu6⟩ :=
                        qqbarCtxPtrs_unpack (by framecalc using hmCp2' :
                        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar
                          (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap - (96 + 80 + 160)) ⋆
                            _) m6')
                      refine wp_call_spec hPull ?_; dsimp only [vals, Arg.val]
                      refine ⟨st3, hi0, qLo1, P, allocP, dP, _, hwf3, hshiBv, by
                        framecalc using hu6,
                        fun pulled2 st4 hi1 m7 _ hwf4 hExt34 => ⟨?_, ?_⟩⟩
                      · rintro rfl _ hgtHi1 hshi1 hm7
                        have hExt04 := PoolState.Extends.trans hExt03 hExt34
                        have hctx7 := qqbarCtxPtrs_pack h1e h2e h3e (by framecalc using hm7 :
                          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                            cell64 polyPtr poolPtr ⋆
                           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                           cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) ⋆
                           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (96 + 80 + 160))) ⋆
                           BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar ⋆
                           region (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap -
                             (96 + 80 + 160)) ⋆ _) m7)
                        have hlo7 :=
                          sep_mono (P' := BigRat.AtRat st4 loPtr qLo1) (fun _ h =>
                          BigRat.At.mono hExt34 h)
                          (by framecalc using hctx7 : (BigRat.AtRat st3 loPtr qLo1 ⋆ _) m7)
                        have hrwS7 :=
                          sep_mono (P' := BigRat.Slot rw) (fun _ h => q_bigRatAtRat_to_slot h)
                          (by framecalc using hlo7 : (BigRat.AtRat st4 rw qLo1 ⋆ _) m7)
                        obtain ⟨hlo1ltHi1, hhi1ltHi0⟩ := hgtHi1 hlo1lthi0
                        have hshi1Int : zPolySgnRat P hi1 = zPolySgnRat P hi0 := by
                          rcases qb_sgn_cases P hi1 with h1 | h1 | h1 <;>
                            rcases hshiInt with h2 | h2 <;>
                            rw [h1] at hshi1 <;> rw [h2] at hshiEq <;> (try exact h1.trans h2.symm)
                          all_goals rw [hshiEq] at hshi1; exact absurd hshi1 (by decide)
                        exact hJpull 1#64 m7 ⟨st4, hi1, Or.inr rfl, hwf4, hExt04,
                          fun _ => ⟨hlo0lt1, hlo1ltHi1, hhi1ltHi0, hslo1Int, hshi1Int⟩,
                          by framecalc using hrwS7⟩
                      · rintro rfl hm7
                        have hExt04 := PoolState.Extends.trans hExt03 hExt34
                        have hctx7 := qqbarCtxPtrs_pack h1e h2e h3e (by framecalc using hm7 :
                          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                            cell64 polyPtr poolPtr ⋆
                           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                           cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) ⋆
                           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (96 + 80 + 160))) ⋆
                           BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar ⋆
                           region (scrPtr + BitVec.ofNat 64 (96 + 80 + 160)) (scrCap -
                             (96 + 80 + 160)) ⋆ _) m7)
                        have hlo7 :=
                          sep_mono (P' := BigRat.AtRat st4 loPtr qLo1) (fun _ h =>
                          BigRat.At.mono hExt34 h)
                          (by framecalc using hctx7 : (BigRat.AtRat st3 loPtr qLo1 ⋆ _) m7)
                        have hrwS7 :=
                          sep_mono (P' := BigRat.Slot rw) (fun _ h => q_bigRatAtRat_to_slot h)
                          (by framecalc using hlo7 : (BigRat.AtRat st4 rw qLo1 ⋆ _) m7)
                        exact hJpull 0#64 m7 ⟨st4, hi0, Or.inl rfl, hwf4, hExt04,
                          fun h => absurd h (by decide), by framecalc using hrwS7⟩
                    · wp_unfold
                      have hrwS6 :=
                        sep_mono (P' := BigRat.Slot rw) (fun _ h => q_bigRatAtRat_to_slot h)
                        (by framecalc using hhi6 : (BigRat.AtRat st3 rw hi0 ⋆ _) m6)
                      rw [hp1Z]
                      exact hJpull 0#64 m6 ⟨st3, hi0, Or.inl rfl, hwf3, hExt03,
                        fun h => absurd h (by decide), by framecalc using hrwS6⟩
                · exact hFailAt hwf2 hExt02 (by framecalc using hm5')
              · exact hFailAt hwf2 hExt02 (by framecalc using hm5')
            · exact hFailAt hwf2 hExt02 (by framecalc using hm5')
          · exact hFailAt hwf2 hExt02 (by framecalc using hm5')
        · exact hFailAt hwf2 hExt02 (by framecalc using hm5')
      · wp_unfold; exact hFailInit hwf (PoolState.Extends.refl st) hm3
    · wp_unfold; exact hFailInit hwf (PoolState.Extends.refl st) hm3
  · wp_unfold; exact hFailInit hwf (PoolState.Extends.refl st) hm3

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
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
  -- 1. Load context fields and allocate `rw[6]` (96 B), `aw[2]` (80 B), `zw[2]` (160 B)
  obtain ⟨hcap58, hscrPos, hscrFit, hu0⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hldPoly : loadVal m i64 ctxPtr = some polyPtr := loadVal_cell64 (by framecalc using hu0)
  have hldPool : loadVal m i64 polyPtr = some poolPtr := loadVal_cell64 (by framecalc using hu0)
  have hldArb : loadVal m i64 (ctxPtr + 8#64) = some arbPtr :=
    loadVal_cell64 (by framecalc using hu0)
  have hldS0 : loadVal m i64 (arbPtr + 8#64) = some scrPtr :=
    loadVal_cell64 (by framecalc using hu0)
  have hldC0 : loadVal m i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
    loadVal_cell64 (by framecalc using hu0)
  wp_unfold
  refine ⟨polyPtr, hldPoly, poolPtr, hldPool, arbPtr, hldArb, scrPtr, hldS0,
    BitVec.ofNat 64 scrCap, hldC0, ?_⟩
  have hal96 : (((if (6#64 * 16#64 : BitVec 64).toNat =
    0 then 8 else (6#64 * 16#64 : BitVec 64).toNat) + 7) / 8) * 8 = 96 := by decide
  have hal80 : (((if (2#64 * 40#64 : BitVec 64).toNat =
    0 then 8 else (2#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := by decide
  have hal160 : (((if (2#64 * 80#64 : BitVec 64).toNat =
    0 then 8 else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hu0,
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
      have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit
        (by
          unfold AcbCtxPtrs; framecalc using hm1 : (AcbCtxPtrs arbPtr poolPtr st scrPtr scrCap ⋆
          _) m1)
      framecalc using hA
    · refine ⟨96, hle, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
      have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
        (by unfold AcbCtxPtrs; framecalc using hm1 :
          (AcbCtxPtrs arbPtr poolPtr st (scrPtr + 96#64) (scrCap - 96) ⋆ _) m1)
      framecalc using hA
  obtain ⟨u1, hu1Le, hRwT, hm1⟩ := hRwU
  have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu1Le
  obtain ⟨_, _, _, ha1⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm1 :
    (ArbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m1)
  unfold AcbCtxPtrs at ha1
  wp_unfold; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 u1, scrCap - u1, _, hsub1.1, hsub1.2.1, hsub1.2.2,
    by framecalc using ha1, fun aw m2 hawRes => ?_⟩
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
      have hA := acbCtxPtrs_to_arbCtx hsub1.1 hsub1.2.1 hsub1.2.2
        (by unfold AcbCtxPtrs; framecalc using hm2 :
          (AcbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 u1) (scrCap - u1) ⋆ _) m2)
      framecalc using hA
    · refine ⟨80, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + 80 ≤ scrCap)
      have hadd : scrPtr + BitVec.ofNat 64 u1 + 80#64 = scrPtr + BitVec.ofNat 64 (u1 + 80) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, show scrCap - u1 - 80 = scrCap - (u1 + 80) by omega] at hm2
      have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
        (by unfold AcbCtxPtrs; framecalc using hm2 :
          (AcbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 (u1 + 80)) (scrCap - (u1 + 80)) ⋆
            _) m2)
      framecalc using hA
  obtain ⟨u2, hu12Le, hAwT, hm2⟩ := hAwU
  have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu12Le
  obtain ⟨_, _, _, ha2⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm2 :
    (ArbCtxPtrs arbPtr poolPtr st (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆ _) m2)
  unfold AcbCtxPtrs at ha2
  wp_unfold; refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (u1 + u2), scrCap - (u1 + u2), _,
    hsub2.1, hsub2.2.1, hsub2.2.2, by framecalc using ha2, fun zw m3 hzwRes => ?_⟩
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
      have hctx := qqbarCtxPtrs_pack hsub2.1 hsub2.2.1 hsub2.2.2
        (by framecalc using hm3 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
           cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + u2)) ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + u2))) ⋆
           BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
           region (scrPtr + BitVec.ofNat 64 (u1 + u2)) (scrCap - (u1 + u2)) ⋆ _) m3)
      framecalc using hctx
    · refine ⟨160, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit (by omega : u1 + u2 + 160 ≤ scrCap)
      have hadd : scrPtr + BitVec.ofNat 64 (u1 + u2) + 160#64 =
          scrPtr + BitVec.ofNat 64 (u1 + u2 + 160) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd, show scrCap - (u1 + u2) - 160 = scrCap - (u1 + u2 + 160) by omega] at hm3
      have hctx := qqbarCtxPtrs_pack hsub.1 hsub.2.1 hsub.2.2
        (by framecalc using hm3 :
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
           cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (u1 + u2 + 160)) ⋆
           cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (u1 + u2 + 160))) ⋆
           BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar ⋆
           region (scrPtr + BitVec.ofNat 64 (u1 + u2 + 160)) (scrCap - (u1 + u2 + 160)) ⋆ _) m3)
      framecalc using hctx
  obtain ⟨u3, hu123Le, hZwT, hm3⟩ := hZwU
  have hMergeAll : ∀ {PX : Mem 64 → Prop} {mX : Mem 64},
      (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆
       region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ PX) mX →
      (region scrPtr (u1 + u2 + u3) ⋆ PX) mX := fun {PX mX} h => by
    have h1 := region_merge_step (a := u1) (b := u2) (by omega)
      (by framecalc using h : (region scrPtr u1 ⋆ region (scrPtr + BitVec.ofNat 64 u1) u2 ⋆ _) mX)
    have h2 := region_merge_step (a := u1 + u2) (b := u3) (by omega)
      (by
        framecalc using h1 : (region scrPtr (u1 + u2) ⋆
        region (scrPtr + BitVec.ofNat 64 (u1 + u2)) u3 ⋆ _) mX)
    framecalc using h2
  -- 2. Outer join after `if (rw != 0 && aw != 0 && zw != 0)`: restore scratch and return `ok`
  refine wp_join_vars1 (fun ok mF =>
    ∃ (stF : PoolState), (ok = 0#64 ∨ ok = 1#64) ∧ stF.Wf ∧ st.Extends stF ∧
      (ok = 1#64 → ∃ (lo' hi' : Rat) (enc : AcbVal),
        P ≠ [] ∧ lo0 < lo' ∧ lo' < hi' ∧ hi' < hi0 ∧ evalZPoly P lo' * evalZPoly P hi' < 0 ∧
        (∃ r : CReal, CReal.ofRat lo' < r ∧ r < CReal.ofRat hi' ∧ evalZPolyC P (r, 0) = (0, 0) ∧
          (∀ r2 : CReal,
            CReal.ofRat lo' ≤ r2 → r2 ≤ CReal.ofRat hi' → evalZPolyC P (r2, 0) = (0, 0) → r2 = r) ∧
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
         WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R) mF)) ?_ ?_
  · rintro _ ok mF ⟨stF, hok01, hwfF, hExtF, hOkF, hFlF⟩
    rcases hok01 with rfl | rfl
    · have hmFl := hFlF rfl
      have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmFl :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆ _) mF)
      obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu123Le
        (by framecalc using hArbF :
          (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3))
            (scrCap - (u1 + u2 + u3)) ⋆ region scrPtr (u1 + u2 + u3) ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
        (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (AcbSlot encOutPtr ⋆ BigRat.Slot loPtr ⋆ BigRat.Slot hiPtr ⋆
            WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R)))
          (storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
            (BitVec.ofNat 64 scrCap)))
      exact (hQ 0#64 stF lo0 hi0 (.indet, .indet) _ (Or.inl rfl) hwfF hExtF).2 rfl
        (by framecalc using hctxF)
    · obtain ⟨lo', hi', enc, hPne, h1, h2, h3, h4, h5, hmOk⟩ := hOkF rfl
      have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmOk :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3)) (scrCap - (u1 + u2 + u3)) ⋆ _) mF)
      obtain ⟨hok1, hok2, hmRest⟩ := arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu123Le
        (by framecalc using hArbF :
          (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (u1 + u2 + u3))
            (scrCap - (u1 + u2 + u3)) ⋆ region scrPtr (u1 + u2 + u3) ⋆ _) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
        (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
          (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
           cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
           (AcbAt stF encOutPtr enc ⋆ BigRat.AtRat stF loPtr lo' ⋆ BigRat.AtRat stF hiPtr hi' ⋆
            WithDom (FmpzPolyAtCap stF pSfPtr P allocP) dP ⋆ R)))
          (storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
            (BitVec.ofNat 64 scrCap)))
      exact (hQ 1#64 stF lo' hi' enc _ (Or.inr rfl) hwfF hExtF).1 rfl hPne h1 h2 h3 h4 h5
        (by framecalc using hctxF)
  · intro J hJ
    exact qb_bisect_main_body_wp hEvalSgn hPull hMaxBits hSetFmpq hArbHull hArbZero
      hEvalDeriv hContainsZero hBrMid hAcbSet hRefine hwf hlo0hi0 hRwT hAwT hZwT
      hMergeAll hm3 hJ

end

end LeanQbe.T.Examples.Flint.Proofs
