/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.QqbarCert
public import LeanQbe.T.Examples.Flint.Spec.QqbarCert
public import LeanQbe.T.Examples.Flint.Spec.QqbarRootsFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCert
import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsHeap
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsMath
import LeanQbe.T.Examples.Flint.Proofs.QqbarRootsSturmBody
import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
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
# FrameCalc WP Proofs for `qqbar_cmp_root_order_cert` & `qqbar_roots_fmpz_poly_real_cert`
(`Flint/Proofs/QqbarCertOrder.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `6`–`7` of `Flint/Src/QqbarCert.lean`:
6. `qqbar_cmp_root_order_cert_wp` (`RootOrderCertSound`)
7. `qqbar_roots_fmpz_poly_real_cert_wp` (`RealRootCertZ`)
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
open LeanQbe.T.Examples.Flint.Src.QqbarCert
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## 0. Private Helpers for `qqbar_cmp_root_order_cert` -/

private theorem co_region80_to_arbSlots2 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 80 ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at h1
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have h12 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd,
      sep_iff.mpr ⟨ma, mb, hua, hda, q_region40_to_arbSlot ha, q_region40_to_arbSlot hb⟩, h2⟩
  framecalc using h12

private theorem co_arbSlots2_to_region80 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (region p 80 ⋆ R) m := by
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h0
  obtain ⟨ma, mb, hua, hda, ha, hb⟩ := sep_iff.mp h1
  have hr : region p 80 m1 := by
    rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
    exact sep_iff.mpr ⟨ma, mb, hua, hda, q_arbSlot_to_region40 ha, q_arbSlot_to_region40 hb⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hr, h2⟩

private theorem co_emptySlot_to_withDom_slot {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarEmptySlot p ⋆ R) m) : (WithDom (QqbarSlot p) (inRange p 104) ⋆ R) m := by
  obtain ⟨ma, mb, hu, hd, he, hr⟩ := sep_iff.mp hm
  have hreg : region p 104 ma := by
    unfold QqbarEmptySlot FmpzPolyEmptySlot at he
    obtain ⟨mP, mE, hup, hdp, ⟨c0, hP⟩, hE⟩ := sep_iff.mp he
    rw [show (104 : Nat) = 24 + 80 by decide, region_split (by decide)]
    have h24 : region p 24 mP := by
      have h3 : array64 p [c0, 0#64, 0#64] mP := by unfold array64; framecalc using hP
      simpa using array64_to_region (by simp) h3
    exact sep_iff.mpr ⟨mP, mE, hup, hdp, h24, q_acbSlot_to_region80 hE⟩
  exact sep_iff.mpr ⟨ma, mb, hu, hd,
    ⟨qqbarEmptySlot_to_slot he, region_to_memDom (by decide) hreg⟩, hr⟩

private theorem co_conserves_bump {ar0 : ArenaState} {al : Nat} {d : BitVec 64 → Prop}
    (hd : ∀ k, d k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k) :
    ar0.Conserves (ar0.bump al) (fun _ => False) d := by
  intro k
  have hr1 : (ar0.bump al).retired k ↔ ar0.retired k := Iff.rfl
  have hdel : ar0.Delta (ar0.bump al) k ↔ inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) al k := by
    simp only [ArenaState.Delta, ArenaState.bump]; rw [show ar0.top + al - ar0.top = al by omega]
  have hdk := hd k; grind

private theorem co_arb_abs_imag_call {rs : List Ty} {Γ : Env}
    (hArbAbs : Γ.Has "arb_abs" arbAbsFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr dst src : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {vw : AcbVal} {z : CComplex} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (hcon : vw.contains z)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st src vw ⋆ ArbSlot dst ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (va : ArbVal) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → va.contains (cRealAbs z.2) →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
          AcbAt st' src vw ⋆ ArbAt st' dst va ⋆ R) m' → wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
          AcbAt st' src vw ⋆ ArbSlot dst ⋆ R) m' → wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
      (Arg.var poolPtr, Arg.var dst, Arg.var (src + 40#64), ()) k) m := by
  obtain ⟨h1, h2, h3, hPool⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hsrcU := q_acbAt_unpack (by framecalc using hPool : (AcbAt st src vw ⋆ _) m)
  obtain ⟨hnePre, hPre⟩ := q_arbUnaryPre_of_disj
    (by framecalc using hsrcU : (ArbSlot dst ⋆ ArbAt st (src + 40#64) vw.2 ⋆ _) m)
  refine wp_call_spec hArbAbs ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vw.2, _, hwf, by framecalc using hPre,
    fun rc st' va m' h01 hwf' hExt' => ⟨?_, ?_⟩⟩
  · rintro rfl hva hm'
    have hUn := q_arbUnaryRest_of_disj hnePre
      (by framecalc using hm' : (ArbUnaryRest st' dst (src + 40#64) vw.2 ⋆ _) m')
    have hr := sep_mono (P' := ArbAt st' src vw.1) (fun _ h => q_arbAt_mono hExt' h)
      (by framecalc using hUn : (ArbAt st src vw.1 ⋆ _) m')
    have hp := q_acbAt_pack (p := src)
      (by framecalc using hr : (ArbAt st' src vw.1 ⋆ ArbAt st' (src + 40#64) vw.2 ⋆ _) m')
    have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarCmpPairDom.mono hExt' h)
      (by framecalc using hp : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hP :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 1#64 st' va m' h01 hwf' hExt').1 rfl (arb_abs_contains_cRealAbs (hva z.2 hcon.2))
      (by framecalc using hctx)
  · rintro rfl hm'
    have hUn := q_arbUnaryRest_of_disj hnePre
      (by framecalc using hm' : (ArbUnaryRest st' dst (src + 40#64) vw.2 ⋆ _) m')
    have hr := sep_mono (P' := ArbAt st' src vw.1) (fun _ h => q_arbAt_mono hExt' h)
      (by framecalc using hUn : (ArbAt st src vw.1 ⋆ _) m')
    have hp := q_acbAt_pack (p := src)
      (by framecalc using hr : (ArbAt st' src vw.1 ⋆ ArbAt st' (src + 40#64) vw.2 ⋆ _) m')
    have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
      (fun _ h => QqbarCmpPairDom.mono hExt' h)
      (by framecalc using hp : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
    have hctx := qqbarCtxPtrs_pack h1 h2 h3 (by framecalc using hP :
      (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
       cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆ cell64 (arbPtr + 8#64) scrPtr ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st' ⋆
       FlintArenaAt arenaPtr ar ⋆ region scrPtr scrCap ⋆ _) m')
    exact (hK 0#64 st' va m' h01 hwf' hExt').2 rfl (by framecalc using hctx)

private theorem co_arb_lt_disj_call {rs : List Ty} {Γ : Env}
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {va vb : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ ra rb : CReal, va.contains ra → vb.contains rb → ra < rb) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
        ArbAt st' aPtr va ⋆ ArbAt st' bPtr vb ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
      (Arg.var arbPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have hne : aPtr ≠ bPtr := cert_arbAt_disj_ne (by framecalc using hm :
    (ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ _) m)
  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hPair := q_arbCmpPair_of_disj (by framecalc using hAC :
    (ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ _) m)
  refine wp_call_spec hArbLt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, va, vb, _, hwf, by framecalc using hPair,
    fun rc st' m' h01 hwf' hExt' hsound hm' => ?_⟩
  have hD := q_arbCmpPair_to_disj hne (by framecalc using hm' :
    (ArbCmpPair st' aPtr bPtr va vb ⋆ _) m')
  have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
    (fun _ h => QqbarCmpPairDom.mono hExt' h)
    (by framecalc using hD : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
  have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hP :
    (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' hsound (by framecalc using hctx)

private theorem co_arb_gt_disj_call {rs : List Ty} {Γ : Env}
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr aPtr bPtr : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY : BitVec 64 → Prop}
    {va vb : ArbVal} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆
      ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ ra rb : CReal, va.contains ra → vb.contains rb → rb < ra) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆
        ArbSlot aPtr ⋆ ArbSlot bPtr ⋆ R) m' → wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_gt"
      (Arg.var arbPtr, Arg.var aPtr, Arg.var bPtr, ()) k) m := by
  have hne : aPtr ≠ bPtr := cert_arbAt_disj_ne (by framecalc using hm :
    (ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ _) m)
  have hAC := qqbarCtxPtrs_to_arbCtx (by framecalc using hm :
    (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hPair := q_arbCmpPair_of_disj (by framecalc using hAC :
    (ArbAt st aPtr va ⋆ ArbAt st bPtr vb ⋆ _) m)
  refine wp_call_spec hArbGt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, st, scrCap, va, vb, _, hwf, by framecalc using hPair,
    fun rc st' m' h01 hwf' hExt' hsound hm' => ?_⟩
  have hD := q_arbCmpPair_to_disj hne (by framecalc using hm' :
    (ArbCmpPair st' aPtr bPtr va vb ⋆ _) m')
  have hs0 := q_arbAt_to_slot_sep (by framecalc using hD : (ArbAt st' aPtr va ⋆ _) m')
  have hs1 := q_arbAt_to_slot_sep (by framecalc using hs0 : (ArbAt st' bPtr vb ⋆ _) m')
  have hP := sep_mono (P' := QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY)
    (fun _ h => QqbarCmpPairDom.mono hExt' h)
    (by framecalc using hs1 : (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m')
  have hctx := qqbarCtxPtrs_of_arbCtx (by framecalc using hP :
    (ArbCtxPtrs arbPtr poolPtr st' scrPtr scrCap ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' hsound (by framecalc using hctx)

private theorem co_conj_cmpPair_call {rs : List Ty} {Γ : Env}
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr cy : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {dX dY dCy : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarSlot cy) dCy ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (dCy' : BitVec 64 → Prop)
        (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
      ar.Conserves ar' dCy dCy' →
      (rc = 1#64 → ∀ PrC : FmpzPoly,
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
          WithDom (QqbarIsoAt st' cy PrC (zy.1, -zy.2)) dCy' ⋆
          QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (1#64, ())) m') ∧
      (rc = 0#64 →
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
          MemDom dCy' ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
        wp Γ Q X (k (0#64, ())) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_conj"
      (Arg.var ctxPtr, Arg.var cy, Arg.var yPtr, ()) k) m := by
  obtain ⟨hxyEq, hmY⟩ := cert_cmpPair_unpack_y (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨hnePre, hPre⟩ := qqbarUnaryDomPre_disj (by framecalc using hmY :
    (WithDom (QqbarSlot cy) dCy ⋆
     WithDom (QqbarIsoAt st yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆ _) m)
  refine wp_call_spec hConj ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Py, zy,
    dCy, if xPtr = yPtr then dX else dY, _, hwf, har, trivial, by framecalc using hPre,
    fun rc st' ar' dCy' m' h01 hwf' hExt' har' hExtAr' hCons' => ⟨?_, ?_⟩⟩
  · rintro rfl PrC hm'
    unfold QqbarUnaryDomPost at hm'
    rw [show QqbarUnaryDomRest st' cy yPtr Py zy (if xPtr = yPtr then dX else dY) =
      WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) from by
        unfold QqbarUnaryDomRest; simp [hnePre]] at hm'
    have hPair := cert_cmpPair_repack_y hExt' hxyEq (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
       QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    exact (hK 1#64 st' ar' dCy' m' h01 hwf' hExt' har' hExtAr' hCons').1 rfl PrC
      (by framecalc using hPair)
  · rintro rfl hm'
    unfold QqbarUnaryDomFail at hm'
    rw [show QqbarUnaryDomRest st' cy yPtr Py zy (if xPtr = yPtr then dX else dY) =
      WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) from by
        unfold QqbarUnaryDomRest; simp [hnePre]] at hm'
    have hPair := cert_cmpPair_repack_y hExt' hxyEq (by framecalc using hm' :
      (WithDom (QqbarIsoAt st' yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
       QqbarUnaryDomRest st yPtr xPtr Px zx dX ⋆ _) m')
    have hDead := withDom_toMemDom (by framecalc using hPair : (WithDom (QqbarSlot cy) dCy' ⋆ _) m')
    exact (hK 0#64 st' ar' dCy' m' h01 hwf' hExt' har' hExtAr' hCons').2 rfl
      (by framecalc using hDead)

private theorem co_equal_cmpPair_call {rs : List Ty} {Γ : Env}
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr cy : BitVec 64}
    {scrCap : Nat} {st : PoolState} {ar : ArenaState}
    {Px Py PrC : FmpzPoly} {zx zy zc : CComplex} {dX dY dCy : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post rs} {X : XPost} {k : Tup Val [i64] → Expr Val Cont rs}
    (hwf : st.Wf) (har : ar.Wf)
    (hm : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
      WithDom (QqbarIsoAt st cy PrC zc) dCy ⋆
      QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ R) m)
    (hK : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → (rc = 1#64 → zx = zc) →
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar scrPtr scrCap ⋆
        MemDom dCy ⋆ QqbarCmpPairDom st' xPtr yPtr Px Py zx zy dX dY ⋆ R) m' →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_equal"
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var cy, ()) k) m := by
  obtain ⟨hxyEq, hmX⟩ := cert_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  obtain ⟨hnePairX, hPairX⟩ := qqbarCmpPairDom_disj (by framecalc using hmX :
    (WithDom (QqbarIsoAt st xPtr Px zx) dX ⋆ WithDom (QqbarIsoAt st cy PrC zc) dCy ⋆ _) m)
  refine wp_call_spec hEqual ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, PrC, zx, zc, dX, dCy, _,
    hwf, har, by framecalc using hPairX, fun rc st' m' h01 hwf' hExt' hEq hm' => ?_⟩
  unfold QqbarCmpPairDom at hm'; simp only [hnePairX, ↓reduceIte] at hm'
  have hPair := cert_cmpPair_repack_x hExt' hxyEq (by framecalc using hm' :
    (WithDom (QqbarIsoAt st' xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m')
  have hDead := withDom_toMemDom (by framecalc using hPair :
    (WithDom (QqbarIsoAt st' cy PrC zc) dCy ⋆ _) m')
  exact hK rc st' m' h01 hwf' hExt' hEq (by framecalc using hDead)

private def coCmpConjRefExpr {rs : List Ty} (ctxPtr arbPtr xPtr yPtr zw prec cmpInit : BitVec 64)
    (JBrk : Cont [i64, i64]) (JBack : Cont [i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun _Js => Blocks.cons (fun p64 =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var zw, Arg.var xPtr, Arg.var prec, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.jump JBrk (Arg.var p64.fst, Arg.var prec, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 80, ()) } fun p =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var zw, Arg.var p.fst, ()) } fun p =>
    Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_refine_enclosure"
      (Arg.var arbPtr, Arg.var p.fst, Arg.var yPtr, Arg.var prec, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.jump JBrk (Arg.var p64.fst, Arg.var prec, ())) (Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var prec, Arg.imm 2, ()) } fun p =>
    Expr.jump JBack (Arg.var p.fst, ())))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool rfl,
      args := (Arg.var prec, Arg.imm 256, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.load i64 (Arg.var ctxPtr) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 8, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var ld, Arg.imm 8, ()) } fun p =>
    Expr.load i64 (Arg.var p.fst) fun ld_1 =>
    Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_poly_arena_alloc"
      (Arg.var ld, Arg.imm 104, ()) fun p => Expr.group (sig := [[i64]]) (fun _Js_1 =>
    Blocks.cons (fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ld, Arg.imm 8, ()) } fun p_1 =>
    Expr.store (Arg.var ld_1) (Arg.var p_1.fst) (Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
    Expr.jump JBrk (Arg.var p.fst, Arg.var prec, ()))
    (Expr.jump Js.fst (Arg.var cmpInit, ())))) Blocks.nil) fun Js => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst)
    (Expr.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var p.fst, ()) fun _p_2 =>
    Expr.group (sig := [[i64]]) (fun _Js_1 => Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_conj"
      (Arg.var ctxPtr, Arg.var p.fst, Arg.var yPtr, ()) fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_3.fst, Arg.imm 0, ()) } fun p_4 =>
    Expr.jnz (Arg.var p_4.fst)
    (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "qqbar_equal"
      (Arg.var ctxPtr, Arg.var xPtr, Arg.var p.fst, ()) fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
    Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1, ()))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.imm 0, ())))
    (Expr.jump Js.fst (Arg.imm 0, ()))) (Expr.jump Js.fst (Arg.var cmpInit, ()))

private theorem co_cmp_conj_and_refine_wp {rs : List Ty} {Γ : Env}
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw aw prec cmpInit : BitVec 64}
    {scrCap : Nat} {st stD : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {vw0 vw1 : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {mD : Mem 64}
    {Q : Post rs} {X : XPost}
    {JBrk : Cont [i64, i64]} {JBack : Cont [i64]}
    (hcmpInit : cmpInit = BitVec.ofInt 64 (-2))
    (har : ar.Wf) (hwfD : stD.Wf) (hExt0D : st.Extends stD)
    (hprec1 : 1 ≤ prec.toNat) (hprecLe : prec.toNat ≤ 4096)
    (h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64)
    (hcon0 : vw0.contains zx)
    (huniq0 : ∀ u : CComplex, vw0.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hcon1 : vw1.contains zy)
    (huniq1 : ∀ u : CComplex, vw1.contains u → evalZPolyC Py u = (0, 0) → u = zy)
    (hzw1D : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
      (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
      QqbarCmpPairDom stD xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt stD zw vw0 ⋆ AcbAt stD (zw + 80#64) vw1 ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mD)
    (hBrk : ∀ cmpAbs p' mB,
      (∃ stF : PoolState,
        (cmpAbs = BitVec.ofInt 64 (-2) ∨ cmpAbs = BitVec.ofInt 64 (-1) ∨
          cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
        stF.Wf ∧ st.Extends stF ∧
        (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
        (cmpAbs = 0#64 → cRealAbs zx.2 = cRealAbs zy.2) ∧
        (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
         AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mB) → JBrk (cmpAbs, p', ()) mB)
    (hBack : ∀ prec' mN, 4097 - prec'.toNat < 4097 - prec.toNat →
      (∃ (stL : PoolState) (vw0' vw1' : AcbVal),
        1 ≤ prec'.toNat ∧ stL.Wf ∧ st.Extends stL ∧
        vw0'.contains zx ∧
        (∀ u : CComplex, vw0'.contains u → evalZPolyC Px u = (0, 0) → u = zx) ∧
        vw1'.contains zy ∧
        (∀ u : CComplex, vw1'.contains u → evalZPolyC Py u = (0, 0) → u = zy) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stL xPtr yPtr Px Py zx zy dX dY ⋆
         AcbAt stL zw vw0' ⋆ AcbAt stL (zw + 80#64) vw1' ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mN) → JBack (prec', ()) mN) :
    wp Γ Q X (coCmpConjRefExpr ctxPtr arbPtr xPtr yPtr zw prec cmpInit JBrk JBack) mD := by
  unfold coCmpConjRefExpr
  refine wp_join_vars1 (fun cmpE mAfterConj =>
    cmpE = BitVec.ofInt 64 (-2) ∧
    ∃ stE : PoolState, stE.Wf ∧ st.Extends stE ∧
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar
        (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
       QqbarCmpPairDom stE xPtr yPtr Px Py zx zy dX dY ⋆
       AcbAt stE zw vw0 ⋆ AcbAt stE (zw + 80#64) vw1 ⋆
       ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mAfterConj) ?_ ?_
  · rintro _ cmpE mE ⟨rfl, stE, hwfE, hExt0E, hmE⟩
    have hACE := qqbarCtxPtrs_to_arbCtx (by framecalc using hmE :
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stE ar
        (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mE)
    refine cert_refine_cmpPair_x hRefine hwfE hcon0 huniq0
      (by framecalc using hACE) fun _ stF vw0' mF _ hwfF hExtEF =>
        ⟨fun h1 hc0' hu0' hmF => ?_, fun h0 hmF => ?_⟩
    · subst h1
      have hExt0F := PoolState.Extends.trans hExt0E hExtEF
      have hzw1F := sep_mono (P' := AcbAt stF (zw + 80#64) vw1)
        (fun _ h => q_acbAt_mono hExtEF h)
        (by framecalc using hmF : (AcbAt stE (zw + 80#64) vw1 ⋆ _) mF)
      fbranch hrf1Fail hrf1Ok
      · exact absurd hrf1Fail (by decide)
      · wp_unfold; rw [h80_1]
        refine cert_refine_cmpPair_y hRefine hwfF hcon1 huniq1
          (by framecalc using hzw1F) fun _ stG vw1' mG _ hwfG hExtFG =>
            ⟨fun h1 hc1' hu1' hmG => ?_, fun h0 hmG => ?_⟩
        · subst h1
          have hExt0G := PoolState.Extends.trans hExt0F hExtFG
          have hzw0G := sep_mono (P' := AcbAt stG zw vw0')
            (fun _ h => q_acbAt_mono hExtFG h)
            (by framecalc using hmG : (AcbAt stF zw vw0' ⋆ _) mG)
          have hctxG := qqbarCtxPtrs_of_arbCtx (by framecalc using hzw0G :
            (ArbCtxPtrs arbPtr poolPtr stG
              (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mG)
          fbranch hrf2Fail hrf2Ok
          · exact absurd hrf2Fail (by decide)
          · wp_unfold
            have hmul2 : (prec * 2).toNat = prec.toNat * 2 := by
              rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            exact hBack (prec * 2) mG (by omega)
              ⟨stG, vw0', vw1', by omega, hwfG, hExt0G,
                hc0', hu0', hc1', hu1', by framecalc using hctxG⟩
        · subst h0
          have hExt0G := PoolState.Extends.trans hExt0F hExtFG
          have hctxG := qqbarCtxPtrs_of_arbCtx (by framecalc using hmG :
            (ArbCtxPtrs arbPtr poolPtr stG
              (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mG)
          have hz0 := q_acbAt_to_slot_sep (by framecalc using hctxG : (AcbAt stF zw vw0' ⋆ _) mG)
          fbranch hrf2Fail hrf2Ok
          · wp_unfold
            exact hBrk (BitVec.ofInt 64 (-2)) prec mG ⟨stG, Or.inl rfl, hwfG, hExt0G,
              fun h => absurd h (by decide), fun h => absurd h (by decide),
              fun h => absurd h (by decide), by framecalc using hz0⟩
          · exact absurd rfl hrf2Ok
    · subst h0
      have hExt0F := PoolState.Extends.trans hExt0E hExtEF
      have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmF :
        (ArbCtxPtrs arbPtr poolPtr stF
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mF)
      have hz1 := q_acbAt_to_slot_sep
        (by framecalc using hctxF : (AcbAt stE (zw + 80#64) vw1 ⋆ _) mF)
      fbranch hrf1Fail hrf1Ok
      · wp_unfold
        exact hBrk (BitVec.ofInt 64 (-2)) prec mF ⟨stF, Or.inl rfl, hwfF, hExt0F,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), by framecalc using hz1⟩
      · exact absurd rfl hrf1Ok
  · intro _ hJafter
    fbranch hge256 hlt256
    · have hldPoly : loadVal mD i64 ctxPtr = some polyPtr :=
        qqbarCtxPtrs_load_poly (by framecalc using hzw1D :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      have hldAr : loadVal mD i64 (polyPtr + 8#64) = some arenaPtr :=
        qqbarCtxPtrs_load_arena (by framecalc using hzw1D :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      have hldTop : loadVal mD i64 (arenaPtr + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        qqbarCtxPtrs_load_arena_top (by framecalc using hzw1D :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      have hEnt := qqbarCtxPtrs_enter_frame (by framecalc using hzw1D :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      obtain ⟨h240c, h240p, h240f, hAr0⟩ := qqbarCtxPtrs_unpack (by framecalc using hEnt :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD ar.clearRetired
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mD)
      wp_unfold; refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      refine wp_call_spec hArenaAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.clearRetired, _, har, by framecalc using hAr0, fun cy mA1 hcyRes => ?_⟩
      dsimp only
      have hal104 :
          (((if (104#64 : BitVec 64).toNat = 0 then 8 else (104#64 : BitVec 64).toNat) + 7) / 8) *
            8 = 104 := by decide
      rw [show (104 : BitVec 64) = 104#64 from rfl, hal104] at hcyRes
      refine wp_join_vars1 (fun isConj mF1 =>
        ∃ (stF1 : PoolState) (arF1 : ArenaState) (dDead : BitVec 64 → Prop),
          stF1.Wf ∧ st.Extends stF1 ∧ arF1.Wf ∧
          ar.clearRetired.Extends arF1 ∧
          ar.clearRetired.Conserves arF1 (fun _ => False) dDead ∧
          (isConj ≠ 0#64 → cRealAbs zx.2 = cRealAbs zy.2) ∧
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF1 arF1
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
           MemDom dDead ⋆ MemDom ar.retired ⋆
           QqbarCmpPairDom stF1 xPtr yPtr Px Py zx zy dX dY ⋆
           AcbAt stF1 zw vw0 ⋆ AcbAt stF1 (zw + 80#64) vw1 ⋆
           ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mF1) ?_ ?_
      · rintro _ isConj mF1 ⟨stF1, arF1, dDead, hwfF1, hExt0F1, harF1, hExtArF1,
          hConsF1, hConjAbs, hmF1⟩
        have hcov : ∀ a, (dDead a ∨ arF1.retired a) ↔
            inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arF1.top - ar.top) a := fun a => by
          simpa [ArenaState.clearRetired, ArenaState.Delta] using hConsF1 a
        obtain ⟨hokRel, hmRel⟩ := qqbarCtxPtrs_release_frame (ar0 := ar) harF1
          hExtArF1.1 hExtArF1.2.1 hExtArF1.2.2.1 hcov (by framecalc using hmF1 :
            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF1 arF1
              (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
             MemDom dDead ⋆ MemDom ar.retired ⋆ _) mF1)
        wp_unfold; refine ⟨hokRel, ?_⟩
        generalize storeMem mF1 i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) = mRel at hmRel ⊢
        fbranch hconjYes hconjNo
        · have hz0 := q_acbAt_to_slot_sep (by framecalc using hmRel : (AcbAt stF1 zw vw0 ⋆ _) mRel)
          have hz1 := q_acbAt_to_slot_sep
            (by framecalc using hz0 : (AcbAt stF1 (zw + 80#64) vw1 ⋆ _) mRel)
          exact hBrk 0#64 prec mRel ⟨stF1, Or.inr (Or.inr (Or.inl rfl)), hwfF1, hExt0F1,
            fun h => absurd h (by decide), fun _ => hConjAbs hconjYes,
            fun h => absurd h (by decide), by framecalc using hz1⟩
        · exact hJafter cmpInit mRel ⟨hcmpInit, stF1, hwfF1, hExt0F1, by framecalc using hmRel⟩
      · intro _ hJ
        wp_unfold
        fbranch hcyNz hcyZ
        · rcases hcyRes with ⟨h0, _⟩ | ⟨hcyEq, _, _, har1, hExtB1, hmA1⟩
          · exact absurd h0 hcyNz
          have hhdr := sep_mono (P' := QqbarHdrSlot cy)
            (fun _ h => q_region104_to_qqbarHdrSlot h)
            (by framecalc using hmA1 : (region cy 104 ⋆ _) mA1)
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨_, by framecalc using hhdr, fun mA2 hmA2 => ?_⟩
          have hSlotCy := co_emptySlot_to_withDom_slot
            (by framecalc using hmA2 : (QqbarEmptySlot cy ⋆ _) mA2)
          have hctxA2 := qqbarCtxPtrs_pack h240c h240p h240f (by framecalc using hSlotCy :
            (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
             cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
             cell64 arbPtr poolPtr ⋆
             cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (160 + 80)) ⋆
             cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (160 + 80))) ⋆
             BiPool.At poolPtr stD ⋆ FlintArenaAt arenaPtr (ar.clearRetired.bump 104) ⋆
             region (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mA2)
          have hCons1 := co_conserves_bump (ar0 := ar.clearRetired)
            (al := 104) (d := inRange cy 104) (fun a => by rw [hcyEq])
          have hJout := hJ; dsimp only
          refine wp_join_vars1 (fun isConj mF1 =>
            ∃ (stF1 : PoolState) (arF1 : ArenaState) (dDead : BitVec 64 → Prop),
              stF1.Wf ∧ st.Extends stF1 ∧ arF1.Wf ∧ ar.clearRetired.Extends arF1 ∧
              ar.clearRetired.Conserves arF1 (fun _ => False) dDead ∧
              (isConj ≠ 0#64 → cRealAbs zx.2 = cRealAbs zy.2) ∧
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF1 arF1
                (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
               MemDom dDead ⋆ MemDom ar.retired ⋆
               QqbarCmpPairDom stF1 xPtr yPtr Px Py zx zy dX dY ⋆
               AcbAt stF1 zw vw0 ⋆ AcbAt stF1 (zw + 80#64) vw1 ⋆
               ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mF1) ?_ ?_
          · intro _ isConj mF1 hM; wp_unfold; exact hJout isConj mF1 hM
          · intro _ hJ
            refine co_conj_cmpPair_call hConj hwfD har1 (by framecalc using hctxA2 :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stD
                (ar.clearRetired.bump 104) (scrPtr + BitVec.ofNat 64 (160 + 80))
                (scrCap - (160 + 80)) ⋆ WithDom (QqbarSlot cy) (inRange cy 104) ⋆
               QqbarCmpPairDom stD xPtr yPtr Px Py zx zy dX dY ⋆ _) mA2)
              fun _ stC1 arC1 dCy1 mC1 _ hwfC1 hExtDC1 harC1 hExtArC1 hConsC1 => ⟨?_, ?_⟩
            · rintro rfl PrC hmC1
              have hExt0C1 := PoolState.Extends.trans hExt0D hExtDC1
              have hExtAr0C1 := ArenaState.Extends.trans hExtB1 hExtArC1
              have hCons0C1 := ArenaState.Conserves.trans hExtB1 hExtArC1 harC1 hCons1 hConsC1
              have hzw0C1 := sep_mono (P' := AcbAt stC1 zw vw0)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hmC1 : (AcbAt stD zw vw0 ⋆ _) mC1)
              have hzw1C1 := sep_mono (P' := AcbAt stC1 (zw + 80#64) vw1)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hzw0C1 : (AcbAt stD (zw + 80#64) vw1 ⋆ _) mC1)
              fbranch hconjOk hconjFail
              · refine co_equal_cmpPair_call hEqual hwfC1 harC1 (by framecalc using hzw1C1)
                  fun rcEq stE1 mE1 hrcEq hwfE1 hExtCE1 hEqE1 hmE1 => ?_
                have hExt0E1 := PoolState.Extends.trans hExt0C1 hExtCE1
                have hzw0E1 := sep_mono (P' := AcbAt stE1 zw vw0)
                  (fun _ h => q_acbAt_mono hExtCE1 h)
                  (by framecalc using hmE1 : (AcbAt stC1 zw vw0 ⋆ _) mE1)
                have hzw1E1 := sep_mono (P' := AcbAt stE1 (zw + 80#64) vw1)
                  (fun _ h => q_acbAt_mono hExtCE1 h)
                  (by framecalc using hzw0E1 : (AcbAt stC1 (zw + 80#64) vw1 ⋆ _) mE1)
                fbranch heqYes heqNo
                · have h1eq : rcEq = 1#64 := hrcEq.resolve_left heqYes
                  have hAbsEq : cRealAbs zx.2 = cRealAbs zy.2 := by
                    have hzx := congrArg Prod.snd (hEqE1 h1eq)
                    dsimp only at hzx; rw [hzx, cert_cRealAbs_neg]
                  exact hJ 1#64 mE1 ⟨stE1, arC1, dCy1, hwfE1, hExt0E1, harC1, hExtAr0C1,
                    hCons0C1, fun _ => hAbsEq, by framecalc using hzw1E1⟩
                · exact hJ 0#64 mE1 ⟨stE1, arC1, dCy1, hwfE1, hExt0E1, harC1, hExtAr0C1,
                    hCons0C1, fun h => absurd rfl h, by framecalc using hzw1E1⟩
              · exact absurd hconjFail (by decide)
            · rintro rfl hmC1
              have hExt0C1 := PoolState.Extends.trans hExt0D hExtDC1
              have hExtAr0C1 := ArenaState.Extends.trans hExtB1 hExtArC1
              have hCons0C1 := ArenaState.Conserves.trans hExtB1 hExtArC1 harC1 hCons1 hConsC1
              have hzw0C1 := sep_mono (P' := AcbAt stC1 zw vw0)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hmC1 : (AcbAt stD zw vw0 ⋆ _) mC1)
              have hzw1C1 := sep_mono (P' := AcbAt stC1 (zw + 80#64) vw1)
                (fun _ h => q_acbAt_mono hExtDC1 h)
                (by framecalc using hzw0C1 : (AcbAt stD (zw + 80#64) vw1 ⋆ _) mC1)
              fbranch hconjOk hconjFail
              · exact absurd rfl hconjOk
              · exact hJ 0#64 mC1 ⟨stC1, arC1, dCy1, hwfC1, hExt0C1, harC1, hExtAr0C1, hCons0C1,
                  fun h => absurd rfl h, by framecalc using hzw1C1⟩
        · rcases hcyRes with ⟨_, hmA1⟩ | ⟨_, hne, _⟩
          · have hctxA1 := qqbarCtxPtrs_pack h240c h240p h240f (by framecalc using hmA1 :
              (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
               cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
               cell64 arbPtr poolPtr ⋆
               cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (160 + 80)) ⋆
               cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (160 + 80))) ⋆
               BiPool.At poolPtr stD ⋆ FlintArenaAt arenaPtr ar.clearRetired ⋆
               region (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mA1)
            exact hJ 0#64 mA1 ⟨stD, ar.clearRetired, fun _ => False, hwfD, hExt0D, har,
              ArenaState.Extends.refl _, ArenaState.Conserves.refl _ _, fun h => absurd rfl h,
              by rw [memDom_empty]; framecalc using hctxA1⟩
          · exact absurd hcyZ hne
    · wp_unfold
      exact hJafter cmpInit mD ⟨hcmpInit, stD, hwfD, hExt0D, by framecalc using hzw1D⟩

private def coCmpAbsImLoopExpr {rs : List Ty} (ctxPtr arbPtr xPtr yPtr zw aw cmpInit : BitVec 64)
    (JBrk : Cont [i64, i64]) : Expr Val Cont rs :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun p => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ule i64 Ty.bool rfl,
      args := (Arg.var p.fst, Arg.imm 4096, ()) } fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.load i64 (Arg.var arbPtr) fun ld => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 0, Arg.imm 80, ()) } fun p_2 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var zw, Arg.var p_2.fst, ()) } fun p_3 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var p_3.fst, Arg.imm 40, ()) } fun p_4 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
      (Arg.var ld, Arg.var aw, Arg.var p_4.fst, ()) fun p_5 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_5.fst, Arg.imm 0, ()) } fun p_6 =>
    Expr.jnz (Arg.var p_6.fst)
      (Expr.jump JBrk (Arg.var cmpInit, Arg.var p.fst, ()))
    (Expr.load i64 (Arg.var arbPtr) fun ld => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_7 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_7.fst, Arg.imm 40, ()) } fun p_8 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var aw, Arg.var p_8.fst, ()) } fun p_9 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.imm 1, Arg.imm 80, ()) } fun p_10 =>
    Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var zw, Arg.var p_10.fst, ()) } fun p_11 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var p_11.fst, Arg.imm 40, ()) } fun p_12 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_abs"
      (Arg.var ld, Arg.var p_9.fst, Arg.var p_12.fst, ()) fun p_13 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
      args := (Arg.var p_13.fst, Arg.imm 0, ()) } fun p_14 =>
    Expr.jnz (Arg.var p_14.fst)
      (Expr.jump JBrk (Arg.var cmpInit, Arg.var p.fst, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_15 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_15.fst, Arg.imm 40, ()) } fun p_16 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var aw, Arg.var p_16.fst, ()) } fun p_17 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_lt"
      (Arg.var arbPtr, Arg.var aw, Arg.var p_17.fst, ()) fun p_18 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_18.fst, Arg.imm 0, ()) } fun p_19 =>
    Expr.jnz (Arg.var p_19.fst) (Expr.let_
    { sig := [i32], code := OpCode.neg i32, args := (Arg.imm 1, ()) } fun p_20 => Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.var p_20.fst, ()) } fun p_21 =>
    Expr.jump JBrk (Arg.var p_21.fst, Arg.var p.fst, ())) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_20 => Expr.let_
    { sig := [i64, i64], code := OpCode.mul i64,
      args := (Arg.var p_20.fst, Arg.imm 40, ()) } fun p_21 => Expr.let_
    { sig := [i64, i64], code := OpCode.add i64,
      args := (Arg.var aw, Arg.var p_21.fst, ()) } fun p_22 =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arb_gt"
      (Arg.var arbPtr, Arg.var aw, Arg.var p_22.fst, ()) fun p_23 => Expr.let_
    { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
      args := (Arg.var p_23.fst, Arg.imm 0, ()) } fun p_24 =>
    Expr.jnz (Arg.var p_24.fst) (Expr.let_
    { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) } fun p_25 =>
    Expr.jump JBrk (Arg.var p_25.fst, Arg.var p.fst, ()))
    (coCmpConjRefExpr ctxPtr arbPtr xPtr yPtr zw p.fst cmpInit JBrk Js.fst)))))
    (Expr.jump JBrk (Arg.var cmpInit, Arg.var p.fst, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 128, ())

private theorem co_cmp_abs_im_loop_wp {rs : List Ty} {Γ : Env}
    (hArbAbs : Γ.Has "arb_abs" arbAbsFullSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    {ctxPtr polyPtr arbPtr poolPtr arenaPtr scrPtr xPtr yPtr zw aw cmpInit : BitVec 64}
    {scrCap : Nat} {st st3 : PoolState} {ar : ArenaState}
    {Px Py : FmpzPoly} {zx zy : CComplex} {encX encY : AcbVal}
    {dX dY : BitVec 64 → Prop} {R : Mem 64 → Prop} {m7 : Mem 64}
    {Q : Post rs} {X : XPost} {JBrk : Cont [i64, i64]}
    (hcmpInit : cmpInit = BitVec.ofInt 64 (-2))
    (har : ar.Wf) (hwf3 : st3.Wf) (hExt03 : st.Extends st3)
    (h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64)
    (h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64)
    (hconX : encX.contains zx)
    (huniqX : ∀ u : CComplex, encX.contains u → evalZPolyC Px u = (0, 0) → u = zx)
    (hconY : encY.contains zy)
    (huniqY : ∀ u : CComplex, encY.contains u → evalZPolyC Py u = (0, 0) → u = zy)
    (hm7 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st3 ar
      (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
      QqbarCmpPairDom st3 xPtr yPtr Px Py zx zy dX dY ⋆
      AcbAt st3 zw encX ⋆ AcbAt st3 (zw + 80#64) encY ⋆
      ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) m7)
    (hBrk : ∀ cmpAbs p' mB,
      (∃ stF : PoolState,
        (cmpAbs = BitVec.ofInt 64 (-2) ∨ cmpAbs = BitVec.ofInt 64 (-1) ∨
          cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
        stF.Wf ∧ st.Extends stF ∧
        (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
        (cmpAbs = 0#64 → cRealAbs zx.2 = cRealAbs zy.2) ∧
        (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
         AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mB) → JBrk (cmpAbs, p', ()) mB) :
    wp Γ Q X (coCmpAbsImLoopExpr ctxPtr arbPtr xPtr yPtr zw aw cmpInit JBrk) m7 := by
  unfold coCmpAbsImLoopExpr
  refine wp_loop_vars1 (fun prec => 4097 - prec.toNat)
    (fun prec mL =>
      ∃ (stL : PoolState) (vw0 vw1 : AcbVal),
        1 ≤ prec.toNat ∧ stL.Wf ∧ st.Extends stL ∧
        vw0.contains zx ∧
        (∀ u : CComplex, vw0.contains u → evalZPolyC Px u = (0, 0) → u = zx) ∧
        vw1.contains zy ∧
        (∀ u : CComplex, vw1.contains u → evalZPolyC Py u = (0, 0) → u = zy) ∧
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
          (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
         QqbarCmpPairDom stL xPtr yPtr Px Py zx zy dX dY ⋆
         AcbAt stL zw vw0 ⋆ AcbAt stL (zw + 80#64) vw1 ⋆
         ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mL) ?_ ?_
  · rintro _ prec mL hBack ⟨stL, vw0, vw1, hprecPos, hwfL, hExtL, hcon0, huniq0, hcon1, huniq1, hmL⟩
    dsimp only [Blocks.get]
    fbranch hprecLe hprecGt
    · have hprecNat : prec.toNat ≤ 4096 := hprecLe
      have hldPool1 : loadVal mL i64 arbPtr = some poolPtr :=
        arbCtxPtrs_load_pool (qqbarCtxPtrs_to_arbCtx (by framecalc using hmL :
          (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stL ar
            (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mL))
      wp_unfold; refine ⟨poolPtr, hldPool1, ?_⟩
      refine co_arb_abs_imag_call hArbAbs hwfL hcon0 (by framecalc using hmL)
        fun _ stA va0 mA _ hwfA hExtLA => ⟨?_, ?_⟩
      · rintro rfl hAbs0 hmA
        have hExt0A := PoolState.Extends.trans hExtL hExtLA
        have hzw1A := sep_mono (P' := AcbAt stA (zw + 80#64) vw1)
          (fun _ h => q_acbAt_mono hExtLA h)
          (by framecalc using hmA : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
        fbranch hr1Fail hr1Ok
        · exact absurd hr1Fail (by decide)
        · have hldPool2 : loadVal mA i64 arbPtr = some poolPtr :=
            arbCtxPtrs_load_pool (qqbarCtxPtrs_to_arbCtx (by framecalc using hzw1A :
              (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stA ar
                (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆ _) mA))
          wp_unfold; rw [h40_1]
          refine ⟨poolPtr, hldPool2, ?_⟩
          refine co_arb_abs_imag_call hArbAbs hwfA hcon1 (by framecalc using hzw1A)
            fun _ stB va1 mB _ hwfB hExtAB => ⟨?_, ?_⟩
          · rintro rfl hAbs1 hmB
            have hExt0B := PoolState.Extends.trans hExt0A hExtAB
            have hzw0B := sep_mono (P' := AcbAt stB zw vw0)
              (fun _ h => q_acbAt_mono hExtAB h)
              (by framecalc using hmB : (AcbAt stA zw vw0 ⋆ _) mB)
            have hva0B := sep_mono (P' := ArbAt stB aw va0)
              (fun _ h => q_arbAt_mono hExtAB h)
              (by framecalc using hzw0B : (ArbAt stA aw va0 ⋆ _) mB)
            fbranch hr2Fail hr2Ok
            · exact absurd hr2Fail (by decide)
            · wp_unfold; rw [h40_1]
              refine co_arb_lt_disj_call hArbLt hwfB (by framecalc using hva0B)
                fun ltRc stC mC hlt01 hwfC hExtBC hltSound hmC => ?_
              have hExt0C := PoolState.Extends.trans hExt0B hExtBC
              fbranch hltTrue hltFalse
              · wp_unfold
                have hlt1 : ltRc = 1#64 := hlt01.resolve_left hltTrue
                have ha0 := q_arbAt_to_slot_sep (by framecalc using hmC : (ArbAt stC aw va0 ⋆ _) mC)
                have ha1 := q_arbAt_to_slot_sep
                  (by framecalc using ha0 : (ArbAt stC (aw + 40#64) va1 ⋆ _) mC)
                have hz0 := q_acbAt_to_slot_sep (by framecalc using ha1 : (AcbAt stB zw vw0 ⋆ _) mC)
                have hz1 := q_acbAt_to_slot_sep
                  (by framecalc using hz0 : (AcbAt stB (zw + 80#64) vw1 ⋆ _) mC)
                exact hBrk (BitVec.ofInt 64 (-1)) prec mC ⟨stC, Or.inr (Or.inl rfl), hwfC, hExt0C,
                  fun _ => hltSound hlt1 (cRealAbs zx.2) (cRealAbs zy.2) hAbs0 hAbs1,
                  fun h => absurd h (by decide), fun h => absurd h (by decide),
                  by framecalc using hz1⟩
              · wp_unfold; rw [h40_1]
                refine co_arb_gt_disj_call hArbGt hwfC (by framecalc using hmC)
                  fun gtRc stD mD hgt01 hwfD hExtCD hgtSound hmD => ?_
                have hExt0D := PoolState.Extends.trans hExt0C hExtCD
                have hExtBD := PoolState.Extends.trans hExtBC hExtCD
                have hzw0D := sep_mono (P' := AcbAt stD zw vw0)
                  (fun _ h => q_acbAt_mono hExtBD h)
                  (by framecalc using hmD : (AcbAt stB zw vw0 ⋆ _) mD)
                have hzw1D := sep_mono (P' := AcbAt stD (zw + 80#64) vw1)
                  (fun _ h => q_acbAt_mono hExtBD h)
                  (by framecalc using hzw0D : (AcbAt stB (zw + 80#64) vw1 ⋆ _) mD)
                fbranch hgtTrue hgtFalse
                · wp_unfold
                  have hgt1 : gtRc = 1#64 := hgt01.resolve_left hgtTrue
                  have hz0 := q_acbAt_to_slot_sep
                    (by framecalc using hzw1D : (AcbAt stD zw vw0 ⋆ _) mD)
                  have hz1 := q_acbAt_to_slot_sep
                    (by framecalc using hz0 : (AcbAt stD (zw + 80#64) vw1 ⋆ _) mD)
                  exact hBrk 1#64 prec mD ⟨stD, Or.inr (Or.inr (Or.inr rfl)), hwfD, hExt0D,
                    fun h => absurd h (by decide), fun h => absurd h (by decide),
                    fun _ => hgtSound hgt1 (cRealAbs zx.2) (cRealAbs zy.2) hAbs0 hAbs1,
                    by framecalc using hz1⟩
                · exact co_cmp_conj_and_refine_wp hArenaAlloc hInit hConj hEqual hRefine
                    hcmpInit har hwfD hExt0D hprecPos hprecNat h80_1 hcon0 huniq0 hcon1 huniq1
                    (by framecalc using hzw1D) hBrk hBack
          · rintro rfl hmB
            have hExt0B := PoolState.Extends.trans hExt0A hExtAB
            have hz0 := q_acbAt_to_slot_sep (by framecalc using hmB : (AcbAt stA zw vw0 ⋆ _) mB)
            have hz1 := q_acbAt_to_slot_sep
              (by framecalc using hz0 : (AcbAt stB (zw + 80#64) vw1 ⋆ _) mB)
            have ha0 := q_arbAt_to_slot_sep (by framecalc using hz1 : (ArbAt stA aw va0 ⋆ _) mB)
            fbranch hr2Fail hr2Ok
            · wp_unfold
              exact hBrk cmpInit prec mB ⟨stB, Or.inl hcmpInit, hwfB, hExt0B,
                fun h => absurd (hcmpInit.symm.trans h) (by decide),
                fun h => absurd (hcmpInit.symm.trans h) (by decide),
                fun h => absurd (hcmpInit.symm.trans h) (by decide), by framecalc using ha0⟩
            · exact absurd rfl hr2Ok
      · rintro rfl hmA
        have hExt0A := PoolState.Extends.trans hExtL hExtLA
        have hz0 := q_acbAt_to_slot_sep (by framecalc using hmA : (AcbAt stA zw vw0 ⋆ _) mA)
        have hz1 := q_acbAt_to_slot_sep
          (by framecalc using hz0 : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mA)
        fbranch hr1Fail hr1Ok
        · wp_unfold
          exact hBrk cmpInit prec mA ⟨stA, Or.inl hcmpInit, hwfA, hExt0A,
            fun h => absurd (hcmpInit.symm.trans h) (by decide),
            fun h => absurd (hcmpInit.symm.trans h) (by decide),
            fun h => absurd (hcmpInit.symm.trans h) (by decide), by framecalc using hz1⟩
        · exact absurd rfl hr1Ok
    · wp_unfold
      have hz0 := q_acbAt_to_slot_sep (by framecalc using hmL : (AcbAt stL zw vw0 ⋆ _) mL)
      have hz1 := q_acbAt_to_slot_sep (by framecalc using hz0 : (AcbAt stL (zw + 80#64) vw1 ⋆ _) mL)
      exact hBrk cmpInit prec mL ⟨stL, Or.inl hcmpInit, hwfL, hExtL,
        fun h => absurd (hcmpInit.symm.trans h) (by decide),
        fun h => absurd (hcmpInit.symm.trans h) (by decide),
        fun h => absurd (hcmpInit.symm.trans h) (by decide), by framecalc using hz1⟩
  · intro _ hJ; wp_unfold
    exact hJ 128#64 m7 ⟨st3, encX, encY, by decide, hwf3, hExt03,
      hconX, huniqX, hconY, huniqY, by framecalc using hm7⟩

private theorem co_rootOrder_err (zx zy : CComplex) :
    RootOrderCertSound (BitVec.ofInt 64 (-2)) zx zy :=
  ⟨Or.inl rfl, fun h => absurd h (by decide),
   fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

public section

/-! ## 6. `qqbar_cmp_root_order_cert_wp` -/

theorem qqbar_cmp_root_order_cert_wp (Γ : Env)
    (hIsRealCert : Γ.Has "qqbar_is_real_cert" qqbarIsRealCertSpec)
    (hEqualCert : Γ.Has "qqbar_equal_cert" qqbarEqualCertSpec)
    (hCmpReCert : Γ.Has "qqbar_cmp_re_cert" qqbarCmpReCertSpec)
    (hCmpImCert : Γ.Has "qqbar_cmp_im_cert" qqbarCmpImCertSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hAcbSet : Γ.Has "acb_set" acbSetFullSpec)
    (hArbAbs : Γ.Has "arb_abs" arbAbsFullSpec)
    (hArbLt : Γ.Has "arb_lt" arbLtFullSpec)
    (hArbGt : Γ.Has "arb_gt" arbGtFullSpec)
    (hArenaAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hInit : Γ.Has "qqbar_init" qqbarInitSpec)
    (hConj : Γ.Has "qqbar_conj" qqbarConjFullSpec)
    (hEqual : Γ.Has "qqbar_equal" qqbarEqualFullSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec) :
    ∀ xs m Q X, qqbarCmpRootOrderCertSpec xs m Q X →
      Func.wp Γ qqbar_cmp_root_order_cert.body xs m Q X := by
  rintro ⟨ctxPtr, xPtr, yPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, Py, zx, zy, dX, dY, R,
      hwf, har, hm, hQ⟩
  dsimp only [Func.wp, qqbar_cmp_root_order_cert, qqbar_cmp_root_order_cert_body]
  -- 1. `rx = qqbar_is_real_cert(ctx, x)`, `ry = qqbar_is_real_cert(ctx, y)`
  obtain ⟨hxyEq, hmX⟩ := cert_cmpPair_unpack_x (by framecalc using hm :
    (QqbarCmpPairDom st xPtr yPtr Px Py zx zy dX dY ⋆ _) m)
  refine wp_call_spec hIsRealCert ?_; dsimp only [vals, Arg.val]
  refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, Px, zx, dX,
    QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ R, hwf, har, by framecalc using hmX,
    fun rx st1 m1 hrx3 hwf1 hExt1 hrx1R hrx0R hm1 => ?_⟩
  dsimp only
  have hm1Pair : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆
      QqbarCmpPairDom st1 xPtr yPtr Px Py zx zy dX dY ⋆ R) m1 := by
    have hP := cert_cmpPair_repack_x hExt1 hxyEq (by framecalc using hm1 :
      (WithDom (QqbarIsoAt st1 xPtr Px zx) dX ⋆ QqbarUnaryDomRest st xPtr yPtr Py zy dY ⋆ _) m1)
    framecalc using hP
  fbranch hrxNeg hrxNonNeg
  · wp_unfold
    exact hQ (BitVec.ofInt 64 (-2)) st1 m1 hwf1 hExt1 (co_rootOrder_err zx zy) hm1Pair
  · have hrx01 : rx = 0#64 ∨ rx = 1#64 := by
      rcases hrx3 with rfl | h01
      · exact absurd hrxNonNeg (by decide)
      · exact h01
    obtain ⟨_, hmY⟩ := cert_cmpPair_unpack_y (by framecalc using hm1Pair :
      (QqbarCmpPairDom st1 xPtr yPtr Px Py zx zy dX dY ⋆ _) m1)
    refine wp_call_spec hIsRealCert ?_; dsimp only [vals, Arg.val]
    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st1, ar, Py, zy,
      if xPtr = yPtr then dX else dY, QqbarUnaryDomRest st1 yPtr xPtr Px zx dX ⋆ R,
      hwf1, har, by framecalc using hmY, fun ry st2 m2 hry3 hwf2 hExt12 hry1R hry0R hm2 => ?_⟩
    dsimp only
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    have hm2Pair : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st2 ar scrPtr scrCap ⋆
        QqbarCmpPairDom st2 xPtr yPtr Px Py zx zy dX dY ⋆ R) m2 := by
      have hP := cert_cmpPair_repack_y hExt12 hxyEq (by framecalc using hm2 :
        (WithDom (QqbarIsoAt st2 yPtr Py zy) (if xPtr = yPtr then dX else dY) ⋆
          QqbarUnaryDomRest st1 yPtr xPtr Px zx dX ⋆ _) m2)
      framecalc using hP
    fbranch hryNeg hryNonNeg
    · wp_unfold
      exact hQ (BitVec.ofInt 64 (-2)) st2 m2 hwf2 hExt02 (co_rootOrder_err zx zy) hm2Pair
    · have hry01 : ry = 0#64 ∨ ry = 1#64 := by
        rcases hry3 with rfl | h01
        · exact absurd hryNonNeg (by decide)
        · exact h01
      fbranch hneReal heqReal
      · fjoin_vars (inv := fun (rv : BitVec 32) mJ =>
            mJ = m2 ∧ ((rv = BitVec.ofInt 32 (-1) ∧ zx.2 = 0 ∧ zy.2 ≠ 0) ∨
              (rv = 1#32 ∧ zy.2 = 0 ∧ zx.2 ≠ 0)))
        · rintro ⟨rfl, ⟨rfl, hzx0, hzyNe⟩ | ⟨rfl, hzy0, hzxNe⟩⟩
          · wp_unfold
            exact hQ (BitVec.signExtend 64 (BitVec.ofInt 32 (-1))) st2 _ hwf2 hExt02
              ⟨Or.inr (Or.inl (by decide)), fun _ => Or.inl ⟨hzx0, hzyNe⟩,
               fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ hm2Pair
          · wp_unfold
            exact hQ (BitVec.signExtend 64 1#32) st2 _ hwf2 hExt02
              ⟨Or.inr (Or.inr (Or.inr (by decide))), fun h => absurd h (by decide),
               fun h => absurd h (by decide), fun _ => Or.inl ⟨hzy0, hzxNe⟩⟩ hm2Pair
        · fbranch hrxNz hrxZ
          · wp_unfold
            have hrx1 : rx = 1#64 := hrx01.resolve_left hrxNz
            have hry0 : ry = 0#64 := hry01.resolve_right fun h1 => hneReal (hrx1.trans h1.symm)
            exact hJ (-1#32) m2 ⟨rfl, Or.inl ⟨by decide, hrx1R hrx1, hry0R hry0⟩⟩
          · wp_unfold
            have hry1 : ry = 1#64 := hry01.resolve_left fun h0 => hneReal (hrxZ.trans h0.symm)
            exact hJ 1#32 m2 ⟨rfl, Or.inr ⟨rfl, hry1R hry1, hrx0R hrxZ⟩⟩
      · have hRealIff : zx.2 = 0 ↔ zy.2 = 0 := by
          rcases hrx01 with rfl | rfl
          · have hry0 : ry = 0#64 := heqReal.symm
            exact ⟨fun h => absurd h (hrx0R rfl), fun h => absurd h (hry0R hry0)⟩
          · have hry1 : ry = 1#64 := heqReal.symm
            exact ⟨fun _ => hry1R hry1, fun _ => hrx1R rfl⟩
        -- 2. `cr = qqbar_cmp_re_cert(ctx, x, y)`
        refine wp_call_spec hCmpReCert ?_; dsimp only [vals, Arg.val]
        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st2, ar,
          Px, Py, zx, zy, dX, dY, R, hwf2, har, hm2Pair,
          fun cr st3 m3 hcr4 hwf3 hExt23 hcrLt hcrEq hcrGt hm3 => ?_⟩
        dsimp only
        have hExt03 := PoolState.Extends.trans hExt02 hExt23
        fbranch hcrErr hcrOk
        · wp_unfold
          exact hQ (BitVec.ofInt 64 (-2)) st3 m3 hwf3 hExt03 (co_rootOrder_err zx zy) hm3
        · fbranch hcrNz hcrZ
          · wp_unfold
            rcases hcr4 with rfl | rfl | rfl | rfl
            · exact absurd rfl hcrOk
            · have h0m : (0#64 : BitVec 64) - BitVec.ofInt 64 (-1) = 1#64 := by decide
              exact hQ (0#64 - BitVec.ofInt 64 (-1)) st3 m3 hwf3 hExt03
                ⟨Or.inr (Or.inr (Or.inr h0m)), fun h => absurd (h0m.symm.trans h) (by decide),
                 fun h => absurd (h0m.symm.trans h) (by decide),
                 fun _ => Or.inr ⟨hRealIff.symm, Or.inl (hcrLt rfl)⟩⟩ hm3
            · exact absurd rfl hcrNz
            · have h0m : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := by decide
              exact hQ (0#64 - 1#64) st3 m3 hwf3 hExt03
                ⟨Or.inr (Or.inl h0m), fun _ => Or.inr ⟨hRealIff, Or.inl (hcrGt rfl)⟩,
                 fun h => absurd (h0m.symm.trans h) (by decide),
                 fun h => absurd (h0m.symm.trans h) (by decide)⟩ hm3
          · have hReEq : zx.1 = zy.1 := hcrEq hcrZ
            fbranch hrxReal2 hbothNonreal
            · wp_unfold
              have hrx1 : rx = 1#64 := hrx01.resolve_left hrxReal2
              have hzx0 : zx.2 = 0 := hrx1R hrx1
              have hzy0 : zy.2 = 0 := hRealIff.mp hzx0
              exact hQ 0#64 st3 m3 hwf3 hExt03
                ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => absurd h (by decide),
                 fun _ => Prod.ext hReEq (hzx0.trans hzy0.symm),
                 fun h => absurd h (by decide)⟩ hm3
            · -- 3. `eq = qqbar_equal_cert(ctx, x, y)`
              refine wp_call_spec hEqualCert ?_; dsimp only [vals, Arg.val]
              refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st3, ar,
                Px, Py, zx, zy, dX, dY, R, hwf3, har, hm3,
                fun eq st4 m4 heq3 hwf4 hExt34 heq1 _ hm4 => ?_⟩
              dsimp only
              have hExt04 := PoolState.Extends.trans hExt03 hExt34
              fbranch heqIs1 heqNot1
              · wp_unfold
                exact hQ 0#64 st4 m4 hwf4 hExt04
                  ⟨Or.inr (Or.inr (Or.inl rfl)), fun h => absurd h (by decide),
                   fun _ => heq1 heqIs1, fun h => absurd h (by decide)⟩ hm4
              · fbranch heqNeg heqNonNeg
                · wp_unfold
                  exact hQ (BitVec.ofInt 64 (-2)) st4 m4 hwf4 hExt04 (co_rootOrder_err zx zy) hm4
                · -- 4. Scratch alloc `zw[2]` (160 B) and `aw[2]` (80 B)
                  obtain ⟨hcap58, hscrPos, hscrFit, hu4⟩ := qqbarCtxPtrs_unpack
                    (by framecalc using hm4 :
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar scrPtr scrCap ⋆
                        _) m4)
                  have hldArb : loadVal m4 i64 (ctxPtr + 8#64) = some arbPtr :=
                    loadVal_cell64 (by framecalc using hu4)
                  have hldS0 : loadVal m4 i64 (arbPtr + 8#64) = some scrPtr :=
                    loadVal_cell64 (by framecalc using hu4)
                  have hldC0 : loadVal m4 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) :=
                    loadVal_cell64 (by framecalc using hu4)
                  wp_unfold
                  refine ⟨arbPtr, hldArb, scrPtr, hldS0, BitVec.ofNat 64 scrCap, hldC0, ?_⟩
                  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                  refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit,
                    by framecalc using hu4, fun zw m5 hzwRes => ?_⟩
                  dsimp only
                  have hal160 :
                      (((if (2#64 * 80#64 : BitVec 64).toNat = 0 then 8
                         else (2#64 * 80#64 : BitVec 64).toNat) + 7) / 8) * 8 = 160 := by decide
                  have hal80 :
                      (((if (2#64 * 40#64 : BitVec 64).toNat = 0 then 8
                         else (2#64 * 40#64 : BitVec 64).toNat) + 7) / 8) * 8 = 80 := by decide
                  rw [show (2 : BitVec 64) * 80 = 2#64 * 80#64 from rfl, hal160] at hzwRes
                  have hZwU : ∃ used1 : Nat, used1 ≤ scrCap ∧
                      (zw ≠ 0#64 → used1 = 160 ∧ zw = scrPtr) ∧
                      (ArbCtxPtrs arbPtr poolPtr st4 (scrPtr + BitVec.ofNat 64 used1)
                        (scrCap - used1) ⋆ region scrPtr used1 ⋆ cell64 ctxPtr polyPtr ⋆
                       cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                       cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
                       QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆ R) m5 := by
                    rcases hzwRes with ⟨h0, hm5⟩ | ⟨hEq, _, h160Le, hm5⟩
                    · refine ⟨0, Nat.zero_le _, fun h => absurd h0 h, ?_⟩
                      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
                        Nat.sub_zero, region_zero]
                      have hA := acbCtxPtrs_to_arbCtx hcap58 hscrPos hscrFit
                        (by unfold AcbCtxPtrs; framecalc using hm5 :
                          (AcbCtxPtrs arbPtr poolPtr st4 scrPtr scrCap ⋆ _) m5)
                      framecalc using hA
                    · refine ⟨160, h160Le, fun _ => ⟨rfl, hEq⟩, ?_⟩
                      have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h160Le
                      have hA := acbCtxPtrs_to_arbCtx hsub.1 hsub.2.1 hsub.2.2
                        (by unfold AcbCtxPtrs; framecalc using hm5 :
                          (AcbCtxPtrs arbPtr poolPtr st4 (scrPtr + 160#64) (scrCap - 160) ⋆ _) m5)
                      framecalc using hA
                  obtain ⟨used1, hu1Le, hZwT, hm5⟩ := hZwU
                  have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hu1Le
                  obtain ⟨_, _, _, ha5⟩ := arbCtxPtrs_to_acbCtx (by framecalc using hm5 :
                    (ArbCtxPtrs arbPtr poolPtr st4 (scrPtr + BitVec.ofNat 64 used1)
                      (scrCap - used1) ⋆ _) m5)
                  unfold AcbCtxPtrs at ha5; wp_unfold
                  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
                  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 used1, scrCap - used1, _,
                    hsub1.1, hsub1.2.1, hsub1.2.2, by framecalc using ha5, fun aw m6 hawRes => ?_⟩
                  dsimp only
                  rw [show (2 : BitVec 64) * 40 = 2#64 * 40#64 from rfl, hal80] at hawRes
                  have hAwU : ∃ used2 : Nat, used1 + used2 ≤ scrCap ∧
                      (aw ≠ 0#64 → used2 = 80 ∧ aw = scrPtr + BitVec.ofNat 64 used1) ∧
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st4 ar
                        (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
                       region scrPtr used1 ⋆ region (scrPtr + BitVec.ofNat 64 used1) used2 ⋆
                       QqbarCmpPairDom st4 xPtr yPtr Px Py zx zy dX dY ⋆ R) m6 := by
                    rcases hawRes with ⟨h0, hm6⟩ | ⟨hEq, _, h80Le, hm6⟩
                    · refine ⟨0, by omega, fun h => absurd h0 h, ?_⟩
                      simp only [Nat.add_zero, region_zero]
                      have hctx := qqbarCtxPtrs_pack hsub1.1 hsub1.2.1 hsub1.2.2
                        (by framecalc using hm6 : (cell64 ctxPtr polyPtr ⋆
                          cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                          cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                          cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 used1) ⋆
                          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - used1)) ⋆
                          BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar ⋆
                          region (scrPtr + BitVec.ofNat 64 used1) (scrCap - used1) ⋆ _) m6)
                      framecalc using hctx
                    · refine ⟨80, by omega, fun _ => ⟨rfl, hEq⟩, ?_⟩
                      have hsub2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit
                        (by omega : used1 + 80 ≤ scrCap)
                      have hadd : scrPtr + BitVec.ofNat 64 used1 + 80#64 =
                          scrPtr + BitVec.ofNat 64 (used1 + 80) := by
                        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                      rw [hadd, show scrCap - used1 - 80 = scrCap - (used1 + 80) by omega] at hm6
                      have hctx := qqbarCtxPtrs_pack hsub2.1 hsub2.2.1 hsub2.2.2
                        (by framecalc using hm6 : (cell64 ctxPtr polyPtr ⋆
                          cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                          cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                          cell64 (arbPtr + 8#64) (scrPtr + BitVec.ofNat 64 (used1 + 80)) ⋆
                          cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - (used1 + 80))) ⋆
                          BiPool.At poolPtr st4 ⋆ FlintArenaAt arenaPtr ar ⋆
                          region (scrPtr + BitVec.ofNat 64 (used1 + 80))
                            (scrCap - (used1 + 80)) ⋆ _) m6)
                      framecalc using hctx
                  obtain ⟨used2, hu12Le, hAwT, hm6⟩ := hAwU
                  wp_unfold
                  -- 5. Unified post-`if (zw != 0 && aw != 0)` join: restore scratch + final order
                  fjoin_vars (inv := fun cmpAbs mF =>
                    ∃ stF : PoolState,
                      (cmpAbs = BitVec.ofInt 64 (-2) ∨ cmpAbs = BitVec.ofInt 64 (-1) ∨
                        cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
                      stF.Wf ∧ st.Extends stF ∧
                      (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
                      (cmpAbs = 0#64 → cRealAbs zx.2 = cRealAbs zy.2) ∧
                      (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
                        (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
                       region scrPtr (used1 + used2) ⋆
                       QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R) mF)
                  · rintro ⟨stF, hcmp, hwfF, hExtF, hltA, heqA, hgtA, hmF⟩
                    have hArbF := qqbarCtxPtrs_to_arbCtx (by framecalc using hmF :
                      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
                        (scrPtr + BitVec.ofNat 64 (used1 + used2)) (scrCap - (used1 + used2)) ⋆
                        _) mF)
                    obtain ⟨hok1, hok2, hmRest⟩ :=
                      arbCtxPtrs_restore_region hcap58 hscrPos hscrFit hu12Le
                      (by framecalc using hArbF :
                        (ArbCtxPtrs arbPtr poolPtr stF (scrPtr + BitVec.ofNat 64 (used1 + used2))
                          (scrCap - (used1 + used2)) ⋆ region scrPtr (used1 + used2) ⋆ _) mF)
                    wp_unfold; refine ⟨hok1, hok2, ?_⟩
                    have hctxF := qqbarCtxPtrs_of_arbCtx (by framecalc using hmRest :
                      (ArbCtxPtrs arbPtr poolPtr stF scrPtr scrCap ⋆
                        (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆
                         cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
                         FlintArenaAt arenaPtr ar ⋆
                         (QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆ R)))
                        (storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
                          (BitVec.ofNat 64 scrCap)))
                    generalize storeMem (storeMem mF i64 (arbPtr + 8#64) scrPtr) i64
                      (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) = mR at hctxF ⊢
                    fbranch hcaErr hcaOk
                    · exact hQ (BitVec.ofInt 64 (-2)) stF mR hwfF hExtF (co_rootOrder_err zx zy)
                        (by framecalc using hctxF)
                    · fbranch hcaNz hcaZ
                      · rcases hcmp with rfl | rfl | rfl | rfl
                        · exact absurd rfl hcaOk
                        · exact hQ (BitVec.ofInt 64 (-1)) stF mR hwfF hExtF
                            ⟨Or.inr (Or.inl rfl),
                             fun _ => Or.inr ⟨hRealIff, Or.inr ⟨hReEq, Or.inl (hltA rfl)⟩⟩,
                             fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
                            (by framecalc using hctxF)
                        · exact absurd rfl hcaNz
                        · exact hQ 1#64 stF mR hwfF hExtF
                            ⟨Or.inr (Or.inr (Or.inr rfl)), fun h => absurd h (by decide),
                             fun h => absurd h (by decide),
                             fun _ => Or.inr ⟨hRealIff.symm,
                               Or.inr ⟨hReEq.symm, Or.inl (hgtA rfl)⟩⟩⟩
                            (by framecalc using hctxF)
                      · have hAbsEq : cRealAbs zx.2 = cRealAbs zy.2 := heqA hcaZ
                        refine wp_call_spec hCmpImCert ?_; dsimp only [vals, Arg.val]
                        refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, stF, ar,
                          Px, Py, zx, zy, dX, dY, R, hwfF, har, by framecalc using hctxF,
                          fun ci stI mI hci4 hwfI hExtFI hciLt hciEq hciGt hmI => ?_⟩
                        dsimp only
                        have hExt0I := PoolState.Extends.trans hExtF hExtFI
                        fbranch hciErr hciOk
                        · wp_unfold
                          exact hQ (BitVec.ofInt 64 (-2)) stI mI hwfI hExt0I
                            (co_rootOrder_err zx zy) hmI
                        · wp_unfold
                          rcases hci4 with rfl | rfl | rfl | rfl
                          · exact absurd rfl hciOk
                          · have h0m : (0#64 : BitVec 64) - BitVec.ofInt 64 (-1) = 1#64 := by decide
                            exact hQ (0#64 - BitVec.ofInt 64 (-1)) stI mI hwfI hExt0I
                              ⟨Or.inr (Or.inr (Or.inr h0m)),
                               fun h => absurd (h0m.symm.trans h) (by decide),
                               fun h => absurd (h0m.symm.trans h) (by decide),
                               fun _ => Or.inr ⟨hRealIff.symm,
                                 Or.inr ⟨hReEq.symm, Or.inr ⟨hAbsEq.symm, hciLt rfl⟩⟩⟩⟩ hmI
                          · have h0m : (0#64 : BitVec 64) - 0#64 = 0#64 := by decide
                            exact hQ (0#64 - 0#64) stI mI hwfI hExt0I
                              ⟨Or.inr (Or.inr (Or.inl h0m)),
                               fun h => absurd (h0m.symm.trans h) (by decide),
                               fun _ => Prod.ext hReEq (hciEq rfl),
                               fun h => absurd (h0m.symm.trans h) (by decide)⟩ hmI
                          · have h0m : (0#64 : BitVec 64) - 1#64 = BitVec.ofInt 64 (-1) := by decide
                            exact hQ (0#64 - 1#64) stI mI hwfI hExt0I
                              ⟨Or.inr (Or.inl h0m),
                               fun _ => Or.inr ⟨hRealIff,
                                 Or.inr ⟨hReEq, Or.inr ⟨hAbsEq, hciGt rfl⟩⟩⟩,
                               fun h => absurd (h0m.symm.trans h) (by decide),
                               fun h => absurd (h0m.symm.trans h) (by decide)⟩ hmI
                  · have hMergeScr : (region scrPtr (used1 + used2) ⋆ _) m6 :=
                      region_merge_step (a := used1) (b := used2) (by omega)
                        (by framecalc using hm6 :
                          (region scrPtr used1 ⋆ region (scrPtr + BitVec.ofNat 64 used1) used2 ⋆
                            _) m6)
                    fbranch hzwNz hzwZ
                    · fbranch hawNz hawZ
                      · obtain ⟨rfl, hzwEq⟩ := hZwT hzwNz
                        obtain ⟨rfl, hawEq⟩ := hAwT hawNz
                        have hslZw := cert_region160_to_acbSlots2
                          (by rw [hzwEq]; framecalc using hm6 : (region zw 160 ⋆ _) m6)
                        have hslAw := co_region80_to_arbSlots2
                          (by rw [hawEq]; framecalc using hslZw : (region aw 80 ⋆ _) m6)
                        wp_unfold
                        refine cert_acbSet_cmpPair_x hAcbSet hwf4 (by framecalc using hslAw)
                          fun encX m7 hconX huniqX hm7 => ?_
                        have h80_1 : BitVec.signExtend 64 (1 : BitVec 32) * 80 = 80#64 := by decide
                        have h40_1 : BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 := by decide
                        wp_unfold; rw [h80_1]
                        refine cert_acbSet_cmpPair_y hAcbSet hwf4 (by framecalc using hm7)
                          fun encY m8 hconY huniqY hm8 => ?_
                        have hJouter := hJ
                        refine wp_join_vars2 (fun cmpAbs _ mBrk =>
                          ∃ stF : PoolState,
                            (cmpAbs = BitVec.ofInt 64 (-2) ∨ cmpAbs = BitVec.ofInt 64 (-1) ∨
                              cmpAbs = 0#64 ∨ cmpAbs = 1#64) ∧
                            stF.Wf ∧ st.Extends stF ∧
                            (cmpAbs = BitVec.ofInt 64 (-1) → cRealAbs zx.2 < cRealAbs zy.2) ∧
                            (cmpAbs = 0#64 → cRealAbs zx.2 = cRealAbs zy.2) ∧
                            (cmpAbs = 1#64 → cRealAbs zy.2 < cRealAbs zx.2) ∧
                            (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr stF ar
                              (scrPtr + BitVec.ofNat 64 (160 + 80)) (scrCap - (160 + 80)) ⋆
                             QqbarCmpPairDom stF xPtr yPtr Px Py zx zy dX dY ⋆
                             AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆
                             ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ R) mBrk) ?_ ?_
                        · rintro _ cmpAbs _ mBrk ⟨stF, hcmp, hwfF, hExtF, hltA, heqA, hgtA, hmBrk⟩
                          wp_unfold
                          have hr1 := cert_acbSlots2_to_region160 (by framecalc using hmBrk :
                            (AcbSlot zw ⋆ AcbSlot (zw + 80#64) ⋆ _) mBrk)
                          have hr2 := co_arbSlots2_to_region80
                            (by framecalc using hr1 : (ArbSlot aw ⋆ ArbSlot (aw + 40#64) ⋆ _) mBrk)
                          rw [hzwEq, hawEq] at hr2
                          have hm240 := region_merge_step (a := 160) (b := 80) (by omega)
                            (by framecalc using hr2 :
                              (region scrPtr 160 ⋆ region (scrPtr + BitVec.ofNat 64 160) 80 ⋆
                                _) mBrk)
                          exact hJouter cmpAbs mBrk ⟨stF, hcmp, hwfF, hExtF, hltA, heqA, hgtA,
                            by framecalc using hm240⟩
                        · intro _ hBrk
                          exact co_cmp_abs_im_loop_wp hArbAbs hArbLt hArbGt hArenaAlloc hInit
                            hConj hEqual hRefine (by decide) har hwf4 hExt04 h80_1 h40_1 hconX
                            huniqX hconY huniqY (by framecalc using hm8) hBrk
                      · wp_unfold
                        exact hJ (BitVec.ofInt 64 (-2)) m6 ⟨st4, Or.inl rfl, hwf4, hExt04,
                          fun h => absurd h (by decide), fun h => absurd h (by decide),
                          fun h => absurd h (by decide), by framecalc using hMergeScr⟩
                    · wp_unfold
                      exact hJ (BitVec.ofInt 64 (-2)) m6 ⟨st4, Or.inl rfl, hwf4, hExt04,
                        fun h => absurd h (by decide), fun h => absurd h (by decide),
                        fun h => absurd h (by decide), by framecalc using hMergeScr⟩

end

/-! ## 7. Private Domain-Subtraction Helpers & `qqbar_roots_fmpz_poly_real_cert_wp` -/

private theorem rz_cell64_dom {p v : BitVec 64} {m : Mem 64} (h : cell64 p v m) :
    ∀ k, k ∈ m ↔ inRange p 8 k := by
  intro k; rw [← h, mem_At_iff]; simp only [Int.toBytes_length, inRange]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hsub : p + BitVec.ofNat 64 i - p = BitVec.ofNat 64 i := by bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi
  · intro hk; refine ⟨(k - p).toNat, hk, ?_⟩
    have : BitVec.ofNat 64 (k - p).toNat = k - p := by simpa using BitVec.ofNat_toNat 64 (k - p)
    rw [this]; bv_omega

private theorem rz_array64_dom {p : BitVec 64} :
    ∀ {xs : List (BitVec 64)} {m : Mem 64}, 8 * xs.length ≤ 2 ^ 64 → array64 p xs m →
      ∀ k, k ∈ m ↔ inRange p (8 * xs.length) k
  | [], m, _, hm, k => by
    have : m = ∅ := emp_iff.mp (by simpa [array64] using hm)
    subst this; simp [inRange]
  | _ :: xs, m, hlen, hm, k => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, _, h1, h2⟩
    have ih := rz_array64_dom (p := p + 8#64) (xs := xs) (m := m2) (by simp at hlen; omega) h2 k
    have hc := rz_cell64_dom h1 k
    rw [← hu, union_eq, mem_union_iff, hc, ih]
    simp only [inRange, List.length_cons] at hlen ⊢
    constructor
    · rintro (h | h)
      · omega
      · have h8n : (8#64 : BitVec 64).toNat = 8 := rfl
        have : (k - p).toNat = 8 + (k - (p + 8#64)).toNat := by
          have hk8 : k - p = 8#64 + (k - (p + 8#64)) := by bv_omega
          rw [hk8, BitVec.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
        omega
    · intro hk
      by_cases h8 : (k - p).toNat < 8
      · exact .inl h8
      · right
        have : (k - (p + 8#64)).toNat = (k - p).toNat - 8 := by
          have hk8 : k - (p + 8#64) = (k - p) - 8#64 := by bv_omega
          rw [hk8, BitVec.toNat_sub]; have : (8#64 : BitVec 64).toNat = 8 := rfl; omega
        omega

private theorem rz_sep_dom_iff {P Q : Mem 64 → Prop} {dP dQ : BitVec 64 → Prop} {m : Mem 64}
    (hP : ∀ m1, P m1 → ∀ k, k ∈ m1 ↔ dP k) (hQ : ∀ m2, Q m2 → ∀ k, k ∈ m2 ↔ dQ k)
    (hm : (P ⋆ Q) m) : ∀ k, k ∈ m ↔ dP k ∨ dQ k := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, _, h1, h2⟩
  intro k; rw [← hu, union_eq, mem_union_iff, hP m1 h1 k, hQ m2 h2 k]

private theorem rz_biPool_at_dom {pool : BitVec 64} {st1 st2 : PoolState}
    {m1 m2 : Mem 64} (hwf1 : st1.Wf) (hwf2 : st2.Wf) (hExt : st1.Extends st2)
    (h1 : BiPool.At pool st1 m1) (h2 : BiPool.At pool st2 m2) :
    ∀ k, k ∈ m1 ↔ k ∈ m2 := by
  rcases sep_iff.mp h1 with ⟨ml1, ms1, hu1, _, hl1, hs1⟩
  rcases sep_iff.mp h2 with ⟨ml2, ms2, hu2, _, hl2, hs2⟩
  have hLdom : ∀ {st : PoolState} {m : Mem 64}, st.Wf → BiPool.LimbsAt pool st m →
      ∀ k, k ∈ m ↔ inRange pool 8 k ∨ inRange (pool + 8#64) 8 k ∨ inRange (pool + 16#64) 8 k ∨
        inRange (pool + 24#64) 8 k ∨ inRange (pool + 32#64) 8 k ∨
        inRange st.limbsPtr (8 * st.limbs.length) k := by
    intro st m hwf hm
    have hm' : (cell64 pool st.limbsPtr ⋆ (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        (cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        (cell64 (pool + 24#64) st.scratchPtr ⋆
        (cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        array64 st.limbsPtr st.limbs))))) m := by unfold BiPool.LimbsAt at hm; framecalc using hm
    exact rz_sep_dom_iff (fun _ => rz_cell64_dom)
      (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
        (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
          (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
            (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
              (fun _ ha => rz_array64_dom (by have := hwf.2.1; omega) ha))))) hm'
  intro k
  rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff,
    hLdom hwf1 hl1 k, hLdom hwf2 hl2 k,
    rz_array64_dom (by have := hwf1.2.2; omega) hs1 k,
    rz_array64_dom (by have := hwf2.2.2; omega) hs2 k,
    hExt.1, hExt.2.1, hExt.2.2.1, hExt.2.2.2.1]

private def rzIvDom (p : BitVec 64) : Nat → BitVec 64 → Prop
  | 0, _ => False
  | n + 1, k =>
    inRange p 8 k ∨ inRange (p + 8#64) 8 k ∨
    inRange (p + 16#64) 8 k ∨ inRange (p + 24#64) 8 k ∨ rzIvDom (p + 32#64) n k

private theorem rz_ivSlots_dom :
    ∀ (n : Nat) (p : BitVec 64) {m : Mem 64}, QqbarIsoIntervalSlotsAt p n m →
      ∀ k, k ∈ m ↔ rzIvDom p n k
  | 0, _, m, hm, k => by
    have : m = ∅ := emp_iff.mp (by simpa [QqbarIsoIntervalSlotsAt] using hm)
    subst this; simp [rzIvDom]
  | n + 1, p, m, hm, k => by
    unfold QqbarIsoIntervalSlotsAt at hm
    have hm' : ((BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)) ⋆
        QqbarIsoIntervalSlotsAt (p + 32#64) n) m := by framecalc using hm
    rcases sep_iff.mp hm' with ⟨m1, m2, hu, _, h1, h2⟩
    rcases sep_iff.mp h1 with ⟨ma, mb, hua, _, ⟨w0, w1, ha⟩, ⟨w2, w3, hb⟩⟩
    have hda := rz_sep_dom_iff (fun _ => rz_cell64_dom) (fun _ => rz_cell64_dom) ha k
    have hdb := rz_sep_dom_iff (fun _ => rz_cell64_dom) (fun _ => rz_cell64_dom) hb k
    rw [show (p + 16#64) + 8#64 = p + 24#64 by bv_omega] at hdb
    have hdt := rz_ivSlots_dom n (p + 32#64) h2 k
    rw [← hu, ← hua, union_eq, union_eq, mem_union_iff, mem_union_iff, hda, hdb, hdt]
    simp only [rzIvDom]; grind

private theorem rz_ivArr_dom {st : PoolState} :
    ∀ (ivs : List (Rat × Rat)) (p : BitVec 64) {m : Mem 64},
      QqbarIsoIntervalArrayAt st p ivs m → ∀ k, k ∈ m ↔ rzIvDom p ivs.length k
  | [], _, m, hm, k => by
    have : m = ∅ := emp_iff.mp (by simpa [QqbarIsoIntervalArrayAt] using hm)
    subst this; simp [rzIvDom]
  | (lo, hi) :: rest, p, m, hm, k => by
    unfold QqbarIsoIntervalArrayAt QqbarIsoIntervalAt at hm
    have hm' : ((BigRat.AtRat st p lo ⋆ BigRat.AtRat st (p + 16#64) hi) ⋆
        QqbarIsoIntervalArrayAt st (p + 32#64) rest) m := by framecalc using hm
    rcases sep_iff.mp hm' with ⟨m1, m2, hu, _, h1, h2⟩
    rcases sep_iff.mp h1 with ⟨ma, mb, hua, _, ⟨_, _, ha, _, _⟩, ⟨_, _, hb, _, _⟩⟩
    have hda := rz_sep_dom_iff (fun _ => rz_cell64_dom) (fun _ => rz_cell64_dom) ha k
    have hdb := rz_sep_dom_iff (fun _ => rz_cell64_dom) (fun _ => rz_cell64_dom) hb k
    rw [show (p + 16#64) + 8#64 = p + 24#64 by bv_omega] at hdb
    have hdt := rz_ivArr_dom rest (p + 32#64) h2 k
    rw [← hu, ← hua, union_eq, union_eq, mem_union_iff, mem_union_iff, hda, hdb, hdt]
    simp only [List.length_cons, rzIvDom]; grind

private theorem rz_ivDom_add :
    ∀ (a b : Nat) (p k : BitVec 64),
      rzIvDom p (a + b) k ↔ rzIvDom p a k ∨ rzIvDom (p + BitVec.ofNat 64 (32 * a)) b k
  | 0, b, p, k => by simp [rzIvDom]
  | a + 1, b, p, k => by
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    simp only [rzIvDom]
    have ih := rz_ivDom_add a b (p + 32#64) k
    have hp : p + 32#64 + BitVec.ofNat 64 (32 * a) = p + BitVec.ofNat 64 (32 * (a + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hp] at ih; grind

private theorem rz_optIv_tail_dom {st : PoolState} {p : BitVec 64} {ivs : List (Rat × Rat)}
    {cap : Nat} {m1 m2 : Mem 64} (hle : ivs.length ≤ cap)
    (h1 : OptQqbarIsoIntervalSlotsAt p cap m1) (h2 : OptQqbarIsoIntervalTailAt st p ivs cap m2) :
    ∀ k, k ∈ m2 ↔ k ∈ m1 := by
  unfold OptQqbarIsoIntervalSlotsAt at h1; unfold OptQqbarIsoIntervalTailAt at h2
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at h1 h2
    rw [emp_iff.mp h1, emp_iff.mp h2]; intro _; exact Iff.rfl
  · simp only [hp, ↓reduceIte] at h1 h2
    rcases sep_iff.mp h2 with ⟨ma, mb, hu, _, ha, hb⟩
    intro k
    rw [← hu, union_eq, mem_union_iff, rz_ivArr_dom ivs p ha k,
      rz_ivSlots_dom (cap - ivs.length) _ hb k, rz_ivSlots_dom cap p h1 k,
      ← rz_ivDom_add ivs.length (cap - ivs.length) p k, Nat.add_sub_of_le hle]

private theorem rz_optIv_slots_dom {p : BitVec 64} {cap : Nat} {m1 m2 : Mem 64}
    (h1 : OptQqbarIsoIntervalSlotsAt p cap m1) (h2 : OptQqbarIsoIntervalSlotsAt p cap m2) :
    ∀ k, k ∈ m2 ↔ k ∈ m1 := by
  unfold OptQqbarIsoIntervalSlotsAt at h1 h2
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at h1 h2; rw [emp_iff.mp h1, emp_iff.mp h2]; intro _; exact Iff.rfl
  · simp only [hp, ↓reduceIte] at h1 h2
    intro k; rw [rz_ivSlots_dom cap p h1 k, rz_ivSlots_dom cap p h2 k]

private theorem rz_flintArena_dom {arenaPtr : BitVec 64} {ar : ArenaState} {m : Mem 64}
    (har : ar.Wf) (hm : FlintArenaAt arenaPtr ar m) :
    ∀ k, k ∈ m ↔ inRange arenaPtr 8 k ∨ inRange (arenaPtr + 8#64) 8 k ∨
      inRange (arenaPtr + 16#64) 8 k ∨
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) k ∨ ar.retired k := by
  have hm' : (cell64 arenaPtr ar.bufPtr ⋆
      (cell64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top) ⋆
      (cell64 (arenaPtr + 16#64) (BitVec.ofNat 64 ar.cap) ⋆
      (region (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.cap - ar.top) ⋆ MemDom ar.retired)))) m := by
    unfold FlintArenaAt at hm; framecalc using hm
  exact rz_sep_dom_iff (fun _ => rz_cell64_dom)
    (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
      (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
        (fun _ => rz_sep_dom_iff
          (fun _ hr => region_to_memDom (by have := har.2.1; omega) hr)
          (fun _ hd => hd)))) hm'

private theorem rz_ctxRoots_dom_eq {ctx poly arb pool arena scr rootsPtr : BitVec 64}
    {scrCap cap : Nat} {st1 st2 : PoolState} {ar1 ar2 : ArenaState}
    {dRoots1 dRoots2 : BitVec 64 → Prop} {P2 : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hwf1 : st1.Wf) (hwf2 : st2.Wf) (hExtS : st1.Extends st2)
    (har1 : ar1.Wf) (har2 : ar2.Wf) (hExtA : ar1.Extends ar2)
    (hCons : ar1.Conserves ar2 (optDom rootsPtr dRoots1) (optDom rootsPtr dRoots2))
    (hP2Dom : ∀ mR, P2 mR → ∀ k, k ∈ mR ↔ optDom rootsPtr dRoots2 k)
    (h1 : (QqbarCtxPtrs ctx poly arb pool arena st1 ar1 scr scrCap ⋆
      OptQqbarHdrSlotsAt rootsPtr cap dRoots1) m1)
    (h2 : (QqbarCtxPtrs ctx poly arb pool arena st2 ar2 scr scrCap ⋆ P2) m2) :
    ∀ k, k ∈ m2 ↔ k ∈ m1 := by
  obtain ⟨hcap58, _, _, hu1⟩ := qqbarCtxPtrs_unpack h1
  obtain ⟨_, _, _, hu2⟩ := qqbarCtxPtrs_unpack h2
  have hOpt1 : ∀ mR, OptQqbarHdrSlotsAt rootsPtr cap dRoots1 mR →
      ∀ k, k ∈ mR ↔ optDom rootsPtr dRoots1 k := by
    intro mR hmR k; unfold OptQqbarHdrSlotsAt at hmR; unfold optDom
    by_cases hr : rootsPtr = 0#64
    · simp only [hr, ↓reduceIte] at hmR ⊢; rw [emp_iff.mp hmR]; simp
    · simp only [hr, ↓reduceIte] at hmR
      exact ⟨fun hk => ⟨hr, (hmR.2 k).mp hk⟩, fun ⟨_, hd⟩ => (hmR.2 k).mpr hd⟩
  have h1' : ((cell64 ctx poly ⋆ (cell64 (ctx + 8#64) arb ⋆ (cell64 poly pool ⋆
      (cell64 (poly + 8#64) arena ⋆ (cell64 arb pool ⋆ (cell64 (arb + 8#64) scr ⋆
      (cell64 (arb + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scr scrCap))))))) ⋆
      (BiPool.At pool st1 ⋆ (FlintArenaAt arena ar1 ⋆
        OptQqbarHdrSlotsAt rootsPtr cap dRoots1))) m1 := by framecalc using hu1
  have h2' : ((cell64 ctx poly ⋆ (cell64 (ctx + 8#64) arb ⋆ (cell64 poly pool ⋆
      (cell64 (poly + 8#64) arena ⋆ (cell64 arb pool ⋆ (cell64 (arb + 8#64) scr ⋆
      (cell64 (arb + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scr scrCap))))))) ⋆
      (BiPool.At pool st2 ⋆ (FlintArenaAt arena ar2 ⋆ P2))) m2 := by framecalc using hu2
  rcases sep_iff.mp h1' with ⟨mf1, md1, hu1', _, hmf1, hmd1⟩
  rcases sep_iff.mp h2' with ⟨mf2, md2, hu2', _, hmf2, hmd2⟩
  rcases sep_iff.mp hmd1 with ⟨mp1, ma1, hud1, _, hmp1, hma1⟩
  rcases sep_iff.mp hmd2 with ⟨mp2, ma2, hud2, _, hmp2, hma2⟩
  rcases sep_iff.mp hma1 with ⟨mar1, mrt1, hua1, _, hmar1, hmrt1⟩
  rcases sep_iff.mp hma2 with ⟨mar2, mrt2, hua2, _, hmar2, hmrt2⟩
  have hfix : ∀ {mF}, (cell64 ctx poly ⋆ (cell64 (ctx + 8#64) arb ⋆ (cell64 poly pool ⋆
      (cell64 (poly + 8#64) arena ⋆ (cell64 arb pool ⋆ (cell64 (arb + 8#64) scr ⋆
      (cell64 (arb + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scr scrCap))))))) mF →
      ∀ k, k ∈ mF ↔ inRange ctx 8 k ∨ inRange (ctx + 8#64) 8 k ∨ inRange poly 8 k ∨
        inRange (poly + 8#64) 8 k ∨ inRange arb 8 k ∨ inRange (arb + 8#64) 8 k ∨
        inRange (arb + 16#64) 8 k ∨ inRange scr scrCap k := fun h =>
    rz_sep_dom_iff (fun _ => rz_cell64_dom)
      (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
        (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
          (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
            (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
              (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
                (fun _ => rz_sep_dom_iff (fun _ => rz_cell64_dom)
                  (fun _ hr => region_to_memDom (by omega) hr))))))) h
  intro k
  have hTail : inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (ar1.cap - ar1.top) k ↔
      ar1.Delta ar2 k ∨ inRange (ar2.bufPtr + BitVec.ofNat 64 ar2.top) (ar2.cap - ar2.top) k := by
    have hsplit := inRange_add_iff (a := ar1.bufPtr + BitVec.ofNat 64 ar1.top) (k := k)
      (n1 := ar2.top - ar1.top) (n2 := ar1.cap - ar2.top)
      (by have := har1.2.1; have := har2.1; have := hExtA.2.1; have := hExtA.2.2.1; omega)
    have hsum : ar2.top - ar1.top + (ar1.cap - ar2.top) = ar1.cap - ar1.top := by
      have := har2.1; have := hExtA.2.1; have := hExtA.2.2.1; omega
    have hptr : ar1.bufPtr + BitVec.ofNat 64 ar1.top + BitVec.ofNat 64 (ar2.top - ar1.top) =
        ar2.bufPtr + BitVec.ofNat 64 ar2.top := by
      rw [hExtA.1, BitVec.add_assoc, ← BitVec.ofNat_add,
        Nat.add_sub_of_le hExtA.2.2.1]
    rw [hsum, hptr, show ar1.cap - ar2.top = ar2.cap - ar2.top by rw [hExtA.2.1]] at hsplit
    exact hsplit
  have hConsK := hCons k
  rw [← hu1', ← hu2', ← hud1, ← hud2, ← hua1, ← hua2]
  simp only [union_eq, mem_union_iff, hfix hmf1 k, hfix hmf2 k,
    rz_biPool_at_dom hwf1 hwf2 hExtS hmp1 hmp2 k,
    rz_flintArena_dom har1 hmar1 k, rz_flintArena_dom har2 hmar2 k,
    hOpt1 mrt1 hmrt1 k, hP2Dom mrt2 hmrt2 k]
  grind

private theorem rz_sep_sub_dom_eq {m1 m2 ma1 ma2 mb1 mb2 : Mem 64}
    (hAll : ∀ k, k ∈ m2 ↔ k ∈ m1) (hB : ∀ k, k ∈ mb2 ↔ k ∈ mb1)
    (hu1 : ma1.union mb1 = m1) (hd1 : ma1.inter mb1 = ∅)
    (hu2 : ma2.union mb2 = m2) (hd2 : ma2.inter mb2 = ∅) :
    ∀ k, k ∈ ma2 ↔ k ∈ ma1 := by
  intro k
  have ha := hAll k; have hb := hB k
  rw [← hu1, ← hu2, union_eq, union_eq, mem_union_iff, mem_union_iff] at ha
  have h1 : ¬ (k ∈ ma1 ∧ k ∈ mb1) := fun h =>
    eq_empty_iff_forall_not_mem.mp hd1 k (by rw [inter_eq, mem_inter_iff]; exact h)
  have h2 : ¬ (k ∈ ma2 ∧ k ∈ mb2) := fun h =>
    eq_empty_iff_forall_not_mem.mp hd2 k (by rw [inter_eq, mem_inter_iff]; exact h)
  grind

private theorem rz_qqbarCtxPtrs_retire {ctx poly arb pool arena scr : BitVec 64} {cap : Nat}
    {st : PoolState} {ar : ArenaState} {dOld : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ MemDom dOld ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st (ar.retire dOld) scr cap ⋆ R) m := by
  obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ (MemDom dOld ⋆ R)) m)
  unfold FlintArenaAt at hu
  have hM := memDom_merge (by framecalc using hu : (MemDom ar.retired ⋆ MemDom dOld ⋆ _) m)
  exact qqbarCtxPtrs_pack h1 h2 h3 (by
    unfold FlintArenaAt; dsimp only [ArenaState.retire]; framecalc using hM)

private theorem rz_fmpqPolySlotCap_withDom_unpack {p : BitVec 64} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpqPolySlotCap p alloc) d ⋆ R) m) :
    ∃ (cPtr hd : BitVec 64) (n : Nat) (ws : List (BitVec 64)),
      n ≤ ws.length ∧ ws.length = alloc ∧ alloc < 2 ^ 58 ∧
      (∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k) ∧
      (cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
       cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdM, ⟨⟨cPtr, hd, n, ws, hnLe, hwsL, halt, hsep⟩, hdom⟩, hR⟩ := sep_iff.mp hm
  have h1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc)) ⋆ array64 cPtr ws) m1 := by framecalc using hsep
  obtain ⟨mH, mA, huHA, _, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, hd, BitVec.ofNat 64 n, BitVec.ofNat 64 alloc] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * alloc) mA := by
    simpa [hwsL] using array64_to_region (by omega) hA
  have hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * alloc) k := fun k => by
    rw [← hdom k, ← huHA, union_eq, mem_union_iff,
      region_to_memDom (by decide) hHreg k, region_to_memDom (by omega) hAreg k]
  have hflat : ((cell64 p cPtr ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 n) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 alloc) ⋆ array64 cPtr ws) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdM, hsep, hR⟩
  exact ⟨cPtr, hd, n, ws, hnLe, hwsL, halt, hdEq, by framecalc using hflat⟩

private theorem rz_fmpqPolyAt_withDom_pack_den1 {st : PoolState} {p cPtr : BitVec 64}
    {P : FmpzPoly} {hs : List (BitVec 64)} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hnorm : zPolyIsNormal P) (hhs : hs.length = P.length) (hlt : P.length < 2 ^ 58)
    (hden : BigIntListDenotes st hs P)
    (hdEq : ∀ k, d k ↔ inRange p 32 k ∨ inRange cPtr (8 * P.length) k)
    (hm : (cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cPtr hs ⋆ R) m) :
    (WithDom (FmpqPolyAt st p (qPolyOfZPoly P 1)) d ⋆ R) m := by
  have h0 : (((cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 P.length)) ⋆ array64 cPtr hs) ⋆ R) m := by
    framecalc using hm
  obtain ⟨m1, m2, hu, hdM, h1, hR⟩ := sep_iff.mp h0
  obtain ⟨mH, mA, huHA, hdHA, hH, hA⟩ := sep_iff.mp h1
  have hHreg : region p 32 mH := by
    have ha : array64 p [cPtr, 3#64, BitVec.ofNat 64 P.length, BitVec.ofNat 64 P.length] mH := by
      unfold array64; framecalc using hH
    simpa using array64_to_region (by simp) ha
  have hAreg : region cPtr (8 * P.length) mA := by
    simpa [hhs] using array64_to_region (by omega) hA
  have h1Den : BigInt.Denotes st 3#64 (1 : Int) :=
    Or.inl ⟨by unfold isInlineInt; omega, by unfold encodeInline; decide⟩
  have hSep1 : ((cell64 p cPtr ⋆ cell64 (p + 8#64) 3#64 ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 P.length) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 (hs.length + ([] : List (BitVec 64)).length))) ⋆
      array64 cPtr (hs ++ [])) m1 := by
    simp only [List.length_nil, Nat.add_zero, List.append_nil, hhs]
    exact sep_iff.mpr ⟨mH, mA, huHA, hdHA, hH, hA⟩
  have hAt : FmpqPolyAt st p (qPolyOfZPoly P 1) m1 :=
    ⟨P, 1, by decide, hnorm, fun _ => rfl, fun _ => Nat.gcd_one_right _, rfl,
      ⟨cPtr, 3#64, hs, [], by decide, hhs, by simp; omega, hden, h1Den, by framecalc using hSep1⟩⟩
  have hDom : MemDom d m1 := fun k => by
    rw [← huHA, union_eq, mem_union_iff, region_to_memDom (by decide) hHreg k,
      region_to_memDom (by omega) hAreg k, ← hdEq k]
  exact sep_iff.mpr ⟨m1, m2, hu, hdM, ⟨hAt, hDom⟩, hR⟩

private theorem rz_conserves_retire_bump {ar ar' : ArenaState} {al : Nat}
    {dOld dNew : BitVec 64 → Prop} (_har : ar.Wf) (har' : ar'.Wf)
    (hExt1 : (ar.bump al).Extends ar')
    (hCons1 : (ar.bump al).Conserves ar' dOld dNew) :
    ar.Conserves (ar'.retire (inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) al)) dOld dNew := by
  intro k
  have hC := hCons1 k
  have hsplit := inRange_add_iff (a := ar.bufPtr + BitVec.ofNat 64 ar.top) (k := k)
    (n1 := al) (n2 := ar'.top - (ar.top + al))
    (by have := har'.1; have := har'.2.1; have := hExt1.2.1; have := hExt1.2.2.1
        dsimp only [ArenaState.bump] at *; omega)
  have hsum : al + (ar'.top - (ar.top + al)) = ar'.top - ar.top := by
    have := hExt1.2.2.1; dsimp only [ArenaState.bump] at *; omega
  have hptr : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 al =
      (ar.bump al).bufPtr + BitVec.ofNat 64 (ar.bump al).top := by
    dsimp only [ArenaState.bump]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hsum, hptr] at hsplit
  simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump] at hC hsplit ⊢
  grind

public section

/-! ## 7. `qqbar_roots_fmpz_poly_real_cert_wp` -/

theorem qqbar_roots_fmpz_poly_real_cert_wp (Γ : Env)
    (hAllocQp : Γ.Has "qqbar_alloc_qp" qqbarAllocQpSpec)
    (hRealCert : Γ.Has "qqbar_roots_fmpq_poly_real_cert"
      (qqbarCertDomEq qqbarRootsFmpqPolyRealCertFullSpec)) :
    ∀ xs m Q X, qqbarRootsFmpzPolyRealCertSpec xs m Q X →
      Func.wp Γ qqbar_roots_fmpz_poly_real_cert.body xs m Q X := by
  rintro ⟨ctxPtr, rootsPtr, ivalsPtr, pPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocP, cap, dRoots, dP, R,
      hwf, har, hPlenLt, hdegCap, hcapLt, hm, hQ⟩
  dsimp only [Func.wp, qqbar_roots_fmpz_poly_real_cert, qqbar_roots_fmpz_poly_real_cert_body]
  have hPorig : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
      (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆
       OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
       OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ R)) m := by
    framecalc using hm
  obtain ⟨cP, hsP, tailP, hPnorm, hhsLen, halSum, halLt, hdenP, hPflat⟩ :=
    fmpzPolyAtCap_unpack (withDom_elim hPorig)
  have hPlenBv : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldPlen8 : loadVal m i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
    loadVal_cell64 (by framecalc using hPflat)
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldPlen8, ?_⟩
  fbranch hp0 hpNz
  · have hAny := rc_optHdrSlots_to_anySlots (by framecalc using hm :
      (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) m)
    exact (hQ qqbarErrCount st ar dRoots m hwf (PoolState.Extends.refl st) har
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).2 rfl
      (by framecalc using hAny)
  · refine ⟨BitVec.ofNat 64 P.length, hldPlen8, ?_⟩
    fbranch hp1 hpNe1
    · have hP1 : P.length = 1 := by
        have := congrArg BitVec.toNat hp1
        rw [hPlenBv, show (1 : BitVec 64).toNat = 1 from rfl] at this; exact this
      have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hQnorm : qPolyIsNormal (qPolyOfZPoly P 1) := qPolyOfZPoly_isNormal P 1
      have hQlen : (qPolyOfZPoly P 1).length = 1 := by
        rw [qPolyOfZPoly_length hPnorm (by decide), hP1]
      have hRt := rc_optHdrSlots_to_nilTail (st := st) (by framecalc using hm :
        (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) m)
      have hIv := rc_optIvSlots_to_nilTail (st := st) (by framecalc using hRt :
        (OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ _) m)
      exact (hQ 0#64 st ar dRoots m hwf (PoolState.Extends.refl st) har
        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar _)).1
        (by decide) [] [] hPne rfl rfl (Nat.zero_le _) (rc_const_realRootCert hQnorm hQlen)
        (by framecalc using hIv)
    · have hPge2 : 2 ≤ P.length := by
        apply Classical.byContradiction; intro h
        rcases (by omega : P.length = 0 ∨ P.length = 1) with h0 | h1
        · rw [h0] at hpNz; exact hpNz rfl
        · rw [h1] at hpNe1; exact hpNe1 rfl
      have hPne0 : P.length ≠ 0 := by omega
      obtain ⟨hcap58, hscrPos, hscrFit, huCtx⟩ := qqbarCtxPtrs_unpack (by framecalc using hm :
        (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
      have hldPoly : loadVal m i64 ctxPtr = some polyPtr :=
        loadVal_cell64 (by framecalc using huCtx)
      have hldAr : loadVal m i64 (polyPtr + 8#64) = some arenaPtr :=
        loadVal_cell64 (by framecalc using huCtx)
      refine ⟨polyPtr, hldPoly, arenaPtr, hldAr, BitVec.ofNat 64 P.length, hldPlen8, ?_⟩
      refine wp_call_spec hAllocQp ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, _, har, by omega, by framecalc using huCtx,
        fun qp ar1 m1 har1 hExtAr1 hqpRes => ?_⟩
      dsimp only; rw [hPlenBv] at hqpRes; simp only [hPne0, ↓reduceIte] at hqpRes
      fbranch hqp0 hqpNz
      · rcases hqpRes with ⟨_, hcons1, hm1⟩ | ⟨_, hne, _⟩
        · have hctx1 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm1 :
            (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
             cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
             cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
             BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m1)
          have hAny := rc_optHdrSlots_to_anySlots (by framecalc using hctx1 :
            (OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ _) m1)
          have hConsOpt : ar.Conserves ar1 (optDom rootsPtr dRoots) (optDom rootsPtr dRoots) := by
            intro k; have h0 := hcons1 k; grind
          exact (hQ qqbarErrCount st ar1 dRoots m1 hwf (PoolState.Extends.refl st) har1
            hExtAr1 hConsOpt).2 rfl (by framecalc using hAny)
        · exact absurd hqp0 hne
      · rcases hqpRes with ⟨h0, _⟩ | ⟨hqpEq, _, har1Eq, hm1⟩
        · exact absurd h0 hqpNz
        · let dQp : BitVec 64 → Prop := inRange qp (32 + 8 * P.length)
          have hctx1 := qqbarCtxPtrs_pack hcap58 hscrPos hscrFit (by framecalc using hm1 :
            (cell64 ctxPtr polyPtr ⋆ cell64 (ctxPtr + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
             cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
             cell64 (arbPtr + 8#64) scrPtr ⋆ cell64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap) ⋆
             BiPool.At poolPtr st ⋆ FlintArenaAt arenaPtr ar1 ⋆ region scrPtr scrCap ⋆ _) m1)
          obtain ⟨cQ, hdQ, nQ, wsQ, _, hwsQLen, _, hdQpEq, hQflat⟩ :=
            rz_fmpqPolySlotCap_withDom_unpack (by framecalc using hctx1 :
              (WithDom (FmpqPolySlotCap qp P.length) dQp ⋆ _) m1)
          obtain ⟨mP, mRest1, huP1, hdP1, hP1, hRest1⟩ := sep_iff.mp (by framecalc using hQflat :
            (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
              (cell64 qp cQ ⋆ cell64 (qp + 8#64) hdQ ⋆
               cell64 (qp + 16#64) (BitVec.ofNat 64 nQ) ⋆
               cell64 (qp + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQ wsQ ⋆
               QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
               OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
               OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ R)) m1)
          obtain ⟨cP1, hsP1, tailP1, _, hhs1, _, _, hdenP1, hPflat1⟩ :=
            fmpzPolyAtCap_unpack (show (FmpzPolyAtCap st pPtr P allocP ⋆ emp) mP by
              simpa [sep_emp] using hP1.1)
          have hldP1c : loadVal mP i64 pPtr = some cP1 :=
            loadVal_cell64 (by framecalc using hPflat1)
          have hldP1len : loadVal mP i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
            loadVal_cell64 (by framecalc using hPflat1)
          have hldP1el : ∀ (j : Nat) (hj : j < P.length),
              loadVal mP i64 (cP1 + BitVec.ofNat 64 (8 * j)) = some (hsP1[j]'(by omega)) := by
            intro j hj
            have h1 := loadVal_array64 (i := j) (by simp; omega)
              (by framecalc using hPflat1 : (array64 cP1 (hsP1 ++ tailP1) ⋆ _) mP)
            rwa [List.getElem_append_left (by omega)] at h1
          have hmInit : (cell64 qp cQ ⋆ cell64 (qp + 8#64) hdQ ⋆
              cell64 (qp + 16#64) (BitVec.ofNat 64 nQ) ⋆
              cell64 (qp + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQ wsQ ⋆
              QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
              OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆ OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
              Eq mP ⋆ R) m1 := by
            have h0 : (Eq mP ⋆
                (cell64 qp cQ ⋆ cell64 (qp + 8#64) hdQ ⋆
                 cell64 (qp + 16#64) (BitVec.ofNat 64 nQ) ⋆
                 cell64 (qp + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQ wsQ ⋆
                 QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
                 OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                 OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ R)) m1 :=
              sep_iff.mpr ⟨mP, mRest1, huP1, hdP1, rfl, hRest1⟩
            framecalc using h0
          -- Copy loop: `while (i < p->length) { qp->coeffs[i] = p->coeffs[i]; i++; }`
          fwhile_vars (μ := fun i => P.length - i.toNat)
            (inv := fun i mL =>
              ∃ wsC : List (BitVec 64),
                i.toNat ≤ P.length ∧ wsC.length = P.length ∧
                wsC.take i.toNat = hsP1.take i.toNat ∧
                (cell64 qp cQ ⋆ cell64 (qp + 8#64) hdQ ⋆
                 cell64 (qp + 16#64) (BitVec.ofNat 64 nQ) ⋆
                 cell64 (qp + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQ wsC ⋆
                 QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
                 OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                 OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ Eq mP ⋆ R) mL)
          · rintro ⟨wsC, hiLe, hwsCL, htkC, hmL⟩
            have hldLenL : loadVal mL i64 (pPtr + 8#64) = some (BitVec.ofNat 64 P.length) :=
              loadVal_frame (by framecalc using hmL : (Eq mP ⋆ _) mL) hldP1len
            wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLenL, ?_⟩
            fbranch hiLt hiGe
            · have hiLtNat : i.toNat < P.length := by rw [hPlenBv] at hiLt; exact hiLt
              have hi8 : i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
              have hldCQ : loadVal mL i64 qp = some cQ := loadVal_cell64 (by framecalc using hmL)
              have hldCP : loadVal mL i64 pPtr = some cP1 :=
                loadVal_frame (by framecalc using hmL : (Eq mP ⋆ _) mL) hldP1c
              have hldEl : loadVal mL i64 (cP1 + BitVec.ofNat 64 (8 * i.toNat)) =
                  some (hsP1[i.toNat]'(by omega)) :=
                loadVal_frame (by framecalc using hmL : (Eq mP ⋆ _) mL) (hldP1el i.toNat hiLtNat)
              obtain ⟨hsSt, hmSt⟩ := store_array64 (hsP1[i.toNat]'(by omega))
                (by omega : i.toNat < wsC.length) (by framecalc using hmL : (array64 cQ wsC ⋆ _) mL)
              rw [hi8]
              refine ⟨cQ, hldCQ, cP1, hldCP, hsP1[i.toNat]'(by omega), hldEl, hsSt, ?_⟩
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := q_bv64_add1_toNat (by omega)
              have htk' := q_list_take_set_eq htkC (by omega : i.toNat < hsP1.length) rfl (by omega)
              exact hBack (i + 1#64) _ (by rw [hi1]; omega)
                ⟨wsC.set i.toNat (hsP1[i.toNat]'(by omega)), by rw [hi1]; omega,
                 by simp [hwsCL], by rw [hi1]; exact htk', by framecalc using hmSt⟩
            · have hiEq : i.toNat = P.length := by rw [hPlenBv] at hiGe; omega
              rw [hiEq, List.take_of_length_le (by omega),
                List.take_of_length_le (by omega)] at htkC
              rw [htkC] at hmL
              obtain ⟨hsDen, hmDen⟩ := store_cell64 3#64
                (by framecalc using hmL : (cell64 (qp + 8#64) hdQ ⋆ _) mL)
              have hldLen2 : loadVal (storeMem mL i64 (qp + 8#64) 3#64) i64 (pPtr + 8#64) =
                  some (BitVec.ofNat 64 P.length) :=
                loadVal_frame (by framecalc using hmDen :
                  (Eq mP ⋆ _) (storeMem mL i64 (qp + 8#64) 3#64)) hldP1len
              obtain ⟨hsLen, hmLen⟩ := store_cell64 (BitVec.ofNat 64 P.length)
                (by framecalc using hmDen :
                  (cell64 (qp + 16#64) (BitVec.ofNat 64 nQ) ⋆ _)
                    (storeMem mL i64 (qp + 8#64) 3#64))
              refine ⟨hsDen, BitVec.ofNat 64 P.length, hldLen2, hsLen, ?_⟩
              generalize storeMem (storeMem mL i64 (qp + 8#64) 3#64) i64 (qp + 16#64)
                (BitVec.ofNat 64 P.length) = m2 at hmLen ⊢
              have hQpPack := rz_fmpqPolyAt_withDom_pack_den1 hPnorm hhs1 (by omega) hdenP1 hdQpEq
                (by framecalc using hmLen :
                  (cell64 qp cQ ⋆ cell64 (qp + 8#64) 3#64 ⋆
                   cell64 (qp + 16#64) (BitVec.ofNat 64 P.length) ⋆
                   cell64 (qp + 24#64) (BitVec.ofNat 64 P.length) ⋆ array64 cQ hsP1 ⋆ _) m2)
              have hm2P := sep_mono (P := Eq mP)
                (P' := WithDom (FmpzPolyAtCap st pPtr P allocP) dP)
                (fun _ h => h ▸ hP1) (by framecalc using hQpPack : (Eq mP ⋆ _) m2)
              have hm2Split : (WithDom (FmpqPolyAt st qp (qPolyOfZPoly P 1)) dQp ⋆
                  ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
                    OptQqbarHdrSlotsAt rootsPtr cap dRoots) ⋆
                   (OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
                    (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ R)))) m2 := by
                framecalc using hm2P
              rcases sep_iff.mp hm2Split with ⟨mQp0, mB0, huB0, hdB0, hmQp0, hmB0⟩
              rcases sep_iff.mp hmB0 with ⟨mCR0, mIR0, huIR0, hdIR0, hmCR0, hmIR0⟩
              rcases sep_iff.mp hmIR0 with ⟨mIv0, mR0, huR0, hdR0, hmIv0, hmR0⟩
              have hmCall : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1
                  scrPtr scrCap ⋆ OptQqbarHdrSlotsAt rootsPtr cap dRoots ⋆
                  OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
                  FmpqPolyAt st qp (qPolyOfZPoly P 1) ⋆ Eq mR0) m2 := by
                have h0 : (FmpqPolyAt st qp (qPolyOfZPoly P 1) ⋆
                    ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st ar1 scrPtr scrCap ⋆
                      OptQqbarHdrSlotsAt rootsPtr cap dRoots) ⋆
                     (OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ Eq mR0))) m2 :=
                  sep_iff.mpr ⟨mQp0, mB0, huB0, hdB0, hmQp0.1,
                    sep_iff.mpr ⟨mCR0, mIR0, huIR0, hdIR0, hmCR0,
                      sep_iff.mpr ⟨mIv0, mR0, huR0, hdR0, hmIv0, rfl⟩⟩⟩
                framecalc using h0
              have hQLen : (qPolyOfZPoly P 1).length = P.length :=
                qPolyOfZPoly_length hPnorm (by decide)
              refine wp_call_spec hRealCert ?_; dsimp only [vals, Arg.val]
              refine ⟨fun r m' => (∀ k, k ∈ m' ↔ k ∈ m2) → Q r m',
                ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar1,
                  qPolyOfZPoly P 1, cap, dRoots, Eq mR0, hwf, har1, by omega, by omega, hcapLt,
                  hmCall, fun cnt st' ar' dRoots' m' hwf' hExtS har' hExtA1 hCons1 =>
                    ⟨fun hne roots ivals _ hRLen hILen hCntLe hCert hm' hDomAll => ?_,
                     fun herr hm' hDomAll => ?_⟩⟩,
                fun r m' h0 hdom => by wp_unfold; exact h0 hdom⟩
              · have hm'Split : (FmpqPolyAt st' qp (qPolyOfZPoly P 1) ⋆
                    ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
                      OptQqbarIsoTailAt st' rootsPtr roots cap dRoots') ⋆
                     (OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆ Eq mR0))) m' := by
                  framecalc using hm'
                rcases sep_iff.mp hm'Split with ⟨mQp1, mB1, huB1, hdB1, _, hmB1⟩
                rcases sep_iff.mp hmB1 with ⟨mCR1, mIR1, huIR1, hdIR1, hmCR1, hmIR1⟩
                rcases sep_iff.mp hmIR1 with ⟨mIv1, mR1, huR1, hdR1, hmIv1, rfl⟩
                have hCRDom := rz_ctxRoots_dom_eq hwf hwf' hExtS har1 har' hExtA1 hCons1
                  (fun mR hmR k => by
                    unfold OptQqbarIsoTailAt at hmR; unfold optDom
                    by_cases hr : rootsPtr = 0#64
                    · simp only [hr, ↓reduceIte] at hmR ⊢; rw [emp_iff.mp hmR]; simp
                    · simp only [hr, ↓reduceIte] at hmR
                      exact ⟨fun hk => ⟨hr, (hmR.2 k).mp hk⟩, fun ⟨_, hd⟩ => (hmR.2 k).mpr hd⟩)
                  hmCR0 hmCR1
                have hIvDom := rz_optIv_tail_dom (by omega) hmIv0 hmIv1
                have hBDom : ∀ k, k ∈ mB1 ↔ k ∈ mB0 := fun k => by
                  rw [← huIR0, ← huIR1, ← huR0, ← huR1]
                  simp only [union_eq, mem_union_iff, hCRDom k, hIvDom k]
                have hQpDom : MemDom dQp mQp1 := fun k =>
                  (rz_sep_sub_dom_eq hDomAll hBDom huB0 hdB0 huB1 hdB1 k).trans (hmQp0.2 k)
                have hmR1' : (WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) mR0 :=
                  sep_mono (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtS h) hmR0
                have hmRet0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar'
                    scrPtr scrCap ⋆ MemDom dQp ⋆
                    (OptQqbarIsoTailAt st' rootsPtr roots cap dRoots' ⋆
                     OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
                     WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R)) m' := by
                  have h0 : (MemDom dQp ⋆
                      ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
                        OptQqbarIsoTailAt st' rootsPtr roots cap dRoots') ⋆
                       (OptQqbarIsoIntervalTailAt st' ivalsPtr ivals cap ⋆
                        (WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R)))) m' :=
                    sep_iff.mpr ⟨mQp1, mB1, huB1, hdB1, hQpDom,
                      sep_iff.mpr ⟨mCR1, mIR1, huIR1, hdIR1, hmCR1,
                        sep_iff.mpr ⟨mIv1, mR0, huR1, hdR1, hmIv1, hmR1'⟩⟩⟩
                  framecalc using h0
                have hmRet := rz_qqbarCtxPtrs_retire hmRet0
                have hConsAll : ar.Conserves (ar'.retire dQp) (optDom rootsPtr dRoots)
                    (optDom rootsPtr dRoots') := by
                  dsimp only [dQp]; rw [hqpEq]
                  exact rz_conserves_retire_bump har har' (har1Eq ▸ hExtA1) (har1Eq ▸ hCons1)
                have hPne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
                exact (hQ cnt st' (ar'.retire dQp) dRoots' m' hwf' hExtS
                  (ArenaState.Wf.retire har')
                  (ArenaState.Extends.trans (ArenaState.Extends.trans hExtAr1 hExtA1)
                    (ArenaState.Extends.retire _ _)) hConsAll).1
                  hne roots ivals hPne hRLen hILen hCntLe hCert (by framecalc using hmRet)
              · subst herr
                have hm'Split : (FmpqPolyAt st' qp (qPolyOfZPoly P 1) ⋆
                    ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
                      OptQqbarAnySlotsAt rootsPtr cap dRoots') ⋆
                     (OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆ Eq mR0))) m' := by
                  framecalc using hm'
                rcases sep_iff.mp hm'Split with ⟨mQp1, mB1, huB1, hdB1, _, hmB1⟩
                rcases sep_iff.mp hmB1 with ⟨mCR1, mIR1, huIR1, hdIR1, hmCR1, hmIR1⟩
                rcases sep_iff.mp hmIR1 with ⟨mIv1, mR1, huR1, hdR1, hmIv1, rfl⟩
                have hCRDom := rz_ctxRoots_dom_eq hwf hwf' hExtS har1 har' hExtA1 hCons1
                  (fun mR hmR k => by
                    unfold OptQqbarAnySlotsAt at hmR; unfold optDom
                    by_cases hr : rootsPtr = 0#64
                    · simp only [hr, ↓reduceIte] at hmR ⊢; rw [emp_iff.mp hmR]; simp
                    · simp only [hr, ↓reduceIte] at hmR
                      exact ⟨fun hk => ⟨hr, (hmR.2 k).mp hk⟩, fun ⟨_, hd⟩ => (hmR.2 k).mpr hd⟩)
                  hmCR0 hmCR1
                have hIvDom := rz_optIv_slots_dom hmIv0 hmIv1
                have hBDom : ∀ k, k ∈ mB1 ↔ k ∈ mB0 := fun k => by
                  rw [← huIR0, ← huIR1, ← huR0, ← huR1]
                  simp only [union_eq, mem_union_iff, hCRDom k, hIvDom k]
                have hQpDom : MemDom dQp mQp1 := fun k =>
                  (rz_sep_sub_dom_eq hDomAll hBDom huB0 hdB0 huB1 hdB1 k).trans (hmQp0.2 k)
                have hmR1' : (WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R) mR0 :=
                  sep_mono (fun _ h => q_fmpzPolyAtCap_withDom_mono hExtS h) hmR0
                have hmRet0 : (QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar'
                    scrPtr scrCap ⋆ MemDom dQp ⋆
                    (OptQqbarAnySlotsAt rootsPtr cap dRoots' ⋆
                     OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
                     WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R)) m' := by
                  have h0 : (MemDom dQp ⋆
                      ((QqbarCtxPtrs ctxPtr polyPtr arbPtr poolPtr arenaPtr st' ar' scrPtr scrCap ⋆
                        OptQqbarAnySlotsAt rootsPtr cap dRoots') ⋆
                       (OptQqbarIsoIntervalSlotsAt ivalsPtr cap ⋆
                        (WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ R)))) m' :=
                    sep_iff.mpr ⟨mQp1, mB1, huB1, hdB1, hQpDom,
                      sep_iff.mpr ⟨mCR1, mIR1, huIR1, hdIR1, hmCR1,
                        sep_iff.mpr ⟨mIv1, mR0, huR1, hdR1, hmIv1, hmR1'⟩⟩⟩
                  framecalc using h0
                have hmRet := rz_qqbarCtxPtrs_retire hmRet0
                have hConsAll : ar.Conserves (ar'.retire dQp) (optDom rootsPtr dRoots)
                    (optDom rootsPtr dRoots') := by
                  dsimp only [dQp]; rw [hqpEq]
                  exact rz_conserves_retire_bump har har' (har1Eq ▸ hExtA1) (har1Eq ▸ hCons1)
                exact (hQ qqbarErrCount st' (ar'.retire dQp) dRoots' m' hwf' hExtS
                  (ArenaState.Wf.retire har')
                  (ArenaState.Extends.trans (ArenaState.Extends.trans hExtAr1 hExtA1)
                    (ArenaState.Extends.retire _ _)) hConsAll).2
                  rfl (by framecalc using hmRet)
          · exact hJ 0#64 m1 ⟨wsQ, Nat.zero_le _, hwsQLen, rfl, hmInit⟩

end

end LeanQbe.T.Examples.Flint.Proofs
