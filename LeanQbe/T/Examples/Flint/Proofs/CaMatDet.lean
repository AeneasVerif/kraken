/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaMat
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proof for `ca_mat_det` (`Flint/Proofs/CaMatDet.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `ca_mat_det` (Fn 105) of `Flint/Src/CaMat.lean`.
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
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem qMatDet_zero (es : List CaElemRef) : qMatDet (caMatAsFmpq 0 0 es) = 1 := rfl

private theorem qMatDet_one_rat (q : Rat) : qMatDet (caMatAsFmpq 1 1 [.rat q]) = q := by
  simp only [qMatDet, caMatAsFmpq, qMatDetFn, polyRatSum, FmpqMat.get, List.map_cons, List.map_nil]
  simp [List.getD, Rat.zero_add]

private theorem caMatDet_set_elem_pack {st0 st1 : PoolState} {p : BitVec 64}
    {mEs : List CaElemRef} {idx : Nat} {e' : CaElemRef} {F : Mem 64 → Prop} {m1 : Mem 64}
    (hExt : st0.Extends st1) (hidx : idx < mEs.length)
    (hm1 : (CaFullArrayAt st0 p (mEs.take idx) ⋆
      CaFullAt st1 (p + BitVec.ofNat 64 (144 * idx)) e' ⋆
      CaFullArrayAt st0 (p + BitVec.ofNat 64 (144 * (idx + 1))) (mEs.drop (idx + 1)) ⋆ F) m1) :
    (CaFullArrayAt st1 p (mEs.set idx e') ⋆ F) m1 := by
  have h1 := sep_mono (P' := CaFullArrayAt st1 p (mEs.take idx))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm1 : (CaFullArrayAt st0 p (mEs.take idx) ⋆ _) m1)
  have h2 := sep_mono (P' := CaFullArrayAt st1 (p + BitVec.ofNat 64 (144 * (idx + 1)))
      (mEs.drop (idx + 1)))
    (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using h1 :
      (CaFullArrayAt st0 (p + BitVec.ofNat 64 (144 * (idx + 1))) (mEs.drop (idx + 1)) ⋆ _) m1)
  obtain ⟨mA, mO, hu, hd, hA, hO⟩ := sep_iff.mp
    (by framecalc using h2 :
      ((CaFullArrayAt st1 p (mEs.take idx) ⋆ CaFullAt st1 (p + BitVec.ofNat 64 (144 * idx)) e' ⋆
        CaFullArrayAt st1 (p + BitVec.ofNat 64 (144 * (idx + 1))) (mEs.drop (idx + 1))) ⋆ F) m1)
  exact sep_iff.mpr ⟨mA, mO, hu, hd, caFullArrayAt_set hidx e' hA, hO⟩

private theorem caMatDet_set_elem_wf {cs0 cs1 : CaCtxState} (hExt : cs0.Extends cs1)
    {mEs : List CaElemRef} {idx : Nat} {e' : CaElemRef}
    (hwf : ∀ e ∈ mEs, CaElemWf cs0 e) (hwfE : CaElemWf cs1 e') :
    ∀ e ∈ mEs.set idx e', CaElemWf cs1 e := fun e he => by
  rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
  by_cases hkeq : k = idx
  · subst hkeq; rw [List.getElem_set_self]; exact hwfE
  · rw [List.getElem_set_ne (by omega)]
    exact caElemWf_mono_ctx hExt (hwf _ (List.getElem_mem (by simp at hk; omega)))

private theorem caMatDet_binPre_self_full {L : CaCtxLayout} {ctx p q : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 e2 : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullAt st q e2 ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p q e1 e2 (CaFullAt st q e2 ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatDet_binPre_self_arr {L : CaCtxLayout} {ctx p mBuf : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e1 : CaElemRef}
    {mEs : List CaElemRef} {idx : Nat} {F : Mem 64 → Prop} {m : Mem 64} (hidx : idx < mEs.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e1 ⋆ CaFullArrayAt st mBuf mEs ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaBinPre L st cs p p (mBuf + BitVec.ofNat 64 (144 * idx))
      e1 (mEs[idx]'hidx) (CaFullArrayAt st mBuf mEs ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e1 ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullAt_caReads_to_binPre_self (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullArrayAt_getElem_reads hidx (R := F) (by framecalc using hR))⟩

private theorem caMatDet_unaryPre_self {L : CaCtxLayout} {ctx p : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullAt st p e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs p p e F) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullAt st p e ⋆ F)) m)
  obtain ⟨m1, m2, hu1, hd1, h1, h2⟩ := sep_iff.mp hB
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx, by
    unfold CaUnaryPre; simp only [↓reduceIte]
    exact sep_iff.mpr ⟨m1, m2, hu1, hd1, h1, ⟨fun h => absurd rfl h, by framecalc using h2⟩⟩⟩

private theorem caMatDet_unaryPre_dst {L : CaCtxLayout} {ctx dst src : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {e : CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaFullAt st src e ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst src e (CaFullAt st src e ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caFullAt_to_caReads (R := F) (by framecalc using hR))⟩

private theorem caMatDet_unaryPre_mat {L : CaCtxLayout} {ctx dst matPtr ePtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {n i : Nat} {es : List CaElemRef}
    {F : Mem 64 → Prop} {m : Mem 64} (hi : i < es.length)
    (hm : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot dst ⋆ CaMatRaw st matPtr ePtr n n es ⋆ F) m) :
    (CaCtxFullAt L ctx st ar cs ⋆ CaUnaryPre L st cs dst (ePtr + BitVec.ofNat 64 (144 * i))
      (es[i]'hi) (CaMatRaw st matPtr ePtr n n es ⋆ F)) m := by
  obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ (CaFullSlot dst ⋆ _)) m)
  exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
    caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) (by framecalc using hB)
      (fun _ hR => caMatRaw_getElem_reads st matPtr ePtr n n es hi (R := F)
        (by framecalc using hR))⟩

private theorem caMatDet_alloc4_slots {acc fac prod sw : BitVec 64}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region acc 144 ⋆ region fac 144 ⋆ region prod 144 ⋆ region sw 144 ⋆ F) m) :
    (CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm : (region acc 144 ⋆ _) m)
  have h2 := sep_mono (P' := CaFullSlot fac) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h1 : (region fac 144 ⋆ _) m)
  have h3 := sep_mono (P' := CaFullSlot prod) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h2 : (region prod 144 ⋆ _) m)
  have h4 := sep_mono (P' := CaFullSlot sw) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using h3 : (region sw 144 ⋆ _) m)
  framecalc using h4

private theorem caMatDet_mono_arr_mat {st0 st1 : PoolState} {mBuf matPtr ePtr : BitVec 64}
    {n : Nat} {mEs es : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64} (hExt : st0.Extends st1)
    (hm : (CaFullArrayAt st0 mBuf mEs ⋆ CaMatRaw st0 matPtr ePtr n n es ⋆ F) m) :
    (CaFullArrayAt st1 mBuf mEs ⋆ CaMatRaw st1 matPtr ePtr n n es ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt st1 mBuf mEs) (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt st0 mBuf mEs ⋆ _) m)
  have h2 := sep_mono (P' := CaMatRaw st1 matPtr ePtr n n es) (fun _ h => CaMatRaw.mono hExt h)
    (by framecalc using h1 : (CaMatRaw st0 matPtr ePtr n n es ⋆ _) m)
  framecalc using h2

private theorem caMatDet_fast_rat_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec)
    (hQDet : Γ.Has "fmpq_mat_det" fmpqMatDetCtxSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr : BitVec 64}
    {st : PoolState} {ar : ArenaState} {cs : CaCtxState} {n : Nat} {es : List CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hst : st.Wf) (har : ar.Wf) (hnGe2 : 2 ≤ n) (hlen : es.length = n * n)
    (hAllRat : caListAllRat es = true)
    (hMatM : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R)) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState)
      (xr : CaElemRef) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) → CaStep st st' ar ar' cs cs' →
      (rc = 1#64 → CaElemWf cs' xr →
        (caListAllRat es = true →
          caDen cs'.toRef xr = some (CReal.ofRat (qMatDet (caMatAsFmpq n n es)), 0)) →
        (n = 0 → caDen cs'.toRef xr = some (1, 0)) →
        (n = 1 → ∀ z, caDen cs.toRef (es.getD 0 (.rat 0)) = some z → caDen cs'.toRef xr = some z) →
        (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullAt st' detPtr xr ⋆
          CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaCtxFullAt L ctx st' ar' cs' ⋆ CaFullSlot detPtr ⋆
        CaMatFullAt st' matPtr n n es ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 24, ()) fun pQm =>
       .call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 16, ()) fun pDq =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pQm.1, Arg.imm 0, ()) } fun bQm =>
       .jnz (Arg.var bQm.1) (.ret (Arg.imm 0, ()))
         (.let_
            { code := .cmp .eq i64 .bool rfl, args := (Arg.var pDq.1, Arg.imm 0, ()) } fun bDq =>
          .jnz (Arg.var bDq.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_mat_to_fmpq_mat"
               (Arg.var ctx, Arg.var pQm.1, Arg.var matPtr, ()) fun pToQ =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var pToQ.1, Arg.imm 0, ()) }
               fun bToQ =>
             .jnz (Arg.var bToQ.1) (.ret (Arg.imm 0, ()))
               (.load i64 (Arg.var ctx) fun ldPoly =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_mat_det"
                  (Arg.var ldPoly, Arg.var pDq.1, Arg.var pQm.1, ()) fun pDet =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var pDet.1, Arg.imm 0, ()) }
                  fun bDet =>
                .jnz (Arg.var bDet.1) (.ret (Arg.imm 0, ()))
                  (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_fmpq"
                     (Arg.var ctx, Arg.var detPtr, Arg.var pDq.1, ()) fun pRes =>
                   .ret (Arg.var pRes.1, ())))))) m := by
  refine wp_ca_arena_alloc_opt (al := 24) hAlloc har rfl 24#64 rfl (by decide)
    (by framecalc using hMatM) (fun qm ar1 m1 har1 hExt1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 16) hAlloc har1 rfl 16#64 rfl (by decide)
    (by framecalc using hm1) (fun dq ar2 m2 har2 hExt2 hm2 => ?_)
  have hExt02 := ArenaState.Extends.trans hExt1 hExt2
  have hFailQ : Q (0#64, ()) m2 := by
    obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m2)
      (P := (if qm = 0#64 then emp else region qm 24) ⋆
            (if dq = 0#64 then emp else region dq 16)) har2 (by framecalc using hm2)
    exact (hQ 0#64 st arF cs (.rat 0) m2 (Or.inl rfl)
      (CaStep.of_arena hst harF (ArenaState.Extends.trans hExt02 hExtF))).2 rfl
        (by framecalc using hmF)
  fbranch hqm0 hqmNz; · exact hFailQ
  fbranch hdq0 hdqNz; · exact hFailQ
  simp only [show qm ≠ 0#64 from hqmNz, show dq ≠ 0#64 from hdqNz, ↓reduceIte] at hm2
  refine wp_call_spec hToQ ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar2, cs, n, n, es, region dq 16 ⋆ CaFullSlot detPtr ⋆ R,
    hst, har2, hAllRat, by framecalc using hm2, fun rcQ ar3 m3 hrcQ har3 hExt3 => ?_⟩
  dsimp only; refine ⟨fun h1Q hm3 => ?_, fun h0Q hm3 => ?_⟩
  · subst h1Q; fbranch hbad _hok; · exact absurd hbad (by decide)
    wp_unfold
    refine ⟨L.polyPtr, caCtxFullAt_load_poly (m := m3) (by framecalc using hm3), ?_⟩
    have hDqSl := sep_mono (P' := BigRat.Slot dq) (fun _ h => region16_to_bigRatSlot h)
      (by framecalc using hm3 : (region dq 16 ⋆ _) m3)
    obtain ⟨Fp, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_poly
      (by framecalc using hDqSl : (CaCtxFullAt L ctx st ar3 cs ⋆ _) m3)
    refine wp_call_spec hQDet ?_; dsimp only [vals, Arg.val]
    refine ⟨L.poolPtr, L.arenaPtr, st, ar3, caMatAsFmpq n n es, _, hst, har3,
      by simp [FmpqMat.Wf, caMatAsFmpq, hlen], rfl, by framecalc using hSpP,
      fun rcD stD arD dVal m4 hrcD hPSD => ?_⟩
    dsimp only
    have hPack4 : ∀ (PD : Mem 64 → Prop),
        (CaPolyCtxPtrs L.polyPtr L.poolPtr L.arenaPtr stD arD ⋆ PD ⋆
         FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆ Fp st ⋆
         (CaMatFullAt st matPtr n n es ⋆ CaFullSlot detPtr ⋆ R)) m4 →
        (CaCtxFullAt L ctx stD arD cs ⋆ PD ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆
         CaMatFullAt stD matPtr n n es ⋆ CaFullSlot detPtr ⋆ R) m4 := fun PD h => by
      have h1 := sep_mono (P' := Fp stD) (fun _ hx => hMonoP st stD _ hPSD.2.1 hx)
        (by framecalc using h : (Fp st ⋆ _) m4)
      have h2 := hReP stD arD _ m4 (by framecalc using h1)
      have h3 := sep_mono (P' := CaMatFullAt stD matPtr n n es)
        (fun _ hx => CaMatFullAt.mono hPSD.2.1 hx)
        (by framecalc using h2 : (CaMatFullAt st matPtr n n es ⋆ _) m4)
      framecalc using h3
    refine ⟨fun h1D hdEq hm4 => ?_, fun h0D hm4 => ?_⟩
    · subst h1D; fbranch hbadD _hokD; · exact absurd hbadD (by decide)
      have hm4' := hPack4 _ (by framecalc using hm4)
      refine wp_call_spec hSetQ ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stD, arD, cs, dVal,
        BigRat.AtRat stD dq dVal ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆
        CaMatFullAt stD matPtr n n es ⋆ R, hPSD.1, hPSD.2.2.1, ?_,
        fun ar5 m5 har5 hExt5 hm5 => ?_⟩
      · obtain ⟨mCtx, mR, hu, hd, hCtx, hR⟩ := sep_iff.mp
          (by framecalc using hm4' : ((CaCtxFullAt L ctx stD arD cs ⋆ CaFullSlot detPtr) ⋆
            (BigRat.AtRat stD dq dVal ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es) ⋆
             CaMatFullAt stD matPtr n n es ⋆ R)) m4)
        have hRd : BigRatReads stD mR dq dVal := by
          obtain ⟨mB, _, rfl, hdB, hB, _⟩ :=
            sep_iff.mp (by framecalc using hR : (BigRat.AtRat stD dq dVal ⋆ _) mR)
          exact ⟨mB, memSub_union_left hdB, hB⟩
        exact sep_iff.mpr ⟨mCtx, mR, hu, hd, hCtx, ⟨hRd, hR⟩⟩
      · dsimp only; wp_unfold
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m5)
          (P := BigRat.AtRat stD dq dVal ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es))
          har5 (by framecalc using hm5)
        have hStep05 : CaStep st stD ar arF cs cs :=
          CaStep.of_poly ⟨hPSD.1, hPSD.2.1, harF,
            ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExt3
              (ArenaState.Extends.trans hPSD.2.2.2 (ArenaState.Extends.trans hExt5 hExtF)))⟩
        exact (hQ 1#64 stD arF cs (.rat dVal) m5 (Or.inr rfl) hStep05).1 rfl trivial
          (fun _ => by rw [hdEq]; rfl) (fun h => by omega) (fun h => by omega)
          (by framecalc using hmF)
    · subst h0D; fbranch _hokD hbadD
      · wp_unfold
        have hm4' := hPack4 _ (by framecalc using hm4)
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m4)
          (P := BigRat.Slot dq ⋆ FmpqMatAt stD qm (caMatAsFmpq n n es))
          hPSD.2.2.1 (by framecalc using hm4')
        exact (hQ 0#64 stD arF cs (.rat 0) m4 (Or.inl rfl)
          (CaStep.of_poly ⟨hPSD.1, hPSD.2.1, harF,
            ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExt3
              (ArenaState.Extends.trans hPSD.2.2.2 hExtF))⟩)).2 rfl (by framecalc using hmF)
      · exact absurd rfl hbadD
  · subst h0Q; fbranch _hok hbad
    · wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m3)
        (P := region qm 24 ⋆ region dq 16) har3 (by framecalc using hm3)
      exact (hQ 0#64 st arF cs (.rat 0) m3 (Or.inl rfl)
        (CaStep.of_arena hst harF
          (ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans hExt3 hExtF)))).2 rfl
        (by framecalc using hmF)
    · exact absurd rfl hbad

/-- Helper 1: Gaussian row elimination `row = col + 1 .. n` after updating `acc`. -/
private theorem caMatDet_elim_rows (Γ : Env)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw ns' : BitVec 64}
    {st stM : PoolState} {ar arM : ArenaState} {cs csM : CaCtxState}
    {n col : Nat} {es mEsSw : List CaElemRef} {accM : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jcol : Cont [i64, i64]} {mM : Mem 64}
    (hn : n < 2 ^ 16) (hcolLtN : col < n) (hmSwLen : mEsSw.length = n * n)
    (hLN : cs.LogNonzero) (hStep0M : CaStep st stM ar arM cs csM)
    (hwfSwM : ∀ e ∈ mEsSw, CaElemWf csM e) (hwfAccM : CaElemWf csM accM)
    (hPLm : csM.precLim.toNat < 2 ^ 63)
    (hmM' : (CaCtxFullAt L ctx stM arM csM ⋆ CaFullArrayAt stM mBuf mEsSw ⋆
      CaFullAt stM acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stM matPtr ePtr n n es ⋆ R) mM)
    (hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hNextCol : ∀ (stR : PoolState) (arR : ArenaState) (csR : CaCtxState) (mEsR : List CaElemRef)
      (mlR : Mem 64), mEsR.length = n * n → CaStep st stR ar arR cs csR →
      (∀ e ∈ mEsR, CaElemWf csR e) → CaElemWf csR accM → csR.precLim.toNat < 2 ^ 63 →
      (CaCtxFullAt L ctx stR arR csR ⋆ CaFullArrayAt stR mBuf mEsR ⋆
       CaFullAt stR acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆ R) mlR →
      Jcol (ns', BitVec.ofNat 64 (col + 1), ()) mlR) :
    wp Γ Q X
      (.let_ { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) } fun p36 =>
      .group (sig := [[i64]]) (fun Js3 => Blocks.cons (fun p37 =>
        .let_
          { code := .cmp .ult i64 .bool rfl, args :=
            (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p38 =>
        .jnz (Arg.var p38.1)
          (.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
            .let_ { code := .add i64, args := (Arg.var p37.1, Arg.imm 1, ()) } fun p =>
            .jump Js3.1 (Arg.var p.1, ())) Blocks.nil) fun Js =>
           .let_
             { code := .mul i64, args := (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) }
               fun p39 =>
           .let_
             { code := .add i64, args := (Arg.var p39.1, Arg.var (BitVec.ofNat 64 col), ()) }
               fun p40 =>
           .let_ { code := .mul i64, args := (Arg.var p40.1, Arg.imm 144, ()) } fun p41 =>
           .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p41.1, ()) } fun p42 =>
           .call (as := [i64, i64]) (bs := [i64]) "ca_check_is_zero"
             (Arg.var ctx, Arg.var p42.1, ()) fun p43 =>
           .let_
             { code := .cmp .eq i64 .bool rfl, args := (Arg.var p43.1, Arg.imm 1, ()) } fun p44 =>
           .jnz (Arg.var p44.1)
             (.let_
               { code := .mul i64, args := (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) }
                 fun p45 =>
              .let_
                { code := .add i64, args := (Arg.var p45.1, Arg.var (BitVec.ofNat 64 col), ()) }
                  fun p46 =>
              .let_ { code := .mul i64, args := (Arg.var p46.1, Arg.imm 144, ()) } fun p47 =>
              .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p47.1, ()) } fun p48 =>
              .let_
                { code := .mul i64, args :=
                  (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) } fun p49 =>
              .let_
                { code := .add i64, args := (Arg.var p49.1, Arg.var (BitVec.ofNat 64 col), ()) }
                  fun p50 =>
              .let_ { code := .mul i64, args := (Arg.var p50.1, Arg.imm 144, ()) } fun p51 =>
              .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p51.1, ()) } fun p52 =>
              .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_div"
                (Arg.var ctx, Arg.var fac, Arg.var p48.1, Arg.var p52.1, ()) fun p53 =>
              .let_
                { code := .cmp .eq i64 .bool rfl, args := (Arg.var p53.1, Arg.imm 0, ()) }
                  fun p54 =>
              .jnz (Arg.var p54.1) (.ret (Arg.imm 0, ()))
                (.let_
                  { code := .mul i64, args := (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) }
                    fun p55 =>
                 .let_
                   { code := .add i64, args := (Arg.var p55.1, Arg.var (BitVec.ofNat 64 col), ()) }
                     fun p56 =>
                 .let_ { code := .mul i64, args := (Arg.var p56.1, Arg.imm 144, ()) } fun p57 =>
                 .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p57.1, ()) } fun p58 =>
                 .call (as := [i64, i64]) (bs := []) "ca_zero"
                   (Arg.var ctx, Arg.var p58.1, ()) fun _ =>
                 .let_
                   { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) }
                     fun p60 =>
                 .group (sig := [[i64]]) (fun Js4 => Blocks.cons (fun p61 =>
                   .let_
                     { code := .cmp .ult i64 .bool rfl, args :=
                       (Arg.var p61.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p62 =>
                   .jnz (Arg.var p62.1)
                     (.let_
                       { code := .mul i64, args :=
                         (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) }
                           fun p63 =>
                      .let_
                        { code := .add i64, args := (Arg.var p63.1, Arg.var p61.1, ()) } fun p64 =>
                      .let_
                        { code := .mul i64, args := (Arg.var p64.1, Arg.imm 144, ()) } fun p65 =>
                      .let_
                        { code := .add i64, args := (Arg.var mBuf, Arg.var p65.1, ()) } fun p66 =>
                      .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_mul"
                        (Arg.var ctx, Arg.var prod, Arg.var fac, Arg.var p66.1, ()) fun p67 =>
                      .let_
                        { code := .cmp .eq i64 .bool rfl, args := (Arg.var p67.1, Arg.imm 0, ()) }
                          fun p68 =>
                      .jnz (Arg.var p68.1) (.ret (Arg.imm 0, ()))
                        (.let_
                          { code := .mul i64, args :=
                            (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p69 =>
                         .let_
                           { code := .add i64, args := (Arg.var p69.1, Arg.var p61.1, ()) }
                             fun p70 =>
                         .let_
                           { code := .mul i64, args := (Arg.var p70.1, Arg.imm 144, ()) } fun p71 =>
                         .let_
                           { code := .add i64, args := (Arg.var mBuf, Arg.var p71.1, ()) }
                             fun p72 =>
                         .let_
                           { code := .mul i64, args :=
                             (Arg.var p37.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p73 =>
                         .let_
                           { code := .add i64, args := (Arg.var p73.1, Arg.var p61.1, ()) }
                             fun p74 =>
                         .let_
                           { code := .mul i64, args := (Arg.var p74.1, Arg.imm 144, ()) } fun p75 =>
                         .let_
                           { code := .add i64, args := (Arg.var mBuf, Arg.var p75.1, ()) }
                             fun p76 =>
                         .call (as := [i64, i64, i64, i64]) (bs := [i64]) "ca_sub"
                           (Arg.var ctx, Arg.var p72.1, Arg.var p76.1, Arg.var prod, ()) fun p =>
                         .let_
                           { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                             fun p =>
                         .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                           (.let_
                             { code := .add i64, args := (Arg.var p61.1, Arg.imm 1, ()) } fun p =>
                            .jump Js4.1 (Arg.var p.1, ()))))
                     (.jump Js.1 ())) Blocks.nil) fun Js4 => .jump Js4.1 (Arg.var p60.1, ())))
             (.jump Js.1 ()))
          (.let_
            { code := .add i64, args := (Arg.var (BitVec.ofNat 64 col), Arg.imm 1, ()) } fun p =>
           .jump Jcol (Arg.var ns', Arg.var p.1, ()))) Blocks.nil)
        fun Js3 => .jump Js3.1 (Arg.var p36.1, ())) mM := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hccLt : col * n + col < n * n := by
    calc col * n + col < col * n + n := by omega
      _ = (col + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
  let InvRow : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
    fun ⟨row, stR, arR, csR, mEsR⟩ =>
      col < row ∧ row ≤ n ∧ mEsR.length = n * n ∧ CaStep st stR ar arR cs csR ∧
      csM.Extends csR ∧ (∀ e ∈ mEsR, CaElemWf csR e) ∧ csR.precLim.toNat < 2 ^ 63
  let MemRow : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
    fun ⟨_, stR, arR, csR, mEsR⟩ =>
      CaCtxFullAt L ctx stR arR csR ⋆ CaFullArrayAt stR mBuf mEsR ⋆
      CaFullAt stR acc accM ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆ R
  wp_unfold
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1)
    InvRow MemRow emp
    (fun Jrow hJrow => by
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      exact hJrow (col + 1, stM, arM, csM, mEsSw) mM
        ⟨Nat.lt_succ_self _, by omega, hmSwLen, hStep0M, CaCtxState.Extends.refl csM, hwfSwM, hPLm⟩
        (by dsimp only [MemRow]; framecalc using hmM'))
    (fun Jrow ⟨row, stR, arR, csR, mEsR⟩ mlR
      ⟨hcolLtR, hrowLe, hmRLen, hStepR, hcsMR, hwfMR, hPLr⟩ hmlR ihRow => ?_)
  have hrowNat : (BitVec.ofNat 64 row).toNat = row := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hrowLt hrowGe
  · have hrowLtN : row < n := by rw [hrowNat, hnNat] at hrowLt; exact hrowLt
    have hrcIdx : row * n + col < n * n := by
      calc row * n + col < row * n + n := by omega
        _ = (row + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
    refine wp_join0 (fun m1 => ∃ st1 ar1 cs1 mEs1,
        InvRow (row + 1, st1, ar1, cs1, mEs1) ∧ (MemRow (row + 1, st1, ar1, cs1, mEs1) ⋆ emp) m1)
      (fun _ m1 ⟨st1, ar1, cs1, mEs1, hInv1, hMem1⟩ => by
        simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        exact ihRow (row + 1, st1, ar1, cs1, mEs1) m1 (by omega) hInv1 hMem1)
      (fun JskipR hJskipR => ?_)
    wp_unfold
    rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
      show BitVec.ofNat 64 (row * n + col) * 144 =
        BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _]
    dsimp only [MemRow] at hmlR
    have hRdPre : (CaCtxFullAt L ctx stR arR csR ⋆
        CaReadPre L stR csR (mBuf + BitVec.ofNat 64 (144 * (row * n + col)))
          (mEsR[row * n + col]'(by omega))
          (CaFullArrayAt stR mBuf mEsR ⋆ CaFullAt stR acc accM ⋆ CaFullSlot fac ⋆
           CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stR matPtr ePtr n n es ⋆
             R)) mlR := by
      obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
        (by framecalc using hmlR : (CaCtxFullAt L ctx stR arR csR ⋆ _) mlR)
      exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
        ⟨Or.inl (caFullArrayAt_getElem_reads (by omega) (by framecalc using hO)), by
            framecalc using hO⟩⟩
    refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, stR, arR, csR, mEsR[row * n + col]'(by omega), _, hStepR.1, hStepR.2.2.1,
      hwfMR _ (List.getElem_mem (l := mEsR) (n := row * n + col) (by omega)),
      hStepR.2.2.2.2.2.2 hLN, hPLr, hRdPre, fun rcZ stZ arZ csZ mZ hrcZ hStepZ _ _ hmZ => ?_⟩
    dsimp only
    have hStep0Z := CaStep.trans hStepR hStepZ
    have hPLz : csZ.precLim.toNat < 2 ^ 63 := by
      rw [CaCtxState.Extends.precLim_eq hStepZ.2.2.2.2.1]; exact hPLr
    have hwfMZ : ∀ e ∈ mEsR, CaElemWf csZ e := fun e he =>
      caElemWf_mono_ctx hStepZ.2.2.2.2.1 (hwfMR e he)
    have hmZ' : (MemRow (row + 1, stZ, arZ, csZ, mEsR) ⋆ emp) mZ := by
      have h1 :=
        sep_mono (P' := CaFullArrayAt stZ mBuf mEsR) (fun _ h => CaFullArrayAt.mono hStepZ.2.1 h)
        (by framecalc using hmZ : (CaFullArrayAt stR mBuf mEsR ⋆ _) mZ)
      have h2 := sep_mono (P' := CaFullAt stZ acc accM) (fun _ h => CaFullAt.mono hStepZ.2.1 h)
        (by framecalc using h1 : (CaFullAt stR acc accM ⋆ _) mZ)
      have h3 :=
        sep_mono (P' := CaMatRaw stZ matPtr ePtr n n es) (fun _ h => CaMatRaw.mono hStepZ.2.1 h)
        (by framecalc using h2 : (CaMatRaw stR matPtr ePtr n n es ⋆ _) mZ)
      dsimp only [MemRow]; framecalc using h3
    fbranch hNz hZ
    · wp_unfold
      rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
        caTail_bv64_mul_add_nat (by omega) hn (by omega),
        show BitVec.ofNat 64 (row * n + col) * 144 =
          BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _,
        show BitVec.ofNat 64 (col * n + col) * 144 =
          BitVec.ofNat 64 (144 * (col * n + col)) from bv64_mul_144_eq _]
      dsimp only [MemRow] at hmZ'
      have hDivPre : (CaCtxFullAt L ctx stZ arZ csZ ⋆
          CaBinPre L stZ csZ fac (mBuf + BitVec.ofNat 64 (144 * (row * n + col)))
            (mBuf + BitVec.ofNat 64 (144 * (col * n + col)))
            (mEsR[row * n + col]'(by omega)) (mEsR[col * n + col]'(by omega))
            (CaFullArrayAt stZ mBuf mEsR ⋆ CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆
             CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stZ matPtr ePtr n n es ⋆ R)) mZ := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (by framecalc using hmZ' : (CaCtxFullAt L ctx stZ arZ csZ ⋆ (CaFullSlot fac ⋆ _)) mZ)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_binPre_disj (L := L) (st := stZ) (cs := csZ) (by framecalc using hB)
            (fun mR hR => caFullArrayAt_getElem_reads (by omega)
              (R := CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆
                CaMatRaw stZ matPtr ePtr n n es ⋆ R) (by framecalc using hR))
            (fun mR hR => caFullArrayAt_getElem_reads (by omega)
              (R := CaFullAt stZ acc accM ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆
                CaMatRaw stZ matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stZ, arZ, csZ, mEsR[row * n + col]'(by omega), mEsR[col * n + col]'(by omega), _,
        hStep0Z.1, hStep0Z.2.2.1,
        hwfMZ _ (List.getElem_mem (l := mEsR) (n := row * n + col) (by omega)),
        hwfMZ _ (List.getElem_mem (l := mEsR) (n := col * n + col) (by omega)),
        hDivPre, fun rcD stD arD csD facE mD hrcD hStepD => ?_⟩
      dsimp only; refine ⟨fun h1D hwfFac _ _ _ _ _ hmD => ?_, fun h0D hmD => ?_⟩
      · subst h1D; fbranch hbadD _hokD; · exact absurd hbadD (by decide)
        have hStep0D := CaStep.trans hStep0Z hStepD
        have hPLd : csD.precLim.toNat < 2 ^ 63 := by
          rw [CaCtxState.Extends.precLim_eq hStepD.2.2.2.2.1]; exact hPLz
        have hmD' : (CaCtxFullAt L ctx stD arD csD ⋆ CaFullAt stD fac facE ⋆
            CaFullArrayAt stD mBuf mEsR ⋆ CaFullAt stD acc accM ⋆ CaFullSlot prod ⋆
            CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stD matPtr ePtr n n es ⋆ R) mD := by
          have h1 :=
            sep_mono (P' := CaFullArrayAt stD mBuf mEsR)
              (fun _ h => CaFullArrayAt.mono hStepD.2.1 h)
            (by framecalc using hmD : (CaFullArrayAt stZ mBuf mEsR ⋆ _) mD)
          have h2 := sep_mono (P' := CaFullAt stD acc accM) (fun _ h => CaFullAt.mono hStepD.2.1 h)
            (by framecalc using h1 : (CaFullAt stZ acc accM ⋆ _) mD)
          have h3 :=
            sep_mono (P' := CaMatRaw stD matPtr ePtr n n es) (fun _ h => CaMatRaw.mono hStepD.2.1 h)
            (by framecalc using h2 : (CaMatRaw stZ matPtr ePtr n n es ⋆ _) mD)
          framecalc using h3
        wp_unfold
        rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
          show BitVec.ofNat 64 (row * n + col) * 144 =
            BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _]
        rw [caFullArrayAt_split_elem (by omega : row * n + col < mEsR.length)] at hmD'
        have hSlRC := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (row * n + col))))
          (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hmD' :
            (CaFullAt stD (mBuf + BitVec.ofNat 64 (144 * (row * n + col))) _ ⋆ _) mD)
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stD, arD, csD, _, hStep0D.1, hStep0D.2.2.1, by framecalc using hSlRC,
          fun ar0 m0 har0 hExt0 hm0 => ?_⟩
        dsimp only
        have hm0' := caMatDet_set_elem_pack (m1 := m0) (PoolState.Extends.refl stD)
          (by omega : row * n + col < mEsR.length) (by framecalc using hm0)
        have hStep00 := CaStep.trans hStep0D (CaStep.of_arena hStep0D.1 har0 hExt0)
        let InvK : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
          fun ⟨kk, stK, arK, csK, mEsK⟩ =>
            col < kk ∧ kk ≤ n ∧ mEsK.length = n * n ∧ CaStep st stK ar arK cs csK ∧
            csM.Extends csK ∧ csD.Extends csK ∧ (∀ e ∈ mEsK, CaElemWf csK e) ∧
              csK.precLim.toNat < 2 ^ 63
        let MemK : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
          fun ⟨_, stK, arK, csK, mEsK⟩ =>
            CaCtxFullAt L ctx stK arK csK ⋆ CaFullArrayAt stK mBuf mEsK ⋆
            CaFullAt stK fac facE ⋆ CaFullAt stK acc accM ⋆ CaFullSlot prod ⋆
            CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R
        refine wp_while_record
          (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
          (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvK MemK emp
          (fun Jk hJk => by
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            exact hJk (col + 1, stD, ar0, csD, mEsR.set (row * n + col) (.rat 0)) m0
              ⟨Nat.lt_succ_self _, by omega, by simp [hmRLen], hStep00,
               CaCtxState.Extends.trans hcsMR
                 (CaCtxState.Extends.trans hStepZ.2.2.2.2.1 hStepD.2.2.2.2.1),
               CaCtxState.Extends.refl csD, caMatDet_set_elem_wf hStepD.2.2.2.2.1 hwfMZ trivial,
                 hPLd⟩
              (by dsimp only [MemK]; framecalc using hm0'))
          (fun Jk ⟨kk, stK, arK, csK, mEsK⟩ mlK
            ⟨hcolLtK, hkkLe, hmKLen, hStepK, hcsMK, hcsDK, hwfMK, hPLk⟩ hmlK ihK => ?_)
        have hkkNat : (BitVec.ofNat 64 kk).toNat = kk := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Blocks.get]; wp_unfold; fbranch hkkLt hkkGe
        · have hkkLtN : kk < n := by rw [hkkNat, hnNat] at hkkLt; exact hkkLt
          have hckIdx : col * n + kk < n * n := by
            calc col * n + kk < col * n + n := by omega
              _ = (col + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
          have hrkIdx : row * n + kk < n * n := by
            calc row * n + kk < row * n + n := by omega
              _ = (row + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
          rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
            show BitVec.ofNat 64 (col * n + kk) * 144 =
              BitVec.ofNat 64 (144 * (col * n + kk)) from bv64_mul_144_eq _]
          dsimp only [MemK] at hmlK
          have hMPre : (CaCtxFullAt L ctx stK arK csK ⋆
              CaBinPre L stK csK prod fac (mBuf + BitVec.ofNat 64 (144 * (col * n + kk)))
                facE (mEsK[col * n + kk]'(by omega))
                (CaFullArrayAt stK mBuf mEsK ⋆ CaFullAt stK fac facE ⋆ CaFullAt stK acc accM ⋆
                 CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆ R)) mlK := by
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hmlK :
                (CaCtxFullAt L ctx stK arK csK ⋆ (CaFullSlot prod ⋆ _)) mlK)
            exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
              caFullSlot_caReads_to_binPre_disj (L := L) (st := stK) (cs := csK)
                (by framecalc using hB)
                (fun mR hR => caFullAt_to_caReads
                  (R := CaFullArrayAt stK mBuf mEsK ⋆ CaFullAt stK acc accM ⋆ CaFullSlot sw ⋆
                    CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆
                      R) (by framecalc using hR))
                (fun mR hR => caFullArrayAt_getElem_reads (by omega)
                  (R := CaFullAt stK fac facE ⋆ CaFullAt stK acc accM ⋆ CaFullSlot sw ⋆
                    CaFullSlot detPtr ⋆ CaMatRaw stK matPtr ePtr n n es ⋆
                      R) (by framecalc using hR))⟩
          refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stK, arK, csK, facE, mEsK[col * n + kk]'(by omega), _,
            hStepK.1, hStepK.2.2.1, caElemWf_mono_ctx hcsDK hwfFac,
            hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)),
            hMPre, fun rc1 st1 ar1 cs1 pe m1 hrc1 hStep1 => ?_⟩
          dsimp only; refine ⟨fun h11 hwfPe _ _ _ _ hm1 => ?_, fun h01 hm1 => ?_⟩
          · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
            wp_unfold
            rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
              show BitVec.ofNat 64 (row * n + kk) * 144 =
                BitVec.ofNat 64 (144 * (row * n + kk)) from bv64_mul_144_eq _]
            have hm1' : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆ CaFullAt st1 prod pe ⋆
                CaFullArrayAt st1 mBuf mEsK ⋆ CaFullAt st1 fac facE ⋆ CaFullAt st1 acc accM ⋆
                CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw st1 matPtr ePtr n n es ⋆ R) m1 := by
              have h1 := caMatDet_mono_arr_mat (m := m1) hStep1.2.1 (by framecalc using hm1)
              have h2 :=
                sep_mono (P' := CaFullAt st1 fac facE) (fun _ h => CaFullAt.mono hStep1.2.1 h)
                (by framecalc using h1 : (CaFullAt stK fac facE ⋆ _) m1)
              have h3 :=
                sep_mono (P' := CaFullAt st1 acc accM) (fun _ h => CaFullAt.mono hStep1.2.1 h)
                (by framecalc using h2 : (CaFullAt stK acc accM ⋆ _) m1)
              framecalc using h3
            rw [caFullArrayAt_split_elem (by omega : row * n + kk < mEsK.length)] at hm1'
            have hSubPre := caMatDet_binPre_self_full (m := m1)
              (p := mBuf + BitVec.ofNat 64 (144 * (row * n + kk))) (q := prod)
              (F := CaFullArrayAt st1 mBuf (mEsK.take (row * n + kk)) ⋆
                CaFullArrayAt st1 (mBuf + BitVec.ofNat 64 (144 * (row * n + kk + 1)))
                  (mEsK.drop (row * n + kk + 1)) ⋆
                CaFullAt st1 fac facE ⋆ CaFullAt st1 acc accM ⋆ CaFullSlot sw ⋆
                CaFullSlot detPtr ⋆ CaMatRaw st1 matPtr ePtr n n es ⋆ R)
              (by framecalc using hm1')
            refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
            refine ⟨L, st1, ar1, cs1, mEsK[row * n + kk]'(by omega), pe, _, hStep1.1, hStep1.2.2.1,
              caElemWf_mono_ctx hStep1.2.2.2.2.1
                (hwfMK _ (List.getElem_mem (l := mEsK) (n := row * n + kk) (by omega))),
              hwfPe, hSubPre, fun rc2 st2 ar2 cs2 subE m2 hrc2 hStep2 => ?_⟩
            dsimp only; refine ⟨fun h12 hwfSub _ _ _ hm2 => ?_, fun h02 hm2 => ?_⟩
            · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
              wp_unfold; rw [bv64_ofNat_add_one (by omega)]
              have hStep12 := CaStep.trans hStep1 hStep2
              have hPL2 : cs2.precLim.toNat < 2 ^ 63 := by
                rw [CaCtxState.Extends.precLim_eq hStep12.2.2.2.2.1]; exact hPLk
              have hm2' : (MemK (kk + 1, st2, ar2, cs2, mEsK.set (row * n + kk) subE) ⋆ emp) m2 :=
                by
                have h1 :=
                  caMatDet_set_elem_pack (m1 := m2) hStep2.2.1
                    (by omega : row * n + kk < mEsK.length) (by framecalc using hm2)
                have h2 := sep_mono (P' := CaFullSlot prod) (fun _ h => caFullAt_to_caFullSlot h)
                  (by framecalc using h1 : (CaFullAt st1 prod pe ⋆ _) m2)
                have h3 :=
                  sep_mono (P' := CaFullAt st2 fac facE) (fun _ h => CaFullAt.mono hStep2.2.1 h)
                  (by framecalc using h2 : (CaFullAt st1 fac facE ⋆ _) m2)
                have h4 :=
                  sep_mono (P' := CaFullAt st2 acc accM) (fun _ h => CaFullAt.mono hStep2.2.1 h)
                  (by framecalc using h3 : (CaFullAt st1 acc accM ⋆ _) m2)
                have h5 :=
                  sep_mono (P' := CaMatRaw st2 matPtr ePtr n n es)
                    (fun _ h => CaMatRaw.mono hStep2.2.1 h)
                  (by framecalc using h4 : (CaMatRaw st1 matPtr ePtr n n es ⋆ _) m2)
                dsimp only [MemK]; framecalc using h5
              exact ihK (kk + 1, st2, ar2, cs2, mEsK.set (row * n + kk) subE) m2 (by omega)
                ⟨by omega, by omega, by simp [hmKLen], CaStep.trans hStepK hStep12,
                 CaCtxState.Extends.trans hcsMK hStep12.2.2.2.2.1,
                 CaCtxState.Extends.trans hcsDK hStep12.2.2.2.2.1,
                 caMatDet_set_elem_wf hStep12.2.2.2.2.1 hwfMK hwfSub, hPL2⟩ hm2'
            · subst h02; fbranch _hok2 hbad2
              · wp_unfold
                have hM :=
                  sep_mono (P' := CaMatRaw st2 matPtr ePtr n n es)
                    (fun _ h => CaMatRaw.mono hStep2.2.1 h)
                  (by framecalc using hm2 : (CaMatRaw st1 matPtr ePtr n n es ⋆ _) m2)
                exact hFail0 st2 ar2 cs2 _ m2 (CaStep.trans hStepK (CaStep.trans hStep1 hStep2))
                  (by framecalc using hM)
              · exact absurd rfl hbad2
          · subst h01; fbranch _hok1 hbad1
            · wp_unfold
              have hM :=
                sep_mono (P' := CaMatRaw st1 matPtr ePtr n n es)
                  (fun _ h => CaMatRaw.mono hStep1.2.1 h)
                (by framecalc using hm1 : (CaMatRaw stK matPtr ePtr n n es ⋆ _) m1)
              exact hFail0 st1 ar1 cs1 _ m1 (CaStep.trans hStepK hStep1) (by framecalc using hM)
            · exact absurd rfl hbad1
        · have hkkEq : kk = n := by rw [hkkNat, hnNat] at hkkGe; omega
          subst kk; dsimp only [MemK] at hmlK
          have hFSl := sep_mono (P' := CaFullSlot fac) (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hmlK : (CaFullAt stK fac facE ⋆ _) mlK)
          exact hJskipR mlK ⟨stK, arK, csK, mEsK,
            ⟨by omega, by omega, hmKLen, hStepK, hcsMK, hwfMK, hPLk⟩,
            by dsimp only [MemRow]; framecalc using hFSl⟩
      · subst h0D; fbranch _hokD hbadD
        · wp_unfold
          have hM :=
            sep_mono (P' := CaMatRaw stD matPtr ePtr n n es) (fun _ h => CaMatRaw.mono hStepD.2.1 h)
            (by framecalc using hmD : (CaMatRaw stZ matPtr ePtr n n es ⋆ _) mD)
          exact hFail0 stD arD csD _ mD (CaStep.trans hStep0Z hStepD) (by framecalc using hM)
        · exact absurd rfl hbadD
    · exact hJskipR mZ ⟨stZ, arZ, csZ, mEsR,
        ⟨by omega, by omega, hmRLen, hStep0Z,
         CaCtxState.Extends.trans hcsMR hStepZ.2.2.2.2.1, hwfMZ, hPLz⟩, hmZ'⟩
  · have hrowEq : row = n := by rw [hrowNat, hnNat] at hrowGe; omega
    subst row; rw [bv64_ofNat_add_one (by omega)]
    exact hNextCol stR arR csR mEsR mlR hmRLen hStepR hwfMR (caElemWf_mono_ctx hcsMR hwfAccM) hPLr
      (by dsimp only [MemRow] at hmlR; framecalc using hmlR)

/-- Helper 2: Conditional row swap `if (piv != col)` in `ca_mat_det`. -/
private theorem caMatDet_swap_rows (Γ : Env)
    (hInit : Γ.Has "ca_init" caInitFullSpec) (hSet : Γ.Has "ca_set" caSetFullSpec)
    {L : CaCtxLayout} {ctx detPtr matPtr ePtr mBuf acc fac prod sw negSign : BitVec 64}
    {st stP : PoolState} {ar arP : ArenaState} {cs csP : CaCtxState}
    {n col piv : Nat} {es mEs : List CaElemRef} {accE : CaElemRef}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jsw : Cont [i64]} {mP : Mem 64}
    (hn : n < 2 ^ 16) (hcolLtN : col < n) (hpivLtN : piv < n) (hpivCol : col ≤ piv)
    (hmLen : mEs.length = n * n) (hStepP : CaStep st stP ar arP cs csP)
    (hwfMP : ∀ e ∈ mEs, CaElemWf csP e)
    (hmP : (CaCtxFullAt L ctx stP arP csP ⋆ CaFullArrayAt stP mBuf mEs ⋆
      CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
      CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R) mP)
    (hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m')
    (hJsw : ∀ (ns' : BitVec 64) (arSw : ArenaState) (mEsSw : List CaElemRef) (mSw : Mem 64),
      mEsSw.length = n * n → arSw.Wf → arP.Extends arSw → (∀ e ∈ mEsSw, CaElemWf csP e) →
      (CaCtxFullAt L ctx stP arSw csP ⋆ CaFullArrayAt stP mBuf mEsSw ⋆
       CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
       CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R) mSw → Jsw (ns', ()) mSw) :
    wp Γ Q X
      (.let_
        { code := .cmp .ne i64 .bool rfl, args :=
          (Arg.var (BitVec.ofNat 64 piv), Arg.var (BitVec.ofNat 64 col), ()) } fun p29 =>
      .jnz (Arg.var p29.1)
        (.group (sig := [[i64]]) (fun Js2 => Blocks.cons (fun p30 =>
          .let_
            { code := .cmp .ult i64 .bool rfl, args :=
              (Arg.var p30.1, Arg.var (BitVec.ofNat 64 n), ()) } fun p31 =>
          .jnz (Arg.var p31.1)
            (.call (as := [i64]) (bs := []) "ca_init" (Arg.var sw, ()) fun _ =>
             .let_
               { code := .mul i64, args :=
                 (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) } fun p33 =>
             .let_ { code := .add i64, args := (Arg.var p33.1, Arg.var p30.1, ()) } fun p34 =>
             .let_ { code := .mul i64, args := (Arg.var p34.1, Arg.imm 144, ()) } fun p35 =>
             .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p35.1, ()) } fun p36 =>
             .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
               (Arg.var ctx, Arg.var sw, Arg.var p36.1, ()) fun p37 =>
             .let_
               { code := .cmp .eq i64 .bool rfl, args := (Arg.var p37.1, Arg.imm 0, ()) } fun p38 =>
             .jnz (Arg.var p38.1) (.ret (Arg.imm 0, ()))
               (.let_
                 { code := .mul i64, args :=
                   (Arg.var (BitVec.ofNat 64 col), Arg.var (BitVec.ofNat 64 n), ()) } fun p39 =>
                .let_ { code := .add i64, args := (Arg.var p39.1, Arg.var p30.1, ()) } fun p40 =>
                .let_ { code := .mul i64, args := (Arg.var p40.1, Arg.imm 144, ()) } fun p41 =>
                .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p41.1, ()) } fun p42 =>
                .let_
                  { code := .mul i64, args :=
                    (Arg.var (BitVec.ofNat 64 piv), Arg.var (BitVec.ofNat 64 n), ()) } fun p43 =>
                .let_ { code := .add i64, args := (Arg.var p43.1, Arg.var p30.1, ()) } fun p44 =>
                .let_ { code := .mul i64, args := (Arg.var p44.1, Arg.imm 144, ()) } fun p45 =>
                .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p45.1, ()) } fun p46 =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
                  (Arg.var ctx, Arg.var p42.1, Arg.var p46.1, ()) fun p47 =>
                .let_
                  { code := .cmp .eq i64 .bool rfl, args := (Arg.var p47.1, Arg.imm 0, ()) }
                    fun p48 =>
                .jnz (Arg.var p48.1) (.ret (Arg.imm 0, ()))
                  (.let_
                    { code := .mul i64, args :=
                      (Arg.var (BitVec.ofNat 64 piv), Arg.var (BitVec.ofNat 64 n), ()) } fun p49 =>
                   .let_ { code := .add i64, args := (Arg.var p49.1, Arg.var p30.1, ()) } fun p50 =>
                   .let_ { code := .mul i64, args := (Arg.var p50.1, Arg.imm 144, ()) } fun p51 =>
                   .let_ { code := .add i64, args := (Arg.var mBuf, Arg.var p51.1, ()) } fun p52 =>
                   .call (as := [i64, i64, i64]) (bs := [i64]) "ca_set"
                     (Arg.var ctx, Arg.var p52.1, Arg.var sw, ()) fun p =>
                   .let_
                     { code := .cmp .eq i64 .bool rfl, args := (Arg.var p.1, Arg.imm 0, ()) }
                       fun p =>
                   .jnz (Arg.var p.1) (.ret (Arg.imm 0, ()))
                     (.let_ { code := .add i64, args := (Arg.var p30.1, Arg.imm 1, ()) } fun p =>
                      .jump Js2.1 (Arg.var p.1, ())))))
            (.let_ { code := .xor i64, args := (Arg.var negSign, Arg.imm 1, ()) } fun p =>
             .jump Jsw (Arg.var p.1, ()))) Blocks.nil) fun Js2 =>
               .jump Js2.1 (Arg.var (BitVec.ofNat 64 col), ()))
        (.jump Jsw (Arg.var negSign, ()))) mP := by
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  wp_unfold; fbranch hpivNe hpivEq
  · have hpivGt : col < piv := by
      have hne : piv ≠ col := fun h => hpivNe (by rw [h])
      omega
    let InvSw : Nat × ArenaState × List CaElemRef → Prop :=
      fun ⟨kk, arK, mEsK⟩ =>
        col ≤ kk ∧ kk ≤ n ∧ mEsK.length = n * n ∧ arK.Wf ∧ arP.Extends arK ∧
          (∀ e ∈ mEsK, CaElemWf csP e)
    let MemSw : Nat × ArenaState × List CaElemRef → Mem 64 → Prop :=
      fun ⟨_, arK, mEsK⟩ =>
        CaCtxFullAt L ctx stP arK csP ⋆ CaFullArrayAt stP mBuf mEsK ⋆
        CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
        CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R
    refine wp_while_record (α := Nat × ArenaState × List CaElemRef)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) InvSw MemSw emp
      (fun Jk hJk => by
        wp_unfold
        exact hJk (col, arP, mEs) mP
          ⟨Nat.le_refl _, by omega, hmLen, hStepP.2.2.1, ArenaState.Extends.refl arP, hwfMP⟩
          (by dsimp only [MemSw]; framecalc using hmP))
      (fun Jk ⟨kk, arK, mEsK⟩ mlK ⟨hckLe, hkkLe, hmKLen, harK, hExtPK, hwfMK⟩ hmlK ihK => ?_)
    have hkkNat : (BitVec.ofNat 64 kk).toNat = kk := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hkkLt hkkGe
    · have hkkLtN : kk < n := by rw [hkkNat, hnNat] at hkkLt; exact hkkLt
      have hckIdx : col * n + kk < n * n := by
        calc col * n + kk < col * n + n := by omega
          _ = (col + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hpkIdx : piv * n + kk < n * n := by
        calc piv * n + kk < piv * n + n := by omega
          _ = (piv + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hStepK := CaStep.trans hStepP (CaStep.of_arena hStepP.1 harK hExtPK)
      dsimp only [MemSw] at hmlK
      obtain ⟨ar1, har1, hExt1, hm1Hdr⟩ := caCtxFullAt_retire_slot harK
        (by framecalc using hmlK : (CaCtxFullAt L ctx stP arK csP ⋆ CaFullSlot sw ⋆ _) mlK)
      refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
      refine ⟨stP, _, hStepP.1, by framecalc using hm1Hdr, fun mI hmI => ?_⟩
      dsimp only; wp_unfold
      rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
        show BitVec.ofNat 64 (col * n + kk) * 144 =
          BitVec.ofNat 64 (144 * (col * n + kk)) from bv64_mul_144_eq _]
      have hmISl :=
        sep_mono (P' := CaFullSlot sw) (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
        (by framecalc using hmI : (CaInitAt stP sw ⋆ _) mI)
      have hS1Pre : (CaCtxFullAt L ctx stP ar1 csP ⋆
          CaUnaryPre L stP csP sw (mBuf + BitVec.ofNat 64 (144 * (col * n + kk)))
            (mEsK[col * n + kk]'(by omega))
            (CaFullArrayAt stP mBuf mEsK ⋆ CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆
             CaFullSlot prod ⋆ CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R)) mI := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (by framecalc using hmISl : (CaCtxFullAt L ctx stP ar1 csP ⋆ (CaFullSlot sw ⋆ _)) mI)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_unaryPre (L := L) (st := stP) (cs := csP) (by framecalc using hB)
            (fun mR hR => caFullArrayAt_getElem_reads (by omega)
              (R := CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                CaMatRaw stP matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, stP, ar1, csP, mEsK[col * n + kk]'(by omega), _, hStepP.1, har1,
        hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)),
        hS1Pre, fun rc1 ar2 m2 hrc1 har2 hExt2 => ?_⟩
      dsimp only; refine ⟨fun h11 hm2 => ?_, fun h01 hm2 => ?_⟩
      · subst h11; fbranch hbad1 _hok1; · exact absurd hbad1 (by decide)
        wp_unfold
        rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
          caTail_bv64_mul_add_nat (by omega) hn (by omega),
          show BitVec.ofNat 64 (col * n + kk) * 144 =
            BitVec.ofNat 64 (144 * (col * n + kk)) from bv64_mul_144_eq _,
          show BitVec.ofNat 64 (piv * n + kk) * 144 =
            BitVec.ofNat 64 (144 * (piv * n + kk)) from bv64_mul_144_eq _]
        have hckLtPk : col * n + kk < piv * n + kk := by
          have : (col + 1) * n ≤ piv * n := Nat.mul_le_mul_right n (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [caFullArrayAt_split_elem (by omega : col * n + kk < mEsK.length)] at hm2
        have hSl2 := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (col * n + kk))))
          (fun _ h => caFullAt_to_caFullSlot h)
          (by framecalc using hm2 :
            (CaFullAt stP (mBuf + BitVec.ofNat 64 (144 * (col * n + kk))) _ ⋆ _) m2)
        have hS2Pre : (CaCtxFullAt L ctx stP ar2 csP ⋆
            CaUnaryPre L stP csP (mBuf + BitVec.ofNat 64 (144 * (col * n + kk)))
              (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) (mEsK[piv * n + kk]'(by omega))
              (CaFullArrayAt stP mBuf (mEsK.take (col * n + kk)) ⋆
               CaFullArrayAt stP (mBuf + BitVec.ofNat 64 (144 * (col * n + kk + 1)))
                 (mEsK.drop (col * n + kk + 1)) ⋆
               CaFullAt stP sw (mEsK[col * n + kk]'(by omega)) ⋆ CaFullAt stP acc accE ⋆
               CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                 CaMatRaw stP matPtr ePtr n n es ⋆ R)) m2 := by
          obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
            (by framecalc using hSl2 : (CaCtxFullAt L ctx stP ar2 csP ⋆
              (CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (col * n + kk))) ⋆ _)) m2)
          exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
            caFullSlot_caReads_to_unaryPre (L := L) (st := stP) (cs := csP) (by framecalc using hB)
              (fun mR hR => by
                have hDropIdx : piv * n + kk -
                  (col * n + kk + 1) < (mEsK.drop (col * n + kk + 1)).length := by
                  rw [List.length_drop]; omega
                have hRd := caFullArrayAt_getElem_reads hDropIdx (m := mR)
                  (R := CaFullArrayAt stP mBuf (mEsK.take (col * n + kk)) ⋆
                    CaFullAt stP sw (mEsK[col * n + kk]'(by omega)) ⋆ CaFullAt stP acc accE ⋆
                    CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                      CaMatRaw stP matPtr ePtr n n es ⋆ R)
                  (by framecalc using hR)
                rw [bv64_mul_144_add, show col * n + kk + 1 + (piv * n + kk - (col * n + kk + 1)) =
                  piv * n + kk by omega, List.getElem_drop] at hRd
                simpa only [show col * n + kk + 1 + (piv * n + kk - (col * n + kk + 1)) =
                  piv * n + kk by omega] using hRd)⟩
        refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨L, stP, ar2, csP, mEsK[piv * n + kk]'(by omega), _, hStepP.1, har2,
          hwfMK _ (List.getElem_mem (l := mEsK) (n := piv * n + kk) (by omega)),
          hS2Pre, fun rc2 ar3 m3 hrc2 har3 hExt3 => ?_⟩
        dsimp only; refine ⟨fun h12 hm3 => ?_, fun h02 hm3 => ?_⟩
        · subst h12; fbranch hbad2 _hok2; · exact absurd hbad2 (by decide)
          wp_unfold
          rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
            show BitVec.ofNat 64 (piv * n + kk) * 144 =
              BitVec.ofNat 64 (144 * (piv * n + kk)) from bv64_mul_144_eq _]
          let mEs2 := mEsK.set (col * n + kk) (mEsK[piv * n + kk]'(by omega))
          have hm3Pack := caMatDet_set_elem_pack (m1 := m3) (PoolState.Extends.refl stP)
            (by omega : col * n + kk < mEsK.length) (by framecalc using hm3)
          rw [caFullArrayAt_split_elem (by simp [mEs2]; omega : piv * n + kk < mEs2.length)]
            at hm3Pack
          have hSl3 := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))))
            (fun _ h => caFullAt_to_caFullSlot h)
            (by framecalc using hm3Pack :
              (CaFullAt stP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) _ ⋆ _) m3)
          have hS3Pre : (CaCtxFullAt L ctx stP ar3 csP ⋆
              CaUnaryPre L stP csP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) sw
                (mEsK[col * n + kk]'(by omega))
                (CaFullArrayAt stP mBuf (mEs2.take (piv * n + kk)) ⋆
                 CaFullArrayAt stP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk + 1)))
                   (mEs2.drop (piv * n + kk + 1)) ⋆
                 CaFullAt stP sw (mEsK[col * n + kk]'(by omega)) ⋆ CaFullAt stP acc accE ⋆
                 CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                   CaMatRaw stP matPtr ePtr n n es ⋆ R)) m3 := by
            obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
              (by framecalc using hSl3 : (CaCtxFullAt L ctx stP ar3 csP ⋆
                (CaFullSlot (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk))) ⋆ _)) m3)
            exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
              caFullSlot_caReads_to_unaryPre (L := L) (st := stP) (cs := csP)
                (by framecalc using hB)
                (fun mR hR => caFullAt_to_caReads
                  (R := CaFullArrayAt stP mBuf (mEs2.take (piv * n + kk)) ⋆
                    CaFullArrayAt stP (mBuf + BitVec.ofNat 64 (144 * (piv * n + kk + 1)))
                      (mEs2.drop (piv * n + kk + 1)) ⋆
                    CaFullAt stP acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot detPtr ⋆
                    CaMatRaw stP matPtr ePtr n n es ⋆ R) (by framecalc using hR))⟩
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨L, stP, ar3, csP, mEsK[col * n + kk]'(by omega), _, hStepP.1, har3,
            hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)),
            hS3Pre, fun rc3 ar4 m4 hrc3 har4 hExt4 => ?_⟩
          dsimp only; refine ⟨fun h13 hm4 => ?_, fun h03 hm4 => ?_⟩
          · subst h13; fbranch hbad3 _hok3; · exact absurd hbad3 (by decide)
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            have hm4Pack := caMatDet_set_elem_pack (m1 := m4) (PoolState.Extends.refl stP)
              (by simp [mEs2]; omega : piv * n + kk < mEs2.length) (by framecalc using hm4)
            have hSwSl := sep_mono (P' := CaFullSlot sw) (fun _ h => caFullAt_to_caFullSlot h)
              (by framecalc using hm4Pack : (CaFullAt stP sw _ ⋆ _) m4)
            have hwf2 :=
              caMatDet_set_elem_wf (idx := col * n + kk) (CaCtxState.Extends.refl csP) hwfMK
              (hwfMK _ (List.getElem_mem (l := mEsK) (n := piv * n + kk) (by omega)))
            exact ihK (kk + 1, ar4, mEs2.set (piv * n + kk) (mEsK[col * n + kk]'(by omega))) m4
              (by omega)
              ⟨by omega, by omega, by simp [mEs2, hmKLen], har4,
               ArenaState.Extends.trans hExtPK (ArenaState.Extends.trans hExt1
                 (ArenaState.Extends.trans hExt2 (ArenaState.Extends.trans hExt3 hExt4))),
               caMatDet_set_elem_wf (CaCtxState.Extends.refl csP) hwf2
                 (hwfMK _ (List.getElem_mem (l := mEsK) (n := col * n + kk) (by omega)))⟩
              (by dsimp only [MemSw]; framecalc using hSwSl)
          · subst h03; fbranch _hok3 hbad3
            · wp_unfold
              exact hFail0 stP ar4 csP _ m4 (CaStep.trans hStepK (CaStep.of_arena hStepP.1 har4
                (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2
                  (ArenaState.Extends.trans hExt3 hExt4))))) (by framecalc using hm4)
            · exact absurd rfl hbad3
        · subst h02; fbranch _hok2 hbad2
          · wp_unfold
            exact hFail0 stP ar3 csP _ m3 (CaStep.trans hStepK (CaStep.of_arena hStepP.1 har3
              (ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2 hExt3))))
                (by framecalc using hm3)
          · exact absurd rfl hbad2
      · subst h01; fbranch _hok1 hbad1
        · wp_unfold
          exact hFail0 stP ar2 csP _ m2 (CaStep.trans hStepK (CaStep.of_arena hStepP.1 har2
            (ArenaState.Extends.trans hExt1 hExt2))) (by framecalc using hm2)
        · exact absurd rfl hbad1
    · have hkkEq : kk = n := by rw [hkkNat, hnNat] at hkkGe; omega
      subst kk
      exact hJsw (negSign ^^^ 1#64) arK mEsK mlK hmKLen harK hExtPK hwfMK
        (by dsimp only [MemSw] at hmlK; framecalc using hmlK)
  · exact hJsw negSign arP mEs mP hmLen hStepP.2.2.1 (ArenaState.Extends.refl arP) hwfMP hmP

/-- Main theorem: `ca_mat_det_wp` (Fn 105). -/
theorem ca_mat_det_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hSetQ : Γ.Has "ca_set_fmpq" caSetFmpqFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hSub : Γ.Has "ca_sub" caSubFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hIsZero : Γ.Has "ca_check_is_zero" caCheckIsZeroFullSpec)
    (hIsFmpq : Γ.Has "ca_mat_is_fmpq" caMatIsFmpqFullSpec)
    (hToQ : Γ.Has "ca_mat_to_fmpq_mat" caMatToFmpqMatFullSpec)
    (hQDet : Γ.Has "fmpq_mat_det" fmpqMatDetCtxSpec) :
    ∀ xs m Q X, caMatDetFullSpec xs m Q X → Func.wp Γ ca_mat_det.body xs m Q X := by
  rintro ⟨ctx, detPtr, matPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, n, es, R, hst, har, hLN, hPL, hwfEs, hscEs, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨ePtr, hlen, hn, _, hmRaw⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R)) m)
  have hnnLt : n * n < 2 ^ 32 := caTail_nat_mul_lt_pow32 hn hn
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnnNat : (BitVec.ofNat 64 (n * n)).toNat = n * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hFail0 : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot detPtr ⋆
       CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
        (by framecalc using hm')
      have hMF := caMatRaw_to_full (m := m') hlen hn hn
        (by framecalc using hmF : (CaMatRaw st' matPtr ePtr n n es ⋆
          (CaCtxFullAt L ctx st' arF cs' ⋆ CaFullSlot detPtr ⋆ R)) m')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hMF)
  dsimp only [Func.wp, ca_mat_det, ca_mat_det_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 n, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hbad _hok; · exact absurd rfl hbad
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hn0 hnNz
  · have hnEq0 : n = 0 := by have := congrArg BitVec.toNat hn0; rwa [hnNat] at this
    subst n
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, CaMatRaw st matPtr ePtr 0 0 es ⋆ R, hst, har,
      by framecalc using hmRaw, fun ar1 m1 har1 hExt1 hm1 => ?_⟩
    dsimp only; wp_unfold
    have hMF := caMatRaw_to_full (m := m1) hlen hn hn
      (by framecalc using hm1 : (CaMatRaw st matPtr ePtr 0 0 es ⋆
        (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullAt st detPtr (.rat 1) ⋆ R)) m1)
    exact (hQ 1#64 st ar1 cs (.rat 1) m1 (Or.inr rfl) (CaStep.of_arena hst har1 hExt1)).1 rfl
      trivial (fun _ => by rw [qMatDet_zero]; simp [caDen])
      (fun _ => by simp [caDen, CReal.ofRat_one]) (fun h => by omega) (by framecalc using hMF)
  · fbranch hn1 hnNe1
    · have hnEq1 : n = 1 := by
        have := congrArg BitVec.toNat hn1
        rwa [hnNat, show (1 : BitVec 64).toNat = 1 from rfl] at this
      subst n
      refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ hmRaw, ?_⟩
      rw [show ePtr + (0 : BitVec 64) * 144 = ePtr by bv_normalize]
      have hUp := caMatDet_unaryPre_mat (m := m) (i := 0) (by omega : 0 < es.length) (F := R)
        (by framecalc using hmRaw)
      rw [Nat.mul_zero, BitVec.add_zero] at hUp
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ar, cs, es[0]'(by omega), _, hst, har,
        hwfEs _ (List.getElem_mem (l := es) (n := 0) (by omega)), hUp,
        fun rcS arS mS hrcS harS hExtS => ?_⟩
      dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
      · subst h1S; wp_unfold
        have hMF := caMatRaw_to_full (m := mS) hlen hn hn
          (by framecalc using hmS : (CaMatRaw st matPtr ePtr 1 1 es ⋆
            (CaCtxFullAt L ctx st arS cs ⋆ CaFullAt st detPtr (es[0]'(by omega)) ⋆ R)) mS)
        refine (hQ 1#64 st arS cs (es[0]'(by omega)) mS (Or.inr rfl)
          (CaStep.of_arena hst harS hExtS)).1 rfl
          (hwfEs _ (List.getElem_mem (l := es) (n := 0) (by omega)))
          (fun hAllR => ?_) (fun h => by omega) (fun _ z hz => ?_) (by framecalc using hMF)
        · cases es with
          | nil => simp at hlen
          | cons e0 et =>
            have het : et = [] := by simp at hlen; exact hlen
            subst het; simp only [caListAllRat, List.all_cons, List.all_nil, Bool.and_true] at hAllR
            cases e0 with
            | rat q => rw [qMatDet_one_rat]; rfl
            | nf _ _ | mpolyQ _ _ _ | special _ => simp at hAllR
        · rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < es.length),
            Option.getD_some] at hz
      · subst h0S; wp_unfold
        exact hFail0 st arS cs emp mS (CaStep.of_arena hst harS hExtS) (by framecalc using hmS)
    · have hnGe2 : 2 ≤ n := by
        have h0 : n ≠ 0 := fun h => hnNz (by rw [h]; rfl)
        have h1 : n ≠ 1 := fun h => hnNe1 (by rw [h]; rfl)
        omega
      have hCtx0 : (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆
          CaMatRaw st matPtr ePtr n n es ⋆ R) m := by framecalc using hmRaw
      refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hCtx0),
        L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hCtx0), ?_⟩
      have hMatM : (CaMatFullAt st matPtr n n es ⋆
          (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R)) m :=
        caMatRaw_to_full (m := m) hlen hn hn (by framecalc using hCtx0)
      refine wp_call_spec hIsFmpq ?_; dsimp only [vals, Arg.val]
      refine ⟨st, n, n, es, CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot detPtr ⋆ R,
        hst, fun e he => by
          have h := caTail_elemWf_to_isFmpq_bound hcsWf e (hwfEs e he)
          cases e <;> exact h, hMatM, ?_⟩
      dsimp only; wp_unfold; fbranch hFmpqNz hFmpq0
      · have hAllRat : caListAllRat es = true := by
          cases h : caListAllRat es <;> simp_all
        exact caMatDet_fast_rat_wp Γ hAlloc hToQ hQDet hSetQ hst har hnGe2 hlen hAllRat hMatM hQ
      · have hNotRat : caListAllRat es = false := by
          cases h : caListAllRat es <;> simp_all
        have hWin : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
            (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
            (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' detPtr xr ⋆
             CaMatRaw st' matPtr ePtr n n es ⋆ R) m' → Q (1#64, ()) m' :=
          fun st' ar' cs' xr P m' hSt' hwfX hm' => by
            obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1
              (by framecalc using hm')
            have hMF := caMatRaw_to_full (m := m') hlen hn hn
              (by framecalc using hmF : (CaMatRaw st' matPtr ePtr n n es ⋆
                (CaCtxFullAt L ctx st' arF cs' ⋆ CaFullAt st' detPtr xr ⋆ R)) m')
            exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
              (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hwfX
              (fun h => by rw [hNotRat] at h; cases h) (fun h => by omega) (fun h => by omega)
              (by framecalc using hMF)
        rw [caTail_bv64_mul_nat hn hn, show BitVec.ofNat 64 (n * n) * 144 =
          BitVec.ofNat 64 (144 * (n * n)) from bv64_mul_144_eq _]
        have halM : ((if (BitVec.ofNat 64 (144 * (n * n))).toNat = 0 then 8
            else (BitVec.ofNat 64 (144 * (n * n))).toNat) + 7) / 8 * 8 = 144 * (n * n) := by
          have hpos : 0 < n * n := Nat.mul_pos (by omega) (by omega)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
        refine wp_ca_arena_alloc_opt (al := 144 * (n * n)) hAlloc har rfl
          (BitVec.ofNat 64 (144 * (n * n))) rfl halM (by framecalc using hCtx0)
          (fun mBuf ar1 m1 har1 hExt1 hm1 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
          (by framecalc using hm1) (fun acc ar2 m2 har2 hExt2 hm2 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
          (by framecalc using hm2) (fun fac ar3 m3 har3 hExt3 hm3 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har3 rfl 144#64 rfl (by decide)
          (by framecalc using hm3) (fun prod ar4 m4 har4 hExt4 hm4 => ?_)
        refine wp_ca_arena_alloc_opt (al := 144) hAlloc har4 rfl 144#64 rfl (by decide)
          (by framecalc using hm4) (fun sw ar5 m5 har5 hExt5 hm5 => ?_)
        have hExt05 := ArenaState.Extends.trans hExt1 (ArenaState.Extends.trans hExt2
          (ArenaState.Extends.trans hExt3 (ArenaState.Extends.trans hExt4 hExt5)))
        have hFailA : Q (0#64, ()) m5 :=
          hFail0 st ar5 cs _ m5 (CaStep.of_arena hst har5 hExt05) (by framecalc using hm5)
        fbranch hm0 hmNz; · exact hFailA
        fbranch ha0 haNz; · exact hFailA
        fbranch hf0 hfNz; · exact hFailA
        fbranch hp0 hpNz; · exact hFailA
        fbranch hs0 hsNz; · exact hFailA
        simp only [show mBuf ≠ 0#64 from hmNz, show acc ≠ 0#64 from haNz,
          show fac ≠ 0#64 from hfNz, show prod ≠ 0#64 from hpNz, show sw ≠ 0#64 from hsNz,
            ↓reduceIte] at hm5
        have hm5Sl := caMatDet_alloc4_slots (m := m5) (by framecalc using hm5)
        let InvCp : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ n * n ∧ ari.Wf ∧ ar.Extends ari
        let MemCp : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
          CaCtxFullAt L ctx st ari cs ⋆ CaFullArrayAt st mBuf (es.take i) ⋆
          region (mBuf + BitVec.ofNat 64 (144 * i)) (144 * (n * n - i)) ⋆
          CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
          CaFullSlot detPtr ⋆ CaMatRaw st matPtr ePtr n n es ⋆ R
        refine wp_while_record (α := Nat × ArenaState)
          (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n * n - s.1) InvCp MemCp emp
          (fun Jc hJc => by
            wp_unfold; refine hJc (0, ar5) m5 ⟨Nat.zero_le _, har5, hExt05⟩ ?_
            dsimp only [MemCp]; simp only
                                  [List.take_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
                                    BitVec.add_zero]
            framecalc using hm5Sl)
          (fun Jc ⟨i, ari⟩ mlc ⟨hiLe, hari, hExtI⟩ hmlc ihc => ?_)
        have hiNat : (BitVec.ofNat 64 i).toNat = i := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
        · have hiLtN : i < n * n := by rw [hiNat, hnnNat] at hiLt; exact hiLt
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          dsimp only [MemCp] at hmlc
          rw [show 144 * (n * n - i) = 144 + 144 * (n * n - (i + 1)) by omega,
            region_split (by omega), bv64_mul_144_succ] at hmlc
          refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
          refine ⟨st, _, hst, by unfold CaHdrSlot; framecalc using hmlc, fun mI hmI => ?_⟩
          dsimp only; wp_unfold
          refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hmI), ?_⟩
          rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
          have hmISl := sep_mono (P' := CaFullSlot (mBuf + BitVec.ofNat 64 (144 * i)))
            (fun _ h => caFullAt_to_caFullSlot (caInitAt_to_rat0 h))
            (by framecalc using hmI : (CaInitAt st (mBuf + BitVec.ofNat 64 (144 * i)) ⋆ _) mI)
          have hUp := caMatDet_unaryPre_mat (m := mI) (by omega : i < es.length)
            (F := CaFullArrayAt st mBuf (es.take i) ⋆
              region (mBuf + BitVec.ofNat 64 (144 * (i + 1))) (144 * (n * n - (i + 1))) ⋆
              CaFullSlot acc ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
              CaFullSlot detPtr ⋆ R) (by framecalc using hmISl)
          refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ari, cs, es[i]'(by omega), _, hst, hari,
            hwfEs _ (List.getElem_mem (l := es) (n := i) (by omega)), hUp,
            fun rcS arS mS hrcS harS hExtS => ?_⟩
          dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
          · subst h1S; fbranch hbadS _hokS; · exact absurd hbadS (by decide)
            wp_unfold; rw [bv64_ofNat_add_one (by omega)]
            refine ihc (i + 1, arS) mS (by omega)
              ⟨by omega, harS, ArenaState.Extends.trans hExtI hExtS⟩ ?_
            dsimp only [MemCp]
            rw [List.take_succ_eq_append_getElem (by omega : i < es.length),
              caFullArrayAt_append_eq, List.length_take_of_le (by omega)]
            simp only [CaFullArrayAt]; framecalc using hmS
          · subst h0S; fbranch _hokS hbadS
            · wp_unfold
              exact hFail0 st arS cs _ mS
                (CaStep.of_arena hst harS (ArenaState.Extends.trans hExtI hExtS))
                (by framecalc using hmS)
            · exact absurd rfl hbadS
        · have hiEq : i = n * n := by rw [hiNat, hnnNat] at hiGe; omega
          subst i; dsimp only [MemCp] at hmlc
          simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hmlc
          rw [show es.take (n * n) = es by rw [← hlen, List.take_length]] at hmlc
          refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
          refine ⟨L, st, ari, cs, _, hst, hari, by framecalc using hmlc,
            fun arO mO harO hExtO hmO => ?_⟩
          dsimp only
          let InvCol : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × List CaElemRef ×
            CaElemRef → Prop :=
            fun ⟨_, col, stc, arc, csc, mEs, accE⟩ =>
              col ≤ n ∧ mEs.length = n * n ∧ CaStep st stc ar arc cs csc ∧
              (∀ e ∈ mEs, CaElemWf csc e) ∧ CaElemWf csc accE ∧ csc.precLim.toNat < 2 ^ 63
          let MemCol : BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × List CaElemRef ×
            CaElemRef → Mem 64 → Prop :=
            fun ⟨_, _, stc, arc, csc, mEs, accE⟩ =>
              CaCtxFullAt L ctx stc arc csc ⋆ CaFullArrayAt stc mBuf mEs ⋆
              CaFullAt stc acc accE ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
              CaFullSlot detPtr ⋆ CaMatRaw stc matPtr ePtr n n es ⋆ R
          refine wp_while_record
            (α :=
              BitVec 64 × Nat × PoolState × ArenaState × CaCtxState × List CaElemRef × CaElemRef)
            (proj := fun s => (s.1, BitVec.ofNat 64 s.2.1, ()))
              (μ := fun s => n - s.2.1) InvCol MemCol emp
            (fun Jcol hJcol => by
              wp_unfold
              exact hJcol (0#64, 0, st, arO, cs, es, .rat 1) mO
                ⟨Nat.zero_le _, hlen,
                  CaStep.of_arena hst harO (ArenaState.Extends.trans hExtI hExtO),
                 hwfEs, trivial, hPL⟩ (by dsimp only [MemCol]; framecalc using hmO))
            (fun Jcol ⟨negSign, col, stc, arc, csc, mEs, accE⟩ mlC
              ⟨hcolLe, hmLen, hStepC, hwfM, hwfAcc, hPLc⟩ hmlC ihCol => ?_)
          have hcolNat : (BitVec.ofNat 64 col).toNat = col := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [Blocks.get]; wp_unfold; fbranch hcolLt hcolGe
          · have hcolLtN : col < n := by rw [hcolNat, hnNat] at hcolLt; exact hcolLt
            refine wp_join_state
              (α := Nat × Nat × PoolState × ArenaState × CaCtxState)
              (proj := fun s => (BitVec.ofNat 64 s.1, BitVec.ofNat 64 s.2.1, ()))
              (fun ⟨piv, _, stP, arP, csP⟩ mP =>
                piv ≤ n ∧ (piv < n → col ≤ piv) ∧ CaStep st stP ar arP cs csP ∧
                csc.Extends csP ∧ stc.Extends stP ∧ csP.precLim.toNat < 2 ^ 63 ∧
                (MemCol (negSign, col, stP, arP, csP, mEs, accE) ⋆ emp) mP)
              (fun _ ⟨piv, _, stP, arP, csP⟩ mP ⟨hpivLe, hpivGe, hStepP, hcsCP, hstCP, hPLp, hmP⟩ =>
                ?_)
              (fun Jbrk hJbrk => ?_)
            · have hwfMP : ∀ e ∈ mEs, CaElemWf csP e := fun e he =>
                caElemWf_mono_ctx hcsCP (hwfM e he)
              have hwfAccP : CaElemWf csP accE := caElemWf_mono_ctx hcsCP hwfAcc
              simp only [Blocks.get]; wp_unfold; fbranch hpivN hpivLt
              · dsimp only [MemCol] at hmP
                refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stP, arP, csP, _, hStepP.1, hStepP.2.2.1, by framecalc using hmP,
                  fun arZ mZ harZ hExtZ hmZ => ?_⟩
                dsimp only; wp_unfold
                exact hWin stP arZ csP (.rat 0) _ mZ
                  (CaStep.trans hStepP (CaStep.of_arena hStepP.1 harZ hExtZ))
                  trivial (by framecalc using hmZ)
              · have hpivLtN : piv < n := by
                  have hne : piv ≠ n := fun h => hpivLt (by rw [h])
                  omega
                refine wp_join_state1 (α := BitVec 64 × ArenaState × List CaElemRef)
                  (proj := fun s => s.1)
                  (fun ⟨ns', arSw, mEsSw⟩ mSw =>
                    mEsSw.length = n * n ∧ arSw.Wf ∧ arP.Extends arSw ∧
                      (∀ e ∈ mEsSw, CaElemWf csP e) ∧
                    (MemCol (ns', col, stP, arSw, csP, mEsSw, accE) ⋆ emp) mSw)
                  (fun _ ⟨ns', arSw, mEsSw⟩ mSw ⟨hmSwLen, harSw, hExtSw, hwfSw, hmSw⟩ => ?_)
                  (fun Jsw hJsw =>
                    caMatDet_swap_rows (acc := acc) (accE := accE) (fac := fac) (prod := prod)
                    Γ hInit hSet hn hcolLtN hpivLtN (hpivGe hpivLtN) hmLen
                    hStepP hwfMP (by dsimp only [MemCol] at hmP; framecalc using hmP) hFail0
                    (fun ns' arSw mEsSw mSw h1 h2 h3 h4 h5 => hJsw (ns', arSw, mEsSw) mSw
                      ⟨h1, h2, h3, h4, by dsimp only [MemCol]; framecalc using h5⟩))
                simp only [Blocks.get]; wp_unfold
                have hStepSw := CaStep.trans hStepP (CaStep.of_arena hStepP.1 harSw hExtSw)
                have hccLt : col * n + col < n * n := by
                  calc col * n + col < col * n + n := by omega
                    _ = (col + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
                rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
                  show BitVec.ofNat 64 (col * n + col) * 144 =
                    BitVec.ofNat 64 (144 * (col * n + col)) from bv64_mul_144_eq _]
                dsimp only [MemCol] at hmSw
                have hMulPre := caMatDet_binPre_self_arr (m := mSw)
                  (by omega : col * n + col < mEsSw.length)
                  (F := CaFullSlot fac ⋆ CaFullSlot prod ⋆ CaFullSlot sw ⋆
                    CaFullSlot detPtr ⋆ CaMatRaw stP matPtr ePtr n n es ⋆ R)
                  (by framecalc using hmSw)
                refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stP, arSw, csP, accE, mEsSw[col * n + col]'(by omega), _,
                  hStepSw.1, hStepSw.2.2.1, hwfAccP,
                  hwfSw _ (List.getElem_mem (l := mEsSw) (n := col * n + col) (by omega)),
                  hMulPre, fun rcM stM arM csM accM mM hrcM hStepM => ?_⟩
                dsimp only; refine ⟨fun h1M hwfAccM _ _ _ _ hmM => ?_, fun h0M hmM => ?_⟩
                · subst h1M; fbranch hbadM _hokM; · exact absurd hbadM (by decide)
                  have hStep0M := CaStep.trans hStepSw hStepM
                  have hPLm : csM.precLim.toNat < 2 ^ 63 := by
                    rw [CaCtxState.Extends.precLim_eq hStepM.2.2.2.2.1]; exact hPLp
                  have hmM' := caMatDet_mono_arr_mat (m := mM) hStepM.2.1 (by framecalc using hmM)
                  exact caMatDet_elim_rows Γ hZero hSub hMul hDiv hIsZero hn hcolLtN hmSwLen hLN
                    hStep0M
                    (fun e he => caElemWf_mono_ctx hStepM.2.2.2.2.1 (hwfSw e he)) hwfAccM hPLm
                    (by framecalc using hmM') hFail0
                    (fun stR arR csR mEsR mlR h1 h2 h3 h4 h5 h6 =>
                      ihCol (ns', col + 1, stR, arR, csR, mEsR, accM) mlR
                      (by dsimp only; omega) ⟨by omega, h1, h2, h3, h4, h5⟩
                        (by dsimp only [MemCol]; framecalc using h6))
                · subst h0M; fbranch _hokM hbadM
                  · wp_unfold
                    have hM :=
                      sep_mono (P' := CaMatRaw stM matPtr ePtr n n es)
                        (fun _ h => CaMatRaw.mono hStepM.2.1 h)
                      (by framecalc using hmM : (CaMatRaw stP matPtr ePtr n n es ⋆ _) mM)
                    exact hFail0 stM arM csM _ mM (CaStep.trans hStepSw hStepM)
                      (by framecalc using hM)
                  · exact absurd rfl hbadM
            · let InvPiv : Nat × PoolState × ArenaState × CaCtxState → Prop :=
                fun ⟨row, stR, arR, csR⟩ =>
                  col ≤ row ∧ row ≤ n ∧ CaStep st stR ar arR cs csR ∧
                  csc.Extends csR ∧ stc.Extends stR ∧ csR.precLim.toNat < 2 ^ 63
              let MemPiv : Nat × PoolState × ArenaState × CaCtxState → Mem 64 → Prop :=
                fun ⟨_, stR, arR, csR⟩ => MemCol (negSign, col, stR, arR, csR, mEs, accE)
              refine wp_while_record (α := Nat × PoolState × ArenaState × CaCtxState)
                (proj := fun s => (BitVec.ofNat 64 s.1, ()))
                  (μ := fun s => n - s.1) InvPiv MemPiv emp
                (fun Jp hJp => by
                  wp_unfold
                  exact hJp (col, stc, arc, csc) mlC
                    ⟨Nat.le_refl _, by omega, hStepC, CaCtxState.Extends.refl csc,
                     PoolState.Extends.refl stc, hPLc⟩ hmlC)
                (fun Jp ⟨row, stR, arR, csR⟩ mlR
                  ⟨hcolLeR, hrowLe, hStepR, hcsCR, hstCR, hPLr⟩ hmlR ihP => ?_)
              have hrowNat : (BitVec.ofNat 64 row).toNat = row := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp only [Blocks.get]; wp_unfold; fbranch hrowLt hrowGe
              · have hrowLtN : row < n := by rw [hrowNat, hnNat] at hrowLt; exact hrowLt
                have hrcIdx : row * n + col < n * n := by
                  calc row * n + col < row * n + n := by omega
                    _ = (row + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
                    _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
                rw [caTail_bv64_mul_add_nat (by omega) hn (by omega),
                  show BitVec.ofNat 64 (row * n + col) * 144 =
                    BitVec.ofNat 64 (144 * (row * n + col)) from bv64_mul_144_eq _]
                dsimp only [MemPiv, MemCol] at hmlR
                have hRdPre : (CaCtxFullAt L ctx stR arR csR ⋆
                    CaReadPre L stR csR (mBuf + BitVec.ofNat 64 (144 * (row * n + col)))
                      (mEs[row * n + col]'(by omega))
                      (CaFullArrayAt stR mBuf mEs ⋆ CaFullAt stR acc accE ⋆ CaFullSlot fac ⋆
                       CaFullSlot prod ⋆ CaFullSlot sw ⋆ CaFullSlot detPtr ⋆
                         CaMatRaw stR matPtr ePtr n n es ⋆ R)) mlR := by
                  obtain ⟨mCtx, mO, hu, hd, hCtx, hO⟩ := sep_iff.mp
                    (by framecalc using hmlR : (CaCtxFullAt L ctx stR arR csR ⋆ _) mlR)
                  exact sep_iff.mpr ⟨mCtx, mO, hu, hd, hCtx,
                    ⟨Or.inl (caFullArrayAt_getElem_reads (by omega) (by framecalc using hO)), by
                        framecalc using hO⟩⟩
                refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stR, arR, csR, mEs[row * n + col]'(by omega), _, hStepR.1, hStepR.2.2.1,
                  caElemWf_mono_ctx hcsCR
                    (hwfM _ (List.getElem_mem (l := mEs) (n := row * n + col) (by omega))),
                  hStepR.2.2.2.2.2.2 hLN, hPLr, hRdPre,
                    fun rcZ stZ arZ csZ mZ hrcZ hStepZ _ _ hmZ => ?_⟩
                dsimp only
                have hmZ' : (MemCol (negSign, col, stZ, arZ, csZ, mEs, accE) ⋆ emp) mZ := by
                  have h1 := caMatDet_mono_arr_mat (m := mZ) hStepZ.2.1 (by framecalc using hmZ)
                  have h2 := sep_mono (P' := CaFullAt stZ acc accE)
                    (fun _ h => CaFullAt.mono hStepZ.2.1 h)
                    (by framecalc using h1 : (CaFullAt stR acc accE ⋆ _) mZ)
                  dsimp only [MemCol]; framecalc using h2
                fbranch hFound hNext
                · exact hJbrk (row, row, stZ, arZ, csZ) mZ
                    ⟨by omega, fun _ => hcolLeR, CaStep.trans hStepR hStepZ,
                     CaCtxState.Extends.trans hcsCR hStepZ.2.2.2.2.1,
                       PoolState.Extends.trans hstCR hStepZ.2.1,
                     by rw [CaCtxState.Extends.precLim_eq hStepZ.2.2.2.2.1]; exact hPLr, hmZ'⟩
                · wp_unfold; rw [bv64_ofNat_add_one (by omega)]
                  exact ihP (row + 1, stZ, arZ, csZ) mZ (by omega)
                    ⟨by omega, by omega, CaStep.trans hStepR hStepZ,
                     CaCtxState.Extends.trans hcsCR hStepZ.2.2.2.2.1,
                       PoolState.Extends.trans hstCR hStepZ.2.1,
                     by rw [CaCtxState.Extends.precLim_eq hStepZ.2.2.2.2.1]; exact hPLr⟩ hmZ'
              · have hrowEq : row = n := by rw [hrowNat, hnNat] at hrowGe; omega
                subst row
                exact hJbrk (n, n, stR, arR, csR) mlR
                  ⟨Nat.le_refl _, fun h =>
                    absurd h (Nat.lt_irrefl _), hStepR, hcsCR, hstCR, hPLr, hmlR⟩
          · have hcolEq : col = n := by rw [hcolNat, hnNat] at hcolGe; omega
            subst col
            refine wp_join0 (fun mF => ∃ stF arF csF accF,
                CaStep st stF ar arF cs csF ∧ CaElemWf csF accF ∧
                (MemCol (negSign, n, stF, arF, csF, mEs, accF) ⋆ emp) mF)
              (fun _ mF ⟨stF, arF, csF, accF, hStepF, hwfAccF, hmF⟩ => by
                simp only [Blocks.get]; dsimp only [MemCol] at hmF
                have hUp := caMatDet_unaryPre_dst (m := mF)
                  (F := CaFullArrayAt stF mBuf mEs ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆
                    CaFullSlot sw ⋆ CaMatRaw stF matPtr ePtr n n es ⋆ R) (by framecalc using hmF)
                refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                refine ⟨L, stF, arF, csF, accF, _, hStepF.1, hStepF.2.2.1, hwfAccF, hUp,
                  fun rcS arS mS hrcS harS hExtS => ?_⟩
                dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
                · subst h1S; wp_unfold
                  exact hWin stF arS csF accF _ mS
                    (CaStep.trans hStepF (CaStep.of_arena hStepF.1 harS hExtS))
                    hwfAccF (by framecalc using hmS)
                · subst h0S; wp_unfold
                  exact hFail0 stF arS csF _ mS
                    (CaStep.trans hStepF (CaStep.of_arena hStepF.1 harS hExtS))
                    (by framecalc using hmS))
              (fun Jneg hJneg => ?_)
            wp_unfold; fbranch hNegNz hNeg0
            · dsimp only [MemCol] at hmlC
              have hNegPre := caMatDet_unaryPre_self (m := mlC)
                (F := CaFullArrayAt stc mBuf mEs ⋆ CaFullSlot fac ⋆ CaFullSlot prod ⋆
                  CaFullSlot sw ⋆ CaFullSlot detPtr ⋆ CaMatRaw stc matPtr ePtr n n es ⋆ R)
                (by framecalc using hmlC)
              refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
              refine ⟨L, stc, arc, csc, accE, _, hStepC.1, hStepC.2.2.1, hwfAcc, hNegPre,
                fun rcN stN arN csN accN mN hrcN hStepN => ?_⟩
              dsimp only; refine ⟨fun h1N hwfN _ _ _ hmN => ?_, fun h0N hmN => ?_⟩
              · subst h1N; fbranch hbadN _hokN; · exact absurd hbadN (by decide)
                have h2 := caMatDet_mono_arr_mat (m := mN) hStepN.2.1 (by framecalc using hmN)
                exact hJneg mN ⟨stN, arN, csN, accN, CaStep.trans hStepC hStepN, hwfN,
                  by dsimp only [MemCol]; framecalc using h2⟩
              · subst h0N; fbranch _hokN hbadN
                · wp_unfold
                  have hM :=
                    sep_mono (P' := CaMatRaw stN matPtr ePtr n n es)
                      (fun _ h => CaMatRaw.mono hStepN.2.1 h)
                    (by framecalc using hmN : (CaMatRaw stc matPtr ePtr n n es ⋆ _) mN)
                  exact hFail0 stN arN csN _ mN (CaStep.trans hStepC hStepN) (by framecalc using hM)
                · exact absurd rfl hbadN
            · exact hJneg mlC ⟨stc, arc, csc, accE, hStepC, hwfAcc, hmlC⟩

#assert_std3 ca_mat_det_wp

end

end LeanQbe.T.Examples.Flint.Proofs
