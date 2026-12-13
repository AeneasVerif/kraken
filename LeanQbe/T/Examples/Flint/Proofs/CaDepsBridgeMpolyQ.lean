/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyModule
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyIdeal
public import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanon
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyAddSub
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyMulDiv
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeMpolyQCanon
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
import LeanQbe.T.Examples.Flint.Proofs.CaMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyDiv
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQCanonHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyQMulDivInv
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Calcium Dependency Bridges for `fmpz_mpoly_q` Arithmetic

Discharges `fmpz_mpoly_q_{mul,div,addsub,add,sub}` for `CaDeps.caDepsSpecs` (`<= std3`, `0` `sorry`,
`set_option framecalc.check true`).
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

@[expose] public section

/-- `Reads`-mode contract for `fmpz_mpoly_q_addsub` (`isSub = 0` add, `isSub = 1` sub). -/
def fmpzMpolyQAddsubReadsSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, res, a, b, isSub, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzMpolyQ)
      (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧ A.num.nvars = B.num.nvars ∧ (CaPolyCtxPtrs ctx pool arena st ar ⋆
       FmpzMpolyQSlot res ⋆
       (fun mR => FmpzMpolyQReads st mR a A ∧ FmpzMpolyQReads st mR b B ∧ R mR)) m ∧
      let op := if isSub = 0#64 then CComplex.cAdd else CComplex.cSub
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (resQ : FmpzMpolyQ) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
        (rc = 1#64 → resQ.num.nvars = A.num.nvars →
          (∀ v, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC B.den v ≠ (0, 0) →
            evalMpolyC resQ.den v ≠ (0, 0) ∧
            caComplexDiv (evalMpolyC resQ.num v) (evalMpolyC resQ.den v) =
              op (caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v))
                 (caComplexDiv (evalMpolyC B.num v) (evalMpolyC B.den v))) →
          (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' res resQ ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot res ⋆ R) m' →
          Q (0#64, ()) m')

end

public section

/-! ## 1. Reusable `FmpzMpolyQReads`, Temp-Retirement & `q_zero` Helpers -/

private theorem fmpzMpolyReads_mono_st {st st' : PoolState} {m : Mem 64} {p : BitVec 64}
    {P : FmpzMpoly} (hExt : st.Extends st') (h : FmpzMpolyReads st m p P) :
    FmpzMpolyReads st' m p P := by
  rcases h with ⟨ms, hsub, ha⟩; exact ⟨ms, hsub, FmpzMpolyAt.mono hExt ha⟩

private theorem fmpzMpolyReads_of_memSub {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64}
    {P : FmpzMpoly} (hsub : memSub m1 m2) (h : FmpzMpolyReads st m1 p P) :
    FmpzMpolyReads st m2 p P := by
  rcases h with ⟨ms, hs, ha⟩; exact ⟨ms, memSub_trans hs hsub, ha⟩

private theorem fmpzMpolyQReads_mono_st {st st' : PoolState} {m : Mem 64} {p : BitVec 64}
    {Q : FmpzMpolyQ} (hExt : st.Extends st') (h : FmpzMpolyQReads st m p Q) :
    FmpzMpolyQReads st' m p Q :=
  ⟨h.1, fmpzMpolyReads_mono_st hExt h.2.1, fmpzMpolyReads_mono_st hExt h.2.2⟩

private theorem fmpzMpolyQReads_nvars_lt {st : PoolState} {m : Mem 64} {p : BitVec 64}
    {Q : FmpzMpolyQ} (h : FmpzMpolyQReads st m p Q) :
    4 * Q.num.nvars < 2 ^ 64 ∧ Q.num.nvars < 2 ^ 64 := by
  have h1 := fmpzMpolyReads_nvars_lt_of_ne_nil h.1.2.2.2.1 h.2.2
  rw [← h.1.1] at h1; exact h1

private theorem fmpzMpolySlot_ne_reads_q {st : PoolState} {p q : BitVec 64} {A : FmpzMpoly}
    {mR0 m : Mem 64} {F : Mem 64 → Prop}
    (hRa : FmpzMpolyReads st mR0 q A) (hm : (FmpzMpolySlot p ⋆ Eq mR0 ⋆ F) m) : p ≠ q := by
  rcases sep_iff.mp (by framecalc using hm : (Eq mR0 ⋆ (FmpzMpolySlot p ⋆ F)) m)
    with ⟨mR, mO, hu, hd, rfl, hO⟩
  rcases sep_iff.mp hO with ⟨mSl, mF, huO, _, hSl, _⟩
  rcases hRa with ⟨mSub, hsub, hAt⟩
  obtain ⟨mRest, huSub, _⟩ := memSub_split hsub
  have hSlAt : (FmpzMpolySlot p ⋆ FmpzMpolyAt st q A) (mSl.union mSub) := by
    refine sep_iff.mpr ⟨mSl, mSub, rfl, ?_, hSl, hAt⟩
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [inter_eq, mem_inter_iff] at hk
    have h1 : k ∈ mO := by rw [← huO, union_eq, mem_union_iff]; exact Or.inl hk.1
    have h2 : k ∈ mR0 := by rw [huSub, union_eq, mem_union_iff]; exact Or.inl hk.2
    have h3 : k ∈ mR0.inter mO := by rw [inter_eq, mem_inter_iff]; exact ⟨h2, h1⟩
    rw [hd] at h3; exact Std.ExtHashMap.not_mem_empty h3
  exact fmpzMpolySlot_at_ne (R := emp) (m := mSl.union mSub) (by rw [sep_emp]; exact hSlAt)

private theorem sep_eq_mR0_restore {P R : Mem 64 → Prop} {mR0 m : Mem 64}
    (hR : R mR0) (hm : (P ⋆ Eq mR0) m) : (P ⋆ R) m :=
  sep_mono_r (fun _ heq => heq ▸ hR) hm

private theorem ca_retire_withDom {ctx pool arena : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P : Mem 64 → Prop} {d : BitVec 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : ar.Wf) (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom P d ⋆ F) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaPolyCtxPtrs ctx pool arena st ar' ⋆ F) m := by
  have h0 : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P d ⋆ F) m := hm
  have hU := mpolyCtxPtrs_unpack (m := m) (by framecalc using h0)
  have hD := withDom_sep_to_memDom (by framecalc using hU : (WithDom P d ⋆ _) m)
  have hA := arena_absorb_memDom (by framecalc using hD : (FlintArenaAt arena ar ⋆ MemDom d ⋆ _) m)
  have hC := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m) (by framecalc using hA)
  exact ⟨ar.retire d, ArenaState.Wf.retire hwf, ArenaState.Extends.retire _ _, hC⟩

private theorem ca_retire_two_withDom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P1 P2 : Mem 64 → Prop} {d1 d2 : BitVec 64 → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} (hwf : ar.Wf)
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ F) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧
      (CaPolyCtxPtrs ctx pool arena st ar' ⋆ F) m := by
  obtain ⟨ar1, hwf1, hExt1, hm1⟩ := ca_retire_withDom hwf (by
    change (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ (WithDom P2 d2 ⋆ F)) m
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆ F) m := hm
    framecalc using h)
  obtain ⟨ar2, hwf2, hExt2, hm2⟩ := ca_retire_withDom hwf1 (by
    change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom P2 d2 ⋆ F) m
    have h : (MpolyCtxPtrs ctx pool arena st ar1 ⋆ (WithDom P2 d2 ⋆ F)) m := hm1
    framecalc using h)
  exact ⟨ar2, hwf2, ArenaState.Extends.trans hExt1 hExt2, hm2⟩

private theorem cMul_zero_pair (z : CComplex) : CComplex.cMul z (0, 0) = (0, 0) :=
  CComplex.cMul_zero z

private theorem ca_q_zero_fast_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    {ctx pool arena resPtr : BitVec 64} {st : PoolState} {ar : ArenaState} {nv : Nat}
    {mR0 m : Mem 64} {R : Mem 64 → Prop}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hnvLt : nv < 2 ^ 64) (hR : R mR0)
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m)
    (hQ : ∀ (rc : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → ar'.Wf → ar.Extends ar' →
      (rc = 1#64 → (CaPolyCtxPtrs ctx pool arena st ar' ⋆
        FmpzMpolyQAt st resPtr ⟨mpolyZero nv, mpolyOne nv⟩ ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st ar' ⋆
        FmpzMpolyQSlot resPtr ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.group (sig := [[]])
        (fun _ => Blocks.cons (fun _ =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_zero"
            (Arg.var arena, Arg.var resPtr, ()) fun p =>
          Expr.ret (Arg.var p.fst, ())) Blocks.nil)
        (fun Js =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var resPtr, Arg.imm 32, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
            (Arg.var ld, Arg.var (BitVec.ofNat 64 nv), ())) fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var resPtr, Arg.imm 32, ())) fun p =>
             Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 nv)) (Arg.var p.fst)
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var resPtr, Arg.imm 24, ())) fun p =>
                Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst)
                  (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var resPtr, Arg.imm 16, ())) fun p =>
                   Expr.store (t := i64) (Arg.imm 0) (Arg.var p.fst) (Expr.jump Js.fst ()))))
            (Expr.jump Js.fst ()))) m := by
  have hm0 : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := hm
  have hUnp := mpolyCtxPtrs_unpack (m := m) (by framecalc using hm0)
  have hSp : (FmpzMpolySlot resPtr ⋆
      (FmpzMpolySlot (resPtr + 40#64) ⋆ FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0)) m := by
    unfold FmpzMpolyQSlot at hUnp; framecalc using hUnp
  rcases sep_iff.mp hSp with ⟨mRN, mRest, huRN, hdRN, hSlN, hRest⟩
  obtain ⟨alRN, hCapRN⟩ := hSlN
  obtain ⟨nvRN, hNvRN⟩ := fmpzMpolySlotCap_to_nv hCapRN
  let dRN : BitVec 64 → Prop := fun k => k ∈ mRN
  have hWdN : (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv resPtr nvRN alRN) dRN ⋆
      (FmpzMpolySlot (resPtr + 40#64) ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       BiPool.At pool st ⋆ Eq mR0)) m := by
    have h1 : (WithDom (FmpzMpolySlotCapNv resPtr nvRN alRN) dRN ⋆
        (FmpzMpolySlot (resPtr + 40#64) ⋆ FlintArenaAt arena ar ⋆ cell64 ctx pool ⋆
         cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0)) m :=
      sep_iff.mpr ⟨mRN, mRest, huRN, hdRN, ⟨hNvRN, fun _ => Iff.rfl⟩, hRest⟩
    framecalc using h1
  obtain ⟨hnvRLt, hldNvR, hSameR, hDiffR⟩ := fmpzMpolySlotCapNv_align_nvars hwfAr hnvLt hWdN
  have hnvNat : (BitVec.ofNat 64 nv).toNat = nv := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  have hnvRNat : (BitVec.ofNat 64 nvRN).toNat = nvRN := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvRLt]
  refine wp_join0 (fun m1 =>
      ∃ (ar1 : ArenaState) (al1 : Nat),
        ar1.Wf ∧ ar.Extends ar1 ∧
        (FlintArenaAt arena ar1 ⋆ FmpzMpolyQSlotNv resPtr nv ⋆
         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0) m1)
    (fun _ m1 ⟨ar1, _, hwf1, hExt1, hm1⟩ => by
      wp_unfold
      rcases sep_iff.mp (by framecalc using hm1 :
          (FmpzMpolyQSlotNv resPtr nv ⋆
            (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             BiPool.At pool st ⋆ Eq mR0)) m1)
        with ⟨mX, mXRest, huX, hdX, hX, hXRest⟩
      let dX : BitVec 64 → Prop := fun k => k ∈ mX
      have hm1W : (FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolyQSlotNv resPtr nv) dX ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0)) m1 := by
        have h1 : (WithDom (FmpzMpolyQSlotNv resPtr nv) dX ⋆
            (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
             BiPool.At pool st ⋆ Eq mR0)) m1 :=
          sep_iff.mpr ⟨mX, mXRest, huX, hdX, ⟨hX, fun _ => Iff.rfl⟩, hXRest⟩
        framecalc using h1
      refine wp_call_spec hQZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar1, nv, dX, _, hwfSt, hwf1, hm1W, ?_⟩
      dsimp only; intro rc ar2 dX2 m2 hrc hwf2 hExt12 _
      have hExt02 := ArenaState.Extends.trans hExt1 hExt12
      refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
      · subst h1
        have hDrop := sep_mono (P' := FmpzMpolyQAt st resPtr ⟨mpolyZero nv, mpolyOne nv⟩)
          (fun _ hw => hw.1) (by framecalc using hm2 :
            (WithDom (FmpzMpolyQAt st resPtr ⟨mpolyZero nv, mpolyOne nv⟩) dX2 ⋆ _) m2)
        have hC := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using hDrop)
        have hFin := sep_eq_mR0_restore hR (by framecalc using hC :
          ((MpolyCtxPtrs ctx pool arena st ar2 ⋆
            FmpzMpolyQAt st resPtr ⟨mpolyZero nv, mpolyOne nv⟩) ⋆ Eq mR0) m2)
        exact (hQ 1#64 ar2 m2 (Or.inr rfl) hwf2 hExt02).1 rfl
          (by change (MpolyCtxPtrs ctx pool arena st ar2 ⋆ _ ⋆ R) m2; framecalc using hFin)
      · subst h0
        have hDrop := sep_mono (P' := FmpzMpolyQSlot resPtr) (fun _ hw => hw.1)
          (by framecalc using hm2 : (WithDom (FmpzMpolyQSlot resPtr) dX2 ⋆ _) m2)
        have hC := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using hDrop)
        have hFin := sep_eq_mR0_restore hR (by framecalc using hC :
          ((MpolyCtxPtrs ctx pool arena st ar2 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
        exact (hQ 0#64 ar2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl
          (by change (MpolyCtxPtrs ctx pool arena st ar2 ⋆ _ ⋆ R) m2; framecalc using hFin))
    (fun J1 hJ1 => ?_)
  wp_unfold; refine ⟨BitVec.ofNat 64 nvRN, hldNvR, ?_⟩
  fbranch hnvNe hnvEq
  · have hneNat : nvRN ≠ nv := fun h => hnvNe (by rw [h])
    obtain ⟨hs0, hs1, hs2, ar1, d1, hwf1, hExt1, _, hm1⟩ := hDiffR hneNat
    let m2 := storeMem (storeMem (storeMem m i64 (resPtr + 32#64) (BitVec.ofNat 64 nv))
      i64 (resPtr + 24#64) 0#64) i64 (resPtr + 16#64) 0#64
    have hQSl : (FlintArenaAt arena ar1 ⋆ FmpzMpolyQSlotNv resPtr nv ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0) m2 := by
      have h1 := sep_mono (P' := FmpzMpolySlotNv resPtr nv) (fun _ hw => ⟨0, hw.1⟩)
        (by dsimp only [m2]; framecalc using hm1 :
          (WithDom (FmpzMpolySlotCapNv resPtr nv 0) d1 ⋆ _) m2)
      unfold FmpzMpolyQSlotNv; framecalc using h1
    exact ⟨hs0, hs1, hs2, hJ1 m2 ⟨ar1, 0, hwf1, hExt1, hQSl⟩⟩
  · have heqNat : nvRN = nv := by
      have := congrArg BitVec.toNat hnvEq; rw [hnvRNat, hnvNat] at this; exact this
    have hmSame := hSameR heqNat
    have hQSl : (FlintArenaAt arena ar ⋆ FmpzMpolyQSlotNv resPtr nv ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ Eq mR0) m := by
      have h1 := sep_mono (P' := FmpzMpolySlotNv resPtr nv) (fun _ hw => ⟨alRN, hw.1⟩)
        (by framecalc using hmSame : (WithDom (FmpzMpolySlotCapNv resPtr nv alRN) dRN ⋆ _) m)
      unfold FmpzMpolyQSlotNv; framecalc using h1
    exact hJ1 m ⟨ar, alRN, hwfAr, ArenaState.Extends.refl ar, hQSl⟩

private theorem ca_q_canon_set_tail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec)
    {ctx pool arena resPtr outPtr : BitVec 64} {st st1 : PoolState} {ar ar1 : ArenaState}
    {OutRaw : FmpzMpolyQ} {dOut : BitVec 64 → Prop} {mR0 m1 : Mem 64} {R : Mem 64 → Prop}
    (hwfSt1 : st1.Wf) (hExtSt : st.Extends st1) (hwfAr1 : ar1.Wf) (hExtAr : ar.Extends ar1)
    (hR : R mR0)
    (hm1 : (CaPolyCtxPtrs ctx pool arena st1 ar1 ⋆
      WithDom (FmpzMpolyQRawAt st1 outPtr OutRaw) dOut ⋆
      FmpzMpolyQSlot resPtr ⋆ Eq mR0) m1)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Xc : FmpzMpolyQ) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → mpolyQEvalRel Xc OutRaw →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' resPtr Xc ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_canonicalise"
        (Arg.var ctx, Arg.var outPtr, ()) fun p =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
         (Arg.var p.fst, Arg.imm 0, ())) fun p =>
       Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
         (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_q_set"
           (Arg.var arena, Arg.var resPtr, Arg.var outPtr, ()) fun p =>
          Expr.ret (Arg.var p.fst, ()))) m1 := by
  have hm0 : (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆
      WithDom (FmpzMpolyQRawAt st1 outPtr OutRaw) dOut ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m1 := hm1
  rcases sep_iff.mp (by framecalc using hm0 :
      (WithDom (FmpzMpolyQRawAt st1 outPtr OutRaw) dOut ⋆
        (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m1)
    with ⟨mOut, mRest, huO, hdO, ⟨hRawO, hdOutO⟩, hRest⟩
  have hPreC : (CaPolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpzMpolyQRawAt st1 outPtr OutRaw ⋆
      (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m1 := by
    have h1 : (FmpzMpolyQRawAt st1 outPtr OutRaw ⋆
        (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m1 :=
      sep_iff.mpr ⟨mOut, mRest, huO, hdO, hRawO, hRest⟩
    change (MpolyCtxPtrs ctx pool arena st1 ar1 ⋆ FmpzMpolyQRawAt st1 outPtr OutRaw ⋆ _) m1
    framecalc using h1
  refine wp_call_spec hQCanon ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st1, ar1, OutRaw, FmpzMpolyQSlot resPtr ⋆ Eq mR0, hwfSt1, hwfAr1, hPreC, ?_⟩
  dsimp only; intro rc st2 ar2 Xc m2 _ ⟨hwfSt2, hExt12, hwfAr2, hExtAr12⟩
  have hExtSt02 := PoolState.Extends.trans hExtSt hExt12
  have hExtAr02 := ArenaState.Extends.trans hExtAr hExtAr12
  refine ⟨fun h1 hnvN hnvD hVal hPole hm2 => ?_, fun h0 hm2 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm2' : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQAt st2 outPtr Xc ⋆
        FmpzMpolyQSlot resPtr ⋆ Eq mR0) m2 := by
      have h : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQAt st2 outPtr Xc ⋆
        (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2 := hm2
      framecalc using h
    rcases sep_iff.mp (by framecalc using hm2' :
        (FmpzMpolyQSlot resPtr ⋆ (FmpzMpolyQAt st2 outPtr Xc ⋆
          (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ Eq mR0))) m2)
      with ⟨mRes, mO1, huR, hdR, hSlR, hO1⟩
    rcases sep_iff.mp hO1 with ⟨mOut2, mO2, huO2, hdO2, hAtO2, hO2⟩
    let dRes : BitVec 64 → Prop := fun k => k ∈ mRes
    let dOut2 : BitVec 64 → Prop := fun k => k ∈ mOut2
    have hWd2 : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
        WithDom (FmpzMpolyQAt st2 outPtr Xc) dOut2 ⋆ Eq mR0) m2 := by
      have h1 : (WithDom (FmpzMpolyQSlot resPtr) dRes ⋆
          (WithDom (FmpzMpolyQAt st2 outPtr Xc) dOut2 ⋆
           (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ Eq mR0))) m2 :=
        sep_iff.mpr ⟨mRes, mO1, huR, hdR, ⟨hSlR, fun _ => Iff.rfl⟩,
          sep_iff.mpr ⟨mOut2, mO2, huO2, hdO2, ⟨hAtO2, fun _ => Iff.rfl⟩, hO2⟩⟩
      framecalc using h1
    have hNeRO : resPtr ≠ outPtr := by
      have h0 := sep_mono (P := FmpzMpolyQAt st2 outPtr Xc)
        (P' := FmpzMpolyAt st2 outPtr Xc.num ⋆ FmpzMpolyAt st2 (outPtr + 40#64) Xc.den)
        (fun _ h => h.2) (by framecalc using hm2' : (FmpzMpolyQAt st2 outPtr Xc ⋆ _) m2)
      have hSlAt : (FmpzMpolySlot resPtr ⋆ FmpzMpolyAt st2 outPtr Xc.num ⋆
          (FmpzMpolySlot (resPtr + 40#64) ⋆ FmpzMpolyAt st2 (outPtr + 40#64) Xc.den ⋆
           MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ Eq mR0)) m2 := by
        unfold FmpzMpolyQSlot at h0; framecalc using h0
      exact fmpzMpolySlot_at_ne (m := m2) hSlAt
    have hUnp2 := mpolyCtxPtrs_unpack (m := m2) (by framecalc using hWd2)
    have hSetPre : (FlintArenaAt arena ar2 ⋆
        FmpzMpolyQUnaryPre st2 resPtr outPtr Xc dRes dOut2 ⋆
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st2 ⋆ Eq mR0)) m2 := by
      unfold FmpzMpolyQUnaryPre; simp only [hNeRO, ↓reduceIte]; framecalc using hUnp2
    refine wp_call_spec hQSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, ar2, Xc, dRes, dOut2, _, hwfSt2, hwfAr2, hSetPre, ?_⟩
    dsimp only; intro rcS ar3 dRes3 m3 _ hwfAr3 hExt23 _
    have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExt23
    refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
    · subst h1
      unfold FmpzMpolyQUnaryPost FmpzMpolyQUnaryRest at hm3; simp only [hNeRO, ↓reduceIte] at hm3
      have hC3 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m3) (by framecalc using hm3)
      obtain ⟨ar4, hwfAr4, hExt34, hm4⟩ := ca_retire_withDom hwfAr3 (by
        change (MpolyCtxPtrs ctx pool arena st2 ar3 ⋆ WithDom (FmpzMpolyQAt st2 outPtr Xc) dOut2 ⋆
          (WithDom (FmpzMpolyQAt st2 resPtr Xc) dRes3 ⋆ Eq mR0)) m3
        framecalc using hC3)
      have hDrop := sep_mono (P' := FmpzMpolyQAt st2 resPtr Xc) (fun _ hw => hw.1)
        (by framecalc using hm4 : (WithDom (FmpzMpolyQAt st2 resPtr Xc) dRes3 ⋆ _) m3)
      have hFin := sep_eq_mR0_restore hR (by framecalc using hDrop :
        ((CaPolyCtxPtrs ctx pool arena st2 ar4 ⋆ FmpzMpolyQAt st2 resPtr Xc) ⋆ Eq mR0) m3)
      exact (hQ 1#64 st2 ar4 Xc m3 (Or.inr rfl)
        ⟨hwfSt2, hExtSt02, hwfAr4, ArenaState.Extends.trans hExtAr03 hExt34⟩).1 rfl
        ⟨hnvN, hnvD, hVal, hPole⟩ (by framecalc using hFin)
    · subst h0
      unfold FmpzMpolyQUnaryFail FmpzMpolyQUnaryRest at hm3; simp only [hNeRO, ↓reduceIte] at hm3
      have hC3 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m3) (by framecalc using hm3)
      obtain ⟨ar4, hwfAr4, hExt34, hm4⟩ := ca_retire_withDom hwfAr3 (by
        change (MpolyCtxPtrs ctx pool arena st2 ar3 ⋆ WithDom (FmpzMpolyQAt st2 outPtr Xc) dOut2 ⋆
          (WithDom (FmpzMpolyQSlot resPtr) dRes3 ⋆ Eq mR0)) m3
        framecalc using hC3)
      have hDrop := sep_mono (P' := FmpzMpolyQSlot resPtr) (fun _ hw => hw.1)
        (by framecalc using hm4 : (WithDom (FmpzMpolyQSlot resPtr) dRes3 ⋆ _) m3)
      have hFin := sep_eq_mR0_restore hR (by framecalc using hDrop :
        ((CaPolyCtxPtrs ctx pool arena st2 ar4 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m3)
      exact (hQ 0#64 st2 ar4 OutRaw m3 (Or.inl rfl)
        ⟨hwfSt2, hExtSt02, hwfAr4, ArenaState.Extends.trans hExtAr03 hExt34⟩).2 rfl
        (by framecalc using hFin)
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm2' : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQSlot outPtr ⋆
        FmpzMpolyQSlot resPtr ⋆ Eq mR0) m2 := by
      have h : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQSlot outPtr ⋆
        (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2 := hm2
      framecalc using h
    rcases sep_iff.mp (by framecalc using hm2' :
        (FmpzMpolyQSlot outPtr ⋆ (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆
          FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2)
      with ⟨mO2, mRest2, hu2, hd2, hSlO2, hRest2⟩
    let dOut2 : BitVec 64 → Prop := fun k => k ∈ mO2
    have hWdO : (CaPolyCtxPtrs ctx pool arena st2 ar2 ⋆ WithDom (FmpzMpolyQSlot outPtr) dOut2 ⋆
        (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2 := by
      have h1 : (WithDom (FmpzMpolyQSlot outPtr) dOut2 ⋆
          (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2 :=
        sep_iff.mpr ⟨mO2, mRest2, hu2, hd2, ⟨hSlO2, fun _ => Iff.rfl⟩, hRest2⟩
      change (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ WithDom (FmpzMpolyQSlot outPtr) dOut2 ⋆ _) m2
      framecalc using h1
    obtain ⟨ar3, hwfAr3, hExt23, hm3⟩ := ca_retire_withDom hwfAr2 hWdO
    have hFin := sep_eq_mR0_restore hR (by framecalc using hm3 :
      ((CaPolyCtxPtrs ctx pool arena st2 ar3 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
    exact (hQ 0#64 st2 ar3 OutRaw m2 (Or.inl rfl)
      ⟨hwfSt2, hExtSt02, hwfAr3, ArenaState.Extends.trans hExtAr02 hExt23⟩).2 rfl
      (by framecalc using hFin)

/-! ## 2. `fmpz_mpoly_q_mul` (`41`) & `fmpz_mpoly_q_div` (`43`) WP Proofs -/

private theorem ca_q_muldiv_core_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec)
    {ctx pool arena resPtr p1 p2 q1 q2 : BitVec 64} {st : PoolState} {ar : ArenaState}
    {P1 P2 Q1 Q2 : FmpzMpoly} {mR0 m : Mem 64} {R : Mem 64 → Prop}
    (hwfSt : st.Wf) (hwfAr : ar.Wf) (hnvLt : P1.nvars < 2 ^ 64)
    (h12 : P1.nvars = P2.nvars) (hq1 : Q1.nvars = P1.nvars) (hq2 : Q2.nvars = P1.nvars)
    (hQ1Ne : Q1.terms ≠ []) (hQ2Ne : Q2.terms ≠ [])
    (hP1 : FmpzMpolyReads st mR0 p1 P1) (hP2 : FmpzMpolyReads st mR0 p2 P2)
    (hQ1 : FmpzMpolyReads st mR0 q1 Q1) (hQ2 : FmpzMpolyReads st mR0 q2 Q2)
    (hR : R mR0)
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Xc : FmpzMpolyQ) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → CaPolyStep st st' ar ar' →
      (rc = 1#64 → mpolyQEvalRel Xc ⟨mpolyMul P1 P2, mpolyMul Q1 Q2⟩ →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQAt st' resPtr Xc ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆ R) m' →
        Q (0#64, ()) m')) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_alloc_temp"
        (Arg.var arena, Arg.var (BitVec.ofNat 64 P1.nvars), ()) fun p =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
         (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
       Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
         (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
           (Arg.var ctx, Arg.var p.fst, Arg.var p1, Arg.var p2, ()) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_2.fst, Arg.imm 0, ())) fun p_3 =>
          Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.imm 40, ())) fun p_4 =>
             Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
               (Arg.var ctx, Arg.var p_4.fst, Arg.var q1, Arg.var q2, ()) fun p_5 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
               (Arg.var p_5.fst, Arg.imm 0, ())) fun p_6 =>
             Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0, ()))
               (Expr.call (as := [i64, i64]) (bs := [i64]) "fmpz_mpoly_q_canonicalise"
                 (Arg.var ctx, Arg.var p.fst, ()) fun p_7 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var p_7.fst, Arg.imm 0, ())) fun p_8 =>
                Expr.jnz (Arg.var p_8.fst) (Expr.ret (Arg.imm 0, ()))
                  (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_q_set"
                    (Arg.var arena, Arg.var resPtr, Arg.var p.fst, ()) fun p_9 =>
                   Expr.ret (Arg.var p_9.fst, ())))))) m := by
  have hm0 : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := hm
  have hUnp0 := mpolyCtxPtrs_unpack (m := m) (by framecalc using hm0)
  have hnvNat : (BitVec.ofNat 64 P1.nvars).toNat = P1.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvLt]
  refine wp_call_spec hQAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, _, hwfAr, by framecalc using hUnp0, ?_⟩
  dsimp only; intro out ar1 dOut m1 hwf1 hExt01
  refine ⟨fun h0 _ hm1 => ?_, fun hnz _ hm1 => ?_⟩
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
    have hFin := sep_eq_mR0_restore hR (by framecalc using hC1 :
      ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m1)
    exact (hQ 0#64 st ar1 ⟨P1, Q1⟩ m1 (Or.inl rfl)
      ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt01⟩).2 rfl
      (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin)
  · wp_unfold; refine ⟨fun h => absurd h hnz, fun _ => ?_⟩
    rw [hnvNat] at hm1
    obtain ⟨dON, dOD, hdOEq, hSpO⟩ := fmpzMpolyQEmptySlotNv_split
      (by framecalc using hm1 : (WithDom (FmpzMpolyQEmptySlotNv out P1.nvars) dOut ⋆ _) m1)
    have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hSpO)
    have hSlN := withDom_mono_pred (P' := FmpzMpolySlot out)
      (fun _ hs => fmpzMpolySlotCap_to_slot hs)
      (by framecalc using hC1 : (WithDom (FmpzMpolySlotCap out 0) dON ⋆ _) m1)
    have hSlD := withDom_mono_pred (P' := FmpzMpolySlot (out + 40#64))
      (fun _ hs => fmpzMpolySlotCap_to_slot hs)
      (by framecalc using hSlN : (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆ _) m1)
    have hNeO1 : out ≠ p1 := fmpzMpolySlot_ne_reads_q (m := m1) hP1 (by
      have h := sep_mono (P' := FmpzMpolySlot out) (fun _ hw => hw.1)
        (by framecalc using hSlD : (WithDom (FmpzMpolySlot out) dON ⋆ _) m1)
      framecalc using h)
    let Fr1 : Mem 64 → Prop := WithDom (FmpzMpolySlot (out + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr
    have hPre1 : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
        WithDom (if out = p1 then FmpzMpolyAt st out P1 else FmpzMpolySlot out) dON ⋆
        (fun mR => (out ≠ p1 → FmpzMpolyReads st mR p1 P1) ∧ FmpzMpolyReads st mR p2 P2 ∧
          (Fr1 ⋆ Eq mR0) mR)) m1 := by
      simp only [hNeO1, ↓reduceIte]
      have h0 : ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom (FmpzMpolySlot out) dON) ⋆
          (Fr1 ⋆ Eq mR0)) m1 := by dsimp only [Fr1]; framecalc using hSlD
      exact sep_mono_r (fun mR hmR =>
        ⟨fun _ => by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                     exact fmpzMpolyReads_of_memSub memSub_union_right hP1,
         by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
            exact fmpzMpolyReads_of_memSub memSub_union_right hP2, hmR⟩) h0
    refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st, ar1, P1, P2, dON, Fr1 ⋆ Eq mR0, hwfSt, hwf1, hnvLt, h12, hPre1, ?_⟩
    dsimp only; intro rc1 st2 ar2 dON2 m2 _ ⟨hwfSt2, hExtSt02, hwfAr2, hExtAr12⟩ _
    have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
    refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      dsimp only [Fr1] at hm2
      have hQ1s := fmpzMpolyReads_mono_st hExtSt02 hQ1
      have hQ2s := fmpzMpolyReads_mono_st hExtSt02 hQ2
      have hNeO2 : out + 40#64 ≠ q1 := fmpzMpolySlot_ne_reads_q (m := m2) hQ1s (by
        have h := sep_mono (P' := FmpzMpolySlot (out + 40#64)) (fun _ hw => hw.1)
          (by framecalc using hm2 : (WithDom (FmpzMpolySlot (out + 40#64)) dOD ⋆ _) m2)
        framecalc using h)
      let Fr2 : Mem 64 → Prop := WithDom (FmpzMpolyAt st2 out (mpolyMul P1 P2)) dON2 ⋆
        FmpzMpolyQSlot resPtr
      have hPre2 : (CaPolyCtxPtrs ctx pool arena st2 ar2 ⋆
          WithDom (if out + 40#64 = q1 then FmpzMpolyAt st2 (out + 40#64) Q1
            else FmpzMpolySlot (out + 40#64)) dOD ⋆
          (fun mR => (out + 40#64 ≠ q1 → FmpzMpolyReads st2 mR q1 Q1) ∧
            FmpzMpolyReads st2 mR q2 Q2 ∧ (Fr2 ⋆ Eq mR0) mR)) m2 := by
        simp only [hNeO2, ↓reduceIte]
        have h0 : ((CaPolyCtxPtrs ctx pool arena st2 ar2 ⋆
            WithDom (FmpzMpolySlot (out + 40#64)) dOD) ⋆ (Fr2 ⋆ Eq mR0)) m2 := by
          dsimp only [Fr2]; framecalc using hm2
        exact sep_mono_r (fun mR hmR =>
          ⟨fun _ => by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                       exact fmpzMpolyReads_of_memSub memSub_union_right hQ1s,
           by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
              exact fmpzMpolyReads_of_memSub memSub_union_right hQ2s, hmR⟩) h0
      refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨pool, arena, st2, ar2, Q1, Q2, dOD, Fr2 ⋆ Eq mR0, hwfSt2, hwfAr2,
        by rw [hq1]; exact hnvLt, by omega, hPre2, ?_⟩
      dsimp only; intro rc2 st3 ar3 dOD3 m3 _ ⟨hwfSt3, hExtSt23, hwfAr3, hExtAr23⟩ _
      have hExtSt03 := PoolState.Extends.trans hExtSt02 hExtSt23
      have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
      refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        dsimp only [Fr2] at hm3
        have hN3 := withDom_mono_pred (fun _ ha => FmpzMpolyAt.mono hExtSt23 ha)
          (by framecalc using hm3 :
            (WithDom (FmpzMpolyAt st2 out (mpolyMul P1 P2)) dON2 ⋆ _) m3)
        have hM3 := withDom_sep_merge (by framecalc using hN3 :
          (WithDom (FmpzMpolyAt st3 out (mpolyMul P1 P2)) dON2 ⋆
           WithDom (FmpzMpolyAt st3 (out + 40#64) (mpolyMul Q1 Q2)) dOD3 ⋆ _) m3)
        have hcanQ1 := (fmpzMpolyReads_unpack hQ1).1
        have hcanQ2 := (fmpzMpolyReads_unpack hQ2).1
        have hDenNe : (mpolyMul Q1 Q2).terms ≠ [] :=
          mpolyMul_ne_zero hcanQ1 hcanQ2 (by omega) hQ1Ne hQ2Ne
        have hRaw3 := withDom_mono_pred
          (P' := FmpzMpolyQRawAt st3 out ⟨mpolyMul P1 P2, mpolyMul Q1 Q2⟩)
          (fun _ h => ⟨by simp [mpolyMul, mpolyCanon, hq1], hDenNe, h⟩) hM3
        exact ca_q_canon_set_tail_wp hQCanon hQSet hwfSt3 hExtSt03 hwfAr3 hExtAr03 hR
          (by framecalc using hRaw3) hQ
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        dsimp only [Fr2] at hm3
        obtain ⟨ar4, hwfAr4, hExt34, hm4⟩ := ca_retire_two_withDom hwfAr3 (by
          framecalc using hm3 : (CaPolyCtxPtrs ctx pool arena st3 ar3 ⋆
            WithDom (FmpzMpolyAt st2 out (mpolyMul P1 P2)) dON2 ⋆
            WithDom (FmpzMpolySlot (out + 40#64)) dOD3 ⋆ (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m3)
        have hFin := sep_eq_mR0_restore hR (by framecalc using hm4 :
          ((CaPolyCtxPtrs ctx pool arena st3 ar4 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m3)
        exact (hQ 0#64 st3 ar4 ⟨P1, Q1⟩ m3 (Or.inl rfl)
          ⟨hwfSt3, hExtSt03, hwfAr4, ArenaState.Extends.trans hExtAr03 hExt34⟩).2 rfl
          (by framecalc using hFin)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      dsimp only [Fr1] at hm2
      obtain ⟨ar3, hwfAr3, hExt23, hm3⟩ := ca_retire_two_withDom hwfAr2 (by
        framecalc using hm2 : (CaPolyCtxPtrs ctx pool arena st2 ar2 ⋆
          WithDom (FmpzMpolySlot out) dON2 ⋆ WithDom (FmpzMpolySlot (out + 40#64)) dOD ⋆
          (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2)
      have hFin := sep_eq_mR0_restore hR (by framecalc using hm3 :
        ((CaPolyCtxPtrs ctx pool arena st2 ar3 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
      exact (hQ 0#64 st2 ar3 ⟨P1, Q1⟩ m2 (Or.inl rfl)
        ⟨hwfSt2, hExtSt02, hwfAr3, ArenaState.Extends.trans hExtAr02 hExt23⟩).2 rfl
        (by framecalc using hFin)

/-- Calcium-dependency WP proof for `fmpz_mpoly_q_mul` (`Reads` mode, pole-preserving). -/
theorem fmpz_mpoly_q_mul_ca_wp (Γ : Env)
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQMulSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_mul.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq,
    hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mMut, mR0, hu0, hd0, hMut, hRaQ, hRbQ, hR0⟩
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := by
    have h1 : ((MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mMut, mR0, hu0, hd0, hMut, rfl⟩
    change (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m
    framecalc using h1
  have hcanA := hRaQ.1; have hcanB := hRbQ.1
  have hnvA : A.num.nvars < 2 ^ 64 := (fmpzMpolyQReads_nvars_lt hRaQ).2
  obtain ⟨_, _, hANLt, _, _, _, _, _, _, _, hldAN0, hldNvA0, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.1
  obtain ⟨_, _, hADLt, _, _, _, _, _, _, _, hldAD0, _, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.2
  obtain ⟨_, _, hBNLt, _, _, _, _, _, _, _, hldBN0, hldNvB0, _, _⟩ := fmpzMpolyReads_unpack hRbQ.2.1
  obtain ⟨_, _, hBDLt, _, _, _, _, _, _, _, hldBD0, _, _, _⟩ := fmpzMpolyReads_unpack hRbQ.2.2
  have hUnp0 := mpolyCtxPtrs_unpack (m := m) (by
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := hmEq
    framecalc using h)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hUnp0)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (by framecalc using hUnp0)
  have hldNvB := loadVal_of_sep_eq_right (m := m) hldNvB0 (by framecalc using hUnp0)
  have hldAN := loadVal_of_sep_eq_right (m := m) hldAN0 (by framecalc using hUnp0)
  have hldBN := loadVal_of_sep_eq_right (m := m) hldBN0 (by framecalc using hUnp0)
  have hp56a : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp56b : bPtr + 40#64 + 16#64 = bPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hldAD : loadVal m i64 (aPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) := by
    rw [← hp56a]; exact loadVal_of_sep_eq_right (m := m) hldAD0 (by framecalc using hUnp0)
  have hldBD : loadVal m i64 (bPtr + 56#64) = some (BitVec.ofNat 64 B.den.terms.length) := by
    rw [← hp56b]; exact loadVal_of_sep_eq_right (m := m) hldBD0 (by framecalc using hUnp0)
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hBDNe0 : BitVec.ofNat 64 B.den.terms.length ≠ 0#64 := fun h => hcanB.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  dsimp only [Func.wp, fmpz_mpoly_q_mul, fmpz_mpoly_q_mul_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, BitVec.ofNat 64 B.num.nvars, hldNvB,
    fun h => absurd (by rw [hnvEq]) h, fun _ =>
    ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, fun h => absurd h hADNe0, fun _ =>
    ⟨BitVec.ofNat 64 B.den.terms.length, hldBD, fun h => absurd h hBDNe0, fun _ =>
    ⟨arena, hldAr, BitVec.ofNat 64 A.num.nvars, hldNvA, ?_⟩⟩⟩⟩
  refine wp_join0_same (A.num.terms = [] ∨ B.num.terms = []) (fun _ hZ => ?_) (fun Jz hJz => ?_)
  · simp only [Blocks.get]
    exact ca_q_zero_fast_wp hQZero hwfSt hwfAr hnvA hR0 hmEq (fun rc ar' m' hrc hwf' hExt' =>
      ⟨fun h1 hm' => (hQ 1#64 st ar' ⟨mpolyZero A.num.nvars, mpolyOne A.num.nvars⟩ m' (Or.inr rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf', hExt'⟩).1 rfl rfl
          (fun v _ _ => by
            have hOneNz : ((1 : CReal), (0 : CReal)) ≠ (0, 0) :=
              fun h => CReal.one_ne_zero (congrArg Prod.fst h)
            refine ⟨by rw [evalMpolyC_one]; exact hOneNz, ?_⟩
            rw [evalMpolyC_zero, cComplex_cDiv_zero_left]
            rcases hZ with hA0 | hB0
            · have h : evalMpolyC A.num v = (0, 0) := by unfold evalMpolyC; rw [hA0]; rfl
              rw [h, cComplex_cDiv_zero_left, zero_cMul_pair]
            · have h : evalMpolyC B.num v = (0, 0) := by unfold evalMpolyC; rw [hB0]; rfl
              rw [h, cComplex_cDiv_zero_left, cMul_zero_pair])
          (fun v hANv _ hBNv _ => by
            rcases hZ with hA0 | hB0
            · exact absurd (by unfold evalMpolyC; rw [hA0]; rfl) hANv
            · exact absurd (by unfold evalMpolyC; rw [hB0]; rfl) hBNv) hm',
       fun h0 hm' => (hQ 0#64 st ar' A m' (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf', hExt'⟩).2 rfl hm'⟩)
  · refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
    fbranch hA0 hANz
    · exact hJz (Or.inl (List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hA0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)))
    · refine ⟨BitVec.ofNat 64 B.num.terms.length, hldBN, ?_⟩
      fbranch hB0 hBNz
      · exact hJz (Or.inr (List.eq_nil_of_length_eq_zero (by
          have := congrArg BitVec.toNat hB0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)))
      · exact ca_q_muldiv_core_wp hQAlloc hMulReads hQCanon hQSet hwfSt hwfAr hnvA hnvEq
          hcanA.1.symm (hcanB.1.symm.trans hnvEq.symm) hcanA.2.2.2.1 hcanB.2.2.2.1
          hRaQ.2.1 hRbQ.2.1 hRaQ.2.2 hRbQ.2.2 hR0 hmEq
          (fun rc st' ar' Xc m' hrc hStep =>
            ⟨fun h1 hRel hm' => by
              have hMulN := fun v => evalMpolyC_mul (fun t ht => (hcanA.2.1.1 t ht).2)
                (fun t ht => (hcanB.2.1.1 t ht).2.trans hnvEq.symm) v
              have hMulD := fun v => evalMpolyC_mul (fun t ht => (hcanA.2.2.1.1 t ht).2)
                (fun t ht => (hcanB.2.2.1.1 t ht).2.trans (by rw [← hcanB.1, ← hnvEq, hcanA.1])) v
              exact (hQ 1#64 st' ar' Xc m' (Or.inr rfl) hStep).1 rfl hRel.1
                (fun v hADv hBDv => by
                  have hDnz : evalMpolyC (mpolyMul A.den B.den) v ≠ (0, 0) := by
                    rw [hMulD v]; intro h; rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
                    · exact hADv h1
                    · exact hBDv h2
                  obtain ⟨hXcD, hEq⟩ := hRel.2.2.1 v hDnz
                  refine ⟨hXcD, ?_⟩
                  rw [hEq, hMulN v, hMulD v, cComplex_cMul_cDiv_cMul hADv hBDv])
                (fun v hANv hADv hBNv hBDv => by
                  have hNnz : evalMpolyC (mpolyMul A.num B.num) v ≠ (0, 0) := by
                    rw [hMulN v]; intro h; rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
                    · exact hANv h1
                    · exact hBNv h2
                  have hDz : evalMpolyC (mpolyMul A.den B.den) v = (0, 0) := by
                    rw [hMulD v, hBDv, cMul_zero_pair]
                  exact hRel.2.2.2 v hNnz hDz) hm',
             fun h0 hm' => (hQ 0#64 st' ar' A m' (Or.inl rfl) hStep).2 rfl hm'⟩)

/-- Calcium-dependency WP proof for `fmpz_mpoly_q_div` (`Reads` mode). -/
theorem fmpz_mpoly_q_div_ca_wp (Γ : Env)
    (hQZero : Γ.Has "fmpz_mpoly_q_zero" fmpzMpolyQZeroSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQDivSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_div.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq,
    hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mMut, mR0, hu0, hd0, hMut, hRaQ, hRbQ, hR0⟩
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := by
    have h1 : ((MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mMut, mR0, hu0, hd0, hMut, rfl⟩
    change (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m
    framecalc using h1
  have hcanA := hRaQ.1; have hcanB := hRbQ.1
  have hnvA : A.num.nvars < 2 ^ 64 := (fmpzMpolyQReads_nvars_lt hRaQ).2
  obtain ⟨_, _, hANLt, _, _, _, _, _, _, _, hldAN0, hldNvA0, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.1
  obtain ⟨_, _, hADLt, _, _, _, _, _, _, _, hldAD0, _, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.2
  obtain ⟨_, _, hBNLt, _, _, _, _, _, _, _, hldBN0, hldNvB0, _, _⟩ := fmpzMpolyReads_unpack hRbQ.2.1
  obtain ⟨_, _, hBDLt, _, _, _, _, _, _, _, hldBD0, _, _, _⟩ := fmpzMpolyReads_unpack hRbQ.2.2
  have hUnp0 := mpolyCtxPtrs_unpack (m := m) (by
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := hmEq
    framecalc using h)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hUnp0)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (by framecalc using hUnp0)
  have hldNvB := loadVal_of_sep_eq_right (m := m) hldNvB0 (by framecalc using hUnp0)
  have hldAN := loadVal_of_sep_eq_right (m := m) hldAN0 (by framecalc using hUnp0)
  have hldBN := loadVal_of_sep_eq_right (m := m) hldBN0 (by framecalc using hUnp0)
  have hp56a : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp56b : bPtr + 40#64 + 16#64 = bPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hldAD : loadVal m i64 (aPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) := by
    rw [← hp56a]; exact loadVal_of_sep_eq_right (m := m) hldAD0 (by framecalc using hUnp0)
  have hldBD : loadVal m i64 (bPtr + 56#64) = some (BitVec.ofNat 64 B.den.terms.length) := by
    rw [← hp56b]; exact loadVal_of_sep_eq_right (m := m) hldBD0 (by framecalc using hUnp0)
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hBDNe0 : BitVec.ofNat 64 B.den.terms.length ≠ 0#64 := fun h => hcanB.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  dsimp only [Func.wp, fmpz_mpoly_q_div, fmpz_mpoly_q_div_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, BitVec.ofNat 64 B.num.nvars, hldNvB,
    fun h => absurd (by rw [hnvEq]) h, fun _ =>
    ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, fun h => absurd h hADNe0, fun _ =>
    ⟨BitVec.ofNat 64 B.den.terms.length, hldBD, fun h => absurd h hBDNe0, fun _ =>
    ⟨BitVec.ofNat 64 B.num.terms.length, hldBN, ?_⟩⟩⟩⟩
  fbranch hB0 hBNz
  · have hFin := sep_eq_mR0_restore hR0 (by framecalc using hmEq :
      ((CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m)
    exact (hQ 0#64 st ar A m (Or.inl rfl)
      ⟨hwfSt, PoolState.Extends.refl st, hwfAr, ArenaState.Extends.refl ar⟩).2 rfl
      (by framecalc using hFin)
  · have hBNe : B.num.terms ≠ [] := fun h => hBNz (by rw [h]; rfl)
    refine ⟨arena, hldAr, BitVec.ofNat 64 A.num.nvars, hldNvA,
      BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
    fbranch hA0 hANz
    · have hANil : A.num.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hA0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
      exact ca_q_zero_fast_wp hQZero hwfSt hwfAr hnvA hR0 hmEq (fun rc ar' m' hrc hwf' hExt' =>
        ⟨fun h1 hm' => (hQ 1#64 st ar' ⟨mpolyZero A.num.nvars, mpolyOne A.num.nvars⟩ m' (Or.inr rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwf', hExt'⟩).1 rfl rfl
            (fun v _ _ _ => by
              have hOneNz : ((1 : CReal), (0 : CReal)) ≠ (0, 0) :=
                fun h => CReal.one_ne_zero (congrArg Prod.fst h)
              have hAz : evalMpolyC A.num v = (0, 0) := by unfold evalMpolyC; rw [hANil]; rfl
              refine ⟨by rw [evalMpolyC_one]; exact hOneNz, ?_⟩
              rw [evalMpolyC_zero, hAz, cComplex_cDiv_zero_left, cComplex_cDiv_zero_left,
                cComplex_cDiv_zero_left]) hm',
         fun h0 hm' => (hQ 0#64 st ar' A m' (Or.inl rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwf', hExt'⟩).2 rfl hm'⟩)
    · exact ca_q_muldiv_core_wp hQAlloc hMulReads hQCanon hQSet hwfSt hwfAr hnvA
        (hnvEq.trans hcanB.1) hcanA.1.symm hnvEq.symm hcanA.2.2.2.1 hBNe
        hRaQ.2.1 hRbQ.2.2 hRaQ.2.2 hRbQ.2.1 hR0 hmEq
        (fun rc st' ar' Xc m' hrc hStep =>
          ⟨fun h1 hRel hm' => by
            have hMulN := fun v => evalMpolyC_mul (fun t ht => (hcanA.2.1.1 t ht).2)
              (fun t ht => (hcanB.2.2.1.1 t ht).2.trans (hcanB.1.symm.trans hnvEq.symm)) v
            have hMulD := fun v => evalMpolyC_mul (fun t ht => (hcanA.2.2.1.1 t ht).2)
              (fun t ht => (hcanB.2.1.1 t ht).2.trans (hnvEq.symm.trans hcanA.1)) v
            exact (hQ 1#64 st' ar' Xc m' (Or.inr rfl) hStep).1 rfl hRel.1
              (fun v hADv hBDv hBNv => by
                have hDnz : evalMpolyC (mpolyMul A.den B.num) v ≠ (0, 0) := by
                  rw [hMulD v]; intro h; rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
                  · exact hADv h1
                  · exact hBNv h2
                obtain ⟨hXcD, hEq⟩ := hRel.2.2.1 v hDnz
                refine ⟨hXcD, ?_⟩
                rw [hEq, hMulN v, hMulD v, ← cComplex_cMul_cDiv_cMul hADv hBNv,
                  ← cComplex_cInv_cDiv hBNv hBDv]
                rfl) hm',
           fun h0 hm' => (hQ 0#64 st' ar' A m' (Or.inl rfl) hStep).2 rfl hm'⟩)

/-! ## 4. `fmpz_mpoly_q_addsub` (`38`), `fmpz_mpoly_q_add` (`39`), `fmpz_mpoly_q_sub` (`40`) -/

private def QAddsubRawOk (A B : FmpzMpolyQ) (isSub : BitVec 64) (OutRaw : FmpzMpolyQ) : Prop :=
  OutRaw.num.nvars = A.num.nvars ∧ OutRaw.den.nvars = A.num.nvars ∧
  ∀ v : Nat → CComplex, evalMpolyC A.den v ≠ (0, 0) → evalMpolyC B.den v ≠ (0, 0) →
    evalMpolyC OutRaw.den v ≠ (0, 0) ∧
    caComplexDiv (evalMpolyC OutRaw.num v) (evalMpolyC OutRaw.den v) =
      (if isSub = 0#64 then CComplex.cAdd else CComplex.cSub)
        (caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v))
        (caComplexDiv (evalMpolyC B.num v) (evalMpolyC B.den v))

private theorem cComplex_cDiv_addsub_same {a b d : CComplex} (isSub : BitVec 64) :
    caComplexDiv (if isSub = 0#64 then CComplex.cAdd a b else CComplex.cSub a b) d =
      (if isSub = 0#64 then CComplex.cAdd else CComplex.cSub)
        (caComplexDiv a d) (caComplexDiv b d) := by
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, caComplexDiv_eq]; exact CComplex.cAdd_cMul _ _ _
  · simp only [hs, ↓reduceIte, caComplexDiv_eq]; exact CComplex.cSub_cMul _ _ _

private theorem qAddsubRawOk_same_den {A B : FmpzMpolyQ} {isSub : BitVec 64}
    (hcanA : mpolyQIsCanonical A) (hEq : A.den = B.den) :
    QAddsubRawOk A B isSub
      ⟨if isSub = 0#64 then mpolyAdd A.num B.num else mpolySub A.num B.num, A.den⟩ := by
  refine ⟨by by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyCanon],
    hcanA.1.symm, fun v hADv _ => ⟨hADv, ?_⟩⟩
  rw [← hEq]
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, evalMpolyC_add]
    exact cComplex_cDiv_addsub_same (isSub := 0#64)
  · simp only [hs, ↓reduceIte, evalMpolyC_sub]
    have h := cComplex_cDiv_addsub_same (a := evalMpolyC A.num v) (b := evalMpolyC B.num v)
      (d := evalMpolyC A.den v) (isSub := isSub)
    simpa [hs] using h

private theorem qAddsubRawOk_div_left {A B : FmpzMpolyQ} {Q1 : FmpzMpoly} {isSub : BitVec 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B) (hcanQ1 : mpolyIsCanonical Q1)
    (hnvEq : A.num.nvars = B.num.nvars) (hQ1Nv : Q1.nvars = B.den.nvars)
    (hMul : mpolyMul Q1 A.den = B.den) :
    QAddsubRawOk A B isSub
      ⟨if isSub = 0#64 then mpolyAdd (mpolyMul A.num Q1) B.num
        else mpolySub (mpolyMul A.num Q1) B.num, B.den⟩ := by
  refine ⟨by by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyMul, mpolyCanon],
    hcanB.1.symm.trans hnvEq.symm, fun v hADv hBDv => ⟨hBDv, ?_⟩⟩
  have hBdEq : evalMpolyC B.den v = CComplex.cMul (evalMpolyC Q1 v) (evalMpolyC A.den v) := by
    rw [← hMul, evalMpolyC_mul (fun t ht => (hcanQ1.1 t ht).2)
      (fun t ht => (hcanA.2.2.1.1 t ht).2.trans (hcanA.1.symm.trans (hnvEq.trans (hcanB.1.trans
        hQ1Nv.symm))))]
  have hQ1Nz : evalMpolyC Q1 v ≠ (0, 0) := fun h =>
    hBDv (by rw [hBdEq, h, zero_cMul_pair])
  have hAnQ1 : evalMpolyC (mpolyMul A.num Q1) v =
      CComplex.cMul (evalMpolyC A.num v) (evalMpolyC Q1 v) :=
    evalMpolyC_mul (fun t ht => (hcanA.2.1.1 t ht).2)
      (fun t ht => (hcanQ1.1 t ht).2.trans (hQ1Nv.trans (hcanB.1.symm.trans hnvEq.symm))) v
  have hFrac : caComplexDiv (evalMpolyC (mpolyMul A.num Q1) v) (evalMpolyC B.den v) =
      caComplexDiv (evalMpolyC A.num v) (evalMpolyC A.den v) := by
    rw [hAnQ1, hBdEq, CComplex.cMul_comm (evalMpolyC Q1 v), cComplex_cDiv_cancel_right hADv hQ1Nz]
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, evalMpolyC_add]
    have h := cComplex_cDiv_addsub_same (a := evalMpolyC (mpolyMul A.num Q1) v)
      (b := evalMpolyC B.num v) (d := evalMpolyC B.den v) (isSub := 0#64)
    simp only [↓reduceIte] at h; rw [h, hFrac]
  · simp only [hs, ↓reduceIte, evalMpolyC_sub]
    have h := cComplex_cDiv_addsub_same (a := evalMpolyC (mpolyMul A.num Q1) v)
      (b := evalMpolyC B.num v) (d := evalMpolyC B.den v) (isSub := isSub)
    simp only [hs, ↓reduceIte] at h; rw [h, hFrac]

private theorem qAddsubRawOk_div_right {A B : FmpzMpolyQ} {Q2 : FmpzMpoly} {isSub : BitVec 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B) (hcanQ2 : mpolyIsCanonical Q2)
    (hnvEq : A.num.nvars = B.num.nvars) (hQ2Nv : Q2.nvars = A.den.nvars)
    (hMul : mpolyMul Q2 B.den = A.den) :
    QAddsubRawOk A B isSub
      ⟨if isSub = 0#64 then mpolyAdd A.num (mpolyMul B.num Q2)
        else mpolySub A.num (mpolyMul B.num Q2), A.den⟩ := by
  refine ⟨by by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyCanon],
    hcanA.1.symm, fun v hADv hBDv => ⟨hADv, ?_⟩⟩
  have hAdEq : evalMpolyC A.den v = CComplex.cMul (evalMpolyC Q2 v) (evalMpolyC B.den v) := by
    rw [← hMul, evalMpolyC_mul (fun t ht => (hcanQ2.1 t ht).2)
      (fun t ht => (hcanB.2.2.1.1 t ht).2.trans (hcanB.1.symm.trans (hnvEq.symm.trans
        (hcanA.1.trans hQ2Nv.symm))))]
  have hQ2Nz : evalMpolyC Q2 v ≠ (0, 0) := fun h =>
    hADv (by rw [hAdEq, h, zero_cMul_pair])
  have hBnQ2 : evalMpolyC (mpolyMul B.num Q2) v =
      CComplex.cMul (evalMpolyC B.num v) (evalMpolyC Q2 v) :=
    evalMpolyC_mul (fun t ht => (hcanB.2.1.1 t ht).2)
      (fun t ht => (hcanQ2.1 t ht).2.trans (hQ2Nv.trans (hcanA.1.symm.trans hnvEq))) v
  have hFrac : caComplexDiv (evalMpolyC (mpolyMul B.num Q2) v) (evalMpolyC A.den v) =
      caComplexDiv (evalMpolyC B.num v) (evalMpolyC B.den v) := by
    rw [hBnQ2, hAdEq, CComplex.cMul_comm (evalMpolyC Q2 v), cComplex_cDiv_cancel_right hBDv hQ2Nz]
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, evalMpolyC_add]
    have h := cComplex_cDiv_addsub_same (a := evalMpolyC A.num v)
      (b := evalMpolyC (mpolyMul B.num Q2) v) (d := evalMpolyC A.den v) (isSub := 0#64)
    simp only [↓reduceIte] at h; rw [h, hFrac]
  · simp only [hs, ↓reduceIte, evalMpolyC_sub]
    have h := cComplex_cDiv_addsub_same (a := evalMpolyC A.num v)
      (b := evalMpolyC (mpolyMul B.num Q2) v) (d := evalMpolyC A.den v) (isSub := isSub)
    simp only [hs, ↓reduceIte] at h; rw [h, hFrac]

private theorem qAddsubRawOk_general {A B : FmpzMpolyQ} {isSub : BitVec 64}
    (hcanA : mpolyQIsCanonical A) (hcanB : mpolyQIsCanonical B)
    (hnvEq : A.num.nvars = B.num.nvars) :
    QAddsubRawOk A B isSub
      ⟨if isSub = 0#64 then mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den)
        else mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den), mpolyMul A.den B.den⟩ := by
  refine ⟨by by_cases hs : isSub = 0#64 <;> simp [hs, mpolyAdd, mpolySub, mpolyMul, mpolyCanon],
    by simp [mpolyMul, mpolyCanon, hcanA.1], fun v hADv hBDv => ?_⟩
  have hD : evalMpolyC (mpolyMul A.den B.den) v =
      CComplex.cMul (evalMpolyC A.den v) (evalMpolyC B.den v) :=
    evalMpolyC_mul (fun t ht => (hcanA.2.2.1.1 t ht).2)
      (fun t ht => (hcanB.2.2.1.1 t ht).2.trans (hcanB.1.symm.trans (hnvEq.symm.trans hcanA.1))) v
  have hN1 : evalMpolyC (mpolyMul A.num B.den) v =
      CComplex.cMul (evalMpolyC A.num v) (evalMpolyC B.den v) :=
    evalMpolyC_mul (fun t ht => (hcanA.2.1.1 t ht).2)
      (fun t ht => (hcanB.2.2.1.1 t ht).2.trans (hcanB.1.symm.trans hnvEq.symm)) v
  have hN2 : evalMpolyC (mpolyMul B.num A.den) v =
      CComplex.cMul (evalMpolyC B.num v) (evalMpolyC A.den v) :=
    evalMpolyC_mul (fun t ht => (hcanB.2.1.1 t ht).2)
      (fun t ht => (hcanA.2.2.1.1 t ht).2.trans (hcanA.1.symm.trans hnvEq)) v
  have hDnz : evalMpolyC (mpolyMul A.den B.den) v ≠ (0, 0) := by
    rw [hD]; intro h; rcases CComplex.cMul_eq_zero_iff.mp h with h1 | h2
    · exact hADv h1
    · exact hBDv h2
  refine ⟨hDnz, ?_⟩
  by_cases hs : isSub = 0#64
  · simp only [hs, ↓reduceIte, evalMpolyC_add, hN1, hN2, hD]
    exact (cComplex_cDiv_add_cDiv hADv hBDv).symm
  · simp only [hs, ↓reduceIte, evalMpolyC_sub, hN1, hN2, hD]
    exact (cComplex_cDiv_sub_cDiv hADv hBDv).symm

private theorem fmpzMpolyReads_of_withDom_sep {st : PoolState} {p : BitVec 64} {P : FmpzMpoly}
    {d : BitVec 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAt st p P) d ⋆ F) m) : FmpzMpolyReads st m p P := by
  rcases sep_iff.mp hm with ⟨m1, m2, rfl, hd, ⟨hAt, _⟩, _⟩
  exact ⟨m1, memSub_union_left hd, hAt⟩

private theorem withDom_slot_ne_withDom_at {st : PoolState} {p q : BitVec 64} {P : FmpzMpoly}
    {dp dq : BitVec 64 → Prop} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlot p) dp ⋆ WithDom (FmpzMpolyAt st q P) dq ⋆ F) m) : p ≠ q := by
  have h1 := sep_mono (P' := FmpzMpolySlot p) (fun _ hw => hw.1)
    (by framecalc using hm : (WithDom (FmpzMpolySlot p) dp ⋆ _) m)
  have h2 := sep_mono (P' := FmpzMpolyAt st q P) (fun _ hw => hw.1)
    (by framecalc using h1 : (WithDom (FmpzMpolyAt st q P) dq ⋆ _) m)
  exact fmpzMpolySlot_at_ne (m := m) (by framecalc using h2)

private theorem ca_retire_four_withDom {ctx pool arena : BitVec 64} {st : PoolState}
    {ar : ArenaState} {P1 P2 P3 P4 : Mem 64 → Prop} {d1 d2 d3 d4 : BitVec 64 → Prop}
    {F : Mem 64 → Prop} {m : Mem 64} (hwf : ar.Wf)
    (hm : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ F) m) :
    ∃ ar' : ArenaState, ar'.Wf ∧ ar.Extends ar' ∧ (CaPolyCtxPtrs ctx pool arena st ar' ⋆ F) m := by
  obtain ⟨ar1, hwf1, hExt1, hm1⟩ := ca_retire_two_withDom hwf (by
    change (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      (WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ F)) m
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ F) m := hm
    framecalc using h)
  obtain ⟨ar2, hwf2, hExt2, hm2⟩ := ca_retire_two_withDom hwf1 (by
    change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ F) m
    have h : (MpolyCtxPtrs ctx pool arena st ar1 ⋆ (WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ F)) m := hm1
    framecalc using h)
  exact ⟨ar2, hwf2, ArenaState.Extends.trans hExt1 hExt2, hm2⟩

private theorem ca_q_addsub_finish_t12 {ctx pool arena resPtr outPtr : BitVec 64}
    {st stR : PoolState} {ar arR : ArenaState} {A B OutRaw : FmpzMpolyQ} {isSub : BitVec 64}
    {P1 P2 : Mem 64 → Prop} {d1 d2 dON dOD : BitVec 64 → Prop} {mR0 mR : Mem 64}
    (hwfSR : stR.Wf) (hExtSR : st.Extends stR) (hwfAR : arR.Wf) (hExtAR : ar.Extends arR)
    (hRawOk : QAddsubRawOk A B isSub OutRaw) (hDenNe : OutRaw.den.terms ≠ [])
    (hmR : (CaPolyCtxPtrs ctx pool arena stR arR ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom (FmpzMpolyAt stR outPtr OutRaw.num) dON ⋆
      WithDom (FmpzMpolyAt stR (outPtr + 40#64) OutRaw.den) dOD ⋆
      FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR) :
    ∃ (st1 : PoolState) (ar1 : ArenaState) (OutR : FmpzMpolyQ) (dOut : BitVec 64 → Prop),
      st1.Wf ∧ st.Extends st1 ∧ ar1.Wf ∧ ar.Extends ar1 ∧ QAddsubRawOk A B isSub OutR ∧
      (CaPolyCtxPtrs ctx pool arena st1 ar1 ⋆ WithDom (FmpzMpolyQRawAt st1 outPtr OutR) dOut ⋆
       FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR := by
  obtain ⟨ar1, hwf1, hExt1, hm1⟩ := ca_retire_two_withDom hwfAR (by
    change (MpolyCtxPtrs ctx pool arena stR arR ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      (WithDom (FmpzMpolyAt stR outPtr OutRaw.num) dON ⋆
       WithDom (FmpzMpolyAt stR (outPtr + 40#64) OutRaw.den) dOD ⋆
       FmpzMpolyQSlot resPtr ⋆ Eq mR0)) mR
    have h : (MpolyCtxPtrs ctx pool arena stR arR ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
      WithDom (FmpzMpolyAt stR outPtr OutRaw.num) dON ⋆
      WithDom (FmpzMpolyAt stR (outPtr + 40#64) OutRaw.den) dOD ⋆
      FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR := hmR
    framecalc using h)
  have hM := withDom_sep_merge (by
    have h : (MpolyCtxPtrs ctx pool arena stR ar1 ⋆
      (WithDom (FmpzMpolyAt stR outPtr OutRaw.num) dON ⋆
       WithDom (FmpzMpolyAt stR (outPtr + 40#64) OutRaw.den) dOD ⋆
       FmpzMpolyQSlot resPtr ⋆ Eq mR0)) mR := hm1
    framecalc using h :
    (WithDom (FmpzMpolyAt stR outPtr OutRaw.num) dON ⋆
     WithDom (FmpzMpolyAt stR (outPtr + 40#64) OutRaw.den) dOD ⋆ _) mR)
  have hRaw := withDom_mono_pred (P' := FmpzMpolyQRawAt stR outPtr OutRaw)
    (fun _ h => ⟨hRawOk.1.trans hRawOk.2.1.symm, hDenNe, h⟩) hM
  exact ⟨stR, ar1, OutRaw, fun k => dON k ∨ dOD k, hwfSR, hExtSR, hwf1,
    ArenaState.Extends.trans hExtAR hExt1, hRawOk,
    by change (MpolyCtxPtrs ctx pool arena stR ar1 ⋆ _ ⋆ _ ⋆ _) mR; framecalc using hRaw⟩

private theorem ca_q_addsub_opt2_fail {ctx pool arena resPtr outPtr t1 t2 : BitVec 64}
    {st : PoolState} {ar ar2 : ArenaState} {P1 P2 : Mem 64 → Prop}
    {dT1 dT2 dON dOD : BitVec 64 → Prop} {mR0 m2 : Mem 64} {R : Mem 64 → Prop} {Q : Post [i64]}
    (_hwfSt : st.Wf) (hwf2 : ar2.Wf) (hExt02 : ar.Extends ar2) (hR0 : R mR0)
    (hm2 : (CaPolyCtxPtrs ctx pool arena st ar2 ⋆ OptDom t1 P1 dT1 ⋆ OptDom t2 P2 dT2 ⋆
      WithDom (FmpzMpolySlot outPtr) dON ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
      FmpzMpolyQSlot resPtr ⋆ Eq mR0) m2)
    (hQ0 : ∀ (ar' : ArenaState), ar'.Wf → ar.Extends ar' →
      (CaPolyCtxPtrs ctx pool arena st ar' ⋆ FmpzMpolyQSlot resPtr ⋆ R) m2 → Q (0#64, ()) m2) :
    Q (0#64, ()) m2 := by
  have h0 : (MpolyCtxPtrs ctx pool arena st ar2 ⋆ OptDom t1 P1 dT1 ⋆ OptDom t2 P2 dT2 ⋆
      WithDom (FmpzMpolySlot outPtr) dON ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
      FmpzMpolyQSlot resPtr ⋆ Eq mR0) m2 := hm2
  have hU := mpolyCtxPtrs_unpack (m := m2) (by framecalc using h0)
  have h1 := optDom_sep_to_memDom (by framecalc using hU : (OptDom t1 P1 dT1 ⋆ _) m2)
  have h2 := optDom_sep_to_memDom (by framecalc using h1 : (OptDom t2 P2 dT2 ⋆ _) m2)
  have h3 := withDom_sep_to_memDom (by framecalc using h2 :
    (WithDom (FmpzMpolySlot outPtr) dON ⋆ _) m2)
  have h4 := withDom_sep_to_memDom (by framecalc using h3 :
    (WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ _) m2)
  have ha1 := arena_absorb_memDom (by framecalc using h4 :
    (FlintArenaAt arena ar2 ⋆ MemDom dT1 ⋆ _) m2)
  have ha2 := arena_absorb_memDom (by framecalc using ha1 :
    (FlintArenaAt arena _ ⋆ MemDom dT2 ⋆ _) m2)
  have ha3 := arena_absorb_memDom (by framecalc using ha2 :
    (FlintArenaAt arena _ ⋆ MemDom dON ⋆ _) m2)
  have ha4 := arena_absorb_memDom (by framecalc using ha3 :
    (FlintArenaAt arena _ ⋆ MemDom dOD ⋆ _) m2)
  have hC := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m2) (by framecalc using ha4)
  have hFin := sep_eq_mR0_restore hR0 (by framecalc using hC :
    ((MpolyCtxPtrs ctx pool arena st _ ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
  exact hQ0 _ (ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
      (ArenaState.Wf.retire hwf2))))
    (ArenaState.Extends.trans hExt02 (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
      (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
        (ArenaState.Extends.trans (ArenaState.Extends.retire _ _)
          (ArenaState.Extends.retire _ _)))))
    (by change (MpolyCtxPtrs ctx pool arena st _ ⋆ _ ⋆ R) m2; framecalc using hFin)

private theorem ca_q_addsub_try1_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hAddsubReads : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    {ctx pool arena resPtr aPtr bPtr isSub outPtr t1 t2 : BitVec 64} {Jout : Cont []}
    {st st4 : PoolState} {ar ar4 : ArenaState} {A B : FmpzMpolyQ} {Q1 : FmpzMpoly}
    {dT1_4 dT2 dON dOD : BitVec 64 → Prop} {mR0 m4 : Mem 64}
    (hwfSt4 : st4.Wf) (hExtSt04 : st.Extends st4) (hwfAr4 : ar4.Wf) (hExtAr04 : ar.Extends ar4)
    (hnvA : A.num.nvars < 2 ^ 64) (hnvEq : A.num.nvars = B.num.nvars)
    (hRaQ : FmpzMpolyQReads st mR0 aPtr A) (hRbQ : FmpzMpolyQReads st mR0 bPtr B)
    (hQ1Nv : Q1.nvars = B.den.nvars) (hQ1Mul : mpolyMul Q1 A.den = B.den)
    (hm4 : (CaPolyCtxPtrs ctx pool arena st4 ar4 ⋆ WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆
      WithDom (FmpzMpolySlot t2) dT2 ⋆ WithDom (FmpzMpolySlot outPtr) dON ⋆
      WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m4)
    (hJout : ∀ mR,
      (∃ (st1 : PoolState) (ar1' : ArenaState) (OutR : FmpzMpolyQ) (dOut : BitVec 64 → Prop),
        st1.Wf ∧ st.Extends st1 ∧ ar1'.Wf ∧ ar.Extends ar1' ∧ QAddsubRawOk A B isSub OutR ∧
        (CaPolyCtxPtrs ctx pool arena st1 ar1' ⋆ WithDom (FmpzMpolyQRawAt st1 outPtr OutR) dOut ⋆
         FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR) → Jout () mR)
    (hFail4 : ∀ (stF : PoolState) (arF : ArenaState) (P1 P2 P3 P4 : Mem 64 → Prop)
      (d1 d2 d3 d4 : BitVec 64 → Prop) (mF : Mem 64), CaPolyStep st stF ar arF →
      (CaPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
       WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) mF → Q (0#64, ()) mF) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
        (Arg.var ctx, Arg.var t2, Arg.var aPtr, Arg.var t1, ()) fun p_8 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
         (Arg.var p_8.fst, Arg.imm 0, ())) fun p_9 =>
       Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 0, ()))
         (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_addsub"
           (Arg.var ctx, Arg.var outPtr, Arg.var t2, Arg.var bPtr, Arg.var isSub, ()) fun p_10 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_10.fst, Arg.imm 0, ())) fun p_11 =>
          Expr.jnz (Arg.var p_11.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40, ())) fun p_12 =>
             Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ())) fun p_13 =>
             Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_set"
               (Arg.var arena, Arg.var p_12.fst, Arg.var p_13.fst, ()) fun p_14 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
               (Arg.var p_14.fst, Arg.imm 0, ())) fun p_15 =>
             Expr.jnz (Arg.var p_15.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump Jout ())))) m4 := by
  have hcanA := hRaQ.1; have hcanB := hRbQ.1
  have hcanQ1 : mpolyIsCanonical Q1 := by
    rcases sep_iff.mp (by framecalc using hm4 :
        (WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆ _) m4) with ⟨_, _, _, _, ⟨ha, _⟩, _⟩
    rcases ha with ⟨_, _, _, _, _, hcan, _⟩; exact hcan
  have hRa4 := fmpzMpolyQReads_mono_st hExtSt04 hRaQ
  have hNeT2A : t2 ≠ aPtr := fmpzMpolySlot_ne_reads_q (m := m4) hRa4.2.1 (by
    have h := sep_mono (P' := FmpzMpolySlot t2) (fun _ hw => hw.1)
      (by framecalc using hm4 : (WithDom (FmpzMpolySlot t2) dT2 ⋆ _) m4)
    framecalc using h)
  let FrM1 : Mem 64 → Prop := WithDom (FmpzMpolySlot outPtr) dON ⋆
    WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr
  have hPreM1 : (CaPolyCtxPtrs ctx pool arena st4 ar4 ⋆
      WithDom (if t2 = aPtr then FmpzMpolyAt st4 t2 A.num else FmpzMpolySlot t2) dT2 ⋆
      (fun mR => (t2 ≠ aPtr → FmpzMpolyReads st4 mR aPtr A.num) ∧
        FmpzMpolyReads st4 mR t1 Q1 ∧
        (WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆ FrM1 ⋆ Eq mR0) mR)) m4 := by
    simp only [hNeT2A, ↓reduceIte]
    have h0 : ((CaPolyCtxPtrs ctx pool arena st4 ar4 ⋆ WithDom (FmpzMpolySlot t2) dT2) ⋆
        (WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆ FrM1 ⋆ Eq mR0)) m4 := by
      dsimp only [FrM1]; framecalc using hm4
    exact sep_mono_r (fun mR hmR =>
      ⟨fun _ => by
         rcases sep_iff.mp (by framecalc using hmR :
           ((WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆ FrM1) ⋆ Eq mR0) mR)
           with ⟨_, _, rfl, _, _, rfl⟩
         exact fmpzMpolyReads_of_memSub memSub_union_right hRa4.2.1,
       fmpzMpolyReads_of_withDom_sep (by framecalc using hmR :
         (WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆ _) mR), hmR⟩) h0
  refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st4, ar4, A.num, Q1, dT2, _, hwfSt4, hwfAr4, hnvA,
    by rw [hQ1Nv, ← hcanB.1, hnvEq], hPreM1, ?_⟩
  dsimp only; intro rcM1 st5 ar5 dT2_5 m5 _ ⟨hwfSt5, hExtSt45, hwfAr5, hExtAr45⟩ _
  have hExtSt05 := PoolState.Extends.trans hExtSt04 hExtSt45
  have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
  refine ⟨fun h1 hm5 => ?_, fun h0 hm5 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    dsimp only [FrM1] at hm5
    have hRb5 := fmpzMpolyQReads_mono_st hExtSt05 hRbQ
    have hNeOT2 : outPtr ≠ t2 := withDom_slot_ne_withDom_at (m := m5) (by framecalc using hm5)
    let FrA1 : Mem 64 → Prop := WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆
      WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr
    have hPreA1 : (CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆
        WithDom (if outPtr = t2 then FmpzMpolyAt st5 outPtr (mpolyMul A.num Q1)
          else FmpzMpolySlot outPtr) dON ⋆
        (fun mR => (outPtr ≠ t2 → FmpzMpolyReads st5 mR t2 (mpolyMul A.num Q1)) ∧
          FmpzMpolyReads st5 mR bPtr B.num ∧
          (WithDom (FmpzMpolyAt st5 t2 (mpolyMul A.num Q1)) dT2_5 ⋆ FrA1 ⋆ Eq mR0) mR)) m5 := by
      simp only [hNeOT2, ↓reduceIte]
      have h0 : ((CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆ WithDom (FmpzMpolySlot outPtr) dON) ⋆
          (WithDom (FmpzMpolyAt st5 t2 (mpolyMul A.num Q1)) dT2_5 ⋆ FrA1 ⋆ Eq mR0)) m5 := by
        dsimp only [FrA1]; framecalc using hm5
      exact sep_mono_r (fun mR hmR =>
        ⟨fun _ => fmpzMpolyReads_of_withDom_sep (Eq.mp (congrFun (sep_assoc _ _ _) mR) hmR),
         by rcases sep_iff.mp (by framecalc using hmR :
              ((WithDom (FmpzMpolyAt st5 t2 (mpolyMul A.num Q1)) dT2_5 ⋆ FrA1) ⋆ Eq mR0) mR)
              with ⟨_, _, rfl, _, _, rfl⟩
            exact fmpzMpolyReads_of_memSub memSub_union_right hRb5.2.1, hmR⟩) h0
    refine wp_call_spec hAddsubReads ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st5, ar5, mpolyMul A.num Q1, B.num, dON, _, hwfSt5, hwfAr5,
      hnvA, hnvEq, hPreA1, ?_⟩
    dsimp only; intro rcA1 st6 ar6 dON6 m6 _ ⟨hwfSt6, hExtSt56, hwfAr6, hExtAr56⟩ _
    have hExtSt06 := PoolState.Extends.trans hExtSt05 hExtSt56
    have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
    refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      dsimp only [FrA1] at hm6
      have hRb6 := fmpzMpolyQReads_mono_st hExtSt06 hRbQ
      unfold CaPolyCtxPtrs at hm6
      let FrS1 : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
        BiPool.At pool st6 ⋆ WithDom (FmpzMpolyAt st4 t1 Q1) dT1_4 ⋆
        WithDom (FmpzMpolyAt st5 t2 (mpolyMul A.num Q1)) dT2_5 ⋆
        WithDom (FmpzMpolyAt st6 outPtr (if isSub = 0#64
          then mpolyAdd (mpolyMul A.num Q1) B.num
          else mpolySub (mpolyMul A.num Q1) B.num)) dON6 ⋆ FmpzMpolyQSlot resPtr
      have hPreS1 : (FlintArenaAt arena ar6 ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
          (fun mR => FmpzMpolyReads st6 mR (bPtr + 40#64) B.den ∧ (FrS1 ⋆ Eq mR0) mR)) m6 := by
        have h0 : ((FlintArenaAt arena ar6 ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD) ⋆
            (FrS1 ⋆ Eq mR0)) m6 := by dsimp only [FrS1]; framecalc using hm6
        exact sep_mono_r (fun mR hmR =>
          ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
              exact fmpzMpolyReads_of_memSub memSub_union_right hRb6.2.2, hmR⟩) h0
      refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨st6, ar6, B.den, dOD, FrS1 ⋆ Eq mR0, hwfSt6, hwfAr6,
        by rw [← hcanB.1, ← hnvEq]; exact hnvA, hPreS1, ?_⟩
      dsimp only; intro rcS1 ar7 dOD7 m7 _ hwfAr7 hExtAr67 _
      have hExtAr07 := ArenaState.Extends.trans hExtAr06 hExtAr67
      refine ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        dsimp only [FrS1] at hm7
        have hC7 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m7) (by framecalc using hm7)
        exact hJout m7 (ca_q_addsub_finish_t12 hwfSt6 hExtSt06 hwfAr7 hExtAr07
          (qAddsubRawOk_div_left hcanA hcanB hcanQ1 hnvEq hQ1Nv hQ1Mul) hcanB.2.2.2.1
          (by change (MpolyCtxPtrs ctx pool arena st6 ar7 ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _) m7
              framecalc using hC7))
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        dsimp only [FrS1] at hm7
        have hC7 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m7) (by framecalc using hm7)
        exact hFail4 st6 ar7 _ _ _ _ _ _ _ _ m7 ⟨hwfSt6, hExtSt06, hwfAr7, hExtAr07⟩
          (by change (MpolyCtxPtrs ctx pool arena st6 ar7 ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _) m7
              framecalc using hC7)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      dsimp only [FrA1] at hm6
      exact hFail4 st6 ar6 _ _ _ _ _ _ _ _ m6 ⟨hwfSt6, hExtSt06, hwfAr6, hExtAr06⟩
        (by framecalc using hm6)
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    dsimp only [FrM1] at hm5
    exact hFail4 st5 ar5 _ _ _ _ _ _ _ _ m5 ⟨hwfSt5, hExtSt05, hwfAr5, hExtAr05⟩
      (by framecalc using hm5)

private theorem ca_q_addsub_general_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hAddsubReads : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec)
    {ctx pool arena resPtr aPtr bPtr isSub outPtr t1 t2 : BitVec 64} {Jout : Cont []}
    {st st5 : PoolState} {ar ar5 : ArenaState} {A B : FmpzMpolyQ}
    {dT1_5 dT2 dON dOD : BitVec 64 → Prop} {mR0 m5 : Mem 64}
    (hwfSt5 : st5.Wf) (hExtSt05 : st.Extends st5) (hwfAr5 : ar5.Wf) (hExtAr05 : ar.Extends ar5)
    (hnvA : A.num.nvars < 2 ^ 64) (hnvEq : A.num.nvars = B.num.nvars)
    (hRaQ : FmpzMpolyQReads st mR0 aPtr A) (hRbQ : FmpzMpolyQReads st mR0 bPtr B)
    (hm5 : (CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆ WithDom (FmpzMpolySlot t1) dT1_5 ⋆
      WithDom (FmpzMpolySlot t2) dT2 ⋆ WithDom (FmpzMpolySlot outPtr) dON ⋆
      WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m5)
    (hJout : ∀ mR,
      (∃ (st1 : PoolState) (ar1' : ArenaState) (OutR : FmpzMpolyQ) (dOut : BitVec 64 → Prop),
        st1.Wf ∧ st.Extends st1 ∧ ar1'.Wf ∧ ar.Extends ar1' ∧ QAddsubRawOk A B isSub OutR ∧
        (CaPolyCtxPtrs ctx pool arena st1 ar1' ⋆ WithDom (FmpzMpolyQRawAt st1 outPtr OutR) dOut ⋆
         FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR) → Jout () mR)
    (hFail4 : ∀ (stF : PoolState) (arF : ArenaState) (P1 P2 P3 P4 : Mem 64 → Prop)
      (d1 d2 d3 d4 : BitVec 64 → Prop) (mF : Mem 64), CaPolyStep st stF ar arF →
      (CaPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
       WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) mF → Q (0#64, ()) mF) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ())) fun p_12 =>
       Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
         (Arg.var ctx, Arg.var t1, Arg.var aPtr, Arg.var p_12.fst, ()) fun p_13 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
         (Arg.var p_13.fst, Arg.imm 0, ())) fun p_14 =>
       Expr.jnz (Arg.var p_14.fst) (Expr.ret (Arg.imm 0, ()))
         (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p_15 =>
          Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
            (Arg.var ctx, Arg.var t2, Arg.var bPtr, Arg.var p_15.fst, ()) fun p_16 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_16.fst, Arg.imm 0, ())) fun p_17 =>
          Expr.jnz (Arg.var p_17.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_addsub"
              (Arg.var ctx, Arg.var outPtr, Arg.var t1, Arg.var t2, Arg.var isSub, ()) fun p_18 =>
             Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
               (Arg.var p_18.fst, Arg.imm 0, ())) fun p_19 =>
             Expr.jnz (Arg.var p_19.fst) (Expr.ret (Arg.imm 0, ()))
               (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40, ())) fun p_20 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p_21 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ())) fun p_22 =>
                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
                  (Arg.var ctx, Arg.var p_20.fst, Arg.var p_21.fst, Arg.var p_22.fst, ())
                  fun p_23 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var p_23.fst, Arg.imm 0, ())) fun p_24 =>
                Expr.jnz (Arg.var p_24.fst) (Expr.ret (Arg.imm 0, ()))
                  (Expr.jump Jout ()))))) m5 := by
  have hcanA := hRaQ.1; have hcanB := hRbQ.1
  let FrD1 : Mem 64 → Prop := WithDom (FmpzMpolySlot t2) dT2 ⋆
    WithDom (FmpzMpolySlot outPtr) dON ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
    FmpzMpolyQSlot resPtr
  have hRa5 := fmpzMpolyQReads_mono_st hExtSt05 hRaQ
  have hRb5 := fmpzMpolyQReads_mono_st hExtSt05 hRbQ
  have hNeT1A : t1 ≠ aPtr := fmpzMpolySlot_ne_reads_q (m := m5) hRa5.2.1 (by
    have h := sep_mono (P' := FmpzMpolySlot t1) (fun _ hw => hw.1)
      (by framecalc using hm5 : (WithDom (FmpzMpolySlot t1) dT1_5 ⋆ _) m5)
    framecalc using h)
  have hPreG1 : (CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆
      WithDom (if t1 = aPtr then FmpzMpolyAt st5 t1 A.num else FmpzMpolySlot t1) dT1_5 ⋆
      (fun mR => (t1 ≠ aPtr → FmpzMpolyReads st5 mR aPtr A.num) ∧
        FmpzMpolyReads st5 mR (bPtr + 40#64) B.den ∧ (FrD1 ⋆ Eq mR0) mR)) m5 := by
    simp only [hNeT1A, ↓reduceIte]
    have h0 : ((CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆ WithDom (FmpzMpolySlot t1) dT1_5) ⋆
        (FrD1 ⋆ Eq mR0)) m5 := by dsimp only [FrD1]; framecalc using hm5
    exact sep_mono_r (fun mR hmR =>
      ⟨fun _ => by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                   exact fmpzMpolyReads_of_memSub memSub_union_right hRa5.2.1,
       by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
          exact fmpzMpolyReads_of_memSub memSub_union_right hRb5.2.2, hmR⟩) h0
  refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val, lift2]
  refine ⟨pool, arena, st5, ar5, A.num, B.den, dT1_5, FrD1 ⋆ Eq mR0, hwfSt5, hwfAr5,
    hnvA, hnvEq.trans hcanB.1, hPreG1, ?_⟩
  dsimp only; intro rcG1 st6 ar6 dT1_6 m6 _ ⟨hwfSt6, hExtSt56, hwfAr6, hExtAr56⟩ _
  have hExtSt06 := PoolState.Extends.trans hExtSt05 hExtSt56
  have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
  refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
  · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    dsimp only [FrD1] at hm6
    have hRa6 := fmpzMpolyQReads_mono_st hExtSt06 hRaQ
    have hRb6 := fmpzMpolyQReads_mono_st hExtSt06 hRbQ
    have hNeT2B : t2 ≠ bPtr := fmpzMpolySlot_ne_reads_q (m := m6) hRb6.2.1 (by
      have h := sep_mono (P' := FmpzMpolySlot t2) (fun _ hw => hw.1)
        (by framecalc using hm6 : (WithDom (FmpzMpolySlot t2) dT2 ⋆ _) m6)
      framecalc using h)
    let FrG2 : Mem 64 → Prop := WithDom (FmpzMpolyAt st6 t1 (mpolyMul A.num B.den)) dT1_6 ⋆
      WithDom (FmpzMpolySlot outPtr) dON ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
      FmpzMpolyQSlot resPtr
    have hPreG2 : (CaPolyCtxPtrs ctx pool arena st6 ar6 ⋆
        WithDom (if t2 = bPtr then FmpzMpolyAt st6 t2 B.num else FmpzMpolySlot t2) dT2 ⋆
        (fun mR => (t2 ≠ bPtr → FmpzMpolyReads st6 mR bPtr B.num) ∧
          FmpzMpolyReads st6 mR (aPtr + 40#64) A.den ∧ (FrG2 ⋆ Eq mR0) mR)) m6 := by
      simp only [hNeT2B, ↓reduceIte]
      have h0 : ((CaPolyCtxPtrs ctx pool arena st6 ar6 ⋆ WithDom (FmpzMpolySlot t2) dT2) ⋆
          (FrG2 ⋆ Eq mR0)) m6 := by dsimp only [FrG2]; framecalc using hm6
      exact sep_mono_r (fun mR hmR =>
        ⟨fun _ => by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                     exact fmpzMpolyReads_of_memSub memSub_union_right hRb6.2.1,
         by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
            exact fmpzMpolyReads_of_memSub memSub_union_right hRa6.2.2, hmR⟩) h0
    refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val, lift2]
    refine ⟨pool, arena, st6, ar6, B.num, A.den, dT2, FrG2 ⋆ Eq mR0, hwfSt6, hwfAr6,
      by rw [← hnvEq]; exact hnvA, hnvEq.symm.trans hcanA.1, hPreG2, ?_⟩
    dsimp only; intro rcG2 st7 ar7 dT2_7 m7 _ ⟨hwfSt7, hExtSt67, hwfAr7, hExtAr67⟩ _
    have hExtSt07 := PoolState.Extends.trans hExtSt06 hExtSt67
    have hExtAr07 := ArenaState.Extends.trans hExtAr06 hExtAr67
    refine ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩
    · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      dsimp only [FrG2] at hm7
      have hT1_7 := withDom_mono_pred (fun _ ha => FmpzMpolyAt.mono hExtSt67 ha)
        (by framecalc using hm7 :
          (WithDom (FmpzMpolyAt st6 t1 (mpolyMul A.num B.den)) dT1_6 ⋆ _) m7)
      have hNeOT1 : outPtr ≠ t1 :=
        withDom_slot_ne_withDom_at (m := m7) (by framecalc using hT1_7)
      let FrG3 : Mem 64 → Prop := WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
        FmpzMpolyQSlot resPtr
      have hPreG3 : (CaPolyCtxPtrs ctx pool arena st7 ar7 ⋆
          WithDom (if outPtr = t1 then FmpzMpolyAt st7 outPtr (mpolyMul A.num B.den)
            else FmpzMpolySlot outPtr) dON ⋆
          (fun mR => (outPtr ≠ t1 → FmpzMpolyReads st7 mR t1 (mpolyMul A.num B.den)) ∧
            FmpzMpolyReads st7 mR t2 (mpolyMul B.num A.den) ∧
            (WithDom (FmpzMpolyAt st7 t1 (mpolyMul A.num B.den)) dT1_6 ⋆
             WithDom (FmpzMpolyAt st7 t2 (mpolyMul B.num A.den)) dT2_7 ⋆
             FrG3 ⋆ Eq mR0) mR)) m7 := by
        simp only [hNeOT1, ↓reduceIte]
        have h0 : ((CaPolyCtxPtrs ctx pool arena st7 ar7 ⋆ WithDom (FmpzMpolySlot outPtr) dON) ⋆
            (WithDom (FmpzMpolyAt st7 t1 (mpolyMul A.num B.den)) dT1_6 ⋆
             WithDom (FmpzMpolyAt st7 t2 (mpolyMul B.num A.den)) dT2_7 ⋆
             FrG3 ⋆ Eq mR0)) m7 := by dsimp only [FrG3]; framecalc using hT1_7
        exact sep_mono_r (fun mR hmR =>
          ⟨fun _ => fmpzMpolyReads_of_withDom_sep
             (Eq.mp (congrFun (sep_assoc _ _ _) mR) (Eq.mp (congrFun (sep_assoc _ _ _) mR) hmR)),
           fmpzMpolyReads_of_withDom_sep (by framecalc using hmR :
             (WithDom (FmpzMpolyAt st7 t2 (mpolyMul B.num A.den)) dT2_7 ⋆ _) mR), hmR⟩) h0
      refine wp_call_spec hAddsubReads ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, st7, ar7, mpolyMul A.num B.den, mpolyMul B.num A.den, dON, _,
        hwfSt7, hwfAr7, hnvA, hnvEq, hPreG3, ?_⟩
      dsimp only; intro rcG3 st8 ar8 dON8 m8 _ ⟨hwfSt8, hExtSt78, hwfAr8, hExtAr78⟩ _
      have hExtSt08 := PoolState.Extends.trans hExtSt07 hExtSt78
      have hExtAr08 := ArenaState.Extends.trans hExtAr07 hExtAr78
      refine ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        dsimp only [FrG3] at hm8
        have hRa8 := fmpzMpolyQReads_mono_st hExtSt08 hRaQ
        have hRb8 := fmpzMpolyQReads_mono_st hExtSt08 hRbQ
        have hNeOD : outPtr + 40#64 ≠ aPtr + 40#64 :=
          fmpzMpolySlot_ne_reads_q (m := m8) hRa8.2.2 (by
            have h := sep_mono (P' := FmpzMpolySlot (outPtr + 40#64)) (fun _ hw => hw.1)
              (by framecalc using hm8 : (WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ _) m8)
            framecalc using h)
        let FrG4 : Mem 64 → Prop :=
          WithDom (FmpzMpolyAt st7 t1 (mpolyMul A.num B.den)) dT1_6 ⋆
          WithDom (FmpzMpolyAt st7 t2 (mpolyMul B.num A.den)) dT2_7 ⋆
          WithDom (FmpzMpolyAt st8 outPtr (if isSub = 0#64
            then mpolyAdd (mpolyMul A.num B.den) (mpolyMul B.num A.den)
            else mpolySub (mpolyMul A.num B.den) (mpolyMul B.num A.den))) dON8 ⋆
          FmpzMpolyQSlot resPtr
        have hPreG4 : (CaPolyCtxPtrs ctx pool arena st8 ar8 ⋆
            WithDom (if outPtr + 40#64 = aPtr + 40#64
              then FmpzMpolyAt st8 (outPtr + 40#64) A.den
              else FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
            (fun mR => (outPtr + 40#64 ≠ aPtr + 40#64 →
                FmpzMpolyReads st8 mR (aPtr + 40#64) A.den) ∧
              FmpzMpolyReads st8 mR (bPtr + 40#64) B.den ∧ (FrG4 ⋆ Eq mR0) mR)) m8 := by
          simp only [hNeOD, ↓reduceIte]
          have h0 : ((CaPolyCtxPtrs ctx pool arena st8 ar8 ⋆
              WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD) ⋆ (FrG4 ⋆ Eq mR0)) m8 := by
            dsimp only [FrG4]; framecalc using hm8
          exact sep_mono_r (fun mR hmR =>
            ⟨fun _ => by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                         exact fmpzMpolyReads_of_memSub memSub_union_right hRa8.2.2,
             by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                exact fmpzMpolyReads_of_memSub memSub_union_right hRb8.2.2, hmR⟩) h0
        refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, arena, st8, ar8, A.den, B.den, dOD, FrG4 ⋆ Eq mR0, hwfSt8, hwfAr8,
          by rw [← hcanA.1]; exact hnvA, by rw [← hcanA.1, ← hcanB.1, hnvEq], hPreG4, ?_⟩
        dsimp only; intro rcG4 st9 ar9 dOD9 m9 _ ⟨hwfSt9, hExtSt89, hwfAr9, hExtAr89⟩ _
        have hExtSt09 := PoolState.Extends.trans hExtSt08 hExtSt89
        have hExtAr09 := ArenaState.Extends.trans hExtAr08 hExtAr89
        refine ⟨fun h1 hm9 => ?_, fun h0 hm9 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          dsimp only [FrG4] at hm9
          have hN9 := withDom_mono_pred (fun _ ha => FmpzMpolyAt.mono hExtSt89 ha)
            (by framecalc using hm9 :
              (WithDom (FmpzMpolyAt st8 outPtr _) dON8 ⋆ _) m9)
          have hDenNe : (mpolyMul A.den B.den).terms ≠ [] :=
            mpolyMul_ne_zero hcanA.2.2.1 hcanB.2.2.1
              (by rw [← hcanA.1, ← hcanB.1, hnvEq]) hcanA.2.2.2.1 hcanB.2.2.2.1
          exact hJout m9 (ca_q_addsub_finish_t12 hwfSt9 hExtSt09 hwfAr9 hExtAr09
            (qAddsubRawOk_general hcanA hcanB hnvEq) hDenNe (by framecalc using hN9))
        · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
          dsimp only [FrG4] at hm9
          exact hFail4 st9 ar9 _ _ _ _ _ _ _ _ m9 ⟨hwfSt9, hExtSt09, hwfAr9, hExtAr09⟩
            (by framecalc using hm9)
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        dsimp only [FrG3] at hm8
        exact hFail4 st8 ar8 _ _ _ _ _ _ _ _ m8 ⟨hwfSt8, hExtSt08, hwfAr8, hExtAr08⟩
          (by framecalc using hm8)
    · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      dsimp only [FrG2] at hm7
      exact hFail4 st7 ar7 _ _ _ _ _ _ _ _ m7 ⟨hwfSt7, hExtSt07, hwfAr7, hExtAr07⟩
        (by framecalc using hm7)
  · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    dsimp only [FrD1] at hm6
    exact hFail4 st6 ar6 _ _ _ _ _ _ _ _ m6 ⟨hwfSt6, hExtSt06, hwfAr6, hExtAr06⟩
      (by framecalc using hm6)

private theorem ca_q_addsub_branch_else_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hDivexactReads : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactReadsSpec)
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hAddsubReads : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    {ctx pool arena resPtr aPtr bPtr isSub outPtr : BitVec 64} {Jout : Cont []}
    {st : PoolState} {ar ar1 : ArenaState} {A B : FmpzMpolyQ}
    {dON dOD : BitVec 64 → Prop} {mR0 m1 : Mem 64} {R : Mem 64 → Prop}
    (hwfSt : st.Wf) (hwf1 : ar1.Wf) (hExt01 : ar.Extends ar1)
    (hnvA : A.num.nvars < 2 ^ 64) (hnvEq : A.num.nvars = B.num.nvars)
    (hRaQ : FmpzMpolyQReads st mR0 aPtr A) (hRbQ : FmpzMpolyQReads st mR0 bPtr B) (hR0 : R mR0)
    (hm1 : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
      WithDom (FmpzMpolySlot outPtr) dON ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
      FmpzMpolyQSlot resPtr ⋆ Eq mR0) m1)
    (hJout : ∀ mR,
      (∃ (st1 : PoolState) (ar1' : ArenaState) (OutR : FmpzMpolyQ) (dOut : BitVec 64 → Prop),
        st1.Wf ∧ st.Extends st1 ∧ ar1'.Wf ∧ ar.Extends ar1' ∧ QAddsubRawOk A B isSub OutR ∧
        (CaPolyCtxPtrs ctx pool arena st1 ar1' ⋆ WithDom (FmpzMpolyQRawAt st1 outPtr OutR) dOut ⋆
         FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR) → Jout () mR)
    (hQ0 : ∀ (st' : PoolState) (ar' : ArenaState) (m' : Mem 64),
      CaPolyStep st st' ar ar' →
      (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpzMpolyQSlot resPtr ⋆ R) m' → Q (0#64, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_alloc_temp"
        (Arg.var arena, Arg.imm 0, Arg.var (BitVec.ofNat 64 A.num.nvars), ()) fun p =>
       Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_alloc_temp"
        (Arg.var arena, Arg.imm 0, Arg.var (BitVec.ofNat 64 A.num.nvars), ()) fun p_1 =>
       Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.fst, Arg.imm 0, ()))
        fun p_2 =>
       Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 0, ()))
         (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_1.fst, Arg.imm 0, ())) fun p_3 =>
          Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ => Expr.jump Jout ()) Blocks.nil)
              (fun Js1 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ())) fun p_4 =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p_5 =>
                Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_divexact"
                  (Arg.var ctx, Arg.var p.fst, Arg.var p_4.fst, Arg.var p_5.fst, ()) fun p_6 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                  (Arg.var p_6.fst, Arg.imm 0, ())) fun p_7 =>
                Expr.jnz (Arg.var p_7.fst)
                  (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
                    (Arg.var ctx, Arg.var p_1.fst, Arg.var aPtr, Arg.var p.fst, ()) fun p_8 =>
                   Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                     (Arg.var p_8.fst, Arg.imm 0, ())) fun p_9 =>
                   Expr.jnz (Arg.var p_9.fst) (Expr.ret (Arg.imm 0, ()))
                     (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_addsub"
                       (Arg.var ctx, Arg.var outPtr, Arg.var p_1.fst, Arg.var bPtr,
                        Arg.var isSub, ()) fun p_10 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                        (Arg.var p_10.fst, Arg.imm 0, ())) fun p_11 =>
                      Expr.jnz (Arg.var p_11.fst) (Expr.ret (Arg.imm 0, ()))
                        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40, ()))
                          fun p_12 =>
                         Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ()))
                          fun p_13 =>
                         Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_set"
                           (Arg.var arena, Arg.var p_12.fst, Arg.var p_13.fst, ()) fun p_14 =>
                         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var p_14.fst, Arg.imm 0, ())) fun p_15 =>
                         Expr.jnz (Arg.var p_15.fst) (Expr.ret (Arg.imm 0, ()))
                           (Expr.jump Js1.fst ()))))
                  (Expr.group (sig := [[]])
                    (fun _ => Blocks.cons (fun _ => Expr.jump Js1.fst ()) Blocks.nil)
                    (fun Js2 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ())) fun p_8 =>
                      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ())) fun p_9 =>
                      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_divexact"
                        (Arg.var ctx, Arg.var p.fst, Arg.var p_8.fst, Arg.var p_9.fst, ())
                        fun p_10 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                        (Arg.var p_10.fst, Arg.imm 0, ())) fun p_11 =>
                      Expr.jnz (Arg.var p_11.fst)
                        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
                          (Arg.var ctx, Arg.var p_1.fst, Arg.var bPtr, Arg.var p.fst, ())
                          fun p_12 =>
                         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var p_12.fst, Arg.imm 0, ())) fun p_13 =>
                         Expr.jnz (Arg.var p_13.fst) (Expr.ret (Arg.imm 0, ()))
                           (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                             "fmpz_mpoly_addsub"
                             (Arg.var ctx, Arg.var outPtr, Arg.var aPtr, Arg.var p_1.fst,
                              Arg.var isSub, ()) fun p_14 =>
                            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var p_14.fst, Arg.imm 0, ())) fun p_15 =>
                            Expr.jnz (Arg.var p_15.fst) (Expr.ret (Arg.imm 0, ()))
                              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var outPtr, Arg.imm 40, ()))
                                fun p_16 =>
                               Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ()))
                                fun p_17 =>
                               Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_set"
                                 (Arg.var arena, Arg.var p_16.fst, Arg.var p_17.fst, ()) fun p_18 =>
                               Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                 (Arg.var p_18.fst, Arg.imm 0, ())) fun p_19 =>
                               Expr.jnz (Arg.var p_19.fst) (Expr.ret (Arg.imm 0, ()))
                                 (Expr.jump Js2.fst ()))))
                        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var bPtr, Arg.imm 40, ()))
                          fun p_12 =>
                         Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
                           (Arg.var ctx, Arg.var p.fst, Arg.var aPtr, Arg.var p_12.fst, ())
                           fun p_13 =>
                         Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                           (Arg.var p_13.fst, Arg.imm 0, ())) fun p_14 =>
                         Expr.jnz (Arg.var p_14.fst) (Expr.ret (Arg.imm 0, ()))
                           (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var aPtr, Arg.imm 40, ()))
                             fun p_15 =>
                            Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "fmpz_mpoly_mul"
                              (Arg.var ctx, Arg.var p_1.fst, Arg.var bPtr, Arg.var p_15.fst, ())
                              fun p_16 =>
                            Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                              (Arg.var p_16.fst, Arg.imm 0, ())) fun p_17 =>
                            Expr.jnz (Arg.var p_17.fst) (Expr.ret (Arg.imm 0, ()))
                              (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
                                "fmpz_mpoly_addsub"
                                (Arg.var ctx, Arg.var outPtr, Arg.var p.fst, Arg.var p_1.fst,
                                 Arg.var isSub, ()) fun p_18 =>
                               Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                 (Arg.var p_18.fst, Arg.imm 0, ())) fun p_19 =>
                               Expr.jnz (Arg.var p_19.fst) (Expr.ret (Arg.imm 0, ()))
                                 (Expr.let_ (Op.mk (OpCode.add i64)
                                   (Arg.var outPtr, Arg.imm 40, ())) fun p_20 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var aPtr, Arg.imm 40, ())) fun p_21 =>
                                  Expr.let_ (Op.mk (OpCode.add i64)
                                    (Arg.var bPtr, Arg.imm 40, ())) fun p_22 =>
                                  Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
                                    "fmpz_mpoly_mul"
                                    (Arg.var ctx, Arg.var p_20.fst, Arg.var p_21.fst,
                                     Arg.var p_22.fst, ()) fun p_23 =>
                                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                                    (Arg.var p_23.fst, Arg.imm 0, ())) fun p_24 =>
                                  Expr.jnz (Arg.var p_24.fst) (Expr.ret (Arg.imm 0, ()))
                                    (Expr.jump Js2.fst ()))))))))))) m1 := by
  have hcanA := hRaQ.1; have hcanB := hRbQ.1
  have hnvNat : (BitVec.ofNat 64 A.num.nvars).toNat = A.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvA]
  have hFail4 : ∀ (stF : PoolState) (arF : ArenaState) (P1 P2 P3 P4 : Mem 64 → Prop)
      (d1 d2 d3 d4 : BitVec 64 → Prop) (mF : Mem 64),
      CaPolyStep st stF ar arF →
      (CaPolyCtxPtrs ctx pool arena stF arF ⋆ WithDom P1 d1 ⋆ WithDom P2 d2 ⋆
       WithDom P3 d3 ⋆ WithDom P4 d4 ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) mF →
      Q (0#64, ()) mF := fun stF arF _ _ _ _ _ _ _ _ mF hStep hmF => by
    obtain ⟨ar', hwf', hExt', hm'⟩ := ca_retire_four_withDom hStep.2.2.1 (by
      change (MpolyCtxPtrs ctx pool arena stF arF ⋆ WithDom _ _ ⋆ WithDom _ _ ⋆
        WithDom _ _ ⋆ WithDom _ _ ⋆ (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) mF
      have h : (MpolyCtxPtrs ctx pool arena stF arF ⋆ WithDom _ _ ⋆ WithDom _ _ ⋆
        WithDom _ _ ⋆ WithDom _ _ ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) mF := hmF
      framecalc using h)
    have hFin := sep_eq_mR0_restore hR0 (by framecalc using hm' :
      ((CaPolyCtxPtrs ctx pool arena stF ar' ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) mF)
    exact hQ0 stF ar' mF ⟨hStep.1, hStep.2.1, hwf', ArenaState.Extends.trans hStep.2.2.2 hExt'⟩
      (by framecalc using hFin)
  unfold CaPolyCtxPtrs at hm1
  refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
  refine fmpzMpolyAllocTempSpec_opt hwf1 (by framecalc using hm1)
    fun t1 ar2 dT1 alT1 m2 hwf2 hExt12 _ hm2O => ?_
  have hExt02 := ArenaState.Extends.trans hExt01 hExt12
  refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
  refine fmpzMpolyAllocTempSpec_opt hwf2 (by framecalc using hm2O)
    fun t2 ar3 dT2 alT2 m3 hwf3 hExt23 _ hm3O => ?_
  have hExt03 := ArenaState.Extends.trans hExt02 hExt23
  have hFailOpt : Q (0#64, ()) m3 := by
    have hC3 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m3) (by framecalc using hm3O)
    exact ca_q_addsub_opt2_fail hwfSt hwf3 hExt03 hR0
      (by change (MpolyCtxPtrs ctx pool arena st ar3 ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _) m3
          framecalc using hC3)
      (fun ar' hwf' hExt' => hQ0 st ar' m3 ⟨hwfSt, PoolState.Extends.refl st, hwf', hExt'⟩)
  fbranch ht10 ht1Nz
  · exact hFailOpt
  · fbranch ht20 ht2Nz
    · exact hFailOpt
    · have hU1 := optDom_unwrap ht1Nz (by framecalc using hm3O : (OptDom t1 _ dT1 ⋆ _) m3)
      have hU2 := optDom_unwrap ht2Nz (by framecalc using hU1 : (OptDom t2 _ dT2 ⋆ _) m3)
      have hS1 := withDom_mono_pred (P' := FmpzMpolySlot t1)
        (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h))
        (by framecalc using hU2 : (WithDom (FmpzMpolySlotCapNv t1 _ alT1) dT1 ⋆ _) m3)
      have hS2 := withDom_mono_pred (P' := FmpzMpolySlot t2)
        (fun _ h => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap h))
        (by framecalc using hS1 : (WithDom (FmpzMpolySlotCapNv t2 _ alT2) dT2 ⋆ _) m3)
      have hC3 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m3) (by framecalc using hS2)
      refine wp_join0 (fun mR =>
          ∃ (st1 : PoolState) (ar1' : ArenaState) (OutR : FmpzMpolyQ) (dOut : BitVec 64 → Prop),
            st1.Wf ∧ st.Extends st1 ∧ ar1'.Wf ∧ ar.Extends ar1' ∧ QAddsubRawOk A B isSub OutR ∧
            (CaPolyCtxPtrs ctx pool arena st1 ar1' ⋆
             WithDom (FmpzMpolyQRawAt st1 outPtr OutR) dOut ⋆
             FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR)
        (fun _ mR h => hJout mR h) (fun Js1 hJs1 => ?_)
      -- Try 1: fmpz_mpoly_divexact(ctx, t1, &b->den, &a->den)
      let FrD1 : Mem 64 → Prop := WithDom (FmpzMpolySlot t2) dT2 ⋆
        WithDom (FmpzMpolySlot outPtr) dON ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
        FmpzMpolyQSlot resPtr
      have hPreD1 : (CaPolyCtxPtrs ctx pool arena st ar3 ⋆ WithDom (FmpzMpolySlot t1) dT1 ⋆
          (fun mR => FmpzMpolyReads st mR (bPtr + 40#64) B.den ∧
            FmpzMpolyReads st mR (aPtr + 40#64) A.den ∧ (FrD1 ⋆ Eq mR0) mR)) m3 := by
        have h0 : ((MpolyCtxPtrs ctx pool arena st ar3 ⋆ WithDom (FmpzMpolySlot t1) dT1) ⋆
            (FrD1 ⋆ Eq mR0)) m3 := by dsimp only [FrD1]; framecalc using hC3
        exact sep_mono_r (fun mR hmR =>
          ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
              exact fmpzMpolyReads_of_memSub memSub_union_right hRbQ.2.2,
           by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
              exact fmpzMpolyReads_of_memSub memSub_union_right hRaQ.2.2, hmR⟩) h0
      refine wp_call_spec hDivexactReads ?_; dsimp only [vals, Arg.val, lift2]
      refine ⟨pool, arena, st, ar3, B.den, A.den, dT1, FrD1 ⋆ Eq mR0, hwfSt, hwf3,
        by rw [← hcanB.1, ← hnvEq]; exact hnvA, by rw [← hcanB.1, ← hcanA.1, hnvEq], hPreD1, ?_⟩
      dsimp only; intro rcD1 st4 ar4 Q1 dT1_4 m4 _ ⟨hwfSt4, hExtSt04, hwfAr4, hExtAr34⟩ _
      have hExtAr04 := ArenaState.Extends.trans hExt03 hExtAr34
      refine ⟨fun h1 hQ1Nv hQ1Mul hm4 => ?_, fun h0 hm4 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        dsimp only [FrD1] at hm4
        exact ca_q_addsub_try1_wp hMulReads hAddsubReads hSetReads hwfSt4 hExtSt04 hwfAr4
          hExtAr04 hnvA hnvEq hRaQ hRbQ hQ1Nv hQ1Mul (by framecalc using hm4) hJs1 hFail4
      · subst h0; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        dsimp only [FrD1] at hm4
        have hRa4 := fmpzMpolyQReads_mono_st hExtSt04 hRaQ
        have hRb4 := fmpzMpolyQReads_mono_st hExtSt04 hRbQ
        refine wp_join0 (fun mR =>
            ∃ (st1 : PoolState) (ar1' : ArenaState) (OutR : FmpzMpolyQ) (dOut : BitVec 64 → Prop),
              st1.Wf ∧ st.Extends st1 ∧ ar1'.Wf ∧ ar.Extends ar1' ∧ QAddsubRawOk A B isSub OutR ∧
              (CaPolyCtxPtrs ctx pool arena st1 ar1' ⋆
               WithDom (FmpzMpolyQRawAt st1 outPtr OutR) dOut ⋆
               FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR)
          (fun _ mR h => hJs1 mR h) (fun Js2 hJs2 => ?_)
        -- Try 2: fmpz_mpoly_divexact(ctx, t1, &a->den, &b->den)
        have hPreD2 : (CaPolyCtxPtrs ctx pool arena st4 ar4 ⋆ WithDom (FmpzMpolySlot t1) dT1_4 ⋆
            (fun mR => FmpzMpolyReads st4 mR (aPtr + 40#64) A.den ∧
              FmpzMpolyReads st4 mR (bPtr + 40#64) B.den ∧ (FrD1 ⋆ Eq mR0) mR)) m4 := by
          have h0 : ((CaPolyCtxPtrs ctx pool arena st4 ar4 ⋆ WithDom (FmpzMpolySlot t1) dT1_4) ⋆
              (FrD1 ⋆ Eq mR0)) m4 := by dsimp only [FrD1]; framecalc using hm4
          exact sep_mono_r (fun mR hmR =>
            ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                exact fmpzMpolyReads_of_memSub memSub_union_right hRa4.2.2,
             by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                exact fmpzMpolyReads_of_memSub memSub_union_right hRb4.2.2, hmR⟩) h0
        refine wp_call_spec hDivexactReads ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨pool, arena, st4, ar4, A.den, B.den, dT1_4, FrD1 ⋆ Eq mR0, hwfSt4, hwfAr4,
          by rw [← hcanA.1]; exact hnvA, by rw [← hcanA.1, ← hcanB.1, hnvEq], hPreD2, ?_⟩
        dsimp only; intro rcD2 st5 ar5 Q2 dT1_5 m5 _ ⟨hwfSt5, hExtSt45, hwfAr5, hExtAr45⟩ _
        have hExtSt05 := PoolState.Extends.trans hExtSt04 hExtSt45
        have hExtAr05 := ArenaState.Extends.trans hExtAr04 hExtAr45
        refine ⟨fun h1 hQ2Nv hQ2Mul hm5 => ?_, fun h0 hm5 => ?_⟩
        · subst h1; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          dsimp only [FrD1] at hm5
          have hcanQ2 : mpolyIsCanonical Q2 := by
            rcases sep_iff.mp (by framecalc using hm5 :
                (WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆ _) m5) with ⟨_, _, _, _, ⟨ha, _⟩, _⟩
            rcases ha with ⟨_, _, _, _, _, hcan, _⟩; exact hcan
          have hRa5 := fmpzMpolyQReads_mono_st hExtSt05 hRaQ
          have hRb5 := fmpzMpolyQReads_mono_st hExtSt05 hRbQ
          have hNeT2B : t2 ≠ bPtr := fmpzMpolySlot_ne_reads_q (m := m5) hRb5.2.1 (by
            have h := sep_mono (P' := FmpzMpolySlot t2) (fun _ hw => hw.1)
              (by framecalc using hm5 : (WithDom (FmpzMpolySlot t2) dT2 ⋆ _) m5)
            framecalc using h)
          let FrM2 : Mem 64 → Prop := WithDom (FmpzMpolySlot outPtr) dON ⋆
            WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr
          have hPreM2 : (CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆
              WithDom (if t2 = bPtr then FmpzMpolyAt st5 t2 B.num else FmpzMpolySlot t2) dT2 ⋆
              (fun mR => (t2 ≠ bPtr → FmpzMpolyReads st5 mR bPtr B.num) ∧
                FmpzMpolyReads st5 mR t1 Q2 ∧
                (WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆ FrM2 ⋆ Eq mR0) mR)) m5 := by
            simp only [hNeT2B, ↓reduceIte]
            have h0 : ((CaPolyCtxPtrs ctx pool arena st5 ar5 ⋆ WithDom (FmpzMpolySlot t2) dT2) ⋆
                (WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆ FrM2 ⋆ Eq mR0)) m5 := by
              dsimp only [FrM2]; framecalc using hm5
            exact sep_mono_r (fun mR hmR =>
              ⟨fun _ => by
                 rcases sep_iff.mp (by framecalc using hmR :
                   ((WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆ FrM2) ⋆ Eq mR0) mR)
                   with ⟨_, _, rfl, _, _, rfl⟩
                 exact fmpzMpolyReads_of_memSub memSub_union_right hRb5.2.1,
               fmpzMpolyReads_of_withDom_sep (by framecalc using hmR :
                 (WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆ _) mR), hmR⟩) h0
          refine wp_call_spec hMulReads ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st5, ar5, B.num, Q2, dT2, _, hwfSt5, hwfAr5,
            by rw [← hnvEq]; exact hnvA, by rw [hQ2Nv, ← hcanA.1, hnvEq], hPreM2, ?_⟩
          dsimp only; intro rcM2 st6 ar6 dT2_6 m6 _ ⟨hwfSt6, hExtSt56, hwfAr6, hExtAr56⟩ _
          have hExtSt06 := PoolState.Extends.trans hExtSt05 hExtSt56
          have hExtAr06 := ArenaState.Extends.trans hExtAr05 hExtAr56
          refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            dsimp only [FrM2] at hm6
            have hRa6 := fmpzMpolyQReads_mono_st hExtSt06 hRaQ
            have hNeOA : outPtr ≠ aPtr := fmpzMpolySlot_ne_reads_q (m := m6) hRa6.2.1 (by
              have h := sep_mono (P' := FmpzMpolySlot outPtr) (fun _ hw => hw.1)
                (by framecalc using hm6 : (WithDom (FmpzMpolySlot outPtr) dON ⋆ _) m6)
              framecalc using h)
            let FrA2 : Mem 64 → Prop := WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆
              WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr
            have hPreA2 : (CaPolyCtxPtrs ctx pool arena st6 ar6 ⋆
                WithDom (if outPtr = aPtr then FmpzMpolyAt st6 outPtr A.num
                  else FmpzMpolySlot outPtr) dON ⋆
                (fun mR => (outPtr ≠ aPtr → FmpzMpolyReads st6 mR aPtr A.num) ∧
                  FmpzMpolyReads st6 mR t2 (mpolyMul B.num Q2) ∧
                  (WithDom (FmpzMpolyAt st6 t2 (mpolyMul B.num Q2)) dT2_6 ⋆ FrA2 ⋆ Eq mR0) mR))
                m6 := by
              simp only [hNeOA, ↓reduceIte]
              have h0 : ((CaPolyCtxPtrs ctx pool arena st6 ar6 ⋆
                  WithDom (FmpzMpolySlot outPtr) dON) ⋆
                  (WithDom (FmpzMpolyAt st6 t2 (mpolyMul B.num Q2)) dT2_6 ⋆ FrA2 ⋆ Eq mR0)) m6 := by
                dsimp only [FrA2]; framecalc using hm6
              exact sep_mono_r (fun mR hmR =>
                ⟨fun _ => by
                   rcases sep_iff.mp (by framecalc using hmR :
                     ((WithDom (FmpzMpolyAt st6 t2 (mpolyMul B.num Q2)) dT2_6 ⋆ FrA2) ⋆
                       Eq mR0) mR)
                     with ⟨_, _, rfl, _, _, rfl⟩
                   exact fmpzMpolyReads_of_memSub memSub_union_right hRa6.2.1,
                 fmpzMpolyReads_of_withDom_sep (by framecalc using hmR :
                   (WithDom (FmpzMpolyAt st6 t2 (mpolyMul B.num Q2)) dT2_6 ⋆ _) mR), hmR⟩) h0
            refine wp_call_spec hAddsubReads ?_; dsimp only [vals, Arg.val]
            refine ⟨pool, arena, st6, ar6, A.num, mpolyMul B.num Q2, dON, _, hwfSt6, hwfAr6,
              hnvA, hnvEq, hPreA2, ?_⟩
            dsimp only; intro rcA2 st7 ar7 dON7 m7 _ ⟨hwfSt7, hExtSt67, hwfAr7, hExtAr67⟩ _
            have hExtSt07 := PoolState.Extends.trans hExtSt06 hExtSt67
            have hExtAr07 := ArenaState.Extends.trans hExtAr06 hExtAr67
            refine ⟨fun h1 hm7 => ?_, fun h0 hm7 => ?_⟩
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              dsimp only [FrA2] at hm7
              have hRa7 := fmpzMpolyQReads_mono_st hExtSt07 hRaQ
              unfold CaPolyCtxPtrs at hm7
              let FrS2 : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                BiPool.At pool st7 ⋆ WithDom (FmpzMpolyAt st5 t1 Q2) dT1_5 ⋆
                WithDom (FmpzMpolyAt st6 t2 (mpolyMul B.num Q2)) dT2_6 ⋆
                WithDom (FmpzMpolyAt st7 outPtr (if isSub = 0#64
                  then mpolyAdd A.num (mpolyMul B.num Q2)
                  else mpolySub A.num (mpolyMul B.num Q2))) dON7 ⋆ FmpzMpolyQSlot resPtr
              have hPreS2 : (FlintArenaAt arena ar7 ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD ⋆
                  (fun mR => FmpzMpolyReads st7 mR (aPtr + 40#64) A.den ∧
                    (FrS2 ⋆ Eq mR0) mR)) m7 := by
                have h0 : ((FlintArenaAt arena ar7 ⋆ WithDom (FmpzMpolySlot (outPtr + 40#64)) dOD) ⋆
                    (FrS2 ⋆ Eq mR0)) m7 := by dsimp only [FrS2]; framecalc using hm7
                exact sep_mono_r (fun mR hmR =>
                  ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                      exact fmpzMpolyReads_of_memSub memSub_union_right hRa7.2.2, hmR⟩) h0
              refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val, lift2]
              refine ⟨st7, ar7, A.den, dOD, FrS2 ⋆ Eq mR0, hwfSt7, hwfAr7,
                by rw [← hcanA.1]; exact hnvA, hPreS2, ?_⟩
              dsimp only; intro rcS2 ar8 dOD8 m8 _ hwfAr8 hExtAr78 _
              have hExtAr08 := ArenaState.Extends.trans hExtAr07 hExtAr78
              refine ⟨fun h1 hm8 => ?_, fun h0 hm8 => ?_⟩
              · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
                dsimp only [FrS2] at hm8
                have hC8 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m8) (by framecalc using hm8)
                exact hJs2 m8 (ca_q_addsub_finish_t12 hwfSt7 hExtSt07 hwfAr8 hExtAr08
                  (qAddsubRawOk_div_right hcanA hcanB hcanQ2 hnvEq hQ2Nv hQ2Mul) hcanA.2.2.2.1
                  (by change (MpolyCtxPtrs ctx pool arena st7 ar8 ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _) m8
                      framecalc using hC8))
              · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
                dsimp only [FrS2] at hm8
                have hC8 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m8) (by framecalc using hm8)
                exact hFail4 st7 ar8 _ _ _ _ _ _ _ _ m8 ⟨hwfSt7, hExtSt07, hwfAr8, hExtAr08⟩
                  (by change (MpolyCtxPtrs ctx pool arena st7 ar8 ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _ ⋆ _) m8
                      framecalc using hC8)
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              dsimp only [FrA2] at hm7
              exact hFail4 st7 ar7 _ _ _ _ _ _ _ _ m7 ⟨hwfSt7, hExtSt07, hwfAr7, hExtAr07⟩
                (by framecalc using hm7)
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            dsimp only [FrM2] at hm6
            exact hFail4 st6 ar6 _ _ _ _ _ _ _ _ m6 ⟨hwfSt6, hExtSt06, hwfAr6, hExtAr06⟩
              (by framecalc using hm6)
        · subst h0; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          dsimp only [FrD1] at hm5
          exact ca_q_addsub_general_wp hMulReads hAddsubReads hwfSt5 hExtSt05 hwfAr5 hExtAr05
            hnvA hnvEq hRaQ hRbQ (by framecalc using hm5) hJs2 hFail4

set_option maxHeartbeats 1200000 in
/-- `Reads`-mode WP proof for `fmpz_mpoly_q_addsub` (`isSub = 0` add, `isSub = 1` sub). -/
theorem fmpz_mpoly_q_addsub_reads_wp (Γ : Env)
    (hQSetReads : Γ.Has "fmpz_mpoly_q_set" CaDeps.fmpzMpolyQSetReadsSpec)
    (hQSet : Γ.Has "fmpz_mpoly_q_set" fmpzMpolyQSetSpec)
    (hNeg : Γ.Has "fmpz_mpoly_neg" fmpzMpolyNegSpec)
    (hQAlloc : Γ.Has "fmpz_mpoly_q_alloc_temp" fmpzMpolyQAllocTempSpec)
    (hEqualReads : Γ.Has "fmpz_mpoly_equal" CaDeps.fmpzMpolyEqualReadsSpec)
    (hAddsubReads : Γ.Has "fmpz_mpoly_addsub" fmpzMpolyAddsubReadsSpec)
    (hSetReads : Γ.Has "fmpz_mpoly_set" fmpzMpolySetReadsDomSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hDivexactReads : Γ.Has "fmpz_mpoly_divexact" fmpzMpolyDivexactReadsSpec)
    (hMulReads : Γ.Has "fmpz_mpoly_mul" fmpzMpolyMulReadsSpec)
    (hQCanon : Γ.Has "fmpz_mpoly_q_canonicalise" CaDeps.fmpzMpolyQCanonSpec) :
    ∀ xs m Q X, fmpzMpolyQAddsubReadsSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_addsub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, isSub, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  rcases sep_iff.mp hm with ⟨mMut, mR0, hu0, hd0, hMut, hRaQ, hRbQ, hR0⟩
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := by
    have h1 : ((MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m :=
      sep_iff.mpr ⟨mMut, mR0, hu0, hd0, hMut, rfl⟩
    change (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m
    framecalc using h1
  have hcanA := hRaQ.1; have hcanB := hRbQ.1
  have hnvA : A.num.nvars < 2 ^ 64 := (fmpzMpolyQReads_nvars_lt hRaQ).2
  have hnvNat : (BitVec.ofNat 64 A.num.nvars).toNat = A.num.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvA]
  obtain ⟨_, _, hANLt, _, _, _, _, _, _, _, hldAN0, hldNvA0, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.1
  obtain ⟨_, _, hADLt, _, _, _, _, _, _, _, hldAD0, _, _, _⟩ := fmpzMpolyReads_unpack hRaQ.2.2
  obtain ⟨_, _, hBNLt, _, _, _, _, _, _, _, hldBN0, hldNvB0, _, _⟩ := fmpzMpolyReads_unpack hRbQ.2.1
  obtain ⟨_, _, hBDLt, _, _, _, _, _, _, _, hldBD0, _, _, _⟩ := fmpzMpolyReads_unpack hRbQ.2.2
  have hUnp0 := mpolyCtxPtrs_unpack (m := m) (by
    have h : (MpolyCtxPtrs ctx pool arena st ar ⋆ FmpzMpolyQSlot resPtr ⋆ Eq mR0) m := hmEq
    framecalc using h)
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (by framecalc using hUnp0)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (by framecalc using hUnp0)
  have hldNvA := loadVal_of_sep_eq_right (m := m) hldNvA0 (by framecalc using hUnp0)
  have hldNvB := loadVal_of_sep_eq_right (m := m) hldNvB0 (by framecalc using hUnp0)
  have hldAN := loadVal_of_sep_eq_right (m := m) hldAN0 (by framecalc using hUnp0)
  have hldBN := loadVal_of_sep_eq_right (m := m) hldBN0 (by framecalc using hUnp0)
  have hp56a : aPtr + 40#64 + 16#64 = aPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hp56b : bPtr + 40#64 + 16#64 = bPtr + 56#64 := by rw [BitVec.add_assoc]; rfl
  have hldAD : loadVal m i64 (aPtr + 56#64) = some (BitVec.ofNat 64 A.den.terms.length) := by
    rw [← hp56a]; exact loadVal_of_sep_eq_right (m := m) hldAD0 (by framecalc using hUnp0)
  have hldBD : loadVal m i64 (bPtr + 56#64) = some (BitVec.ofNat 64 B.den.terms.length) := by
    rw [← hp56b]; exact loadVal_of_sep_eq_right (m := m) hldBD0 (by framecalc using hUnp0)
  have hADNe0 : BitVec.ofNat 64 A.den.terms.length ≠ 0#64 := fun h => hcanA.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  have hBDNe0 : BitVec.ofNat 64 B.den.terms.length ≠ 0#64 := fun h => hcanB.2.2.2.1
    (List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this))
  dsimp only [Func.wp, fmpz_mpoly_q_addsub, fmpz_mpoly_q_addsub_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 A.num.nvars, hldNvA, BitVec.ofNat 64 B.num.nvars, hldNvB,
    fun h => absurd (by rw [hnvEq]) h, fun _ =>
    ⟨BitVec.ofNat 64 A.den.terms.length, hldAD, fun h => absurd h hADNe0, fun _ =>
    ⟨BitVec.ofNat 64 B.den.terms.length, hldBD, fun h => absurd h hBDNe0, fun _ =>
    ⟨arena, hldAr, pool, hldPool, BitVec.ofNat 64 A.num.nvars, hldNvA,
     BitVec.ofNat 64 B.num.terms.length, hldBN, ?_⟩⟩⟩⟩
  fbranch hB0 hBNz
  · have hBNil : B.num.terms = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hB0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
    let Fr0 : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st
    have hPreQA : (FlintArenaAt arena ar ⋆ FmpzMpolyQSlot resPtr ⋆
        (fun mR => FmpzMpolyQReads st mR aPtr A ∧ (Fr0 ⋆ Eq mR0) mR)) m := by
      have h0 : ((FlintArenaAt arena ar ⋆ FmpzMpolyQSlot resPtr) ⋆ (Fr0 ⋆ Eq mR0)) m := by
        dsimp only [Fr0]; framecalc using hUnp0
      exact sep_mono_r (fun mR hmR =>
        ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
            exact ⟨hRaQ.1, fmpzMpolyReads_of_memSub memSub_union_right hRaQ.2.1,
              fmpzMpolyReads_of_memSub memSub_union_right hRaQ.2.2⟩, hmR⟩) h0
    refine wp_call_spec hQSetReads ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ar, A, Fr0 ⋆ Eq mR0, hwfSt, hwfAr, hPreQA, ?_⟩
    dsimp only; intro rc ar1 m1 _ hwf1 hExt1
    refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; dsimp only [Fr0] at hm1
      have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
      have hFin := sep_eq_mR0_restore hR0 (by framecalc using hC1 :
        ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQAt st resPtr A) ⋆ Eq mR0) m1)
      exact (hQ 1#64 st ar1 A m1 (Or.inr rfl)
        ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩).1 rfl rfl
        (fun v hADv _ => ⟨hADv, by
          have hBz : evalMpolyC B.num v = (0, 0) := by unfold evalMpolyC; rw [hBNil]; rfl
          rw [hBz, cComplex_cDiv_zero_left]
          by_cases hs : isSub = 0#64
          · simp only [hs, ↓reduceIte]; exact (CComplex.cAdd_zero _).symm
          · simp only [hs, ↓reduceIte]
            rw [CComplex.cSub_eq_cAdd_cNeg]
            have h0n : CComplex.cNeg (0, 0) = (0, 0) := by simp [CComplex.cNeg, CReal.neg_zero]
            rw [h0n]; exact (CComplex.cAdd_zero _).symm⟩)
        (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin)
    · subst h0; dsimp only [Fr0] at hm1
      have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
      have hFin := sep_eq_mR0_restore hR0 (by framecalc using hC1 :
        ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m1)
      exact (hQ 0#64 st ar1 A m1 (Or.inl rfl)
        ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩).2 rfl
        (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin)
  · have hBNe : B.num.terms ≠ [] := fun h => hBNz (by rw [h]; rfl)
    refine ⟨BitVec.ofNat 64 A.num.terms.length, hldAN, ?_⟩
    fbranch hA0 hANz
    · have hANil : A.num.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hA0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
      let Fr0 : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st
      have hPreQB : (FlintArenaAt arena ar ⋆ FmpzMpolyQSlot resPtr ⋆
          (fun mR => FmpzMpolyQReads st mR bPtr B ∧ (Fr0 ⋆ Eq mR0) mR)) m := by
        have h0 : ((FlintArenaAt arena ar ⋆ FmpzMpolyQSlot resPtr) ⋆ (Fr0 ⋆ Eq mR0)) m := by
          dsimp only [Fr0]; framecalc using hUnp0
        exact sep_mono_r (fun mR hmR =>
          ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
              exact ⟨hRbQ.1, fmpzMpolyReads_of_memSub memSub_union_right hRbQ.2.1,
                fmpzMpolyReads_of_memSub memSub_union_right hRbQ.2.2⟩, hmR⟩) h0
      refine wp_call_spec hQSetReads ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ar, B, Fr0 ⋆ Eq mR0, hwfSt, hwfAr, hPreQB, ?_⟩
      dsimp only; intro rc ar1 m1 _ hwf1 hExt1
      refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        dsimp only [Fr0] at hm1
        have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
        refine wp_join_state1 (fun rv : Val i64 => rv) (fun rv m' => Q (rv, ()) m')
          (fun _ _ _ h => by simp only [Blocks.get]; wp_unfold; exact h) (fun J hJ => ?_)
        fbranch hsubNz hsubZ
        · rcases sep_iff.mp (by framecalc using hC1 :
              (FmpzMpolyQAt st resPtr B ⋆ (MpolyCtxPtrs ctx pool arena st ar1 ⋆ Eq mR0)) m1)
            with ⟨mQ, mRest, huQ, hdQ, ⟨_, hND⟩, hRest⟩
          rcases sep_iff.mp hND with ⟨mN, mD, huND, hdND, hAtN, hAtD⟩
          obtain ⟨alN, hCapN⟩ := fmpzMpolyAt_to_atCap_a (by rw [← hnvEq]; exact hnvA) hAtN
          let dN : BitVec 64 → Prop := fun k => k ∈ mN
          have hWdN : (MpolyCtxPtrs ctx pool arena st ar1 ⋆
              WithDom (FmpzMpolyAtCap st resPtr B.num alN) dN ⋆
              (FmpzMpolyAt st (resPtr + 40#64) B.den ⋆ Eq mR0)) m1 := by
            have h1 : ((WithDom (FmpzMpolyAtCap st resPtr B.num alN) dN ⋆
                FmpzMpolyAt st (resPtr + 40#64) B.den) ⋆
                (MpolyCtxPtrs ctx pool arena st ar1 ⋆ Eq mR0)) m1 :=
              sep_iff.mpr ⟨mQ, mRest, huQ, hdQ,
                sep_iff.mpr ⟨mN, mD, huND, hdND, ⟨hCapN, fun _ => Iff.rfl⟩, hAtD⟩, hRest⟩
            framecalc using h1
          have hNegPre := fmpzMpolyUnaryCapPre_self_q (m := m1) (by framecalc using hWdN :
            (WithDom (FmpzMpolyAtCap st resPtr B.num alN) dN ⋆ _) m1)
          refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st, ar1, B.num, B.num.nvars, alN, alN, dN, dN, _,
            hwfSt, hwf1, by framecalc using hNegPre, ?_⟩
          dsimp only; intro rcN st2 ar2 alN2 dN2 m2 _ hwfSt2 hExt02 hwfAr2 hExt12 _ _
          have hExtAr02 := ArenaState.Extends.trans hExt1 hExt12
          refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1
            have hm2a := fmpzMpolyUnaryCapPost_self_q (m := m2) (by framecalc using hm2)
            have hNAt := sep_mono (P' := FmpzMpolyAt st2 resPtr (mpolyNeg B.num))
              (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
              (by framecalc using hm2a :
                (WithDom (FmpzMpolyAtCap st2 resPtr (mpolyNeg B.num) alN2) dN2 ⋆ _) m2)
            have hDAt := sep_mono (P' := FmpzMpolyAt st2 (resPtr + 40#64) B.den)
              (fun _ h => FmpzMpolyAt.mono hExt02 h)
              (by framecalc using hNAt : (FmpzMpolyAt st (resPtr + 40#64) B.den ⋆ _) m2)
            have hCanNB : mpolyQIsCanonical ⟨mpolyNeg B.num, B.den⟩ := by
              refine ⟨hcanB.1, mpolyNeg_isCanonical (fun t ht => (hcanB.2.1.1 t ht).2),
                hcanB.2.2.1, hcanB.2.2.2.1, fun h => absurd (by
                  rw [mpolyNeg_direct hcanB.2.1] at h; simpa using h) hBNe, hcanB.2.2.2.2.2⟩
            have hQAt : (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆
                FmpzMpolyQAt st2 resPtr ⟨mpolyNeg B.num, B.den⟩ ⋆ Eq mR0) m2 := by
              have h0 : ((FmpzMpolyAt st2 resPtr (mpolyNeg B.num) ⋆
                  FmpzMpolyAt st2 (resPtr + 40#64) B.den) ⋆
                  (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ Eq mR0)) m2 := by framecalc using hDAt
              have h1 := sep_mono (P' := FmpzMpolyQAt st2 resPtr ⟨mpolyNeg B.num, B.den⟩)
                (fun _ h => ⟨hCanNB, h⟩) h0
              framecalc using h1
            have hFin := sep_eq_mR0_restore hR0 (by framecalc using hQAt :
              ((MpolyCtxPtrs ctx pool arena st2 ar2 ⋆
                FmpzMpolyQAt st2 resPtr ⟨mpolyNeg B.num, B.den⟩) ⋆ Eq mR0) m2)
            exact hJ 1#64 m2 ((hQ 1#64 st2 ar2 ⟨mpolyNeg B.num, B.den⟩ m2 (Or.inr rfl)
              ⟨hwfSt2, hExt02, hwfAr2, hExtAr02⟩).1 rfl hnvEq.symm
              (fun v _ hBDv => ⟨hBDv, by
                have hAz : evalMpolyC A.num v = (0, 0) := by unfold evalMpolyC; rw [hANil]; rfl
                have hsubNe : isSub ≠ 0#64 := hsubNz
                simp only [hsubNe, ↓reduceIte]
                rw [hAz, cComplex_cDiv_zero_left, evalMpolyC_neg, caComplexDiv_eq, caComplexDiv_eq]
                unfold CComplex.cDiv caCNeg
                rw [CComplex.cSub_eq_cAdd_cNeg]
                change CComplex.cMul (CComplex.cNeg (evalMpolyC B.num v))
                    (CComplex.cInv (evalMpolyC B.den v)) =
                  CComplex.cAdd CComplex.zero (CComplex.cNeg (CComplex.cMul
                    (evalMpolyC B.num v) (CComplex.cInv (evalMpolyC B.den v))))
                rw [CComplex.zero_cAdd, CComplex.cNeg_cMul]⟩)
              (by change (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ _ ⋆ R) m2; framecalc using hFin))
          · subst h0
            have hm2a := fmpzMpolyUnaryCapFail_self_q (m := m2) (by framecalc using hm2)
            have hSlN := sep_mono (P' := FmpzMpolySlot resPtr)
              (fun _ hw => fmpzMpolySlotCap_to_slot hw.1)
              (by framecalc using hm2a : (WithDom (FmpzMpolySlotCap resPtr alN2) dN2 ⋆ _) m2)
            have hSlD := sep_mono (P' := FmpzMpolySlot (resPtr + 40#64))
              (fun _ h => fmpzMpolyAt_to_slot h)
              (by framecalc using hSlN : (FmpzMpolyAt st (resPtr + 40#64) B.den ⋆ _) m2)
            have hFin := sep_eq_mR0_restore hR0 (by
              unfold FmpzMpolyQSlot; framecalc using hSlD :
              ((MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
            exact hJ 0#64 m2 ((hQ 0#64 st2 ar2 A m2 (Or.inl rfl)
              ⟨hwfSt2, hExt02, hwfAr2, hExtAr02⟩).2 rfl
              (by change (MpolyCtxPtrs ctx pool arena st2 ar2 ⋆ _ ⋆ R) m2; framecalc using hFin))
        · have hFin := sep_eq_mR0_restore hR0 (by framecalc using hC1 :
            ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQAt st resPtr B) ⋆ Eq mR0) m1)
          exact hJ 1#64 m1 ((hQ 1#64 st ar1 B m1 (Or.inr rfl)
            ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩).1 rfl hnvEq.symm
            (fun v _ hBDv => ⟨hBDv, by
              have hAz : evalMpolyC A.num v = (0, 0) := by unfold evalMpolyC; rw [hANil]; rfl
              simp only [hsubZ, hAz, cComplex_cDiv_zero_left]
              exact (CComplex.zero_cAdd _).symm⟩)
            (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin))
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        dsimp only [Fr0] at hm1
        have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
        have hFin := sep_eq_mR0_restore hR0 (by framecalc using hC1 :
          ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m1)
        exact (hQ 0#64 st ar1 A m1 (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt1⟩).2 rfl
          (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin)
    · -- General case: out = q_alloc_temp(arena, nv)
      refine wp_call_spec hQAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, _, hwfAr, by framecalc using hUnp0, ?_⟩
      dsimp only; intro out ar1 dOut m1 hwf1 hExt01
      refine ⟨fun h0 _ hm1 => ?_, fun hnz _ hm1 => ?_⟩
      · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hm1)
        have hFin := sep_eq_mR0_restore hR0 (by framecalc using hC1 :
          ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m1)
        exact (hQ 0#64 st ar1 A m1 (Or.inl rfl)
          ⟨hwfSt, PoolState.Extends.refl st, hwf1, hExt01⟩).2 rfl
          (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ R) m1; framecalc using hFin)
      · wp_unfold; refine ⟨fun h => absurd h hnz, fun _ => ?_⟩
        rw [hnvNat] at hm1
        obtain ⟨dON, dOD, _, hSpO⟩ := fmpzMpolyQEmptySlotNv_split
          (by framecalc using hm1 : (WithDom (FmpzMpolyQEmptySlotNv out A.num.nvars) dOut ⋆ _) m1)
        have hC1 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m1) (by framecalc using hSpO)
        have hSlN := withDom_mono_pred (P' := FmpzMpolySlot out)
          (fun _ hs => fmpzMpolySlotCap_to_slot hs)
          (by framecalc using hC1 : (WithDom (FmpzMpolySlotCap out 0) dON ⋆ _) m1)
        have hSlD := withDom_mono_pred (P' := FmpzMpolySlot (out + 40#64))
          (fun _ hs => fmpzMpolySlotCap_to_slot hs)
          (by framecalc using hSlN : (WithDom (FmpzMpolySlotCap (out + 40#64) 0) dOD ⋆ _) m1)
        refine wp_join0 (fun mR =>
            ∃ (stR : PoolState) (arR : ArenaState) (OutR : FmpzMpolyQ) (dOutR : BitVec 64 → Prop),
              stR.Wf ∧ st.Extends stR ∧ arR.Wf ∧ ar.Extends arR ∧ QAddsubRawOk A B isSub OutR ∧
              (CaPolyCtxPtrs ctx pool arena stR arR ⋆ WithDom (FmpzMpolyQRawAt stR out OutR) dOutR ⋆
               FmpzMpolyQSlot resPtr ⋆ Eq mR0) mR)
          (fun _ mR ⟨stR, arR, OutR, dOutR, hwfSR, hExtSR, hwfAR, hExtAR, hRawOk, hmR⟩ => by
            wp_unfold
            exact ca_q_canon_set_tail_wp hQCanon hQSet hwfSR hExtSR hwfAR hExtAR hR0 hmR
              (fun rc st' ar' Xc m' hrc hStep =>
                ⟨fun h1 hRel hm' => (hQ 1#64 st' ar' Xc m' (Or.inr rfl) hStep).1 rfl
                    (hRel.1.trans hRawOk.1)
                    (fun v hADv hBDv => by
                      obtain ⟨hOutD, hOutEq⟩ := hRawOk.2.2 v hADv hBDv
                      obtain ⟨hXcD, hXcEq⟩ := hRel.2.2.1 v hOutD
                      exact ⟨hXcD, hXcEq.trans hOutEq⟩) hm',
                 fun h0 hm' => (hQ 0#64 st' ar' A m' (Or.inl rfl) hStep).2 rfl hm'⟩))
          (fun Jout hJout => ?_)
        -- Test fmpz_mpoly_equal(pool, &a->den, &b->den)
        have hUnp1 := mpolyCtxPtrs_unpack (m := m1) (by framecalc using hSlD)
        let FrEq : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          FlintArenaAt arena ar1 ⋆ WithDom (FmpzMpolySlot out) dON ⋆
          WithDom (FmpzMpolySlot (out + 40#64)) dOD ⋆ FmpzMpolyQSlot resPtr
        have hPreEq : (BiPool.At pool st ⋆
            (fun mR => FmpzMpolyReads st mR (aPtr + 40#64) A.den ∧
              FmpzMpolyReads st mR (bPtr + 40#64) B.den ∧ (FrEq ⋆ Eq mR0) mR)) m1 := by
          have h0 : (BiPool.At pool st ⋆ (FrEq ⋆ Eq mR0)) m1 := by
            dsimp only [FrEq]; framecalc using hUnp1
          exact sep_mono_r (fun mR hmR =>
            ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                exact fmpzMpolyReads_of_memSub memSub_union_right hRaQ.2.2,
             by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                exact fmpzMpolyReads_of_memSub memSub_union_right hRbQ.2.2, hmR⟩) h0
        refine wp_call_spec hEqualReads ?_; dsimp only [vals, Arg.val, lift2]
        refine ⟨st, A.den, B.den, FrEq ⋆ Eq mR0, hwfSt, by rw [← hcanA.1]; exact hnvA,
          by rw [← hcanB.1, ← hnvEq]; exact hnvA, hPreEq, ?_⟩
        fbranch hDenEq hDenNe
        · have hADeqBD : A.den = B.den := by
            by_cases h : A.den = B.den
            · exact h
            · simp [h] at hDenEq
          have hNeOA : out ≠ aPtr := fmpzMpolySlot_ne_reads_q (m := m1) hRaQ.2.1 (by
            have h := sep_mono (P' := FmpzMpolySlot out) (fun _ hw => hw.1)
              (by framecalc using hSlD : (WithDom (FmpzMpolySlot out) dON ⋆ _) m1)
            framecalc using h)
          let FrEq1 : Mem 64 → Prop := WithDom (FmpzMpolySlot (out + 40#64)) dOD ⋆
            FmpzMpolyQSlot resPtr
          have hPreAdd : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆
              WithDom (if out = aPtr then FmpzMpolyAt st out A.num else FmpzMpolySlot out) dON ⋆
              (fun mR => (out ≠ aPtr → FmpzMpolyReads st mR aPtr A.num) ∧
                FmpzMpolyReads st mR bPtr B.num ∧ (FrEq1 ⋆ Eq mR0) mR)) m1 := by
            simp only [hNeOA, ↓reduceIte]
            have h0 : ((MpolyCtxPtrs ctx pool arena st ar1 ⋆ WithDom (FmpzMpolySlot out) dON) ⋆
                (FrEq1 ⋆ Eq mR0)) m1 := by dsimp only [FrEq1]; framecalc using hSlD
            exact sep_mono_r (fun mR hmR =>
              ⟨fun _ => by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                           exact fmpzMpolyReads_of_memSub memSub_union_right hRaQ.2.1,
               by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                  exact fmpzMpolyReads_of_memSub memSub_union_right hRbQ.2.1, hmR⟩) h0
          refine wp_call_spec hAddsubReads ?_; dsimp only [vals, Arg.val]
          refine ⟨pool, arena, st, ar1, A.num, B.num, dON, FrEq1 ⋆ Eq mR0, hwfSt, hwf1, hnvA,
            hnvEq, hPreAdd, ?_⟩
          dsimp only; intro rcA st2 ar2 dON2 m2 _ ⟨hwfSt2, hExtSt02, hwfAr2, hExtAr12⟩ _
          have hExtAr02 := ArenaState.Extends.trans hExt01 hExtAr12
          refine ⟨fun h1 hm2 => ?_, fun h0 hm2 => ?_⟩
          · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            dsimp only [FrEq1] at hm2
            have hRa2 := fmpzMpolyQReads_mono_st hExtSt02 hRaQ
            unfold CaPolyCtxPtrs at hm2
            let FrEq2 : Mem 64 → Prop := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st2 ⋆ WithDom (FmpzMpolyAt st2 out (if isSub = 0#64
                then mpolyAdd A.num B.num else mpolySub A.num B.num)) dON2 ⋆ FmpzMpolyQSlot resPtr
            have hPreSet : (FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolySlot (out + 40#64)) dOD ⋆
                (fun mR => FmpzMpolyReads st2 mR (aPtr + 40#64) A.den ∧
                  (FrEq2 ⋆ Eq mR0) mR)) m2 := by
              have h0 : ((FlintArenaAt arena ar2 ⋆ WithDom (FmpzMpolySlot (out + 40#64)) dOD) ⋆
                  (FrEq2 ⋆ Eq mR0)) m2 := by dsimp only [FrEq2]; framecalc using hm2
              exact sep_mono_r (fun mR hmR =>
                ⟨by rcases sep_iff.mp hmR with ⟨_, _, rfl, _, _, rfl⟩
                    exact fmpzMpolyReads_of_memSub memSub_union_right hRa2.2.2, hmR⟩) h0
            refine wp_call_spec hSetReads ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨st2, ar2, A.den, dOD, FrEq2 ⋆ Eq mR0, hwfSt2, hwfAr2,
              by rw [← hcanA.1]; exact hnvA, hPreSet, ?_⟩
            dsimp only; intro rcS ar3 dOD3 m3 _ hwfAr3 hExtAr23 _
            have hExtAr03 := ArenaState.Extends.trans hExtAr02 hExtAr23
            refine ⟨fun h1 hm3 => ?_, fun h0 hm3 => ?_⟩
            · subst h1; wp_unfold; refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
              dsimp only [FrEq2] at hm3
              have hC3 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m3) (by framecalc using hm3)
              have hM3 := withDom_sep_merge (by framecalc using hC3 :
                (WithDom (FmpzMpolyAt st2 out _) dON2 ⋆
                 WithDom (FmpzMpolyAt st2 (out + 40#64) A.den) dOD3 ⋆ _) m3)
              have hRawOk := qAddsubRawOk_same_den (isSub := isSub) hcanA hADeqBD
              have hRaw3 := withDom_mono_pred (P' := FmpzMpolyQRawAt st2 out
                  ⟨if isSub = 0#64 then mpolyAdd A.num B.num else mpolySub A.num B.num, A.den⟩)
                (fun _ h => ⟨hRawOk.1.trans hRawOk.2.1.symm, hcanA.2.2.2.1, h⟩) hM3
              exact hJout m3 ⟨st2, ar3, _, fun k => dON2 k ∨ dOD3 k, hwfSt2, hExtSt02, hwfAr3,
                hExtAr03, hRawOk,
                by change (MpolyCtxPtrs ctx pool arena st2 ar3 ⋆ _ ⋆ _ ⋆ _) m3
                   framecalc using hRaw3⟩
            · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              dsimp only [FrEq2] at hm3
              have hC3 := mpolyCtxPtrs_pack (ctxPtr := ctx) (m := m3) (by framecalc using hm3)
              obtain ⟨ar4, hwfAr4, hExt34, hm4⟩ := ca_retire_two_withDom hwfAr3 (by
                change (MpolyCtxPtrs ctx pool arena st2 ar3 ⋆ WithDom _ dON2 ⋆ WithDom _ dOD3 ⋆
                  (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m3
                framecalc using hC3)
              have hFin := sep_eq_mR0_restore hR0 (by framecalc using hm4 :
                ((CaPolyCtxPtrs ctx pool arena st2 ar4 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m3)
              exact (hQ 0#64 st2 ar4 A m3 (Or.inl rfl)
                ⟨hwfSt2, hExtSt02, hwfAr4, ArenaState.Extends.trans hExtAr03 hExt34⟩).2 rfl
                (by framecalc using hFin)
          · subst h0; wp_unfold; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            dsimp only [FrEq1] at hm2
            obtain ⟨ar3, hwfAr3, hExt23, hm3⟩ := ca_retire_two_withDom hwfAr2 (by
              framecalc using hm2 : (CaPolyCtxPtrs ctx pool arena st2 ar2 ⋆ WithDom _ dON2 ⋆
                WithDom _ dOD ⋆ (FmpzMpolyQSlot resPtr ⋆ Eq mR0)) m2)
            have hFin := sep_eq_mR0_restore hR0 (by framecalc using hm3 :
              ((CaPolyCtxPtrs ctx pool arena st2 ar3 ⋆ FmpzMpolyQSlot resPtr) ⋆ Eq mR0) m2)
            exact (hQ 0#64 st2 ar3 A m2 (Or.inl rfl)
              ⟨hwfSt2, hExtSt02, hwfAr3, ArenaState.Extends.trans hExtAr02 hExt23⟩).2 rfl
              (by framecalc using hFin)
        · exact ca_q_addsub_branch_else_wp hAllocTemp hDivexactReads hMulReads hAddsubReads
            hSetReads hwfSt hwf1 hExt01 hnvA hnvEq hRaQ hRbQ hR0
            (by change (MpolyCtxPtrs ctx pool arena st ar1 ⋆ _ ⋆ _ ⋆ _ ⋆ _) m1
                framecalc using hSlD) hJout
            (fun st' ar' m' hStep hm' => (hQ 0#64 st' ar' A m' (Or.inl rfl) hStep).2 rfl hm')

/-- Calcium-dependency WP proof for `fmpz_mpoly_q_add` (`Reads` mode). -/
theorem fmpz_mpoly_q_add_ca_wp (Γ : Env)
    (hQAddsub : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubReadsSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQAddSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_add.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_q_add, fmpz_mpoly_q_add_body]
  refine wp_call_spec hQAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq, hm, ?_⟩
  dsimp only; intro rc st' ar' resQ m' hrc hStep
  refine ⟨fun h1 hnv hEval hm' => (hQ rc st' ar' resQ m' hrc hStep).1 h1 hnv
      (fun v hAD hBD _ => by simpa using hEval v hAD hBD) hm',
    fun h0 hm' => (hQ rc st' ar' resQ m' hrc hStep).2 h0 hm'⟩

/-- Calcium-dependency WP proof for `fmpz_mpoly_q_sub` (`Reads` mode). -/
theorem fmpz_mpoly_q_sub_ca_wp (Γ : Env)
    (hQAddsub : Γ.Has "fmpz_mpoly_q_addsub" fmpzMpolyQAddsubReadsSpec) :
    ∀ xs m Q X, CaDeps.fmpzMpolyQSubSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_q_sub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq, hm, hQ⟩
  dsimp only [Func.wp, fmpz_mpoly_q_sub, fmpz_mpoly_q_sub_body]
  refine wp_call_spec hQAddsub ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, ar, A, B, R, hwfSt, hwfAr, hnvEq, hm, ?_⟩
  dsimp only; intro rc st' ar' resQ m' hrc hStep
  refine ⟨fun h1 hnv hEval hm' => (hQ rc st' ar' resQ m' hrc hStep).1 h1 hnv
      (fun v hAD hBD _ => by simpa [show (1#64 : BitVec 64) ≠ 0#64 by decide] using hEval v hAD hBD)
      hm',
    fun h0 hm' => (hQ rc st' ar' resQ m' hrc hStep).2 h0 hm'⟩

#assert_std3 fmpz_mpoly_q_mul_ca_wp
#assert_std3 fmpz_mpoly_q_div_ca_wp
#assert_std3 fmpz_mpoly_q_addsub_reads_wp
#assert_std3 fmpz_mpoly_q_add_ca_wp
#assert_std3 fmpz_mpoly_q_sub_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
