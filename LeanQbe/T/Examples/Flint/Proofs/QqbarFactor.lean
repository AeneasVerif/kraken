/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Qqbar
public import LeanQbe.T.Examples.Flint.Spec.QqbarFull
public import LeanQbe.T.Examples.Flint.Proofs.QqbarAuxMath
public import LeanQbe.T.Examples.Flint.Proofs.QqbarHeap
public import LeanQbe.T.Examples.Flint.Proofs.QqbarCore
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

/-!
# FrameCalc WP Proofs for FLINT `qqbar` Layer 4 Factor Verification & Reduction (`42`–`46`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `42`–`46` of `Flint/Src/Qqbar.lean` (+ wide `qqbar_alloc_zp` helper at `< 2 ^ 60`):
* Fn `42`: `qqbar_verify_factor_div` (`fac | p` and `0 ∉ (p/fac)(z)`)
* Fn `43`: `qqbar_find_exact_rat_root` (`evalZPoly P q = 0`)
* Fn `44`: `qqbar_try_rat_root` (preserves `QqbarIsoAt`)
* Fn `45`: `qqbar_try_even_quad_factor` (preserves `QqbarIsoAt`)
* Fn `46`: `qqbar_try_complex_quad_factor` (preserves `QqbarIsoAt`).
(Functions `41`, `47`, `48` live in `Proofs/QqbarSqfree.lean`.)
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
open LeanQbe.T.Examples.Flint.Src.Qqbar
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Wide `qqbar_alloc_zp` (`< 2 ^ 60`) & Capacity-Preserving `fmpz_poly_evaluate_fmpq` -/

/-- Wide `qqbar_alloc_zp` contract matching `FmpzPolyRawAt`'s `P.length < 2 ^ 58` bound. -/
@[expose] def qqbarAllocZpWideSpecF : Spec [i64, i64] [i64] := fun (arenaPtr, cap, ()) m Q _ =>
  ∃ (ar : ArenaState) (R : Mem 64 → Prop),
    ar.Wf ∧ cap.toNat < 2 ^ 60 ∧ (FlintArenaAt arenaPtr ar ⋆ R) m ∧
    let c := if cap.toNat = 0 then 1 else cap.toNat
    ∀ (ret : BitVec 64) (ar' : ArenaState) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' →
      ((ret = 0#64 ∧ ar.Conserves ar' (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arenaPtr ar' ⋆ R) m') ∨
       (ret = ar.bufPtr + BitVec.ofNat 64 ar.top ∧ ret ≠ 0#64 ∧
        ar' = ar.bump (24 + 8 * c) ∧
        ∃ ws : List (BitVec 64), ws.length = c ∧
          (FlintArenaAt arenaPtr ar' ⋆
           WithDom (FmpzPolyBufAt ret 0 ws) (inRange ret (24 + 8 * c)) ⋆ R) m')) →
      Q (ret, ()) m'

/-- Capacity- and domain-preserving `fmpz_poly_evaluate_fmpq` contract (read-only on `p`). -/
@[expose] def fmpzPolyEvaluateFmpqCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (poolPtr, resPtr, pPtr, xPtr, ()) m Q _ =>
    ∃ (st : PoolState) (P : FmpzPoly) (allocP : Nat) (dP : BitVec 64 → Prop) (x : Rat)
      (R : Mem 64 → Prop),
      st.Wf ∧
      (BiPool.At poolPtr st ⋆ BigRat.Slot resPtr ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ BigRat.AtRat st xPtr x ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.AtRat st' resPtr (evalZPoly P x) ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (BiPool.At poolPtr st' ⋆ BigRat.Slot resPtr ⋆
           WithDom (FmpzPolyAtCap st' pPtr P allocP) dP ⋆ BigRat.AtRat st' xPtr x ⋆ R) m' →
            Q (0#64, ()) m')

/-- Capacity- and domain-preserving `fmpz_poly_derivative` contract (`FlintPolyCtxPtrs`). -/
@[expose] def fmpzPolyDerivativeCapSpec : Spec [i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, pPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
      (alloc allocP : Nat) (dRes dP : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyUnaryCapPre st resPtr pPtr P alloc allocP dRes dP ⋆ R) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (P.length - 1 ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapPost st' resPtr pPtr P (zPolyDeriv P) alloc' allocP dRes' dP ⋆ R) m' →
            Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyUnaryCapFail st' resPtr pPtr P alloc' allocP dRes' dP ⋆ R) m' →
            Q (0#64, ()) m')

/-- Capacity- and domain-preserving `fmpz_poly_gcd` contract (`FlintPolyCtxPtrs`). -/
@[expose] def fmpzPolyGcdCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (ctxPtr, resPtr, aPtr, bPtr, ()) m Q _ =>
    ∃ (poolPtr arenaPtr : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpzPoly)
      (alloc allocA allocB : Nat) (dRes dA dB : BitVec 64 → Prop) (R : Mem 64 → Prop),
      st.Wf ∧ ar.Wf ∧
      (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st ar ⋆
       FmpzPolyBinCapPre st resPtr aPtr bPtr A B alloc allocA allocB dRes dA dB ⋆ R) m ∧
      let need := if A = [] then B.length else if B = [] then A.length else min A.length B.length
      ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (alloc' : Nat)
        (dRes' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' → ar.Conserves ar' dRes dRes' →
        (need ≤ alloc → ar' = ar ∧ dRes' = dRes ∧ alloc' = alloc) →
        (rc = 1#64 →
          ∀ G : FmpzPoly, zPolyIsGcd G A B →
            (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
             FmpzPolyBinCapPost st' resPtr aPtr bPtr A B G alloc' allocA allocB dRes' dA dB ⋆
             R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (FlintPolyCtxPtrs ctxPtr poolPtr arenaPtr st' ar' ⋆
           FmpzPolyBinCapFail st' resPtr aPtr bPtr A B alloc' allocA allocB dRes' dA dB ⋆
           R) m' → Q (0#64, ()) m')

private theorem cells3_to_region24_f {p w0 w1 w2 : BitVec 64} {m : Mem 64}
    (h : (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) m) :
    region p 24 m := by
  have h1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8) m := by
    have a0 := sep_mono (P' := region p 8) (fun _ x => cell64_to_region x)
      (by framecalc using h : (cell64 p w0 ⋆ _) m)
    have a1 := sep_mono (P' := region (p + 8#64) 8) (fun _ x => cell64_to_region x)
      (by framecalc using a0 : (cell64 (p + 8#64) w1 ⋆ _) m)
    have a2 := sep_mono (P' := region (p + 16#64) 8) (fun _ x => cell64_to_region x)
      (by framecalc using a1 : (cell64 (p + 16#64) w2 ⋆ _) m)
    framecalc using a2
  have m1 := region_merge_step (m := m) (a := 8) (b := 8) (by decide)
    (by framecalc using h1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ _) m)
  have m2 := region_merge_step (m := m) (a := 16) (b := 8) (by decide)
    (by framecalc using m1 : (region p 16 ⋆ region (p + 16#64) 8 ⋆ _) m)
  rw [sep_emp] at m2; exact m2

theorem qqbar_alloc_zp_wide_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_poly_arena_alloc" fmpzPolyArenaAllocSpec) :
    ∀ xs m Q X, qqbarAllocZpWideSpecF xs m Q X → Func.wp Γ qqbar_alloc_zp.body xs m Q X := by
  rintro ⟨arena, cap, ⟨⟩⟩ m Q X ⟨ar, R, hwf, hcapLt, hm, hQ⟩
  let c := if cap.toNat = 0 then 1 else cap.toNat
  dsimp only [Func.wp, qqbar_alloc_zp, qqbar_alloc_zp_body]
  fjoin_vars (inv := fun cBv m0 => m = m0 ∧ cBv.toNat = c ∧ 1 ≤ c ∧ c < 2 ^ 60)
  · rintro ⟨rfl, hcEq, hc1, hcLt⟩
    have hcBytes : (cBv * 8#64).toNat = 8 * c := by
      rw [BitVec.toNat_mul, hcEq, show (8#64 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hcAl : (((if (cBv * 8).toNat = 0 then 8 else (cBv * 8).toNat) + 7) / 8) * 8 =
        8 * c := by rw [show (8 : BitVec 64) = 8#64 from rfl, hcBytes]; split <;> omega
    refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨ar, R, hwf, hm, fun p m1 hpRes => ?_⟩
    dsimp only; wp_unfold
    rcases hpRes with ⟨rfl, hm1⟩ | ⟨hpEq, hpNe, h24Le, hwf1, hExt1, hm1⟩
    · refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, R, hwf, hm1, fun buf m2 hbufRes => ?_⟩
      dsimp only; wp_unfold
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      rcases hbufRes with ⟨_, hm2⟩ | ⟨hbufEq, _, halLe, hwf2, hExt2, hm2⟩
      · exact hQ 0#64 ar m2 hwf (ArenaState.Extends.refl ar)
          (Or.inl ⟨rfl, ArenaState.Conserves.refl ar _, hm2⟩)
      · rw [hcAl] at halLe hwf2 hExt2 hm2
        have hm2r := arena_absorb_region (by omega)
          (by framecalc using hm2 :
            (FlintArenaAt arena (ar.bump (8 * c)) ⋆ region buf (8 * c) ⋆ R) m2)
        refine hQ 0#64 _ m2 (ArenaState.Wf.retire hwf2)
          (ArenaState.Extends.trans hExt2
            (ArenaState.Extends.retire (ar.bump (8 * c)) (inRange buf (8 * c))))
          (Or.inl ⟨rfl, ?_, hm2r⟩)
        intro k; simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump, false_or, hbufEq,
          Nat.add_sub_cancel_left]
    · have h24Al : (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7)
          / 8) * 8 = 24 := by decide
      rw [h24Al] at h24Le hwf1 hExt1 hm1
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨ar.bump 24, region p 24 ⋆ R, hwf1, by framecalc using hm1, fun buf m2 hbufRes => ?_⟩
      dsimp only; wp_unfold
      refine ⟨fun hp0 => absurd hp0 hpNe, fun _ => ⟨fun hbuf0 => ?_, fun hbufNe => ?_⟩⟩
      · rcases hbufRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
        · have hm2r := arena_absorb_region (by decide)
            (by framecalc using hm2 : (FlintArenaAt arena (ar.bump 24) ⋆ region p 24 ⋆ R) m2)
          refine hQ 0#64 _ m2 (ArenaState.Wf.retire hwf1)
            (ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire (ar.bump 24) (inRange p 24)))
            (Or.inl ⟨rfl, ?_, hm2r⟩)
          intro k; simp only [ArenaState.retire, ArenaState.Delta, ArenaState.bump, false_or, hpEq,
            Nat.add_sub_cancel_left]
        · exact absurd hbuf0 hne
      · rcases hbufRes with ⟨hbuf0, _⟩ | ⟨hbufEq, _, halLe, hwf2, hExt2, hm2⟩
        · exact absurd hbuf0 hbufNe
        · rw [hcAl] at halLe hwf2 hExt2 hm2
          have hbufPtrEq : buf = p + 24#64 := by
            rw [hbufEq, hpEq]; dsimp only [ArenaState.bump];
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have harEq : (ar.bump 24).bump (8 * c) = ar.bump (24 + 8 * c) := by
            simp [ArenaState.bump, Nat.add_assoc]
          have hwfBump : (ar.bump (24 + 8 * c)).Wf := harEq ▸ hwf2
          rw [harEq] at hm2
          have hclt58 : c < 2 ^ 58 := by
            have h1 := hwfBump.1; have h2 := hwfBump.2.1
            dsimp only [ArenaState.bump] at h1 h2; omega
          obtain ⟨ws, hwsLen, hm2Arr⟩ := q_region_to_array64_sep c buf (by omega)
            (by framecalc using hm2 : (region buf (8 * c) ⋆ _) m2)
          obtain ⟨ws3, hws3, hm2h⟩ := q_region_to_array64_sep 3 p (by decide)
            (by framecalc using hm2Arr : (region p 24 ⋆ _) m2)
          rcases ws3 with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hws3
          have hm2h' := sep_mono
            (P' := cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2)
            (fun _ h => by
              simp only [array64, BitVec.add_assoc] at h
              rw [show (8 : BitVec 64) + 8 = 16#64 by decide] at h; framecalc using h)
            (by framecalc using hm2h : (array64 p [w0, w1, w2] ⋆ _) m2)
          obtain ⟨hok0, ms0⟩ := store_cell64 buf (by framecalc using hm2h' : (cell64 p w0 ⋆ _) m2)
          obtain ⟨hok1, ms1⟩ := store_cell64 0#64
            (by framecalc using ms0 : (cell64 (p + 8#64) w1 ⋆ _) (storeMem m2 i64 p buf))
          obtain ⟨hok2, ms2⟩ := store_cell64 cBv
            (by framecalc using ms1 : (cell64 (p + 16#64) w2 ⋆ _)
              (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 0#64))
          have hcBvEq : cBv = BitVec.ofNat 64 ws.length :=
            BitVec.eq_of_toNat_eq (by rw [hcEq, hwsLen, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega)])
          refine ⟨hok0, hok1, hok2, ?_⟩
          rw [hcBvEq] at ms2 ⊢
          have hbufAt : (WithDom (FmpzPolyBufAt p 0 ws) (inRange p (24 + 8 * c)) ⋆
              (FlintArenaAt arena (ar.bump (24 + 8 * c)) ⋆ R))
              (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 0#64) i64
                (p + 16#64) (BitVec.ofNat 64 ws.length)) := by
            have hraw : ((cell64 p buf ⋆ cell64 (p + 8#64) 0#64 ⋆
                cell64 (p + 16#64) (BitVec.ofNat 64 ws.length) ⋆ array64 buf ws) ⋆
                (FlintArenaAt arena (ar.bump (24 + 8 * c)) ⋆ R))
                (storeMem (storeMem (storeMem m2 i64 p buf) i64 (p + 8#64) 0#64) i64
                  (p + 16#64) (BitVec.ofNat 64 ws.length)) := by framecalc using ms2
            obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hraw
            refine sep_iff.mpr ⟨mA, mB, hu, hd, ⟨⟨buf, Nat.zero_le _, by omega, hA⟩, ?_⟩, hB⟩
            have hreg : region p (24 + 8 * c) mA := by
              rw [region_split (by omega)]
              obtain ⟨mH, mArr, huH, hdH, hH, hArr⟩ := sep_iff.mp
                (by framecalc using hA :
                  ((cell64 p buf ⋆ cell64 (p + 8#64) 0#64 ⋆
                    cell64 (p + 16#64) (BitVec.ofNat 64 ws.length)) ⋆ array64 buf ws) mA)
              refine sep_iff.mpr ⟨mH, mArr, huH, hdH, cells3_to_region24_f hH, ?_⟩
              rw [← hbufPtrEq, ← hwsLen]; exact array64_to_region (by omega) hArr
            exact region_to_memDom (by omega) hreg
          exact hQ p (ar.bump (24 + 8 * c)) _ hwfBump (ArenaState.Extends.bump ar _)
            (Or.inr ⟨hpEq, hpNe, rfl, ws, hwsLen, by framecalc using hbufAt⟩)
  · fbranch h0 hnz
    · have h0n : cap.toNat = 0 := q_bv64_eq_zero_toNat h0
      have hcEq1 : c = 1 := by simp [c, h0n]
      wp_unfold; exact hJ 1#64 m ⟨rfl, by rw [hcEq1]; rfl, by omega, by omega⟩
    · have hnzn : cap.toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
      have hcEqN : c = cap.toNat := by simp [c, hnzn]
      wp_unfold; exact hJ cap m ⟨rfl, hcEqN.symm, by omega, by omega⟩

/-! ## 2. Shared Layer-4 Heap & Arena Helpers -/

theorem q_factor_bigRatAt_unpack {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.At st p q ⋆ R) m) :
    ∃ (hn hd : BitVec 64),
      BigInt.Denotes st hn q.num ∧ BigInt.Denotes st hd (q.den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdh, hc, hdn, hdd⟩, hm2⟩ := sep_iff.mp hm
  have hflat : ((cell64 p hn ⋆ cell64 (p + 8#64) hdh) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hc, hm2⟩
  exact ⟨hn, hdh, hdn, hdd, by framecalc using hflat⟩

theorem q_factor_denotes_zero_eq {st : PoolState} {z : Int}
    (hd : BigInt.Denotes st 1#64 z) : z = 0 := by
  rcases hd with ⟨hz, heq⟩ | ⟨_, _, heven, _⟩
  · have h1 := congrArg BitVec.toNat heq
    rw [encodeInline_toNat hz, show (1#64 : BitVec 64).toNat = 1 from rfl] at h1
    unfold isInlineInt at hz; split at h1 <;> omega
  · exact absurd heven (by decide)

theorem q_factor_qqbarCtx_of_arbCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs arb pool st scr cap ⋆ cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
      cell64 poly pool ⋆ cell64 (poly + 8#64) arena ⋆ FlintArenaAt arena ar ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m :=
  qqbarCtxPtrs_of_arbCtx (by framecalc using hm)

theorem q_factor_qqbarCtx_of_polyCtx {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : cap < 2 ^ 58) (h2 : 0 < scr.toNat) (h3 : scr.toNat + cap < 2 ^ 64)
    (hm : (FlintPolyCtxPtrs poly pool arena st ar ⋆ cell64 ctx poly ⋆ cell64 (ctx + 8#64) arb ⋆
      cell64 arb pool ⋆ cell64 (arb + 8#64) scr ⋆ cell64 (arb + 16#64) (BitVec.ofNat 64 cap) ⋆
      region scr cap ⋆ R) m) :
    (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m := by
  unfold FlintPolyCtxPtrs at hm
  exact qqbarCtxPtrs_pack (m := m) h1 h2 h3 (by framecalc using hm)

theorem q_factor_qqbarCtx_restore_scr {ctx poly arb pool arena s0 : BitVec 64} {st : PoolState}
    {ar : ArenaState} {c0 used : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hcap : c0 < 2 ^ 58) (hpos : 0 < s0.toNat) (hfit : s0.toNat + c0 < 2 ^ 64)
    (hle : used ≤ c0)
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar (s0 + BitVec.ofNat 64 used) (c0 - used) ⋆
      region s0 used ⋆ R) m) :
    storeOk m i64 (arb + 8#64) ∧
    storeOk (storeMem m i64 (arb + 8#64) s0) i64 (arb + 16#64) ∧
    (QqbarCtxPtrs ctx poly arb pool arena st ar s0 c0 ⋆ R)
      (storeMem (storeMem m i64 (arb + 8#64) s0) i64 (arb + 16#64) (BitVec.ofNat 64 c0)) := by
  have ha := qqbarCtxPtrs_to_arbCtx (m := m) (by framecalc using hm :
    (QqbarCtxPtrs ctx poly arb pool arena st ar _ _ ⋆ _) m)
  obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := st) (m := m)
    hcap hpos hfit hle (by framecalc using ha)
  exact ⟨hok1, hok2, q_factor_qqbarCtx_of_arbCtx (by framecalc using hmR)⟩

theorem q_factor_bigRat_eq_of_toRat {a b : BigRat} (h : a.toRat = b.toRat) : a = b := by
  cases a; cases b; simp only [BigRat.toRat, Rat.mk'.injEq] at h
  rcases h with ⟨rfl, rfl⟩; rfl

theorem q_factor_fmpzPolyBufAt_to_slotCap {p : BitVec 64} {n : Nat} {ws : List (BitVec 64)}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyBufAt p n ws) d ⋆ R) m) :
    (WithDom (FmpzPolySlotCap p ws.length) d ⋆ R) m :=
  withDom_mono_pred (P' := FmpzPolySlotCap p ws.length) (fun _ h => ⟨n, ws, rfl, h⟩) hm

theorem q_factor_fmpzPolyAtCap_to_memDom {st : PoolState} {p : BitVec 64} {P : FmpzPoly}
    {alloc : Nat} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolyAtCap st p P alloc) d ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (P' := MemDom d) (fun _ h => h.2) hm

theorem q_factor_fmpzPolySlotCap_to_memDom {p : BitVec 64} {alloc : Nat}
    {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap p alloc) d ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (P' := MemDom d) (fun _ h => h.2) hm

theorem q_factor_memDom_emp {m : Mem 64} (h : emp m) : MemDom (fun _ => False) m := by
  have hr : region 0#64 0 m := by rw [region_zero]; exact h
  have hd := region_to_memDom (by decide) hr
  intro k; rw [hd k]; simp [inRange]

theorem q_factor_memDom_merge {d1 d2 : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MemDom d1 ⋆ MemDom d2 ⋆ R) m) : (MemDom (fun k => d1 k ∨ d2 k) ⋆ R) m := by
  have h1 : ((MemDom d1 ⋆ MemDom d2) ⋆ R) m := by framecalc using hm
  exact sep_mono (P' := MemDom (fun k => d1 k ∨ d2 k)) (fun _ h => by
    obtain ⟨m1, m2, hu, _, hd1, hd2⟩ := sep_iff.mp h
    intro k; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff, hd1 k, hd2 k]) h1

theorem q_factor_flintArena_load_top {arena : BitVec 64} {ar : ArenaState}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FlintArenaAt arena ar ⋆ R) m) :
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  unfold FlintArenaAt at hm
  exact loadVal_cell64 (by framecalc using hm)

theorem q_factor_qqbarCtx_load_top {ctx poly arb pool arena scr : BitVec 64} {st : PoolState}
    {ar : ArenaState} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st ar scr cap ⋆ R) m) :
    loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) := by
  obtain ⟨_, _, _, hu⟩ := qqbarCtxPtrs_unpack hm
  exact q_factor_flintArena_load_top (by framecalc using hu)

theorem q_factor_binCapPre_disj {st : PoolState} {qPtr aPtr bPtr : BitVec 64}
    {A B : FmpzPoly} {alloc allocA allocB : Nat} {dQ dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzPolySlotCap qPtr alloc) dQ ⋆
      WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆
      WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R) m) :
    qPtr ≠ aPtr ∧ qPtr ≠ bPtr ∧ aPtr ≠ bPtr ∧
    (FmpzPolyBinCapPre st qPtr aPtr bPtr A B alloc allocA allocB dQ dA dB ⋆ R) m := by
  have hneQA : qPtr ≠ aPtr := by
    intro h; subst h
    have h1 :=
      withDom_elim (by framecalc using hm : (WithDom (FmpzPolySlotCap qPtr alloc) dQ ⋆ _) m)
    have h2 :=
      withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st qPtr A allocA) dA ⋆ _) m)
    obtain ⟨m1, m2, hu, hd, ⟨n1, ws1, _, c1, _, _, hB⟩, hm2⟩ := sep_iff.mp
      (by framecalc using h2 :
        (FmpzPolySlotCap qPtr alloc ⋆ (FmpzPolyAtCap st qPtr A allocA ⋆
          (WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R))) m)
    have hflat : (cell64 qPtr c1 ⋆ FmpzPolyAtCap st qPtr A allocA ⋆
        (cell64 (qPtr + 8#64) (BitVec.ofNat 64 n1) ⋆
          cell64 (qPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
         array64 c1 ws1 ⋆ WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R)) m := by
      have h0 : ((cell64 qPtr c1 ⋆ (cell64 (qPtr + 8#64) (BitVec.ofNat 64 n1) ⋆
          cell64 (qPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 c1 ws1)) ⋆
          (FmpzPolyAtCap st qPtr A allocA ⋆ (WithDom (FmpzPolyAtCap st bPtr B allocB) dB ⋆ R))) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, by framecalc using hB, hm2⟩
      framecalc using h0
    obtain ⟨c2, _, _, _, _, _, _, _, h4⟩ := fmpzPolyAtCap_unpack
      (by framecalc using hflat : (FmpzPolyAtCap st qPtr A allocA ⋆ _) m)
    exact cell64_sep_ne (by framecalc using h4 : (cell64 qPtr c1 ⋆ cell64 qPtr c2 ⋆ _) m) rfl
  have hneQB : qPtr ≠ bPtr := by
    intro h; subst h
    have h1 :=
      withDom_elim (by framecalc using hm : (WithDom (FmpzPolySlotCap qPtr alloc) dQ ⋆ _) m)
    have h2 :=
      withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st qPtr B allocB) dB ⋆ _) m)
    obtain ⟨m1, m2, hu, hd, ⟨n1, ws1, _, c1, _, _, hB⟩, hm2⟩ := sep_iff.mp
      (by framecalc using h2 :
        (FmpzPolySlotCap qPtr alloc ⋆ (FmpzPolyAtCap st qPtr B allocB ⋆
          (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R))) m)
    have hflat : (cell64 qPtr c1 ⋆ FmpzPolyAtCap st qPtr B allocB ⋆
        (cell64 (qPtr + 8#64) (BitVec.ofNat 64 n1) ⋆
          cell64 (qPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆
         array64 c1 ws1 ⋆ WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R)) m := by
      have h0 : ((cell64 qPtr c1 ⋆ (cell64 (qPtr + 8#64) (BitVec.ofNat 64 n1) ⋆
          cell64 (qPtr + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 c1 ws1)) ⋆
          (FmpzPolyAtCap st qPtr B allocB ⋆ (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ R))) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, by framecalc using hB, hm2⟩
      framecalc using h0
    obtain ⟨c2, _, _, _, _, _, _, _, h4⟩ := fmpzPolyAtCap_unpack
      (by framecalc using hflat : (FmpzPolyAtCap st qPtr B allocB ⋆ _) m)
    exact cell64_sep_ne (by framecalc using h4 : (cell64 qPtr c1 ⋆ cell64 qPtr c2 ⋆ _) m) rfl
  have hneAB : aPtr ≠ bPtr := by
    intro h; subst h
    have h1 :=
      withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st aPtr A allocA) dA ⋆ _) m)
    have h2 :=
      withDom_elim (by framecalc using h1 : (WithDom (FmpzPolyAtCap st aPtr B allocB) dB ⋆ _) m)
    obtain ⟨c1, _, _, _, _, _, _, _, hu1⟩ := fmpzPolyAtCap_unpack
      (by framecalc using h2 :
        (FmpzPolyAtCap st aPtr A allocA ⋆ (FmpzPolyAtCap st aPtr B allocB ⋆ _)) m)
    obtain ⟨c2, _, _, _, _, _, _, _, hu2⟩ := fmpzPolyAtCap_unpack
      (by framecalc using hu1 : (FmpzPolyAtCap st aPtr B allocB ⋆ (cell64 aPtr c1 ⋆ _)) m)
    exact cell64_sep_ne (by framecalc using hu2 : (cell64 aPtr c1 ⋆ cell64 aPtr c2 ⋆ _) m) rfl
  refine ⟨hneQA, hneQB, hneAB, ?_⟩
  unfold FmpzPolyBinCapPre; simp only [hneQA, hneQB, hneAB, ↓reduceIte]; framecalc using hm

theorem q_factor_zPolyIsNormal_three {a b c : Int} (hc : c ≠ 0) : zPolyIsNormal [a, b, c] := by
  unfold zPolyIsNormal; simp only [zPolyNormalise, hc, ↓reduceIte]

theorem q_inRange_add_iff {base : BitVec 64} {a b : Nat} (hlt : a + b < 2 ^ 64) (k : BitVec 64) :
    inRange base (a + b) k ↔ inRange base a k ∨ inRange (base + BitVec.ofNat 64 a) b k := by
  unfold inRange
  have hsub : k - (base + BitVec.ofNat 64 a) = (k - base) - BitVec.ofNat 64 a := by
    bv_omega
  rw [hsub]
  have haMod : (BitVec.ofNat 64 a).toNat = a := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsubN : ((k - base) - BitVec.ofNat 64 a).toNat =
      (2 ^ 64 - a + (k - base).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, haMod]
  rw [hsubN]
  have hkb : (k - base).toNat < 2 ^ 64 := (k - base).isLt
  omega

theorem q_factor_conserves_frame {ar ar1 ar2 : ArenaState} {d1 d2 : BitVec 64 → Prop}
    (hwf2 : ar2.Wf) (hExt1 : ar.clearRetired.Extends ar1) (hExt2 : ar1.Extends ar2)
    (hCons : ar1.Conserves ar2 d1 d2)
    (hcov1 : ∀ k, (d1 k ∨ ar1.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k) :
    ∀ k, (d2 k ∨ ar2.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar2.top - ar.top) k := by
  intro k
  have hc := hCons k; have h1 := hcov1 k
  have hbuf1 : ar.bufPtr = ar1.bufPtr := hExt1.1.symm
  have ht1 : ar.top ≤ ar1.top := hExt1.2.2.1
  have ht2 : ar1.top ≤ ar2.top := hExt2.2.2.1
  have hwf2a := hwf2.1; have hwf2b := hwf2.2.1
  have h12 := q_inRange_add_iff (base := ar.bufPtr + BitVec.ofNat 64 ar.top)
    (a := ar1.top - ar.top) (b := ar2.top - ar1.top) (by omega) k
  rw [show ar2.top - ar.top = (ar1.top - ar.top) + (ar2.top - ar1.top) by omega, h12]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show ar.top + (ar1.top - ar.top) = ar1.top by omega,
    hbuf1]
  rw [hbuf1] at h1
  simp only [ArenaState.Delta] at hc
  constructor
  · intro hL
    rcases hc.mp hL with hd1 | hret1 | hdel
    · exact Or.inl (h1.mp (Or.inl hd1))
    · exact Or.inl (h1.mp (Or.inr hret1))
    · exact Or.inr hdel
  · rintro (hA | hB)
    · rcases h1.mpr hA with hd1 | hret1
      · exact hc.mpr (Or.inl hd1)
      · exact hc.mpr (Or.inr (Or.inl hret1))
    · exact hc.mpr (Or.inr (Or.inr hB))

theorem q_factor_qqbarCtx_restore_retired {ctx poly arb pool arena scr : BitVec 64}
    {st : PoolState} {ar arC : ArenaState} {cap : Nat} {dOld dNew : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwfC : arC.Wf) (hExtC : ar.clearRetired.Extends arC)
    (hConsC : ar.clearRetired.Conserves arC dOld dNew)
    (hm : (QqbarCtxPtrs ctx poly arb pool arena st arC scr cap ⋆ MemDom ar.retired ⋆ R) m) :
    let arF := arC.retire ar.retired
    arF.Wf ∧ ar.Extends arF ∧ ar.Conserves arF dOld dNew ∧
    (QqbarCtxPtrs ctx poly arb pool arena st arF scr cap ⋆ R) m := by
  refine ⟨ArenaState.Wf.retire hwfC,
    ⟨hExtC.1, hExtC.2.1, hExtC.2.2.1, fun _ h => Or.inr h⟩,
    fun k => ?_, ?_⟩
  · have hc := hConsC k
    simp only [ArenaState.retire, ArenaState.clearRetired, ArenaState.Delta, false_or] at hc ⊢
    constructor
    · rintro (hd | hrC | hr0)
      · rcases hc.mp (Or.inl hd) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rcases hc.mp (Or.inr hrC) with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl hr0)
    · rintro (h1 | hr0 | h2)
      · rcases hc.mpr (Or.inl h1) with hd | hrC
        · exact Or.inl hd
        · exact Or.inr (Or.inl hrC)
      · exact Or.inr (Or.inr hr0)
      · rcases hc.mpr (Or.inr h2) with hd | hrC
        · exact Or.inl hd
        · exact Or.inr (Or.inl hrC)
  · obtain ⟨h1, h2, h3, hu⟩ := qqbarCtxPtrs_unpack
      (by framecalc using hm : (QqbarCtxPtrs ctx poly arb pool arena st arC scr cap ⋆ _) m)
    unfold FlintArenaAt at hu
    have hmg := q_factor_memDom_merge
      (by framecalc using hu : (MemDom arC.retired ⋆ MemDom ar.retired ⋆ _) m)
    exact qqbarCtxPtrs_pack (m := m) h1 h2 h3
      (by unfold FlintArenaAt ArenaState.retire; framecalc using hmg)

/-! ## 3. Fn 42: `qqbar_verify_factor_div` -/

theorem qqbar_verify_factor_div_wp (Γ : Env)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hDivex : Γ.Has "fmpz_poly_divexact" fmpzPolyDivexactCapSpec)
    (hMaxBits : Γ.Has "qqbar_poly_max_bits" qqbarPolyMaxBitsSpec)
    (hEval : Γ.Has "qqbar_eval_poly_acb" qqbarEvalPolyAcbFullSpec)
    (hAcbCon0 : Γ.Has "acb_contains_zero" acbContainsZeroFullSpec) :
    ∀ xs m Q X, qqbarVerifyFactorDivSpec xs m Q X →
      Func.wp Γ qqbar_verify_factor_div.body xs m Q X := by
  rintro ⟨ctx, pPtr, facPtr, zPtr, wpIn, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, Fac, allocP, allocF,
     dP, dF, vz, R, hwfSt, hwfAr, hm, hQ⟩
  dsimp only [Func.wp, qqbar_verify_factor_div, qqbar_verify_factor_div_body]
  have hmEnt := qqbarCtxPtrs_enter_frame (by framecalc using hm :
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hmEnt :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar.clearRetired scrPtr scrCap ⋆ _) m)
  have hwfAr0 : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
  have hldTop :=
    q_factor_flintArena_load_top (by framecalc using hu :
      (FlintArenaAt arenaPtr ar.clearRetired ⋆ _) m)
  have hReadsP := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hu : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m)
  obtain ⟨_, _, _, _, _, _, hltP, _, _, hldLenP, _, _⟩ := hReadsP
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hu),
    arenaPtr, loadVal_cell64 (by framecalc using hu),
    arbPtr, loadVal_cell64 (by framecalc using hu),
    BitVec.ofNat 64 ar.top, hldTop, BitVec.ofNat 64 P.length, hldLenP, ?_⟩
  refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, hwfAr0,
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
    by framecalc using hu, fun cof ar1 m1 hwfAr1 hExtAr1 hcofRes => ?_⟩
  dsimp only; wp_unfold
  have hldScr1 : loadVal m1 i64 (arbPtr + 8#64) = some scrPtr := by
    rcases hcofRes with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
      exact loadVal_cell64 (by framecalc using h)
  have hldCap1 : loadVal m1 i64 (arbPtr + 16#64) = some (BitVec.ofNat 64 scrCap) := by
    rcases hcofRes with ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
      exact loadVal_cell64 (by framecalc using h)
  refine ⟨scrPtr, hldScr1, BitVec.ofNat 64 scrCap, hldCap1, ?_⟩
  let JoinInv : BitVec 64 → Mem 64 → Prop := fun okJ mJ =>
    ∃ (stJ : PoolState) (arJ : ArenaState) (used : Nat) (dDead : BitVec 64 → Prop),
      (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧
      arJ.bufPtr = ar.bufPtr ∧ arJ.cap = ar.cap ∧ ar.top ≤ arJ.top ∧ used ≤ scrCap ∧
      (∀ k, (dDead k ∨ arJ.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arJ.top - ar.top) k) ∧
      (okJ = 1#64 → Fac ≠ [] ∧ ∃ Cof : FmpzPoly, zPolyMul Cof Fac = P ∧
        ∀ w : CComplex, vz.contains w → evalZPolyC Cof w ≠ (0, 0)) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ MemDom dDead ⋆ MemDom ar.retired ⋆
       WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆
       WithDom (FmpzPolyAtCap stJ facPtr Fac allocF) dF ⋆
       AcbAt stJ zPtr vz ⋆ R) mJ
  have hJoinBody : ∀ okJ mJ, JoinInv okJ mJ →
      storeOk mJ i64 (arbPtr + 8#64) ∧
      storeOk (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64) ∧
      storeOk (storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap)) i64 (arenaPtr + 8#64) ∧
      Q (okJ, ()) (storeMem (storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr)
        i64 (arbPtr + 16#64) (BitVec.ofNat 64 scrCap)) i64 (arenaPtr + 8#64)
        (BitVec.ofNat 64 ar.top)) := by
    rintro okJ mJ ⟨stJ, arJ, used, dDead, h01, hwfJ, hExtJ, hwfArJ, hbuf, hcap, htop, hleU,
      hcov, hSnd, hmJ⟩
    obtain ⟨hok1, hok2, hmS⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos hscrFit
      hleU (by framecalc using hmJ)
    obtain ⟨hok3, hmA⟩ := qqbarCtxPtrs_release_frame
      (m := storeMem (storeMem mJ i64 (arbPtr + 8#64) scrPtr) i64 (arbPtr + 16#64)
        (BitVec.ofNat 64 scrCap))
      hwfArJ hbuf hcap htop hcov (by framecalc using hmS)
    exact ⟨hok1, hok2, hok3, hQ okJ stJ _ h01 hwfJ hExtJ hSnd (by framecalc using hmA)⟩
  have h80Al : (((if (80 : BitVec 64).toNat = 0 then 8 else (80 : BitVec 64).toNat) + 7) / 8) * 8 =
    80 := by decide
  rcases hcofRes with ⟨rfl, hCons0, hm1⟩ | ⟨hcofEq, hcofNe, har1Eq, wsC, hwsCLen, hm1⟩
  · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hm1,
      fun ev m2 hevRes => ?_⟩
    dsimp only; fjoin_vars (inv := fun okJ mJ => JoinInv okJ mJ)
    · intro hI; wp_unfold; exact hJoinBody _ _ hI
    · fbranch h0 hnz
      · exact absurd rfl h0
      · rcases hevRes with ⟨_, hm2⟩ | ⟨_, _, h80Le, hm2⟩
        · have hctx := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
          exact hJ 0#64 m2 ⟨st, ar1, 0, fun _ =>
            False, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
            hwfAr1, hExtAr1.1, hExtAr1.2.1, hExtAr1.2.2.1, Nat.zero_le _,
            fun k => by simpa [ArenaState.clearRetired, ArenaState.Delta] using hCons0 k,
            fun h => absurd h (by decide), by
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                region_zero]
              have hEmp :=
                sep_mono (P' := MemDom (fun _ => False)) (fun _ h => q_factor_memDom_emp h)
                (by framecalc using hctx : (emp ⋆ _) m2)
              framecalc using hEmp⟩
        · rw [h80Al] at h80Le hm2
          have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
          have hctx := qqbarCtxPtrs_pack (m := m2) hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hm2)
          exact hJ 0#64 m2 ⟨st, ar1, 80, fun _ =>
            False, Or.inl rfl, hwfSt, PoolState.Extends.refl st,
            hwfAr1, hExtAr1.1, hExtAr1.2.1, hExtAr1.2.2.1, h80Le,
            fun k => by simpa [ArenaState.clearRetired, ArenaState.Delta] using hCons0 k,
            fun h => absurd h (by decide), by
              have hEmp :=
                sep_mono (P' := MemDom (fun _ => False)) (fun _ h => q_factor_memDom_emp h)
                (by framecalc using hctx : (emp ⋆ _) m2)
              framecalc using hEmp⟩
  · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hm1,
      fun ev m2 hevRes => ?_⟩
    dsimp only; fjoin_vars (inv := fun okJ mJ => JoinInv okJ mJ)
    · intro hI; wp_unfold; exact hJoinBody _ _ hI
    · fbranch hcofNz hcofZ
      · fbranch hevNz hevZ
        · rcases hevRes with ⟨h0, _⟩ | ⟨hevEq, _, h80Le, hm2⟩
          · exact absurd h0 hevNz
          · rw [h80Al] at h80Le hm2
            have hsub := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
            have hevSlot := sep_mono (P' := AcbSlot scrPtr) (fun _ h => q_region80_to_acbSlot h)
              (by framecalc using hm2 : (region scrPtr 80 ⋆ _) m2)
            let cSz :=
              if (BitVec.ofNat 64 P.length).toNat = 0 then 1 else (BitVec.ofNat 64 P.length).toNat
            have hcSzGe : P.length ≤ cSz := by
              dsimp only [cSz]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)];
              split <;> omega
            have hcofSlot := q_factor_fmpzPolyBufAt_to_slotCap
              (by framecalc using hevSlot : (WithDom (FmpzPolyBufAt cof 0 wsC) _ ⋆ _) m2)
            obtain ⟨hneCP, hneCF, hnePF, hBinPre⟩ := q_factor_binCapPre_disj
              (by framecalc using hcofSlot :
                (WithDom (FmpzPolySlotCap cof wsC.length) _ ⋆
                 WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
                 WithDom (FmpzPolyAtCap st facPtr Fac allocF) dF ⋆ _) m2)
            wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hBinPre), ?_⟩
            refine wp_call_spec hDivex ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, arenaPtr, st, ar1, P, Fac, wsC.length, allocP, allocF,
              inRange cof (24 + 8 * cSz), dP, dF, _, hwfSt, hwfAr1,
              by unfold FlintPolyCtxPtrs; framecalc using hBinPre,
              fun rcD st1 ar2 allocC dC m3 _ hwf1 hExt1 hwfAr2 hExtAr2 hCons2 hNoRe =>
                ⟨fun h1 Cof hFacNe hMul hm3 => ?_, fun h0 hm3 => ?_⟩⟩
            · subst h1; unfold FmpzPolyBinCapPost FmpzPolyBinCapRest at hm3
              simp only [hneCP, hneCF, hnePF, ↓reduceIte] at hm3
              dsimp only; fbranch hdOk hdBad
              · have hcov1 : ∀ k, (inRange cof (24 + 8 * cSz) k ∨ ar1.retired k) ↔
                    inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k := by
                  intro k; rw [har1Eq, hcofEq]
                  simp only [ArenaState.bump, ArenaState.clearRetired, or_false,
                    Nat.add_sub_cancel_left]; rfl
                have hcov2 := q_factor_conserves_frame hwfAr2 hExtAr1 hExtAr2 hCons2 hcov1
                have hExtZ := sep_mono (P' := AcbAt st1 zPtr vz) (fun _ h => q_acbAt_mono hExt1 h)
                  (by framecalc using hm3 : (AcbAt st zPtr vz ⋆ _) m3)
                have hctx3 :=
                  q_factor_qqbarCtx_of_polyCtx (m :=
                    m3) hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hExtZ)
                have hldPool3 : loadVal m3 i64 arbPtr = some poolPtr := by
                  obtain ⟨_, _, _, hu3⟩ :=
                    qqbarCtxPtrs_unpack (by framecalc using hctx3 :
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar2 _ _ ⋆ _) m3)
                  exact loadVal_cell64 (by framecalc using hu3)
                wp_unfold; refine ⟨poolPtr, hldPool3, ?_⟩
                refine wp_call_spec hMaxBits ?_; dsimp only [vals, Arg.val]
                refine ⟨st1, Cof, allocC, dC, _, hwf1,
                  by obtain ⟨_, _, _, hu3⟩ :=
                    qqbarCtxPtrs_unpack (by framecalc using hctx3 :
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar2 _ _ ⋆ _) m3)
                     framecalc using hu3, fun _ => ?_⟩
                dsimp only; wp_unfold
                have hReadsC := fmpzPolyAtCap_reads (m := m3) (by
                  have h1 :=
                    withDom_elim (by framecalc using hctx3 :
                      (WithDom (FmpzPolyAtCap st1 cof Cof allocC) dC ⋆ _) m3)
                  framecalc using h1 : (FmpzPolyAtCap st1 cof Cof allocC ⋆ _) m3)
                obtain ⟨_, _, _, _, _, _, _, _, _, hldLenC, _, _⟩ := hReadsC
                refine ⟨BitVec.ofNat 64 Cof.length, hldLenC, ?_⟩
                refine wp_join_group (fun xs mJ => JoinInv xs.1 mJ)
                  (fun _ xs mJ hI => by wp_unfold; exact hJ xs.1 mJ hI) (fun Js hJs => ?_)
                have ha3 :=
                  qqbarCtxPtrs_to_arbCtx (m :=
                    m3) (by framecalc using hctx3 :
                      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar2 _ _ ⋆ _) m3)
                wp_unfold; refine wp_call_spec hEval ?_; dsimp only [vals, Arg.val]
                refine ⟨poolPtr, scrPtr + 80#64, scrCap - 80, st1, Cof, allocC,
                  dC, vz, _, hwf1, by rw [hevEq]; framecalc using ha3,
                  fun rcE st2 vEv m4 _ hwf2 hExt2 => ⟨fun h1' hevC hm4 => ?_, fun h0' hm4 => ?_⟩⟩
                · subst h1'; rw [hevEq] at hm4; dsimp only; fbranch hevOk hevBad
                  · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                    have hctx4 := q_factor_qqbarCtx_of_arbCtx (m := m4) (by framecalc using hm4)
                    obtain ⟨_, _, _, hu4⟩ :=
                      qqbarCtxPtrs_unpack (by framecalc using hctx4 :
                        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar2 _ _ ⋆ _) m4)
                    wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hu4), ?_⟩
                    refine wp_call_spec hAcbCon0 ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, vEv, _, hwf2, by rw [hevEq]; framecalc using hu4,
                      fun rcZ _ hNoZ => ?_⟩
                    dsimp only
                    have hreg80 :=
                      q_acbAt_to_region80_sep (by framecalc using hctx4 :
                        (AcbAt st2 scrPtr vEv ⋆ _) m4)
                    have hdead :=
                      q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hreg80 :
                        (WithDom (FmpzPolyAtCap st2 cof Cof allocC) dC ⋆ _) m4)
                    have hp2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
                      (fun _ h =>
                        q_fmpzPolyAtCap_withDom_mono hExt2 h) (by framecalc using hdead :
                          (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m4)
                    have hf2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 facPtr Fac allocF) dF)
                      (fun _ h =>
                        q_fmpzPolyAtCap_withDom_mono hExt2 h) (by framecalc using hp2 :
                          (WithDom (FmpzPolyAtCap st1 facPtr Fac allocF) dF ⋆ _) m4)
                    fbranch hnz0 hz0
                    · exact hJs (1#64, ()) m4 ⟨st2, ar2, 80, dC, Or.inr rfl, hwf2,
                        hExt12, hwfAr2, hExtAr2.1.trans hExtAr1.1, hExtAr2.2.1.trans hExtAr1.2.1,
                        Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1, h80Le, hcov2,
                        fun _ => ⟨hFacNe, Cof, hMul, fun w hw h0w => hNoZ hnz0 (h0w ▸ hevC w hw)⟩,
                        by framecalc using hf2⟩
                    · exact hJs (0#64, ()) m4 ⟨st2, ar2, 80, dC, Or.inl rfl, hwf2,
                        hExt12, hwfAr2, hExtAr2.1.trans hExtAr1.1, hExtAr2.2.1.trans hExtAr1.2.1,
                        Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1, h80Le, hcov2,
                        (fun h => by cases h), by framecalc using hf2⟩
                  · exact absurd hevBad (by decide)
                · subst h0'; rw [hevEq] at hm4; dsimp only; fbranch hevOk hevBad
                  · exact absurd hevOk (by decide)
                  · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                    have hctx4 := q_factor_qqbarCtx_of_arbCtx (m := m4) (by framecalc using hm4)
                    have hreg80 :=
                      sep_mono (P' := region scrPtr 80) (fun _ h => q_acbSlot_to_region80 h)
                      (by framecalc using hctx4 : (AcbSlot scrPtr ⋆ _) m4)
                    have hdead :=
                      q_factor_fmpzPolyAtCap_to_memDom (by framecalc using hreg80 :
                        (WithDom (FmpzPolyAtCap st2 cof Cof allocC) dC ⋆ _) m4)
                    have hp2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
                      (fun _ h =>
                        q_fmpzPolyAtCap_withDom_mono hExt2 h) (by framecalc using hdead :
                          (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m4)
                    have hf2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 facPtr Fac allocF) dF)
                      (fun _ h =>
                        q_fmpzPolyAtCap_withDom_mono hExt2 h) (by framecalc using hp2 :
                          (WithDom (FmpzPolyAtCap st1 facPtr Fac allocF) dF ⋆ _) m4)
                    exact hJs (0#64, ()) m4 ⟨st2, ar2, 80, dC, Or.inl rfl, hwf2,
                      hExt12, hwfAr2, hExtAr2.1.trans hExtAr1.1, hExtAr2.2.1.trans hExtAr1.2.1,
                      Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1, h80Le, hcov2,
                      (fun h => by cases h), by framecalc using hf2⟩
              · exact absurd hdBad (by decide)
            · subst h0; unfold FmpzPolyBinCapFail FmpzPolyBinCapRest at hm3
              simp only [hneCP, hneCF, hnePF, ↓reduceIte] at hm3
              dsimp only; fbranch hdOk hdBad
              · exact absurd hdOk (by decide)
              · have hExtZ := sep_mono (P' := AcbAt st1 zPtr vz) (fun _ h => q_acbAt_mono hExt1 h)
                  (by framecalc using hm3 : (AcbAt st zPtr vz ⋆ _) m3)
                have hctx3 :=
                  q_factor_qqbarCtx_of_polyCtx (m :=
                    m3) hsub.1 hsub.2.1 hsub.2.2 (by framecalc using hExtZ)
                have hreg80 :=
                  sep_mono (P' := region scrPtr 80) (fun _ h => q_acbSlot_to_region80 h)
                  (by framecalc using hctx3 : (AcbSlot scrPtr ⋆ _) m3)
                have hdead :=
                  q_factor_fmpzPolySlotCap_to_memDom (by framecalc using hreg80 :
                    (WithDom (FmpzPolySlotCap cof allocC) dC ⋆ _) m3)
                have hcov1 : ∀ k, (inRange cof (24 + 8 * cSz) k ∨ ar1.retired k) ↔
                    inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k := by
                  intro k; rw [har1Eq, hcofEq]
                  simp only [ArenaState.bump, ArenaState.clearRetired, or_false,
                    Nat.add_sub_cancel_left]; rfl
                have hcov2 := q_factor_conserves_frame hwfAr2 hExtAr1 hExtAr2 hCons2 hcov1
                exact hJ 0#64 m3 ⟨st1, ar2, 80, dC, Or.inl rfl, hwf1,
                  hExt1, hwfAr2, hExtAr2.1.trans hExtAr1.1, hExtAr2.2.1.trans hExtAr1.2.1,
                  Nat.le_trans hExtAr1.2.2.1 hExtAr2.2.2.1, h80Le, hcov2,
                  fun h => absurd h (by decide), by framecalc using hdead⟩
        · rcases hevRes with ⟨_, hm2⟩ | ⟨_, hne, _⟩
          · let cSz :=
              if (BitVec.ofNat 64 P.length).toNat = 0 then 1 else (BitVec.ofNat 64 P.length).toNat
            have hctx := qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
            have hdead := sep_mono (P' := MemDom (inRange cof (24 + 8 * cSz))) (fun _ h => h.2)
              (by framecalc using hctx : (WithDom (FmpzPolyBufAt cof 0 wsC) _ ⋆ _) m2)
            have hcov1 : ∀ k, (inRange cof (24 + 8 * cSz) k ∨ ar1.retired k) ↔
                inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k := by
              intro k; rw [har1Eq, hcofEq]
              simp only [ArenaState.bump, ArenaState.clearRetired, or_false,
                Nat.add_sub_cancel_left]; rfl
            exact hJ 0#64 m2 ⟨st, ar1, 0, inRange cof (24 + 8 * cSz), Or.inl rfl, hwfSt,
              PoolState.Extends.refl st, hwfAr1, hExtAr1.1, hExtAr1.2.1, hExtAr1.2.2.1,
              Nat.zero_le _, hcov1, fun h => absurd h (by decide), by
                rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                  region_zero]
                framecalc using hdead⟩
          · exact absurd hevZ hne
      · exact absurd hcofZ hcofNe

/-! ## 4. Fn 43: `qqbar_find_exact_rat_root` -/

private theorem find_rat_split104 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 80 ⋆ region (p + 80#64) 16 ⋆ region (p + 96#64) 8 ⋆ R) m) :
    (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ BigRat.Slot (p + 80#64) ⋆
     (fun m' => ∃ w, cell64 (p + 96#64) w m') ⋆ R) m := by
  have h1 : (region p (40 + 40) ⋆ (region (p + 80#64) 16 ⋆ region (p + 96#64) 8 ⋆ R)) m := by
    framecalc using h
  rw [region_split (by decide)] at h1
  have s0 := sep_mono (P' := ArbSlot p) (fun _ x => q_region40_to_arbSlot x)
    (by framecalc using h1 : (region p 40 ⋆ _) m)
  have s1 := sep_mono (P' := ArbSlot (p + 40#64)) (fun _ x => q_region40_to_arbSlot x)
    (by framecalc using s0 : (region (p + 40#64) 40 ⋆ _) m)
  have sr := sep_mono (P' := BigRat.Slot (p + 80#64)) (fun _ x => q_region16_to_bigRatSlot x)
    (by framecalc using s1 : (region (p + 80#64) 16 ⋆ _) m)
  have sc := sep_mono (P' := fun m' => ∃ w, cell64 (p + 96#64) w m')
    (fun _ x => q_region8_to_cell64 x) (by framecalc using sr : (region (p + 96#64) 8 ⋆ _) m)
  framecalc using sc

private theorem find_rat_collapse104 {p w : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ BigRat.Slot (p + 80#64) ⋆
      cell64 (p + 96#64) w ⋆ R) m) : (region p 104 ⋆ R) m := by
  have r0 := sep_mono (P' := region p 40) (fun _ x => q_arbSlot_to_region40 x)
    (by framecalc using h : (ArbSlot p ⋆ _) m)
  have r1 := sep_mono (P' := region (p + 40#64) 40) (fun _ x => q_arbSlot_to_region40 x)
    (by framecalc using r0 : (ArbSlot (p + 40#64) ⋆ _) m)
  have r2 := sep_mono (P' := region (p + 80#64) 16) (fun _ x => q_bigRatSlot_to_region16 x)
    (by framecalc using r1 : (BigRat.Slot (p + 80#64) ⋆ _) m)
  have r3 := sep_mono (P' := region (p + 96#64) 8) (fun _ x => cell64_to_region x)
    (by framecalc using r2 : (cell64 (p + 96#64) w ⋆ _) m)
  have u1 := region_merge_step (m := m) (a := 40) (b := 40) (by decide)
    (by framecalc using r3 : (region p 40 ⋆ region (p + 40#64) 40 ⋆ _) m)
  have u2 := region_merge_step (m := m) (a := 80) (b := 16) (by decide)
    (by framecalc using u1 : (region p 80 ⋆ region (p + 80#64) 16 ⋆ _) m)
  have u3 := region_merge_step (m := m) (a := 96) (b := 8) (by decide)
    (by framecalc using u2 : (region p 96 ⋆ region (p + 96#64) 8 ⋆ _) m)
  framecalc using u3

private theorem q_arbSlot_arbAt_ne {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro h; subst h
  have h1 := sep_mono (P' := region p 40) (fun _ x => q_arbSlot_to_region40 x)
    (by framecalc using hm : (ArbSlot p ⋆ _) m)
  have h2 := sep_mono (P' := region p 40) (fun _ x => q_arbSlot_to_region40 (q_arbAt_to_slot x))
    (by framecalc using h1 : (ArbAt st p v ⋆ _) m)
  have h3 : (region p (8 + 32) ⋆ region p (8 + 32) ⋆ R) m := by framecalc using h2
  rw [region_split (by decide)] at h3
  obtain ⟨m1, m2, hu, hd, hr1, hm2⟩ :=
    sep_iff.mp (by framecalc using h3 :
      (region p 8 ⋆ (region p 8 ⋆ (region (p + 8#64) 32 ⋆ region (p + 8#64) 32 ⋆ R))) m)
  obtain ⟨w1, hc1⟩ := q_region8_to_cell64 hr1
  obtain ⟨m3, m4, hu2, hd2, hr2, hm4⟩ := sep_iff.mp hm2
  obtain ⟨w2, hc2⟩ := q_region8_to_cell64 hr2
  have hflat :
    (cell64 p w1 ⋆ (cell64 p w2 ⋆ (region (p + 8#64) 32 ⋆ region (p + 8#64) 32 ⋆ R))) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hc1, sep_iff.mpr ⟨m3, m4, hu2, hd2, hc2, hm4⟩⟩
  exact cell64_sep_ne (by framecalc using hflat : (cell64 p w1 ⋆ cell64 p w2 ⋆ _) m) rfl

private theorem q_arbAt_arbAt_ne {st : PoolState} {p q : BitVec 64} {u v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st p u ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  have hs := q_arbAt_to_slot_sep (by framecalc using hm : (ArbAt st p u ⋆ _) m)
  exact q_arbSlot_arbAt_ne (st := st) (v := v) (R := R) (m := m) (by framecalc using hs)

theorem qqbar_find_exact_rat_root_wp (Γ : Env)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hArbSetZ : Γ.Has "arb_set_fmpz" arbSetFmpzFullSpec)
    (hArbMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hArbUniqZ : Γ.Has "arb_get_unique_fmpz" arbGetUniqueFmpzFullSpec)
    (hBrNorm : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hEvalQ : Γ.Has "fmpz_poly_evaluate_fmpq" fmpzPolyEvaluateFmpqCapSpec) :
    ∀ xs m Q X, qqbarFindExactRatRootSpec xs m Q X →
      Func.wp Γ qqbar_find_exact_rat_root.body xs m Q X := by
  rintro ⟨ac, rPtr, pPtr, xPtr, wpIn, ⟨⟩⟩ m Q X
    ⟨pool, scrPtr, scrCap, st, P, allocP, dP, vx, R, hwf, hPlen1, hm, hQ⟩
  dsimp only [Func.wp, qqbar_find_exact_rat_root, qqbar_find_exact_rat_root_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hctxA⟩ := arbCtxPtrs_to_acbCtx
    (by framecalc using hm : (ArbCtxPtrs ac pool st scrPtr scrCap ⋆ _) m)
  have hReadsP := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hm : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m)
  obtain ⟨cPtr, hs, _, hPnorm, hhsLen, _, hltP, hdenP, hldC, hldLen, _, hldE⟩ := hReadsP
  have hdeg8 : (BitVec.ofNat 64 P.length - 1#64) * 8 = BitVec.ofNat 64 (8 * (P.length - 1)) := by
    apply BitVec.eq_of_toNat_eq
    have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h1Le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hlcLoad : loadVal m i64 (cPtr + (BitVec.ofNat 64 P.length - 1#64) * 8) =
      some (hs[P.length - 1]'(by omega)) := by rw [hdeg8]; exact hldE (P.length - 1) (by omega)
  have hlcDen : BigInt.Denotes st (hs[P.length - 1]'(by omega)) (P[P.length - 1]'(by omega)) :=
    BigIntListDenotes.getElem hdenP (P.length - 1) (by omega) (by omega)
  have hlcNz : P[P.length - 1]'(by omega) ≠ 0 := by
    have hPne : P ≠ [] := fun h0 => by simp [h0] at hPlen1
    have hlast := zPolyIsNormal_last_ne_zero hPnorm hPne
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hlast; exact hlast
  wp_unfold;
  refine ⟨pool,
    arbCtxPtrs_load_pool (by framecalc using hm : (ArbCtxPtrs ac pool st scrPtr scrCap ⋆ _) m),
    cPtr, hldC, BitVec.ofNat 64 P.length, hldLen,
    hs[P.length - 1]'(by omega), hlcLoad,
    scrPtr, arbCtxPtrs_load_scr (by framecalc using hm :
      (ArbCtxPtrs ac pool st scrPtr scrCap ⋆ _) m),
    BitVec.ofNat 64 scrCap, arbCtxPtrs_load_cap (by framecalc using hm :
      (ArbCtxPtrs ac pool st scrPtr scrCap ⋆ _) m), ?_⟩
  let JoinInv : BitVec 64 → Mem 64 → Prop := fun hitJ mJ =>
    ∃ (stJ : PoolState) (used : Nat) (qJ : Rat),
      (hitJ = 0#64 ∨ hitJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ used ≤ scrCap ∧
      (hitJ = 1#64 → evalZPoly P qJ = 0 ∧
        (ArbCtxPtrs ac pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
         region scrPtr used ⋆ BigRat.AtRat stJ rPtr qJ ⋆
         WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ ArbAt stJ xPtr vx ⋆ R) mJ) ∧
      (hitJ = 0#64 →
        (ArbCtxPtrs ac pool stJ (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
         region scrPtr used ⋆ BigRat.Slot rPtr ⋆
         WithDom (FmpzPolyAtCap stJ pPtr P allocP) dP ⋆ ArbAt stJ xPtr vx ⋆ R) mJ)
  have hJoinBody : ∀ hitJ mJ, JoinInv hitJ mJ →
      storeOk mJ i64 (ac + 8#64) ∧
      storeOk (storeMem mJ i64 (ac + 8#64) scrPtr) i64 (ac + 16#64) ∧
      Q (hitJ, ()) (storeMem (storeMem mJ i64 (ac + 8#64) scrPtr) i64 (ac + 16#64)
        (BitVec.ofNat 64 scrCap)) := by
    rintro hitJ mJ ⟨stJ, used, qJ, h01, hwfJ, hExtJ, hleU, h1, h0⟩
    rcases h01 with rfl | rfl
    · have hm0 := h0 rfl
      obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
        hcap58 hscrPos hscrFit hleU (by framecalc using hm0)
      exact ⟨hok1, hok2, (hQ 0#64 stJ 0 _ (Or.inl rfl) hwfJ hExtJ).2 rfl (by framecalc using hmR)⟩
    · obtain ⟨hev0, hm1⟩ := h1 rfl
      obtain ⟨hok1, hok2, hmR⟩ := arbCtxPtrs_restore_region (pool := pool) (st := stJ) (m := mJ)
        hcap58 hscrPos hscrFit hleU (by framecalc using hm1)
      exact ⟨hok1, hok2,
        (hQ 1#64 stJ qJ _ (Or.inr rfl) hwfJ hExtJ).1 rfl hev0 (by framecalc using hmR)⟩
  have hFail : ∀ (used : Nat) (mF : Mem 64), used ≤ scrCap →
      (AcbCtxPtrs ac pool st (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆
       region scrPtr used ⋆ BigRat.Slot rPtr ⋆
       WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ ArbAt st xPtr vx ⋆ R) mF →
      JoinInv 0#64 mF := fun used mF hle hmF => by
    have hb := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit hle
    have ha := acbCtxPtrs_to_arbCtx (m := mF) hb.1 hb.2.1 hb.2.2
      (by framecalc using hmF : (AcbCtxPtrs ac pool st _ _ ⋆ _) mF)
    exact ⟨st, used, 0, Or.inl rfl, hwf, PoolState.Extends.refl st, hle,
      fun h => absurd h (by decide), fun _ => by framecalc using ha⟩
  have h80Al :
    (((if (2 * 40 : BitVec 64).toNat = 0 then 8 else (2 * 40 : BitVec 64).toNat) + 7) / 8) * 8 =
      80 := by decide
  have h16Al : (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
    16 := by decide
  have h8Al : (((if (8 : BitVec 64).toNat = 0 then 8 else (8 : BitVec 64).toNat) + 7) / 8) * 8 =
    8 := by decide
  refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, scrPtr, scrCap,
    BiPool.At pool st ⋆ BigRat.Slot rPtr ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
    ArbAt st xPtr vx ⋆ R, hcap58, hscrPos, hscrFit,
    by unfold AcbCtxPtrs at hctxA; framecalc using hctxA, fun aw m1 hawRes => ?_⟩
  dsimp only
  rcases hawRes with ⟨rfl, hm1⟩ | ⟨hawEq, hawNe, h80Le, hm1⟩
  · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hm1,
      fun ev m2 hevRes => ?_⟩
    dsimp only
    rcases hevRes with ⟨_, hm2⟩ | ⟨_, _, h16Le, hm2⟩
    · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hm2,
        fun ms m3 hmsRes => ?_⟩
      dsimp only; fjoin_vars (inv := fun hitJ mJ => JoinInv hitJ mJ)
      · intro hI; wp_unfold; exact hJoinBody _ _ hI
      · fbranch h0 hnz
        · exact absurd rfl h0
        · rcases hmsRes with ⟨_, hm3⟩ | ⟨_, _, h8Le, hm3⟩
          · exact hJ 0#64 m3 (hFail 0 m3 (Nat.zero_le _) (by
              unfold AcbCtxPtrs
              rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                region_zero]
              framecalc using hm3))
          · rw [h8Al] at h8Le hm3
            exact hJ 0#64 m3 (hFail 8 m3 h8Le (by unfold AcbCtxPtrs; framecalc using hm3))
    · rw [h16Al] at h16Le hm2; have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
      refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr + 16#64, scrCap - 16, _, hs1.1, hs1.2.1, hs1.2.2,
        by framecalc using hm2, fun ms m3 hmsRes => ?_⟩
      dsimp only; fjoin_vars (inv := fun hitJ mJ => JoinInv hitJ mJ)
      · intro hI; wp_unfold; exact hJoinBody _ _ hI
      · fbranch h0 hnz
        · exact absurd rfl h0
        · rcases hmsRes with ⟨_, hm3⟩ | ⟨_, _, h8Le, hm3⟩
          · exact hJ 0#64 m3 (hFail 16 m3 h16Le (by unfold AcbCtxPtrs; framecalc using hm3))
          · rw [h8Al] at h8Le hm3
            rw [show scrPtr + 16#64 + 8#64 = scrPtr + 24#64 by rw [BitVec.add_assoc]; rfl,
                show scrCap - 16 - 8 = scrCap - 24 by omega] at hm3
            have h24 := region_merge_step (m := m3) (a := 16) (b := 8) (by decide)
              (by framecalc using hm3 : (region scrPtr 16 ⋆ region (scrPtr + 16#64) 8 ⋆ _) m3)
            exact hJ 0#64 m3 (hFail 24 m3 (by omega) (by unfold AcbCtxPtrs; framecalc using h24))
  · rw [h80Al] at h80Le hm1; have hs1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h80Le
    refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, scrPtr + 80#64, scrCap - 80, _, hs1.1, hs1.2.1, hs1.2.2,
      by framecalc using hm1, fun ev m2 hevRes => ?_⟩
    dsimp only
    rcases hevRes with ⟨rfl, hm2⟩ | ⟨hevEq, hevNe, h16Le, hm2⟩
    · refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr + 80#64, scrCap - 80, _, hs1.1, hs1.2.1, hs1.2.2,
        by framecalc using hm2, fun ms m3 hmsRes => ?_⟩
      dsimp only; fjoin_vars (inv := fun hitJ mJ => JoinInv hitJ mJ)
      · intro hI; wp_unfold; exact hJoinBody _ _ hI
      · fbranch hawNz hawZ
        · fbranch h0 hnz
          · exact absurd rfl h0
          · rcases hmsRes with ⟨_, hm3⟩ | ⟨_, _, h8Le, hm3⟩
            · exact hJ 0#64 m3 (hFail 80 m3 h80Le (by unfold AcbCtxPtrs; framecalc using hm3))
            · rw [h8Al] at h8Le hm3
              rw [show scrPtr + 80#64 + 8#64 = scrPtr + 88#64 by rw [BitVec.add_assoc]; rfl,
                  show scrCap - 80 - 8 = scrCap - 88 by omega] at hm3
              have h88 := region_merge_step (m := m3) (a := 80) (b := 8) (by decide)
                (by framecalc using hm3 : (region scrPtr 80 ⋆ region (scrPtr + 80#64) 8 ⋆ _) m3)
              exact hJ 0#64 m3 (hFail 88 m3 (by omega) (by unfold AcbCtxPtrs; framecalc using h88))
        · exact absurd hawZ hawNe
    · rw [h16Al] at h16Le hm2; have h96Le : 96 ≤ scrCap := by omega
      have hs2 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h96Le
      rw [show scrPtr + 80#64 + 16#64 = scrPtr + 96#64 by rw [BitVec.add_assoc]; rfl,
          show scrCap - 80 - 16 = scrCap - 96 by omega] at hm2
      refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, scrPtr + 96#64, scrCap - 96, _, hs2.1, hs2.2.1, hs2.2.2,
        by framecalc using hm2, fun ms m3 hmsRes => ?_⟩
      dsimp only; fjoin_vars (inv := fun hitJ mJ => JoinInv hitJ mJ)
      · intro hI; wp_unfold; exact hJoinBody _ _ hI
      · fbranch hawNz hawZ
        · fbranch hevNz hevZ
          · fbranch hmsNz hmsZ
            · rcases hmsRes with ⟨h0, _⟩ | ⟨hmsEq, _, h8Le, hm3⟩
              · exact absurd h0 hmsNz
              · rw [h8Al] at h8Le hm3; have h104Le : 104 ≤ scrCap := by omega
                have hs3 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h104Le
                rw [show scrPtr + 96#64 + 8#64 = scrPtr + 104#64 by rw [BitVec.add_assoc]; rfl,
                    show scrCap - 96 - 8 = scrCap - 104 by omega] at hm3
                have hcarved := find_rat_split104 (p := scrPtr) (m := m3)
                  (by framecalc using hm3 :
                    (region scrPtr 80 ⋆ region (scrPtr + 80#64) 16 ⋆ region (scrPtr + 96#64) 8 ⋆
                      _) m3)
                obtain ⟨mA, mB, huC, hdC, ⟨oldMs, hmsCell⟩, hm3B⟩ := sep_iff.mp
                  (by framecalc using hcarved : ((fun m' =>
                    ∃ w, cell64 (scrPtr + 96#64) w m') ⋆ _) m3)
                have hm3f :
                  (cell64 (scrPtr + 96#64) oldMs ⋆ ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆
                    BigRat.Slot (scrPtr + 80#64) ⋆
                      AcbCtxPtrs ac pool st (scrPtr + 104#64) (scrCap - 104) ⋆
                    BigRat.Slot rPtr ⋆ WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆
                    ArbAt st xPtr vx ⋆ R) m3 := by
                  have h0 := sep_iff.mpr ⟨mA, mB, huC, hdC, hmsCell, hm3B⟩
                  unfold AcbCtxPtrs; framecalc using h0
                have haw1p : aw + BitVec.signExtend 64 (1 : BitVec 32) * 40 = scrPtr + 40#64 := by
                  rw [hawEq, show BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 by decide]
                have hm3ctx := acbCtxPtrs_to_arbCtx (m := m3) hs3.1 hs3.2.1 hs3.2.2
                  (by framecalc using hm3f :
                    (AcbCtxPtrs ac pool st (scrPtr + 104#64) (scrCap - 104) ⋆ _) m3)
                refine wp_call_spec hArbSetZ ?_; dsimp only [vals, Arg.val]
                refine ⟨st, P[P.length - 1]'(by omega), _, hwf, hlcDen,
                  by rw [hawEq]; framecalc using hm3ctx, fun m4 hm4 => ?_⟩
                rw [hawEq] at hm4; dsimp only; fbranch hsz1 hsz0
                · have hneA10 : scrPtr + 40#64 ≠ scrPtr := by
                    intro h; have := congrArg BitVec.toNat h
                    have h40 : (scrPtr + 40#64).toNat = scrPtr.toNat + 40 := by
                      rw [BitVec.toNat_add, show (40#64 : BitVec 64).toNat = 40 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hneA1X : scrPtr + 40#64 ≠ xPtr :=
                    q_arbSlot_arbAt_ne (by framecalc using hm4 :
                      (ArbSlot (scrPtr + 40#64) ⋆ ArbAt st xPtr vx ⋆ _) m4)
                  have hneA0X : scrPtr ≠ xPtr :=
                    q_arbAt_arbAt_ne (by framecalc using hm4 :
                      (ArbAt st scrPtr _ ⋆ ArbAt st xPtr vx ⋆ _) m4)
                  wp_unfold; refine wp_call_spec hArbMul ?_; dsimp only [vals, Arg.val]
                  refine ⟨pool, scrPtr + 104#64, st, scrCap - 104,
                    .ball (RatBall.point ((P[P.length - 1]'(by omega) : Int) : Rat)), vx, _, hwf,
                    by rw [haw1p, hawEq]; unfold ArbBinPre; simp only [hneA10, hneA1X, hneA0X,
                      ↓reduceIte]
                       framecalc using hm4,
                    fun rcM st1 vProd m5 _ hwf1 hExt1 => ⟨fun h1 _ _ hm5 => ?_, fun h0 hm5 => ?_⟩⟩
                  · subst h1; unfold ArbBinRest at hm5; rw [haw1p, hawEq] at hm5
                    simp only [hneA10, hneA1X, hneA0X, ↓reduceIte] at hm5
                    dsimp only; fbranch hmOk hmBad
                    · wp_unfold; refine wp_call_spec hArbUniqZ ?_; dsimp only [vals, Arg.val]
                      refine ⟨pool, scrPtr + 104#64, oldMs, st1, scrCap - 104, vProd, _, hwf1,
                        by rw [hmsEq, haw1p]; framecalc using hm5,
                        fun rcU msH st2 m6 h01U hwf2 hExt2 hUniqU hm6 => ?_⟩
                      rw [hmsEq, haw1p] at hm6; dsimp only; fbranch huOk huBad
                      · have hrcU1 : rcU = 1#64 := by
                          rcases h01U with h | h <;> first | exact absurd h huOk | exact h
                        obtain ⟨kZ, hkDen, _, _⟩ := hUniqU hrcU1
                        have hExt12 := PoolState.Extends.trans hExt1 hExt2
                        have hldMs : loadVal m6 i64 ms = some msH := by
                          rw [hmsEq]; exact loadVal_cell64 (by framecalc using hm6)
                        obtain ⟨_, _, _, hm6a⟩ :=
                          arbCtxPtrs_to_acbCtx (by framecalc using hm6 :
                            (ArbCtxPtrs ac pool st2 _ _ ⋆ _) m6)
                        wp_unfold; refine ⟨msH, hldMs, ?_⟩
                        refine wp_call_spec hBrNorm ?_; dsimp only [vals, Arg.val]
                        refine ⟨st2, kZ, P[P.length - 1]'(by omega), _, hwf2, hkDen,
                          BigInt.Denotes.mono hExt12 hlcDen,
                          by unfold AcbCtxPtrs at hm6a; framecalc using hm6a,
                          fun rcN st3 m7 _ hwf3 hExt3 =>
                            ⟨fun h1' hNorm hm7 => ?_, fun h0' hm7 => ?_⟩⟩
                        · subst h1'; dsimp only; fbranch hnOk hnBad
                          · have hExt13 := PoolState.Extends.trans hExt12 hExt3
                            let brR := BigRat.mkNorm kZ (P[P.length - 1]'(by omega)) hNorm
                            have hbrEq : brR = BigRat.ofRat brR.toRat :=
                              q_factor_bigRat_eq_of_toRat (by rw [BigRat.toRat_ofRat])
                            have hm7r := sep_mono (P' := BigRat.AtRat st3 rPtr brR.toRat)
                              (fun _ h => by unfold BigRat.AtRat; rwa [← hbrEq])
                              (by framecalc using hm7 : (BigRat.At st3 rPtr brR ⋆ _) m7)
                            have hm7p :=
                              sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
                              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt13 h)
                              (by framecalc using hm7r :
                                (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m7)
                            refine wp_call_spec hEvalQ ?_; dsimp only [vals, Arg.val]
                            refine ⟨st3, P, allocP, dP, brR.toRat, _, hwf3,
                              by rw [hevEq]; framecalc using hm7p,
                              fun rcE st4 m8 _ hwf4 hExt4 =>
                                ⟨fun h1'' hm8 => ?_, fun h0'' hm8 => ?_⟩⟩
                            · subst h1''; rw [hevEq] at hm8; dsimp only; fbranch heOk heBad
                              · have hExt14 := PoolState.Extends.trans hExt13 hExt4
                                obtain ⟨evN, evD, hEvNDen, _, hEvCells⟩ :=
                                  q_factor_bigRatAt_unpack (by framecalc using hm8 :
                                    (BigRat.AtRat st4 (scrPtr + 80#64) (evalZPoly P brR.toRat) ⋆
                                      _) m8)
                                have hldEvN : loadVal m8 i64 ev = some evN := by
                                  rw [hevEq]; exact loadVal_cell64 (by framecalc using hEvCells)
                                have hEvSlot := sep_mono (P' := BigRat.Slot (scrPtr + 80#64))
                                  (fun _ h => q_bigRatAtRat_to_slot h)
                                  (by framecalc using hm8 :
                                    (BigRat.AtRat st4 (scrPtr + 80#64) _ ⋆ _) m8)
                                have hAw0d :=
                                  q_arbAt_to_slot_sep (by framecalc using hEvSlot :
                                    (ArbAt st1 scrPtr _ ⋆ _) m8)
                                have hAw1d :=
                                  q_arbAt_to_slot_sep (by framecalc using hAw0d :
                                    (ArbAt st2 (scrPtr + 40#64) vProd ⋆ _) m8)
                                have hReg104 :=
                                  find_rat_collapse104 (p := scrPtr) (w := msH) (m :=
                                    m8) (by framecalc using hAw1d)
                                have hX4 := sep_mono (P' := ArbAt st4 xPtr vx)
                                  (fun _ h =>
                                    q_arbAt_mono
                                      (PoolState.Extends.trans hExt2
                                        (PoolState.Extends.trans hExt3 hExt4)) h)
                                  (by framecalc using hReg104 : (ArbAt st1 xPtr vx ⋆ _) m8)
                                have hctx8 := acbCtxPtrs_to_arbCtx (m := m8) hs3.1 hs3.2.1 hs3.2.2
                                  (by unfold AcbCtxPtrs; framecalc using hX4 :
                                    (AcbCtxPtrs ac pool st4 _ _ ⋆ _) m8)
                                wp_unfold; refine ⟨evN, hldEvN, ?_⟩
                                fbranch hev0 hevNz
                                · have hnum0 : (evalZPoly P brR.toRat).num = 0 := by
                                    rw [hev0] at hEvNDen; exact q_factor_denotes_zero_eq hEvNDen
                                  have hevRat0 : evalZPoly P brR.toRat = 0 := by
                                    rw [← Rat.mkRat_self (evalZPoly P brR.toRat), hnum0]; simp
                                  exact hJ 1#64 m8 ⟨st4, 104, brR.toRat, Or.inr rfl, hwf4, hExt14,
                                    h104Le, fun _ => ⟨hevRat0, by framecalc using hctx8⟩,
                                    fun h => absurd h (by decide)⟩
                                · have hrDrop := sep_mono (P' := BigRat.Slot rPtr)
                                    (fun _ h => q_bigRatAtRat_to_slot h)
                                    (by framecalc using hctx8 :
                                      (BigRat.AtRat st4 rPtr brR.toRat ⋆ _) m8)
                                  exact hJ 0#64 m8 ⟨st4, 104, 0, Or.inl rfl, hwf4, hExt14, h104Le,
                                    fun h => absurd h (by decide), fun _ => by
                                      framecalc using hrDrop⟩
                              · exact absurd heBad (by decide)
                            · subst h0''; rw [hevEq] at hm8; dsimp only; fbranch heOk heBad
                              · exact absurd heOk (by decide)
                              · have hExt14 := PoolState.Extends.trans hExt13 hExt4
                                have hAw0d :=
                                  q_arbAt_to_slot_sep (by framecalc using hm8 :
                                    (ArbAt st1 scrPtr _ ⋆ _) m8)
                                have hAw1d :=
                                  q_arbAt_to_slot_sep (by framecalc using hAw0d :
                                    (ArbAt st2 (scrPtr + 40#64) vProd ⋆ _) m8)
                                have hReg104 :=
                                  find_rat_collapse104 (p := scrPtr) (w := msH) (m :=
                                    m8) (by framecalc using hAw1d)
                                have hX4 := sep_mono (P' := ArbAt st4 xPtr vx)
                                  (fun _ h =>
                                    q_arbAt_mono
                                      (PoolState.Extends.trans hExt2
                                        (PoolState.Extends.trans hExt3 hExt4)) h)
                                  (by framecalc using hReg104 : (ArbAt st1 xPtr vx ⋆ _) m8)
                                have hrDrop := sep_mono (P' := BigRat.Slot rPtr)
                                  (fun _ h => q_bigRatAtRat_to_slot h)
                                  (by framecalc using hX4 :
                                    (BigRat.AtRat st4 rPtr brR.toRat ⋆ _) m8)
                                have hctx8 := acbCtxPtrs_to_arbCtx (m := m8) hs3.1 hs3.2.1 hs3.2.2
                                  (by unfold AcbCtxPtrs; framecalc using hrDrop :
                                    (AcbCtxPtrs ac pool st4 _ _ ⋆ _) m8)
                                exact hJ 0#64 m8 ⟨st4, 104, 0, Or.inl rfl, hwf4, hExt14, h104Le,
                                  fun h => absurd h (by decide), fun _ => by framecalc using hctx8⟩
                          · exact absurd hnBad (by decide)
                        · subst h0'; dsimp only; fbranch hnOk hnBad
                          · exact absurd hnOk (by decide)
                          · have hExt13 := PoolState.Extends.trans hExt12 hExt3
                            have hAw0d :=
                              q_arbAt_to_slot_sep (by framecalc using hm7 :
                                (ArbAt st1 scrPtr _ ⋆ _) m7)
                            have hAw1d :=
                              q_arbAt_to_slot_sep (by framecalc using hAw0d :
                                (ArbAt st2 (scrPtr + 40#64) vProd ⋆ _) m7)
                            have hReg104 :=
                              find_rat_collapse104 (p := scrPtr) (w := msH) (m :=
                                m7) (by framecalc using hAw1d)
                            have hX3 := sep_mono (P' := ArbAt st3 xPtr vx)
                              (fun _ h => q_arbAt_mono (PoolState.Extends.trans hExt2 hExt3) h)
                              (by framecalc using hReg104 : (ArbAt st1 xPtr vx ⋆ _) m7)
                            have hP3 :=
                              sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
                              (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt13 h)
                              (by framecalc using hX3 :
                                (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m7)
                            have hctx7 := acbCtxPtrs_to_arbCtx (m := m7) hs3.1 hs3.2.1 hs3.2.2
                              (by unfold AcbCtxPtrs; framecalc using hP3 :
                                (AcbCtxPtrs ac pool st3 _ _ ⋆ _) m7)
                            exact hJ 0#64 m7 ⟨st3, 104, 0, Or.inl rfl, hwf3, hExt13, h104Le,
                              fun h => absurd h (by decide), fun _ => by framecalc using hctx7⟩
                      · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                        have hAw0d :=
                          q_arbAt_to_slot_sep (by framecalc using hm6 : (ArbAt st1 scrPtr _ ⋆ _) m6)
                        have hAw1d :=
                          q_arbAt_to_slot_sep (by framecalc using hAw0d :
                            (ArbAt st2 (scrPtr + 40#64) vProd ⋆ _) m6)
                        have hReg104 :=
                          find_rat_collapse104 (p := scrPtr) (w := msH) (m :=
                            m6) (by framecalc using hAw1d)
                        have hX2 :=
                          sep_mono (P' := ArbAt st2 xPtr vx) (fun _ h => q_arbAt_mono hExt2 h)
                          (by framecalc using hReg104 : (ArbAt st1 xPtr vx ⋆ _) m6)
                        have hP2 := sep_mono (P' := WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP)
                          (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt12 h)
                          (by framecalc using hX2 :
                            (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m6)
                        exact hJ 0#64 m6 ⟨st2, 104, 0, Or.inl rfl, hwf2, hExt12, h104Le,
                          fun h => absurd h (by decide), fun _ => by framecalc using hP2⟩
                    · exact absurd hmBad (by decide)
                  · subst h0; unfold ArbBinRest at hm5; rw [haw1p, hawEq] at hm5
                    simp only [hneA10, hneA1X, hneA0X, ↓reduceIte] at hm5
                    dsimp only; fbranch hmOk hmBad
                    · exact absurd hmOk (by decide)
                    · have hAw0d :=
                        q_arbAt_to_slot_sep (by framecalc using hm5 : (ArbAt st1 scrPtr _ ⋆ _) m5)
                      have hReg104 :=
                        find_rat_collapse104 (p := scrPtr) (w := oldMs) (m :=
                          m5) (by framecalc using hAw0d)
                      have hP1 := sep_mono (P' := WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP)
                        (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt1 h)
                        (by framecalc using hReg104 :
                          (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m5)
                      exact hJ 0#64 m5 ⟨st1, 104, 0, Or.inl rfl, hwf1, hExt1, h104Le,
                        fun h => absurd h (by decide), fun _ => by framecalc using hP1⟩
                · exact absurd hsz0 (by decide)
            · rcases hmsRes with ⟨_, hm3⟩ | ⟨_, hne, _⟩
              · have h96 := region_merge_step (m := m3) (a := 80) (b := 16) (by decide)
                  (by framecalc using hm3 : (region scrPtr 80 ⋆ region (scrPtr + 80#64) 16 ⋆ _) m3)
                exact hJ 0#64 m3 (hFail 96 m3 h96Le (by unfold AcbCtxPtrs; framecalc using h96))
              · exact absurd hmsZ hne
          · exact absurd hevZ hevNe
        · exact absurd hawZ hawNe

/-! ## 5. Fn 44: `qqbar_try_rat_root` -/

private def RatRootJoinTry (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr : BitVec 64)
    (scrCap : Nat) (st : PoolState) (ar : ArenaState)
    (dP : BitVec 64 → Prop) (z0 : CComplex) (R : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop := fun okJ mJ =>
  ∃ (stJ : PoolState) (arJ : ArenaState) (allocJ used : Nat) (dPJ : BitVec 64 → Prop)
    (PJ : FmpzPoly) (vzJ : AcbVal),
    (okJ = 0#64 ∨ okJ = 1#64) ∧ stJ.Wf ∧ st.Extends stJ ∧ arJ.Wf ∧ ar.Extends arJ ∧
    ar.Conserves arJ dP dPJ ∧ used ≤ scrCap ∧
    (okJ = 1#64 → PJ ≠ [] ∧ evalZPolyC PJ z0 = (0, 0) ∧ vzJ.contains z0 ∧
      (∀ w : CComplex, vzJ.contains w → evalZPolyC PJ w = (0, 0) → w = z0) ∧
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       WithDom (FmpzPolyAtCap stJ pPtr PJ allocJ) dPJ ⋆ AcbAt stJ zPtr vzJ ⋆ R) mJ) ∧
    (okJ = 0#64 →
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stJ arJ
        (scrPtr + BitVec.ofNat 64 used) (scrCap - used) ⋆ region scrPtr used ⋆
       WithDom (FmpzPolySlotCap pPtr allocJ) dPJ ⋆ AcbSlot zPtr ⋆ R) mJ)

private def RatRootElseJoin (ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr : BitVec 64)
    (scrCap allocP : Nat) (st : PoolState) (ar : ArenaState) (P : FmpzPoly)
    (dP : BitVec 64 → Prop) (vz1 : AcbVal) (qR : Rat) (R : Mem 64 → Prop) :
    Mem 64 → Prop := fun mE =>
  ∃ (stE : PoolState) (arE : ArenaState) (dDeadE : BitVec 64 → Prop),
    stE.Wf ∧ st.Extends stE ∧ arE.Wf ∧ arE.bufPtr = ar.bufPtr ∧ arE.cap = ar.cap ∧
    ar.top ≤ arE.top ∧
    (∀ k, (dDeadE k ∨ arE.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arE.top - ar.top) k) ∧
    (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr stE arE (scrPtr + 16#64) (scrCap - 16) ⋆
     MemDom dDeadE ⋆ MemDom ar.retired ⋆ BigRat.AtRat stE scrPtr qR ⋆
     WithDom (FmpzPolyAtCap stE pPtr P allocP) dP ⋆ AcbAt stE zPtr vz1 ⋆ R) mE

private theorem rat_root_hm4u_nil {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr : BitVec 64}
    {scrCap allocP : Nat} {st2 : PoolState} {ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz1 : AcbVal} {qR : Rat} {retired : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m4 : Mem 64}
    (h : (FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st2 ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom retired ⋆
      AcbAt st2 zPtr (vz1.1, vz1.2) ⋆ BigRat.AtRat st2 scrPtr qR ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m4) :
    (BiPool.At poolPtr st2 ⋆ BigRat.AtRat st2 scrPtr qR ⋆
      (if (0#64 : BitVec 64) = 0#64 then emp
       else fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
         WithDom (FmpzPolyBufAt 0#64 0 wsL) (inRange 0#64 (24 + 8 * 2)) m') ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom retired ⋆ AcbAt st2 zPtr vz1 ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m4 := by
  simp only [↓reduceIte]; framecalc using h

private theorem rat_root_hm4u_cons {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr linPtr :
    BitVec 64} {scrCap allocP : Nat} {st2 : PoolState} {ar1 : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz1 : AcbVal} {qR : Rat} {retired : BitVec 64 → Prop}
    {wsL : List (BitVec 64)} {R : Mem 64 → Prop} {m4 : Mem 64}
    (hne : linPtr ≠ 0#64) (hwsLL : wsL.length = 2)
    (h : (FlintArenaAt arenaPtr ar1 ⋆
      WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st2 ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom retired ⋆
      AcbAt st2 zPtr (vz1.1, vz1.2) ⋆ BigRat.AtRat st2 scrPtr qR ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m4) :
    (BiPool.At poolPtr st2 ⋆ BigRat.AtRat st2 scrPtr qR ⋆
      (if linPtr = 0#64 then emp
       else fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
         WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) m') ⋆
      FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom retired ⋆ AcbAt st2 zPtr vz1 ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m4 := by
  have hl : ((fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
      WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) m') ⋆
      (FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
       cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
       cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
       cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆ BiPool.At poolPtr st2 ⋆
       region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom retired ⋆ AcbAt st2 zPtr vz1 ⋆
       BigRat.AtRat st2 scrPtr qR ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R)) m4 := by
    refine sep_mono (P' := fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
        WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) m')
      (fun _ hx => ⟨wsL, hwsLL, hx⟩)
      (by framecalc using h :
        (WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) ⋆ _) m4)
  simp only [hne, ↓reduceIte]; framecalc using hl

private theorem rat_root_else_body {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr :
    BitVec 64} {scrCap allocP : Nat} {st : PoolState} {ar : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz1 : AcbVal} {z0 : CComplex} {qR : Rat} {R : Mem 64 → Prop}
    {mE : Mem 64}
    (h16Le : 16 ≤ scrCap) (hwfAr : ar.Wf) (hPne : P ≠ []) (hroot : evalZPolyC P z0 = (0, 0))
    (hcon1 : vz1.contains z0)
    (huniq1 : ∀ w : CComplex, vz1.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hmE : RatRootElseJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap allocP st ar
      P dP vz1 qR R mE) :
    storeOk mE i64 (arenaPtr + 8#64) ∧
    RatRootJoinTry ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap st ar dP
      z0 R 1#64 (storeMem mE i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)) := by
  obtain ⟨stE, arE, dDeadE, hwfE, hExtE, hwfArE, hbuf, hcap, htop, hcov, hmE'⟩ := hmE
  obtain ⟨hokA, hmA⟩ :=
    qqbarCtxPtrs_release_frame (m := mE) hwfArE hbuf hcap htop hcov (by framecalc using hmE')
  have hreg16 := q_bigRatAtRat_to_region16_sep
    (by framecalc using hmA :
      (BigRat.AtRat stE scrPtr qR ⋆ _)
        (storeMem mE i64 (arenaPtr + 8#64) (BitVec.ofNat 64 ar.top)))
  exact ⟨hokA,
    ⟨stE, ar, allocP, 16, dP, P, vz1, Or.inr rfl, hwfE, hExtE, hwfAr,
    ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dP, h16Le,
    fun _ => ⟨hPne, hroot, hcon1, huniq1, by framecalc using hreg16⟩,
    fun h => absurd h (by decide)⟩⟩

private theorem rat_root_lin_z0_eq {Cof : FmpzPoly} {vz1 : AcbVal} {z0 : CComplex} {qR : Rat}
    (hqDenPos : (qR.den : Int) ≠ 0) (hcon1 : vz1.contains z0)
    (hroot : evalZPolyC (zPolyMul Cof [-qR.num, (qR.den : Int)]) z0 = (0, 0))
    (hCofNz : ∀ w, vz1.contains w → evalZPolyC Cof w ≠ (0, 0)) :
    evalZPolyC [-qR.num, (qR.den : Int)] z0 = (0, 0) ∧ z0 = (CReal.ofRat qR, 0) := by
  have hm := evalZPolyComplex_mul Cof [-qR.num, (qR.den : Int)] z0
  rw [← evalZPolyC_eq_evalZPolyComplex, hroot] at hm
  have hLinZ0 : evalZPolyC [-qR.num, (qR.den : Int)] z0 = (0, 0) := by
    rcases CComplex.cMul_eq_zero_iff.mp hm.symm with hc0 | hl0
    · exact absurd (by rwa [evalZPolyC_eq_evalZPolyComplex]) (hCofNz z0 hcon1)
    · rwa [evalZPolyC_eq_evalZPolyComplex]
  have hz0Q : z0 = (CReal.ofRat qR, 0) := by
    rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hqDenPos] at hLinZ0
    rw [hLinZ0, Rat.intCast_neg, Rat.neg_neg, Rat.intCast_natCast,
      ← Rat.mkRat_eq_div, Rat.mkRat_self]
  exact ⟨hLinZ0, hz0Q⟩

private theorem rat_root_commit_ok_pack {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr :
    BitVec 64} {scrCap allocC : Nat} {st st4 st5 : PoolState} {ar arC : ArenaState}
    {dP dPC : BitVec 64 → Prop} {vz5 : AcbVal} {z0 : CComplex} {qR : Rat}
    {R : Mem 64 → Prop} {m9 : Mem 64}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (h16Le : 16 ≤ scrCap) (hqDenPos : (qR.den : Int) ≠ 0)
    (hExt15 : st.Extends st5) (hExt5 : st4.Extends st5) (hwf5 : st5.Wf)
    (hwfArF : (arC.retire ar.retired).Wf) (hExtArF : ar.Extends (arC.retire ar.retired))
    (hConsF : ar.Conserves (arC.retire ar.retired) dP dPC)
    (hLinZ0 : evalZPolyC [-qR.num, (qR.den : Int)] z0 = (0, 0)) (hz0Q : z0 = (CReal.ofRat qR, 0))
    (hcon5 : vz5.contains (CReal.ofRat qR, 0))
    (hm9 : (BigRat.AtRat st5 scrPtr qR ⋆ AcbCtxPtrs arbPtr poolPtr st5 (scrPtr + 16#64)
      (scrCap - 16) ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr (arC.retire ar.retired) ⋆
      WithDom (FmpzPolyAtCap st4 pPtr [-qR.num, (qR.den : Int)] allocC) dPC ⋆
      AcbAt st5 zPtr vz5 ⋆ R) m9) :
    RatRootJoinTry ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap st ar dP
      z0 R 1#64 m9 := by
  have hreg16 :=
    q_bigRatAtRat_to_region16_sep (by framecalc using hm9 : (BigRat.AtRat st5 scrPtr qR ⋆ _) m9)
  have hP5 := sep_mono (P' := WithDom (FmpzPolyAtCap st5 pPtr [-qR.num, (qR.den : Int)] allocC) dPC)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt5 h)
    (by framecalc using hreg16 : (WithDom (FmpzPolyAtCap st4 pPtr _ _) dPC ⋆ _) m9)
  have hctx9 := q_factor_qqbarCtx_of_arbCtx (m := m9) (by
    have h := acbCtxPtrs_to_arbCtx (m := m9) hsub1.1 hsub1.2.1 hsub1.2.2
      (by framecalc using hP5 : (AcbCtxPtrs arbPtr poolPtr st5 _ _ ⋆ _) m9)
    framecalc using h)
  exact ⟨st5, arC.retire ar.retired, allocC, 16, dPC, [-qR.num, (qR.den : Int)], vz5,
    Or.inr rfl, hwf5, hExt15, hwfArF, hExtArF, hConsF, h16Le,
    fun _ => ⟨by simp, hLinZ0, hz0Q ▸ hcon5, fun w _ hpw => by
      rw [evalZPolyC_eq_evalZPolyComplex, evalZPolyComplex_linear_iff hqDenPos] at hpw
      rw [hz0Q, hpw, Rat.intCast_neg, Rat.neg_neg, Rat.intCast_natCast,
        ← Rat.mkRat_eq_div, Rat.mkRat_self],
      by framecalc using hctx9⟩,
    fun h => by cases h⟩

private theorem rat_root_commit_fail_pack {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr :
    BitVec 64} {scrCap allocC : Nat} {st st4 st5 : PoolState} {ar arC : ArenaState}
    {dP dPC : BitVec 64 → Prop} {z0 : CComplex} {qR : Rat} {R : Mem 64 → Prop}
    {m9 : Mem 64}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (h16Le : 16 ≤ scrCap) (hExt15 : st.Extends st5) (hwf5 : st5.Wf)
    (hwfArF : (arC.retire ar.retired).Wf) (hExtArF : ar.Extends (arC.retire ar.retired))
    (hConsF : ar.Conserves (arC.retire ar.retired) dP dPC)
    (hm9 : (BigRat.AtRat st5 scrPtr qR ⋆ AcbCtxPtrs arbPtr poolPtr st5 (scrPtr + 16#64)
      (scrCap - 16) ⋆ cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
      cell64 polyPtr poolPtr ⋆ cell64 (polyPtr + 8#64) arenaPtr ⋆
      FlintArenaAt arenaPtr (arC.retire ar.retired) ⋆
      WithDom (FmpzPolyAtCap st4 pPtr [-qR.num, (qR.den : Int)] allocC) dPC ⋆
      AcbSlot zPtr ⋆ R) m9) :
    RatRootJoinTry ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap st ar dP
      z0 R 0#64 m9 := by
  have hreg16 :=
    q_bigRatAtRat_to_region16_sep (by framecalc using hm9 : (BigRat.AtRat st5 scrPtr qR ⋆ _) m9)
  have hP5 := withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocC)
    (fun _ h => fmpzPolyAtCap_to_slotCap h)
    (by framecalc using hreg16 : (WithDom (FmpzPolyAtCap st4 pPtr _ _) dPC ⋆ _) m9)
  have hctx9 := q_factor_qqbarCtx_of_arbCtx (m := m9) (by
    have h := acbCtxPtrs_to_arbCtx (m := m9) hsub1.1 hsub1.2.1 hsub1.2.2
      (by framecalc using hP5 : (AcbCtxPtrs arbPtr poolPtr st5 _ _ ⋆ _) m9)
    framecalc using h)
  exact ⟨st5, arC.retire ar.retired, allocC, 16, dPC, [], (.indet, .indet),
    Or.inl rfl, hwf5, hExt15, hwfArF, hExtArF, hConsF, h16Le,
    (fun h => by cases h), fun _ => by framecalc using hctx9⟩

private theorem rat_root_commit0_pack {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr :
    BitVec 64} {scrCap allocP : Nat} {st st3 st4 : PoolState} {ar : ArenaState}
    {dP : BitVec 64 → Prop} {vz1 : AcbVal} {z0 : CComplex} {qR : Rat} {R : Mem 64 → Prop}
    {m8 : Mem 64}
    (hwfAr0 : ar.clearRetired.Wf) (h16Le : 16 ≤ scrCap) (hwf4 : st4.Wf) (hExt14 : st.Extends st4)
    (hExt4 : st3.Extends st4)
    (hm8 : (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar.clearRetired (scrPtr + 16#64)
      (scrCap - 16) ⋆ MemDom ar.retired ⋆ BigRat.AtRat st3 scrPtr qR ⋆
      AcbAt st4 zPtr vz1 ⋆ WithDom (FmpzPolySlotCap pPtr allocP) dP ⋆ R) m8) :
    RatRootJoinTry ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap st ar dP
      z0 R 0#64 m8 := by
  obtain ⟨hwfArF, hExtArF, hConsF, hm8ret⟩ :=
    q_factor_qqbarCtx_restore_retired hwfAr0 (ArenaState.Extends.refl ar.clearRetired)
      (ArenaState.Conserves.refl ar.clearRetired dP) (by framecalc using hm8 :
        (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar.clearRetired _ _ ⋆
          MemDom ar.retired ⋆ _) m8)
  have hm8q := sep_mono (P' := BigRat.AtRat st4 scrPtr qR) (fun _ h => BigRat.AtRat.mono hExt4 h)
    (by framecalc using hm8ret : (BigRat.AtRat st3 scrPtr qR ⋆ _) m8)
  have hreg16 := q_bigRatAtRat_to_region16_sep
    (by framecalc using hm8q : (BigRat.AtRat st4 scrPtr qR ⋆ _) m8)
  have hz8 := q_acbAt_to_slot_sep (by framecalc using hreg16 : (AcbAt st4 zPtr vz1 ⋆ _) m8)
  exact ⟨st4, ar.clearRetired.retire ar.retired, allocP, 16, dP, [], (.indet, .indet), Or.inl rfl,
    hwf4, hExt14, hwfArF, hExtArF, hConsF, h16Le, (fun h => by cases h),
    fun _ => by framecalc using hz8⟩

private theorem rat_root_lin_oom_else {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr :
    BitVec 64} {scrCap allocP : Nat} {st st2 st3 : PoolState} {ar ar1 : ArenaState}
    {P : FmpzPoly} {dP : BitVec 64 → Prop} {vz1 : AcbVal} {qR : Rat} {R : Mem 64 → Prop}
    {m5 : Mem 64}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hExt3 : st2.Extends st3)
    (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hCons0 : ∀ k, ar1.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm5 : (BiPool.At poolPtr st3 ⋆ BigRat.AtRat st2 scrPtr qR ⋆ FlintArenaAt arenaPtr ar1 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom ar.retired ⋆ AcbAt st2 zPtr vz1 ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m5) :
    RatRootElseJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap allocP st ar P dP
      vz1 qR R m5 := by
  have hm5q := sep_mono (P' := BigRat.AtRat st3 scrPtr qR) (fun _ h => BigRat.AtRat.mono hExt3 h)
    (by framecalc using hm5 : (BigRat.AtRat st2 scrPtr qR ⋆ _) m5)
  have hm5p := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
    (by framecalc using hm5q : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m5)
  have hm5z := sep_mono (P' := AcbAt st3 zPtr vz1) (fun _ h => q_acbAt_mono hExt3 h)
    (by framecalc using hm5p : (AcbAt st2 zPtr vz1 ⋆ _) m5)
  have hctx5 := qqbarCtxPtrs_pack (m := m5) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hm5z)
  have hEmp := sep_mono (P' := MemDom (fun _ => False)) (fun _ h => q_factor_memDom_emp h)
    (by framecalc using hctx5 : (emp ⋆ _) m5)
  exact ⟨st3, ar1, fun _ => False, hwf3, hExt13, hwfAr1, hExtAr1.1, hExtAr1.2.1, hExtAr1.2.2.1,
    fun k => by simpa using hCons0 k, by framecalc using hEmp⟩

private theorem rat_root_verdiv_fail_else {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr
    linPtr : BitVec 64} {scrCap allocP len : Nat} {st st3 st4 : PoolState} {ar ar1 : ArenaState}
    {P Cof : FmpzPoly} {dP : BitVec 64 → Prop} {vz1 : AcbVal} {qR : Rat} {R : Mem 64 → Prop}
    {m7 : Mem 64}
    (hwf4 : st4.Wf) (hExt14 : st.Extends st4) (hExt4 : st3.Extends st4)
    (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hcov1 : ∀ k, (inRange linPtr (24 + 8 * 2) k ∨ ar1.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm7 : (WithDom (FmpzPolyAtCap st4 linPtr Cof len) (inRange linPtr (24 + 8 * 2)) ⋆
      QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st4 ar1 (scrPtr + 16#64) (scrCap - 16) ⋆
      MemDom ar.retired ⋆ BigRat.AtRat st3 scrPtr qR ⋆
      WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ AcbAt st4 zPtr vz1 ⋆ R) m7) :
    RatRootElseJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap allocP st ar P dP
      vz1 qR R m7 := by
  have hdead := q_factor_fmpzPolyAtCap_to_memDom
    (by framecalc using hm7 : (WithDom (FmpzPolyAtCap st4 linPtr _ _) _ ⋆ _) m7)
  have hm7q := sep_mono (P' := BigRat.AtRat st4 scrPtr qR) (fun _ h => BigRat.AtRat.mono hExt4 h)
    (by framecalc using hdead : (BigRat.AtRat st3 scrPtr qR ⋆ _) m7)
  exact ⟨st4, ar1, inRange linPtr (24 + 8 * 2), hwf4, hExt14, hwfAr1, hExtAr1.1, hExtAr1.2.1,
    hExtAr1.2.2.1, hcov1, by framecalc using hm7q⟩

private theorem rat_root_setlin_fail_else {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr
    linPtr : BitVec 64} {scrCap allocP len : Nat} {st st2 st3 : PoolState} {ar ar1 : ArenaState}
    {P : FmpzPoly} {dP : BitVec 64 → Prop} {vz1 : AcbVal} {qR : Rat} {R : Mem 64 → Prop}
    {m6 : Mem 64}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hExt3 : st2.Extends st3)
    (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hcov1 : ∀ k, (inRange linPtr (24 + 8 * 2) k ∨ ar1.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm6 : (WithDom (FmpzPolySlotCap linPtr len) (inRange linPtr (24 + 8 * 2)) ⋆
      BiPool.At poolPtr st3 ⋆ BigRat.AtRat st3 scrPtr qR ⋆ FlintArenaAt arenaPtr ar1 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom ar.retired ⋆ AcbAt st2 zPtr vz1 ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m6) :
    RatRootElseJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap allocP st ar P dP
      vz1 qR R m6 := by
  have hdead := q_factor_fmpzPolySlotCap_to_memDom
    (by framecalc using hm6 : (WithDom (FmpzPolySlotCap linPtr len) _ ⋆ _) m6)
  have hm6p := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
    (by framecalc using hdead : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m6)
  have hm6z := sep_mono (P' := AcbAt st3 zPtr vz1) (fun _ h => q_acbAt_mono hExt3 h)
    (by framecalc using hm6p : (AcbAt st2 zPtr vz1 ⋆ _) m6)
  have hctx6 := qqbarCtxPtrs_pack (m := m6) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hm6z)
  exact ⟨st3, ar1, inRange linPtr (24 + 8 * 2), hwf3, hExt13, hwfAr1, hExtAr1.1, hExtAr1.2.1,
    hExtAr1.2.2.1, hcov1, by framecalc using hctx6⟩

private theorem rat_root_linz_fail_else {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr
    linPtr : BitVec 64} {scrCap allocP : Nat} {st st2 st3 : PoolState} {ar ar1 : ArenaState}
    {P : FmpzPoly} {dP : BitVec 64 → Prop} {vz1 : AcbVal} {qR : Rat} {wsL : List (BitVec 64)}
    {R : Mem 64 → Prop} {m5 : Mem 64}
    (hsub1 : scrCap - 16 < 2 ^ 58 ∧ 0 < (scrPtr + 16#64).toNat ∧
      (scrPtr + 16#64).toNat + (scrCap - 16) < 2 ^ 64)
    (hwf3 : st3.Wf) (hExt13 : st.Extends st3) (hExt3 : st2.Extends st3)
    (hwfAr1 : ar1.Wf) (hExtAr1 : ar.clearRetired.Extends ar1)
    (hcov1 : ∀ k, (inRange linPtr (24 + 8 * 2) k ∨ ar1.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k)
    (hm5 : (WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) ⋆
      BiPool.At poolPtr st3 ⋆ BigRat.AtRat st2 scrPtr qR ⋆ FlintArenaAt arenaPtr ar1 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
      cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
      cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
      region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom ar.retired ⋆ AcbAt st2 zPtr vz1 ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m5) :
    RatRootElseJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap allocP st ar P dP
      vz1 qR R m5 := by
  have hdead := sep_mono (P' := MemDom (inRange linPtr (24 + 8 * 2))) (fun _ h => h.2)
    (by framecalc using hm5 : (WithDom (FmpzPolyBufAt linPtr 0 wsL) _ ⋆ _) m5)
  have hm5q := sep_mono (P' := BigRat.AtRat st3 scrPtr qR) (fun _ h => BigRat.AtRat.mono hExt3 h)
    (by framecalc using hdead : (BigRat.AtRat st2 scrPtr qR ⋆ _) m5)
  have hm5p := sep_mono (P' := WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP)
    (fun _ h => q_fmpzPolyAtCap_withDom_mono hExt3 h)
    (by framecalc using hm5q : (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m5)
  have hm5z := sep_mono (P' := AcbAt st3 zPtr vz1) (fun _ h => q_acbAt_mono hExt3 h)
    (by framecalc using hm5p : (AcbAt st2 zPtr vz1 ⋆ _) m5)
  have hctx5 := qqbarCtxPtrs_pack (m := m5) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hm5z)
  exact ⟨st3, ar1, inRange linPtr (24 + 8 * 2), hwf3, hExt13, hwfAr1, hExtAr1.1, hExtAr1.2.1,
    hExtAr1.2.2.1, hcov1, by framecalc using hctx5⟩

private theorem rat_root_findrat_fail_pack {ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr :
    BitVec 64} {scrCap allocP : Nat} {st st1 st2 : PoolState} {ar : ArenaState} {P : FmpzPoly}
    {dP : BitVec 64 → Prop} {vz1 : AcbVal} {z0 : CComplex} {R : Mem 64 → Prop} {m3 : Mem 64}
    (h16Le : 16 ≤ scrCap) (hwfAr : ar.Wf) (hPne : P ≠ []) (hroot : evalZPolyC P z0 = (0, 0))
    (hcon1 : vz1.contains z0)
    (huniq1 : ∀ w : CComplex, vz1.contains w → evalZPolyC P w = (0, 0) → w = z0)
    (hwf2 : st2.Wf) (hExt12 : st.Extends st2) (hExt2 : st1.Extends st2)
    (hm3 : (ArbCtxPtrs arbPtr poolPtr st2 (scrPtr + 16#64) (scrCap - 16) ⋆
      BigRat.Slot scrPtr ⋆ ArbAt st2 zPtr vz1.1 ⋆ ArbAt st1 (zPtr + 40#64) vz1.2 ⋆
      cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
      cell64 (polyPtr + 8#64) arenaPtr ⋆ FlintArenaAt arenaPtr ar ⋆
      WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ R) m3) :
    RatRootJoinTry ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap st ar dP
      z0 R 1#64 m3 := by
  have hz1im := sep_mono (P' := ArbAt st2 (zPtr + 40#64) vz1.2) (fun _ h => q_arbAt_mono hExt2 h)
    (by framecalc using hm3 : (ArbAt st1 (zPtr + 40#64) vz1.2 ⋆ _) m3)
  have hz1P := q_acbAt_pack
    (by framecalc using hz1im : (ArbAt st2 zPtr vz1.1 ⋆ ArbAt st2 (zPtr + 40#64) vz1.2 ⋆ _) m3)
  have hreg16 := sep_mono (P' := region scrPtr 16) (fun _ h => q_bigRatSlot_to_region16 h)
    (by framecalc using hz1P : (BigRat.Slot scrPtr ⋆ _) m3)
  have hctx3 := q_factor_qqbarCtx_of_arbCtx (m := m3) (by framecalc using hreg16)
  exact ⟨st2, ar, allocP, 16, dP, P, vz1, Or.inr rfl, hwf2, hExt12, hwfAr,
    ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dP, h16Le,
    fun _ => ⟨hPne, hroot, hcon1, huniq1, by framecalc using hctx3⟩,
    fun h => absurd h (by decide)⟩

theorem qqbar_try_rat_root_wp (Γ : Env)
    (hArbCon0 : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hRefine : Γ.Has "qqbar_refine_enclosure" qqbarRefineEnclosureFullSpec)
    (hScrAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hFindRat : Γ.Has "qqbar_find_exact_rat_root" qqbarFindExactRatRootSpec)
    (hAllocZp : Γ.Has "qqbar_alloc_zp" qqbarAllocZpWideSpecF)
    (hBiNeg : Γ.Has "bi_neg" biNegOomSpec)
    (hSetLin : Γ.Has "qqbar_set_lin_poly" qqbarSetLinPolySpec)
    (hVerDiv : Γ.Has "qqbar_verify_factor_div" qqbarVerifyFactorDivSpec)
    (hCommit : Γ.Has "qqbar_poly_commit" qqbarPolyCommitFullSpec)
    (hAcbSetFmpq : Γ.Has "acb_set_fmpq" acbSetFmpqFullSpec) :
    ∀ xs m Q X, qqbarTryFactorSpec xs m Q X → Func.wp Γ qqbar_try_rat_root.body xs m Q X := by
  rintro ⟨ctx, pPtr, zPtr, ⟨⟩⟩ m Q X
    ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr, scrCap, st, ar, P, allocP, dP, vz, z0, R,
     hwfSt, hwfAr, hPne, hroot, hcon, huniq, hm, hQ⟩
  dsimp only [Func.wp, qqbar_try_rat_root, qqbar_try_rat_root_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hu⟩ := qqbarCtxPtrs_unpack
    (by framecalc using hm :
      (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
  have hReadsP := fmpzPolyAtCap_reads (m := m) (by
    have h1 :=
      withDom_elim (by framecalc using hu : (WithDom (FmpzPolyAtCap st pPtr P allocP) dP ⋆ _) m)
    framecalc using h1 : (FmpzPolyAtCap st pPtr P allocP ⋆ _) m)
  obtain ⟨cPtr, hs, _, hPnorm, hhsLen, _, hltP, hdenP, hldC, hldLen, _, hldE⟩ := hReadsP
  have hRet1 : Q (1#64, ()) m :=
    (hQ 1#64 st ar allocP dP P vz m (Or.inr rfl) hwfSt (PoolState.Extends.refl st) hwfAr
      (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).1 rfl hPne hroot hcon huniq hm
  wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hu),
    poolPtr, loadVal_cell64 (by framecalc using hu),
    arbPtr, loadVal_cell64 (by framecalc using hu),
    BitVec.ofNat 64 P.length, hldLen, ?_⟩
  fbranch hle2 hgt2
  · exact hRet1
  · have hPlen3 : 3 ≤ P.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (2 : BitVec 64).toNat = 2 from rfl] at hgt2; omega
    have hzu := q_acbAt_unpack (by framecalc using hu : (AcbAt st zPtr vz ⋆ _) m)
    refine wp_call_spec hArbCon0 ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vz.2, _, hwfSt, q_arbReads_of_arbAt (by framecalc using hzu),
      by framecalc using hzu, fun rc0 _ _ => ?_⟩
    dsimp only; fbranch hno0 hhas0
    · exact hRet1
    · have hdeg8 : (BitVec.ofNat 64 P.length - 1#64) * 8 = BitVec.ofNat 64 (8 * (P.length - 1)) :=
        by
        apply BitVec.eq_of_toNat_eq
        have h1Le : (1#64 : BitVec 64) ≤ BitVec.ofNat 64 P.length := by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le h1Le, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, show (8 : BitVec 64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)];
          omega
      have hlcLoad : loadVal m i64 (cPtr + (BitVec.ofNat 64 P.length - 1#64) * 8) =
          some (hs[P.length - 1]'(by omega)) := by rw [hdeg8]; exact hldE (P.length - 1) (by omega)
      have hlcDen : BigInt.Denotes st (hs[P.length - 1]'(by omega)) (P[P.length - 1]'(by omega)) :=
        BigIntListDenotes.getElem hdenP (P.length - 1) (by omega) (by omega)
      wp_unfold; refine ⟨cPtr, hldC, BitVec.ofNat 64 P.length, hldLen,
        hs[P.length - 1]'(by omega), hlcLoad, ?_⟩
      refine wp_call_spec hBitlen ?_; dsimp only [vals, Arg.val]
      refine ⟨st, P[P.length - 1]'(by omega), _, hwfSt, hlcDen, by framecalc using hu, ?_⟩
      dsimp only; wp_unfold
      fjoin_vars (inv := fun wpV mW => m = mW)
      · rintro rfl
        have ha :=
          qqbarCtxPtrs_to_arbCtx (m :=
            m) (by framecalc using hm :
              (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st ar scrPtr scrCap ⋆ _) m)
        refine wp_call_spec hRefine ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr, scrCap, st, P, allocP, dP, vz, z0, _, hwfSt, hPne, hroot, hcon,
          huniq, by framecalc using ha, fun rcR st1 vz1 m1 _ hwf1 hExt1 =>
            ⟨fun h1 hcon1 huniq1 hm1 => ?_, fun h0 hm1 => ?_⟩⟩
        · subst h1; dsimp only; fbranch hr0 hr1
          · exact absurd hr0 (by decide)
          · have hctx1 := q_factor_qqbarCtx_of_arbCtx (m := m1) (by framecalc using hm1)
            obtain ⟨_, _, _, hu1⟩ :=
              qqbarCtxPtrs_unpack (by framecalc using hctx1 :
                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st1 ar scrPtr scrCap ⋆ _) m1)
            wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hu1),
              BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hu1), ?_⟩
            refine wp_call_spec hScrAlloc ?_; dsimp only [vals, Arg.val]
            refine ⟨poolPtr, scrPtr, scrCap, _, hcap58, hscrPos, hscrFit, by framecalc using hu1,
              fun rPtr m2 hrRes => ?_⟩
            dsimp only
            let JoinTry : BitVec 64 → Mem 64 → Prop :=
              RatRootJoinTry ctx polyPtr arbPtr poolPtr arenaPtr scrPtr pPtr zPtr scrCap st ar
                dP z0 R
            fjoin_vars (inv := fun ok0 m0 =>
              m2 = m0 ∧ (ok0 = 1#64 ↔ rPtr ≠ 0#64) ∧ (ok0 = 0#64 ∨ ok0 = 1#64))
            · rintro ⟨rfl, hokIff, hok01⟩
              fjoin_vars (inv := fun okJ mJ => JoinTry okJ mJ)
              · rintro ⟨stJ, arJ, allocJ, used, dPJ, PJ, vzJ, h01, hwfJ, hExtJ, hwfArJ, hExtArJ,
                  hConsJ, hleU, h1J, h0J⟩
                wp_unfold
                rcases h01 with rfl | rfl
                · have hm0 := h0J rfl
                  obtain ⟨hok1, hok2, hmR⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos
                    hscrFit hleU (by framecalc using hm0)
                  exact ⟨hok1, hok2, (hQ 0#64 stJ arJ allocJ dPJ PJ vzJ _ (Or.inl rfl) hwfJ hExtJ
                    hwfArJ hExtArJ hConsJ).2 rfl (by framecalc using hmR)⟩
                · obtain ⟨hPJne, hPJrt, hPJc, hPJu, hmJ1⟩ := h1J rfl
                  obtain ⟨hok1, hok2, hmR⟩ := q_factor_qqbarCtx_restore_scr (m := mJ) hcap58 hscrPos
                    hscrFit hleU (by framecalc using hmJ1)
                  exact ⟨hok1, hok2, (hQ 1#64 stJ arJ allocJ dPJ PJ vzJ _ (Or.inr rfl) hwfJ hExtJ
                    hwfArJ hExtArJ hConsJ).1 rfl hPJne hPJrt hPJc hPJu (by framecalc using hmR)⟩
              · fbranch hok1 hok0
                · rcases hrRes with ⟨h0, _⟩ | ⟨hrEq, hrNe, h16Le, hm2⟩
                  · exact absurd
                      (hokIff.mp (by rcases hok01 with h | h; exact absurd h hok1; exact h))
                        (by simp [h0])
                  · have h16Al :
                      (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) +
                        7) / 8) * 8 = 16 := by decide
                    rw [h16Al] at h16Le hm2
                    have hsub1 := arbCtxPtrs_sub_bounds hcap58 hscrPos hscrFit h16Le
                    have hrSlot :=
                      sep_mono (P' := BigRat.Slot scrPtr) (fun _ h => q_region16_to_bigRatSlot h)
                      (by framecalc using hm2 : (region scrPtr 16 ⋆ _) m2)
                    have hz1u :=
                      q_acbAt_unpack (by framecalc using hrSlot : (AcbAt st1 zPtr vz1 ⋆ _) m2)
                    have ha2 := acbCtxPtrs_to_arbCtx (m := m2) hsub1.1 hsub1.2.1 hsub1.2.2
                      (by unfold AcbCtxPtrs; framecalc using hz1u :
                        (AcbCtxPtrs arbPtr poolPtr st1 (scrPtr + 16#64) (scrCap - 16) ⋆ _) m2)
                    refine wp_call_spec hFindRat ?_; dsimp only [vals, Arg.val]
                    refine ⟨poolPtr, scrPtr + 16#64, scrCap - 16, st1, P, allocP, dP, vz1.1, _,
                      hwf1, by omega, by rw [hrEq]; framecalc using ha2,
                      fun rcF st2 qR m3 _ hwf2 hExt2 => ⟨fun h1' hevQ hm3 => ?_, fun h0' hm3 => ?_⟩⟩
                    · subst h1'; rw [hrEq] at hm3; dsimp only; fbranch hfOk hfBad
                      · have hExt12 := PoolState.Extends.trans hExt1 hExt2
                        have hz1im :=
                          sep_mono (P' := ArbAt st2 (zPtr + 40#64) vz1.2) (fun _ h =>
                            q_arbAt_mono hExt2 h)
                          (by framecalc using hm3 : (ArbAt st1 (zPtr + 40#64) vz1.2 ⋆ _) m3)
                        have hz1P :=
                          q_acbAt_pack (by framecalc using hz1im :
                            (ArbAt st2 zPtr vz1.1 ⋆ ArbAt st2 (zPtr + 40#64) vz1.2 ⋆ _) m3)
                        have hctx3 :=
                          q_factor_qqbarCtx_of_arbCtx (m := m3) (by framecalc using hz1P)
                        have hctx3e :=
                          qqbarCtxPtrs_enter_frame (by framecalc using hctx3 :
                            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar _ _ ⋆ _) m3)
                        obtain ⟨_, _, _, hu3⟩ :=
                          qqbarCtxPtrs_unpack (by framecalc using hctx3e :
                            (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr st2 ar.clearRetired _
                              _ ⋆ _) m3)
                        have hwfAr0 : ar.clearRetired.Wf := ArenaState.Wf.clearRetired hwfAr
                        have hldTop3 :=
                          q_factor_flintArena_load_top (by framecalc using hu3 :
                            (FlintArenaAt arenaPtr ar.clearRetired ⋆ _) m3)
                        wp_unfold; refine ⟨polyPtr, loadVal_cell64 (by framecalc using hu3),
                          arenaPtr, loadVal_cell64 (by framecalc using hu3),
                          BitVec.ofNat 64 ar.top, hldTop3, ?_⟩
                        refine wp_call_spec hAllocZp ?_; dsimp only [vals, Arg.val]
                        refine ⟨ar.clearRetired, _, hwfAr0, by decide, by framecalc using hu3,
                          fun linPtr ar1 m4 hwfAr1 hExtAr1 hlinRes => ?_⟩
                        dsimp only
                        have h2Sz :
                          (if (2 : BitVec 64).toNat = 0 then 1 else (2 : BitVec 64).toNat) = 2 := by
                            decide
                        let linSlot : Mem 64 → Prop :=
                          if linPtr = 0#64 then emp
                          else fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
                            WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) m'
                        have hm4u : (BiPool.At poolPtr st2 ⋆ BigRat.AtRat st2 scrPtr qR ⋆
                            (if linPtr = 0#64 then emp
                             else fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
                               WithDom (FmpzPolyBufAt linPtr 0 wsL)
                                 (inRange linPtr (24 + 8 * 2)) m') ⋆
                            FlintArenaAt arenaPtr ar1 ⋆ cell64 ctx polyPtr ⋆
                            cell64 (ctx + 8#64) arbPtr ⋆ cell64 polyPtr poolPtr ⋆
                            cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                            cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
                            cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
                            region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom ar.retired ⋆
                            AcbAt st2 zPtr vz1 ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
                            R) m4 := by
                          rcases hlinRes with ⟨rfl, _, h⟩ | ⟨_, hne, _, wsL, hwsLL, h⟩
                          · exact rat_root_hm4u_nil (by framecalc using h)
                          · rw [h2Sz] at hwsLL h
                            exact rat_root_hm4u_cons hne hwsLL (by framecalc using h)
                        obtain ⟨rnH, rdH, hrnDen, hrdDen, hrCells⟩ := q_factor_bigRatAt_unpack
                          (by framecalc using hm4u : (BigRat.AtRat st2 scrPtr qR ⋆ _) m4)
                        wp_unfold;
                        refine ⟨rnH, by
                          rw [hrEq]; exact loadVal_cell64 (by framecalc using hrCells), ?_⟩
                        refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
                        refine ⟨st2, qR.num, _, hwf2, hrnDen, by framecalc using hm4u,
                          fun nnum st3 m5 hwf3 hExt3 hNegRes hm5 => ?_⟩
                        dsimp only
                        have hExt13 := PoolState.Extends.trans hExt12 hExt3
                        have hokEq1 : ok0 = 1#64 := by
                          rcases hok01 with h | h <;> first | exact absurd h hok1 | exact h
                        refine wp_join_group (fun xs mF => JoinTry xs.1 mF)
                          (fun _ xs mF hI => by wp_unfold; exact hJ xs.1 mF hI) (fun Jif hJif => ?_)
                        refine wp_join_group
                          (fun _ mE => RatRootElseJoin ctx polyPtr arbPtr poolPtr arenaPtr scrPtr
                            pPtr zPtr scrCap allocP st ar P dP vz1 qR R mE)
                          (fun _ _ mE hmE => by
                            wp_unfold
                            obtain ⟨hokA, hJ1⟩ := rat_root_else_body h16Le hwfAr hPne hroot hcon1
                              huniq1 hmE
                            exact ⟨hokA, by rw [hokEq1]; exact hJif (1#64, ()) _ hJ1⟩)
                          (fun Jelse hJelse => ?_)
                        rcases hlinRes with ⟨rfl, hCons0, _⟩ | ⟨hlinEq, hlinNe, har1Eq, _, _, _⟩
                        · simp only [↓reduceIte] at hm5
                          fbranch h0 hnz
                          · exact absurd rfl h0
                          · exact hJelse () m5 (rat_root_lin_oom_else hsub1 hwf3 hExt13 hExt3 hwfAr1
                              hExtAr1 (fun k => by
                                simpa [ArenaState.clearRetired, ArenaState.Delta] using hCons0 k)
                              (by framecalc using hm5))
                        · rw [h2Sz] at har1Eq
                          simp only [hlinNe, ↓reduceIte] at hm5
                          obtain ⟨mA, mB, huL, hdL, ⟨wsL, hwsLLen, hbufL⟩, hmB⟩ := sep_iff.mp
                            (by framecalc using hm5 :
                              ((fun m' => ∃ wsL : List (BitVec 64), wsL.length = 2 ∧
                                WithDom (FmpzPolyBufAt linPtr 0 wsL)
                                  (inRange linPtr (24 + 8 * 2)) m') ⋆ _) m5)
                          have hm5 :
                            (WithDom (FmpzPolyBufAt linPtr 0 wsL) (inRange linPtr (24 + 8 * 2)) ⋆
                              BiPool.At poolPtr st3 ⋆ BigRat.AtRat st2 scrPtr qR ⋆
                                FlintArenaAt arenaPtr ar1 ⋆
                              cell64 ctx polyPtr ⋆ cell64 (ctx + 8#64) arbPtr ⋆
                                cell64 polyPtr poolPtr ⋆
                              cell64 (polyPtr + 8#64) arenaPtr ⋆ cell64 arbPtr poolPtr ⋆
                              cell64 (arbPtr + 8#64) (scrPtr + 16#64) ⋆
                              cell64 (arbPtr + 16#64) (BitVec.ofNat 64 (scrCap - 16)) ⋆
                              region (scrPtr + 16#64) (scrCap - 16) ⋆ MemDom ar.retired ⋆
                              AcbAt st2 zPtr vz1 ⋆ WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆
                                R) m5 := by
                            have h0 :=
                              sep_iff.mpr ⟨mA, mB, huL, hdL, hbufL, hmB⟩; framecalc using h0
                          have hcov1 : ∀ k, (inRange linPtr (24 + 8 * 2) k ∨ ar1.retired k) ↔
                              inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar1.top - ar.top) k :=
                                by
                            intro k; rw [har1Eq, hlinEq];
                            simp [ArenaState.bump, ArenaState.clearRetired]
                          fbranch hlinNz hlinZ
                          · fbranch hnnumNz hnnumZ
                            · rcases hNegRes with h0'' | hDenNeg
                              · exact absurd h0'' hnnumNz
                              · have hqDenPos : (qR.den : Int) ≠ 0 :=
                                  Int.ofNat_ne_zero.mpr qR.den_nz
                                have hlinSlot := q_factor_fmpzPolyBufAt_to_slotCap
                                  (by framecalc using hm5 :
                                    (WithDom (FmpzPolyBufAt linPtr 0 wsL) _ ⋆ _) m5)
                                have hm5q :=
                                  sep_mono (P' := BigRat.AtRat st3 scrPtr qR) (fun _ h =>
                                    BigRat.AtRat.mono hExt3 h) (by framecalc using hlinSlot :
                                      (BigRat.AtRat st2 scrPtr qR ⋆ _) m5)
                                obtain ⟨_, rdH5, _, hrdDen5, hrC5⟩ :=
                                  q_factor_bigRatAt_unpack (by framecalc using hm5q :
                                    (BigRat.AtRat st3 scrPtr qR ⋆ _) m5)
                                wp_unfold;
                                refine ⟨rdH5, by
                                  rw [hrEq]; exact loadVal_cell64 (by framecalc using hrC5), ?_⟩
                                refine wp_call_spec hSetLin ?_; dsimp only [vals, Arg.val]
                                refine ⟨st3, ar1, -qR.num, (qR.den : Int), wsL.length,
                                  inRange linPtr (24 + 8 * 2), _,
                                  hwf3, hwfAr1, hDenNeg, hrdDen5, hqDenPos, by framecalc using hm5q,
                                  fun rcL ar2 allocL dL m6 _ hwfAr2 hExtAr2 hConsL hNoReL =>
                                    ⟨fun h1L hm6 => ?_, fun h0L hm6 => ?_⟩⟩
                                · subst h1L; dsimp only; fbranch hlOk hlBad
                                  · have hnr := hNoReL (by omega)
                                    rw [hnr.1, hnr.2.1, hnr.2.2] at hm6
                                    have hm6p :=
                                      sep_mono (P' :=
                                        WithDom (FmpzPolyAtCap st3 pPtr P allocP) dP) (fun _ h =>
                                          q_fmpzPolyAtCap_withDom_mono hExt3 h)
                                            (by framecalc using hm6 :
                                              (WithDom (FmpzPolyAtCap st2 pPtr P allocP) dP ⋆ _) m6)
                                    have hm6z :=
                                      sep_mono (P' := AcbAt st3 zPtr vz1) (fun _ h =>
                                        q_acbAt_mono hExt3 h) (by framecalc using hm6p :
                                          (AcbAt st2 zPtr vz1 ⋆ _) m6)
                                    have hctx6 :=
                                      qqbarCtxPtrs_pack (m :=
                                        m6) hsub1.1 hsub1.2.1 hsub1.2.2 (by framecalc using hm6z)
                                    refine wp_call_spec hVerDiv ?_; dsimp only [vals, Arg.val]
                                    refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr + 16#64,
                                      scrCap - 16, st3, ar1,
                                      P, [-qR.num,
                                        (qR.den : Int)], allocP, wsL.length, dP, inRange linPtr
                                          (24 + 8 * 2),
                                      vz1, _, hwf3, hwfAr1, by framecalc using hctx6,
                                      fun rcV st4 m7 h01V hwf4 hExt4 hVerSnd hm7 => ?_⟩
                                    dsimp only; fbranch hvOk hvBad
                                    · have hExt14 := PoolState.Extends.trans hExt13 hExt4
                                      have hrcV1 : rcV = 1#64 := by
                                        rcases h01V with h | h <;>
                                          first | exact absurd h hvOk | exact h
                                      obtain ⟨_, Cof, hMul, hCofNz⟩ := hVerSnd hrcV1
                                      obtain ⟨hLinZ0, hz0Q⟩ := rat_root_lin_z0_eq hqDenPos hcon1
                                        (hMul ▸ hroot) hCofNz
                                      have hm7pSlot :=
                                        withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocP)
                                        (fun _ h => fmpzPolyAtCap_to_slotCap h)
                                        (by framecalc using hm7 :
                                          (WithDom (FmpzPolyAtCap st4 pPtr P allocP) dP ⋆ _) m7)
                                      have hm7linAt :=
                                        withDom_mono_pred (P' :=
                                          FmpzPolyAt st4 linPtr [-qR.num, (qR.den : Int)])
                                        (fun _ h => fmpzPolyAtCap_to_at h)
                                        (by framecalc using hm7pSlot :
                                          (WithDom (FmpzPolyAtCap st4 linPtr _ _) _ ⋆ _) m7)
                                      have hEmpF :=
                                        sep_mono (P' := MemDom (fun _ => False)) (fun _ h =>
                                          q_factor_memDom_emp h) (by framecalc using hm7linAt :
                                            (emp ⋆ _) m7)
                                      have htopMod : (BitVec.ofNat 64 ar.top).toNat = ar.top := by
                                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
                                          have := hwfAr.1; have := hwfAr.2.1; omega)]
                                      have hSavedEq : ({ bufPtr := ar1.bufPtr, top :=
                                        (BitVec.ofNat 64 ar.top).toNat, cap := ar1.cap, retired :=
                                          fun _ => False } : ArenaState) = ar.clearRetired := by
                                        rw [htopMod, hExtAr1.1, hExtAr1.2.1]; rfl
                                      refine wp_join_group (fun xs mF => JoinTry xs.1 mF)
                                        (fun _ xs mF hI => by
                                          wp_unfold; exact hJif xs mF hI) (fun Jc hJc => ?_)
                                      refine wp_call_spec hCommit ?_; dsimp only [vals, Arg.val]
                                      refine ⟨polyPtr, arbPtr, poolPtr, arenaPtr, scrPtr + 16#64,
                                        scrCap - 16, st4, ar1,
                                        [-qR.num, (qR.den : Int)], allocP, dP, fun _ =>
                                          False, _, hwf4, hwfAr1,
                                        by rw [htopMod]; exact hExtAr1.2.2.1,
                                        by rw [htopMod]; exact hwfAr.2.2.1,
                                        Or.inl ⟨inRange linPtr (24 + 8 * 2),
                                          fun k => by
                                            rw [htopMod, hExtAr1.1];
                                            simpa [ArenaState.clearRetired] using hcov1 k,
                                          by framecalc using hEmpF⟩,
                                        fun rcC arC allocC dPC m8 _ hwfArC hExtArC hConsC _ =>
                                          ⟨fun h1C hm8 => ?_, fun h0C _ _ hm8 => ?_⟩⟩
                                      · subst h1C; rw [hSavedEq] at hExtArC hConsC
                                        dsimp only; fbranch hcOk hcBad
                                        · obtain ⟨hwfArF, hExtArF, hConsF, hm8ret⟩ :=
                                            q_factor_qqbarCtx_restore_retired hwfArC hExtArC hConsC
                                              (by framecalc using hm8 :
                                                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr
                                                  st4 arC _ _ ⋆ MemDom ar.retired ⋆ _) m8)
                                          have hm8q :=
                                            sep_mono (P' := BigRat.AtRat st4 scrPtr qR) (fun _ h =>
                                              BigRat.AtRat.mono hExt4 h)
                                            (by framecalc using hm8ret :
                                              (BigRat.AtRat st3 scrPtr qR ⋆ _) m8)
                                          have hm8z :=
                                            q_acbAt_to_slot_sep (by framecalc using hm8q :
                                              (AcbAt st4 zPtr vz1 ⋆ _) m8)
                                          have ha8 :=
                                            qqbarCtxPtrs_to_arbCtx (m :=
                                              m8) (by framecalc using hm8z :
                                                (QqbarCtxPtrs ctx polyPtr arbPtr poolPtr arenaPtr
                                                  st4 (arC.retire ar.retired) _ _ ⋆ _) m8)
                                          obtain ⟨_, _, _, ha8c⟩ :=
                                            arbCtxPtrs_to_acbCtx (by framecalc using ha8 :
                                              (ArbCtxPtrs arbPtr poolPtr st4 _ _ ⋆ _) m8)
                                          refine wp_call_spec hAcbSetFmpq ?_;
                                          dsimp only [vals, Arg.val]
                                          refine ⟨poolPtr, scrPtr + 16#64, scrCap - 16, st4, qR, _,
                                            hwf4,
                                            hsub1.1, hsub1.2.1, hsub1.2.2, by
                                              rw [hrEq]; framecalc using ha8c,
                                            fun rcA st5 vz5 m9 _ hwf5 hExt5 =>
                                              ⟨fun h1A hcon5 _ hm9 => ?_, fun h0A hm9 => ?_⟩⟩
                                          · subst h1A; rw [hrEq] at hm9; dsimp only;
                                            fbranch haOk haBad
                                            · exact hJc (1#64, ()) m9
                                                (rat_root_commit_ok_pack hsub1 h16Le hqDenPos
                                                  (PoolState.Extends.trans hExt14 hExt5) hExt5
                                                  hwf5 hwfArF hExtArF hConsF hLinZ0 hz0Q hcon5
                                                  (by framecalc using hm9))
                                            · exact absurd haBad (by decide)
                                          · subst h0A; rw [hrEq] at hm9; dsimp only;
                                            fbranch haOk haBad
                                            · exact absurd haOk (by decide)
                                            · exact hJc (0#64, ()) m9
                                                (rat_root_commit_fail_pack hsub1 h16Le
                                                  (PoolState.Extends.trans hExt14 hExt5)
                                                  hwf5 hwfArF hExtArF hConsF
                                                  (by framecalc using hm9))
                                        · exact absurd hcBad (by decide)
                                      · subst h0C; rw [hSavedEq] at hm8
                                        dsimp only; fbranch hcOk hcBad
                                        · exact absurd hcOk (by decide)
                                        · exact hJc (0#64, ()) m8
                                            (rat_root_commit0_pack hwfAr0 h16Le hwf4 hExt14 hExt4
                                              (by framecalc using hm8))
                                    · exact hJelse () m7 (rat_root_verdiv_fail_else hwf4
                                        (PoolState.Extends.trans hExt13 hExt4) hExt4 hwfAr1 hExtAr1
                                        hcov1 (by framecalc using hm7))
                                  · exact absurd hlBad (by decide)
                                · subst h0L; dsimp only; fbranch hlOk hlBad
                                  · exact absurd hlOk (by decide)
                                  · have hnr := hNoReL (by omega)
                                    rw [hnr.1, hnr.2.1, hnr.2.2] at hm6
                                    exact hJelse () m6 (rat_root_setlin_fail_else hsub1 hwf3 hExt13
                                      hExt3 hwfAr1 hExtAr1 hcov1 (by framecalc using hm6))
                            · exact hJelse () m5 (rat_root_linz_fail_else hsub1 hwf3 hExt13 hExt3
                                hwfAr1 hExtAr1 hcov1 (by framecalc using hm5))
                          · exact absurd hlinZ hlinNe
                      · exact absurd hfBad (by decide)
                    · subst h0'; rw [hrEq] at hm3; dsimp only; fbranch hfOk hfBad
                      · exact absurd hfOk (by decide)
                      · have hokEq1 : ok0 = 1#64 := by
                          rcases hok01 with h | h <;> first | exact absurd h hok1 | exact h
                        rw [hokEq1]
                        exact hJ 1#64 m3 (rat_root_findrat_fail_pack h16Le hwfAr hPne hroot hcon1
                          huniq1 hwf2 (PoolState.Extends.trans hExt1 hExt2) hExt2
                          (by framecalc using hm3))
                · rcases hrRes with ⟨_, hm2⟩ | ⟨_, hrNe, _⟩
                  · have hctx2 :=
                      qqbarCtxPtrs_pack (m := m2) hcap58 hscrPos hscrFit (by framecalc using hm2)
                    have hpDrop :=
                      withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocP) (fun _ h =>
                        fmpzPolyAtCap_to_slotCap h) (by framecalc using hctx2 :
                          (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m2)
                    have hzDrop :=
                      q_acbAt_to_slot_sep (by framecalc using hpDrop : (AcbAt st1 zPtr vz1 ⋆ _) m2)
                    rw [hok0]
                    exact hJ 0#64 m2 ⟨st1, ar, allocP, 0, dP, [], (.indet, .indet), Or.inl rfl,
                      hwf1,
                      hExt1, hwfAr, ArenaState.Extends.refl ar, ArenaState.Conserves.refl ar dP,
                      Nat.zero_le _, fun h => absurd h (by decide), fun _ => by
                        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero,
                          region_zero]
                        framecalc using hzDrop⟩
                  · exact absurd (hokIff.mpr hrNe) (by rw [hok0]; decide)
            · fbranch hrNz hrZ
              · exact hJ 1#64 m2 ⟨rfl, ⟨fun _ => hrNz, fun _ => rfl⟩, Or.inr rfl⟩
              · exact hJ 0#64 m2 ⟨rfl, ⟨fun h => absurd h (by decide), fun h => absurd hrZ h⟩,
                  Or.inl rfl⟩
        · subst h0; dsimp only; fbranch hr0 hr1
          · have hctx1 := q_factor_qqbarCtx_of_arbCtx (m := m1) (by framecalc using hm1)
            have hpDrop :=
              withDom_mono_pred (P' := FmpzPolySlotCap pPtr allocP) (fun _ h =>
                fmpzPolyAtCap_to_slotCap h) (by framecalc using hctx1 :
                  (WithDom (FmpzPolyAtCap st1 pPtr P allocP) dP ⋆ _) m1)
            exact (hQ 0#64 st1 ar allocP dP [] (.indet, .indet) m1 (Or.inl rfl) hwf1 hExt1 hwfAr
              (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dP)).2 rfl
              (by framecalc using hpDrop)
          · exact absurd rfl hr1
      · wp_unfold; fbranch hltDef hgeDef
        · exact hJ 128#64 m rfl
        · exact hJ _ m rfl

end

end LeanQbe.T.Examples.Flint.Proofs
