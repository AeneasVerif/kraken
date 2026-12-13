/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Src.BigRat
public import LeanQbe.T.Examples.Flint.Src.FmpzPoly
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Spec.ArbFull
public import LeanQbe.T.Examples.Flint.Spec.FmpzPolyFull
import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyCore
import LeanQbe.T.Examples.Flint.Proofs.FmpzPolyRing
import LeanQbe.T.Examples.Flint.Proofs.ArbAlgMath
import LeanQbe.T.Examples.Flint.Proofs.CaHeap
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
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
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# Core Dependency Bridges for `CaDeps.caDepsSpecs` (`Proofs/CaDepsBridgeCore.lean`)

Provides (`set_option framecalc.check true`, `<= std3`, `0` `sorry`):
1. Direct `Spec.Le` bridges from `FmpqMatFull` / `ArbFull` to `CaDeps`:
   * `brFromI64_le_ca`
   * All 13 `arb_*` bridges (`arbSetSi_le_ca`, `arbSetFmpz_le_ca`, `arbAbs_le_ca`,
     `arbIsZero_le_ca`, `arbIsPositive_le_ca`, `arbLt_le_ca`, `arbMulSi_le_ca`,
     `arbSqrt_le_ca`, `arbConstPi_le_ca`, `arbConstLog2_le_ca`, `arbSub_le_ca`,
     `arbDiv_le_ca`, `arbGetUniqueFmpz_le_ca`).
2. `Reads`-mode `Γ`-parametric WP proofs for `CaDeps`:
   * `br_add_ca_wp`, `br_sub_ca_wp`, `br_mul_ca_wp`, `br_div_ca_wp`
   * `fmpz_poly_set_ca_wp`, `fmpz_poly_equal_ca_wp`, `fmpz_poly_derivative_ca_wp`
   * Plus `brCmpOomReadsSpec` / `br_cmp_oom_reads_wp` (sound pool-stepping OOM-aware
     contract for `br_cmp.body`, since `br_cmp` calls `bi_mul` when denominators differ).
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
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private Shared Helpers -/

private theorem cbc_arb_slot_ne_slot {p q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot q ⋆ R) m) : p ≠ q := by
  have h1 := arb_slot_unpack (by framecalc using hm : (ArbSlot p ⋆ (ArbSlot q ⋆ R)) m)
  have h2 := arb_slot_unpack (by framecalc using h1 : (ArbSlot q ⋆ _) m)
  obtain ⟨m1, m2, hu1, hd1, ⟨w0, w1, w2, hm1⟩, hm2⟩ := sep_iff.mp
    (by framecalc using h2 :
      (ArfSlot p ⋆ (ArfSlot q ⋆ (MagSlot (p + 24#64) ⋆ MagSlot (q + 24#64) ⋆ R))) m)
  obtain ⟨m21, m22, hu2, hd2, ⟨u0, u1, u2, hm21⟩, hm22⟩ := sep_iff.mp hm2
  have hfull : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2) ⋆
      ((cell64 q u0 ⋆ cell64 (q + 8#64) u1 ⋆ cell64 (q + 16#64) u2) ⋆
        (MagSlot (p + 24#64) ⋆ MagSlot (q + 24#64) ⋆ R))) m :=
    sep_iff.mpr ⟨m1, m2, hu1, hd1, hm1, sep_iff.mpr ⟨m21, m22, hu2, hd2, hm21, hm22⟩⟩
  exact cell64_sep_ne (by framecalc using hfull :
    (cell64 p w0 ⋆ cell64 q u0 ⋆
      (cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (q + 8#64) u1 ⋆
        cell64 (q + 16#64) u2 ⋆ MagSlot (p + 24#64) ⋆ MagSlot (q + 24#64) ⋆ R)) m)

private theorem cbc_arb_slot_ne_at {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  have h1 := sep_mono (P' := ArbSlot q) (fun _ => arb_at_to_slot)
    (by framecalc using hm : (ArbAt st q v ⋆ (ArbSlot p ⋆ R)) m)
  exact cbc_arb_slot_ne_slot (by framecalc using h1 : (ArbSlot p ⋆ ArbSlot q ⋆ R) m)

private theorem cbc_arb_at_ne_at {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q := by
  have h1 := sep_mono (P' := ArbSlot p) (fun _ => arb_at_to_slot)
    (by framecalc using hm : (ArbAt st p vp ⋆ (ArbAt st q vq ⋆ R)) m)
  exact cbc_arb_slot_ne_at (by framecalc using h1 : (ArbSlot p ⋆ ArbAt st q vq ⋆ R) m)

private theorem cbc_caArbIsExactZero_iff (v : ArbVal) :
    caArbIsExactZero v = true ↔ ∃ b : RatBall, v = .ball b ∧ b.mid = 0 ∧ b.rad = 0 := by
  cases v with
  | indet => simp [caArbIsExactZero]
  | ball b => simp [caArbIsExactZero]

private theorem cbc_arbBinCtx_le_full {P : CReal → CReal → Prop} {f : CReal → CReal → CReal}
    {certDom : Bool} :
    Spec.Le (CaDeps.arbBinCtxSpec P f) (arbBinaryFullSpec P f certDom) := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, vy, R, hwf, hm, hQ⟩
  change (ArbCtxPtrs ctx pool st scr cap ⋆
    (if res = x then ArbAt st res vx ⋆ ArbAt st y vy
     else ArbSlot res ⋆ ArbAt st x vx ⋆ ArbAt st y vy) ⋆ R) m at hm
  by_cases hrx : res = x
  · subst hrx
    simp only [↓reduceIte] at hm
    have hry : res ≠ y := cbc_arb_at_ne_at
      (by framecalc using hm : (ArbAt st res vx ⋆ ArbAt st y vy ⋆
        (ArbCtxPtrs ctx pool st scr cap ⋆ R)) m)
    refine ⟨pool, scr, st, cap, vx, vy, R, hwf, ?_, fun rc st' vr m' h01 hwf' hExt =>
      ⟨fun h1 hcont _ hm' => ?_, fun h0 hm' => ?_⟩⟩
    · unfold ArbBinPre; simp only [hry, ↓reduceIte]; framecalc using hm
    · unfold ArbBinRest at hm'; simp only [hry, ↓reduceIte] at hm'
      refine (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).1 h1 hcont ?_
      simp only [↓reduceIte]
      change (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbAt st' res vr ⋆ emp ⋆
        ArbAt st' y vy ⋆ R) m'
      framecalc using hm'
    · unfold ArbBinRest at hm'; simp only [hry, ↓reduceIte] at hm'
      refine (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).2 h0 ?_
      simp only [↓reduceIte]
      change (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbSlot res ⋆ emp ⋆ ArbAt st' y vy ⋆ R) m'
      framecalc using hm'
  · simp only [hrx, ↓reduceIte] at hm
    have hry : res ≠ y := cbc_arb_slot_ne_at
      (by framecalc using hm : (ArbSlot res ⋆ ArbAt st y vy ⋆
        (ArbCtxPtrs ctx pool st scr cap ⋆ ArbAt st x vx ⋆ R)) m)
    have hxy : x ≠ y := cbc_arb_at_ne_at
      (by framecalc using hm : (ArbAt st x vx ⋆ ArbAt st y vy ⋆
        (ArbCtxPtrs ctx pool st scr cap ⋆ ArbSlot res ⋆ R)) m)
    refine ⟨pool, scr, st, cap, vx, vy, R, hwf, ?_, fun rc st' vr m' h01 hwf' hExt =>
      ⟨fun h1 hcont _ hm' => ?_, fun h0 hm' => ?_⟩⟩
    · unfold ArbBinPre; simp only [hrx, hry, hxy, ↓reduceIte]; framecalc using hm
    · unfold ArbBinRest at hm'; simp only [hrx, hry, hxy, ↓reduceIte] at hm'
      refine (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).1 h1 hcont ?_
      simp only [hrx, ↓reduceIte]
      change (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbAt st' res vr ⋆ ArbAt st' x vx ⋆
        ArbAt st' y vy ⋆ R) m'
      framecalc using hm'
    · unfold ArbBinRest at hm'; simp only [hrx, hry, hxy, ↓reduceIte] at hm'
      refine (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).2 h0 ?_
      simp only [hrx, ↓reduceIte]
      change (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbSlot res ⋆ ArbAt st' x vx ⋆
        ArbAt st' y vy ⋆ R) m'
      framecalc using hm'

/-! ## 1. Direct `Spec.Le` Bridges (`FmpqMatFull` / `ArbFull` → `CaDeps`) -/

public section

theorem brFromI64_le_ca : Spec.Le CaDeps.brFromI64OomSpec brFromI64OomSpec := by
  rintro ⟨pool, out, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  exact ⟨st, R, hwf, hm, fun rc st' m' h01 hwf' hExt => hQ rc st' m' h01 ⟨hwf', hExt⟩⟩

theorem arbSetSi_le_ca : Spec.Le CaDeps.arbSetSiSpec arbSetSiFullSpec := by
  rintro ⟨pool, res, v, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  exact ⟨st, R, hwf, hm, fun rc st' m' h01 hwf' hExt => hQ rc st' m' h01 ⟨hwf', hExt⟩⟩

theorem arbSetFmpz_le_ca : Spec.Le CaDeps.arbSetFmpzSpec arbSetFmpzFullSpec :=
  fun _ _ _ _ h => h

theorem arbAbs_le_ca : Spec.Le CaDeps.arbAbsSpec arbAbsFullSpec := by
  rintro ⟨pool, res, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  have hne : res ≠ x := cbc_arb_slot_ne_at
    (by framecalc using hm : (ArbSlot res ⋆ ArbAt st x vx ⋆ (BiPool.At pool st ⋆ R)) m)
  refine ⟨st, vx, R, hwf, ?_, fun rc st' vr m' h01 hwf' hExt =>
    ⟨fun h1 hcont hm' => ?_, fun h0 hm' => ?_⟩⟩
  · unfold ArbUnaryPre; simp only [hne, ↓reduceIte]; framecalc using hm
  · unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).1 h1 hcont (by framecalc using hm')
  · unfold ArbUnaryRest at hm'; simp only [hne, ↓reduceIte] at hm'
    exact (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).2 h0 (by framecalc using hm')

theorem arbIsZero_le_ca : Spec.Le CaDeps.arbIsZeroSpec arbIsZeroFullSpec := by
  rintro ⟨x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  refine ⟨st, vx, hwf, ArbReads.of_arbAt hm, fun rc h01 hiff => ?_⟩
  rcases h01 with rfl | rfl
  · have hfalse : caArbIsExactZero vx = false := by
      cases hz : caArbIsExactZero vx
      · rfl
      · exfalso
        have h1 := hiff.mpr ((cbc_caArbIsExactZero_iff vx).mp hz)
        exact absurd h1 (by decide)
    simpa [hfalse] using hQ
  · have htrue : caArbIsExactZero vx = true := (cbc_caArbIsExactZero_iff vx).mpr (hiff.mp rfl)
    simpa [htrue] using hQ

theorem arbIsPositive_le_ca : Spec.Le CaDeps.arbIsPositiveSpec arbIsPositiveFullSpec := by
  rintro ⟨pool, x, ⟨⟩⟩ m Q X ⟨st, vx, R, hwf, hm, hQ⟩
  refine ⟨st, vx, ArbAt st x vx ⋆ R, hwf,
    ArbReads.of_arbAt (by framecalc using hm : (ArbAt st x vx ⋆ (BiPool.At pool st ⋆ R)) m),
    by framecalc using hm, fun rc h01 _ hpos => hQ rc h01 hpos⟩

theorem arbLt_le_ca : Spec.Le CaDeps.arbLtSpec arbLtFullSpec := by
  rintro ⟨ctx, x, y, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, vy, R, hwf, hm, hQ⟩
  change (ArbCtxPtrs ctx pool st scr cap ⋆ ArbAt st x vx ⋆ ArbAt st y vy ⋆ R) m at hm
  have hne : x ≠ y := cbc_arb_at_ne_at
    (by framecalc using hm : (ArbAt st x vx ⋆ ArbAt st y vy ⋆
      (ArbCtxPtrs ctx pool st scr cap ⋆ R)) m)
  refine ⟨pool, scr, st, cap, vx, vy, R, hwf, ?_, fun rc st' m' h01 hwf' hExt hlt hm' => ?_⟩
  · unfold ArbCmpPair; simp only [hne, ↓reduceIte]; framecalc using hm
  · unfold ArbCmpPair at hm'; simp only [hne, ↓reduceIte] at hm'
    refine hQ rc st' m' h01 ⟨hwf', hExt⟩ hlt ?_
    change (ArbCtxPtrs ctx pool st' scr cap ⋆ ArbAt st' x vx ⋆ ArbAt st' y vy ⋆ R) m'
    framecalc using hm'

theorem arbMulSi_le_ca : Spec.Le CaDeps.arbMulSiSpec arbMulSiFullSpec := by
  rintro ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, R, hwf, _, hm, hQ⟩
  exact ⟨pool, scr, st, cap, vx, R, hwf, hm,
    fun rc st' vr m' h01 hwf' hExt => hQ rc st' vr m' h01 ⟨hwf', hExt⟩⟩

theorem arbSqrt_le_ca : Spec.Le CaDeps.arbSqrtSpec arbSqrtFullSpec := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, R, hwf, hm, hQ⟩
  refine ⟨pool, scr, st, cap, vx, R, hwf, (fun _ h => nomatch h), hm,
    fun rc st' vr m' h01 hwf' hExt =>
      ⟨fun h1 hcont _ hm' => (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).1 h1 hcont hm',
       fun h0 hm' => (hQ rc st' vr m' h01 ⟨hwf', hExt⟩).2 h0 hm'⟩⟩

theorem arbConstPi_le_ca : Spec.Le CaDeps.arbConstPiSpec arbConstPiFullSpec := by
  rintro ⟨ctx, res, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, R, hwf, hp, hm, hQ⟩
  exact ⟨pool, scr, st, cap, R, hwf, hp, hm,
    fun rc st' vr m' h01 hwf' hExt => hQ rc st' vr m' h01 ⟨hwf', hExt⟩⟩

theorem arbConstLog2_le_ca : Spec.Le CaDeps.arbConstLog2Spec arbConstLog2FullSpec := by
  rintro ⟨ctx, res, prec, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, R, hwf, hp, hm, hQ⟩
  exact ⟨pool, scr, st, cap, R, hwf, hp, hm,
    fun rc st' vr m' h01 hwf' hExt => hQ rc st' vr m' h01 ⟨hwf', hExt⟩⟩

theorem arbSub_le_ca : Spec.Le CaDeps.arbSubSpec arbSubFullSpec :=
  cbc_arbBinCtx_le_full

theorem arbDiv_le_ca : Spec.Le CaDeps.arbDivSpec arbDivFullSpec :=
  cbc_arbBinCtx_le_full

theorem arbGetUniqueFmpz_le_ca :
    Spec.Le CaDeps.arbGetUniqueFmpzCtxSpec arbGetUniqueFmpzFullSpec := by
  rintro ⟨ctx, zOut, x, ⟨⟩⟩ m Q X ⟨pool, scr, cap, st, vx, wOld, R, hwf, hm, hQ⟩
  refine ⟨pool, scr, wOld, st, cap, vx, R, hwf, hm,
    fun rc zh st' m' h01 hwf' hExt h1spec hm' => ?_⟩
  rcases h01 with rfl | rfl
  · exact (hQ 0#64 st' zh 0 m' (Or.inl rfl) ⟨hwf', hExt⟩).2 rfl hm'
  · obtain ⟨k, hdk, _, huniq⟩ := h1spec rfl
    exact (hQ 1#64 st' zh k m' (Or.inr rfl) ⟨hwf', hExt⟩).1 rfl hdk huniq hm'

#assert_std3 brFromI64_le_ca
#assert_std3 arbSetSi_le_ca
#assert_std3 arbSetFmpz_le_ca
#assert_std3 arbAbs_le_ca
#assert_std3 arbIsZero_le_ca
#assert_std3 arbIsPositive_le_ca
#assert_std3 arbLt_le_ca
#assert_std3 arbMulSi_le_ca
#assert_std3 arbSqrt_le_ca
#assert_std3 arbConstPi_le_ca
#assert_std3 arbConstLog2_le_ca
#assert_std3 arbSub_le_ca
#assert_std3 arbDiv_le_ca
#assert_std3 arbGetUniqueFmpz_le_ca

end

/-! ## 2. `Reads`-Mode `BigRat` OOM WP Proofs (`br_add`, `br_sub`, `br_mul`, `br_div`) -/

private theorem cbc_bigRatReads_load {st : PoolState} {m : Mem 64} {p : BitVec 64} {q : Rat}
    (hr : BigRatReads st m p q) :
    ∃ hn hd : BitVec 64,
      BigInt.Denotes st hn (BigRat.ofRat q).num ∧
      BigInt.Denotes st hd ((BigRat.ofRat q).den : Int) ∧
      loadVal m i64 p = some hn ∧ loadVal m i64 (p + 8#64) = some hd := by
  obtain ⟨mSub, hsub, hn, hd, hcells, hdn, hdd⟩ := hr
  have h1 : loadVal mSub i64 p = some hn := loadVal_cell64 (by framecalc using hcells)
  have h2 : loadVal mSub i64 (p + 8#64) = some hd := loadVal_cell64 (by framecalc using hcells)
  exact ⟨hn, hd, hdn, hdd, loadVal_of_memSub hsub h1, loadVal_of_memSub hsub h2⟩

private theorem cbc_brBin_pre_load {st : PoolState} {pool out a b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if out = a then
        if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
        else BigRat.AtRat st out qa
      else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆ BiPool.At pool st ⋆
      (fun mR => (out ≠ a → BigRatReads st mR a qa) ∧
        (out ≠ b → BigRatReads st mR b qb) ∧ R mR)) m) :
    ∃ an ad bn bd : BitVec 64,
      BigInt.Denotes st an (BigRat.ofRat qa).num ∧
      BigInt.Denotes st ad ((BigRat.ofRat qa).den : Int) ∧
      BigInt.Denotes st bn (BigRat.ofRat qb).num ∧
      BigInt.Denotes st bd ((BigRat.ofRat qb).den : Int) ∧
      loadVal m i64 a = some an ∧ loadVal m i64 (a + 8#64) = some ad ∧
      loadVal m i64 b = some bn ∧ loadVal m i64 (b + 8#64) = some bd ∧
      (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R) m := by
  obtain ⟨_, mR, hu1, _, _, hRa, hRb, _⟩ := sep_iff.mp hm
  have hsubR : memSub mR m := by rw [← hu1]; exact memSub_union_right
  have hmDrop : ((if out = a then
      if out = b then fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0
      else BigRat.AtRat st out qa
    else if out = b then BigRat.AtRat st out qb else BigRat.Slot out) ⋆
    BiPool.At pool st ⋆ R) m :=
    sep_mono_r (fun _ h => h.2.2) hm
  by_cases h1 : out = a
  · subst h1; simp only [↓reduceIte] at hmDrop
    by_cases h2 : out = b
    · subst h2; simp only [↓reduceIte] at hmDrop
      obtain ⟨m1, m2, hu, hd, ⟨hqEq, hm1⟩, hm2⟩ := sep_iff.mp
        (by framecalc using hmDrop :
          ((fun m0 => qa = qb ∧ BigRat.AtRat st out qa m0) ⋆ (BiPool.At pool st ⋆ R)) m)
      subst hqEq
      have hmAt : (BigRat.AtRat st out qa ⋆ (BiPool.At pool st ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      obtain ⟨an, ad, hdan, hdad, hcells⟩ := bigRat_atRat_unpack hmAt
      have hslot := bigRat_atRat_to_slot_sep hmAt
      exact ⟨an, ad, an, ad, hdan, hdad, hdan, hdad,
        loadVal_cell64 (by framecalc using hcells), loadVal_cell64 (by framecalc using hcells),
        loadVal_cell64 (by framecalc using hcells), loadVal_cell64 (by framecalc using hcells),
        by framecalc using hslot⟩
    · simp only [h2, ↓reduceIte] at hmDrop
      have hmAt : (BigRat.AtRat st out qa ⋆ (BiPool.At pool st ⋆ R)) m := by framecalc using hmDrop
      obtain ⟨an, ad, hdan, hdad, hcells⟩ := bigRat_atRat_unpack hmAt
      obtain ⟨bn, bd, hdbn, hdbd, lb1, lb2⟩ :=
        cbc_bigRatReads_load (BigRatReads.mono_mem hsubR (hRb h2))
      have hslot := bigRat_atRat_to_slot_sep hmAt
      exact ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd,
        loadVal_cell64 (by framecalc using hcells), loadVal_cell64 (by framecalc using hcells),
        lb1, lb2, by framecalc using hslot⟩
  · simp only [h1, ↓reduceIte] at hmDrop
    by_cases h2 : out = b
    · subst h2; simp only [↓reduceIte] at hmDrop
      have hmAt : (BigRat.AtRat st out qb ⋆ (BiPool.At pool st ⋆ R)) m := by framecalc using hmDrop
      obtain ⟨bn, bd, hdbn, hdbd, hcells⟩ := bigRat_atRat_unpack hmAt
      obtain ⟨an, ad, hdan, hdad, la1, la2⟩ :=
        cbc_bigRatReads_load (BigRatReads.mono_mem hsubR (hRa h1))
      have hslot := bigRat_atRat_to_slot_sep hmAt
      exact ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd,
        la1, la2,
        loadVal_cell64 (by framecalc using hcells), loadVal_cell64 (by framecalc using hcells),
        by framecalc using hslot⟩
    · simp only [h2, ↓reduceIte] at hmDrop
      obtain ⟨an, ad, hdan, hdad, la1, la2⟩ :=
        cbc_bigRatReads_load (BigRatReads.mono_mem hsubR (hRa h1))
      obtain ⟨bn, bd, hdbn, hdbd, lb1, lb2⟩ :=
        cbc_bigRatReads_load (BigRatReads.mono_mem hsubR (hRb h2))
      exact ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2,
        by framecalc using hmDrop⟩

private def cbcBrAddSubBody (opName : String) (xs : Tup Val [i64, i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var xs.snd.snd.fst) fun ld =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.snd.fst, Arg.imm 8, ())) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld_1 =>
  Expr.load i64 (Arg.var xs.snd.snd.snd.fst) fun ld_2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.snd.snd.fst, Arg.imm 8, ())) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld_3 =>
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var xs.fst, Arg.var ld, Arg.var ld_3, ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
      (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
        (Arg.var xs.fst, Arg.var ld_2, Arg.var ld_1, ()) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p_2.fst, Arg.imm 0, ())) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) opName
          (Arg.var xs.fst, Arg.var p.fst, Arg.var p_2.fst, ()) fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.imm 0, ())) fun p_4 =>
        Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
            (Arg.var xs.fst, Arg.var ld_1, Arg.var ld_3, ()) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_5.fst, Arg.imm 0, ())) fun p_6 =>
          Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
              (Arg.var xs.fst, Arg.var xs.snd.fst, Arg.var p.fst, Arg.var p_5.fst, ()) fun p =>
            (Expr.ret (Arg.var p.fst, ())))))))
    Blocks.nil)
  fun Js =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_1, Arg.imm 3, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_3, Arg.imm 3, ())) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) opName
        (Arg.var xs.fst, Arg.var ld, Arg.var ld_2, ()) fun p =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.store (t := i64) (Arg.var p.fst) (Arg.var xs.snd.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.fst, Arg.imm 8, ())) fun p =>
          Expr.store (t := i64) (Arg.imm 3) (Arg.var p.fst) (Expr.ret (Arg.imm 1, ())))))
      (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private theorem cbc_br_addsub_ca_wp (Γ : Env) (opName : String)
    (opInt : Int → Int → Int) (opRat : Rat → Rat → Rat)
    (hOpOom : Γ.Has (as := [i64, i64, i64]) (bs := [i64]) opName
      (fun (xs : Tup Val [i64, i64, i64]) m (Q : Post [i64]) _ =>
      let (pool, a, b, ()) := xs
      ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
        (BiPool.At pool st ⋆ R) m ∧
        ∀ (res : Val i64) st' m',
          st'.Wf → st.Extends st' →
          (res = 0#64 ∨ BigInt.Denotes st' res (opInt za zb)) →
          (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'))
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hNormEq : ∀ (qa qb : Rat)
      (h : ((BigRat.ofRat qa).den : Int) * ((BigRat.ofRat qb).den : Int) ≠ 0),
      BigRat.mkNorm
        (opInt ((BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int))
               ((BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)))
        (((BigRat.ofRat qa).den : Int) * ((BigRat.ofRat qb).den : Int)) h =
      BigRat.ofRat (opRat qa qb))
    (hDen1 : ∀ {qa qb : Rat}, (BigRat.ofRat qa).den = 1 → (BigRat.ofRat qb).den = 1 →
      BigRat.ofRat (opRat qa qb) =
        BigRat.ofInt (opInt (BigRat.ofRat qa).num (BigRat.ofRat qb).num)) :
    ∀ xs m Q X, CaDeps.brBinOomSpec (fun _ _ => True) opRat xs m Q X →
      wp Γ Q X (cbcBrAddSubBody opName xs) m := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, _, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2, hmSplit⟩ :=
    cbc_brBin_pre_load hm
  have hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' m' hwf' hExt' hm' => (hQ 0#64 st' m' (Or.inl rfl) ⟨hwf', hExt'⟩).2 rfl hm'
  dsimp only [cbcBrAddSubBody]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_⟩
  · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
    let R0 := BigRat.Slot out ⋆ R
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, (rqb.den : Int), R0, hwf, hdan, hdbd,
      by dsimp only [R0]; framecalc using hmSplit, ?_⟩
    dsimp only; intro n1 st1 m1 hwf1 hExt1 hn1Res hm1
    fbranch hn1Oom hn1Ok
    · exact hFail st1 m1 hwf1 hExt1 (by dsimp only [R0] at hm1; framecalc using hm1)
    have hdn1 := hn1Res.resolve_left hn1Ok
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, rqb.num, (rqa.den : Int), R0, hwf1,
      BigInt.Denotes.mono hExt1 hdbn, BigInt.Denotes.mono hExt1 hdad, hm1, ?_⟩
    dsimp only; intro n2 st2 m2 hwf2 hExt12 hn2Res hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    fbranch hn2Oom hn2Ok
    · exact hFail st2 m2 hwf2 hExt02 (by dsimp only [R0] at hm2; framecalc using hm2)
    have hdn2 := hn2Res.resolve_left hn2Ok
    refine wp_call_spec hOpOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, rqa.num * (rqb.den : Int), rqb.num * (rqa.den : Int), R0, hwf2,
      BigInt.Denotes.mono hExt12 hdn1, hdn2, hm2, ?_⟩
    intro rn st3 m3 hwf3 hExt23 hrnRes hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    fbranch hrnOom hrnOk
    · exact hFail st3 m3 hwf3 hExt03 (by dsimp only [R0] at hm3; framecalc using hm3)
    have hdrn := hrnRes.resolve_left hrnOk
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, (rqa.den : Int), (rqb.den : Int), R0, hwf3,
      BigInt.Denotes.mono hExt03 hdad, BigInt.Denotes.mono hExt03 hdbd, hm3, ?_⟩
    dsimp only; intro rd st4 m4 hwf4 hExt34 hrdRes hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    fbranch hrdOom hrdOk
    · exact hFail st4 m4 hwf4 hExt04 (by dsimp only [R0] at hm4; framecalc using hm4)
    have hdrd := hrdRes.resolve_left hrdOk
    refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, opInt (rqa.num * (rqb.den : Int)) (rqb.num * (rqa.den : Int)),
      (rqa.den : Int) * (rqb.den : Int), R, hwf4,
      BigInt.Denotes.mono hExt34 hdrn, hdrd, by dsimp only [R0] at hm4; framecalc using hm4, ?_⟩
    dsimp only; intro rc st5 m5 hrc hwf5 hExt45
    have hExt05 := PoolState.Extends.trans hExt04 hExt45
    constructor
    · intro hrc1 hdenNe hm5; subst hrc1
      rw [hNormEq qa qb hdenNe] at hm5
      wp_unfold
      exact (hQ 1#64 st5 m5 (Or.inr rfl) ⟨hwf5, hExt05⟩).1 rfl hm5
    · intro hrc0 hm5; subst hrc0
      wp_unfold
      exact hFail st5 m5 hwf5 hExt05 hm5
  · intro J hJ; wp_unfold
    refine ⟨fun had1 => ⟨fun hbd1 => ?_, fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    have hqa1 : rqa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp had1)
    have hqb1 : rqb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hbd1)
    refine wp_call_spec hOpOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, rqb.num, BigRat.Slot out ⋆ R, hwf, hdan, hdbn,
      by framecalc using hmSplit, ?_⟩
    intro res st1 m1 hwf1 hExt1 hres hm1
    fbranch hresOom hresOk
    · exact hFail st1 m1 hwf1 hExt1 (by framecalc using hm1)
    have hdres := hres.resolve_left hresOk
    obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := res) (hd := 3#64)
      (by framecalc using hm1 : (BigRat.Slot out ⋆ (BiPool.At pool st1 ⋆ R)) m1)
    wp_unfold; refine ⟨hok1, hok2, ?_⟩
    have hdnEq : BigInt.Denotes st1 res (BigRat.ofRat (opRat qa qb)).num := by
      rw [hDen1 hqa1 hqb1]; exact hdres
    have hddEq : BigInt.Denotes st1 3#64 ((BigRat.ofRat (opRat qa qb)).den : Int) := by
      rw [hDen1 hqa1 hqb1]; exact BigInt.Denotes.one st1
    have hbr := bigRat_atRat_pack (st := st1) (q := opRat qa qb) hdnEq hddEq hm2
    exact (hQ 1#64 st1 _ (Or.inr rfl) ⟨hwf1, hExt1⟩).1 rfl (by framecalc using hbr)

public section

theorem br_add_ca_wp (Γ : Env)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, CaDeps.brAddOomSpec xs m Q X → Func.wp Γ br_add.body xs m Q X :=
  fun xs m Q X h => by
    dsimp only [Func.wp, br_add, br_add_body]
    exact cbc_br_addsub_ca_wp Γ "bi_add" HAdd.hAdd HAdd.hAdd
      (fun _ _ _ _ h1 => hAddOom _ _ _ _ h1) hMulOom hNormOom
      (fun qa qb _ => by
        rw [bigRat_ofRat_add]; unfold BigRat.add; simp only [Int.natCast_mul])
      (fun h1 h2 => by
        rw [bigRat_ofRat_add]; exact BigRat.add_of_den_one h1 h2) xs m Q X h

theorem br_sub_ca_wp (Γ : Env)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, CaDeps.brSubOomSpec xs m Q X → Func.wp Γ br_sub.body xs m Q X :=
  fun xs m Q X h => by
    dsimp only [Func.wp, br_sub, br_sub_body]
    exact cbc_br_addsub_ca_wp Γ "bi_sub" HSub.hSub HSub.hSub
      (fun _ _ _ _ h1 => hSubOom _ _ _ _ h1) hMulOom hNormOom
      (fun qa qb _ => by
        rw [bigRat_ofRat_sub]; unfold BigRat.sub; simp only [Int.natCast_mul])
      (fun h1 h2 => by
        rw [bigRat_ofRat_sub]; exact BigRat.sub_of_den_one h1 h2) xs m Q X h

theorem br_mul_ca_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, CaDeps.brMulOomSpec xs m Q X → Func.wp Γ br_mul.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, _, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2, hmSplit⟩ :=
    cbc_brBin_pre_load hm
  have hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' m' hwf' hExt' hm' => (hQ 0#64 st' m' (Or.inl rfl) ⟨hwf', hExt'⟩).2 rfl hm'
  dsimp only [Func.wp, br_mul, br_mul_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, ?_⟩
  refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ (rqa.num = 0 ∨ rqb.num = 0)) ?_ ?_
  · rintro _ _ m0 ⟨rfl, hzero⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hm1⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
      (by framecalc using hmSplit : (BigRat.Slot out ⋆ (BiPool.At pool st ⋆ R)) m0)
    refine ⟨hok1, hok2, ?_⟩
    have hmul0 : BigRat.ofRat (qa * qb) = BigRat.zero := by
      rw [bigRat_ofRat_mul]
      rcases hzero with h0 | h0
      · exact BigRat.mul_zero_left h0
      · exact BigRat.mul_zero_right h0
    have hbr := bigRat_atRat_pack (st := st) (q := qa * qb)
      (by rw [hmul0]; exact BigInt.Denotes.zero st)
      (by rw [hmul0]; exact BigInt.Denotes.one st) hm1
    exact (hQ 1#64 st _ (Or.inr rfl) ⟨hwf, PoolState.Extends.refl st⟩).1 rfl
      (by framecalc using hbr)
  · intro J0 hJ0; wp_unfold
    refine ⟨fun han0 => hJ0 () m ⟨rfl, Or.inl ((BigInt.Denotes.eq_one_iff hdan).mp han0)⟩,
      fun _ => ⟨fun hbn0 => hJ0 () m ⟨rfl, Or.inr ((BigInt.Denotes.eq_one_iff hdbn).mp hbn0)⟩,
        fun _ => ?_⟩⟩
    refine wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_
    · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
      let R0 := BigRat.Slot out ⋆ R
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, rqa.num, rqb.num, R0, hwf, hdan, hdbn,
        by dsimp only [R0]; framecalc using hmSplit, ?_⟩
      dsimp only; intro rn st1 m1 hwf1 hExt1 hrnRes hm1
      fbranch hrnOom hrnOk
      · exact hFail st1 m1 hwf1 hExt1 (by dsimp only [R0] at hm1; framecalc using hm1)
      have hdrn := hrnRes.resolve_left hrnOk
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, (rqa.den : Int), (rqb.den : Int), R0, hwf1,
        BigInt.Denotes.mono hExt1 hdad, BigInt.Denotes.mono hExt1 hdbd, hm1, ?_⟩
      dsimp only; intro rd st2 m2 hwf2 hExt12 hrdRes hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      fbranch hrdOom hrdOk
      · exact hFail st2 m2 hwf2 hExt02 (by dsimp only [R0] at hm2; framecalc using hm2)
      have hdrd := hrdRes.resolve_left hrdOk
      refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, rqa.num * rqb.num, (rqa.den : Int) * (rqb.den : Int), R, hwf2,
        BigInt.Denotes.mono hExt12 hdrn, hdrd, by dsimp only [R0] at hm2; framecalc using hm2, ?_⟩
      dsimp only; intro rc st3 m3 hrc hwf3 hExt23
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      constructor
      · intro hrc1 hdenNe hm3; subst hrc1
        have hmk : BigRat.mkNorm (rqa.num * rqb.num) ((rqa.den : Int) * (rqb.den : Int)) hdenNe =
            BigRat.ofRat (qa * qb) := by
          rw [bigRat_ofRat_mul]; unfold BigRat.mul
          dsimp only [rqa, rqb]; simp only [Int.natCast_mul]
        rw [hmk] at hm3
        wp_unfold
        exact (hQ 1#64 st3 m3 (Or.inr rfl) ⟨hwf3, hExt03⟩).1 rfl hm3
      · intro hrc0 hm3; subst hrc0
        wp_unfold
        exact hFail st3 m3 hwf3 hExt03 hm3
    · intro J1 hJ1; wp_unfold
      refine ⟨fun had1 => ⟨fun hbd1 => ?_, fun _ => hJ1 () m rfl⟩, fun _ => hJ1 () m rfl⟩
      have hqa1 : rqa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp had1)
      have hqb1 : rqb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hbd1)
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, rqa.num, rqb.num, BigRat.Slot out ⋆ R, hwf, hdan, hdbn,
        by framecalc using hmSplit, ?_⟩
      dsimp only; intro res st1 m1 hwf1 hExt1 hres hm1
      fbranch hresOom hresOk
      · exact hFail st1 m1 hwf1 hExt1 (by framecalc using hm1)
      have hdres := hres.resolve_left hresOk
      obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := res) (hd := 3#64)
        (by framecalc using hm1 : (BigRat.Slot out ⋆ (BiPool.At pool st1 ⋆ R)) m1)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      have hmul1 : BigRat.ofRat (qa * qb) = BigRat.ofInt (rqa.num * rqb.num) := by
        rw [bigRat_ofRat_mul]; exact BigRat.mul_of_den_one hqa1 hqb1
      have hbr := bigRat_atRat_pack (st := st1) (q := qa * qb)
        (by rw [hmul1]; exact hdres) (by rw [hmul1]; exact BigInt.Denotes.one st1) hm2
      exact (hQ 1#64 st1 _ (Or.inr rfl) ⟨hwf1, hExt1⟩).1 rfl (by framecalc using hbr)

theorem br_div_ca_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, CaDeps.brDivOomSpec xs m Q X → Func.wp Γ br_div.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, _hqbNe, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2, hmSplit⟩ :=
    cbc_brBin_pre_load hm
  have hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' m' hwf' hExt' hm' => (hQ 0#64 st' m' (Or.inl rfl) ⟨hwf', hExt'⟩).2 rfl hm'
  dsimp only [Func.wp, br_div, br_div_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, ?_⟩
  fbranch hbn0 hbnNe0
  · exact hFail st m hwf (PoolState.Extends.refl st) hmSplit
  have hqbNumNe0 : rqb.num ≠ 0 := fun h => hbnNe0 ((BigInt.Denotes.eq_one_iff hdbn).mpr h)
  fbranch han0 hanNe0
  · have hqa0 : qa = 0 := (bigRat_ofRat_num_eq_zero_iff qa).mp
      ((BigInt.Denotes.eq_one_iff hdan).mp han0)
    obtain ⟨hok1, hok2, hm1⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
      (by framecalc using hmSplit : (BigRat.Slot out ⋆ (BiPool.At pool st ⋆ R)) m)
    refine ⟨hok1, hok2, ?_⟩
    have hdiv0 : BigRat.ofRat (qa / qb) = BigRat.zero := by
      have hz : qa / qb = 0 := by rw [hqa0, Rat.div_def, Rat.zero_mul]
      rw [hz]; rfl
    have hbr := bigRat_atRat_pack (st := st) (q := qa / qb)
      (by rw [hdiv0]; exact BigInt.Denotes.zero st)
      (by rw [hdiv0]; exact BigInt.Denotes.one st) hm1
    exact (hQ 1#64 st _ (Or.inr rfl) ⟨hwf, PoolState.Extends.refl st⟩).1 rfl
      (by framecalc using hbr)
  · let R0 := BigRat.Slot out ⋆ R
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, (rqb.den : Int), R0, hwf, hdan, hdbd,
      by dsimp only [R0]; framecalc using hmSplit, ?_⟩
    dsimp only; intro rn st1 m1 hwf1 hExt1 hrnRes hm1
    fbranch hrnOom hrnOk
    · exact hFail st1 m1 hwf1 hExt1 (by dsimp only [R0] at hm1; framecalc using hm1)
    have hdrn := hrnRes.resolve_left hrnOk
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, (rqa.den : Int), rqb.num, R0, hwf1,
      BigInt.Denotes.mono hExt1 hdad, BigInt.Denotes.mono hExt1 hdbn, hm1, ?_⟩
    dsimp only; intro rd st2 m2 hwf2 hExt12 hrdRes hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    fbranch hrdOom hrdOk
    · exact hFail st2 m2 hwf2 hExt02 (by dsimp only [R0] at hm2; framecalc using hm2)
    have hdrd := hrdRes.resolve_left hrdOk
    refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, rqa.num * (rqb.den : Int), (rqa.den : Int) * rqb.num, R, hwf2,
      BigInt.Denotes.mono hExt12 hdrn, hdrd, by dsimp only [R0] at hm2; framecalc using hm2, ?_⟩
    dsimp only; intro rc st3 m3 hrc hwf3 hExt23
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    constructor
    · intro hrc1 hdenNe hm3; subst hrc1
      have hmk : BigRat.mkNorm (rqa.num * (rqb.den : Int)) ((rqa.den : Int) * rqb.num) hdenNe =
          BigRat.ofRat (qa / qb) := by
        rw [bigRat_ofRat_div qa qb hqbNumNe0]; rfl
      rw [hmk] at hm3
      wp_unfold
      exact (hQ 1#64 st3 m3 (Or.inr rfl) ⟨hwf3, hExt03⟩).1 rfl hm3
    · intro hrc0 hm3; subst hrc0
      wp_unfold
      exact hFail st3 m3 hwf3 hExt03 hm3

/-- Sound pool-stepping, OOM-tolerant `Reads`-mode contract for `br_cmp(pool, a, b) -> {-2,-1,0,1}`
(returns `-2` on `bi_mul` OOM when denominators differ; otherwise exact comparison). -/
@[expose] def brCmpOomReadsSpec : Spec [i64, i64, i64] [i64] := fun (pool, a, b, ()) m Q _ =>
  ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
    st.Wf ∧
    (BiPool.At pool st ⋆ (fun mR => BigRatReads st mR a qa ∧ BigRatReads st mR b qb ∧ R mR)) m ∧
    ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      CaPoolStep st st' →
      (rc = BitVec.ofInt 64 (-2) ∨
        ((rc = 0#64 ↔ qa = qb) ∧ (BitVec.slt rc 0#64 = true ↔ qa < qb))) →
      (BiPool.At pool st' ⋆ R) m' → Q (rc, ()) m'

theorem br_cmp_oom_reads_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec) :
    ∀ xs m Q X, brCmpOomReadsSpec xs m Q X → Func.wp Γ br_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨_, mR, hu, _, _, hRa, hRb, _⟩ := sep_iff.mp hm
  have hsubR : memSub mR m := by rw [← hu]; exact memSub_union_right
  obtain ⟨an, ad, hdan, hdad, la1, la2⟩ := cbc_bigRatReads_load (BigRatReads.mono_mem hsubR hRa)
  obtain ⟨bn, bd, hdbn, hdbd, lb1, lb2⟩ := cbc_bigRatReads_load (BigRatReads.mono_mem hsubR hRb)
  have hmDrop : (BiPool.At pool st ⋆ R) m := sep_mono_r (fun _ h => h.2.2) hm
  have hCmpOk : ∀ (x y : Int),
      (cmpInt64 x y = 0#64 ↔ x = y) ∧ (BitVec.slt (cmpInt64 x y) 0#64 = true ↔ x < y) := by
    intro x y
    unfold cmpInt64
    split
    · rename_i h1
      exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
        ⟨fun _ => h1, fun _ => by decide⟩⟩
    · rename_i h1
      split
      · rename_i h2
        exact ⟨⟨fun h => absurd h (by decide), fun h => by omega⟩,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · rename_i h2
        exact ⟨⟨fun _ => by omega, fun _ => rfl⟩,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
  have hCrossEq : (rqa.num * (rqb.den : Int) = rqb.num * (rqa.den : Int)) ↔ qa = qb := by
    constructor
    · intro h
      have hbr : rqa = rqb := BigRat.eq_of_cross_eq h
      have htr := congrArg BigRat.toRat hbr
      simpa [rqa, rqb, BigRat.toRat_ofRat] using htr
    · intro h; subst h; rfl
  have hCrossLt : (rqa.num * (rqb.den : Int) < rqb.num * (rqa.den : Int)) ↔ qa < qb := by
    have h := BigRat.toRat_lt_iff rqa rqb
    change rqa.num * (rqb.den : Int) < rqb.num * (rqa.den : Int) ↔ rqa.toRat < rqb.toRat at h
    simpa [rqa, rqb, BigRat.toRat_ofRat] using h
  dsimp only [Func.wp, br_cmp, br_cmp_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, fun hdeq => ?_, fun _ => ?_⟩
  · have hdenEq : rqa.den = rqb.den := by
      rw [hdeq] at hdad
      exact Int.ofNat.inj (BigInt.Denotes.eq_unique hdad hdbd)
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, rqb.num, R, hwf, hdan, hdbn, hmDrop, ?_⟩
    have hdenPos : (0 : Int) < (rqb.den : Int) := Int.natCast_pos.mpr rqb.den_pos
    have hnumEq : rqa.num = rqb.num ↔ qa = qb := by
      rw [← hCrossEq, hdenEq]
      exact ⟨fun h => by rw [h], fun h => Int.eq_of_mul_eq_mul_right (by omega) h⟩
    have hnumLt : rqa.num < rqb.num ↔ qa < qb := by
      rw [← hCrossLt, hdenEq]
      exact (Int.mul_lt_mul_right hdenPos).symm
    obtain ⟨h0, hl⟩ := hCmpOk rqa.num rqb.num
    exact hQ (cmpInt64 rqa.num rqb.num) st m ⟨hwf, PoolState.Extends.refl st⟩
      (Or.inr ⟨h0.trans hnumEq, hl.trans hnumLt⟩) hmDrop
  · refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, (rqb.den : Int), R, hwf, hdan, hdbd, hmDrop, ?_⟩
    dsimp only; intro lhs st1 m1 hwf1 hExt1 hlhsRes hm1
    fbranch hlhs0 hlhsOk
    · exact hQ _ st1 m1 ⟨hwf1, hExt1⟩ (Or.inl rfl) hm1
    have hdlhs := hlhsRes.resolve_left hlhsOk
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, rqb.num, (rqa.den : Int), R, hwf1,
      BigInt.Denotes.mono hExt1 hdbn, BigInt.Denotes.mono hExt1 hdad, hm1, ?_⟩
    dsimp only; intro rhs st2 m2 hwf2 hExt12 hrhsRes hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    fbranch hrhs0 hrhsOk
    · exact hQ _ st2 m2 ⟨hwf2, hExt02⟩ (Or.inl rfl) hm2
    have hdrhs := hrhsRes.resolve_left hrhsOk
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, rqa.num * (rqb.den : Int), rqb.num * (rqa.den : Int), R, hwf2,
      BigInt.Denotes.mono hExt12 hdlhs, hdrhs, hm2, ?_⟩
    obtain ⟨h0, hl⟩ := hCmpOk (rqa.num * (rqb.den : Int)) (rqb.num * (rqa.den : Int))
    exact hQ _ st2 m2 ⟨hwf2, hExt02⟩ (Or.inr ⟨h0.trans hCrossEq, hl.trans hCrossLt⟩) hm2

#assert_std3 br_add_ca_wp
#assert_std3 br_sub_ca_wp
#assert_std3 br_mul_ca_wp
#assert_std3 br_div_ca_wp
#assert_std3 br_cmp_oom_reads_wp

end

/-! ## 3. `Reads`-Mode `fmpz_poly` WP Proofs (`set`, `equal`, `derivative`) -/

private theorem cbc_mem_of_loadVal_i64 {m : Mem 64} {a v : BitVec 64}
    (h : loadVal m i64 a = some v) : a ∈ m := by
  rw [loadVal, Option.bind_eq_some_iff] at h
  obtain ⟨_, hi, _⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hi
  obtain ⟨bs, hbs, _⟩ := hi
  have := Mem.mem_of_loadBytes hbs (i := 0) (by decide)
  simpa using this

private theorem cbc_fmpzPolyReads_mono_mem {st : PoolState} {m1 m2 : Mem 64} {p : BitVec 64}
    {P : FmpzPoly} (hsub : memSub m1 m2) (hr : FmpzPolyReads st m1 p P) :
    FmpzPolyReads st m2 p P := by
  obtain ⟨cPtr, hs, alloc, hnorm, hlen, hle, hlt, hden, hldC, hldL, hldA, hall⟩ := hr
  exact ⟨cPtr, hs, alloc, hnorm, hlen, hle, hlt, hden,
    loadVal_of_memSub hsub hldC, loadVal_of_memSub hsub hldL, loadVal_of_memSub hsub hldA,
    fun i hi => loadVal_of_memSub hsub (hall i hi)⟩

private theorem cbc_fmpzPolyEmptySlot_to_buf {p : BitVec 64} {m : Mem 64}
    (h : FmpzPolyEmptySlot p m) : FmpzPolyBufAt p 0 [] m := by
  obtain ⟨cPtr, hc⟩ := h
  refine ⟨cPtr, Nat.le_refl 0, by decide, ?_⟩
  have hnil : array64 cPtr [] = emp := by funext m'; simp only [array64]
  rw [hnil]; framecalc using hc

private theorem cbc_fmpzPolyEmptySlot_ne_reads {st : PoolState} {res a : BitVec 64} {A : FmpzPoly}
    {P Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzPolyEmptySlot res ⋆ (fun mR => FmpzPolyReads st mR a A ∧ Q mR) ⋆ P) m) :
    res ≠ a := by
  intro heq; subst heq
  have hm' : (FmpzPolyEmptySlot res ⋆ ((fun mR => FmpzPolyReads st mR res A ∧ Q mR) ⋆ P)) m := by
    framecalc using hm
  obtain ⟨m1, m2, _, hd12, ⟨cR, hm1⟩, hm2⟩ := sep_iff.mp hm'
  obtain ⟨mR, _, huR, hdR, ⟨hRd, _⟩, _⟩ := sep_iff.mp hm2
  have h1 : res ∈ m1 := cbc_mem_of_loadVal_i64 (loadVal_cell64 (by framecalc using hm1))
  obtain ⟨cA, _, _, _, _, _, _, _, hldA, _, _, _⟩ := hRd
  have h2 : res ∈ m2 :=
    cbc_mem_of_loadVal_i64 (loadVal_of_memSub (by rw [← huR]; exact memSub_union_left hdR) hldA)
  exact eq_empty_iff_forall_not_mem.mp hd12 res (by rw [inter_eq, mem_inter_iff]; exact ⟨h1, h2⟩)

private theorem cbc_list_cons_getElem_pred {α : Type _} {x : α} {xs p : List α} (hp : p = x :: xs)
    {n : Nat} (h1 : 0 < n) (h2 : n < p.length) :
    xs[n - 1]'(by subst hp; simp at h2; omega) = p[n]'h2 := by
  subst hp; cases n with
  | zero => omega
  | succ k => rfl

public section

theorem fmpz_poly_set_ca_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec) :
    ∀ xs m Q X, CaDeps.fmpzPolySetFromReadsSpec xs m Q X →
      Func.wp Γ fmpz_poly_set.body xs m Q X := by
  rintro ⟨arena, res, a, ⟨⟩⟩ m Q X ⟨st, ar, A, R, hwf, harWf, hm, hQ⟩
  have hne : res ≠ a :=
    cbc_fmpzPolyEmptySlot_ne_reads
      (by framecalc using hm :
        (FmpzPolyEmptySlot res ⋆ (fun mR => FmpzPolyReads st mR a A ∧ R mR) ⋆
          FlintArenaAt arena ar) m)
  obtain ⟨FR, hFR, hmFR⟩ : ∃ FR : Mem 64 → Prop,
      (∀ mR, FR mR ↔ FmpzPolyReads st mR a A ∧ R mR) ∧
      (FlintArenaAt arena ar ⋆ FmpzPolyEmptySlot res ⋆ FR) m := ⟨_, fun _ => Iff.rfl, hm⟩
  obtain ⟨mR0, hsub0, hmR0⟩ := memSub_of_sep_right
    (by framecalc using hmFR : ((FlintArenaAt arena ar ⋆ FmpzPolyEmptySlot res) ⋆ FR) m)
  have hRdA0 := cbc_fmpzPolyReads_mono_mem hsub0 ((hFR mR0).mp hmR0).1
  rcases hRdA0 with ⟨_, _, _, hnormA, _, hAle0, hltA0, _, _, hldLA, _, _⟩
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmBuf0 : (FmpzPolyBufAt res 0 [] ⋆ (FlintArenaAt arena ar ⋆ FR)) m :=
    sep_mono (fun _ => cbc_fmpzPolyEmptySlot_to_buf)
      (by framecalc using hmFR : (FmpzPolyEmptySlot res ⋆ (FlintArenaAt arena ar ⋆ FR)) m)
  obtain ⟨dRes, hmDom0⟩ := withDom_intro hmBuf0
  dsimp only [Func.wp, fmpz_poly_set, fmpz_poly_set_body]
  fbranch heq hne'
  · exact absurd heq hne
  · refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
    fbranch hlen0 hlenNz
    · have hA0 : A = [] := by
        have := congrArg BitVec.toNat hlen0; rw [hANat] at this
        exact List.eq_nil_of_length_eq_zero this
      have hmSlot0 : (WithDom (FmpzPolySlotCap res 0) dRes ⋆ (FlintArenaAt arena ar ⋆ FR)) m :=
        withDom_mono_pred (fun _ h => ⟨0, [], rfl, h⟩) hmDom0
      obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st) hmSlot0
      refine ⟨hst, ?_⟩
      have hm1' := sep_mono (P' := FmpzPolyAt st res []) (fun _ h => fmpzPolyAtCap_to_at h)
        (withDom_elim hm1)
      have hm1R := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
        (by framecalc using hm1' :
          (FR ⋆ (FlintArenaAt arena ar ⋆ FmpzPolyAt st res [])) (storeMem m i64 (res + 8#64) 0#64))
      rw [← hA0] at hm1R
      wp_unfold
      exact (hQ 1#64 ar _ (Or.inr rfl) harWf (ArenaState.Extends.refl ar)).1 rfl
        (by framecalc using hm1R)
    · refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, 0, [], dRes, FR, harWf, by framecalc using hmDom0, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExt1 _ _
      constructor
      · intro hrc1 _ hgeA _ hm1; subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · rw [hANat] at hgeA
          obtain ⟨cR1, _, hlt1, _, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm1 :
              (WithDom (FmpzPolyBufAt res 0 ws1) dNew ⋆ (FlintArenaAt arena ar1 ⋆ FR)) m1)
          fwhile_vars (μ := fun i => A.length - i.toNat)
            (inv := fun i ml =>
              ∃ wsL : List (BitVec 64),
                i.toNat ≤ A.length ∧ wsL.length = ws1.length ∧
                BigIntListDenotes st (wsL.take i.toNat) (A.take i.toNat) ∧
                (FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆
                 cell64 (res + 8#64) 0#64 ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ FR) ml)
          · rintro ⟨wsL, hile, hwsLLen, hdenL, hml⟩
            fbranch hilt hige
            · rw [hANat] at hilt
              obtain ⟨mRl, hsubL, hmRl⟩ := memSub_of_sep_right
                (by framecalc using hml :
                  ((FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆ cell64 (res + 8#64) 0#64 ⋆
                    cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL) ⋆ FR) ml)
              obtain ⟨cA', hsA', _, _, hlenA', _, _, hdenA', hldCA, _, _, hallA⟩ :=
                cbc_fmpzPolyReads_mono_mem hsubL ((hFR mRl).mp hmRl).1
              have hldAi : loadVal ml i64 (cA' + i * 8#64) = some (hsA'[i.toNat]'(by omega)) := by
                rw [Ext.bv64_ptr_add_mul8]; exact hallA i.toNat (by omega)
              have hldCR : loadVal ml i64 res = some cR1 := loadVal_cell64 (by framecalc using hml)
              obtain ⟨hstOk, hml1⟩ := array64_store_idx (i := i) (v := hsA'[i.toNat]'(by omega))
                (by omega) (by framecalc using hml : (array64 cR1 wsL ⋆ _) ml)
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              refine ⟨cR1, hldCR, cA', hldCA, hsA'[i.toNat]'(by omega), hldAi, hstOk, ?_⟩
              dsimp only [Arg.val, lift2]
              refine hBack (i + 1#64) _ (by omega) ⟨wsL.set i.toNat (hsA'[i.toNat]'(by omega)),
                by omega, by simp [hwsLLen], ?_, by framecalc using hml1⟩
              rw [hi1, list_take_set_prefix (by omega), List.take_succ_eq_append_getElem hilt]
              exact BigIntListDenotes.append hdenL
                ⟨BigIntListDenotes.getElem hdenA' i.toNat (by omega) hilt, trivial⟩
            · rw [hANat] at hige
              have hiEq : i.toNat = A.length := by omega
              rw [hiEq, List.take_of_length_le (Nat.le_refl _)] at hdenL
              obtain ⟨hstOk, hml1⟩ := store_cell64 (BitVec.ofNat 64 A.length)
                (by framecalc using hml : (cell64 (res + 8#64) 0#64 ⋆ _) ml)
              have hsplit : wsL = wsL.take A.length ++ wsL.drop A.length :=
                (List.take_append_drop A.length wsL).symm
              have hpack : (FmpzPolyAt st res A ⋆ (FlintArenaAt arena ar1 ⋆ FR))
                  (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length)) :=
                fmpzPolyAt_pack (cPtr := cR1) (hs := wsL.take A.length)
                  (tail := wsL.drop A.length) hnormA (by simp [hwsLLen]; omega)
                  (by simp [hwsLLen]; omega) hdenL
                  (by rw [← hsplit, show (wsL.take A.length).length + (wsL.drop A.length).length =
                        ws1.length by simp [hwsLLen]; omega]; framecalc using hml1)
              have hpackR := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
                (by framecalc using hpack :
                  (FR ⋆ (FlintArenaAt arena ar1 ⋆ FmpzPolyAt st res A))
                    (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 A.length)))
              refine ⟨hstOk, ?_⟩
              wp_unfold
              exact (hQ 1#64 ar1 _ (Or.inr rfl) har1 hExt1).1 rfl (by framecalc using hpackR)
          · wp_unfold
            exact hJ 0#64 m1 ⟨ws1, Nat.zero_le _, rfl, by simp [BigIntListDenotes],
              by framecalc using hflat1⟩
      · intro hrc0 _ _ hm1; subst hrc0
        fbranch hrc0' hrcNz
        · have hsp := sep_mono (P' := FmpzPolySlot res)
            (fun _ h => ⟨0, fmpzPolyBufAt_to_slotCap h⟩)
            (withDom_elim (by framecalc using hm1 :
              (WithDom (FmpzPolyBufAt res 0 []) dRes ⋆ (FlintArenaAt arena ar ⋆ FR)) m1))
          have hspR := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
            (by framecalc using hsp : (FR ⋆ (FlintArenaAt arena ar ⋆ FmpzPolySlot res)) m1)
          exact (hQ 0#64 ar m1 (Or.inl rfl) harWf (ArenaState.Extends.refl ar)).2 rfl
            (by framecalc using hspR)
        · exact absurd rfl hrcNz

theorem fmpz_poly_equal_ca_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, CaDeps.fmpzPolyEqualReadsSpec xs m Q X →
      Func.wp Γ fmpz_poly_equal.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwf, hm, hQ⟩
  obtain ⟨_, mR, hu, _, _, hRa, hRb, _⟩ := sep_iff.mp hm
  have hsubR : memSub mR m := by rw [← hu]; exact memSub_union_right
  obtain ⟨cA, hA, alA, _, hlA, hAleA, hltA, hdA, hldCA, hldLA, _, hallA⟩ :=
    cbc_fmpzPolyReads_mono_mem hsubR hRa
  obtain ⟨cB, hB, alB, _, hlB, hBleB, hltB, hdB, hldCB, hldLB, _, hallB⟩ :=
    cbc_fmpzPolyReads_mono_mem hsubR hRb
  have hANat : (BitVec.ofNat 64 A.length).toNat = A.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hBNat : (BitVec.ofNat 64 B.length).toNat = B.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_equal, fmpz_poly_equal_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, BitVec.ofNat 64 B.length, hldLB, ?_⟩
  fbranch hneLen heqLen
  · have hABne : A ≠ B := fun h => hneLen (by rw [h])
    simpa [hABne] using hQ
  · have hlenEq : A.length = B.length := by
      have := congrArg BitVec.toNat heqLen; rwa [hANat, hBNat] at this
    fwhile_vars (μ := fun i => A.length - i.toNat)
      (inv := fun i ml => m = ml ∧ i.toNat ≤ A.length ∧
        ∀ k, k < i.toNat → ∀ (h1 : k < A.length) (h2 : k < B.length), A[k]'h1 = B[k]'h2)
    · rintro ⟨rfl, hile, hprev⟩
      wp_unfold; refine ⟨BitVec.ofNat 64 A.length, hldLA, ?_⟩
      fbranch hilt hige
      · rw [hANat] at hilt
        have hldAi : loadVal m i64 (cA + i * 8#64) = some (hA[i.toNat]'(by omega)) := by
          rw [Ext.bv64_ptr_add_mul8]; exact hallA i.toNat (by omega)
        have hldBi : loadVal m i64 (cB + i * 8#64) = some (hB[i.toNat]'(by omega)) := by
          rw [Ext.bv64_ptr_add_mul8]; exact hallB i.toNat (by omega)
        refine ⟨cA, hldCA, hA[i.toNat]'(by omega), hldAi,
          cB, hldCB, hB[i.toNat]'(by omega), hldBi, ?_⟩
        refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
        refine ⟨st, A[i.toNat]'hilt, B[i.toNat]'(by omega),
          (fun mR => FmpzPolyReads st mR a A ∧ FmpzPolyReads st mR b B ∧ R mR), hwf,
          BigIntListDenotes.getElem hdA i.toNat (by omega) hilt,
          BigIntListDenotes.getElem hdB i.toNat (by omega) (by omega), hm, ?_⟩
        fbranch hcmpNe hcmp0
        · have hne : A[i.toNat]'hilt ≠ B[i.toNat]'(by omega) := fun h =>
            hcmpNe ((cmpInt64_eq_zero_iff_kit _ _).mpr h)
          have hABne : A ≠ B := fun h => hne (by subst h; rfl)
          simpa [hABne] using hQ
        · have heqi : A[i.toNat]'hilt = B[i.toNat]'(by omega) :=
            (cmpInt64_eq_zero_iff_kit _ _).mp hcmp0
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          refine hBack (i + 1#64) m (by omega) ⟨rfl, by omega, fun k hk h1 h2 => ?_⟩
          by_cases hki : k = i.toNat
          · subst hki; exact heqi
          · exact hprev k (by omega) h1 h2
      · rw [hANat] at hige
        have hABeq : A = B := List.ext_getElem hlenEq fun k h1 h2 => hprev k (by omega) h1 h2
        simpa [hABeq] using hQ
    · wp_unfold; exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem fmpz_poly_derivative_ca_wp (Γ : Env)
    (hFit : Γ.Has "fmpz_poly_fit_length" fmpzPolyFitLengthSpec)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNorm : Γ.Has "fmpz_poly_normalise" fmpzPolyNormaliseCapSpec) :
    ∀ xs m Q X, CaDeps.fmpzPolyDerivCtxSpec xs m Q X →
      Func.wp Γ fmpz_poly_derivative.body xs m Q X := by
  rintro ⟨ctx, res, p, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, P, dRes, R, hwf, harWf, hm, hQ⟩
  obtain ⟨FR, hFR, hmFR⟩ : ∃ FR : Mem 64 → Prop,
      (∀ mR, FR mR ↔ FmpzPolyReads st mR p P ∧ R mR) ∧
      (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolyEmptySlot res) dRes ⋆ FR) m :=
    ⟨_, fun _ => Iff.rfl, hm⟩
  obtain ⟨mR0, hsub0, hmR0⟩ := memSub_of_sep_right
    (by framecalc using hmFR :
      ((FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolyEmptySlot res) dRes) ⋆ FR) m)
  obtain ⟨_, _, _, _, _, hPle, hltP, _, _, hldLP, _, _⟩ :=
    cbc_fmpzPolyReads_mono_mem hsub0 ((hFR mR0).mp hmR0).1
  have hPNat : (BitVec.ofNat 64 P.length).toNat = P.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpz_poly_derivative, fmpz_poly_derivative_body]
  wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLP, ?_⟩
  fbranch hle1 hgt1
  · have hP1 : P.length ≤ 1 := by
      rw [hPNat, show (1 : BitVec 64).toNat = 1 from rfl] at hle1; exact hle1
    have hd0 : zPolyDeriv P = [] := by
      cases P with
      | nil => rfl
      | cons _ tl => cases tl with | nil => rfl | cons _ _ => simp at hP1
    have hmSlot : (WithDom (FmpzPolySlotCap res 0) dRes ⋆
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆ FR)) m :=
      withDom_mono_pred (fun _ h => ⟨0, [], rfl, cbc_fmpzPolyEmptySlot_to_buf h⟩)
        (by framecalc using hmFR : (WithDom (FmpzPolyEmptySlot res) dRes ⋆ _) m)
    obtain ⟨hst, hm1⟩ := store_zero_poly_withDom (st := st) hmSlot
    refine ⟨hst, ?_⟩
    have hm1At := withDom_mono_pred (P' := FmpzPolyAt st res [])
      (fun _ => fmpzPolyAtCap_to_at) hm1
    have hm1R := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
      (by framecalc using hm1At :
        (FR ⋆ (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolyAt st res []) dRes))
          (storeMem m i64 (res + 8#64) 0#64))
    rw [← hd0] at hm1R
    refine (hQ 1#64 st ar dRes _ (Or.inr rfl) ⟨hwf, PoolState.Extends.refl st, harWf,
      ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dRes)).1 rfl ?_
    change (FlintPolyCtxPtrs ctx pool arena st ar ⋆
      WithDom (FmpzPolyAt st res (zPolyDeriv P)) dRes ⋆ R)
      (storeMem m i64 (res + 8#64) 0#64)
    framecalc using hm1R
  · have hP2 : 2 ≤ P.length := by
      rw [hPNat, show (1 : BitVec 64).toNat = 1 from rfl] at hgt1; omega
    cases hPcons : P with
    | nil => simp [hPcons] at hP2
    | cons p0 pTail =>
      have hTailLen : pTail.length = P.length - 1 := by simp [hPcons]
      have houtNat : (BitVec.ofNat 64 P.length - 1#64).toNat = P.length - 1 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hPNat]; change 1 ≤ P.length; omega),
          hPNat]; rfl
      have hctx := flintPolyCtxPtrs_unpack
        (by framecalc using hmFR :
          (FlintPolyCtxPtrs ctx pool arena st ar ⋆ (WithDom (FmpzPolyEmptySlot res) dRes ⋆ FR)) m)
      have hbuf0 : (WithDom (FmpzPolyBufAt res 0 []) dRes ⋆
          (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
           FlintArenaAt arena ar ⋆ FR)) m :=
        withDom_mono_pred (fun _ => cbc_fmpzPolyEmptySlot_to_buf)
          (by framecalc using hctx : (WithDom (FmpzPolyEmptySlot res) dRes ⋆ _) m)
      have hldAr : loadVal m i64 (ctx + 8#64) = some arena :=
        loadVal_cell64 (by framecalc using hbuf0)
      refine ⟨BitVec.ofNat 64 P.length, hldLP, arena, hldAr, ?_⟩
      refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
      refine ⟨ar, 0, [], dRes,
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ FR, harWf,
        by framecalc using hbuf0, ?_⟩
      dsimp only; intro rc ar1 ws1 dNew m1 hrc har1 hExtAr hCons _
      constructor
      · intro hrc1 _ hgeOut _ hm1; subst hrc1
        fbranch hrc0 hrcNz
        · exact absurd hrc0 (by decide)
        · rw [show (1 : BitVec 64) = 1#64 from rfl, houtNat] at hgeOut
          obtain ⟨cR1, hn0le, hlt1, hdNew, hflat1⟩ := fmpzPolyBufAt_withDom_unpack
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res 0 ws1) dNew ⋆ _) m1)
          have hldPool : loadVal m1 i64 ctx = some pool :=
            loadVal_cell64 (by framecalc using hflat1)
          refine ⟨pool, hldPool, ?_⟩
          dsimp only
          let csDer := zPolyDerivAux 1 pTail
          have hcsLen : csDer.length = P.length - 1 := by
            rw [zPolyDerivAux_length, hTailLen]
          have hFailLoop : ∀ (stF : PoolState) (wsF : List (BitVec 64)) (mF : Mem 64),
              stF.Wf → st.Extends stF → wsF.length = ws1.length →
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
               FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆ cell64 (res + 8#64) 0#64 ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsF ⋆ FR) mF →
              Q (0#64, ()) mF := by
            intro stF wsF mF hwfF hExtF hwsFLen hmF
            have hsp := fmpzPolySlotCap_withDom_pack (p := res) (cPtr := cR1) (n := 0)
              (alloc := ws1.length) (ws := wsF) (D := dNew) hn0le hwsFLen hlt1 hdNew
              (by framecalc using hmF :
                (cell64 res cR1 ⋆ cell64 (res + 8#64) 0#64 ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsF ⋆ _) mF)
            have hsl := withDom_mono_pred (P' := FmpzPolySlot res) (fun _ h => ⟨ws1.length, h⟩) hsp
            have hctxF := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
              (arenaPtr := arena) (st := stF) (ar := ar1)
              (by framecalc using hsl : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                BiPool.At pool stF ⋆ FlintArenaAt arena ar1 ⋆ _) mF)
            have hR := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
              (by framecalc using hctxF :
                (FR ⋆ (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
                  WithDom (FmpzPolySlot res) dNew)) mF)
            refine (hQ 0#64 stF ar1 dNew mF (Or.inl rfl) ⟨hwfF, hExtF, har1, hExtAr⟩ hCons).2
              rfl ?_
            change (FlintPolyCtxPtrs ctx pool arena stF ar1 ⋆
              WithDom (FmpzPolySlot res) dNew ⋆ R) mF
            framecalc using hR
          refine wp_loop_vars1 (fun i => P.length - i.toNat)
            (fun i ml =>
              ∃ (stl : PoolState) (wsL : List (BitVec 64)) (hwsLLen : wsL.length = ws1.length),
                stl.Wf ∧ st.Extends stl ∧ 1 ≤ i.toNat ∧ i.toNat ≤ P.length ∧
                BigIntListDenotes stl (wsL.take (i.toNat - 1)) (csDer.take (i.toNat - 1)) ∧
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                 FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆ cell64 (res + 8#64) 0#64 ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL ⋆ FR) ml)
            ?_ ?_
          · rintro J i ml hBack ⟨stl, wsL, hwsLLen, hwfL, hExtL, hi1le, hile, hdenL, hml⟩
            dsimp only [Blocks.get_here]
            obtain ⟨mRl, hsubL, hmRl⟩ := memSub_of_sep_right
              (by framecalc using hml :
                ((cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                  FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆ cell64 (res + 8#64) 0#64 ⋆
                  cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsL) ⋆ FR) ml)
            obtain ⟨cP, hsP, _, _, hlenP, _, _, hdenP, hldCP, hldLenL, _, hallP⟩ :=
              cbc_fmpzPolyReads_mono_mem hsubL ((hFR mRl).mp hmRl).1
            wp_unfold; refine ⟨BitVec.ofNat 64 P.length, hldLenL, ?_⟩
            fbranch hilt hige
            · rw [hPNat] at hilt
              have hldPi : loadVal ml i64 (cP + i * 8#64) = some (hsP[i.toNat]'(by omega)) := by
                rw [Ext.bv64_ptr_add_mul8]; exact hallP i.toNat (by omega)
              have hdPi : BigInt.Denotes stl (hsP[i.toNat]'(by omega)) (P[i.toNat]'hilt) :=
                BigIntListDenotes.getElem (BigIntListDenotes.mono hExtL hdenP) i.toNat
                  (by omega) hilt
              have hiSub : (i - 1#64).toNat = i.toNat - 1 := by
                rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ i.toNat; omega)]; rfl
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have hderElem :
                  csDer[i.toNat - 1]'(by omega) = (i.toNat : Int) * P[i.toNat]'hilt := by
                dsimp only [csDer]
                rw [zPolyDerivAux_getElem 1 pTail (i.toNat - 1) (by omega)]
                have hidx : 1 + (i.toNat - 1) = i.toNat := by omega
                rw [hidx, cbc_list_cons_getElem_pred hPcons (by omega) hilt]
              refine ⟨cP, hldCP, hsP[i.toNat]'(by omega), hldPi, ?_⟩
              refine wp_join0 (fun mNext =>
                ∃ (stN : PoolState) (wsN : List (BitVec 64)) (hwsNLen : wsN.length = ws1.length),
                  stN.Wf ∧ st.Extends stN ∧
                  BigIntListDenotes stN (wsN.take i.toNat) (csDer.take i.toNat) ∧
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stN ⋆
                   FlintArenaAt arena ar1 ⋆ cell64 res cR1 ⋆ cell64 (res + 8#64) 0#64 ⋆
                   cell64 (res + 16#64) (BitVec.ofNat 64 ws1.length) ⋆ array64 cR1 wsN ⋆ FR) mNext)
                ?_ ?_
              · rintro J mNext ⟨stN, wsN, hwsNLen, hwfN, hExtN, hdenN, hmN⟩
                dsimp only [Blocks.get_here]; wp_unfold
                refine hBack (i + 1#64) mNext (by omega) ⟨stN, wsN, hwsNLen, hwfN, hExtN,
                  by omega, by omega, by rw [hi1]; simpa using hdenN, hmN⟩
              · intro J hJ; fbranch hci0 hciNz
                · have hcZero : P[i.toNat]'hilt = 0 := (BigInt.Denotes.eq_one_iff hdPi).mp hci0
                  have hldCR : loadVal ml i64 res = some cR1 :=
                    loadVal_cell64 (by framecalc using hml)
                  obtain ⟨hstOk, hm2⟩ := array64_store_idx (i := i - 1#64) (v := 1#64)
                    (by rw [hiSub]; omega) (by framecalc using hml : (array64 cR1 wsL ⋆ _) ml)
                  refine ⟨cR1, hldCR, hstOk, ?_⟩
                  dsimp only [Arg.val, lift2]
                  refine hJ _ ⟨stl, wsL.set (i.toNat - 1) 1#64, by simp [hwsLLen], hwfL, hExtL,
                    ?_, by rw [← hiSub]; framecalc using hm2⟩
                  rw [show (wsL.set (i.toNat - 1) 1#64).take i.toNat =
                        (wsL.set (i.toNat - 1) 1#64).take ((i.toNat - 1) + 1) by congr 1; omega,
                      show csDer.take i.toNat = csDer.take ((i.toNat - 1) + 1) by congr 1; omega,
                      list_take_set_prefix (by omega),
                      List.take_succ_eq_append_getElem (by omega)]
                  exact BigIntListDenotes.append hdenL
                    ⟨by rw [hderElem, hcZero, Int.mul_zero]; exact BigInt.Denotes.zero stl,
                      trivial⟩
                · refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
                  refine ⟨stl, _, hwfL, by framecalc using hml, ?_⟩
                  dsimp only; intro ih st2 m2 hwf2 hExtL2 hihRes hm2
                  have hExt02 := PoolState.Extends.trans hExtL hExtL2
                  fbranch hih0 hihNz
                  · exact hFailLoop st2 wsL m2 hwf2 hExt02 hwsLLen (by framecalc using hm2)
                  · have hihDen : BigInt.Denotes st2 ih (i.toNat : Int) := by
                      rcases hihRes with h0 | hd
                      · exact absurd h0 hihNz
                      · rwa [BitVec.toInt_eq_toNat_of_lt (by omega)] at hd
                    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
                    refine ⟨st2, P[i.toNat]'hilt, (i.toNat : Int), _, hwf2,
                      BigInt.Denotes.mono hExtL2 hdPi, hihDen, by framecalc using hm2, ?_⟩
                    dsimp only; intro prod st3 m3 hwf3 hExt23 hprodRes hm3
                    have hExt03 := PoolState.Extends.trans hExt02 hExt23
                    fbranch hp0 hpNz
                    · exact hFailLoop st3 wsL m3 hwf3 hExt03 hwsLLen (by framecalc using hm3)
                    · have hpDen : BigInt.Denotes st3 prod ((i.toNat : Int) * P[i.toNat]'hilt) := by
                        rcases hprodRes with h0 | hd
                        · exact absurd h0 hpNz
                        · rwa [Int.mul_comm] at hd
                      have hldCR : loadVal m3 i64 res = some cR1 :=
                        loadVal_cell64 (by framecalc using hm3)
                      obtain ⟨hstOk, hm4⟩ := array64_store_idx (i := i - 1#64) (v := prod)
                        (by rw [hiSub]; omega) (by framecalc using hm3 : (array64 cR1 wsL ⋆ _) m3)
                      refine ⟨cR1, hldCR, hstOk, ?_⟩
                      dsimp only [Arg.val, lift2]
                      refine hJ _ ⟨st3, wsL.set (i.toNat - 1) prod, by simp [hwsLLen], hwf3,
                        hExt03, ?_, by rw [← hiSub]; framecalc using hm4⟩
                      rw [show (wsL.set (i.toNat - 1) prod).take i.toNat =
                            (wsL.set (i.toNat - 1) prod).take ((i.toNat - 1) + 1) by
                              congr 1; omega,
                          show csDer.take i.toNat = csDer.take ((i.toNat - 1) + 1) by
                            congr 1; omega,
                          list_take_set_prefix (by omega),
                          List.take_succ_eq_append_getElem (by omega)]
                      exact BigIntListDenotes.append
                        (BigIntListDenotes.mono (PoolState.Extends.trans hExtL2 hExt23) hdenL)
                        ⟨by rw [hderElem]; exact hpDen, trivial⟩
            · rw [hPNat] at hige
              have hiEq : i.toNat = P.length := by omega
              rw [hiEq, List.take_of_length_le (l := csDer) (by omega)] at hdenL
              obtain ⟨hstLen, hm1⟩ := store_cell64 (BitVec.ofNat 64 P.length - 1#64)
                (by framecalc using hml : (cell64 (res + 8#64) 0#64 ⋆ _) ml)
              have hsplit : wsL = wsL.take csDer.length ++ wsL.drop csDer.length :=
                (List.take_append_drop csDer.length wsL).symm
              have houtBv : BitVec.ofNat 64 P.length - 1#64 = BitVec.ofNat 64 csDer.length :=
                BitVec.eq_of_toNat_eq (by rw [houtNat, hcsLen, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)])
              have hraw : (WithDom (FmpzPolyRawAtCap stl res csDer ws1.length) dNew ⋆
                  (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                   FlintArenaAt arena ar1 ⋆ FR))
                  (storeMem ml i64 (res + 8#64) (BitVec.ofNat 64 P.length - 1#64)) :=
                fmpzPolyRawAtCap_withDom_pack (cPtr := cR1) (hs := wsL.take csDer.length)
                  (tail := wsL.drop csDer.length) (by simp [hcsLen, hwsLLen]; omega)
                  (by simp [hwsLLen]; omega) hlt1 (by rw [hcsLen]; exact hdenL) hdNew
                  (by rw [← hsplit, ← houtBv]; framecalc using hm1)
              refine ⟨hstLen, ?_⟩
              refine wp_call_spec hNorm ?_; dsimp only [vals, Arg.val]
              refine ⟨stl, csDer, ws1.length, dNew, _, hwfL, hraw, ?_⟩
              dsimp only; intro mEnd hmEnd; wp_unfold
              have hAtE := withDom_mono_pred (P' := FmpzPolyAt stl res (zPolyNormalise csDer))
                (fun _ => fmpzPolyAtCap_to_at)
                (by framecalc using hmEnd :
                  (WithDom (FmpzPolyAtCap stl res (zPolyNormalise csDer) ws1.length) dNew ⋆ _) mEnd)
              have hctxE := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool)
                (arenaPtr := arena) (st := stl) (ar := ar1)
                (by framecalc using hAtE : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                  BiPool.At pool stl ⋆ FlintArenaAt arena ar1 ⋆ _) mEnd)
              have hderEq : zPolyNormalise csDer = zPolyDeriv P := by rw [hPcons]; rfl
              rw [hderEq] at hctxE
              have hR := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
                (by framecalc using hctxE :
                  (FR ⋆ (FlintPolyCtxPtrs ctx pool arena stl ar1 ⋆
                    WithDom (FmpzPolyAt stl res (zPolyDeriv P)) dNew)) mEnd)
              refine (hQ 1#64 stl ar1 dNew mEnd (Or.inr rfl) ⟨hwfL, hExtL, har1, hExtAr⟩ hCons).1
                rfl ?_
              change (FlintPolyCtxPtrs ctx pool arena stl ar1 ⋆
                WithDom (FmpzPolyAt stl res (zPolyDeriv P)) dNew ⋆ R) mEnd
              framecalc using hR
          · intro J hJ; wp_unfold
            exact hJ 1#64 m1 ⟨st, ws1, rfl, hwf, PoolState.Extends.refl st,
              by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
              by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
              by simp [BigIntListDenotes], by framecalc using hflat1⟩
      · intro hrc0 _ _ hm1; subst hrc0
        fbranch hrc0' hrcNz
        · have hsp := withDom_mono_pred (P' := FmpzPolySlot res)
            (fun _ hb => ⟨0, fmpzPolyBufAt_to_slotCap hb⟩)
            (by framecalc using hm1 : (WithDom (FmpzPolyBufAt res 0 []) dRes ⋆ _) m1)
          have hctx1 := flintPolyCtxPtrs_pack (ctxPtr := ctx) (poolPtr := pool) (arenaPtr := arena)
            (st := st) (ar := ar)
            (by framecalc using hsp : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
              BiPool.At pool st ⋆ FlintArenaAt arena ar ⋆ _) m1)
          have hR := sep_mono (P' := R) (fun mR h => ((hFR mR).mp h).2)
            (by framecalc using hctx1 :
              (FR ⋆ (FlintPolyCtxPtrs ctx pool arena st ar ⋆
                WithDom (FmpzPolySlot res) dRes)) m1)
          refine (hQ 0#64 st ar dRes m1 (Or.inl rfl) ⟨hwf, PoolState.Extends.refl st, harWf,
            ArenaState.Extends.refl ar⟩ (ArenaState.Conserves.refl ar dRes)).2 rfl ?_
          change (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpzPolySlot res) dRes ⋆ R) m1
          framecalc using hR
        · exact absurd rfl hrcNz

#assert_std3 fmpz_poly_set_ca_wp
#assert_std3 fmpz_poly_equal_ca_wp
#assert_std3 fmpz_poly_derivative_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
