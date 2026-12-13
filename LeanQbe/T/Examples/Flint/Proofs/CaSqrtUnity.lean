/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Ca
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
public import LeanQbe.T.Examples.Flint.Proofs.CaSqrtReuse
import LeanQbe.T.Examples.Flint.Proofs.CaSqrtUnityBody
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
# FrameCalc WP Soundness Proof for `ca_root_of_unity` (`Flint/Proofs/CaSqrtUnity.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for Fn 44 (`ca_root_of_unity`) of `Flint/Src/Ca.lean`.
-/

set_option autoImplicit false
set_option maxRecDepth 2048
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
open LeanQbe.T.Examples.Flint.Src.Ca
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

private theorem caRoot_gen_wp (Γ : Env) (hT : CaTransLaws)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hQInit : Γ.Has "qqbar_init" qqbarInitHdrSpec)
    (hQRoot : Γ.Has "qqbar_root_of_unity" qqbarRootOfUnityCtxSpec)
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec)
    {L : CaCtxLayout} {ctx resPtr : BitVec 64} {st : PoolState} {ar ar1 : ArenaState}
    {cs : CaCtxState} {R PExtra : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {m0 : Mem 64}
    {p q : Nat}
    (hst : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hq5 : 5 ≤ q) (hqLt : q < 2 ^ 62) (hp : p < q) (hgcd : Nat.gcd p q = 1)
    (hm0 : (CaCtxFullAt L ctx st ar1 cs ⋆ CaFullSlot resPtr ⋆ PExtra ⋆ R) m0)
    (hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m')
    (hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 →
      caDen cs'.toRef xr = some (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi)) →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "ca_field_arena_alloc"
         (Arg.var L.arenaPtr, Arg.imm 104, ()) fun pQz =>
       .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var pQz.1, Arg.imm 0, ()) } fun bQz =>
       .jnz (Arg.var bQz.1) (.ret (Arg.imm 0, ()))
         (.call (as := [i64]) (bs := []) "qqbar_init" (Arg.var pQz.1, ()) fun _ =>
          .let_ { code := .add i64, args := (Arg.var ctx, Arg.imm 16, ()) } fun aQ =>
          .load i64 (Arg.var aQ.1) fun ldQ =>
          .call (as := [i64, i64, i64, i64]) (bs := [i64]) "qqbar_root_of_unity"
            (Arg.var ldQ, Arg.var pQz.1, Arg.var (BitVec.ofNat 64 p),
              Arg.var (BitVec.ofNat 64 q), ()) fun rR =>
          .let_ { code := .cmp .eq i64 .bool rfl, args := (Arg.var rR.1, Arg.imm 0, ()) } fun bR =>
          .jnz (Arg.var bR.1) (.ret (Arg.imm 0, ()))
            (.call (as := [i64, i64, i64]) (bs := [i64]) "ca_set_qqbar"
               (Arg.var ctx, Arg.var resPtr, Arg.var pQz.1, ()) fun rQ =>
             .ret (Arg.var rQ.1, ())))) m0 := by
  have hStep01 := CaStep.of_arena (cs := cs) hst har1 hExt1
  refine wp_ca_arena_alloc_opt (al := 104) hAlloc har1 rfl 104#64 rfl (by decide)
    (by framecalc using hm0) (fun qz ar2 m1 har2 hE2 hm1 => ?_)
  have hStep02 := CaStep.trans hStep01 (CaStep.of_arena hst har2 hE2)
  fbranch hqz0 hqzNz
  · exact hFail st ar2 cs _ m1 hStep02 (by framecalc using hm1)
  simp only [show qz ≠ 0#64 from hqzNz, ↓reduceIte] at hm1
  have hRegHdr : ∀ {p0 : BitVec 64} {mR : Mem 64}, region p0 104 mR → QqbarHdrSlot p0 mR := by
    intro p0 mR h
    rw [show (104 : Nat) = 8 + (8 + (8 + (40 + 40))) by decide,
      region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide)] at h
    obtain ⟨mA, mB, rfl, hd1, hA, hB⟩ := sep_iff.mp h
    obtain ⟨mB1, mC, rfl, hd2, hB1, hC⟩ := sep_iff.mp hB
    obtain ⟨mC1, mD, rfl, hd3, hC1, hD⟩ := sep_iff.mp hC
    obtain ⟨mD1, mD2, rfl, hd4, hD1, hD2⟩ := sep_iff.mp hD
    obtain ⟨w0, hw0⟩ := region8_to_cell64 hA
    obtain ⟨w1, hw1⟩ := region8_to_cell64 hB1
    obtain ⟨w2, hw2⟩ := region8_to_cell64 hC1
    have hD1' := caTail_region40_to_arbSlot hD1
    have hD2' := caTail_region40_to_arbSlot hD2
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hw2
    rw [BitVec.add_assoc, BitVec.add_assoc,
      show (8#64 : BitVec 64) + (8#64 + 8#64) = 24#64 by decide] at hD1'
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      show (8#64 : BitVec 64) + (8#64 + (8#64 + 40#64)) = 64#64 by decide] at hD2'
    have hAll : (FmpzPolyHdrSlot p0 ⋆ AcbSlot (p0 + 24#64))
        (mA.union (mB1.union (mC1.union (mD1.union mD2)))) := by
      have ht := sep_iff.mpr ⟨mA, mB1.union (mC1.union (mD1.union mD2)), rfl, hd1, hw0,
        sep_iff.mpr ⟨mB1, mC1.union (mD1.union mD2), rfl, hd2, hw1,
        sep_iff.mpr ⟨mC1, mD1.union mD2, rfl, hd3, hw2,
        sep_iff.mpr ⟨mD1, mD2, rfl, hd4, hD1', hD2'⟩⟩⟩⟩
      have hSub : ((cell64 p0 w0 ⋆ cell64 (p0 + 8#64) w1 ⋆ cell64 (p0 + 16#64) w2) ⋆
          (ArbSlot (p0 + 24#64) ⋆ ArbSlot (p0 + 64#64)))
          (mA.union (mB1.union (mC1.union (mD1.union mD2)))) := by framecalc using ht
      obtain ⟨m1', m2', hu', hd', h1', h2'⟩ := sep_iff.mp hSub
      refine sep_iff.mpr ⟨m1', m2', hu', hd', ⟨w0, w1, w2, h1'⟩, ?_⟩
      unfold AcbSlot; rw [BitVec.add_assoc, show (24#64 : BitVec 64) + 40#64 = 64#64 by decide]
      exact h2'
    exact hAll
  have hm1Hdr := sep_mono (P' := QqbarHdrSlot qz) (fun _ h => hRegHdr h)
    (by framecalc using hm1 : (region qz 104 ⋆ _) m1)
  refine wp_call_spec hQInit ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm1Hdr, fun m2 hm2 => ?_⟩
  dsimp only; wp_unfold
  refine ⟨L.qctxPtr, caCtxFullAt_load_qctx (by framecalc using hm2), ?_⟩
  obtain ⟨Fq, hSpQ, hMonoQ, hReQ⟩ :=
    caCtxFullAt_split_qctx (by framecalc using hm2 : (CaCtxFullAt L ctx st ar2 cs ⋆ _) m2)
  have hqBv : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpInt : (BitVec.ofNat 64 p).toInt = (p : Int) := by
    have hlt : 2 * (BitVec.ofNat 64 p).toNat < 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toInt_eq_toNat_of_lt hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine wp_call_spec hQRoot ?_; dsimp only [vals, Arg.val]
  refine ⟨L.polyPtr, L.arbPtr, L.poolPtr, L.arenaPtr, L.scrPtr, L.scrCap, st, ar2, _,
    hst, har2, by rw [hqBv]; omega, by framecalc using hSpQ,
    fun rcR st1 ar3 P m3 hrcR hPR => ?_⟩
  have hStep03 := CaStep.trans hStep02 (CaStep.of_poly hPR)
  dsimp only; rw [hpInt, hqBv, Rat.intCast_natCast]
  refine ⟨fun h1R hm3 => ?_, fun h0R hm3 => ?_⟩
  · subst h1R; fbranch hbadR _hokR; · exact absurd hbadR (by decide)
    have hm3Fq := sep_mono (P' := Fq st1) (fun _ h => hMonoQ st st1 _ hPR.2.1 h)
      (by framecalc using hm3 : (Fq st ⋆ _) m3)
    have hm3Ctx := hReQ st1 ar3 _ m3 (by framecalc using hm3Fq)
    have hRootZ : evalZPolyC P
        (caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi)) = (0, 0) := by
      obtain ⟨_, _, _, _, ⟨_, _, hEv, _, _⟩, _⟩ :=
        sep_iff.mp (by framecalc using hm3Ctx : (QqbarQSepAt st1 qz P _ ⋆ _) m3)
      exact hEv
    refine wp_call_spec hSetQqbar ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st1, ar3, cs, P,
      caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi), _, hPR.1, hPR.2.2.1,
      by framecalc using hm3Ctx, fun rcQ st2 ar4 cs2 xr m4 hrcQ hPQ hcsQ hLNQ hCQQ => ?_⟩
    have hNotCQ := caRoot_prim_not_canon_quad hT hq5 hp hgcd hRootZ
    have hStep04 : CaStep st st2 ar ar4 cs cs2 :=
      CaStep.trans hStep03 ⟨hPQ.1, hPQ.2.1, hPQ.2.2.1, hPQ.2.2.2, hcsQ,
        fun hcq => hCQQ hcq ⟨fun h => absurd h hNotCQ.1,
          fun d hd h => absurd h (hNotCQ.2 d hd)⟩, hLNQ⟩
    dsimp only; refine ⟨fun h1Q hwfR hscR hDenR hm4 => ?_, fun h0Q hm4 => ?_⟩
    · subst h1Q; wp_unfold
      exact hSucc st2 ar4 cs2 xr _ m4 hStep04 hwfR hscR hDenR (by framecalc using hm4)
    · subst h0Q; wp_unfold
      exact hFail st2 ar4 cs2 _ m4 hStep04 (by framecalc using hm4)
  · subst h0R; fbranch _hokR hbadR
    · wp_unfold
      have hm3Fq := sep_mono (P' := Fq st1) (fun _ h => hMonoQ st st1 _ hPR.2.1 h)
        (by framecalc using hm3 : (Fq st ⋆ _) m3)
      have hm3Ctx := hReQ st1 ar3 _ m3 (by framecalc using hm3Fq)
      exact hFail st1 ar3 cs _ m3 hStep03 (by framecalc using hm3Ctx)
    · exact absurd rfl hbadR

/-! ## 3. Main Theorem: `ca_root_of_unity_wp` (Fn 44) -/

private theorem caRoot_srem_neg {pIn qIn : BitVec 64} (hq1 : 1 ≤ qIn.toNat)
    (hqLt : qIn.toNat < 2 ^ 62)
    (hpmLt0 : (BitVec.srem pIn qIn).toInt < 0) :
    (BitVec.srem pIn qIn + qIn).toNat < qIn.toNat ∧
    ∃ k : Int, pIn.toInt = ((BitVec.srem pIn qIn + qIn).toNat : Int) + k * (qIn.toNat : Int) := by
  have hqInt : qIn.toInt = (qIn.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hremInt : (BitVec.srem pIn qIn).toInt = pIn.toInt.tmod (qIn.toNat : Int) := by
    rw [BitVec.toInt_srem, hqInt]
  have hdivMod := Int.mul_tdiv_add_tmod pIn.toInt (qIn.toNat : Int)
  have htmodLo : -(qIn.toNat : Int) < pIn.toInt.tmod (qIn.toNat : Int) := by
    have hneg := Int.tmod_lt_of_pos (-pIn.toInt) (by omega : (0 : Int) < (qIn.toNat : Int))
    rw [Int.neg_tmod] at hneg; omega
  have hsumInt : (BitVec.srem pIn qIn + qIn).toInt =
      pIn.toInt.tmod (qIn.toNat : Int) + (qIn.toNat : Int) := by
    rw [BitVec.toInt_add, hremInt, hqInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hsumNat : (BitVec.srem pIn qIn + qIn).toNat =
      (pIn.toInt.tmod (qIn.toNat : Int) + (qIn.toNat : Int)).toNat := by
    have h2 := BitVec.toInt_eq_toNat_cond (BitVec.srem pIn qIn + qIn)
    split at h2 <;> omega
  refine ⟨by omega, pIn.toInt.tdiv (qIn.toNat : Int) - 1, ?_⟩
  have htoNat : (((pIn.toInt.tmod (qIn.toNat : Int) + (qIn.toNat : Int)).toNat : Nat) : Int) =
      pIn.toInt.tmod (qIn.toNat : Int) + (qIn.toNat : Int) := by omega
  rw [hsumNat, htoNat]; grind

private theorem caRoot_srem_nonneg {pIn qIn : BitVec 64} (hq1 : 1 ≤ qIn.toNat)
    (hqLt : qIn.toNat < 2 ^ 62) (hpmGe0 : 0 ≤ (BitVec.srem pIn qIn).toInt) :
    (BitVec.srem pIn qIn).toNat < qIn.toNat ∧
    ∃ k : Int, pIn.toInt = ((BitVec.srem pIn qIn).toNat : Int) + k * (qIn.toNat : Int) := by
  have hqInt : qIn.toInt = (qIn.toNat : Int) := BitVec.toInt_eq_toNat_of_lt (by omega)
  have hremInt : (BitVec.srem pIn qIn).toInt = pIn.toInt.tmod (qIn.toNat : Int) := by
    rw [BitVec.toInt_srem, hqInt]
  have hdivMod := Int.mul_tdiv_add_tmod pIn.toInt (qIn.toNat : Int)
  have htmodHi : pIn.toInt.tmod (qIn.toNat : Int) < (qIn.toNat : Int) :=
    Int.tmod_lt_of_pos pIn.toInt (by omega)
  have hpmNat : ((BitVec.srem pIn qIn).toNat : Int) = pIn.toInt.tmod (qIn.toNat : Int) := by
    have hlt264 : 2 * (BitVec.srem pIn qIn).toNat < 2 ^ 64 := by
      have := BitVec.toInt_eq_toNat_cond (BitVec.srem pIn qIn); split at this <;> omega
    rw [← BitVec.toInt_eq_toNat_of_lt hlt264, hremInt]
  refine ⟨by omega, pIn.toInt.tdiv (qIn.toNat : Int), ?_⟩
  rw [hpmNat]; grind

private theorem caRoot_exp_mod_eq (hT : CaTransLaws) {pIn qIn p0 : BitVec 64} {kMod : Int}
    (hq1 : 1 ≤ qIn.toNat) (hkMod : pIn.toInt = (p0.toNat : Int) + kMod * (qIn.toNat : Int)) :
    caComplexExp (0, CReal.ofRat (2 * (p0.toNat : Rat) / (qIn.toNat : Rat)) * cPi) =
    caComplexExp (0, CReal.ofRat (2 * (pIn.toInt : Rat) / (qIn.toNat : Rat)) * cPi) := by
  have hqNe : (qIn.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hq1)
  have harg : CReal.ofRat (2 * (pIn.toInt : Rat) / (qIn.toNat : Rat)) * cPi =
      CReal.ofRat (2 * (p0.toNat : Rat) / (qIn.toNat : Rat)) * cPi +
      CReal.ofRat (kMod : Rat) * (CReal.ofRat 2 * cPi) := by
    rw [hkMod, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_natCast]
    have h1 : 2 * ((p0.toNat : Rat) + (kMod : Rat) * (qIn.toNat : Rat)) / (qIn.toNat : Rat) =
        2 * (p0.toNat : Rat) / (qIn.toNat : Rat) + (kMod : Rat) * 2 := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [h1, CReal.ofRat_add, CReal.ofRat_mul, CReal.add_mul]; grind
  rw [harg, caRoot_exp_add_two_pi_int hT]

private theorem caRoot_gcd_div_props {p0 qIn u : BitVec 64} (hq1 : 1 ≤ qIn.toNat)
    (hqLt : qIn.toNat < 2 ^ 62) (hp0Lt : p0.toNat < qIn.toNat)
    (huEq : u.toNat = Nat.gcd p0.toNat qIn.toNat) :
    1 ≤ (qIn / u).toNat ∧ (qIn / u).toNat < 2 ^ 62 ∧ (p0 / u).toNat < (qIn / u).toNat ∧
    Nat.gcd (p0 / u).toNat (qIn / u).toNat = 1 ∧
    (2 * ((p0 / u).toNat : Rat) / ((qIn / u).toNat : Rat)) =
      2 * (p0.toNat : Rat) / (qIn.toNat : Rat) := by
  have hgPos : 1 ≤ u.toNat := by rw [huEq]; exact Nat.gcd_pos_of_pos_right p0.toNat (by omega)
  have hgDvdP : u.toNat ∣ p0.toNat := by rw [huEq]; exact Nat.gcd_dvd_left _ _
  have hgDvdQ : u.toNat ∣ qIn.toNat := by rw [huEq]; exact Nat.gcd_dvd_right _ _
  rw [BitVec.toNat_udiv, BitVec.toNat_udiv]
  have hqDivPos : 1 ≤ qIn.toNat / u.toNat := Nat.div_pos (Nat.le_of_dvd (by omega) hgDvdQ) hgPos
  have hqDivLt : qIn.toNat / u.toNat < 2 ^ 62 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hqLt
  have hpDivLt : p0.toNat / u.toNat < qIn.toNat / u.toNat := by
    have h1 := Nat.mul_div_cancel' hgDvdP; have h2 := Nat.mul_div_cancel' hgDvdQ
    by_cases hge : qIn.toNat / u.toNat ≤ p0.toNat / u.toNat
    · have := Nat.mul_le_mul_left u.toNat hge; omega
    · omega
  have hgcd1 : Nat.gcd (p0.toNat / u.toNat) (qIn.toNat / u.toNat) = 1 := by
    have hmul := Nat.gcd_mul_left u.toNat (p0.toNat / u.toNat) (qIn.toNat / u.toNat)
    rw [Nat.mul_div_cancel' hgDvdP, Nat.mul_div_cancel' hgDvdQ, ← huEq] at hmul
    exact (Nat.eq_of_mul_eq_mul_left hgPos (by rw [Nat.mul_one]; exact hmul)).symm
  refine ⟨hqDivPos, hqDivLt, hpDivLt, hgcd1, ?_⟩
  have h1 : (p0.toNat : Rat) = (u.toNat : Rat) * ((p0.toNat / u.toNat : Nat) : Rat) := by
    rw [← Rat.natCast_mul, Nat.mul_div_cancel' hgDvdP]
  have h2 : (qIn.toNat : Rat) = (u.toNat : Rat) * ((qIn.toNat / u.toNat : Nat) : Rat) := by
    rw [← Rat.natCast_mul, Nat.mul_div_cancel' hgDvdQ]
  have huNe : (u.toNat : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hgPos)
  have hqNe : ((qIn.toNat / u.toNat : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hqDivPos)
  rw [h1, h2, Rat.div_def, Rat.div_def]; grind

set_option maxHeartbeats 600000 in
theorem ca_root_of_unity_wp (Γ : Env) (hT : CaTransLaws)
    (hOne : Γ.Has "ca_one" caOneFullSpec)
    (hSetSi : Γ.Has "ca_set_si" caSetSiFullSpec)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hI : Γ.Has "ca_i" caIFullSpec)
    (hCopy : Γ.Has "ca_copy_struct" caCopyStructFullSpec)
    (hNeg : Γ.Has "ca_neg" caNegFullSpec)
    (hSqrt : Γ.Has "ca_sqrt" caSqrtFullSpec)
    (hMul : Γ.Has "ca_mul" caMulFullSpec)
    (hMulSi : Γ.Has "ca_mul_si" caMulSiFullSpec)
    (hAddSi : Γ.Has "ca_add_si" caAddSiFullSpec)
    (hDivSi : Γ.Has "ca_div_si" caDivSiFullSpec)
    (hDiv : Γ.Has "ca_div" caDivFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec)
    (hQInit : Γ.Has "qqbar_init" qqbarInitHdrSpec)
    (hQRoot : Γ.Has "qqbar_root_of_unity" qqbarRootOfUnityCtxSpec)
    (hSetQqbar : Γ.Has "ca_set_qqbar" caSetQqbarFullSpec) :
    ∀ xs m Q X, caRootOfUnityFullSpec xs m Q X →
      Func.wp Γ ca_root_of_unity.body xs m Q X := by
  rintro ⟨ctx, resPtr, pIn, qIn, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, R, hst, har, hm, hQ⟩
  have hcsWf : cs.Wf L :=
    (caCtxFullAt_unpack (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  have hFail : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (P : Mem 64 → Prop)
      (m' : Mem 64), CaStep st st' ar ar' cs cs' →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullSlot resPtr ⋆ R) m' → Q (0#64, ()) m' :=
    fun st' ar' cs' P m' hSt' hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 0#64 st' arF cs' (.rat 0) m' (Or.inl rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).2 rfl (by framecalc using hmF)
  have hStepRefl : CaStep st st ar ar cs cs :=
    ⟨hst, PoolState.Extends.refl st, har, ArenaState.Extends.refl ar,
     CaCtxState.Extends.refl cs, id, id⟩
  dsimp only [Func.wp, ca_root_of_unity, ca_root_of_unity_body]
  wp_unfold
  fbranch hq0 hqNz
  · exact hFail st ar cs emp m hStepRefl (by framecalc using hm)
  fbranch hqGe hqLtBv
  · exact hFail st ar cs emp m hStepRefl (by framecalc using hm)
  have hq1 : 1 ≤ qIn.toNat := by
    have : qIn.toNat ≠ 0 := fun h => hqNz (BitVec.eq_of_toNat_eq h)
    omega
  have hqLt : qIn.toNat < 2 ^ 62 := by
    have h4 : (4611686018427387904 : BitVec 64).toNat = 2 ^ 62 := by decide
    omega
  let zTarget := caComplexExp (0, CReal.ofRat (2 * (pIn.toInt : Rat) / (qIn.toNat : Rat)) * cPi)
  have hSucc : ∀ (st' : PoolState) (ar' : ArenaState) (cs' : CaCtxState) (xr : CaElemRef)
      (P : Mem 64 → Prop) (m' : Mem 64), CaStep st st' ar ar' cs cs' → CaElemWf cs' xr →
      caFieldScale cs' (caElemFieldIdx xr) = 1 → caDen cs'.toRef xr = some zTarget →
      (CaCtxFullAt L ctx st' ar' cs' ⋆ P ⋆ CaFullAt st' resPtr xr ⋆ R) m' → Q (1#64, ()) m' :=
    fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' => by
      obtain ⟨arF, harF, hExtF, hmF⟩ :=
        caCtxFullAt_retire_any (m := m') (P := P) hSt'.2.2.1 (by framecalc using hm')
      exact (hQ 1#64 st' arF cs' xr m' (Or.inr rfl)
        (CaStep.trans hSt' (CaStep.of_arena hSt'.1 harF hExtF))).1 rfl hq1 hqLt hwfR hscR hDenR
        (by framecalc using hmF)
  rw [wp_let_srem_eq]
  refine ⟨by
    have hqNeg1 : qIn ≠ 18446744073709551615#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [show (18446744073709551615#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at this; omega
    unfold sdivDefined
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]
    exact ⟨hqNz, Or.inr hqNeg1⟩, ?_⟩
  -- Join `Jpm` receives `p0 : BitVec 64` with `p0.toNat < qIn.toNat` and `pIn.toInt ≡ p0.toNat (mod
  -- qIn.toNat)`
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
    (fun p0 mP => m = mP ∧ p0.toNat < qIn.toNat ∧
      ∃ k : Int, pIn.toInt = (p0.toNat : Int) + k * (qIn.toNat : Int))
    (fun _ p0 mP ⟨hmP, hp0Lt, kMod, hkMod⟩ => ?_)
    (fun Jpm hJpm => ?_)
  rotate_left
  · wp_unfold; fbranch hNeg hNonNeg
    · have hpmLt0 : (BitVec.srem pIn qIn).toInt < 0 := by
        simpa [BitVec.slt, BitVec.toInt_signExtend] using hNeg
      obtain ⟨hlt, k, hk⟩ := caRoot_srem_neg hq1 hqLt hpmLt0
      exact hJpm (BitVec.srem pIn qIn + qIn) m ⟨rfl, hlt, k, hk⟩
    · have hpmGe0 : 0 ≤ (BitVec.srem pIn qIn).toInt := by
        have h0s : BitVec.toInt (BitVec.signExtend 64 (0#32)) = 0 := by decide
        omega
      obtain ⟨hlt, k, hk⟩ := caRoot_srem_nonneg hq1 hqLt hpmGe0
      exact hJpm (BitVec.srem pIn qIn) m ⟨rfl, hlt, k, hk⟩
  -- Inside `Jpm`: Euclidean GCD loop `while (v != 0) { t = u % v; u = v; v = t; }`
  cases hmP; simp only [Blocks.get]
  let InvG : BitVec 64 × BitVec 64 → Prop := fun ⟨u, v⟩ =>
    Nat.gcd u.toNat v.toNat = Nat.gcd p0.toNat qIn.toNat
  let MemM : Mem 64 → Prop := fun m' => m' = m
  refine wp_while_record (α := BitVec 64 × BitVec 64) (proj := fun s => (s.1, s.2, ()))
    (μ := fun s => s.2.toNat) InvG (fun _ => MemM) emp
    (fun Jg hJg => by
      wp_unfold
      have h0 : MemM m := rfl
      exact hJg (p0, qIn) m rfl (by framecalc using h0))
    (fun Jg ⟨u, v⟩ ml hInv hml ihG => ?_)
  simp only [Blocks.get]; wp_unfold
  have hmlEq : m = ml := by
    have h0 : MemM ml := by framecalc using hml
    exact h0.symm
  cases hmlEq
  fbranch hvNz hv0
  · -- `v ≠ 0`: `u' = v`, `v' = u % v`
    rw [wp_let_urem_eq]; refine ⟨hvNz, ?_⟩
    have hvPos : 0 < v.toNat := by
      have : v.toNat ≠ 0 := fun h => hvNz (BitVec.eq_of_toNat_eq h)
      omega
    have hmodLt : (u % v).toNat < v.toNat := by
      rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hvPos
    refine ihG (v, u % v) m hmodLt ?_ (by have h0 : MemM m := rfl; framecalc using h0)
    dsimp only [InvG] at hInv ⊢
    rw [BitVec.toNat_umod, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm, hInv]
  -- Loop exit: `v = 0`, so `u.toNat = Nat.gcd p0.toNat qIn.toNat`
  have huEq : u.toNat = Nat.gcd p0.toNat qIn.toNat := by
    dsimp only [InvG] at hInv
    have hvz : v.toNat = 0 := congrArg BitVec.toNat hv0
    rw [hvz, Nat.gcd_zero_right] at hInv; exact hInv
  have hgPos : 1 ≤ u.toNat := by
    rw [huEq]; exact Nat.gcd_pos_of_pos_right p0.toNat (by omega)
  have hgDvdP : u.toNat ∣ p0.toNat := by rw [huEq]; exact Nat.gcd_dvd_left _ _
  have hgDvdQ : u.toNat ∣ qIn.toNat := by rw [huEq]; exact Nat.gcd_dvd_right _ _
  -- Join `Jred` receives reduced `(p, q)` with `1 ≤ q < 2^62`, `p < q`, `gcd(p, q) = 1`, same
  -- `zTarget`
  refine wp_join_state (α := BitVec 64 × BitVec 64) (fun pq => (pq.1, pq.2, ()))
    (fun ⟨pW, qW⟩ mR => m = mR ∧ 1 ≤ qW.toNat ∧ qW.toNat < 2 ^ 62 ∧
      pW.toNat < qW.toNat ∧ Nat.gcd pW.toNat qW.toNat = 1 ∧
      caComplexExp (0, CReal.ofRat (2 * (pW.toNat : Rat) / (qW.toNat : Rat)) * cPi) = zTarget)
    (fun _ ⟨pW, qW⟩ mR ⟨hmR, hq1', hqLt', hpLt', hgcd', hzEq⟩ => ?_)
    (fun Jred hJred => ?_)
  rotate_left
  · have hzP0 : caComplexExp (0, CReal.ofRat (2 * (p0.toNat : Rat) / (qIn.toNat : Rat)) * cPi) =
        zTarget := caRoot_exp_mod_eq hT hq1 hkMod
    fbranch huGt1 huLe1
    · have huNz : u ≠ 0#64 := fun h => by subst h; simp at hgPos
      rw [wp_let_udiv_eq]; refine ⟨huNz, ?_⟩
      rw [wp_let_udiv_eq]; refine ⟨huNz, ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := caRoot_gcd_div_props hq1 hqLt hp0Lt huEq
      exact hJred (p0 / u, qIn / u) m ⟨rfl, h1, h2, h3, h4, by rw [h5, hzP0]⟩
    · have hu1 : u.toNat = 1 := by
        have h1 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
        omega
      exact hJred (p0, qIn) m ⟨rfl, hq1, hqLt, hp0Lt, by rw [← huEq, hu1], hzP0⟩
  -- Inside `Jred`: dispatch `q == 1`, `q == 2`, alloc `(ic, s, t)`, `q == 4`, `3|6`, `8`, `12`,
  -- general!
  cases hmR; simp only [Blocks.get]; wp_unfold
  let p := pW.toNat; let q := qW.toNat
  change Nat.gcd p q = 1 at hgcd'
  change caComplexExp (0, CReal.ofRat (2 * (p : Rat) / (q : Rat)) * cPi) = zTarget at hzEq
  have hpW_eq : pW = BitVec.ofNat 64 p := BitVec.eq_of_toNat_eq (by simp [p])
  have hqW_eq : qW = BitVec.ofNat 64 q := BitVec.eq_of_toNat_eq (by simp [q])
  fbranch hqEq1 hqNe1
  · -- `q == 1`: `ca_one(ctx, res); return 1`
    have hq1v : q = 1 := congrArg BitVec.toNat hqEq1
    have hp0v : p = 0 := by omega
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, _, hst, har, by framecalc using hm, fun ar1 m1 har1 hE1 hm1 => ?_⟩
    dsimp only; wp_unfold
    refine hSucc st ar1 cs (.rat 1) emp m1 (CaStep.of_arena hst har1 hE1) trivial
      (caFieldScale_zero hcsWf) ?_ (by framecalc using hm1)
    rw [← hzEq]; change some (CReal.ofRat 1, 0) = _
    rw [hp0v, hq1v, CReal.ofRat_one]
    have h0 : CReal.ofRat (2 * ((0 : Nat) : Rat) / ((1 : Nat) : Rat)) * cPi = 0 := by
      have : (2 * ((0 : Nat) : Rat) / ((1 : Nat) : Rat)) = 0 := by grind
      rw [this, CReal.ofRat_zero, CReal.zero_mul]
    rw [h0, hT.caComplexExp_zero]
  fbranch hqEq2 hqNe2
  · -- `q == 2`: `ca_set_si(ctx, res, -1)`
    have hq2v : q = 2 := congrArg BitVec.toNat hqEq2
    have hp1v : p = 1 := by
      have : p = 0 ∨ p = 1 := by omega
      rcases this with h | h
      · rw [h, hq2v] at hgcd'; simp at hgcd'
      · exact h
    refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar, cs, _, hst, har, by framecalc using hm, fun rc1 st1 ar1 m1 hrc1 hP1 => ?_⟩
    dsimp only; refine ⟨fun h11 hm1 => ?_, fun h01 hm1 => ?_⟩
    · subst h11; wp_unfold
      have hn1 : (BitVec.signExtend 64 (-1 : BitVec 32)).toInt = -1 := by decide
      rw [hn1] at hm1
      refine hSucc st1 ar1 cs (.rat (-1)) emp m1 (CaStep.of_poly hP1) trivial
        (caFieldScale_zero hcsWf) ?_ (by framecalc using hm1)
      rw [← hzEq]; change some (CReal.ofRat (-1), 0) = _
      rw [hp1v, hq2v, show (2 * ((1 : Nat) : Rat) / ((2 : Nat) : Rat)) = 1 by grind,
        CReal.ofRat_one, CReal.one_mul]
      unfold caComplexExp; dsimp only
      rw [hT.cExp_zero, hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2, CReal.ofRat_neg, CReal.ofRat_one]
      congr 1; apply CComplex.ext <;> dsimp only <;> grind
    · subst h01; wp_unfold
      exact hFail st1 ar1 cs emp m1 (CaStep.of_poly hP1) (by framecalc using hm1)
  -- Alloc `ic, s, t`
  refine ⟨L.polyPtr, caCtxFullAt_load_poly (by framecalc using hm),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hm), ?_⟩
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har rfl 144#64 rfl (by decide)
    (by framecalc using hm) (fun ic ar1 m1 har1 hE1 hm1 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har1 rfl 144#64 rfl (by decide)
    (by framecalc using hm1) (fun s ar2 m2 har2 hE2 hm2 => ?_)
  refine wp_ca_arena_alloc_opt (al := 144) hAlloc har2 rfl 144#64 rfl (by decide)
    (by framecalc using hm2) (fun t ar3 m3 har3 hE3 hm3 => ?_)
  have hE03 := ArenaState.Extends.trans hE1 (ArenaState.Extends.trans hE2 hE3)
  have hStep03 := CaStep.of_arena (cs := cs) hst har3 hE03
  have hFailA : Q (0#64, ()) m3 := hFail st ar3 cs _ m3 hStep03 (by framecalc using hm3)
  fbranch hic0 hicNz; · exact hFailA
  fbranch hs0 hsNz; · exact hFailA
  fbranch ht0 htNz; · exact hFailA
  simp only
    [show ic ≠ 0#64 from hicNz, show s ≠ 0#64 from hsNz, show t ≠ 0#64 from htNz, ↓reduceIte] at hm3
  have hm3Sl : (CaCtxFullAt L ctx st ar3 cs ⋆ CaFullSlot resPtr ⋆ CaFullSlot ic ⋆
      CaFullSlot s ⋆ CaFullSlot t ⋆ R) m3 := by
    have s1 := sep_mono (P' := CaFullSlot ic) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using hm3 : (region ic 144 ⋆ _) m3)
    have s2 := sep_mono (P' := CaFullSlot s) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s1 : (region s 144 ⋆ _) m3)
    have s3 := sep_mono (P' := CaFullSlot t) (fun _ h => caHdrSlot_to_caFullSlot h)
      (by framecalc using s2 : (region t 144 ⋆ _) m3)
    framecalc using s3
  fbranch hqEq4 hqNe4
  · -- `q == 4`
    have hq4v : q = 4 := congrArg BitVec.toNat hqEq4
    have hp4 : p = 1 ∨ p = 3 := by
      have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
      rcases this with h | h | h | h
      · rw [h, hq4v] at hgcd'; simp at hgcd'
      · exact Or.inl h
      · rw [h, hq4v] at hgcd'; exact absurd hgcd' (by decide)
      · exact Or.inr h
    refine wp_call_spec hI ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ar3, cs, _, hst, har3, by framecalc using hm3Sl,
      fun rcI st1 ar4 cs1 icE m4 hrcI hStepI => ?_⟩
    have hStep04 := CaStep.trans hStep03 hStepI
    dsimp only; refine ⟨fun h1I hwfI hscI hDenI hm4 => ?_, fun h0I hm4 => ?_⟩
    · subst h1I; fbranch hbadI _hokI; · exact absurd hbadI (by decide)
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x) (fun rW mJ => Q (rW, ()) mJ)
        (fun _ rW mJ hJ => by simp only [Blocks.get]; wp_unfold; exact hJ)
        (fun Jret hJret => ?_)
      wp_unfold; fbranch hpEq1 hpNe1
      · have hp1v : p = 1 := congrArg BitVec.toNat hpEq1
        have hCpPre : (CaCtxFullAt L ctx st1 ar4 cs1 ⋆
            CaUnaryPre L st1 cs1 resPtr ic icE
              (CaFullAt st1 ic icE ⋆ CaFullSlot s ⋆ CaFullSlot t ⋆ R)) m4 :=
          caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm4)
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot s ⋆ CaFullSlot t ⋆ R)
              (by framecalc using hR)))
        refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
        refine Or.inl ⟨L, st1, ar4, cs1, icE, _, hStep04.1, hStep04.2.2.1, hwfI, hCpPre,
          fun rcC ar5 m5 hrcC har5 hEC => ?_⟩
        have hStep05 := CaStep.trans hStep04 (CaStep.of_arena hStep04.1 har5 hEC)
        dsimp only; refine ⟨fun h1C hm5 => ?_, fun h0C hm5 => ?_⟩
        · subst h1C; wp_unfold
          refine hJret 1#64 m5
            (hSucc st1 ar5 cs1 icE _ m5 hStep05 hwfI hscI ?_ (by framecalc using hm5))
          rw [hDenI, ← hzEq, hp1v, hq4v, show (2 * ((1 : Nat) : Rat) / ((4 : Nat) : Rat)) = 1 / 2 by
              grind]
          unfold caComplexExp; dsimp only
          rw [hT.cExp_zero, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
          congr 1; apply CComplex.ext <;> dsimp only <;> grind
        · subst h0C; wp_unfold
          exact hJret 0#64 m5 (hFail st1 ar5 cs1 _ m5 hStep05 (by framecalc using hm5))
      · have hp3v : p = 3 := hp4.resolve_left (fun h => hpNe1 (BitVec.eq_of_toNat_eq h))
        have hNegPre : (CaCtxFullAt L ctx st1 ar4 cs1 ⋆
            CaUnaryPre L st1 cs1 resPtr ic icE
              (CaFullAt st1 ic icE ⋆ CaFullSlot s ⋆ CaFullSlot t ⋆ R)) m4 :=
          caFullSlot_readable_to_unaryPre_ctx (by framecalc using hm4)
            (fun _ hR => Or.inl (caFullAt_to_caReads (R := CaFullSlot s ⋆ CaFullSlot t ⋆ R)
              (by framecalc using hR)))
        refine wp_call_spec hNeg ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st1, ar4, cs1, icE, _, hStep04.1, hStep04.2.2.1, hwfI, hNegPre,
          fun rcN st2 ar5 cs2 xr m5 hrcN hStepN => ?_⟩
        have hStep05 := CaStep.trans hStep04 hStepN
        dsimp only; refine ⟨fun h1N hwfN hscN hDenN _ hm5 => ?_, fun h0N hm5 => ?_⟩
        · subst h1N; wp_unfold
          refine hJret 1#64 m5
            (hSucc st2 ar5 cs2 xr _ m5 hStep05 hwfN (hscN hscI) ?_
              (by framecalc using hm5))
          rw [hDenN _ hDenI trivial, ← hzEq, hp3v, hq4v,
            show (2 * ((3 : Nat) : Rat) / ((4 : Nat) : Rat)) = 1 + (1 / 2 : Rat) by grind,
            CReal.ofRat_add, CReal.ofRat_one, CReal.add_mul, CReal.one_mul]
          unfold caComplexExp; dsimp only
          have ha := hT.cSin_cCos_add cPi (CReal.ofRat (1 / 2) * cPi)
          rw [hT.cSin_cCos_pi.1, hT.cSin_cCos_pi.2, hT.cSin_cCos_half_pi.1, hT.cSin_cCos_half_pi.2]
            at ha
          rw [hT.cExp_zero, ha.1, ha.2]
          congr 1; apply CComplex.ext <;> dsimp only [caCNeg] <;> grind
        · subst h0N; wp_unfold
          exact hJret 0#64 m5 (hFail st2 ar5 cs2 _ m5 hStep05 (by framecalc using hm5))
    · subst h0I; fbranch _hokI hbadI
      · wp_unfold; exact hFail st1 ar4 cs1 _ m4 hStep04 (by framecalc using hm4)
      · exact absurd rfl hbadI
  -- Join `Jq36` for `q == 3 || q == 6`
  refine wp_join0 (fun mJ => m3 = mJ ∧ (q = 3 ∨ q = 6))
    (fun _ mJ ⟨hmJ, hq36⟩ => ?_) (fun Jq36 hJq36 => ?_)
  · cases hmJ; simp only [Blocks.get]
    refine wp_join_state1 (t := i64) (α := BitVec 64) (fun x => x)
      (fun p6W mP => m3 = mP ∧ p6W.toNat = if q = 3 then 2 * p else p)
      (fun _ p6W mP ⟨hmP, hp6Eq⟩ => ?_) (fun Jp6 hJp6 => ?_)
    · cases hmP; simp only [Blocks.get]
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
        (fun reW mR => m3 = mR ∧ (BitVec.signExtend 64 reW).toInt =
          if (if q = 3 then 2 * p else p) = 1 ∨ (if q = 3 then 2 * p else p) = 5 then 1 else -1)
        (fun _ reW mR ⟨hmR, hRe⟩ => ?_) (fun Jre hJre => ?_)
      · cases hmR; simp only [Blocks.get]; wp_unfold
        refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
          (fun imW mI => m3 = mI ∧ (BitVec.signExtend 64 imW).toInt =
            if (if q = 3 then 2 * p else p) = 1 ∨ (if q = 3 then 2 * p else p) = 2 then 1 else -1)
          (fun _ imW mI ⟨hmI, hIm⟩ => by
            cases hmI; simp only [Blocks.get]; wp_unfold
            exact caRoot_q36_wp Γ hT hSetSi hSqrt hI hMul hMulSi hAddSi hDivSi
              hst har3 hE03 hq36 hpLt' hgcd' hRe hIm hm3Sl hFail
              (fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' =>
                hSucc st' ar' cs' xr P m' hSt' hwfR hscR (hzEq ▸ hDenR) hm'))
          (fun Jim hJim => by
            wp_unfold
            fbranch h1 hNe1
            · have hp1 : p6W.toNat = 1 := congrArg BitVec.toNat h1
              exact hJim 1#32 m3 ⟨rfl, by rw [← hp6Eq, hp1]; decide⟩
            · fbranch h2 hNe2
              · have hp2 : p6W.toNat = 2 := congrArg BitVec.toNat h2
                exact hJim 1#32 m3 ⟨rfl, by rw [← hp6Eq, hp2]; decide⟩
              · have hn1 : p6W.toNat ≠ 1 := fun h => hNe1 (BitVec.eq_of_toNat_eq h)
                have hn2 : p6W.toNat ≠ 2 := fun h => hNe2 (BitVec.eq_of_toNat_eq h)
                exact hJim (BitVec.neg 1#32) m3 ⟨rfl, by
                  rw [← hp6Eq]; simp only [hn1, hn2, or_self, ↓reduceIte]; decide⟩)
      · wp_unfold
        fbranch h1 hNe1
        · have hp1 : p6W.toNat = 1 := congrArg BitVec.toNat h1
          exact hJre 1#32 m3 ⟨rfl, by rw [← hp6Eq, hp1]; decide⟩
        · fbranch h5 hNe5
          · have hp5 : p6W.toNat = 5 := congrArg BitVec.toNat h5
            exact hJre 1#32 m3 ⟨rfl, by rw [← hp6Eq, hp5]; decide⟩
          · have hn1 : p6W.toNat ≠ 1 := fun h => hNe1 (BitVec.eq_of_toNat_eq h)
            have hn5 : p6W.toNat ≠ 5 := fun h => hNe5 (BitVec.eq_of_toNat_eq h)
            exact hJre (BitVec.neg 1#32) m3 ⟨rfl, by
              rw [← hp6Eq]; simp only [hn1, hn5, or_self, ↓reduceIte]; decide⟩
    · wp_unfold; fbranch hq3 hqNot3
      · have hq3v : q = 3 := congrArg BitVec.toNat hq3
        refine hJp6 (pW * 2#64) m3 ⟨rfl, ?_⟩
        rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
          Nat.mod_eq_of_lt (by omega), hq3v, Nat.mul_comm]; simp only [↓reduceIte]; rfl
      · have hqNe3v : q ≠ 3 := fun h => hqNot3 (BitVec.eq_of_toNat_eq h)
        exact hJp6 pW m3 ⟨rfl, by simp only [hqNe3v, ↓reduceIte]; rfl⟩
  wp_unfold
  fbranch hqEq3 hqNe3
  · exact hJq36 m3 ⟨rfl, Or.inl (congrArg BitVec.toNat hqEq3)⟩
  fbranch hqEq6 hqNe6
  · exact hJq36 m3 ⟨rfl, Or.inr (congrArg BitVec.toNat hqEq6)⟩
  fbranch hqEq8 hqNe8
  · -- `q == 8`
    have hq8v : q = 8 := congrArg BitVec.toNat hqEq8
    have hp8 : p < 8 := hq8v ▸ hpLt'
    have hgcd8 : Nat.gcd p 8 = 1 := hq8v ▸ hgcd'
    refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun reW mR => m3 = mR ∧
        (BitVec.signExtend 64 reW).toInt = if p = 1 ∨ p = 7 then 1 else -1)
      (fun _ reW mR ⟨hmR, hRe⟩ => ?_) (fun Jre hJre => ?_)
    · cases hmR; simp only [Blocks.get]; wp_unfold
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun imW mI => m3 = mI ∧
          (BitVec.signExtend 64 imW).toInt = if p = 1 ∨ p = 3 then 1 else -1)
        (fun _ imW mI ⟨hmI, hIm⟩ => by
          cases hmI; simp only [Blocks.get]; wp_unfold
          exact caRoot_q8_wp Γ hT hI hMulSi hAddSi hSetSi hSqrt hDiv
            hst har3 hE03 hp8 hgcd8 hRe hIm hm3Sl hFail
            (fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' =>
              hSucc st' ar' cs' xr P m' hSt' hwfR hscR (by rw [← hzEq, hq8v]; exact hDenR) hm'))
        (fun Jim hJim => by
          wp_unfold
          fbranch h1 hNe1
          · have hp1 : p = 1 := congrArg BitVec.toNat h1
            exact hJim 1#32 m3 ⟨rfl, by rw [hp1]; decide⟩
          · fbranch h3 hNe3
            · have hp3 : p = 3 := congrArg BitVec.toNat h3
              exact hJim 1#32 m3 ⟨rfl, by rw [hp3]; decide⟩
            · have hn1 : p ≠ 1 := fun h => hNe1 (BitVec.eq_of_toNat_eq h)
              have hn3 : p ≠ 3 := fun h => hNe3 (BitVec.eq_of_toNat_eq h)
              exact hJim (BitVec.neg 1#32) m3
                ⟨rfl, by simp only [hn1, hn3, or_self, ↓reduceIte]; decide⟩)
    · wp_unfold
      fbranch h1 hNe1
      · have hp1 : p = 1 := congrArg BitVec.toNat h1
        exact hJre 1#32 m3 ⟨rfl, by rw [hp1]; decide⟩
      · fbranch h7 hNe7
        · have hp7 : p = 7 := congrArg BitVec.toNat h7
          exact hJre 1#32 m3 ⟨rfl, by rw [hp7]; decide⟩
        · have hn1 : p ≠ 1 := fun h => hNe1 (BitVec.eq_of_toNat_eq h)
          have hn7 : p ≠ 7 := fun h => hNe7 (BitVec.eq_of_toNat_eq h)
          exact hJre (BitVec.neg 1#32) m3
            ⟨rfl, by simp only [hn1, hn7, or_self, ↓reduceIte]; decide⟩
  fbranch hqEq12 hqNe12
  · -- `q == 12`
    have hq12v : q = 12 := congrArg BitVec.toNat hqEq12
    have hp12 : p < 12 := hq12v ▸ hpLt'
    have hgcd12 : Nat.gcd p 12 = 1 := hq12v ▸ hgcd'
    refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun reW mR => m3 = mR ∧
        (BitVec.signExtend 64 reW).toInt = if p = 1 ∨ p = 11 then 1 else -1)
      (fun _ reW mR ⟨hmR, hRe⟩ => ?_) (fun Jre hJre => ?_)
    · cases hmR; simp only [Blocks.get]; wp_unfold
      refine wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x) (fun imW mI => m3 = mI ∧
          (BitVec.signExtend 64 imW).toInt = if p = 1 ∨ p = 5 then 1 else -1)
        (fun _ imW mI ⟨hmI, hIm⟩ => by
          cases hmI; simp only [Blocks.get]; wp_unfold
          exact caRoot_q12_wp Γ hT hSetSi hSqrt hMulSi hI hAdd hDivSi
            hst har3 hE03 hp12 hgcd12 hRe hIm hm3Sl hFail
            (fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' =>
              hSucc st' ar' cs' xr P m' hSt' hwfR hscR (by rw [← hzEq, hq12v]; exact hDenR) hm'))
        (fun Jim hJim => by
          wp_unfold
          fbranch h1 hNe1
          · have hp1 : p = 1 := congrArg BitVec.toNat h1
            exact hJim 1#32 m3 ⟨rfl, by rw [hp1]; decide⟩
          · fbranch h5 hNe5
            · have hp5 : p = 5 := congrArg BitVec.toNat h5
              exact hJim 1#32 m3 ⟨rfl, by rw [hp5]; decide⟩
            · have hn1 : p ≠ 1 := fun h => hNe1 (BitVec.eq_of_toNat_eq h)
              have hn5 : p ≠ 5 := fun h => hNe5 (BitVec.eq_of_toNat_eq h)
              exact hJim (BitVec.neg 1#32) m3
                ⟨rfl, by simp only [hn1, hn5, or_self, ↓reduceIte]; decide⟩)
    · wp_unfold
      fbranch h1 hNe1
      · have hp1 : p = 1 := congrArg BitVec.toNat h1
        exact hJre 1#32 m3 ⟨rfl, by rw [hp1]; decide⟩
      · fbranch h11 hNe11
        · have hp11 : p = 11 := congrArg BitVec.toNat h11
          exact hJre 1#32 m3 ⟨rfl, by rw [hp11]; decide⟩
        · have hn1 : p ≠ 1 := fun h => hNe1 (BitVec.eq_of_toNat_eq h)
          have hn11 : p ≠ 11 := fun h => hNe11 (BitVec.eq_of_toNat_eq h)
          exact hJre (BitVec.neg 1#32) m3
            ⟨rfl, by simp only [hn1, hn11, or_self, ↓reduceIte]; decide⟩
  -- General cyclotomic branch (`q ≥ 5`)
  have hq5 : 5 ≤ q := by
    have h1 : q ≠ 1 := fun h => hqNe1 (BitVec.eq_of_toNat_eq h)
    have h2 : q ≠ 2 := fun h => hqNe2 (BitVec.eq_of_toNat_eq h)
    have h3 : q ≠ 3 := fun h => hqNe3 (BitVec.eq_of_toNat_eq h)
    have h4 : q ≠ 4 := fun h => hqNe4 (BitVec.eq_of_toNat_eq h)
    omega
  rw [hpW_eq, hqW_eq]
  exact caRoot_gen_wp Γ hT hAlloc hQInit hQRoot hSetQqbar
    hst har3 hE03 hq5 hqLt' hpLt' hgcd'
    (PExtra := CaFullSlot ic ⋆ CaFullSlot s ⋆ CaFullSlot t) (by framecalc using hm3Sl)
    hFail (fun st' ar' cs' xr P m' hSt' hwfR hscR hDenR hm' =>
      hSucc st' ar' cs' xr P m' hSt' hwfR hscR (hzEq ▸ hDenR) hm')

#assert_std3 ca_root_of_unity_wp

end

end LeanQbe.T.Examples.Flint.Proofs
