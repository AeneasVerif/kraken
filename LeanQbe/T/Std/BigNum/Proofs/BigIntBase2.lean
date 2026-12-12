/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
public import LeanQbe.T.Std.BigNum.Proofs.BigIntBase
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind
import Kraken.Separation

/-!
# WP Soundness Proofs for Comparison & Negation (`Proofs/BigIntBase2.lean`)

`Γ`-parametric FrameCalc WP soundness (`framecalc.check true`, `<= std3`) for:
8. `bi_cmp_pool_mag` (`bi_cmp_pool_mag_wp`)
9. `bi_cmp` (`bi_cmp_wp`)
10. `bi_neg` (`bi_neg_wp`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Std.BigNum.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.C0Grind
open LeanQbe.T.LimbGrind
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## Private Pure Helpers (shared `bv64_*` imported from `BigIntBase`) -/

private theorem promoted_mag_lt_of_limbs_lt {st : PoolState} {za zb : Int} {ha hb : BitVec 64}
    (hdenA : BigInt.Denotes st ha za) (hdenB : BigInt.Denotes st hb zb)
    (hniA : ¬ isInlineInt za) (hniB : ¬ isInlineInt zb)
    (hlt : biLimbs za < biLimbs zb) :
    za.natAbs < zb.natAbs := by
  rcases hdenA with ⟨hi, _⟩ | ⟨_, _, _, _, _, _, _, _, hvalA, _⟩
  · exact absurd hi hniA
  · rcases hdenB with ⟨hi, _⟩ | ⟨_, _, _, hlenB, hnb1, _, _, _, hvalB, htopB⟩
    · exact absurd hi hniB
    · let idxb := (hb >>> (1 : Nat)).toNat - 1
      let nb := biLimbs zb
      have hltLen : idxb + 1 + nb ≤ st.limbs.length := by
        have hget : st.limbs.getD (idxb + nb) 0#64 ≠ 0#64 := htopB
        by_cases h : idxb + nb < st.limbs.length
        · omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hget
          exact absurd rfl hget
      have hsubB : ((st.limbs.drop (idxb + 1)).take nb).length = nb := by
        simp only [List.length_take, List.length_drop]; omega
      have hneNil : (st.limbs.drop (idxb + 1)).take nb ≠ [] := by
        intro h; rw [h] at hsubB; simp only [List.length_nil] at hsubB; omega
      have hlast : ((st.limbs.drop (idxb + 1)).take nb).getLast hneNil ≠ 0#64 := by
        rw [List.getLast_eq_getElem]
        simp only [List.getElem_take, List.getElem_drop, hsubB]
        have heq : st.limbs[idxb + 1 + (nb - 1)]'(by omega) = st.limbs[idxb + nb]'(by omega) := by
          congr 1; omega
        rw [heq, ← C0Grind.list_getD_eq_getElem (by omega) (d := 0#64)]
        exact htopB
      have hlb : 2 ^ (64 * (nb - 1)) ≤ zb.natAbs := by
        have hvalB' : limbsVal ((st.limbs.drop (idxb + 1)).take nb) = zb.natAbs := hvalB
        rw [← hvalB']
        simpa [hsubB] using limbsVal_ge_pow_of_nonzero_last hneNil hlast
      have hub : za.natAbs < 2 ^ (64 * biLimbs za) := by
        rw [← hvalA]; exact limbsVal_take_lt_pow _ _
      have hpow : 2 ^ (64 * biLimbs za) ≤ 2 ^ (64 * (nb - 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le hub (Nat.le_trans hpow hlb)

private theorem cmpInt64_of_same_sign {za zb : Int} (hsgn : (za < 0) ↔ (zb < 0)) :
    cmpInt64 za zb =
      if za < 0 then 0#64 - cmpResult64 za.natAbs zb.natAbs
      else cmpResult64 za.natAbs zb.natAbs := by
  unfold cmpInt64 cmpResult64
  by_cases ha : za < 0
  · have hb : zb < 0 := hsgn.mp ha
    simp only [ha, ↓reduceIte]
    by_cases h1 : za.natAbs < zb.natAbs
    · have h2 : zb < za := by omega
      have h3 : ¬ za < zb := by omega
      simp only [h1, h2, h3, ↓reduceIte]; decide
    · by_cases h2 : zb.natAbs < za.natAbs
      · have h3 : za < zb := by omega
        simp only [h1, h2, h3, ↓reduceIte]; decide
      · have h3 : za = zb := by omega
        subst h3
        simp only [Int.lt_irrefl, Nat.lt_irrefl, ↓reduceIte]; decide
  · have hb : ¬ zb < 0 := fun h => ha (hsgn.mpr h)
    simp only [ha, ↓reduceIte]
    by_cases h1 : za.natAbs < zb.natAbs
    · have h2 : za < zb := by omega
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : zb.natAbs < za.natAbs
      · have h3 : zb < za := by omega
        have h4 : ¬ za < zb := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
      · have h3 : za = zb := by omega
        subst h3
        simp only [Int.lt_irrefl, Nat.lt_irrefl, ↓reduceIte]

/-! ## 8. `bi_cmp_pool_mag_wp` -/

private abbrev poolSub1Idx (off i : BitVec 64) : Nat :=
  off.toNat + i.toNat - 1

private abbrev poolHdrIdx (h : BitVec 64) : Nat :=
  h.toNat / 2 - 1

private abbrev poolRawIdx (a : BitVec 64) : Nat :=
  a.toNat / 2 - 1

private abbrev poolRawIdx1 (a : BitVec 64) : Nat :=
  a.toNat / 2

private theorem pool_idx_sub1_eq {limbs : List (BitVec 64)} {off n i : BitVec 64}
    (_hlt58 : limbs.length < 2 ^ 58) (hoffLe : off.toNat + n.toNat ≤ limbs.length)
    (hi0 : 0 < i.toNat) (hle : i.toNat ≤ n.toNat) :
    ∃ (hidx : poolSub1Idx off i < limbs.length)
      (hik : i.toNat - 1 < ((limbs.drop off.toNat).take n.toNat).length),
      limbs[poolSub1Idx off i]'hidx = ((limbs.drop off.toNat).take n.toNat)[i.toNat - 1]'hik := by
  have hce : poolSub1Idx off i = off.toNat + (i.toNat - 1) := by unfold poolSub1Idx; omega
  have hik : i.toNat - 1 < ((limbs.drop off.toNat).take n.toNat).length := by
    simp only [List.length_take, List.length_drop]; omega
  refine ⟨by rw [hce]; omega, hik, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]; congr 1

private def PoolHdrInfo (st : PoolState) (h : BitVec 64) (z : Int) : Prop :=
  ∃ (hbound : h.toNat / 2 - 1 < st.limbs.length),
    ¬ isInlineInt z ∧
    h ≠ 0#64 ∧
    ((h >>> (1 : Nat)).toNat - 1) + 1 + biLimbs z ≤ st.len ∧
    1 ≤ biLimbs z ∧
    biLimbs z < biMaxLimbs ∧
    h = BitVec.ofNat 64 (2 * (((h >>> (1 : Nat)).toNat - 1) + 1)) ∧
    (h >>> (1 : Nat)) - 1#64 = BitVec.ofNat 64 ((h >>> (1 : Nat)).toNat - 1) ∧
    ((h >>> (1 : Nat)) - 1#64).toNat = (h >>> (1 : Nat)).toNat - 1 ∧
    h.toNat / 2 - 1 = (h >>> (1 : Nat)).toNat - 1 ∧
    st.limbs[h.toNat / 2 - 1]'hbound =
      BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) ∧
    (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) &&& 1#64) =
      BitVec.ofNat 64 (if z < 0 then 1 else 0) ∧
    (BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) >>> (1 : Nat)) =
      BitVec.ofNat 64 (biLimbs z) ∧
    limbsVal ((st.limbs.drop (((h >>> (1 : Nat)).toNat - 1) + 1)).take (biLimbs z)) = z.natAbs ∧
    st.limbs.getD (((h >>> (1 : Nat)).toNat - 1) + biLimbs z) 0#64 ≠ 0#64 ∧
    1 ≤ (h >>> (1 : Nat)).toNat ∧
    (st.limbs[h.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat = biLimbs z ∧
    ((st.limbs[h.toNat / 2 - 1]'hbound &&& 1#64) ≠ 0#64 → z < 0) ∧
    ((st.limbs[h.toNat / 2 - 1]'hbound &&& 1#64) = 0#64 → ¬ z < 0) ∧
    h.toNat / 2 ^ 1 = ((h >>> (1 : Nat)).toNat - 1) + 1

private theorem pool_hdr_info {st : PoolState} {h : BitVec 64} {z : Int}
    (hwf1 : st.len ≤ st.limbs.length) (hwf2 : st.limbs.length < 2 ^ 58)
    (hden : BigInt.Denotes st h z) (hev : (h &&& 1#64) = 0#64) : PoolHdrInfo st h z := by
  have hni : ¬ isInlineInt z := fun hi => by
    have := BigInt.Denotes.and1_eq_one_of_inline hden hi
    rw [hev] at this; exact absurd this (by decide)
  rcases hden with ⟨hi, _⟩ | ⟨_, hne, _, hlen, hn1, hnm, hbv, hhdr, hval, htop⟩
  · exact absurd hi hni
  · have ⟨hidxBv, hidxTN⟩ := bv64_idx_of_handle (idx := (h >>> (1 : Nat)).toNat - 1) (by omega) hbv
    have hmul : h.toNat / 2 - 1 = (h >>> (1 : Nat)).toNat - 1 := by
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hbound : h.toNat / 2 - 1 < st.limbs.length := by rw [hmul]; omega
    have hget : st.limbs[h.toNat / 2 - 1]'hbound =
        BitVec.ofNat 64 (2 * biLimbs z + if z < 0 then 1 else 0) := by
      rw [← C0Grind.list_getD_eq_getElem hbound (d := 0#64), hmul]; exact hhdr
    have ⟨hdecSgn, hdecLen⟩ := bv64_hdr_decode (neg := if z < 0 then 1 else 0) hnm
      (by split <;> decide)
    have hdiv1 : 1 ≤ (h >>> (1 : Nat)).toNat := by
      have h1 := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one, h1]
      omega
    have hlenTN : (st.limbs[h.toNat / 2 - 1]'hbound >>> (1 : Nat)).toNat = biLimbs z := by
      rw [hget, hdecLen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnm; omega)]
    have hnegOfNe : (st.limbs[h.toNat / 2 - 1]'hbound &&& 1#64) ≠ 0#64 → z < 0 := fun hne1 => by
      rw [hget, hdecSgn] at hne1
      by_cases hz : z < 0
      · exact hz
      · simp only [hz, ↓reduceIte] at hne1; exact absurd rfl hne1
    have hnnOfEq : (st.limbs[h.toNat / 2 - 1]'hbound &&& 1#64) = 0#64 → ¬ z < 0 :=
      fun heq1 hz => by
        rw [hget, hdecSgn] at heq1; simp only [hz, ↓reduceIte] at heq1
        exact absurd heq1 (by decide)
    have hdiv2 : h.toNat / 2 ^ 1 = ((h >>> (1 : Nat)).toNat - 1) + 1 := by
      have h1 := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
      rw [h1]; omega
    exact ⟨hbound, hni, hne, hlen, hn1, hnm, hbv, hidxBv, hidxTN, hmul, hget, hdecSgn, hdecLen,
      hval, htop, hdiv1, hlenTN, hnegOfNe, hnnOfEq, hdiv2⟩

private theorem sep_swap12_b2 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem cmp_box_in {C0 C1 C2 C3 C4 Limbs Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs ⋆ Scr ⋆ R) m) :
    (C0 ⋆ Limbs ⋆ (C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Scr ⋆ R)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (Scr ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_b2 C4 Limbs, sep_swap12_b2 C3 Limbs,
    sep_swap12_b2 C2 Limbs, sep_swap12_b2 C1 Limbs] at h0
  simpa only [sep_assoc] using h0

private theorem cmpInt64_eq_neg1 {za zb : Int} (hlt : za < zb) : cmpInt64 za zb = -1#64 := by
  unfold cmpInt64; simp only [hlt, ↓reduceIte]

private theorem cmpInt64_eq_pos1 {za zb : Int} (hgt : zb < za) : cmpInt64 za zb = 1#64 := by
  unfold cmpInt64
  have hnot : ¬ za < zb := by omega
  simp only [hnot, hgt, ↓reduceIte]

private theorem cmpLimbsFixed_step_eq {a b : List (BitVec 64)} {k : Nat}
    (ha : k < a.length) (hb : k < b.length)
    (hnlt : ¬ a[k] < b[k]) (hngt : ¬ b[k] < a[k]) :
    cmpLimbsFixed a b (k + 1) = cmpLimbsFixed a b k := by
  conv => lhs; unfold cmpLimbsFixed
  simp only [getElem!_pos a k ha, getElem!_pos b k hb, hnlt, hngt, ↓reduceIte]

private def CmpPoolMagInv (m : Mem 64) (aSlice bSlice : List (BitVec 64)) (n : Nat)
    (s : Tup Val [i64]) (m' : Mem 64) : Prop :=
  m' = m ∧ s.1.toNat ≤ n ∧ cmpLimbsFixed aSlice bSlice s.1.toNat = cmpLimbsFixed aSlice bSlice n

public section

theorem bi_cmp_pool_mag_wp (Γ : Env) :
    ∀ xs m Q X, biCmpPoolMagSpec xs m Q X → Func.wp Γ bi_cmp_pool_mag.body xs m Q X := by
  rintro ⟨limbsPtr, offA, offB, n, ⟨⟩⟩ m Q X ⟨limbs, R, hlt58, haLe, hbLe, hm, hQ⟩
  let aSlice := (limbs.drop offA.toNat).take n.toNat
  let bSlice := (limbs.drop offB.toNat).take n.toNat
  have haLen : aSlice.length = n.toNat := by
    simp only [aSlice, List.length_take, List.length_drop]; omega
  have hbLen : bSlice.length = n.toNat := by
    simp only [bSlice, List.length_take, List.length_drop]; omega
  obtain ⟨hm1, hz, hp1⟩ := cmpLimbsFixed_spec aSlice bSlice n.toNat (by omega) (by omega)
  have haTk : aSlice.take n.toNat = aSlice := List.take_of_length_le (by omega)
  have hbTk : bSlice.take n.toNat = bSlice := List.take_of_length_le (by omega)
  rw [haTk, hbTk] at hm1 hz hp1
  have hcases := cmpResult64_cases hm1 hz hp1
  dsimp only [Func.wp, bi_cmp_pool_mag, bi_cmp_pool_mag_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_loop_inv (CmpPoolMagInv m aSlice bSlice n.toNat) (fun (i, ()) _ => i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) m' hi ih => ?_)
    · fsteps
      ftactic => exact ⟨rfl, Nat.le_refl _, rfl⟩
    · ftactic =>
        rcases hi with ⟨rfl, hle, hcmp⟩
        dsimp only at hle hcmp
        sym =>
          fsteps
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              obtain ⟨hbA, hikA, hA⟩ := pool_idx_sub1_eq hlt58 haLe hi0 hle
              obtain ⟨hbB, hikB, hB⟩ := pool_idx_sub1_eq hlt58 hbLe hi0 hle
              have hc : (limbs[poolSub1Idx offA i]'hbA).toNat <
                  (limbs[poolSub1Idx offB i]'hbB).toNat := by assumption
              rw [hA, hB] at hc
              have hlt : aSlice[i.toNat - 1]'hikA < bSlice[i.toNat - 1]'hikB := BitVec.lt_def.mpr hc
              have hcf : cmpLimbsFixed aSlice bSlice i.toNat = -1 := by
                rw [← Nat.sub_add_cancel hi0]; unfold cmpLimbsFixed
                simp only [getElem!_pos aSlice (i.toNat - 1) hikA,
                  getElem!_pos bSlice (i.toNat - 1) hikB, hlt, ↓reduceIte]
              change Q (BitVec.signExtend 64 (-1 : BitVec 32), ()) _
              rw [show BitVec.signExtend 64 (-1 : BitVec 32) = -1#64 from by decide,
                hcases.1 (hcmp.symm.trans hcf)]
              exact hQ
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              obtain ⟨hbA, hikA, hA⟩ := pool_idx_sub1_eq hlt58 haLe hi0 hle
              obtain ⟨hbB, hikB, hB⟩ := pool_idx_sub1_eq hlt58 hbLe hi0 hle
              have hc : (limbs[poolSub1Idx offB i]'hbB).toNat <
                  (limbs[poolSub1Idx offA i]'hbA).toNat := by assumption
              rw [hA, hB] at hc
              have hgt : bSlice[i.toNat - 1]'hikB < aSlice[i.toNat - 1]'hikA := BitVec.lt_def.mpr hc
              have hnlt : ¬ aSlice[i.toNat - 1]'hikA < bSlice[i.toNat - 1]'hikB := fun h =>
                Nat.lt_asymm (BitVec.lt_def.mp hgt) (BitVec.lt_def.mp h)
              have hcf : cmpLimbsFixed aSlice bSlice i.toNat = 1 := by
                rw [← Nat.sub_add_cancel hi0]; unfold cmpLimbsFixed
                simp only [getElem!_pos aSlice (i.toNat - 1) hikA,
                  getElem!_pos bSlice (i.toNat - 1) hikB, hnlt, hgt, ↓reduceIte]
              change Q (1#64, ()) _; rw [hcases.2.1 (hcmp.symm.trans hcf)]; exact hQ
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
              have := i.isLt; clear hm1 hz hp1 hcases hcmp ih; omega
          · ftactic =>
              have hi0 : 0 < i.toNat := by assumption
              obtain ⟨hbA, hikA, hA⟩ := pool_idx_sub1_eq hlt58 haLe hi0 hle
              obtain ⟨hbB, hikB, hB⟩ := pool_idx_sub1_eq hlt58 hbLe hi0 hle
              have hsub : (i - 1).toNat = i.toNat - 1 := by
                rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
                have := i.isLt; clear hm1 hz hp1 hcases hcmp ih; omega
              have h1 : ¬ (limbs[poolSub1Idx offA i]'hbA).toNat <
                  (limbs[poolSub1Idx offB i]'hbB).toNat := by assumption
              have h2 : ¬ (limbs[poolSub1Idx offB i]'hbB).toNat <
                  (limbs[poolSub1Idx offA i]'hbA).toNat := by assumption
              rw [hA, hB] at h1 h2
              have hstep : cmpLimbsFixed aSlice bSlice i.toNat =
                  cmpLimbsFixed aSlice bSlice (i.toNat - 1) := by
                rw [← Nat.sub_add_cancel hi0]
                exact cmpLimbsFixed_step_eq hikA hikB
                  (fun h => h1 (BitVec.lt_def.mp h)) (fun h => h2 (BitVec.lt_def.mp h))
              refine ⟨rfl, ?_, ?_⟩
              · change (i - 1).toNat ≤ n.toNat; rw [hsub]; omega
              · change cmpLimbsFixed aSlice bSlice (i - 1).toNat =
                  cmpLimbsFixed aSlice bSlice n.toNat
                rw [hsub, ← hstep, hcmp]
          · ftactic =>
              have hi0 : i.toNat = 0 := Nat.eq_zero_of_not_pos (by assumption)
              have hc : cmpLimbsFixed aSlice bSlice n.toNat = 0 := by rw [← hcmp, hi0]; rfl
              change Q (0#64, ()) _; rw [hcases.2.2 hc]; exact hQ

/-! ## 9. `bi_cmp_wp` -/

theorem bi_cmp_wp (Γ : Env) (hMag : Γ.Has "bi_cmp_pool_mag" biCmpPoolMagSpec) :
    ∀ xs m Q X, biCmpSpec xs m Q X → Func.wp Γ bi_cmp.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, za, zb, R, hwf, hdenA, hdenB, hm, hQ⟩
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  unfold Func.wp bi_cmp bi_cmp_body
  wp_unfold
  constructor
  · intro hab
    have hzeq : za = zb := BigInt.Denotes.eq_unique hdenA (by rwa [← hab] at hdenB)
    subst hzeq; simpa [cmpInt64] using hQ
  · intro habNe
    refine wp_join_group (ts := []) (fun _ m' => m' = m ∧
        ¬ ((a &&& 1#64) ≠ 0#64 ∧ (b &&& 1#64) ≠ 0#64)) ?_ ?_
    · rintro _ ⟨⟩ m1 ⟨hm1, hNotBoth⟩
      subst m1
      dsimp only [Blocks.get_here]
      unfold BiPool.At BiPool.LimbsAt at hm
      have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
          (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
           cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
           cell64 (pool + 24#64) st.scratchPtr ⋆
           cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
           array64 st.scratchPtr st.scratch ⋆ R)) m :=
        cmp_box_in (by simpa only [sep_assoc] using hm)
      clear hm
      generalize hRcmp : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
        cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
        cell64 (pool + 24#64) st.scratchPtr ⋆
        cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
        array64 st.scratchPtr st.scratch ⋆ R) = Rcmp at hm0
      clear hRcmp
      sym =>
        fsteps
        · ftactic =>
              have haOdd : (a &&& 1#64) ≠ 0#64 := by c0_grind
              have hbEv : (b &&& 1#64) = 0#64 := by
                by_cases h : (b &&& 1#64) = 0#64
                · exact h
                · exact absurd ⟨haOdd, h⟩ hNotBoth
              have hiA : isInlineInt za := (BigInt.Denotes.inline_iff hdenA).mp haOdd
              obtain ⟨hboundB, hniB, _, _, _, _, _, _, _, _, _, _, _, _, _, _h1B, _,
                hnegB, hnnB, _⟩ := pool_hdr_info hwf1 hwf2 hdenB hbEv
              sym =>
                fsteps
                · ftactic =>
                    have hzbNeg := hnegB (by assumption)
                    unfold isInlineInt at hiA hniB
                    change Q (1#64, ()) m
                    rwa [cmpInt64_eq_pos1 (by omega)] at hQ
                · ftactic =>
                    have hzbNn := hnnB (by assumption)
                    unfold isInlineInt at hiA hniB
                    change Q (-1#64, ()) m
                    rwa [cmpInt64_eq_neg1 (by omega)] at hQ
        · ftactic =>
              have haEv : (a &&& 1#64) = 0#64 := by c0_grind
              have hbOdd : (b &&& 1#64) ≠ 0#64 := by c0_grind
              have hiB : isInlineInt zb := (BigInt.Denotes.inline_iff hdenB).mp hbOdd
              obtain ⟨hboundA, hniA, _, _, _, _, _, _, _, _, _, _, _, _, _, _h1A, _,
                hnegA, hnnA, _⟩ := pool_hdr_info hwf1 hwf2 hdenA haEv
              sym =>
                fsteps
                · ftactic =>
                    have hzaNeg := hnegA (by assumption)
                    unfold isInlineInt at hiB hniA
                    change Q (-1#64, ()) m
                    rwa [cmpInt64_eq_neg1 (by omega)] at hQ
                · ftactic =>
                    have hzaNn := hnnA (by assumption)
                    unfold isInlineInt at hiB hniA
                    change Q (1#64, ()) m
                    rwa [cmpInt64_eq_pos1 (by omega)] at hQ
        · ftactic =>
              have haEv : (a &&& 1#64) = 0#64 := by c0_grind
              have hbEv : (b &&& 1#64) = 0#64 := by c0_grind
              obtain ⟨hboundA, hniA, _, hlenA, _, _, _, _, hidxTNA, _, hgetA, hdecSgnA, _,
                hvalA, _, _h1A, hNaTN, hnegA, hnnA, _⟩ := pool_hdr_info hwf1 hwf2 hdenA haEv
              obtain ⟨hboundB, hniB, _, hlenB, _, _, _, _, hidxTNB, _, hgetB, hdecSgnB, _,
                hvalB, _, _h1B, hNbTN, _, _, _⟩ := pool_hdr_info hwf1 hwf2 hdenB hbEv
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hSgnNe : (st.limbs[poolHdrIdx a]'hboundA &&& 1#64) ≠
                        (st.limbs[poolHdrIdx b]'hboundB &&& 1#64) := by assumption
                    rw [hgetA, hgetB, hdecSgnA, hdecSgnB] at hSgnNe
                    sym =>
                      fsteps
                      · ftactic =>
                          have hzaNeg := hnegA (by assumption)
                          have hzbNn : ¬ zb < 0 := fun h => by
                            simp only [hzaNeg, h, ↓reduceIte] at hSgnNe; exact hSgnNe trivial
                          change Q (-1#64, ()) m; rwa [cmpInt64_eq_neg1 (by omega)] at hQ
                      · ftactic =>
                          have hzaNn := hnnA (by assumption)
                          have hzbNeg : zb < 0 := by
                            by_cases h : zb < 0
                            · exact h
                            · simp only [hzaNn, h, ↓reduceIte] at hSgnNe
                              exact absurd trivial hSgnNe
                          change Q (1#64, ()) m; rwa [cmpInt64_eq_pos1 (by omega)] at hQ
                · ftactic =>
                    have hSgnEq : (st.limbs[poolHdrIdx a]'hboundA &&& 1#64) =
                        (st.limbs[poolHdrIdx b]'hboundB &&& 1#64) := by assumption
                    rw [hgetA, hgetB, hdecSgnA, hdecSgnB] at hSgnEq
                    have hSameSgn : (za < 0) ↔ (zb < 0) := by
                      by_cases ha : za < 0 <;> by_cases hb : zb < 0 <;>
                        simp only [ha, hb, ↓reduceIte] at hSgnEq
                      · exact ⟨fun _ => hb, fun _ => ha⟩
                      · exact absurd hSgnEq (by decide)
                      · exact absurd hSgnEq (by decide)
                      · exact ⟨fun h => absurd h ha, fun h => absurd h hb⟩
                    refine wp_join_group (ts := [i64]) (fun mv m' => m' = m ∧
                        mv.1 = cmpResult64 za.natAbs zb.natAbs) ?_ ?_
                    · rintro _ ⟨mc, ⟨⟩⟩ m1 ⟨hm1, rfl⟩
                      subst m1
                      dsimp only [Blocks.get_here]; wp_unfold; constructor
                      · intro ha1
                        have hzaNeg := hnegA ha1
                        have hcmp := cmpInt64_of_same_sign hSameSgn
                        simp only [hzaNeg, ↓reduceIte] at hcmp
                        change Q (0#64 - cmpResult64 za.natAbs zb.natAbs, ()) m
                        rw [← hcmp]; exact hQ
                      · intro ha0
                        have hzaNn := hnnA ha0
                        have hcmp := cmpInt64_of_same_sign hSameSgn
                        simp only [hzaNn, ↓reduceIte] at hcmp
                        rw [← hcmp]; exact hQ
                    · intro J_out hJ_out
                      have hsh : ∀ (x : BitVec 64), x.toNat / 2 ^ 1 = (x >>> (1 : Nat)).toNat :=
                        fun x => by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                      sym =>
                        fsteps
                        · ftactic =>
                            have hlt' : (st.limbs[poolHdrIdx a]'hboundA).toNat / 2 ^ 1 <
                                (st.limbs[poolHdrIdx b]'hboundB).toNat / 2 ^ 1 := by assumption
                            rw [hsh, hsh, hNaTN, hNbTN] at hlt'
                            have hmagLt := promoted_mag_lt_of_limbs_lt hdenA hdenB hniA
                              hniB hlt'
                            refine ⟨rfl, ?_⟩
                            change -1#64 = cmpResult64 za.natAbs zb.natAbs
                            unfold cmpResult64; simp only [hmagLt, ↓reduceIte]
                        · ftactic =>
                            have hgt' : (st.limbs[poolHdrIdx b]'hboundB).toNat / 2 ^ 1 <
                                (st.limbs[poolHdrIdx a]'hboundA).toNat / 2 ^ 1 := by assumption
                            rw [hsh, hsh, hNaTN, hNbTN] at hgt'
                            have hmagGt := promoted_mag_lt_of_limbs_lt hdenB hdenA hniB
                              hniA hgt'
                            refine ⟨rfl, ?_⟩
                            change 1#64 = cmpResult64 za.natAbs zb.natAbs
                            unfold cmpResult64
                            have hnot : ¬ za.natAbs < zb.natAbs := by omega
                            simp only [hnot, hmagGt, ↓reduceIte]
                        · ftactic =>
                            have h1 : ¬ (st.limbs[poolHdrIdx a]'hboundA).toNat / 2 ^ 1 <
                                (st.limbs[poolHdrIdx b]'hboundB).toNat / 2 ^ 1 := by assumption
                            have h2 : ¬ (st.limbs[poolHdrIdx b]'hboundB).toNat / 2 ^ 1 <
                                (st.limbs[poolHdrIdx a]'hboundA).toNat / 2 ^ 1 := by assumption
                            rw [hsh, hsh, hNaTN, hNbTN] at h1 h2
                            have hLenEq : biLimbs za = biLimbs zb := by omega
                            refine wp_call_spec hMag ?_
                            dsimp only [vals, Arg.val]
                            have hoffA : (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat =
                                ((a >>> (1 : Nat)).toNat - 1) + 1 := by
                              rw [BitVec.toNat_add, hidxTNA, show (1#64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            have hoffB : (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat =
                                ((b >>> (1 : Nat)).toNat - 1) + 1 := by
                              rw [BitVec.toNat_add, hidxTNB, show (1#64).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            refine ⟨st.limbs, cell64 pool st.limbsPtr ⋆ Rcmp, hwf2,
                              by change (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat +
                                    (st.limbs[poolHdrIdx a]'hboundA >>> (1 : Nat)).toNat ≤
                                    st.limbs.length
                                 rw [hoffA, hNaTN]; omega,
                              by change (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat +
                                    (st.limbs[poolHdrIdx a]'hboundA >>> (1 : Nat)).toNat ≤
                                    st.limbs.length
                                 rw [hoffB, hNaTN, hLenEq]; omega,
                              by rw [sep_assoc, sep_swap12_b2 (cell64 pool st.limbsPtr)
                                   (array64 st.limbsPtr st.limbs)] at hm0
                                 exact hm0, ?_⟩
                            dsimp only [wp]; apply hJ
                            dsimp only [Blocks.get_here, wp, vals, Arg.val]
                            apply hJ_out
                            refine ⟨rfl, ?_⟩
                            change cmpResult64
                              (limbsVal ((st.limbs.drop (((a >>> (1 : Nat)) - 1#64) + 1#64).toNat)
                                |>.take (st.limbs[poolHdrIdx a]'hboundA >>> (1 : Nat)).toNat))
                              (limbsVal ((st.limbs.drop (((b >>> (1 : Nat)) - 1#64) + 1#64).toNat)
                                |>.take (st.limbs[poolHdrIdx a]'hboundA >>> (1 : Nat)).toNat)) =
                              cmpResult64 za.natAbs zb.natAbs
                            rw [hoffA, hoffB, hNaTN, hvalA, hLenEq, hvalB]
    · intro J hJ
      wp_unfold; constructor
      · intro haOdd; constructor
        · intro hbOdd
          have hiA : isInlineInt za := (BigInt.Denotes.inline_iff hdenA).mp haOdd
          have hiB : isInlineInt zb := (BigInt.Denotes.inline_iff hdenB).mp hbOdd
          rcases hdenA with ⟨_, rfl⟩ | ⟨hni, _⟩
          · rcases hdenB with ⟨_, rfl⟩ | ⟨hni, _⟩
            · have hzne : za ≠ zb := fun h => habNe (by rw [h])
              constructor
              · intro hlt
                have hzaLt := (encodeInline_xor_sign_lt hiA hiB).mp (of_decide_eq_true hlt)
                change Q (-1#64, ()) m; rwa [cmpInt64_eq_neg1 hzaLt] at hQ
              · intro hnlt
                have h1 := of_decide_eq_false hnlt
                have hnotLt : ¬ za < zb := fun h => h1 ((encodeInline_xor_sign_lt hiA hiB).mpr h)
                change Q (1#64, ()) m; rwa [cmpInt64_eq_pos1 (by omega)] at hQ
            · exact absurd hiB hni
          · exact absurd hiA hni
        · intro hb0; exact hJ () m ⟨rfl, fun ⟨_, hbOdd⟩ => absurd hb0 hbOdd⟩
      · intro ha0; exact hJ () m ⟨rfl, fun ⟨haOdd, _⟩ => absurd ha0 haOdd⟩

/-! ## 10. `bi_neg_wp` -/

private theorem neg_box_in {C0 C1 C2 C3 C4 Limbs Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs ⋆ Scr ⋆ R) m) :
    (C1 ⋆ C2 ⋆ Limbs ⋆ (C0 ⋆ C3 ⋆ C4 ⋆ Scr ⋆ R)) m := by
  have h0 : (C0 ⋆ (C1 ⋆ (C2 ⋆ (C3 ⋆ (C4 ⋆ (Limbs ⋆ (Scr ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_b2 C0 C1, sep_swap12_b2 C0 C2,
    sep_swap12_b2 C4 Limbs, sep_swap12_b2 C3 Limbs, sep_swap12_b2 C0 Limbs] at h0
  simpa only [sep_assoc] using h0

private theorem neg_box_out {C1 C2 Limbs C0 C3 C4 Scr R : Mem 64 → Prop} {m : Mem 64}
    (hm : (C1 ⋆ C2 ⋆ Limbs ⋆ (C0 ⋆ C3 ⋆ C4 ⋆ Scr ⋆ R)) m) :
    (((C0 ⋆ C1 ⋆ C2 ⋆ C3 ⋆ C4 ⋆ Limbs) ⋆ Scr) ⋆ R) m := by
  have h0 : (C1 ⋆ (C2 ⋆ (Limbs ⋆ (C0 ⋆ (C3 ⋆ (C4 ⋆ (Scr ⋆ R))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_b2 Limbs C0, sep_swap12_b2 C2 C0, sep_swap12_b2 C1 C0,
    sep_swap12_b2 Limbs C3, sep_swap12_b2 Limbs C4] at h0
  simpa only [sep_assoc] using h0

private theorem neg_copy_in {C1 C2 L0 L1 L2 R0 R1 Rbox : Mem 64 → Prop} {m : Mem 64}
    (hm : (C1 ⋆ C2 ⋆ ((L0 ⋆ L1 ⋆ L2) ⋆ (R0 ⋆ R1)) ⋆ Rbox) m) :
    (R0 ⋆ L1 ⋆ (C1 ⋆ C2 ⋆ L0 ⋆ L2 ⋆ R1 ⋆ Rbox)) m := by
  have h0 : (C1 ⋆ (C2 ⋆ (L0 ⋆ (L1 ⋆ (L2 ⋆ (R0 ⋆ (R1 ⋆ Rbox))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_b2 L2 R0, sep_swap12_b2 L1 R0, sep_swap12_b2 L0 R0,
    sep_swap12_b2 C2 R0, sep_swap12_b2 C1 R0,
    sep_swap12_b2 L0 L1, sep_swap12_b2 C2 L1, sep_swap12_b2 C1 L1] at h0
  simpa only [sep_assoc] using h0

private theorem neg_copy_out {R0 L1 C1 C2 L0 L2 R1 Rbox : Mem 64 → Prop} {m : Mem 64}
    (hm : (R0 ⋆ L1 ⋆ (C1 ⋆ C2 ⋆ L0 ⋆ L2 ⋆ R1 ⋆ Rbox)) m) :
    (C1 ⋆ C2 ⋆ ((L0 ⋆ L1 ⋆ L2) ⋆ R0 ⋆ R1) ⋆ Rbox) m := by
  have h0 : (R0 ⋆ (L1 ⋆ (C1 ⋆ (C2 ⋆ (L0 ⋆ (L2 ⋆ (R1 ⋆ Rbox))))))) m := by
    simpa only [sep_assoc] using hm
  rw [sep_swap12_b2 L1 C1, sep_swap12_b2 R0 C1,
    sep_swap12_b2 L1 C2, sep_swap12_b2 R0 C2,
    sep_swap12_b2 L1 L0, sep_swap12_b2 R0 L0,
    sep_swap12_b2 R0 L1, sep_swap12_b2 R0 L2] at h0
  simpa only [sep_assoc] using h0

private theorem bi_neg_pool_copy_denotes {st : PoolState} {za : Int} {idx : Nat}
    {limbs0 srcSlice limbs' : List (BitVec 64)}
    (hwf : st.Wf) (hfree : biLimbs za + 1 ≤ st.limbs.length - st.len)
    (hidx : idx + 1 + biLimbs za ≤ st.len) (hzaNe0 : za ≠ 0)
    (hn1 : 1 ≤ biLimbs za) (hnm : biLimbs za < biMaxLimbs)
    (hval : limbsVal ((st.limbs.drop (idx + 1)).take (biLimbs za)) = za.natAbs)
    (htop : st.limbs.getD (idx + biLimbs za) 0#64 ≠ 0#64)
    (hniNeg : ¬ isInlineInt (-za))
    (hlimbs0 : limbs0 = st.limbs.set st.len
      ((BitVec.ofNat 64 (biLimbs za) <<< 1#64) ||| (if za < 0 then 0#64 else 1#64)))
    (hsrcEq : srcSlice = (st.limbs.drop (idx + 1)).take (biLimbs za))
    (hlimbs' : limbs' =
      limbs0.take (st.len + 1) ++ srcSlice ++ limbs0.drop (st.len + 1 + biLimbs za)) :
    let st' : PoolState := { st with len := st.len + 1 + biLimbs za, limbs := limbs' }
    let res := (BitVec.ofNat 64 st.len + 1#64) <<< (1 : Nat)
    limbs'.length = st.limbs.length ∧ st'.Wf ∧ st.Extends st' ∧
    st'.len ≤ st.len + biLimbs za + 1 ∧ res ≠ 0#64 ∧ BigInt.Denotes st' res (-za) := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have h0Len : limbs0.length = st.limbs.length := by rw [hlimbs0, List.length_set]
  have hsrcLen : srcSlice.length = biLimbs za := by
    rw [hsrcEq, List.length_take, List.length_drop]; omega
  have h'Len : limbs'.length = st.limbs.length := by
    rw [hlimbs']; simp only [List.length_append, List.length_take, List.length_drop, h0Len, hsrcLen]
    omega
  have hl1 : (limbs0.take (st.len + 1)).length = st.len + 1 := by
    simp only [List.length_take, h0Len]; omega
  have hExtTake : limbs'.take st.len = st.limbs.take st.len := by
    rw [hlimbs', List.append_assoc, List.take_append_of_le_length (by omega),
      List.take_take, Nat.min_eq_left (by omega), hlimbs0]
    exact pool_set_extends_take (by omega)
  have ⟨hresEq, hresNe, hresEv, hresIdx⟩ := bv64_handle_of_idx (len := st.len) (by omega)
  have hblNeg : biLimbs (-za) = biLimbs za := biLimbs_neg za
  have hhdrGet : limbs'[st.len]'(by omega) =
      BitVec.ofNat 64 (2 * biLimbs (-za) + if -za < 0 then 1 else 0) := by
    have hg0 : limbs'[st.len]'(by omega) =
        ((BitVec.ofNat 64 (biLimbs za) <<< 1#64) ||| (if za < 0 then 0#64 else 1#64)) := by
      simp only [hlimbs', List.append_assoc]
      rw [List.getElem_append_left (by omega), List.getElem_take]
      simp only [hlimbs0, List.getElem_set_self]
    have hnegOr : (if za < 0 then (0#64 : BitVec 64) else 1#64) = 0#64 ∨
        (if za < 0 then (0#64 : BitVec 64) else 1#64) = 1#64 := by
      by_cases h : za < 0 <;> simp only [h, ↓reduceIte, true_or, or_true]
    rw [hg0, hblNeg, show (BitVec.ofNat 64 (biLimbs za) <<< 1#64) =
      (BitVec.ofNat 64 (biLimbs za) <<< (1 : Nat)) from rfl, bv64_shl1_or_neg hnm hnegOr]
    by_cases hneg : za < 0
    · simp only [hneg, show ¬ -za < 0 by omega, ↓reduceIte]; rfl
    · simp only [hneg, show -za < 0 by omega, ↓reduceIte]; rfl
  have hsl : (limbs'.drop (st.len + 1)).take (biLimbs (-za)) = srcSlice := by
    rw [hblNeg, hlimbs', List.append_assoc]
    have hd := List.drop_left (l₁ := limbs0.take (st.len + 1))
      (l₂ := srcSlice ++ limbs0.drop (st.len + 1 + biLimbs za))
    have ht := List.take_left (l₁ := srcSlice) (l₂ := limbs0.drop (st.len + 1 + biLimbs za))
    rw [hl1] at hd; rw [hsrcLen] at ht; rw [hd, ht]
  have htopGet : limbs'.getD (st.len + biLimbs (-za)) 0#64 ≠ 0#64 := by
    rw [hblNeg, C0Grind.list_getD_eq_getElem (by omega)]
    have hget' : limbs'[st.len + biLimbs za]'(by omega) = srcSlice[biLimbs za - 1]'(by omega) := by
      simp only [hlimbs', List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    have hgetSrc : srcSlice[biLimbs za - 1]'(by omega) = st.limbs[idx + biLimbs za]'(by omega) := by
      simp only [hsrcEq, List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [hget', hgetSrc, ← C0Grind.list_getD_eq_getElem (by omega) (d := 0#64)]
    exact htop
  dsimp only [PoolState.Wf, PoolState.Extends]
  refine ⟨h'Len, ⟨by omega, by omega, hwf3⟩,
    ⟨rfl, rfl, h'Len, rfl, by omega, hExtTake⟩,
    by omega, hresNe, Or.inr ⟨hniNeg, hresNe, hresEv,
      by dsimp only; rw [hresIdx, hblNeg]; omega,
      by rw [hblNeg]; exact hn1, by rw [hblNeg]; exact hnm, by rw [hresIdx]; exact hresEq,
      by dsimp only; rw [hresIdx, C0Grind.list_getD_eq_getElem (by omega)]; exact hhdrGet,
      by dsimp only; rw [hresIdx, hsl, hsrcEq, hval, Int.natAbs_neg],
      by dsimp only; rwa [hresIdx]⟩⟩

private theorem bi_neg_pool_copy_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {pool hdrLen newNeg idxBv : Val i64} {st : PoolState} {za : Int} {idx : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hfree : biLimbs za + 1 ≤ st.limbs.length - st.len)
    (hidx : idx + 1 + biLimbs za ≤ st.len)
    (hzaNe0 : za ≠ 0)
    (hn1 : 1 ≤ biLimbs za) (hnm : biLimbs za < biMaxLimbs)
    (hhdrLen : hdrLen = BitVec.ofNat 64 (biLimbs za))
    (hhdrLenNat : hdrLen.toNat = biLimbs za)
    (hnewNeg : newNeg = if za < 0 then 0#64 else 1#64)
    (hidxBv : idxBv = BitVec.ofNat 64 idx)
    (hidxTN : idxBv.toNat = idx)
    (hval : limbsVal ((st.limbs.drop (idx + 1)).take (biLimbs za)) = za.natAbs)
    (htop : st.limbs.getD (idx + biLimbs za) 0#64 ≠ 0#64)
    (hniNeg : ¬ isInlineInt (-za))
    (hm : (cell64 pool st.limbsPtr ⋆
      cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      cell64 (pool + 24#64) st.scratchPtr ⋆
      cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
      array64 st.limbsPtr st.limbs ⋆
      array64 st.scratchPtr st.scratch ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs za + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (-za) → (BiPool.At pool st' ⋆ R) m' →
      Q (res, ()) m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 8, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 16, ())) fun p =>
      Expr.load i64 (Arg.var p.fst) fun ld_1 =>
      Expr.let_ (Op.mk (OpCode.sub i64) (Arg.var ld_1, Arg.var ld, ())) fun p =>
      Expr.let_ (Op.mk (OpCode.add i64) (Arg.var hdrLen, Arg.imm 1, ())) fun p_1 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
        (Arg.var p.fst, Arg.var p_1.fst, ())) fun p =>
      Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ld, Arg.imm 8, ())) fun p =>
        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var st.limbsPtr, Arg.var p.fst, ())) fun p =>
        Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var hdrLen, Arg.imm 1, ())) fun p_2 =>
        Expr.let_ (Op.mk (OpCode.or i64) (Arg.var p_2.fst, Arg.var newNeg, ())) fun p_3 =>
        Expr.store (t := i64) (Arg.var p_3.fst) (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ld, Arg.imm 8, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var st.limbsPtr, Arg.var p.fst, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_4 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var p_4.fst, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var idxBv, Arg.imm 8, ())) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var st.limbsPtr, Arg.var p_5.fst, ())) fun p_6 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_6.fst, Arg.var p_7.fst, ())) fun p_8 =>
          Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var p.fst, Arg.var p_8.fst, Arg.var hdrLen, ()) fun _ =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p.fst, Arg.var hdrLen, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var pool, Arg.imm 8, ())) fun p_9 =>
          Expr.store (t := i64) (Arg.var p.fst) (Arg.var p_9.fst)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.imm 1, ())) fun p =>
            Expr.let_ (Op.mk (OpCode.shl i64) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
            Expr.ret (Arg.var p.fst, ()))))) m := by
  let n := biLimbs za
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  let R0 : Mem 64 → Prop :=
    cell64 pool st.limbsPtr ⋆
    cell64 (pool + 24#64) st.scratchPtr ⋆
    cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
    array64 st.scratchPtr st.scratch ⋆ R
  have hm0 : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
      cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
      array64 st.limbsPtr st.limbs ⋆ R0) m := neg_box_in hm
  clear hm
  generalize hR0_eq : R0 = R1 at hm0
  sym =>
    fsteps
    ftactic =>
        rename_i m1 pk0 hpk0 hpk0Len hm1
        have hpk0Eq : pk0 = st.limbs.set st.len
            ((BitVec.ofNat 64 n <<< 1#64) ||| (if za < 0 then 0#64 else 1#64)) := by
          rw [← hhdrLen, ← hnewNeg]; exact hpk0
        clear hpk0
        have hsp1 := array64_split2 st.limbsPtr pk0 (st.len + 1) (by omega)
        have hspL := array64_split3 st.limbsPtr (pk0.take (st.len + 1)) (idx + 1) n
          (by simp only [List.length_take, hpk0Len]; omega)
        have hspR := array64_split2 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)))
          (pk0.drop (st.len + 1)) n (by simp only [List.length_drop, hpk0Len]; omega)
        obtain ⟨srcSlice, hsrcDef⟩ : ∃ s, s = ((pk0.take (st.len + 1)).drop (idx + 1)).take n :=
          ⟨_, rfl⟩
        obtain ⟨dstSlice, hdstDef⟩ : ∃ s, s = (pk0.drop (st.len + 1)).take n := ⟨_, rfl⟩
        have hsrcEq : srcSlice = (st.limbs.drop (idx + 1)).take n := by
          rw [hsrcDef, hpk0Eq]
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop, List.length_set]; omega
          · intro i _ hi2
            simp only [List.length_take, List.length_drop] at hi2
            simp only [List.getElem_take, List.getElem_drop]
            exact List.getElem_set_ne (by omega : st.len ≠ idx + 1 + i) _
        have hsrcLen : srcSlice.length = n := by
          rw [hsrcEq, List.length_take, List.length_drop]; omega
        have hdstLen : dstSlice.length = n := by
          rw [hdstDef, List.length_take, List.length_drop, hpk0Len]; omega
        have hptrDst : st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64 =
            st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) :=
          bv64_ptr_add_mul8_one st.limbsPtr (by omega)
        have hptrSrc : st.limbsPtr + idxBv * 8#64 + 1#64 * 8#64 =
            st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1)) := by
          rw [hidxBv]; exact bv64_ptr_add_mul8_one st.limbsPtr (by omega)
        refine wp_call_spec hCopy ?_
        dsimp only [vals, Arg.val]
        refine ⟨dstSlice, srcSlice,
          cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          array64 st.limbsPtr ((pk0.take (st.len + 1)).take (idx + 1)) ⋆
          array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (idx + 1 + n)))
            ((pk0.take (st.len + 1)).drop (idx + 1 + n)) ⋆
          array64 (st.limbsPtr + BitVec.ofNat 64 (8 * (st.len + 1)) + BitVec.ofNat 64 (8 * n))
            ((pk0.drop (st.len + 1)).drop n) ⋆ R1,
          by rw [hhdrLenNat, hdstLen]; exact Nat.le_refl _,
          by rw [hhdrLenNat, hsrcLen]; exact Nat.le_refl _, ?_, ?_⟩
        · change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64) dstSlice ⋆
            array64 (st.limbsPtr + idxBv * 8#64 + 1#64 * 8#64) srcSlice ⋆ _) m1
          rw [hptrDst, hptrSrc]; rw [hsp1, hspL, hspR, ← hsrcDef, ← hdstDef] at hm1
          simpa only [sep_assoc] using neg_copy_in (by simpa only [sep_assoc] using hm1)
        · intro m2 hm2
          obtain ⟨limbs', hlimbs'Def⟩ :
              ∃ l, l = pk0.take (st.len + 1) ++ srcSlice ++ pk0.drop (st.len + 1 + n) := ⟨_, rfl⟩
          have hdstUpd : srcSlice.take n ++ dstSlice.drop n = srcSlice := by
            rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega),
              List.append_nil]
          have hm2Re : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
              cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
              array64 st.limbsPtr limbs' ⋆ R1) m2 := by
            change (array64 (st.limbsPtr + BitVec.ofNat 64 st.len * 8#64 + 1#64 * 8#64)
                (srcSlice.take hdrLen.toNat ++ dstSlice.drop hdrLen.toNat) ⋆
              array64 (st.limbsPtr + idxBv * 8#64 + 1#64 * 8#64) srcSlice ⋆ _) m2 at hm2
            rw [hhdrLenNat, hptrDst, hptrSrc, hdstUpd,
              bv64_ptr_add_off8 st.limbsPtr (by omega) (by omega), List.drop_drop] at hm2
            have hjn := array64_join3 st.limbsPtr (pk0.take (st.len + 1)) srcSlice
              (pk0.drop (st.len + 1 + n)) (st.len + 1) n
              (by simp only [List.length_take, hpk0Len]; omega) hsrcLen
            rw [← hsrcDef] at hspL
            have hm2' := neg_copy_out (by simpa only [sep_assoc] using hm2)
            rwa [← hspL, hjn, ← hlimbs'Def] at hm2'
          clear hm2 hm1 hm0 hsp1 hspL hspR hsrcDef hdstDef hptrDst hptrSrc hdstUpd
          sym =>
            fsteps
            ftactic =>
              rename_i m3 hm3
              have hlenBv : BitVec.ofNat 64 st.len + 1#64 + hdrLen =
                  BitVec.ofNat 64 (st.len + 1 + n) := by
                rw [hhdrLen]; exact bv64_add_one_add (by omega) (by omega)
              have ⟨hlimbs'Len, hwf', hExt, hlen', hresNe, hden'⟩ :=
                bi_neg_pool_copy_denotes hwf hfree hidx hzaNe0 hn1 hnm hval htop hniNeg
                  hpk0Eq hsrcEq hlimbs'Def
              apply hQ ((BitVec.ofNat 64 st.len + 1#64) <<< 1#64)
                { st with len := st.len + 1 + n, limbs := limbs' } m3 hwf' hExt hlen' hresNe hden'
              rw [← hR0_eq] at hm3
              dsimp only [R0] at hm3
              unfold BiPool.At BiPool.LimbsAt; dsimp only
              rw [hlimbs'Len, ← hlenBv]
              exact neg_box_out (by simpa only [sep_assoc] using hm3)

private theorem bi_neg_min_check_wp {Γ : Env}
    {pool hdrLen newNeg idxBv : Val i64} {st : PoolState} {za : Int} {idx : Nat}
    {R Rlimbs : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont []}
    (hwf : st.Wf) (hidx : idx + 1 + biLimbs za ≤ st.len)
    (hn1 : 1 ≤ biLimbs za) (hni : ¬ isInlineInt za)
    (hhdrLen : hdrLen = BitVec.ofNat 64 (biLimbs za))
    (hhdrLenNat : hdrLen.toNat = biLimbs za)
    (hnewNeg : newNeg = if za < 0 then 0#64 else 1#64)
    (hidxTN : idxBv.toNat = idx)
    (hval : limbsVal ((st.limbs.drop (idx + 1)).take (biLimbs za)) = za.natAbs)
    (hm : (array64 st.limbsPtr st.limbs ⋆ Rlimbs) m)
    (hm_orig : (BiPool.At pool st ⋆ R) m)
    (hQ : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + biLimbs za + 1 →
      res ≠ 0#64 → BigInt.Denotes st' res (-za) → (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m')
    (hJ : ∀ xs m', m' = m ∧ ¬ isInlineInt (-za) → J xs m') :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var hdrLen, Arg.imm 1, ())) fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var newNeg, Arg.imm 1, ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var idxBv, Arg.imm 1, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p.fst, Arg.imm 8, ())) fun p =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var st.limbsPtr, Arg.var p.fst, ())) fun p =>
          Expr.load i64 (Arg.var p.fst) fun ld =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var ld, Arg.imm 4611686018427387904, ())) fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 9223372036854775809, ()))
            (Expr.jump J ()))
          (Expr.jump J ()))
        (Expr.jump J ())) m := by
  have hwf1 := hwf.1; have hwf2 := hwf.2.1
  have hb1 : idx + 1 < st.limbs.length := by omega
  have hsl1 : (st.limbs.drop (idx + 1)).take 1 = [st.limbs[idx + 1]'hb1] := by
    rw [List.drop_eq_getElem_cons hb1, List.take_succ_cons, List.take_zero]
  have hblMin : za = 4611686018427387904 → biLimbs za = 1 := fun h => by
    rw [h]; unfold biLimbs; exact limbLenNat_eq_one_of_pos_lt (by omega) (by omega)
  sym =>
    fsteps
    · ftactic =>
        have hnEq1 : hdrLen = 1#64 := by assumption
        have hnn1 : newNeg = 1#64 := by assumption
        have hlimbB : st.limbs[idx + 1]'hb1 = 0x4000000000000000#64 := by
          have : st.limbs[idxBv.toNat + 1]'(by omega) = 0x4000000000000000#64 := by assumption
          simpa only [hidxTN] using this
        have hnVal : biLimbs za = 1 := by rw [← hhdrLenNat, hnEq1]; rfl
        have hzaNn : ¬ za < 0 := fun h => by
          rw [hnewNeg] at hnn1; simp only [h, ↓reduceIte] at hnn1; exact absurd hnn1 (by decide)
        rw [hnVal, hsl1, limbsVal_singleton, hlimbB] at hval
        have hzaEq : za = 4611686018427387904 := by
          rw [show (0x4000000000000000#64).toNat = 4611686018427387904 by decide] at hval; omega
        have hminInl : isInlineInt (-za) := by unfold isInlineInt; omega
        change Q (0x8000000000000001#64, ()) m
        rw [← encodeInline_min, show (-4611686018427387904 : Int) = -za by omega]
        exact hQ (encodeInline (-za)) st m hwf (PoolState.Extends.refl st) (by omega)
          (encodeInline_ne_zero _) (Or.inl ⟨hminInl, rfl⟩) hm_orig
    · ftactic =>
        have hne : st.limbs[idx + 1]'hb1 ≠ 0x4000000000000000#64 := by
          have : st.limbs[idxBv.toNat + 1]'(by omega) ≠ 0x4000000000000000#64 := by assumption
          simpa only [hidxTN] using this
        refine ⟨rfl, fun hnegI => ?_⟩
        unfold isInlineInt at hni hnegI
        have hzaEq : za = 4611686018427387904 := by omega
        have hbl1 := hblMin hzaEq
        have hval' : (st.limbs[idx + 1]'hb1).toNat = za.natAbs := by
          rwa [hbl1, hsl1, limbsVal_singleton] at hval
        exact hne (BitVec.eq_of_toNat_eq (by rw [hval', hzaEq]; decide))
    · ftactic =>
        have hne : newNeg ≠ 1#64 := by assumption
        rw [hnewNeg] at hne
        refine ⟨rfl, fun hnegI => ?_⟩
        unfold isInlineInt at hni hnegI
        have hzaNn : ¬ za < 0 := by omega
        simp only [hzaNn, ↓reduceIte] at hne; exact hne rfl
    · ftactic =>
        have hne : hdrLen ≠ 1#64 := by assumption
        rw [hhdrLen] at hne
        refine ⟨rfl, fun hnegI => ?_⟩
        unfold isInlineInt at hni hnegI
        have hbl1 : biLimbs za = 1 := hblMin (by omega)
        rw [hbl1] at hne; exact hne rfl

theorem bi_neg_wp (Γ : Env)
    (hMag1 : Γ.Has "bi_from_mag1" biFromMag1Spec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, biNegSpec xs m Q X → Func.wp Γ bi_neg.body xs m Q X := by
  rintro ⟨pool, a, ⟨⟩⟩ m Q X ⟨st, za, R, hwf, hden, hfree, hm, hQ⟩
  unfold PoolState.freeLimbs at hfree
  have hwf1 := hwf.1; have hwf2 := hwf.2.1; have hwf3 := hwf.2.2
  have hm_orig := hm
  dsimp only [Func.wp, bi_neg, bi_neg_body]
  sym =>
    fsteps
    · ftactic =>
        have haOdd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hmin : a = 0x8000000000000001#64 := by assumption
        have hi : isInlineInt za := (BigInt.Denotes.inline_iff hden).mp haOdd
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hzaMin : za = -4611686018427387904 := by
            have h1 : encodeInline za = encodeInline (-4611686018427387904) := by
              rw [encodeInline_min]; exact hmin
            exact encodeInline_inj hi (by unfold isInlineInt; omega) h1
          have hbl : biLimbs za = 1 := by
            rw [hzaMin]; unfold biLimbs
            exact limbLenNat_eq_one_of_pos_lt (by omega) (by omega)
          refine wp_call_spec hMag1 ?_
          dsimp only [vals, Arg.val]
          refine ⟨st, array64 st.scratchPtr st.scratch ⋆ R, hwf, Or.inl rfl,
            by unfold PoolState.freeLimbs; omega,
            by unfold BiPool.At at hm_orig; simpa only [sep_assoc] using hm_orig, ?_⟩
          dsimp only
          intro res st' m' hwf' hExt hlen' hscr' hne' hden' hm'
          have hzEq : (if (0#64 : BitVec 64) = 0#64 then
              ((4611686018427387904 : BitVec 64).toNat : Int)
              else -((4611686018427387904 : BitVec 64).toNat : Int)) = -za := by
            simp only [hzaMin,
              show (4611686018427387904 : BitVec 64).toNat = 4611686018427387904 from by decide,
              ↓reduceIte]; omega
          have hden'' : BigInt.Denotes st' res (-za) := by
            have : BigInt.Denotes st' res (if (0#64 : BitVec 64) = 0#64 then
                ((4611686018427387904 : BitVec 64).toNat : Int)
                else -((4611686018427387904 : BitVec 64).toNat : Int)) := hden'
            rwa [hzEq] at this
          dsimp only [wp]
          refine hQ res st' m' hwf' hExt (by omega) hne' hden'' ?_
          unfold BiPool.At; rw [hExt.2.1, hscr']; simpa only [sep_assoc] using hm'
        · exact absurd hi hni
    · ftactic =>
        have haOdd : (a &&& 1#64) ≠ 0#64 := by c0_grind
        have hnotMin : a ≠ 0x8000000000000001#64 := by assumption
        have hi : isInlineInt za := (BigInt.Denotes.inline_iff hden).mp haOdd
        rcases hden with ⟨_, rfl⟩ | ⟨hni, _⟩
        · have hneMin : za ≠ -4611686018427387904 := fun h => by
            apply hnotMin; rw [h]; exact encodeInline_min
          have hniNeg : isInlineInt (-za) := by unfold isInlineInt at hi ⊢; omega
          have henc := encodeInline_neg hi hneMin
          change Q (2#64 - encodeInline za, ()) m
          rw [henc]
          exact hQ (encodeInline (-za)) st m hwf (PoolState.Extends.refl st) (by omega)
            (encodeInline_ne_zero _) (Or.inl ⟨hniNeg, rfl⟩) hm_orig
        · exact absurd hi hni
    · ftactic =>
        have haEv : (a &&& 1#64) = 0#64 := by c0_grind
        obtain ⟨hbound, hni, _, hlen, hn1, hnm, _, hidxBv, hidxTN, hmul, hget, hdecSgn, hdecLen,
          hval, htop, _, hnbv, _, _, ha1⟩ := pool_hdr_info hwf1 hwf2 hden haEv
        let idx := (a >>> (1 : Nat)).toNat - 1
        have hnewNeg : ((st.limbs[a.toNat / 2 - 1]'hbound &&& 1#64)
            ^^^ 1#64) = if za < 0 then 0#64 else 1#64 := by
          rw [hget, hdecSgn]; by_cases h : za < 0 <;> simp only [h, ↓reduceIte] <;> decide
        have hIdx0 : poolRawIdx a = idx := by unfold poolRawIdx; omega
        have hIdx1 : poolRawIdx1 a = idx + 1 := by unfold poolRawIdx1; omega
        have hB0 : poolRawIdx a < st.limbs.length := by rw [hIdx0]; omega
        have hB1 : poolRawIdx1 a < st.limbs.length := by rw [hIdx1]; omega
        have hEl0 : st.limbs[poolRawIdx a]'hB0 = st.limbs[poolHdrIdx a]'hbound := by congr 1
        have hEl1 : st.limbs[poolRawIdx1 a]'hB1 = st.limbs[idx + 1]'(by omega) := by
          congr 1
        have hm0 : (cell64 pool st.limbsPtr ⋆ array64 st.limbsPtr st.limbs ⋆
            (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
             cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
             cell64 (pool + 24#64) st.scratchPtr ⋆
             cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
             array64 st.scratchPtr st.scratch ⋆ R)) m := by
          unfold BiPool.At BiPool.LimbsAt at hm
          exact cmp_box_in (by simpa only [sep_assoc] using hm)
        clear hm
        generalize hRneg : (cell64 (pool + 8#64) (BitVec.ofNat 64 st.len) ⋆
          cell64 (pool + 16#64) (BitVec.ofNat 64 st.limbs.length) ⋆
          cell64 (pool + 24#64) st.scratchPtr ⋆
          cell64 (pool + 32#64) (BitVec.ofNat 64 st.scratch.length) ⋆
          array64 st.scratchPtr st.scratch ⋆ R) = Rneg at hm0
        clear hRneg
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ ¬ isInlineInt (-za)) ?_ ?_
            · rintro _ ⟨⟩ m1 ⟨hm1, hniNeg⟩
              subst m1
              dsimp only [Blocks.get_here]
              have hmU := hm_orig
              unfold BiPool.At BiPool.LimbsAt at hmU
              exact bi_neg_pool_copy_wp hCopy hwf hfree hlen
                (fun h0 => by rw [h0] at hni; exact hni isInlineInt_zero) hn1 hnm
                (by rw [hget, hdecLen]) hnbv hnewNeg hidxBv hidxTN hval htop hniNeg
                (by simpa only [sep_assoc] using hmU) hQ
            · intro J hJ
              rw [sep_assoc, sep_swap12_b2 (cell64 pool st.limbsPtr)
                (array64 st.limbsPtr st.limbs)] at hm0
              exact bi_neg_min_check_wp hwf hlen hn1 hni (by rw [hget, hdecLen]) hnbv
                hnewNeg hidxTN hval hm0 hm_orig hQ hJ

end

end LeanQbe.T.Std.BigNum.Proofs
