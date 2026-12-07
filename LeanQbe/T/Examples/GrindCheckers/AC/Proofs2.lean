/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.AC.Proofs1
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `GrindCheckers.AC.Proofs2`: FrameCalc WP proofs for `ac_scan_hyps`, `ac_build_framed`,
`ac_check_mode0`, and `ac_step_mode1`

Verifies (`set_option framecalc.check true`, `<= std3`) the mid-level procedures of `ac_module`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.GrindCheckers.AC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC

/-! ## 1. Pure Helpers -/

private theorem idx32_nat2 (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
  omega

private theorem idx32_bv2 (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  bv_omega

private theorem idx32_add_bv2 (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  bv_omega

private theorem idx32_add3_bv2 (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by
  bv_omega

public theorem getElem_eq_idx2 {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

public theorem bv_setWidth64_toNat2 (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

private theorem take_set_self_snoc2 {α : Type} (xs : List α) (w : Nat) (v : α)
    (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self hw, Option.toList_some,
    List.take_set_of_le (Nat.le_refl _)]

private theorem slice32_snoc2 (xs : List (BitVec 32)) (off i : Nat)
    (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := by
  simp only [slice32]
  rw [List.take_add_one]
  have hlt : i < (xs.drop off).length := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]

private theorem scanHypsRel_bounds {ps : List (BitVec 32)} (hpsLt : ps.length < 4294967296)
    {pos0 posEnd : Nat} {offsL : List (BitVec 32)}
    (hscan : ScanHypsRel ps pos0 posEnd offsL) :
    ∀ k (hk : k < offsL.length),
      ∃ hl : offsL[k].toNat < ps.length,
        ∃ hr : offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat < ps.length,
          offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat + 1 +
            ps[offsL[k].toNat + 1 + ps[offsL[k].toNat].toNat].toNat ≤ ps.length := by
  induction hscan with
  | nil => intro k hk; simp at hk
  | @snoc pos offs0 _ hl hr hend ih =>
    intro k hk
    have hkCases : k < offs0.length ∨ k = offs0.length := by simp at hk; omega
    rcases hkCases with hkLt | rfl
    · rw [List.getElem_append_left hkLt]
      exact ih k hkLt
    · have hget : (offs0 ++ [BitVec.ofNat 32 pos])[offs0.length] = BitVec.ofNat 32 pos := by simp
      have hbv : (BitVec.ofNat 32 pos).toNat = pos := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl hpsLt)]
      simp only [hget, hbv]
      exact ⟨hl, hr, hend⟩

public theorem ptr_b_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + cap * 4#64 = work + BitVec.ofNat 64 (4 * cap.toNat) := by
  bv_omega

public theorem ptr_tmp_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + 2#64 * cap * 4#64 = work + BitVec.ofNat 64 (8 * cap.toNat) := by
  bv_omega

public theorem ptr_offs_eq (work cap : BitVec 64) (_h : cap.toNat < 2 ^ 58) :
    work + 3#64 * cap * 4#64 = work + BitVec.ofNat 64 (12 * cap.toNat) := by
  bv_omega

/-! ## 2. `ac_scan_hyps` & `ac_build_framed` WP Proofs -/

/-- `ac_scan_hyps` satisfies `scanHypsSpec`. -/
public theorem ac_scan_hyps_wp (Γ : Env) :
    ∀ xs m Q X, scanHypsSpec xs m Q X → Func.wp Γ ac_scan_hyps_body xs m Q X := by
  rintro ⟨prob, pwords, pos, nHyps, offs, cap, ⟨⟩⟩ mem Q X
    ⟨ps, os, R, hm, hpwords, hcap, hpsLt, hosLt, hQ⟩
  unfold Func.wp ac_scan_hyps_body
  sym =>
    fsteps_nogrp
    · tactic =>
        exact hQ 0#64 os mem rfl (Or.inl rfl) hm (fun h => absurd h (by decide))
    · ftactic =>
        have hnCap : nHyps.toNat ≤ os.length := by omega
        refine wp_loop_inv (ts := [i64, i64])
          (fun (posCur, k, ()) ml => ∃ os' : List (BitVec 32),
            os'.length = os.length ∧
            k.toNat ≤ nHyps.toNat ∧
            ScanHypsRel ps pos.toNat posCur.toNat (os'.take k.toNat) ∧
            (array (t := i32) prob ps ⋆ array (t := i32) offs os' ⋆ R) ml)
          (fun (_, k, ()) _ => nHyps.toNat - k.toNat)
          (fun J hJ => ?_) (fun J (posCur, k, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨os, rfl, Nat.zero_le _, ScanHypsRel.nil, hm⟩
        · rcases hi with ⟨os', hol, hkLe, hscan, hml⟩
          sym =>
            fsteps
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => exact hQ 0#64 os' ml hol (Or.inl rfl) hml (fun h => absurd h (by decide))
            · tactic => bv_omega
            · tactic =>
                rename_i hkLt hposLt hlenLNe hposRLt hlenRNe mm pk hpkeq hpk hmem
                have hposNat : posCur.toNat < ps.length := by omega
                have hpos60 : posCur.toNat < 2 ^ 60 := by omega
                have hk60 : k.toNat < 2 ^ 60 := by omega
                simp only [idx32_nat2 _ hpos60, idx32_bv2 _ hk60]
                  at hlenLNe hposRLt hlenRNe hc hpkeq
                have hrNat : posCur.toNat + 1 + ps[posCur.toNat].toNat < ps.length := by
                  have := BitVec.isLt ps[posCur.toNat]
                  have h1 : (posCur.toNat + (1 : BitVec 64).toNat + ps[posCur.toNat].toNat) %
                        2 ^ 64 =
                      posCur.toNat + 1 + ps[posCur.toNat].toNat :=
                    Nat.mod_eq_of_lt (by change _ + 1 + _ < _; omega)
                  rw [h1] at hposRLt; omega
                have hrNatIdx : (posCur.toNat + 1 + ps[posCur.toNat].toNat) % 2 ^ 64 *
                    (4 % 2 ^ 64) % 2 ^ 64 / 4 = posCur.toNat + 1 + ps[posCur.toNat].toNat := by
                  omega
                simp only [hrNatIdx] at hc
                have hendNat : posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
                    ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat ≤ ps.length := by
                  have := BitVec.isLt ps[posCur.toNat]
                  have := BitVec.isLt ps[posCur.toNat + 1 + ps[posCur.toNat].toNat]
                  have h2 : (posCur.toNat + (1 : BitVec 64).toNat + ps[posCur.toNat].toNat +
                        (1 : BitVec 64).toNat +
                        ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat) % 2 ^ 64 =
                      posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
                        ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat :=
                    Nat.mod_eq_of_lt (by change _ + 1 + _ + 1 + _ < _; omega)
                  rw [h2] at hc; omega
                have hposR_toNat : (posCur + 1#64 + BitVec.setWidth 64 ps[posCur.toNat]).toNat =
                    posCur.toNat + 1 + ps[posCur.toNat].toNat := by
                  have := BitVec.isLt ps[posCur.toNat]
                  rw [BitVec.toNat_add, BitVec.toNat_add, bv_setWidth64_toNat2]
                  simp only [BitVec.toNat_ofNat]; omega
                have hrIdx :
                    ((posCur + 1#64 + BitVec.setWidth 64 ps[posCur.toNat]) * 4#64).toNat / 4 =
                    posCur.toNat + 1 + ps[posCur.toNat].toNat := by
                  rw [BitVec.toNat_mul, hposR_toNat]; simp only [BitVec.toNat_ofNat]; omega
                have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                have hsw32 : posCur.setWidth 32 = BitVec.ofNat 32 posCur.toNat := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                have hrIdx2 :
                    ((posCur + 1#64 +
                      BitVec.setWidth 64
                        (ps[(posCur * 4#64).toNat / 4]'(by rw [idx32_bv2 _ hpos60]; omega))) *
                      4#64).toNat / 4 =
                    posCur.toNat + 1 + ps[posCur.toNat].toNat := by
                  rw [getElem_eq_idx2 ps _ hposNat (idx32_bv2 _ hpos60)]
                  exact hrIdx
                refine ⟨pk, by omega, by omega, ?_, by framecalc⟩
                rw [hk1, hpkeq, take_set_self_snoc2 _ _ _ (by omega), hsw32]
                rw [getElem_eq_idx2 ps _ hrNat hrIdx2]
                rw [getElem_eq_idx2 ps _ hposNat (idx32_bv2 _ hpos60)]
                have hnextEq :
                    (posCur + 1 + BitVec.setWidth 64 ps[posCur.toNat] + 1 +
                      BitVec.setWidth 64 ps[posCur.toNat + 1 + ps[posCur.toNat].toNat]).toNat =
                    posCur.toNat + 1 + ps[posCur.toNat].toNat + 1 +
                      ps[posCur.toNat + 1 + ps[posCur.toNat].toNat].toNat := by
                  have := BitVec.isLt ps[posCur.toNat]
                  have := BitVec.isLt ps[posCur.toNat + 1 + ps[posCur.toNat].toNat]
                  change ((posCur + 1#64 + BitVec.setWidth 64 ps[posCur.toNat]) + 1#64 +
                    BitVec.setWidth 64 ps[posCur.toNat + 1 + ps[posCur.toNat].toNat]).toNat = _
                  rw [BitVec.toNat_add, BitVec.toNat_add, hposR_toNat, bv_setWidth64_toNat2]
                  simp only [BitVec.toNat_ofNat]; omega
                rw [hnextEq]
                exact ScanHypsRel.snoc hscan hposNat hrNat hendNat
            · tactic =>
                have hkEq : k.toNat = nHyps.toNat := by omega
                exact hQ 1#64 os' ml hol (Or.inr rfl) hml
                  (fun _ => ⟨hnCap, posCur.toNat, hkEq ▸ hscan⟩)

/-- `ac_build_framed` satisfies `buildFramedSpec`. -/
public theorem ac_build_framed_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec) :
    ∀ xs m Q X, buildFramedSpec xs m Q X → Func.wp Γ ac_build_framed_body xs m Q X := by
  rintro ⟨prob, patPos, cert, cpos, out, cap, ⟨⟩⟩ mem Q X
    ⟨ps, cs, os, R, hm, hpatLt, hpatEndD, hc3, hcEndD, hcap, hfp, hfc, hfo, hQ⟩
  have hpatEnd : patPos.toNat + 1 + ps[patPos.toNat].toNat ≤ ps.length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpatLt] at hpatEndD
    exact hpatEndD
  have hcEnd :
      cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat ≤ cs.length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hcEndD
    exact hcEndD
  unfold Func.wp ac_build_framed_body
  sym =>
    fsteps_nogrp
    · tactic => exact hQ _ os mem rfl hm (fun h => absurd rfl h)
    · ftactic =>
        have hc2_60 : cpos.toNat + 2 < 2 ^ 60 := by omega
        have hc3_60 : cpos.toNat + 3 < 2 ^ 60 := by omega
        let preLen := cs[cpos.toNat + 2].toNat
        let sufLen := cs[cpos.toNat + 3].toNat
        have hc2Idx : ((cpos + 2#64) * 4#64).toNat / 4 = cpos.toNat + 2 :=
          idx32_add_bv2 cpos 2#64 hc2_60
        have hc3Idx : ((cpos + 3#64) * 4#64).toNat / 4 = cpos.toNat + 3 :=
          idx32_add_bv2 cpos 3#64 hc3_60
        have hc2NatIdx : (cpos.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            cpos.toNat + 2 := by omega
        have hc3NatIdx : (cpos.toNat + 3) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            cpos.toNat + 3 := by omega
        have hpreCap : preLen ≤ cap.toNat := by
          rw [getElem_eq_idx2 cs _ (by omega) hc2NatIdx] at hc
          have := BitVec.isLt cs[cpos.toNat + 2]
          omega
        refine wp_loop_inv (ts := [i64])
          (fun (i, ()) ml1 => ∃ os1 : List (BitVec 32),
            os1.length = os.length ∧
            i.toNat ≤ preLen ∧
            os1.take i.toNat = slice32 cs (cpos.toNat + 4) i.toNat ∧
            (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
              array (t := i32) out os1 ⋆ R) ml1)
          (fun (i, ()) _ => preLen - i.toNat)
          (fun J1 hJ1 => ?_) (fun J1 (i, ()) ml1 hi1 ih1 => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨os, rfl, Nat.zero_le _, by simp [slice32], hm⟩
        · rcases hi1 with ⟨os1, hol1, hile1, htk1, hml1⟩
          sym =>
            fsteps_nogrp
            · tactic =>
                rw [getElem_eq_idx2 cs _ (by omega) hc2NatIdx] at hc
                have := BitVec.isLt cs[cpos.toNat + 2]
                bv_omega
            · tactic =>
                rename_i mm pk hpkeq hpk hmem
                rw [getElem_eq_idx2 cs _ (by omega) hc2NatIdx] at hc
                have := BitVec.isLt cs[cpos.toNat + 2]
                have hiLtPre : i.toNat < preLen := by omega
                have hi60 : i.toNat < 2 ^ 60 := by omega
                have hci60 : cpos.toNat + 4 + i.toNat < 2 ^ 60 := by omega
                have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                simp only [idx32_bv2 _ hi60] at hpkeq
                have hc4iIdx : ((cpos + 4#64 + i) * 4#64).toNat / 4 =
                    cpos.toNat + 4 + i.toNat :=
                  idx32_add3_bv2 cpos 4#64 i hci60
                rw [getElem_eq_idx2 cs _ (by omega) hc4iIdx] at hpkeq
                refine ⟨pk, by omega, by omega, ?_, by framecalc⟩
                rw [hi1, hpkeq, take_set_self_snoc2 _ _ _ (by omega), htk1,
                  slice32_snoc2 _ _ _ (by omega)]
            · ftactic =>
                dsimp only [Blocks.get_here]
                rw [getElem_eq_idx2 cs _ (by omega) hc2NatIdx] at hc
                have := BitVec.isLt cs[cpos.toNat + 2]
                have hiEq : i.toNat = preLen := by omega
                have hpat60 : patPos.toNat < 2 ^ 60 := by omega
                have hpIdx : (patPos * 4#64).toNat / 4 = patPos.toNat := idx32_bv2 _ hpat60
                sym =>
                  fcall hFlat
                  rename_i w os2 ml2 hol2 hwRes
                  fsteps_nogrp
                  · tactic =>
                      exact hQ _ os2 ml2 (hol2.trans hol1) (by framecalc) (fun h => absurd rfl h)
                  · tactic =>
                      exact hQ _ os2 ml2 (hol2.trans hol1) (by framecalc) (fun h => absurd rfl h)
                  · ftactic =>
                      obtain ⟨patVars, hwGt, hwLe, hflatRun, hos2Tk⟩ :=
                        hwRes ‹¬ w = 18446744073709551615#64›
                      rw [getElem_eq_idx2 cs _ (by omega) hc2Idx, bv_setWidth64_toNat2]
                        at hwGt hos2Tk
                      have hsufCap : sufLen ≤ cap.toNat - w.toNat := by
                        rw [getElem_eq_idx2 cs _ (by omega) hc3NatIdx] at hc
                        have := BitVec.isLt cs[cpos.toNat + 3]
                        omega
                      have hpatIdx : (patPos + 1).toNat = patPos.toNat + 1 := by bv_omega
                      rw [hpatIdx, getElem_eq_idx2 ps _ hpatLt hpIdx, bv_setWidth64_toNat2]
                        at hflatRun
                      have hexprFlat : ExprFlattensAt ps patPos.toNat patVars :=
                        ⟨hpatLt, hpatEnd, hflatRun⟩
                      refine wp_loop_inv (ts := [i64])
                        (fun (j, ()) ml3 => ∃ os3 : List (BitVec 32),
                          os3.length = os.length ∧
                          j.toNat ≤ sufLen ∧
                          os3.take (w.toNat + j.toNat) =
                            slice32 cs (cpos.toNat + 4) preLen ++ patVars ++
                              slice32 cs (cpos.toNat + 4 + preLen) j.toNat ∧
                          (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
                            array (t := i32) out os3 ⋆ R) ml3)
                        (fun (j, ()) _ => sufLen - j.toNat)
                        (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml3 hi2 ih2 => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            refine ⟨os2, hol2.trans hol1, Nat.zero_le _, ?_, by framecalc⟩
                            change os2.take w.toNat =
                              slice32 cs (cpos.toNat + 4) preLen ++ patVars ++ []
                            have htk1' : os1.take preLen = slice32 cs (cpos.toNat + 4) preLen := by
                              rw [← hiEq]; exact htk1
                            dsimp only [preLen] at htk1'
                            rw [List.append_nil, hos2Tk, htk1']
                      · rcases hi2 with ⟨os3, hol3, hjle, htk3, hml3⟩
                        sym =>
                          fsteps
                          · tactic =>
                              rw [getElem_eq_idx2 cs _ (by omega) hc3NatIdx] at hc
                              have := BitVec.isLt cs[cpos.toNat + 3]
                              bv_omega
                          · tactic =>
                              rename_i mm pk hpkeq hpk hmem
                              rw [getElem_eq_idx2 cs _ (by omega) hc3NatIdx] at hc
                              have := BitVec.isLt cs[cpos.toNat + 3]
                              have hjLtSuf : j.toNat < sufLen := by omega
                              have hwj60 : w.toNat + j.toNat < 2 ^ 60 := by omega
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                              simp only [idx32_add_bv2 _ _ hwj60] at hpkeq
                              have hcSufIdx2 :
                                  ((cpos + 4#64 +
                                    BitVec.setWidth 64
                                      (cs[((cpos + 2#64) * 4#64).toNat / 4]'(by
                                        rw [hc2Idx]; omega)) +
                                    j) * 4#64).toNat / 4 =
                                  cpos.toNat + 4 + preLen + j.toNat := by
                                rw [getElem_eq_idx2 cs _ (by omega) hc2Idx]
                                have hsum :
                                    (cpos + 4#64 + BitVec.setWidth 64 cs[cpos.toNat + 2] +
                                      j).toNat =
                                    cpos.toNat + 4 + preLen + j.toNat := by
                                  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
                                    bv_setWidth64_toNat2]
                                  simp only [BitVec.toNat_ofNat]; omega
                                rw [BitVec.toNat_mul, hsum]; simp only [BitVec.toNat_ofNat]; omega
                              rw [getElem_eq_idx2 cs _ (by omega) hcSufIdx2] at hpkeq
                              refine ⟨pk, by omega, by omega, ?_, by framecalc⟩
                              rw [hj1,
                                show w.toNat + (j.toNat + 1) = (w.toNat + j.toNat) + 1 by omega,
                                hpkeq, take_set_self_snoc2 _ _ _ (by omega), htk3,
                                slice32_snoc2 _ _ _ (by omega), List.append_assoc]
                          · tactic =>
                              rw [getElem_eq_idx2 cs _ (by omega) hc3NatIdx] at hc
                              have := BitVec.isLt cs[cpos.toNat + 3]
                              have hjEq : j.toNat = sufLen := by omega
                              have hwsNat :
                                  (w + BitVec.setWidth 64
                                    (cs[((cpos + 3#64) * 4#64).toNat / 4]'(by
                                      rw [hc3Idx]; omega))).toNat =
                                  w.toNat + sufLen := by
                                rw [getElem_eq_idx2 cs _ (by omega) hc3Idx, BitVec.toNat_add,
                                  bv_setWidth64_toNat2, Nat.mod_eq_of_lt (by omega)]
                              refine hQ _ os3 ml3 hol3 hml3 fun _ =>
                                ⟨patVars, by omega, by omega, hexprFlat, ?_⟩
                              have hg2 : (cs.getD (cpos.toNat + 2) 0#32).toNat = preLen := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                                rfl
                              have hg3 : (cs.getD (cpos.toNat + 3) 0#32).toNat = sufLen := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                                rfl
                              rw [hwsNat, hg2, hg3, ← hjEq]
                              exact htk3

/-! ## 3. `ac_check_mode0`, `ac_step_mode1`, & `ac_check_mode1` WP Proofs -/

/-- `ac_check_mode0` satisfies `mode0Spec`. -/
public theorem ac_check_mode0_wp (Γ : Env)
    (hFlat : Γ.Has "ac_flatten_rpn" flattenRpnSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, mode0Spec xs m Q X → Func.wp Γ ac_check_mode0_body xs m Q X := by
  rintro ⟨prob, pwords, flags, work, cap, ⟨⟩⟩ mem Q X
    ⟨ps, s0, s1, s2, s3, R, hm, hpwords, hps5, hpsLt, hs0, hs1, hs2, hs3, hcapLt,
      hp0, hp1, hp2, hp3, hQ⟩
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt] at hm
  have herr : ∀ (a' b' t' : List (BitVec 32)) (m' : Mem 64),
      a'.length = cap.toNat → b'.length = cap.toNat → t'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) work a' ⋆
        array (t := i32) (work + cap * 4#64) b' ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3 ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro a' b' t' m' ha hb ht hm'
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' s3 m' ha hb ht hs3 (Or.inl rfl) hm' (fun h => absurd h (by decide))
  unfold Func.wp ac_check_mode0_body
  sym =>
    fsteps
    · tactic => exact herr s0 s1 s2 mem hs0 hs1 hs2 hm
    · tactic => exact herr s0 s1 s2 mem hs0 hs1 hs2 hm
    · tactic => exact herr s0 s1 s2 mem hs0 hs1 hs2 hm
    · tactic => exact herr s0 s1 s2 mem hs0 hs1 hs2 hm
    · ftactic =>
        have hposR_lt : 5 + ps[4].toNat < ps.length := by
          have := BitVec.isLt ps[4]
          have h5 : ((5 : BitVec 64).toNat + ps[16 / 4].toNat) % 2 ^ 64 = 5 + ps[4].toNat := by
            change (5 + ps[4].toNat) % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
          have h1 := ‹¬ pwords.toNat ≤ ((5 : BitVec 64).toNat + ps[16 / 4].toNat) % 2 ^ 64›
          rw [h5] at h1; omega
        have hrhsNatIdx : (5 + ps[4].toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            5 + ps[4].toNat := by omega
        have hendB_le : 5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat ≤ ps.length := by
          have := BitVec.isLt ps[4]
          have := BitVec.isLt ps[5 + ps[4].toNat]
          have h2 := hc
          simp only [hrhsNatIdx] at h2
          have hm64 : ((5 : BitVec 64).toNat + ps[16 / 4].toNat + (1 : BitVec 64).toNat +
                ps[5 + ps[4].toNat].toNat) % 2 ^ 64 =
              5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat := by
            change (5 + ps[4].toNat + 1 + ps[5 + ps[4].toNat].toNat) % 2 ^ 64 = _
            exact Nat.mod_eq_of_lt (by omega)
          rw [hm64] at h2; omega
        sym =>
          fcall hFlat
          rename_i na a1 ml1 ha1 hnaRes
          fsteps
          · tactic => exact herr a1 s1 s2 ml1 (ha1.trans hs0) hs1 hs2 (by framecalc)
          · fcall hFlat
            rename_i nb b1 ml2 hb1 hnbRes
            fsteps
            · tactic => exact herr a1 b1 s2 ml2 (ha1.trans hs0) (hb1.trans hs1) hs2 (by framecalc)
            · ftactic =>
                obtain ⟨va, hnaGt, hnaLe, hflA, ha1Tk⟩ := hnaRes ‹¬ na = 18446744073709551615#64›
                obtain ⟨vb, hnbGt, hnbLe, hflB, hb1Tk⟩ := hnbRes hc
                change a1.take na.toNat = va at ha1Tk
                change b1.take nb.toNat = vb at hb1Tk
                sym =>
                  fcall hNorm
                  rename_i na2 a2 t1 ml3 ha2 ht1 hna2Ge hna2Le hnA
                  fsteps
                  fcall hNorm
                  rename_i nb2 b2 t2 ml4 hb2 ht2 hnb2Ge hnb2Le hnB
                  fsteps
                  fcall hSeqEq
                  rename_i rEq hr01 hrEq
                  fsteps
                  tactic =>
                    have hmFinal : (array (t := i32) prob ps ⋆
                        array (t := i32) work a2 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) b2 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) t2 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) s3 ⋆ R) ml4 := by
                      rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt]
                      framecalc
                    refine hQ rEq a2 b2 t2 s3 ml4 (ha2.trans (ha1.trans hs0))
                      (hb2.trans (hb1.trans hs1)) (ht2.trans (ht1.trans hs2)) hs3 hr01 hmFinal
                      (fun hr1 => ?_)
                    have heqSeq := hrEq hr1
                    have hrhsPos : (5#64 + BitVec.setWidth 64 ps[4]).toNat = 5 + ps[4].toNat := by
                      have := BitVec.isLt ps[4]
                      rw [BitVec.toNat_add, bv_setWidth64_toNat2]; simp only [BitVec.toNat_ofNat]
                      omega
                    have hrhsIdx :
                        ((5#64 + BitVec.setWidth 64 ps[4]) * 4#64).toNat / 4 =
                        5 + ps[4].toNat := by
                      rw [BitVec.toNat_mul, hrhsPos]; simp only [BitVec.toNat_ofNat]; omega
                    have hflA' : ExprFlattensAt ps 4 va := by
                      refine ⟨by omega, by omega, ?_⟩
                      change rpnFlatRun (slice32 ps 5 (BitVec.setWidth 64 ps[4]).toNat) = _ at hflA
                      rw [bv_setWidth64_toNat2] at hflA
                      exact hflA
                    have hflB' : ExprFlattensAt ps (5 + ps[4].toNat) vb := by
                      refine ⟨hposR_lt, hendB_le, ?_⟩
                      have hp1Pos : ((5 : BitVec 64) + BitVec.setWidth 64 ps[16 / 4] + 1).toNat =
                          5 + ps[4].toNat + 1 := by
                        have := BitVec.isLt ps[4]
                        change ((5#64 + BitVec.setWidth 64 ps[4]) + 1#64).toNat = _
                        rw [BitVec.toNat_add, hrhsPos]; simp only [BitVec.toNat_ofNat]; omega
                      rw [hp1Pos, getElem_eq_idx2 ps _ hposR_lt hrhsIdx, bv_setWidth64_toNat2]
                        at hflB
                      exact hflB
                    rw [ha1Tk] at hnA
                    rw [hb1Tk] at hnB
                    have hp0g : ps[0]?.getD 0#32 = BitVec.ofNat 32 acMagic := by simp [hp0]
                    have hp1g : ps[1]?.getD 1#32 = 0#32 := by simp [hp1]
                    exact ⟨hps5, hp0g, hp1g, flags, va, vb,
                      a2.take na2.toNat, b2.take nb2.toNat, hp2, hp3, hflA', ⟨by omega, hflB'⟩,
                      hnA, hnB, heqSeq⟩

/-- `ac_step_mode1` satisfies `stepMode1Spec`. -/
public theorem ac_step_mode1_wp (Γ : Env)
    (hBuild : Γ.Has "ac_build_framed" buildFramedSpec)
    (hNorm : Γ.Has "ac_norm_seq" normSeqSpec)
    (hSeqEq : Γ.Has "ac_seq_eq" seqEqSpec) :
    ∀ xs m Q X, stepMode1Spec xs m Q X → Func.wp Γ ac_step_mode1_body xs m Q X := by
  rintro ⟨prob, cert, cpos, work, cap, curLen, ⟨⟩⟩ mem Q X
    ⟨ps, cs, curL, candL, tmpL, offsL, startPos, endPos, R, hm,
      hps5, hpsLt, hcsLt, hcurL, hcandL, htmpL, hoffsL, hcapLt,
      hcurGe, hcurLe, hnHypsLe, hscanRel, hcpos3, hcEndD, hQ⟩
  have hcEnd :
      cpos.toNat + 4 + cs[cpos.toNat + 2].toNat + cs[cpos.toNat + 3].toNat ≤ cs.length := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hcEndD
    exact hcEndD
  rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
    ← ptr_offs_eq work cap hcapLt] at hm
  have herr : ∀ (a' b' t' : List (BitVec 32)) (m' : Mem 64),
      a'.length = cap.toNat → b'.length = cap.toNat → t'.length = cap.toNat →
      (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
        array (t := i32) work a' ⋆
        array (t := i32) (work + cap * 4#64) b' ⋆
        array (t := i32) (work + 2#64 * cap * 4#64) t' ⋆
        array (t := i32) (work + 3#64 * cap * 4#64) offsL ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro a' b' t' m' ha hb ht hm'
    rw [ptr_b_eq work cap hcapLt, ptr_tmp_eq work cap hcapLt, ptr_offs_eq work cap hcapLt] at hm'
    exact hQ 0#64 a' b' t' m' ha hb ht hm' (fun h => absurd rfl h)
  have hps2Get : ps.getD 2 0#32 = ps[2] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hps3Get : ps.getD 3 0#32 = ps[3] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [hps3Get] at hnHypsLe hscanRel
  have hscanBounds := scanHypsRel_bounds hpsLt hscanRel
  unfold Func.wp ac_step_mode1_body
  sym =>
    fsteps
    · tactic => exact herr curL candL tmpL mem hcurL hcandL htmpL hm
    · tactic => exact herr curL candL tmpL mem hcurL hcandL htmpL hm
    · ftactic =>
        have hc0Idx : (cpos * 4#64).toNat / 4 = cpos.toNat := by
          have hcpos60 : cpos.toNat < 2 ^ 60 := by omega
          exact idx32_bv2 _ hcpos60
        have hc0NatIdx : cpos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cpos.toNat := by omega
        have hhypLt :=
          ‹¬ ps[12 / 4].toNat % 2 ^ 64 ≤
            cs[cpos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64›
        rw [getElem_eq_idx2 cs _ (by omega) hc0NatIdx] at hhypLt
        change ¬ ps[3].toNat % 2 ^ 64 ≤ cs[cpos.toNat].toNat % 2 ^ 64 at hhypLt
        let hypIdx := cs[cpos.toNat].toNat
        have hhypNat : hypIdx < ps[3].toNat := by
          have := BitVec.isLt cs[cpos.toNat]
          have := BitVec.isLt ps[3]
          dsimp only [hypIdx]; omega
        have hhypTk : hypIdx < (offsL.take ps[3].toNat).length := by simp; omega
        obtain ⟨hlTk, hrTk, hendTk⟩ := hscanBounds hypIdx hhypTk
        have htkElem : (offsL.take ps[3].toNat)[hypIdx] = offsL[hypIdx]'(by omega) :=
          List.getElem_take
        simp only [htkElem] at hlTk hrTk hendTk
        have heqOElem :
            offsL[BitVec.toNat (cs[(cpos * 4#64).toNat / 4]'(by rw [hc0Idx]; omega))]'(by
              rw [getElem_eq_idx2 cs _ (by omega) hc0Idx]; omega) =
            offsL[hypIdx]'(by omega) := by
          apply getElem_eq_idx2
          rw [getElem_eq_idx2 cs _ (by omega) hc0Idx]
        have hlRaw :
            (offsL[BitVec.toNat (cs[(cpos * 4#64).toNat / 4]'(by rw [hc0Idx]; omega))]'(by
              rw [getElem_eq_idx2 cs _ (by omega) hc0Idx]; omega)).toNat < ps.length := by
          rw [heqOElem]; exact hlTk
        let lPos := (offsL[hypIdx]'(by omega)).toNat
        let rPos := lPos + 1 + ps[lPos].toNat
        let pat0 : BitVec 64 := BitVec.setWidth 64
          (offsL[BitVec.toNat (cs[(cpos * 4#64).toNat / 4]'(by rw [hc0Idx]; omega))]'(by
            rw [getElem_eq_idx2 cs _ (by omega) hc0Idx]; omega))
        have hpat0Nat : pat0.toNat = lPos := by
          dsimp only [pat0, lPos]; rw [bv_setWidth64_toNat2, heqOElem]
        have hlLtD : pat0.toNat < ps.length := by rw [hpat0Nat]; exact hlTk
        have hlEndD : pat0.toNat + 1 + (ps.getD pat0.toNat 0#32).toNat ≤ ps.length := by
          rw [hpat0Nat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlTk]
          exact Nat.le_of_lt hrTk
        let pat1 : BitVec 64 := pat0 + 1 + BitVec.setWidth 64
          (ps[(offsL[BitVec.toNat (cs[(cpos * 4#64).toNat / 4]'(by rw [hc0Idx]; omega))]'(by
            rw [getElem_eq_idx2 cs _ (by omega) hc0Idx]; omega)).toNat]'(hlRaw))
        have hpat1Nat : pat1.toNat = rPos := by
          dsimp only [pat1, pat0, rPos, lPos]
          simp only [heqOElem]
          have := BitVec.isLt (offsL[hypIdx]'(by omega))
          have := BitVec.isLt ps[offsL[hypIdx].toNat]
          change ((BitVec.setWidth 64 (offsL[hypIdx]'(by omega)) + 1#64) +
            BitVec.setWidth 64 ps[offsL[hypIdx].toNat]).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_add, bv_setWidth64_toNat2, bv_setWidth64_toNat2]
          simp only [BitVec.toNat_ofNat]; omega
        have hrLtD : pat1.toNat < ps.length := by rw [hpat1Nat]; exact hrTk
        have hrEndD : pat1.toNat + 1 + (ps.getD pat1.toNat 0#32).toNat ≤ ps.length := by
          rw [hpat1Nat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrTk]
          exact hendTk
        let preSlice := slice32 cs (cpos.toNat + 4) (cs.getD (cpos.toNat + 2) 0#32).toNat
        let sufSlice := slice32 cs
          (cpos.toNat + 4 + (cs.getD (cpos.toNat + 2) 0#32).toNat)
          (cs.getD (cpos.toNat + 3) 0#32).toNat
        sym =>
          fsteps
          · fcall hBuild
            rename_i clen1 cand1 ml1 hcand1 hbuildPat
            fsteps_nogrp
            · tactic =>
                exact herr curL cand1 tmpL ml1 hcurL (hcand1.trans hcandL) htmpL (by framecalc)
            · fcall hNorm
              rename_i clen2 cand2 tmp2 ml2 hcand2 htmp2 _ _ hcandNorm
              fsteps
              fcall hSeqEq
              rename_i rEq1 hrEq01 hrSeqEq
              fsteps_nogrp
              · tactic =>
                  exact herr curL cand2 tmp2 ml2 hcurL (hcand2.trans (hcand1.trans hcandL))
                    (htmp2.trans htmpL) (by framecalc)
              · fcall hBuild
                rename_i curNext1 cur2 ml3 hcur2 hbuildRep
                fsteps_nogrp
                · tactic =>
                    exact herr cur2 cand2 tmp2 ml3 (hcur2.trans hcurL)
                      (hcand2.trans (hcand1.trans hcandL)) (htmp2.trans htmpL) (by framecalc)
                · fcall hNorm
                  rename_i curNext2 cur3 tmp3 ml4 hcur3 htmp3 hcnGe hcnLe hnextNorm
                  fsteps
                  tactic =>
                    have hmOut : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
                        array (t := i32) work cur3 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) cand2 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmp3 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offsL ⋆
                        R) ml4 := by
                      rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
                        ← ptr_offs_eq work cap hcapLt]
                      framecalc
                    refine hQ curNext2 cur3 cand2 tmp3 ml4 (hcur3.trans (hcur2.trans hcurL))
                      (hcand2.trans (hcand1.trans hcandL)) (htmp3.trans (htmp2.trans htmpL))
                      hmOut fun _ => ?_
                    obtain ⟨patVars, _, _, hpatFlat, hcand1Tk⟩ := hbuildPat (by assumption)
                    obtain ⟨repVars, _, hcn1Cap, hrepFlat, hcur2Tk⟩ := hbuildRep (by assumption)
                    refine ⟨hcnGe, by omega, fun cur0 hch => ?_⟩
                    have hrEq1_one : rEq1 = 1#64 := by
                      have hne0 : ¬ rEq1 = 0 := by assumption
                      rcases hrEq01 with rfl | rfl
                      · exact absurd rfl hne0
                      · rfl
                    have hseqEq := hrSeqEq hrEq1_one
                    rw [hcand1Tk] at hcandNorm
                    rw [hcur2Tk] at hnextNorm
                    change ExprFlattensAt ps pat0.toNat patVars at hpatFlat
                    rw [hpat0Nat] at hpatFlat
                    change ExprFlattensAt ps pat1.toNat repVars at hrepFlat
                    rw [hpat1Nat] at hrepFlat
                    have hlPosEq : (offsL.take ps[3].toNat)[hypIdx].toNat = lPos :=
                      congrArg BitVec.toNat htkElem
                    have hrPosEq :
                        (offsL.take ps[3].toNat)[hypIdx].toNat + 1 +
                          (ps[(offsL.take ps[3].toNat)[hypIdx].toNat]'(by
                            rw [hlPosEq]; exact hlTk)).toNat = rPos := by
                      rw [getElem_eq_idx2 ps _ hlTk hlPosEq, hlPosEq]
                    rw [hps2Get, hps3Get] at hch ⊢
                    exact ChainStepsRel.step hch hypIdx hhypTk (by rw [hlPosEq]; exact hlTk)
                      0 (by decide) preSlice patVars repVars sufSlice
                      (cand2.take clen2.toNat) (cur3.take curNext2.toNat)
                      (by simp only [↓reduceIte]; rw [hlPosEq]; exact hpatFlat)
                      (by simp only [↓reduceIte]; rw [hrPosEq]; exact hrepFlat)
                      hcandNorm hseqEq hnextNorm
          · fcall hBuild
            rename_i clen1 cand1 ml1 hcand1 hbuildPat
            fsteps_nogrp
            · tactic =>
                exact herr curL cand1 tmpL ml1 hcurL (hcand1.trans hcandL) htmpL (by framecalc)
            · fcall hNorm
              rename_i clen2 cand2 tmp2 ml2 hcand2 htmp2 _ _ hcandNorm
              fsteps
              fcall hSeqEq
              rename_i rEq1 hrEq01 hrSeqEq
              fsteps_nogrp
              · tactic =>
                  exact herr curL cand2 tmp2 ml2 hcurL (hcand2.trans (hcand1.trans hcandL))
                    (htmp2.trans htmpL) (by framecalc)
              · fcall hBuild
                rename_i curNext1 cur2 ml3 hcur2 hbuildRep
                fsteps_nogrp
                · tactic =>
                    exact herr cur2 cand2 tmp2 ml3 (hcur2.trans hcurL)
                      (hcand2.trans (hcand1.trans hcandL)) (htmp2.trans htmpL) (by framecalc)
                · fcall hNorm
                  rename_i curNext2 cur3 tmp3 ml4 hcur3 htmp3 hcnGe hcnLe hnextNorm
                  fsteps
                  tactic =>
                    have hmOut : (array (t := i32) prob ps ⋆ array (t := i32) cert cs ⋆
                        array (t := i32) work cur3 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (4 * cap.toNat)) cand2 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (8 * cap.toNat)) tmp3 ⋆
                        array (t := i32) (work + BitVec.ofNat 64 (12 * cap.toNat)) offsL ⋆
                        R) ml4 := by
                      rw [← ptr_b_eq work cap hcapLt, ← ptr_tmp_eq work cap hcapLt,
                        ← ptr_offs_eq work cap hcapLt]
                      framecalc
                    refine hQ curNext2 cur3 cand2 tmp3 ml4 (hcur3.trans (hcur2.trans hcurL))
                      (hcand2.trans (hcand1.trans hcandL)) (htmp3.trans (htmp2.trans htmpL))
                      hmOut fun _ => ?_
                    obtain ⟨patVars, _, _, hpatFlat, hcand1Tk⟩ := hbuildPat (by assumption)
                    obtain ⟨repVars, _, hcn1Cap, hrepFlat, hcur2Tk⟩ := hbuildRep (by assumption)
                    refine ⟨hcnGe, by omega, fun cur0 hch => ?_⟩
                    have hrEq1_one : rEq1 = 1#64 := by
                      have hne0 : ¬ rEq1 = 0 := by assumption
                      rcases hrEq01 with rfl | rfl
                      · exact absurd rfl hne0
                      · rfl
                    have hseqEq := hrSeqEq hrEq1_one
                    rw [hcand1Tk] at hcandNorm
                    rw [hcur2Tk] at hnextNorm
                    change ExprFlattensAt ps pat1.toNat patVars at hpatFlat
                    rw [hpat1Nat] at hpatFlat
                    change ExprFlattensAt ps pat0.toNat repVars at hrepFlat
                    rw [hpat0Nat] at hrepFlat
                    have hlPosEq : (offsL.take ps[3].toNat)[hypIdx].toNat = lPos :=
                      congrArg BitVec.toNat htkElem
                    have hrPosEq :
                        (offsL.take ps[3].toNat)[hypIdx].toNat + 1 +
                          (ps[(offsL.take ps[3].toNat)[hypIdx].toNat]'(by
                            rw [hlPosEq]; exact hlTk)).toNat = rPos := by
                      rw [getElem_eq_idx2 ps _ hlTk hlPosEq, hlPosEq]
                    rw [hps2Get, hps3Get] at hch ⊢
                    exact ChainStepsRel.step hch hypIdx hhypTk (by rw [hlPosEq]; exact hlTk)
                      1 (by decide) preSlice patVars repVars sufSlice
                      (cand2.take clen2.toNat) (cur3.take curNext2.toNat)
                      (by simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [hrPosEq]; exact hpatFlat)
                      (by simp only [Nat.reduceEqDiff, ↓reduceIte]; rw [hlPosEq]; exact hrepFlat)
                      hcandNorm hseqEq hnextNorm

end LeanQbe.T.Examples.GrindCheckers.AC
