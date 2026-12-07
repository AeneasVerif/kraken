/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Sym.Program
public import LeanQbe.T.Examples.Vibesat.Sym.TheoryProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Vibesat.Sym.Proofs1`: FrameCalc WP Proofs for `VSB1` Leaf & Clause-Check Primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for:
`vsb1_copy_u32`, `vsb1_zero_u32`, `vsb1_reset_perm`, `vsb1_scan_clauses`, `vsb1_check_ord`,
`vsb1_load_gen_perm`, `vsb1_check_bijective`, `vsb1_check_untouched`, and `vsb1_check_subsumed`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Sym

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Vibesat.Xor

/-! ## 1. Pure Indexing & List Update Helpers -/

public theorem idx32_nat (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
  omega

public theorem idx32_bv (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  bv_omega

public theorem idx32_add_bv (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  bv_omega

public theorem idx32_add3_bv (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by
  bv_omega

public theorem getElem_eq_idx {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

public theorem bv_setWidth64_toNat (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_toNat_mod64 (x : BitVec 32) :
    x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

public theorem take_set_self_snoc {α : Type} (xs : List α) (w : Nat) (v : α)
    (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self hw, Option.toList_some,
    List.take_set_of_le (Nat.le_refl _)]

public theorem drop_set_of_lt {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
    (xs.set w v).drop i = xs.drop i := by
  induction xs generalizing w i with
  | nil => simp
  | cons _ rest ih =>
    cases i with
    | zero => omega
    | succ i =>
      cases w with
      | zero => simp
      | succ w => simp [ih w i (by omega)]

public theorem getD_set_self {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

public theorem getD_set_ne {α : Type} (xs : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem getElem_eq_getD_u32 (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    xs[i] = xs.getD i 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public theorem getElem_idx_eq_getD (xs : List (BitVec 32)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) :
    xs[a] = xs.getD b 0#32 := by
  rw [getElem_eq_idx xs ha hb h, getElem_eq_getD_u32 xs b hb]

public theorem slice32_snoc (xs : List (BitVec 32)) (off i : Nat) (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := by
  simp only [slice32]
  rw [List.take_add_one]
  have hlt : i < (xs.drop off).length := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]

public theorem slice32_getElem (xs : List (BitVec 32)) (off len j : Nat)
    (hj : j < (slice32 xs off len).length) :
    (slice32 xs off len)[j]'hj = xs[off + j]'(by simp [slice32] at hj; omega) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  have hjLen : j < len := by simp [slice32] at hj; omega
  have hjOff : j < xs.length - off := by simp [slice32] at hj; omega
  simp [slice32, List.getElem?_take_of_lt hjLen, List.getElem?_drop]

public theorem bv32_ushr1_toNat (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := by
  change (x >>> (1 : BitVec 32).toNat).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight]; rfl

public theorem bv32_ushr1_ofNat_toNat (x : BitVec 32) :
    (x >>> (OfNat.ofNat 1 : BitVec 32)).toNat = x.toNat / 2 :=
  bv32_ushr1_toNat x

public theorem bv32_xor1_eq_nat (p : BitVec 32) :
    (p ^^^ 1#32).toNat = p.toNat ^^^ 1 :=
  BitVec.toNat_xor p 1#32

/-! ## 2. `vsb1_copy_u32`, `vsb1_zero_u32`, `vsb1_reset_perm` -/

public theorem vsb1_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CopySpec xs m Q X → Func.wp Γ vsb1_copy_u32_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnd, hns, hfd, hfs, hQ⟩
  unfold Func.wp vsb1_copy_u32_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ds' : List (BitVec 32),
          ds'.length = ds.length ∧
          i.toNat ≤ n.toNat ∧
          ds'.take i.toNat = ss.take i.toNat ∧
          ds'.drop n.toNat = ds.drop n.toNat ∧
          (array (t := i32) dst ds' ⋆ array (t := i32) src ss ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ds, rfl, Nat.zero_le _, rfl, rfl, hm⟩
      · rcases hi with ⟨ds', hdl, hle, htk, hdr, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hlt mm pk hpkeq hpk hmem
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hi60] at hpkeq
              refine ⟨pk, by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hi1, hpkeq, take_set_self_snoc _ _ _ (by omega), htk,
                  List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
              · rw [hpkeq, drop_set_of_lt _ _ _ _ (by omega), hdr]
          · tactic =>
              have heq : i.toNat = n.toNat := by omega
              exact hQ ds' ml hdl (heq ▸ htk) hdr hml

public theorem vsb1_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ZeroSpec xs m Q X → Func.wp Γ vsb1_zero_u32_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn, hf, hQ⟩
  unfold Func.wp vsb1_zero_u32_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ as' : List (BitVec 32),
          as'.length = as0.length ∧
          i.toNat ≤ n.toNat ∧
          (∀ k < i.toNat, as'.getD k 0#32 = 0#32) ∧
          (array (t := i32) arr as' ⋆ R) ml)
        (fun (i, ()) _ => n.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨as0, rfl, Nat.zero_le _, fun _ hk => by simp at hk, hm⟩
      · rcases hi with ⟨as', hal, hle, hzero, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hlt pk hpkeq hpk hmem
              have hi60 : i.toNat < 2 ^ 60 := by omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hi60] at hpkeq
              refine ⟨pk, by omega, by omega, fun k hk => ?_, by framecalc⟩
              rw [hi1] at hk
              rw [hpkeq]
              by_cases hki : k = i.toNat
              · subst hki; exact getD_set_self _ _ _ _ (by omega)
              · rw [getD_set_ne _ _ _ (Ne.symm hki)]; exact hzero k (by omega)
          · tactic =>
              have heq : i.toNat = n.toNat := by omega
              exact hQ as' ml hal (heq ▸ hzero) hml

public theorem vsb1_reset_perm_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ResetPermSpec xs m Q X → Func.wp Γ vsb1_reset_perm_body xs m Q X := by
  rintro ⟨supp, permVar, nv, ⟨⟩⟩ mem Q X
    ⟨ss, ps, R, hm, hnv8192, hns, hnp, hfs, hfp, hQ⟩
  unfold Func.wp vsb1_reset_perm_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (v, ()) ml => ∃ ss' ps' : List (BitVec 32),
          ss'.length = ss.length ∧ ps'.length = ps.length ∧
          v.toNat ≤ nv.toNat ∧
          (∀ u < v.toNat, ss'.getD u 0#32 = 0#32 ∧ (ps'.getD u 0#32).toNat = 2 * u) ∧
          (array (t := i32) supp ss' ⋆ array (t := i32) permVar ps' ⋆ R) ml)
        (fun (v, ()) _ => nv.toNat - v.toNat)
        (fun J hJ => ?_) (fun J (v, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨ss, ps, rfl, rfl, Nat.zero_le _, fun _ hu => by simp at hu, hm⟩
      · rcases hi with ⟨ss', ps', hsl, hpl, hle, hid, hml⟩
        sym =>
          fsteps
          · tactic => bv_omega
          · tactic =>
              rename_i hc m1 pkS hpkeqS hlenS hsep1 m2 pkP hpkeqP hlenP hmem
              have hv60 : v.toNat < 2 ^ 60 := by omega
              have hv1 : (v + 1).toNat = v.toNat + 1 := by bv_omega
              simp only [idx32_bv _ hv60] at hpkeqS hpkeqP
              have hval2 : (BitVec.setWidth 32 (v * 2#64)).toNat = 2 * v.toNat := by bv_omega
              refine ⟨pkS, pkP, by omega, by omega, by omega, fun u hu => ?_, by framecalc⟩
              rw [hv1] at hu
              rw [hpkeqS, hpkeqP]
              by_cases huv : u = v.toNat
              · subst huv
                rw [getD_set_self _ _ _ _ (by omega), getD_set_self _ _ _ _ (by omega)]
                exact ⟨rfl, hval2⟩
              · rw [getD_set_ne _ _ _ (Ne.symm huv), getD_set_ne _ _ _ (Ne.symm huv)]
                exact hid u (by omega)
          · tactic =>
              have heq : v.toNat = nv.toNat := by omega
              exact hQ ss' ps' ml hsl hpl (heq ▸ hid) hml

/-! ## 3. `vsb1_scan_clauses` -/

public theorem vsb1_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, vsb1ScanClausesSpec xs m Q X → Func.wp Γ vsb1_scan_clauses_body xs m Q X := by
  rintro ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q X
    ⟨cs, os, R, hm, hcwords, hcap, hcsLt, hosLt, hQ⟩
  let fail0 : ∀ os' m', os'.length = os.length →
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) m' → Q (0#64, ()) m' :=
    fun os' m' hol hm' => hQ 0#64 os' m' hol (Or.inl rfl) hm' (fun h => absurd h (by decide))
  unfold Func.wp vsb1_scan_clauses_body
  sym =>
    fsteps_nogrp
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · tactic => exact fail0 os mem rfl hm
    · ftactic =>
        rename_i hb0 hb1 hb2 hb3 hb4 hb5
        change ¬ cnfWords.toNat < 4 at hb0
        have hcs4 : 4 ≤ cs.length := by omega
        have hget0 := getElem_eq_getD_u32 cs 0 (by omega)
        have hget1 := getElem_eq_getD_u32 cs 1 (by omega)
        have hget2 := getElem_eq_getD_u32 cs 2 (by omega)
        have hget3 := getElem_eq_getD_u32 cs 3 (by omega)
        have hmagic : cs.getD 0 0#32 = cnf1Magic := by rw [← hget0]; exact hb1
        change ¬ 8192 < cs[1].toNat % 2 ^ 64 at hb2
        rw [bv32_toNat_mod64, hget1] at hb2
        have hnv : (cs.getD 1 0#32).toNat ≤ 8192 := by omega
        change ¬ cap.toNat < cs[2].toNat % 2 ^ 64 at hb3
        rw [bv32_toNat_mod64, hget2] at hb3
        have hncls : (cs.getD 2 0#32).toNat ≤ cap.toNat := by omega
        change ¬ cs[3].toNat % 2 ^ 64 < 4 at hb4
        rw [bv32_toNat_mod64, hget3] at hb4
        have htot4 : 4 ≤ (cs.getD 3 0#32).toNat := by omega
        change ¬ cnfWords.toNat < cs[3].toNat % 2 ^ 64 at hb5
        rw [bv32_toNat_mod64, hget3] at hb5
        have htotCs : (cs.getD 3 0#32).toNat ≤ cs.length := by omega
        have hb6 := hc
        change ¬ cap.toNat < cs[3].toNat % 2 ^ 64 at hb6
        rw [bv32_toNat_mod64, hget3] at hb6
        have htotCap : (cs.getD 3 0#32).toNat ≤ cap.toNat := by omega
        let nvNat := (cs.getD 1 0#32).toNat
        let nclsNat := (cs.getD 2 0#32).toNat
        let totNat := (cs.getD 3 0#32).toNat
        refine wp_loop_inv (ts := [i64, i64])
          (fun (pos, ci, ()) ml => ∃ (os' : List (BitVec 32)) (cls : List (List Nat)),
            os'.length = os.length ∧
            ci.toNat ≤ nclsNat ∧
            4 ≤ pos.toNat ∧ pos.toNat ≤ totNat ∧
            ScanClausesRel cs (2 * nvNat) 4 pos.toNat (os'.take ci.toNat) cls ∧
            (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) ml)
          (fun (_, ci, ()) _ => nclsNat - ci.toNat)
          (fun J hJ => ?_) (fun J (pos, ci, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨os, [], rfl, Nat.zero_le _, by decide, htot4, .nil 4, hm⟩
        · rcases hi with ⟨os', cls, hol, hciLe, hpos4, hposTot, hscan, hml⟩
          sym =>
            fsteps_nogrp
            · tactic => exact fail0 os' ml hol hml
            · tactic => exact fail0 os' ml hol hml
            · ftactic =>
                rename_i hciCond hposCond
                have hfitCond := hc
                change ci.toNat < cs[2].toNat % 2 ^ 64 at hciCond
                rw [bv32_toNat_mod64, hget2] at hciCond
                have hciLt : ci.toNat < nclsNat := hciCond
                change ¬ cs[3].toNat % 2 ^ 64 ≤ pos.toNat at hposCond
                rw [bv32_toNat_mod64, hget3] at hposCond
                have hposLtTot : pos.toNat < totNat := by omega
                have hposIdx : (pos * 4#64).toNat / 4 = pos.toNat := idx32_bv pos (by omega)
                have hposIdxN : pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = pos.toNat :=
                  idx32_nat pos.toNat (by omega)
                rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN, bv32_toNat_mod64]
                  at hfitCond
                have hsubEq : (2 ^ 64 - (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 +
                    cs[3].toNat) % 2 ^ 64 = totNat - (pos.toNat + 1) := by
                  change (2 ^ 64 - (pos.toNat + 1) % 2 ^ 64 + cs[3].toNat) % 2 ^ 64 = _
                  rw [hget3, Nat.mod_eq_of_lt (by omega : pos.toNat + 1 < 2 ^ 64)]
                  dsimp only [totNat]
                  omega
                change ¬ (2 ^ 64 - (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 +
                    cs[3].toNat) % 2 ^ 64 < (cs.getD pos.toNat 0#32).toNat at hfitCond
                rw [hsubEq] at hfitCond
                have hfitTot : pos.toNat + 1 + (cs.getD pos.toNat 0#32).toNat ≤ totNat := by omega
                let clLen := (cs.getD pos.toNat 0#32).toNat
                refine wp_loop_inv (ts := [i64])
                  (fun (j, ()) mlJ => mlJ = ml ∧ j.toNat ≤ clLen ∧
                    ∀ l ∈ (slice32 cs (pos.toNat + 1) j.toNat).map BitVec.toNat, l < 2 * nvNat)
                  (fun (j, ()) _ => clLen - j.toNat)
                  (fun J2 hJ2 => ?_) (fun J2 (j, ()) mlJ hj ih2 => ?_)
                · sym =>
                    fsteps
                    tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩
                · rcases hj with ⟨rfl, hjLe, hjBnd⟩
                  have hposBnd' : pos.toNat + 1 + cs[(pos * 4#64).toNat / 4].toNat ≤ cs.length := by
                    rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdx]; omega
                  sym =>
                    fsteps
                    · tactic => exact fail0 os' mlJ hol hml
                    · tactic =>
                        have hjCond : j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64] at hjCond
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        dsimp only [clLen]; omega
                    · tactic =>
                        have hjCond : j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        have hlitCond := hc
                        rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64] at hjCond
                        have hjLt : j.toNat < clLen := hjCond
                        have hidxJ :
                            (pos.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            pos.toNat + 1 + j.toNat := by omega
                        change ¬ cs[1].toNat % 2 ^ 64 * 2 % 2 ^ 64 ≤ _ at hlitCond
                        rw [bv32_toNat_mod64, hget1,
                          getElem_eq_idx cs (by omega) (by omega) hidxJ,
                          bv32_toNat_mod64, Nat.mod_eq_of_lt (by omega)] at hlitCond
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        refine ⟨rfl, by omega, fun l hl => ?_⟩
                        rw [hj1, slice32_snoc cs (pos.toNat + 1) j.toNat (by omega),
                          List.map_append, List.mem_append] at hl
                        rcases hl with hl1 | hl2
                        · exact hjBnd l hl1
                        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl2
                          subst hl2; dsimp only [nvNat]; omega
                    · tactic =>
                        have hci1 : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
                        omega
                    · tactic =>
                        rename_i mStore pkO hpkeqO hlenO hmemO
                        have hjNot : ¬ j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        rw [getElem_idx_eq_getD cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64] at hjNot
                        have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe ⊢; omega
                        have hciIdx : (ci * 4#64).toNat / 4 = ci.toNat := idx32_bv ci (by omega)
                        simp only [hciIdx] at hpkeqO
                        have hci1 : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
                        have hlenBv : (BitVec.setWidth 64 cs[(pos * 4#64).toNat / 4]).toNat =
                            clLen := by
                          rw [bv_setWidth64_toNat,
                            getElem_idx_eq_getD cs (by omega) (by omega) hposIdx]
                        have hposNext :
                            (pos + 1 + BitVec.setWidth 64 cs[(pos * 4#64).toNat / 4]).toNat =
                              pos.toNat + 1 + clLen := by
                          have hp1 : (pos + 1).toNat = pos.toNat + 1 := by bv_omega
                          rw [BitVec.toNat_add, hp1, hlenBv, Nat.mod_eq_of_lt (by omega)]
                        have htrunc : BitVec.setWidth 32 pos = BitVec.ofNat 32 pos.toNat := by
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                        have hdecBnd : ∀ l ∈ decodeClauseAt cs pos.toNat, l < 2 * nvNat := by
                          unfold decodeClauseAt; dsimp only [clLen] at hjEq
                          rw [← hjEq]; exact hjBnd
                        have hstep : ScanClausesRel cs (2 * nvNat) 4 (pos.toNat + 1 + clLen)
                            (os'.take ci.toNat ++ [BitVec.ofNat 32 pos.toNat])
                            (cls ++ [decodeClauseAt cs pos.toNat]) :=
                          scanClausesRel_append hscan
                            (.cons (by omega) (by omega) (by omega) hdecBnd (.nil _))
                        refine ⟨pkO, cls ++ [decodeClauseAt cs pos.toNat], by omega, by omega,
                          by omega, by omega, ?_, by framecalc⟩
                        rw [hci1, hposNext, hpkeqO, take_set_self_snoc _ _ _ (by omega), htrunc]
                        exact hstep
            · tactic => exact fail0 os' ml hol hml
            · tactic =>
                rename_i hciNot
                have hposEnd := hc
                change ¬ ci.toNat < cs[2].toNat % 2 ^ 64 at hciNot
                rw [bv32_toNat_mod64, hget2] at hciNot
                have hciEq : ci.toNat = (cs.getD 2 0#32).toNat := by
                  dsimp only [nclsNat] at hciLe; omega
                have hposEq : pos.toNat = (cs.getD 3 0#32).toNat := by
                  have h1 := congrArg BitVec.toNat hposEnd
                  rw [bv_setWidth64_toNat, hget3] at h1; exact h1
                exact hQ 1#64 os' ml hol (Or.inr rfl) hml (fun _ =>
                  ⟨hcs4, hmagic, hnv, hncls, htot4, htotCs, htotCap, cls, by
                    rw [← hciEq, ← hposEq]; exact hscan⟩)

/-! ## 4. `vsb1_check_ord`, `vsb1_load_gen_perm`, `vsb1_check_bijective` -/

public theorem vsb1_check_ord_wp (Γ : Env)
    (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec) :
    ∀ xs m Q X, vsb1CheckOrdSpec xs m Q X → Func.wp Γ vsb1_check_ord_body xs m Q X := by
  rintro ⟨cert, nOrd, nv, ordArr, seen, ⟨⟩⟩ mem Q X
    ⟨certs, oa, sn, R, hm, hcertLen, hoaLen, hsnLen, hfCert, hfOa, hfSn, hQ⟩
  unfold Func.wp vsb1_check_ord_body
  sym =>
    fcall hZero using hm
    rename_i sn0 m0 hsn0Len _
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ oa' sn' : List (BitVec 32),
          oa'.length = oa.length ∧ sn'.length = sn.length ∧
          i.toNat ≤ nOrd.toNat ∧
          (∀ q < i.toNat, (oa'.getD q 0#32).toNat < nv.toNat) ∧
          (array (t := i32) cert certs ⋆ array (t := i32) ordArr oa' ⋆
            array (t := i32) seen sn' ⋆ R) ml)
        (fun (i, ()) _ => nOrd.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨oa, sn0, rfl, hsn0Len, Nat.zero_le _, fun _ hq => by simp at hq, by framecalc⟩
      · rcases hi with ⟨oa', sn', hoal, hsnl, hle, hordBnd, hml⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hidx4 : ((4#64 + i) * 4#64).toNat / 4 = 4 + i.toNat :=
                idx32_add_bv 4#64 i (by change 4 + i.toNat < 2 ^ 60; omega)
              have hidx4N : (4 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = 4 + i.toNat := by
                omega
              sym =>
                fsteps
                · ftactic =>
                    sym =>
                      fcall hZero using hml
                      rename_i snZ mZ hsnZLen _
                      fsteps
                      tactic =>
                        exact hQ 0#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inl rfl)
                          (by framecalc) (fun h => absurd h (by decide))
                · ftactic =>
                    sym =>
                      fcall hZero using hml
                      rename_i snZ mZ hsnZLen _
                      fsteps
                      tactic =>
                        exact hQ 0#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inl rfl)
                          (by framecalc) (fun h => absurd h (by decide))
                · tactic =>
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    omega
                · tactic =>
                    rename_i m1 pkSn hpkeqSn hlenSn hsep1 m2 pkOa hpkeqOa hlenOa hmem2
                    have hvLt : ¬ nv.toNat ≤
                        certs[(4 + i.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                          2 ^ 64 := ‹_›
                    have hvNat : certs[4 + i.toNat].toNat < nv.toNat := by
                      rw [getElem_eq_idx certs (by omega) (by omega) hidx4N,
                        bv32_toNat_mod64] at hvLt
                      omega
                    have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                    have hiIdx : (i * 4#64).toNat / 4 = i.toNat := idx32_bv i (by omega)
                    simp only [hiIdx] at hpkeqOa
                    refine ⟨pkOa, pkSn, by omega, by omega, by omega, fun q hq => ?_,
                      by framecalc⟩
                    rw [hi1] at hq
                    rw [hpkeqOa]
                    by_cases hqi : q = i.toNat
                    · subst hqi
                      rw [getD_set_self _ _ _ _ (by omega),
                        getElem_eq_idx certs (by omega) (by omega) hidx4]
                      exact hvNat
                    · rw [getD_set_ne _ _ _ (Ne.symm hqi)]
                      exact hordBnd q (by omega)
          · ftactic =>
              have hiEq : i.toNat = nOrd.toNat := by omega
              sym =>
                fcall hZero using hml
                rename_i snZ mZ hsnZLen _
                fsteps
                tactic =>
                  exact hQ 1#64 oa' snZ mZ hoal (hsnZLen.trans hsnl) (Or.inr rfl)
                    (by framecalc) (fun _ => hiEq ▸ hordBnd)

public theorem vsb1_load_gen_perm_wp (Γ : Env) :
    ∀ xs m Q X, vsb1LoadGenPermSpec xs m Q X → Func.wp Γ vsb1_load_gen_perm_body xs m Q X := by
  rintro ⟨cert, spos, nSupp, nv, supp, permVar, ⟨⟩⟩ mem Q X
    ⟨certs, ss, ps, R, hm, hcertLen, hnv8192, hssLen, hpsLen, hfCert, hfSs, hfPs, hid0, hQ⟩
  let fail0 : ∀ ss' ps' m', ss'.length = ss.length → ps'.length = ps.length →
      (array (t := i32) cert certs ⋆ array (t := i32) supp ss' ⋆
        array (t := i32) permVar ps' ⋆ R) m' → Q (0#64, ()) m' :=
    fun ss' ps' m' hsl hpl hm' =>
      hQ 0#64 ss' ps' m' hsl hpl (Or.inl rfl) hm' (fun h => absurd h (by decide))
  unfold Func.wp vsb1_load_gen_perm_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i32, i64])
        (fun (prevV, i, ()) ml => ∃ ss' ps' : List (BitVec 32),
          ss'.length = ss.length ∧ ps'.length = ps.length ∧
          i.toNat ≤ nSupp.toNat ∧
          (∀ v < nv.toNat, (ps'.getD v 0#32).toNat < 2 * nv.toNat) ∧
          (∀ v < nv.toNat, ss'.getD v 0#32 = 0#32 → (ps'.getD v 0#32).toNat = 2 * v) ∧
          (array (t := i32) cert certs ⋆ array (t := i32) supp ss' ⋆
            array (t := i32) permVar ps' ⋆ R) ml)
        (fun (_, i, ()) _ => nSupp.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (prevV, i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨ss, ps, rfl, rfl, Nat.zero_le _, fun v hv => ?_,
              fun v hv _ => (hid0 v hv).2, hm⟩
            rw [(hid0 v hv).2]; omega
      · rcases hi with ⟨ss', ps', hsl, hpl, hle, hpsBnd, hidInv, hml⟩
        by_cases hiLt : i.toNat < nSupp.toNat
        · have hidxV : ((spos + i * 2#64) * 4#64).toNat / 4 = spos.toNat + 2 * i.toNat := by
            have hmul : (i * 2#64).toNat = 2 * i.toNat := by bv_omega
            rw [idx32_add_bv spos (i * 2#64) (by omega), hmul]
          have hidxImg : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 =
              spos.toNat + 2 * i.toNat + 1 := by
            have hmul : (i * 2#64).toNat = 2 * i.toNat := by bv_omega
            rw [idx32_add3_bv spos (i * 2#64) 1#64
              (by change spos.toNat + (i * 2#64).toNat + 1 < 2 ^ 60; omega), hmul]
            rfl
          have hloadV : ((spos + i * 2#64) * 4#64).toNat / 4 < certs.length := by omega
          have hloadImg : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 < certs.length := by omega
          have hVN : (spos.toNat + i.toNat * (2 % 2 ^ 64)) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4 = ((spos + i * 2#64) * 4#64).toNat / 4 := by
            rw [hidxV]; omega
          have hIN : (spos.toNat + i.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
              (4 % 2 ^ 64) % 2 ^ 64 / 4 = ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 := by
            rw [hidxImg]; omega
          have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
          sym =>
            fsteps
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => omega
            · tactic =>
                rename_i m1 pkS hpkeqS hlenS hsep1 m2 pkP hpkeqP hlenP hmem2
                have hv0 : ¬ nv.toNat ≤
                    certs[(spos.toNat + i.toNat * (2 % 2 ^ 64)) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                have hi0 : ¬ (nv * 2#64).toNat ≤
                    certs[(spos.toNat + i.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                rw [getElem_eq_idx certs (by omega) hloadV hVN, bv32_toNat_mod64] at hv0
                rw [getElem_eq_idx certs (by omega) hloadImg hIN, bv32_toNat_mod64] at hi0
                have h2nv : (nv * 2#64).toNat = 2 * nv.toNat := by bv_omega
                let vCur := certs[((spos + i * 2#64) * 4#64).toNat / 4].toNat
                have hvCurP : vCur < ps'.length := by dsimp only [vCur]; omega
                have hvCurS : vCur < ss'.length := by dsimp only [vCur]; omega
                refine ⟨pkS, pkP, by omega, by omega, by omega, fun v hv => ?_,
                  fun v hv hz => ?_, by framecalc⟩
                · rw [hpkeqP]
                  by_cases hvv : v = vCur
                  · subst hvv; rw [getD_set_self ps' vCur _ _ hvCurP]; omega
                  · rw [getD_set_ne _ _ _ (Ne.symm hvv)]; exact hpsBnd v hv
                · rw [hpkeqS] at hz
                  rw [hpkeqP]
                  by_cases hvv : v = vCur
                  · subst hvv; rw [getD_set_self ss' vCur _ _ hvCurS] at hz; cases hz
                  · rw [getD_set_ne _ _ _ (Ne.symm hvv)] at hz ⊢; exact hidInv v hv hz
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => exact fail0 ss' ps' ml hsl hpl hml
            · tactic => omega
            · tactic =>
                rename_i m1 pkS hpkeqS hlenS hsep1 m2 pkP hpkeqP hlenP hmem2
                have hv0 : ¬ nv.toNat ≤
                    certs[(spos.toNat + i.toNat * (2 % 2 ^ 64)) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                have hi0 : ¬ (nv * 2#64).toNat ≤
                    certs[(spos.toNat + i.toNat * (2 % 2 ^ 64) + 1) % 2 ^ 64 *
                      (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := ‹_›
                rw [getElem_eq_idx certs (by omega) hloadV hVN, bv32_toNat_mod64] at hv0
                rw [getElem_eq_idx certs (by omega) hloadImg hIN, bv32_toNat_mod64] at hi0
                have h2nv : (nv * 2#64).toNat = 2 * nv.toNat := by bv_omega
                let vCur := certs[((spos + i * 2#64) * 4#64).toNat / 4].toNat
                have hvCurP : vCur < ps'.length := by dsimp only [vCur]; omega
                have hvCurS : vCur < ss'.length := by dsimp only [vCur]; omega
                refine ⟨pkS, pkP, by omega, by omega, by omega, fun v hv => ?_,
                  fun v hv hz => ?_, by framecalc⟩
                · rw [hpkeqP]
                  by_cases hvv : v = vCur
                  · subst hvv; rw [getD_set_self ps' vCur _ _ hvCurP]; omega
                  · rw [getD_set_ne _ _ _ (Ne.symm hvv)]; exact hpsBnd v hv
                · rw [hpkeqS] at hz
                  rw [hpkeqP]
                  by_cases hvv : v = vCur
                  · subst hvv; rw [getD_set_self ss' vCur _ _ hvCurS] at hz; cases hz
                  · rw [getD_set_ne _ _ _ (Ne.symm hvv)] at hz ⊢; exact hidInv v hv hz
        · sym =>
            fsteps
            tactic =>
              exact hQ 1#64 ss' ps' ml hsl hpl (Or.inr rfl) hml (fun _ => ⟨hpsBnd, hidInv⟩)

public theorem vsb1_check_bijective_wp (Γ : Env)
    (hZero : Γ.Has "vsb1_zero_u32" vsb1ZeroSpec) :
    ∀ xs m Q X, vsb1CheckBijectiveSpec xs m Q X → Func.wp Γ vsb1_check_bijective_body xs m Q X := by
  rintro ⟨cert, spos, nSupp, supp, seen, nv, ⟨⟩⟩ mem Q X
    ⟨certs, ss, sn, R, hm, hcertLen, hnv8192, hssLen, hsnLen, hfCert, hfSs, hfSn, hQ⟩
  unfold Func.wp vsb1_check_bijective_body
  sym =>
    fcall hZero using hm
    rename_i sn0 m0 hsn0Len _
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (ok, i, ()) ml => ∃ sn' : List (BitVec 32),
          sn'.length = sn.length ∧
          (ok = 0#64 ∨ ok = 1#64) ∧
          i.toNat ≤ nSupp.toNat ∧
          (array (t := i32) cert certs ⋆ array (t := i32) supp ss ⋆
            array (t := i32) seen sn' ⋆ R) ml)
        (fun (_, i, ()) _ => nSupp.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (ok, i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨sn0, hsn0Len, Or.inr rfl, Nat.zero_le _, by framecalc⟩
      · rcases hi with ⟨sn', hsnl, hok, hle, hml⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hmul : (i * 2#64).toNat = 2 * i.toNat := by bv_omega
              have hidxIB : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 =
                  spos.toNat + 2 * i.toNat + 1 := by
                rw [idx32_add3_bv spos (i * 2#64) 1#64
                  (by change spos.toNat + (i * 2#64).toNat + 1 < 2 ^ 60; omega), hmul]
                rfl
              have hloadImg : ((spos + i * 2#64 + 1#64) * 4#64).toNat / 4 < certs.length := by
                rw [hidxIB]; omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              sym =>
                fsteps
                · tactic => omega
                · tactic => exact ⟨sn', hsnl, Or.inl rfl, by omega, hml⟩
                · tactic => omega
                · tactic => exact ⟨sn', hsnl, Or.inl rfl, by omega, hml⟩
                · tactic => omega
                · tactic => exact ⟨sn', hsnl, Or.inl rfl, by omega, hml⟩
                · tactic => omega
                · tactic =>
                    rename_i m1 pkSn hpkeqSn hlenSn hmem2
                    exact ⟨pkSn, by omega, hok, by omega, by framecalc⟩
          · ftactic =>
              sym =>
                fcall hZero using hml
                rename_i snZ mZ hsnZLen _
                fsteps
                tactic =>
                  exact hQ ok snZ mZ (hsnZLen.trans hsnl) hok (by framecalc)

/-! ## 5. `vsb1_check_untouched` & `vsb1_check_subsumed` -/

public theorem vsb1_check_untouched_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckUntouchedSpec xs m Q X → Func.wp Γ vsb1_check_untouched_body xs m Q X := by
  rintro ⟨cnf, cOff, supp, ⟨⟩⟩ mem Q X
    ⟨cs, ss, nv, R, hm, hcLt, hcBnd, hlitsLt, hssLen, hfCs, hfSs, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  have hcIdx0 : (cOff * 4#64).toNat / 4 = cOff.toNat := idx32_bv cOff (by omega)
  have hcIdx0N : cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cOff.toNat :=
    idx32_nat cOff.toNat (by omega)
  have hlit_j : ∀ j (hj : j < clLen),
      (cs[cOff.toNat + 1 + j]'(by dsimp only [clLen] at hj; omega)).toNat < 2 * nv := by
    intro j hj
    apply hlitsLt
    unfold decodeClauseAt
    have hlt_sl : j < (slice32 cs (cOff.toNat + 1) clLen).length := by simp [slice32]; omega
    rw [← slice32_getElem cs (cOff.toNat + 1) clLen j hlt_sl]
    exact List.mem_map_of_mem (List.getElem_mem hlt_sl)
  unfold Func.wp vsb1_check_untouched_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ clLen ∧
          ∀ l ∈ (slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat,
            ss.getD (l / 2) 0#32 = 0#32)
        (fun (j, ()) _ => clLen - j.toNat)
        (fun J hJ => ?_) (fun J (j, ()) ml hj ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩
      · rcases hj with ⟨rfl, hjLe, hjZero⟩
        have hcBnd' : cOff.toNat + 1 + cs[(cOff * 4#64).toNat / 4].toNat ≤ cs.length := by
          rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0]; exact hcBnd
        sym =>
          fsteps
          · ftactic =>
              have hjCond := hc
              rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64] at hjCond
              have hjLt : j.toNat < clLen := hjCond
              have hidxJ : ((cOff + 1#64 + j) * 4#64).toNat / 4 = cOff.toNat + 1 + j.toNat :=
                idx32_add3_bv cOff 1#64 j (by change cOff.toNat + 1 + j.toNat < 2 ^ 60; omega)
              have hlt2 := hlit_j j.toNat hjLt
              have hshEq : (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] >>> (1 : BitVec 32)).toNat =
                  (cs[cOff.toNat + 1 + j.toNat]'(by dsimp only [clLen] at hjLt; omega)).toNat /
                    2 := by
                rw [getElem_eq_idx cs (by omega) (by dsimp only [clLen] at hjLt; omega) hidxJ]
                exact bv32_ushr1_toNat _
              have hsh60 :
                  (BitVec.setWidth 64
                    (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] >>> (1 : BitVec 32))).toNat <
                    2 ^ 60 := by
                rw [bv_setWidth64_toNat, hshEq]; omega
              have hloadSs : ((BitVec.setWidth 64
                  (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] >>> (1 : BitVec 32))) *
                    4#64).toNat / 4 < ss.length := by
                rw [idx32_bv _ hsh60, bv_setWidth64_toNat, hshEq]; omega
              sym =>
                fsteps
                · tactic => exact Or.inl rfl
                · tactic => intro h; exact absurd h (by decide)
                · tactic =>
                    have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                    omega
                · tactic =>
                    have hssZero := hc
                    have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                    have hidxJN : (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                        4 = cOff.toNat + 1 + j.toNat := by omega
                    have hshN :
                        (cs[(cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4] >>>
                          (1 : BitVec 32)).toNat =
                        (cs[cOff.toNat + 1 + j.toNat]'
                          (by dsimp only [clLen] at hjLt; omega)).toNat / 2 := by
                      rw [getElem_eq_idx cs (by omega)
                        (by dsimp only [clLen] at hjLt; omega) hidxJN]
                      exact bv32_ushr1_toNat _
                    have hgetZ :
                        ss.getD
                          ((cs[cOff.toNat + 1 + j.toNat]'
                            (by dsimp only [clLen] at hjLt; omega)).toNat / 2) 0#32 = 0#32 := by
                      rw [← getElem_idx_eq_getD ss (by rw [hshN]; omega) (by omega) hshN]
                      exact hssZero
                    refine ⟨rfl, by omega, fun l hl => ?_⟩
                    rw [hj1, slice32_snoc cs (cOff.toNat + 1) j.toNat
                      (by dsimp only [clLen] at hjLt; omega),
                      List.map_append, List.mem_append] at hl
                    rcases hl with hl1 | hl2
                    · exact hjZero l hl1
                    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl2
                      subst hl2; exact hgetZ
          · tactic => exact Or.inr rfl
          · tactic =>
              intro _
              have hjNot := hc
              rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64] at hjNot
              have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe ⊢; omega
              unfold decodeClauseAt; dsimp only [clLen] at hjEq
              rw [← hjEq]; exact hjZero

private theorem bv32_evalPerm_eq (ps : List (BitVec 32)) (l : BitVec 32) {nv : Nat}
    (hl : l.toNat < 2 * nv) (hps : ∀ v < nv, (ps.getD v 0#32).toNat < 2 * nv) :
    ((ps.getD (l >>> (1 : BitVec 32)).toNat 0#32) ^^^ (l &&& 1#32)).toNat =
      evalPerm (fun v => (ps.getD v 0#32).toNat) l.toNat ∧
    evalPerm (fun v => (ps.getD v 0#32).toNat) l.toNat < 2 * nv := by
  have hv : (l >>> (1 : BitVec 32)).toNat = l.toNat / 2 := bv32_ushr1_toNat l
  have hpv : (ps.getD (l.toNat / 2) 0#32).toNat < 2 * nv := hps (l.toNat / 2) (by omega)
  have hlt : evalPerm (fun v => (ps.getD v 0#32).toNat) l.toNat < 2 * nv :=
    evalPerm_lt hl (by omega) hpv
  refine ⟨?_, hlt⟩
  rw [hv]
  unfold evalPerm
  let p := ps.getD (l.toNat / 2) 0#32
  change (p ^^^ (l &&& 1#32)).toNat = p.toNat ^^^ (l.toNat % 2)
  have h01 : l.toNat % 2 = 0 ∨ l.toNat % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · have ha : l &&& 1#32 = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]; change l.toNat &&& 1 = 0
      rw [Nat.and_one_is_mod, h0]
    rw [ha, h0, BitVec.xor_zero, Nat.xor_zero]
  · have ha : l &&& 1#32 = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]; change l.toNat &&& 1 = 1
      rw [Nat.and_one_is_mod, h1]
    rw [ha, h1, bv32_xor1_eq_nat]

private theorem subsumed_mark_idx_bounds (cs ps : List (BitVec 32)) (cOff idx : BitVec 64)
    (nv lmLen : Nat)
    (hidx60 : cOff.toNat + 1 + idx.toNat < 2 ^ 60)
    (hin : cOff.toNat + 1 + idx.toNat < cs.length)
    (hlLt : (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat < 2 * nv)
    (hpsLen : nv ≤ ps.length) (hlmLen : 2 * nv ≤ lmLen)
    (hpsBnd : ∀ v < nv, (ps.getD v 0#32).toNat < 2 * nv) :
    ∃ hraw : ((cOff + 1#64 + idx) * 4#64).toNat / 4 < cs.length,
      ((BitVec.setWidth 64
          (cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw >>> (1 : BitVec 32))) *
        4#64).toNat / 4 < ps.length ∧
      ∃ hps :
          (cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw >>> (1 : BitVec 32)).toNat <
            ps.length,
        ((ps[(cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw >>> (1 : BitVec 32)).toNat]'hps) ^^^
          (cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw &&& (1 : BitVec 32))).toNat < lmLen ∧
        ((ps.getD ((cs.getD (((cOff + 1#64 + idx) * 4#64).toNat / 4) 0#32) >>>
            (1 : Nat)).toNat 0#32) ^^^
          ((cs.getD (((cOff + 1#64 + idx) * 4#64).toNat / 4) 0#32) &&&
            1#32)).toNat =
          evalPerm (fun v => (ps.getD v 0#32).toNat)
            (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat ∧
        evalPerm (fun v => (ps.getD v 0#32).toNat)
          (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat < lmLen := by
  have hrawEq : ((cOff + 1#64 + idx) * 4#64).toNat / 4 = cOff.toNat + 1 + idx.toNat :=
    idx32_add3_bv cOff 1#64 idx (by change cOff.toNat + 1 + idx.toNat < 2 ^ 60; exact hidx60)
  have hraw : ((cOff + 1#64 + idx) * 4#64).toNat / 4 < cs.length := by rw [hrawEq]; exact hin
  have hcsEq : cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw =
      cs[cOff.toNat + 1 + idx.toNat]'hin :=
    getElem_eq_idx cs hraw hin hrawEq
  have hshEq : ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>> (1 : BitVec 32)).toNat =
      (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat / 2 := by
    rw [hcsEq]; exact bv32_ushr1_toNat _
  have hpIdx : ((BitVec.setWidth 64
      ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>> (1 : BitVec 32))) * 4#64).toNat / 4 =
      (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat / 2 := by
    rw [idx32_bv _ (by rw [bv_setWidth64_toNat, hshEq]; omega), bv_setWidth64_toNat, hshEq]
  have hps0 : ((BitVec.setWidth 64
      ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>> (1 : BitVec 32))) * 4#64).toNat / 4 <
      ps.length := by rw [hpIdx]; omega
  have hps : ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>> (1 : BitVec 32)).toNat <
      ps.length := by rw [hshEq]; omega
  have himg := bv32_evalPerm_eq ps (cs[cOff.toNat + 1 + idx.toNat]'hin) hlLt hpsBnd
  have hpGet : ps[((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>>
      (1 : BitVec 32)).toNat]'hps =
      ps.getD ((cs[cOff.toNat + 1 + idx.toNat]'hin) >>> (1 : BitVec 32)).toNat 0#32 := by
    rw [getElem_idx_eq_getD ps hps (by omega) hshEq, bv32_ushr1_toNat]
  have h1Eq : (1 : BitVec 32) = 1#32 := rfl
  have himg1 : ((ps[((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>>
        (1 : BitVec 32)).toNat]'hps) ^^^
      ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) &&& (1 : BitVec 32))).toNat =
      evalPerm (fun v => (ps.getD v 0#32).toNat)
        (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat := by
    rw [hpGet, hcsEq, h1Eq]; exact himg.1
  have hstoreLt : ((ps[((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) >>>
        (1 : BitVec 32)).toNat]'hps) ^^^
      ((cs[((cOff + 1#64 + idx) * 4#64).toNat / 4]'hraw) &&& (1 : BitVec 32))).toNat <
      lmLen := by
    rw [himg1]; exact Nat.lt_of_lt_of_le himg.2 hlmLen
  have hgetD : ((ps.getD ((cs.getD (((cOff + 1#64 + idx) * 4#64).toNat / 4) 0#32) >>>
        (1 : Nat)).toNat 0#32) ^^^
      ((cs.getD (((cOff + 1#64 + idx) * 4#64).toNat / 4) 0#32) &&& 1#32)).toNat =
      evalPerm (fun v => (ps.getD v 0#32).toNat)
        (cs[cOff.toNat + 1 + idx.toNat]'hin).toNat := by
    rw [hrawEq, ← getElem_eq_getD_u32 cs _ hin]; exact himg.1
  exact ⟨hraw, hps0, hps, hstoreLt, hgetD, Nat.lt_of_lt_of_le himg.2 hlmLen⟩

public theorem vsb1_check_subsumed_wp (Γ : Env) :
    ∀ xs m Q X, vsb1CheckSubsumedSpec xs m Q X → Func.wp Γ vsb1_check_subsumed_body xs m Q X := by
  rintro ⟨cnf, cOff, wOff, permVar, litMark, ⟨⟩⟩ mem Q X
    ⟨cs, ps, lm, nv, R, hm, hcLt, hcBnd, hwLt, hwBnd, hcLits, hwLits,
      hpsLen, hlmLen, hfCs, hfPs, hfLm, hpsBnd, hlmZero, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  let wlLen := (cs.getD wOff.toNat 0#32).toNat
  let permFn : Nat → Nat := fun v => (ps.getD v 0#32).toNat
  have hcIdx0 : (cOff * 4#64).toNat / 4 = cOff.toNat := idx32_bv cOff (by omega)
  have hcIdx0N : cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cOff.toNat :=
    idx32_nat cOff.toNat (by omega)
  have hwIdx0 : (wOff * 4#64).toNat / 4 = wOff.toNat := idx32_bv wOff (by omega)
  have hwIdx0N : wOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = wOff.toNat :=
    idx32_nat wOff.toNat (by omega)
  have hcl_in : ∀ j < clLen, cOff.toNat + 1 + j < cs.length := by
    intro j hj; dsimp only [clLen] at hj; omega
  have hwl_in : ∀ k < wlLen, wOff.toNat + 1 + k < cs.length := by
    intro k hk; dsimp only [wlLen] at hk; omega
  have hcl_elem : ∀ j (hj : j < clLen), (cs[cOff.toNat + 1 + j]'(hcl_in j hj)).toNat < 2 * nv := by
    intro j hj
    apply hcLits
    unfold decodeClauseAt
    have hlt_sl : j < (slice32 cs (cOff.toNat + 1) clLen).length := by simp [slice32]; omega
    rw [← slice32_getElem cs (cOff.toNat + 1) clLen j hlt_sl]
    exact List.mem_map_of_mem (List.getElem_mem hlt_sl)
  have hwl_elem : ∀ k (hk : k < wlLen), (cs[wOff.toNat + 1 + k]'(hwl_in k hk)).toNat < 2 * nv := by
    intro k hk
    apply hwLits
    unfold decodeClauseAt
    have hlt_sl : k < (slice32 cs (wOff.toNat + 1) wlLen).length := by simp [slice32]; omega
    rw [← slice32_getElem cs (wOff.toNat + 1) wlLen k hlt_sl]
    exact List.mem_map_of_mem (List.getElem_mem hlt_sl)
  unfold Func.wp vsb1_check_subsumed_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml1 => ∃ lm1 : List (BitVec 32),
          lm1.length = lm.length ∧
          j.toNat ≤ clLen ∧
          (∀ x < 2 * nv, lm1.getD x 0#32 ≠ 0#32 →
            x ∈ ((slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat).map (evalPerm permFn)) ∧
          (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
            array (t := i32) litMark lm1 ⋆ R) ml1)
        (fun (j, ()) _ => clLen - j.toNat)
        (fun J1 hJ1 => ?_) (fun J1 (j, ()) ml1 hj ih1 => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨lm, rfl, Nat.zero_le _, fun x hx hne => absurd (hlmZero x hx) hne, hm⟩
      · rcases hj with ⟨lm1, hlm1Len, hjLe, hmark1, hml1⟩
        have hcBnd' : cOff.toNat + 1 + cs[(cOff * 4#64).toNat / 4].toNat ≤ cs.length := by
          rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0]; exact hcBnd
        sym =>
          fsteps
          · ftactic =>
              have hjCond := hc
              rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64] at hjCond
              have hjLt : j.toNat < clLen := hjCond
              have hjIn := hcl_in j.toNat hjLt
              obtain ⟨hraw, hloadPs0, hloadPs, hstoreLm, himgGetD, himgLm⟩ :=
                subsumed_mark_idx_bounds cs ps cOff j nv lm1.length (by omega) hjIn
                  (hcl_elem j.toNat hjLt) hpsLen (by omega) hpsBnd
              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
              sym =>
                fsteps
                · tactic => omega
                · tactic =>
                    rename_i pkLm hpkeqLm hlenLm hmem1
                    simp only [getElem_eq_getD_u32] at hpkeqLm
                    have himgEq' :
                        ((ps.getD ((cs.getD (((cOff + 1#64 + j) * 4#64).toNat / 4) 0#32) >>>
                            (1 : Nat)).toNat 0#32) ^^^
                          ((cs.getD (((cOff + 1#64 + j) * 4#64).toNat / 4) 0#32) &&&
                            1#32)).toNat =
                        evalPerm permFn (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat := himgGetD
                    rw [himgEq'] at hpkeqLm
                    refine ⟨pkLm, by omega, by omega, fun x hx hne => ?_, by framecalc⟩
                    rw [hj1, slice32_snoc cs (cOff.toNat + 1) j.toNat hjIn,
                      List.map_append, List.map_append, List.mem_append]
                    rw [hpkeqLm] at hne
                    by_cases hxi : x = evalPerm permFn (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat
                    · subst hxi
                      exact Or.inr (List.mem_singleton.mpr rfl)
                    · rw [getD_set_ne _ _ _ (Ne.symm hxi)] at hne
                      exact Or.inl (hmark1 x hx hne)
          · ftactic =>
              have hjNot := hc
              rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64] at hjNot
              have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe ⊢; omega
              have hmarkFull : ∀ x < 2 * nv, lm1.getD x 0#32 ≠ 0#32 →
                  x ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn) := by
                unfold decodeClauseAt; dsimp only [clLen] at hjEq
                rw [← hjEq]; exact hmark1
              refine wp_loop_inv (ts := [i64, i64])
                (fun (ok, k, ()) ml2 => ml2 = ml1 ∧ (ok = 0#64 ∨ ok = 1#64) ∧ k.toNat ≤ wlLen ∧
                  (ok = 1#64 → ∀ q ∈ (slice32 cs (wOff.toNat + 1) k.toNat).map BitVec.toNat,
                    q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn)))
                (fun (_, k, ()) _ => wlLen - k.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (ok, k, ()) ml2 hk ih2 => ?_)
              · sym =>
                  fsteps
                  tactic =>
                    exact ⟨rfl, Or.inr rfl, Nat.zero_le _, fun _ _ h => by simp [slice32] at h⟩
              · rcases hk with ⟨rfl, hok01, hkLe, hokInv⟩
                have hwBnd' : wOff.toNat + 1 + cs[(wOff * 4#64).toNat / 4].toNat ≤ cs.length := by
                  rw [getElem_idx_eq_getD cs (by omega) hwLt hwIdx0]; exact hwBnd
                sym =>
                  fsteps
                  · ftactic =>
                      have hkCond := hc
                      rw [getElem_idx_eq_getD cs (by omega) hwLt hwIdx0N, bv32_toNat_mod64]
                        at hkCond
                      have hkLt : k.toNat < wlLen := hkCond
                      have hkIn := hwl_in k.toNat hkLt
                      have hidxK : ((wOff + 1#64 + k) * 4#64).toNat / 4 =
                          wOff.toNat + 1 + k.toNat :=
                        idx32_add3_bv wOff 1#64 k
                          (by change wOff.toNat + 1 + k.toNat < 2 ^ 60; omega)
                      have hqLt := hwl_elem k.toNat hkLt
                      have hq60 :
                          (BitVec.setWidth 64
                            cs[((wOff + 1#64 + k) * 4#64).toNat / 4]).toNat < 2 ^ 60 := by
                        rw [bv_setWidth64_toNat, getElem_eq_idx cs (by omega) hkIn hidxK]; omega
                      have hqIdx : ((BitVec.setWidth 64 cs[((wOff + 1#64 + k) * 4#64).toNat / 4]) *
                          4#64).toNat / 4 = (cs[wOff.toNat + 1 + k.toNat]'hkIn).toNat := by
                        rw [idx32_bv _ hq60, bv_setWidth64_toNat,
                          getElem_eq_idx cs (by omega) hkIn hidxK]
                      have hloadLm1 : ((BitVec.setWidth 64
                          cs[((wOff + 1#64 + k) * 4#64).toNat / 4]) * 4#64).toNat / 4 <
                          lm1.length := by rw [hqIdx]; omega
                      have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                      sym =>
                        fsteps
                        · tactic => omega
                        · tactic =>
                            exact ⟨rfl, Or.inl rfl, by omega, fun h => absurd h (by decide)⟩
                        · tactic => omega
                        · tactic =>
                            have hlmNz := hc
                            have hidxKN :
                                (wOff.toNat + 1 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                                  wOff.toNat + 1 + k.toNat := by omega
                            have hcsKN :
                                cs[(wOff.toNat + 1 + k.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                                    4].toNat =
                                  (cs[wOff.toNat + 1 + k.toNat]'hkIn).toNat := by
                              rw [getElem_eq_idx cs (by omega) hkIn hidxKN]
                            have hqNz :
                                lm1.getD (cs[wOff.toNat + 1 + k.toNat]'hkIn).toNat 0#32 ≠ 0#32 := by
                              rw [← getElem_idx_eq_getD lm1 (by rw [hcsKN]; omega) (by omega) hcsKN]
                              exact hlmNz
                            refine ⟨rfl, hok01, by omega, fun hok1 q hq => ?_⟩
                            rw [hk1, slice32_snoc cs (wOff.toNat + 1) k.toNat hkIn,
                              List.map_append, List.mem_append] at hq
                            rcases hq with hq1 | hq2
                            · exact hokInv hok1 q hq1
                            · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq2
                              subst hq2; exact hmarkFull _ hqLt hqNz
                  · ftactic =>
                      have hkNot := hc
                      rw [getElem_idx_eq_getD cs (by omega) hwLt hwIdx0N, bv32_toNat_mod64]
                        at hkNot
                      have hkEq : k.toNat = wlLen := by dsimp only [wlLen] at hkLe ⊢; omega
                      have hokFull : ok = 1#64 → ∀ q ∈ decodeClauseAt cs wOff.toNat,
                          q ∈ (decodeClauseAt cs cOff.toNat).map (evalPerm permFn) := by
                        unfold decodeClauseAt; dsimp only [wlLen] at hkEq
                        rw [← hkEq]; exact hokInv
                      refine wp_loop_inv (ts := [i64])
                        (fun (m, ()) ml3 => ∃ lm2 : List (BitVec 32),
                          lm2.length = lm.length ∧
                          m.toNat ≤ clLen ∧
                          (∀ x < 2 * nv, lm2.getD x 0#32 ≠ 0#32 →
                            ∃ (r : Nat) (hr : r < clLen), m.toNat ≤ r ∧
                              x = evalPerm permFn (cs[cOff.toNat + 1 + r]'(hcl_in r hr)).toNat) ∧
                          (array (t := i32) cnf cs ⋆ array (t := i32) permVar ps ⋆
                            array (t := i32) litMark lm2 ⋆ R) ml3)
                        (fun (m, ()) _ => clLen - m.toNat)
                        (fun J3 hJ3 => ?_) (fun J3 (m, ()) ml3 hmLoop ih3 => ?_)
                      · sym =>
                          fsteps
                          tactic =>
                            refine ⟨lm1, hlm1Len, Nat.zero_le _, fun x hx hne => ?_, hml1⟩
                            have hmem := hmarkFull x hx hne
                            unfold decodeClauseAt slice32 at hmem
                            rcases List.mem_map.mp hmem with ⟨l, hl, rfl⟩
                            rcases List.mem_map.mp hl with ⟨bv, hbv, rfl⟩
                            obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hbv
                            have hrLt : r < clLen := by
                              simp only [List.length_take, List.length_drop] at hr; omega
                            refine ⟨r, hrLt, Nat.zero_le _, ?_⟩
                            have h1 : ((cs.drop (cOff.toNat + 1)).take clLen)[r]'hr =
                                cs[cOff.toNat + 1 + r]'(hcl_in r hrLt) := by
                              simp only [List.getElem_take, List.getElem_drop]
                            rw [← hget, h1]
                      · rcases hmLoop with ⟨lm2, hlm2Len, hmLe, hrem, hml3⟩
                        sym =>
                          fsteps
                          · ftactic =>
                              have hmCond := hc
                              rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64]
                                at hmCond
                              have hmLt : m.toNat < clLen := hmCond
                              have hmIn := hcl_in m.toNat hmLt
                              obtain ⟨hraw, hloadPs0, hloadPs, hstoreLm2, himgGetD, himgLm2⟩ :=
                                subsumed_mark_idx_bounds cs ps cOff m nv lm2.length (by omega) hmIn
                                  (hcl_elem m.toNat hmLt) hpsLen (by omega) hpsBnd
                              have hm1 : (m + 1).toNat = m.toNat + 1 := by bv_omega
                              sym =>
                                fsteps
                                · tactic => omega
                                · tactic =>
                                    rename_i pkLm2 hpkeqLm2 hlenLm2 hmem3
                                    simp only [getElem_eq_getD_u32] at hpkeqLm2
                                    have himgEq' :
                                        ((ps.getD ((cs.getD (((cOff + 1#64 + m) * 4#64).toNat / 4)
                                            0#32) >>>
                                          (1 : Nat)).toNat 0#32) ^^^
                                          ((cs.getD (((cOff + 1#64 + m) * 4#64).toNat / 4) 0#32) &&&
                                            1#32)).toNat =
                                        evalPerm permFn
                                          (cs[cOff.toNat + 1 + m.toNat]'hmIn).toNat := himgGetD
                                    rw [himgEq'] at hpkeqLm2
                                    refine ⟨pkLm2, by omega, by omega, fun x hx hne => ?_,
                                      by framecalc⟩
                                    rw [hm1]
                                    rw [hpkeqLm2] at hne
                                    by_cases hxi :
                                        x = evalPerm permFn
                                          (cs[cOff.toNat + 1 + m.toNat]'hmIn).toNat
                                    · subst hxi
                                      rw [getD_set_self lm2 _ _ _ himgLm2] at hne
                                      exact absurd rfl hne
                                    · rw [getD_set_ne _ _ _ (Ne.symm hxi)] at hne
                                      obtain ⟨r, hrLt, hmr, hxEq⟩ := hrem x hx hne
                                      have hne_rm : r ≠ m.toNat :=
                                        fun h => hxi (by subst h; exact hxEq)
                                      exact ⟨r, hrLt, by omega, hxEq⟩
                          · tactic =>
                              have hmNot := hc
                              rw [getElem_idx_eq_getD cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64]
                                at hmNot
                              have hmEq : m.toNat = clLen := by dsimp only [clLen] at hmLe ⊢; omega
                              refine hQ ok lm2 ml3 hlm2Len hok01 (fun x hx => ?_) hml3 hokFull
                              refine Classical.byContradiction fun hne => ?_
                              obtain ⟨r, hrLt, hmr, _⟩ := hrem x hx hne
                              omega

end LeanQbe.T.Examples.Vibesat.Sym
