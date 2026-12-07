/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Program
public import LeanQbe.T.Examples.Vibesat.Xor.TheoryProofs
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.C0HeadStep

/-!
# `Vibesat.Xor.Proofs1`: FrameCalc WP Proofs for `VXG2` Leaf & Subsumption-Tolerant Slot Primitives

Proves `Func.wp` (`set_option framecalc.check true`, `<= std3`, `0` sorry) for:
`vxg2_popcnt32`, `vxg2_expected_mask64`, `vxg2_copy_u32`, `vxg2_zero_u32`, `vxg2_clear_marks`,
`vxg2_append_clause`, `vxg2_scan_clauses`, `vxg2_check_bcp_clause`, and `vxg2_check_subsumed_slot`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Vibesat.Ref

/-! ## 1. Pure Indexing & List Update Helpers -/

public theorem idx32_nat_x (i : Nat) (h : i < 2 ^ 60) :
    i * (4 % 2 ^ 64) % 2 ^ 64 / 4 = i := by
  omega

public theorem idx32_bv_x (i : BitVec 64) (h : i.toNat < 2 ^ 60) :
    (i * 4#64).toNat / 4 = i.toNat := by
  bv_omega

public theorem idx32_add_bv_x (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 60) :
    ((a + b) * 4#64).toNat / 4 = a.toNat + b.toNat := by
  bv_omega

public theorem idx32_add3_bv_x (a b c : BitVec 64) (h : a.toNat + b.toNat + c.toNat < 2 ^ 60) :
    ((a + b + c) * 4#64).toNat / 4 = a.toNat + b.toNat + c.toNat := by
  bv_omega

public theorem getElem_eq_idx_x {α : Type} (xs : List α) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) : xs[a] = xs[b] := by
  subst h; rfl

public theorem bv_setWidth64_toNat_x (x : BitVec 32) :
    (BitVec.setWidth 64 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_toNat_mod64_x (x : BitVec 32) :
    x.toNat % 2 ^ 64 = x.toNat :=
  Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))

public theorem take_set_self_snoc_x {α : Type} (xs : List α) (w : Nat) (v : α)
    (hw : w < xs.length) :
    (xs.set w v).take (w + 1) = xs.take w ++ [v] := by
  rw [List.take_add_one, List.getElem?_set_self hw, Option.toList_some,
    List.take_set_of_le (Nat.le_refl _)]

public theorem drop_set_of_lt_x {α : Type} (xs : List α) (w i : Nat) (v : α) (hw : w < i) :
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

public theorem getD_set_self_x {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

public theorem getD_set_ne_x {α : Type} (xs : List α) {i j : Nat} (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem getElem_eq_getD_u32_x (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) :
    xs[i] = xs.getD i 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

public theorem getElem_idx_eq_getD_x (xs : List (BitVec 32)) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (h : a = b) :
    xs[a] = xs.getD b 0#32 := by
  rw [getElem_eq_idx_x xs ha hb h, getElem_eq_getD_u32_x xs b hb]

public theorem slice32_snoc_x (xs : List (BitVec 32)) (off i : Nat) (hi : off + i < xs.length) :
    slice32 xs off (i + 1) = slice32 xs off i ++ [xs[off + i]] := by
  simp only [slice32]
  rw [List.take_add_one]
  have hlt : i < (xs.drop off).length := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlt, Option.toList_some, List.getElem_drop]

public theorem slice32_set_snoc_x (xs : List (BitVec 32)) (lo o : Nat) (v : BitVec 32)
    (hlo : lo ≤ o) (ho : o < xs.length) :
    slice32 (xs.set o v) lo (o + 1 - lo) = slice32 xs lo (o - lo) ++ [v] := by
  have h1 : (xs.set o v).take (o + 1) = (xs.set o v).take lo ++
      slice32 (xs.set o v) lo (o + 1 - lo) := by
    conv => lhs; rw [show o + 1 = lo + (o + 1 - lo) by omega, List.take_add]
    rfl
  have h2 : xs.take o = xs.take lo ++ slice32 xs lo (o - lo) := by
    conv => lhs; rw [show o = lo + (o - lo) by omega, List.take_add]
    rfl
  rw [take_set_self_snoc_x xs o v ho, List.take_set_of_le hlo, h2, List.append_assoc] at h1
  exact ((List.append_right_inj _).mp h1).symm

public theorem slice32_getElem_x (xs : List (BitVec 32)) (off len j : Nat)
    (hj : j < (slice32 xs off len).length) :
    (slice32 xs off len)[j]'hj = xs[off + j]'(by simp [slice32] at hj; omega) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
  have hjLen : j < len := by simp [slice32] at hj; omega
  have hjOff : j < xs.length - off := by simp [slice32] at hj; omega
  simp [slice32, List.getElem?_take_of_lt hjLen, List.getElem?_drop]

public theorem bv32_ushr1_toNat_x (x : BitVec 32) :
    (x >>> (1 : BitVec 32)).toNat = x.toNat / 2 := by
  change (x >>> (1 : BitVec 32).toNat).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight]; rfl

public theorem bv32_xor1_toNat_x (p : BitVec 32) :
    (p ^^^ 1#32).toNat = p.toNat ^^^ 1 :=
  BitVec.toNat_xor p 1#32

/-! ## 2. `vxg2_popcnt32`, `vxg2_expected_mask64`, `vxg2_copy_u32`, `vxg2_zero_u32` -/

public theorem vxg2_popcnt32_wp (Γ : Env) :
    ∀ xs m Q X, vxg2Popcnt32Spec xs m Q X → Func.wp Γ vxg2_popcnt32_body xs m Q X := by
  rintro ⟨x, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp vxg2_popcnt32_body vxg2Popcnt32Spec at *
  sym =>
    fsteps
    tactic => exact hQ

public theorem vxg2_expected_mask64_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ExpectedMask64Spec xs m Q X → Func.wp Γ vxg2_expected_mask64_body xs m Q X := by
  rintro ⟨k, rhs, ⟨⟩⟩ mem Q X hQ
  unfold Func.wp vxg2_expected_mask64_body vxg2ExpectedMask64Spec at *
  have hk_ne : ∀ n < 10, k ≠ BitVec.ofNat 32 n → k.toNat ≠ n := by
    intro n hn hne heq
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym =>
    fsteps
    all_goals
      tactic =>
        try subst k
        unfold parityMask64 at hQ
        by_cases hr : rhs = 0#32
        · subst hr; simp_all
        · have hrB : (rhs != 0#32) = true := bne_iff_ne.mpr hr
          have hk1 := hk_ne 1 (by decide)
          have hk2 := hk_ne 2 (by decide)
          have hk3 := hk_ne 3 (by decide)
          have hk4 := hk_ne 4 (by decide)
          have hk5 := hk_ne 5 (by decide)
          have hk6 := hk_ne 6 (by decide)
          simp_all

public theorem vxg2_copy_u32_wp (Γ : Env) :
    ∀ xs m Q X, vxg2CopySpec xs m Q X → Func.wp Γ vxg2_copy_u32_body xs m Q X := by
  rintro ⟨dst, src, n, ⟨⟩⟩ mem Q X ⟨ds, ss, R, hm, hnd, hns, hfd, hfs, hQ⟩
  unfold Func.wp vxg2_copy_u32_body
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
              simp only [idx32_bv_x _ hi60] at hpkeq
              refine ⟨pk, by omega, by omega, ?_, ?_, by framecalc⟩
              · rw [hi1, hpkeq, take_set_self_snoc_x _ _ _ (by omega), htk,
                  List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
              · rw [hpkeq, drop_set_of_lt_x _ _ _ _ (by omega), hdr]
          · tactic =>
              have heq : i.toNat = n.toNat := by omega
              exact hQ ds' ml hdl (heq ▸ htk) hdr hml

public theorem vxg2_zero_u32_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ZeroSpec xs m Q X → Func.wp Γ vxg2_zero_u32_body xs m Q X := by
  rintro ⟨arr, n, ⟨⟩⟩ mem Q X ⟨as0, R, hm, hn, hf, hQ⟩
  unfold Func.wp vxg2_zero_u32_body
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
              simp only [idx32_bv_x _ hi60] at hpkeq
              refine ⟨pk, by omega, by omega, fun k hk => ?_, by framecalc⟩
              rw [hi1] at hk
              rw [hpkeq]
              by_cases hki : k = i.toNat
              · subst hki; exact getD_set_self_x _ _ _ _ (by omega)
              · rw [getD_set_ne_x _ _ _ (Ne.symm hki)]; exact hzero k (by omega)
          · tactic =>
              have heq : i.toNat = n.toNat := by omega
              exact hQ as' ml hal (heq ▸ hzero) hml

public theorem vxg2_clear_marks_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ClearMarksSpec xs m Q X → Func.wp Γ vxg2_clear_marks_body xs m Q X := by
  rintro ⟨mrk, tq, tcnt, ⟨⟩⟩ mem Q X
    ⟨ms, qs, nv, R, hm, htcnt, hnv, hfm, hfq, hqBnd, hcov, hQ⟩
  unfold Func.wp vxg2_clear_marks_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml => ∃ ms' : List (BitVec 32),
          ms'.length = ms.length ∧
          i.toNat ≤ tcnt.toNat ∧
          (∀ v < nv, ms'.getD v 0#32 ≠ 0#32 →
            ∃ k, i.toNat ≤ k ∧ k < tcnt.toNat ∧ (qs.getD k 0#32).toNat = v) ∧
          (array (t := i32) mrk ms' ⋆ array (t := i32) tq qs ⋆ R) ml)
        (fun (i, ()) _ => tcnt.toNat - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic =>
            refine ⟨ms, rfl, Nat.zero_le _, fun v hv hne => ?_, hm⟩
            obtain ⟨k, hk, heq⟩ := hcov v hv hne
            exact ⟨k, Nat.zero_le _, hk, heq⟩
      · rcases hi with ⟨ms', hmlen, hle, hrem, hml⟩
        sym =>
          fsteps
          · ftactic =>
              have hiLt := hc
              have hiIdx : (i * 4#64).toNat / 4 = i.toNat := idx32_bv_x i (by omega)
              have hvLt : (qs.getD i.toNat 0#32).toNat < nv := hqBnd i.toNat hiLt
              have hidxM : ((BitVec.setWidth 64 qs[(i * 4#64).toNat / 4]) * 4#64).toNat / 4 =
                  (qs.getD i.toNat 0#32).toNat := by
                rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x,
                  getElem_idx_eq_getD_x qs (by omega) (by omega) hiIdx]; omega),
                  bv_setWidth64_toNat_x, getElem_idx_eq_getD_x qs (by omega) (by omega) hiIdx]
              have hstoreM : ((BitVec.setWidth 64 qs[(i * 4#64).toNat / 4]) * 4#64).toNat / 4 <
                  ms'.length := by rw [hidxM]; omega
              have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
              sym =>
                fsteps
                · tactic => omega
                · tactic =>
                    rename_i m1 pk hpkeq hlenPk hmem1
                    simp only [getElem_eq_getD_u32_x, hiIdx] at hpkeq
                    refine ⟨pk, by omega, by omega, fun v hv hne => ?_, by framecalc⟩
                    rw [hi1]
                    rw [hpkeq] at hne
                    by_cases hvq : v = (qs.getD i.toNat 0#32).toNat
                    · subst hvq
                      rw [getD_set_self_x _ _ _ _ (by omega)] at hne
                      exact absurd rfl hne
                    · rw [getD_set_ne_x _ _ _ (Ne.symm hvq)] at hne
                      obtain ⟨k, hki, hkt, hkval⟩ := hrem v hv hne
                      have hne_ki : k ≠ i.toNat := fun h => hvq (h ▸ hkval).symm
                      exact ⟨k, by omega, hkt, hkval⟩
          · tactic =>
              have heq : i.toNat = tcnt.toNat := by omega
              refine hQ ms' ml hmlen (fun v hv => ?_) hml
              refine Classical.byContradiction fun hne => ?_
              obtain ⟨k, hki, hkt, _⟩ := hrem v hv hne
              omega

/-! ## 3. `vxg2_append_clause` & `vxg2_scan_clauses` -/

public theorem decodeClauseAt_congr_ge {ws1 ws2 : List (BitVec 32)} {pos posEnd : Nat}
    (hp : pos < posEnd) (hb : pos + 1 + (ws1.getD pos 0#32).toNat ≤ posEnd)
    (hle1 : posEnd ≤ ws1.length) (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    decodeClauseAt ws1 pos = decodeClauseAt ws2 pos := by
  have hlen : ws1.getD pos 0#32 = ws2.getD pos 0#32 := heq pos (Nat.le_refl _) hp
  unfold decodeClauseAt
  rw [← hlen]
  congr 1
  apply List.ext_getElem
  · simp only [slice32, List.length_take, List.length_drop]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  · intro j hj1 hj2
    have hjLt : j < (ws1.getD pos 0#32).toNat := by
      simp only [slice32, List.length_take, List.length_drop] at hj1; omega
    rw [slice32_getElem_x ws1 (pos + 1) _ j hj1,
      slice32_getElem_x ws2 (pos + 1) _ j hj2,
      getElem_eq_getD_u32_x ws1 (pos + 1 + j) (by omega),
      getElem_eq_getD_u32_x ws2 (pos + 1 + j) (by omega)]
    exact heq (pos + 1 + j) (by omega) (by omega)

public theorem scanClausesRel_congr_ge {ws1 ws2 : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws1 twoNv pos posEnd offs cls)
    (hle2 : posEnd ≤ ws2.length)
    (heq : ∀ k, pos ≤ k → k < posEnd → ws1.getD k 0#32 = ws2.getD k 0#32) :
    ScanClausesRel ws2 twoNv pos posEnd offs cls := by
  induction h with
  | nil p => exact .nil p
  | @cons p pEnd os cs hp hlen hp32 hlits hrest ih =>
    have hb_rest := scanClausesRel_bounds hlen hrest
    have hpLt : p < pEnd := by omega
    have hlenLe : p + 1 + (ws1.getD p 0#32).toNat ≤ pEnd := by omega
    have hgetEq : ws2.getD p 0#32 = ws1.getD p 0#32 := (heq p (Nat.le_refl _) hpLt).symm
    have hdecEq : decodeClauseAt ws2 p = decodeClauseAt ws1 p :=
      (decodeClauseAt_congr_ge hpLt hlenLe hb_rest.2.1 hle2 heq).symm
    rw [← hdecEq]
    refine .cons (by omega) (by rw [hgetEq]; omega) hp32
      (by rw [hdecEq]; exact hlits)
      (by rw [hgetEq]; exact ih hle2 (fun k hk1 hk2 => heq k (by omega) hk2))

public theorem vxg2_append_clause_wp (Γ : Env) :
    ∀ xs m Q X, vxg2AppendClauseSpec xs m Q X → Func.wp Γ vxg2_append_clause_body xs m Q X := by
  rintro ⟨outCnf, litsPtr, clen, ⟨⟩⟩ mem Q X
    ⟨outWs, litWs, nv, F0, Facc, R, hm, houtLen, hclenLe, hlitLt60, hdec, hinv, hlitsBnd, hent, hQ⟩
  rcases hdec with ⟨_, hmagic, hnvEq, hnv28, htot4, htotLe, offs, hoffsLen, hscanTk⟩
  let curNc := (outWs.getD 2 0#32).toNat
  let wpos := (outWs.getD 3 0#32).toNat
  have hget2 := getElem_eq_getD_u32_x outWs 2 (by omega)
  have hget3 := getElem_eq_getD_u32_x outWs 3 (by omega)
  have hscan : ScanClausesRel outWs (2 * nv) 4 wpos offs Facc :=
    scanClausesRel_untake htotLe hscanTk
  let keep0 : Q (0#64, ()) mem :=
    hQ 0#64 outWs mem houtLen (Or.inl rfl)
      ⟨Facc, ⟨by omega, hmagic, hnvEq, hnv28, htot4, htotLe, offs, hoffsLen, hscanTk⟩, hinv⟩ hm
  unfold Func.wp vxg2_append_clause_body
  sym =>
    fsteps_nogrp
    · tactic => exact keep0
    · tactic => exact keep0
    · tactic => exact keep0
    · ftactic =>
        rename_i pk0 hpkeq0 hlen0 hmem0
        simp only [getElem_eq_getD_u32_x,
          show (8 : Nat) / 4 = 2 from rfl,
          show (12 : Nat) / 4 = 3 from rfl,
          show (1 : BitVec 64).toNat = 1 from rfl,
          show (1024 : BitVec 64).toNat = 1024 from rfl,
          show (16384 : BitVec 64).toNat = 16384 from rfl] at *
        have h8_4 : (8 : Nat) / 4 = 2 := rfl
        have h12_4 : (12 : Nat) / 4 = 3 := rfl
        have hclen1024 : clen.toNat ≤ 1024 := by omega
        have hnc2 : (outWs.getD 2 0#32).toNat < 2 ^ 32 := (outWs.getD 2 0#32).isLt
        have hnc3 : (outWs.getD 3 0#32).toNat < 2 ^ 32 := (outWs.getD 3 0#32).isLt
        have hncFit : curNc + 1 ≤ 16384 := by dsimp only [curNc]; omega
        have hwFit : wpos + 1 + clen.toNat ≤ 16384 := by dsimp only [wpos] at htotLe ⊢; omega
        change pk0 = outWs.set wpos (BitVec.setWidth 32 clen) at hpkeq0
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) ml => ∃ wsJ : List (BitVec 32),
            wsJ.length = 16384 ∧
            j.toNat ≤ clen.toNat ∧
            wsJ.take wpos = outWs.take wpos ∧
            wsJ.getD wpos 0#32 = BitVec.ofNat 32 clen.toNat ∧
            slice32 wsJ (wpos + 1) j.toNat = litWs.take j.toNat ∧
            (array (t := i32) outCnf wsJ ⋆ array (t := i32) litsPtr litWs ⋆ R) ml)
          (fun (j, ()) _ => clen.toNat - j.toNat)
          (fun J hJ => ?_) (fun J (j, ()) ml hj ih => ?_)
        · sym =>
            fsteps
            tactic =>
              refine ⟨pk0, by omega, Nat.zero_le _, ?_, ?_, by simp [slice32], by framecalc⟩
              · rw [hpkeq0, List.take_set_of_le (Nat.le_refl _)]
              · rw [hpkeq0, getD_set_self_x _ _ _ _ (by omega)]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        · rcases hj with ⟨wsJ, hwsJLen, hjLe, htkW, hhdrW, hslJ, hml⟩
          by_cases hjLt : j.toNat < clen.toNat
          · have hw64 : (BitVec.setWidth 64 (outWs.getD 3 0#32)).toNat = wpos :=
              bv_setWidth64_toNat_x (outWs.getD 3 0#32)
            have hw64' : (BitVec.setWidth 64 (outWs[12 / 4]'(by omega))).toNat = wpos := by
              rw [bv_setWidth64_toNat_x, getElem_eq_getD_u32_x outWs (12 / 4) (by omega), h12_4]
            have hdstIdx :
                (((BitVec.setWidth 64 (outWs[12 / 4]'(by omega))) + 1#64 + j) * 4#64).toNat / 4 =
                  wpos + 1 + j.toNat := by
              rw [idx32_add3_bv_x _ 1#64 j
                (by rw [hw64']; change wpos + 1 + j.toNat < 2 ^ 60; omega), hw64']
              rfl
            have hdstIdxG :
                (((BitVec.setWidth 64 (outWs.getD 3 0#32)) + 1#64 + j) * 4#64).toNat / 4 =
                  wpos + 1 + j.toNat := by
              rw [idx32_add3_bv_x _ 1#64 j
                (by rw [hw64]; change wpos + 1 + j.toNat < 2 ^ 60; omega), hw64]
              rfl
            have hdstLt :
                (((BitVec.setWidth 64 (outWs[12 / 4]'(by omega))) + 1#64 + j) * 4#64).toNat / 4 <
                  wsJ.length := by rw [hdstIdx]; omega
            have hsrcIdx : (j * 4#64).toNat / 4 = j.toNat := idx32_bv_x j (by omega)
            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
            sym =>
              fsteps
              · tactic => omega
              · tactic =>
                  rename_i pkJ hpkeqJ hlenJ hmemJ
                  simp only [getElem_eq_getD_u32_x, hdstIdxG, hsrcIdx] at hpkeqJ
                  rw [← getElem_eq_getD_u32_x litWs j.toNat (by omega)] at hpkeqJ
                  refine ⟨pkJ, by omega, by omega, ?_, ?_, ?_, by framecalc⟩
                  · rw [hpkeqJ, List.take_set_of_le (by omega), htkW]
                  · rw [hpkeqJ, getD_set_ne_x _ _ _ (by omega), hhdrW]
                  · have hsub : (wpos + 1 + j.toNat) + 1 - (wpos + 1) = j.toNat + 1 := by omega
                    have hsub0 : (wpos + 1 + j.toNat) - (wpos + 1) = j.toNat := by omega
                    have hslStep := slice32_set_snoc_x wsJ (wpos + 1)
                      (wpos + 1 + j.toNat) (litWs[j.toNat]'(by omega)) (by omega) (by omega)
                    rw [hsub, hsub0, hslJ] at hslStep
                    rw [hj1, hpkeqJ, hslStep, List.take_add_one,
                      List.getElem?_eq_getElem (by omega), Option.toList_some]
          · sym =>
              fsteps
              tactic =>
                rename_i pkNc hpkeqNc hlenNc hsep1 m2 pkTot hpkeqTot hlenTot hmemEnd
                have hjEq : j.toNat = clen.toNat := by omega
                have htkLen : (litWs.take clen.toNat).length = clen.toNat :=
                  List.length_take_of_le hclenLe
                have hslFull :
                    slice32 wsJ (wpos + 1) (litWs.take clen.toNat).length =
                      litWs.take clen.toNat := by
                  rw [htkLen, ← hjEq]; exact hslJ
                have hhdrW' :
                    wsJ.getD wpos 0#32 = BitVec.ofNat 32 (litWs.take clen.toNat).length := by
                  rw [htkLen]; exact hhdrW
                let newTot := wpos + 1 + clen.toNat
                have hscanWsJ : ScanClausesRel wsJ (2 * nv) 4 newTot
                    (offs ++ [BitVec.ofNat 32 wpos])
                    (Facc ++ [(litWs.take clen.toNat).map BitVec.toNat]) := by
                  have hsn := scanClausesRel_snoc hscan (by omega) (by rw [htkLen]; omega)
                    (by rw [htkLen]; omega) htkW hhdrW' hslFull hlitsBnd
                  rwa [htkLen] at hsn
                simp only [h8_4] at hpkeqNc
                simp only [h12_4] at hpkeqTot
                have hscanPk : ScanClausesRel pkTot (2 * nv) 4 newTot
                    (offs ++ [BitVec.ofNat 32 wpos])
                    (Facc ++ [(litWs.take clen.toNat).map BitVec.toNat]) :=
                  scanClausesRel_congr_ge hscanWsJ (by omega) (fun k hk4 _ => by
                    rw [hpkeqTot, getD_set_ne_x _ _ _ (by omega),
                      hpkeqNc, getD_set_ne_x _ _ _ (by omega)])
                have hget0 : pkTot.getD 0 0#32 = cnf1Magic := by
                  rw [hpkeqTot, getD_set_ne_x _ _ _ (by decide),
                    hpkeqNc, getD_set_ne_x _ _ _ (by decide)]
                  have h0 : (wsJ.take wpos)[0]? = (outWs.take wpos)[0]? :=
                    congrArg (·[0]?) htkW
                  rw [List.getElem?_take_of_lt (by omega),
                    List.getElem?_take_of_lt (by omega)] at h0
                  simpa [List.getD_eq_getElem?_getD, h0] using hmagic
                have hget1 : (pkTot.getD 1 0#32).toNat = nv := by
                  rw [hpkeqTot, getD_set_ne_x _ _ _ (by decide),
                    hpkeqNc, getD_set_ne_x _ _ _ (by decide)]
                  have h1 : (wsJ.take wpos)[1]? = (outWs.take wpos)[1]? :=
                    congrArg (·[1]?) htkW
                  rw [List.getElem?_take_of_lt (by omega),
                    List.getElem?_take_of_lt (by omega)] at h1
                  simpa [List.getD_eq_getElem?_getD, h1] using hnvEq.symm
                have hget2' : (pkTot.getD 2 0#32).toNat = curNc + 1 := by
                  rw [hpkeqTot, getD_set_ne_x _ _ _ (by decide),
                    hpkeqNc, getD_set_self_x _ _ _ _ (by omega)]
                  rw [BitVec.toNat_setWidth, BitVec.toNat_add, bv_setWidth64_toNat_x,
                    show (1#64).toNat = 1 from rfl]
                  dsimp only [curNc]; omega
                have hget3' : (pkTot.getD 3 0#32).toNat = newTot := by
                  rw [hpkeqTot, getD_set_self_x _ _ _ _ (by omega)]
                  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
                    bv_setWidth64_toNat_x, show (1#64).toNat = 1 from rfl]
                  dsimp only [newTot, wpos]; omega
                have hdecNew : Cnf1Decoded pkTot nv
                    (Facc ++ [(litWs.take clen.toNat).map BitVec.toNat]) := by
                  refine ⟨by omega, hget0, hget1.symm, hnv28, ?_, ?_,
                    offs ++ [BitVec.ofNat 32 wpos], ?_, ?_⟩
                  · rw [hget3']; omega
                  · rw [hget3']; omega
                  · rw [hget2', List.length_append, hoffsLen]; rfl
                  · rw [hget3']; exact scanClausesRel_take_self (by omega) hscanPk
                exact hQ 1#64 pkTot m2 (by omega) (Or.inr rfl)
                  ⟨_, hdecNew, vxg2StreamInv_snoc hinv hlitsBnd hent⟩ (by framecalc)

public theorem vxg2_scan_clauses_wp (Γ : Env) :
    ∀ xs m Q X, vxg2ScanClausesSpec xs m Q X → Func.wp Γ vxg2_scan_clauses_body xs m Q X := by
  rintro ⟨cnf, cnfWords, clOffs, cap, ⟨⟩⟩ mem Q X
    ⟨cs, os, R, hm, hcwords, hcap, hcsLt, hosLt, hQ⟩
  let fail0 : ∀ os' m', os'.length = os.length →
      (array (t := i32) cnf cs ⋆ array (t := i32) clOffs os' ⋆ R) m' → Q (0#64, ()) m' :=
    fun os' m' hol hm' => hQ 0#64 os' m' hol (Or.inl rfl) hm' (fun h => absurd h (by decide))
  unfold Func.wp vxg2_scan_clauses_body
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
        have hb6 := hc
        change ¬ cnfWords.toNat < 4 at hb0
        have hcs4 : 4 ≤ cs.length := by omega
        have hget0 := getElem_eq_getD_u32_x cs 0 (by omega)
        have hget1 := getElem_eq_getD_u32_x cs 1 (by omega)
        have hget2 := getElem_eq_getD_u32_x cs 2 (by omega)
        have hget3 := getElem_eq_getD_u32_x cs 3 (by omega)
        have hmagic : cs.getD 0 0#32 = cnf1Magic := by rw [← hget0]; exact hb1
        change ¬ 8192 < cs[1].toNat % 2 ^ 64 at hb2
        rw [bv32_toNat_mod64_x, hget1] at hb2
        have hnv : (cs.getD 1 0#32).toNat ≤ 8192 := by omega
        change ¬ cap.toNat < cs[2].toNat % 2 ^ 64 at hb3
        rw [bv32_toNat_mod64_x, hget2] at hb3
        have hncls : (cs.getD 2 0#32).toNat ≤ cap.toNat := by omega
        change ¬ cs[3].toNat % 2 ^ 64 < 4 at hb4
        rw [bv32_toNat_mod64_x, hget3] at hb4
        have htot4 : 4 ≤ (cs.getD 3 0#32).toNat := by omega
        change ¬ cnfWords.toNat < cs[3].toNat % 2 ^ 64 at hb5
        rw [bv32_toNat_mod64_x, hget3] at hb5
        have htotCs : (cs.getD 3 0#32).toNat ≤ cs.length := by omega
        change ¬ cap.toNat < cs[3].toNat % 2 ^ 64 at hb6
        rw [bv32_toNat_mod64_x, hget3] at hb6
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
                rw [bv32_toNat_mod64_x, hget2] at hciCond
                have hciLt : ci.toNat < nclsNat := hciCond
                change ¬ cs[3].toNat % 2 ^ 64 ≤ pos.toNat at hposCond
                rw [bv32_toNat_mod64_x, hget3] at hposCond
                have hposLtTot : pos.toNat < totNat := by omega
                have hposIdx : (pos * 4#64).toNat / 4 = pos.toNat := idx32_bv_x pos (by omega)
                have hposIdxN : pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = pos.toNat :=
                  idx32_nat_x pos.toNat (by omega)
                rw [getElem_idx_eq_getD_x cs (by omega) (by omega) hposIdxN, bv32_toNat_mod64_x]
                  at hfitCond
                have hsubEq : (2 ^ 64 - (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 +
                    cs[3].toNat) % 2 ^ 64 = totNat - (pos.toNat + 1) := by
                  change (2 ^ 64 - (pos.toNat + 1) % 2 ^ 64 + cs[3].toNat) % 2 ^ 64 = _
                  rw [hget3, Nat.mod_eq_of_lt (by omega : pos.toNat + 1 < 2 ^ 64)]
                  dsimp only [totNat]; omega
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
                    rw [getElem_idx_eq_getD_x cs (by omega) (by omega) hposIdx]; omega
                  sym =>
                    fsteps
                    · tactic => exact fail0 os' mlJ hol hml
                    · tactic =>
                        have hjCond : j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        rw [getElem_idx_eq_getD_x cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64_x] at hjCond
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        dsimp only [clLen]; omega
                    · tactic =>
                        have hjCond : j.toNat < cs[pos.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
                            2 ^ 64 := ‹_›
                        have hlitCond := hc
                        rw [getElem_idx_eq_getD_x cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64_x] at hjCond
                        have hjLt : j.toNat < clLen := hjCond
                        have hidxJ :
                            (pos.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                            pos.toNat + 1 + j.toNat := by omega
                        change ¬ cs[1].toNat % 2 ^ 64 * 2 % 2 ^ 64 ≤ _ at hlitCond
                        rw [bv32_toNat_mod64_x, hget1,
                          getElem_eq_idx_x cs (by omega) (by omega) hidxJ,
                          bv32_toNat_mod64_x, Nat.mod_eq_of_lt (by omega)] at hlitCond
                        have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                        refine ⟨rfl, by omega, fun l hl => ?_⟩
                        rw [hj1, slice32_snoc_x cs (pos.toNat + 1) j.toNat (by omega),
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
                        rw [getElem_idx_eq_getD_x cs (by omega) (by omega) hposIdxN,
                          bv32_toNat_mod64_x] at hjNot
                        have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe ⊢; omega
                        have hciIdx : (ci * 4#64).toNat / 4 = ci.toNat := idx32_bv_x ci (by omega)
                        simp only [hciIdx] at hpkeqO
                        have hci1 : (ci + 1).toNat = ci.toNat + 1 := by bv_omega
                        have hlenBv : (BitVec.setWidth 64 cs[(pos * 4#64).toNat / 4]).toNat =
                            clLen := by
                          rw [bv_setWidth64_toNat_x,
                            getElem_idx_eq_getD_x cs (by omega) (by omega) hposIdx]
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
                        rw [hci1, hposNext, hpkeqO, take_set_self_snoc_x _ _ _ (by omega), htrunc]
                        exact hstep
            · tactic => exact fail0 os' ml hol hml
            · tactic =>
                rename_i hciNot
                have hposEnd := hc
                change ¬ ci.toNat < cs[2].toNat % 2 ^ 64 at hciNot
                rw [bv32_toNat_mod64_x, hget2] at hciNot
                have hciEq : ci.toNat = (cs.getD 2 0#32).toNat := by
                  dsimp only [nclsNat] at hciLe; omega
                have hposEq : pos.toNat = (cs.getD 3 0#32).toNat := by
                  have h1 := congrArg BitVec.toNat hposEnd
                  rw [bv_setWidth64_toNat_x, hget3] at h1; exact h1
                exact hQ 1#64 os' ml hol (Or.inr rfl) hml (fun _ =>
                  ⟨hcs4, hmagic, hnv, hncls, htot4, htotCs, htotCap, cls, by
                    rw [← hciEq, ← hposEq]; exact hscan⟩)

/-! ## 4. `vxg2_check_bcp_clause` & `vxg2_check_subsumed_slot` -/

public theorem vxg2_check_bcp_clause_wp (Γ : Env) :
    ∀ xs m Q X, vxg2CheckBcpClauseSpec xs m Q X →
      Func.wp Γ vxg2_check_bcp_clause_body xs m Q X := by
  rintro ⟨cnf, cOff, ulit, vals, ⟨⟩⟩ mem Q X
    ⟨cs, vs, nv, R, hm, hcLt, hcBnd, hlitsLt, hvsLen, hfCs, hfVs, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  have hcIdx0 : (cOff * 4#64).toNat / 4 = cOff.toNat := idx32_bv_x cOff (by omega)
  have hcIdx0N : cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cOff.toNat :=
    idx32_nat_x cOff.toNat (by omega)
  have hcl_in : ∀ j < clLen, cOff.toNat + 1 + j < cs.length := by
    intro j hj; dsimp only [clLen] at hj; omega
  have hlit_j : ∀ j (hj : j < clLen), (cs[cOff.toNat + 1 + j]'(hcl_in j hj)).toNat < 2 * nv := by
    intro j hj
    apply hlitsLt
    unfold decodeClauseAt
    have hlt_sl : j < (slice32 cs (cOff.toNat + 1) clLen).length := by simp [slice32]; omega
    rw [← slice32_getElem_x cs (cOff.toNat + 1) clLen j hlt_sl]
    exact List.mem_map_of_mem (List.getElem_mem hlt_sl)
  unfold Func.wp vxg2_check_bcp_clause_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ clLen ∧
          ∀ l ∈ (slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat,
            l = ulit.toNat ∨ vs.getD (l ^^^ 1) 0#32 ≠ 0#32)
        (fun (j, ()) _ => clLen - j.toNat)
        (fun J hJ => ?_) (fun J (j, ()) ml hj ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩
      · rcases hj with ⟨rfl, hjLe, hjInv⟩
        have hcBnd' : cOff.toNat + 1 + cs[(cOff * 4#64).toNat / 4].toNat ≤ cs.length := by
          rw [getElem_idx_eq_getD_x cs (by omega) hcLt hcIdx0]; exact hcBnd
        by_cases hjLt : j.toNat < clLen
        · have hjCondB : j.toNat < cs[cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := by
            rw [getElem_idx_eq_getD_x cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64_x]; exact hjLt
          have hjIn := hcl_in j.toNat hjLt
          have hl2 := hlit_j j.toNat hjLt
          have hidxC : ((cOff + 1#64 + j) * 4#64).toNat / 4 = cOff.toNat + 1 + j.toNat :=
            idx32_add3_bv_x cOff 1#64 j (by change cOff.toNat + 1 + j.toNat < 2 ^ 60; omega)
          have hvalIdx : ((BitVec.setWidth 64
              (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] ^^^ 1#32)) *
              4#64).toNat / 4 = (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat ^^^ 1 := by
            rw [getElem_eq_idx_x cs (by omega) hjIn hidxC]
            have hxLt := xor1_lt_even hl2 (by omega)
            rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x, bv32_xor1_toNat_x]; omega),
              bv_setWidth64_toNat_x, bv32_xor1_toNat_x]
          have hloadVs : ((BitVec.setWidth 64
              (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] ^^^ 1#32)) *
              4#64).toNat / 4 < vs.length := by
            rw [hvalIdx]; have := xor1_lt_even hl2 (by omega); omega
          have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
          sym =>
            fsteps
            · tactic => exact Or.inl rfl
            · tactic => intro h; exact absurd h (by decide)
            · tactic => dsimp only [clLen]; omega
            · tactic =>
                have hvsNz := hc
                have hidxCN : (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                    4 = cOff.toNat + 1 + j.toNat := by omega
                simp only [getElem_eq_getD_u32_x, hidxCN] at hvsNz
                rw [← getElem_eq_getD_u32_x cs _ hjIn, bv32_xor1_toNat_x] at hvsNz
                refine ⟨rfl, by omega, fun l hl => ?_⟩
                rw [hj1, slice32_snoc_x cs (cOff.toNat + 1) j.toNat hjIn,
                  List.map_append, List.mem_append] at hl
                rcases hl with hl1 | hl2_mem
                · exact hjInv l hl1
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl2_mem
                  subst hl2_mem; exact Or.inr hvsNz
            · tactic => dsimp only [clLen]; omega
            · tactic =>
                have hlEq := hc
                have hidxCN : (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                    cOff.toNat + 1 + j.toNat := by omega
                refine ⟨rfl, by omega, fun l hl => ?_⟩
                rw [hj1, slice32_snoc_x cs (cOff.toNat + 1) j.toNat hjIn,
                  List.map_append, List.mem_append] at hl
                rcases hl with hl1 | hl2_mem
                · exact hjInv l hl1
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl2_mem
                  subst hl2_mem
                  rw [getElem_eq_idx_x cs (by omega) hjIn hidxCN] at hlEq
                  exact Or.inl (congrArg BitVec.toNat hlEq)
        · have hjNotB : ¬ j.toNat < cs[cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
              2 ^ 64 := by
            rw [getElem_idx_eq_getD_x cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64_x]; exact hjLt
          sym =>
            fsteps
            · tactic => exact Or.inr rfl
            · tactic =>
                intro _
                have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe hjLt; omega
                unfold decodeClauseAt; dsimp only [clLen] at hjEq
                rw [← hjEq]; exact hjInv

private theorem lit_mem_xorMaskClause_of_hit {vws : List (BitVec 32)} {k m : BitVec 32}
    {lit : BitVec 32} {t : Nat} (hk6 : k.toNat ≤ 6) (hk : k.toNat ≤ vws.length) (ht : t < k.toNat)
    (hvar : vws[t]'(Nat.lt_of_lt_of_le ht hk) = (lit >>> (OfNat.ofNat 1 : BitVec 32)))
    (hpol : (lit &&& 1#32) = ((m >>> BitVec.ofNat 32 t) &&& 1#32)) :
    lit.toNat ∈ xorMaskClause ((vws.take k.toNat).map BitVec.toNat) m.toNat := by
  unfold xorMaskClause
  rw [List.mem_map]
  have hlen : ((vws.take k.toNat).map BitVec.toNat).length = k.toNat := by
    simp [List.length_take, Nat.min_eq_left hk]
  have htIn : t < vws.length := Nat.lt_of_lt_of_le ht hk
  refine ⟨t, List.mem_range.mpr (by rw [hlen]; exact ht), ?_⟩
  have hget : ((vws.take k.toNat).map BitVec.toNat)[t]?.getD 0 = (vws[t]'htIn).toNat := by
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact ht), Option.getD_some,
      List.getElem_map, List.getElem_take]
  have hsh1 : (lit >>> (OfNat.ofNat 1 : BitVec 32)).toNat = lit.toNat / 2 :=
    bv32_ushr1_toNat_x lit
  rw [hget, hvar, hsh1]
  have hl_and : (lit &&& 1#32).toNat = lit.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod lit.toNat
  have hm_sh : (m >>> BitVec.ofNat 32 t) = (m >>> t) := by
    have ht32 : (BitVec.ofNat 32 t).toNat = t := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, ht32]
  have hm_and : (((m >>> BitVec.ofNat 32 t) &&& 1#32)).toNat = (m.toNat >>> t) % 2 := by
    rw [hm_sh, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    exact Nat.and_one_is_mod (m.toNat >>> t)
  have heq_mod : lit.toNat % 2 = (m.toNat >>> t) % 2 := by
    rw [← hl_and, ← hm_and, hpol]
  unfold mkLit
  have h01 : lit.toNat % 2 = 0 ∨ lit.toNat % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rw [← heq_mod, h0]; simp; omega
  · rw [← heq_mod, h1]; simp; omega

public theorem vxg2_check_subsumed_slot_wp (Γ : Env) :
    ∀ xs m Q X, vxg2CheckSubsumedSlotSpec xs m Q X →
      Func.wp Γ vxg2_check_subsumed_slot_body xs m Q X := by
  rintro ⟨cnf, cOff, vals, varsPtr, k, m, ⟨⟩⟩ mem Q X
    ⟨cs, vs, vws, nv, R, hm, hcLt, hcBnd, hlitsLt, hk6, hkLen, hmLt, hvBnd, hvsLen,
      hfCs, hfVs, hfVw, hQ⟩
  let clLen := (cs.getD cOff.toNat 0#32).toNat
  let varList := (vws.take k.toNat).map BitVec.toNat
  have hcIdx0 : (cOff * 4#64).toNat / 4 = cOff.toNat := idx32_bv_x cOff (by omega)
  have hcIdx0N : cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cOff.toNat :=
    idx32_nat_x cOff.toNat (by omega)
  have hcl_in : ∀ j < clLen, cOff.toNat + 1 + j < cs.length := by
    intro j hj; dsimp only [clLen] at hj; omega
  have hlit_j : ∀ j (hj : j < clLen), (cs[cOff.toNat + 1 + j]'(hcl_in j hj)).toNat < 2 * nv := by
    intro j hj
    apply hlitsLt
    unfold decodeClauseAt
    have hlt_sl : j < (slice32 cs (cOff.toNat + 1) clLen).length := by simp [slice32]; omega
    rw [← slice32_getElem_x cs (cOff.toNat + 1) clLen j hlt_sl]
    exact List.mem_map_of_mem (List.getElem_mem hlt_sl)
  unfold Func.wp vxg2_check_subsumed_slot_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml => ml = mem ∧ j.toNat ≤ clLen ∧
          ClauseSubsumesXorMask vs varList m.toNat
            ((slice32 cs (cOff.toNat + 1) j.toNat).map BitVec.toNat))
        (fun (j, ()) _ => clLen - j.toNat)
        (fun J hJ => ?_) (fun J (j, ()) ml hj ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ h => by simp [slice32] at h⟩
      · rcases hj with ⟨rfl, hjLe, hjSub⟩
        have hcBnd' : cOff.toNat + 1 + cs[(cOff * 4#64).toNat / 4].toNat ≤ cs.length := by
          rw [getElem_idx_eq_getD_x cs (by omega) hcLt hcIdx0]; exact hcBnd
        by_cases hjLt : j.toNat < clLen
        · have hjCondB : j.toNat < cs[cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat % 2 ^ 64 := by
            rw [getElem_idx_eq_getD_x cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64_x]; exact hjLt
          have hjIn := hcl_in j.toNat hjLt
          have hl2 := hlit_j j.toNat hjLt
          have hidxC : ((cOff + 1#64 + j) * 4#64).toNat / 4 = cOff.toNat + 1 + j.toNat :=
            idx32_add3_bv_x cOff 1#64 j (by change cOff.toNat + 1 + j.toNat < 2 ^ 60; omega)
          have hvalIdx : ((BitVec.setWidth 64
              (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] ^^^ 1#32)) * 4#64).toNat / 4 =
              (cs[cOff.toNat + 1 + j.toNat]'hjIn).toNat ^^^ 1 := by
            rw [getElem_eq_idx_x cs (by omega) hjIn hidxC]
            have := xor1_lt_even hl2 (by omega)
            rw [idx32_bv_x _ (by rw [bv_setWidth64_toNat_x, bv32_xor1_toNat_x]; omega),
              bv_setWidth64_toNat_x, bv32_xor1_toNat_x]
          have hloadVs : ((BitVec.setWidth 64
              (cs[((cOff + 1#64 + j) * 4#64).toNat / 4] ^^^ 1#32)) * 4#64).toNat / 4 <
              vs.length := by
            rw [hvalIdx]; have := xor1_lt_even hl2 (by omega); omega
          have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            fstep
            fsteps_nogrp
            · fstep
              ftactic =>
                let curLit := cs[((cOff + 1#64 + j) * 4#64).toNat / 4]
                refine wp_loop_inv (ts := [i64])
                  (fun (t, ()) mlT => mlT = ml ∧ t.toNat ≤ k.toNat)
                  (fun (t, ()) _ => k.toNat - t.toNat)
                  (fun Jt hJt => ?_) (fun Jt (t, ()) mlT ht ihT => ?_)
                · sym =>
                    fsteps
                    tactic => exact ⟨rfl, Nat.zero_le _⟩
                · rcases ht with ⟨rfl, htLe⟩
                  sym =>
                    fsteps
                    · tactic => dsimp only [clLen]; omega
                    · tactic =>
                        have htCond : t.toNat < k.toNat % 2 ^ 64 := ‹_›
                        rw [bv32_toNat_mod64_x] at htCond
                        have htIdx : t.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4 = t.toNat :=
                          idx32_nat_x t.toNat (by omega)
                        have hidxCN : (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                            4 = cOff.toNat + 1 + j.toNat := by omega
                        simp only [getElem_eq_getD_u32_x, htIdx, hidxCN] at *
                        have hvarEq :
                            vws.getD t.toNat 0#32 =
                              (cs.getD (cOff.toNat + 1 + j.toNat) 0#32) >>>
                                (OfNat.ofNat 1 : BitVec 32) := ‹_›
                        have hpolEq := hc
                        have htMod : t.toNat % 2 ^ 32 % 32 = t.toNat := by omega
                        have hshEq : (m >>> BitVec.ofNat 32 t.toNat) = (m >>> t.toNat) := by
                          rw [BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by omega)]
                        rw [htMod, ← hshEq] at hpolEq
                        rw [← getElem_eq_getD_u32_x vws t.toNat (by omega),
                          ← getElem_eq_getD_u32_x cs _ hjIn] at hvarEq
                        rw [← getElem_eq_getD_u32_x cs _ hjIn] at hpolEq
                        refine ⟨trivial, by omega, fun l hl => ?_⟩
                        rw [hj1, slice32_snoc_x cs (cOff.toNat + 1) j.toNat hjIn,
                          List.map_append, List.mem_append] at hl
                        rcases hl with hl1 | hl2_m
                        · exact hjSub l hl1
                        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl2_m
                          subst hl2_m
                          exact Or.inr (lit_mem_xorMaskClause_of_hit hk6 hkLen htCond hvarEq
                            hpolEq)
                    · tactic =>
                        have htCond : t.toNat < k.toNat % 2 ^ 64 := ‹_›
                        rw [bv32_toNat_mod64_x] at htCond
                        have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
                        omega
                    · tactic =>
                        have htCond : t.toNat < k.toNat % 2 ^ 64 := ‹_›
                        rw [bv32_toNat_mod64_x] at htCond
                        have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
                        exact ⟨rfl, by omega⟩
                    · tactic =>
                        have htCond : t.toNat < k.toNat % 2 ^ 64 := ‹_›
                        rw [bv32_toNat_mod64_x] at htCond
                        have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
                        omega
                    · tactic =>
                        have htCond : t.toNat < k.toNat % 2 ^ 64 := ‹_›
                        rw [bv32_toNat_mod64_x] at htCond
                        have ht1 : (t + 1).toNat = t.toNat + 1 := by bv_omega
                        exact ⟨rfl, by omega⟩
                    · tactic => exact Or.inl rfl
                    · tactic => intro h; exact absurd h (by decide)
            · tactic => dsimp only [clLen]; omega
            · tactic =>
                have hvsNz := hc
                have hidxCN : (cOff.toNat + 1 + j.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 /
                    4 = cOff.toNat + 1 + j.toNat := by omega
                simp only [getElem_eq_getD_u32_x, hidxCN] at hvsNz
                rw [← getElem_eq_getD_u32_x cs _ hjIn, bv32_xor1_toNat_x] at hvsNz
                refine ⟨rfl, by omega, fun l hl => ?_⟩
                rw [hj1, slice32_snoc_x cs (cOff.toNat + 1) j.toNat hjIn,
                  List.map_append, List.mem_append] at hl
                rcases hl with hl1 | hl2_m
                · exact hjSub l hl1
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl2_m
                  subst hl2_m; exact Or.inl hvsNz
        · have hjNotB : ¬ j.toNat < cs[cOff.toNat * (4 % 2 ^ 64) % 2 ^ 64 / 4].toNat %
              2 ^ 64 := by
            rw [getElem_idx_eq_getD_x cs (by omega) hcLt hcIdx0N, bv32_toNat_mod64_x]; exact hjLt
          sym =>
            fsteps
            · tactic => exact Or.inr rfl
            · tactic =>
                intro _
                have hjEq : j.toNat = clLen := by dsimp only [clLen] at hjLe hjLt; omega
                unfold decodeClauseAt; dsimp only [clLen] at hjEq
                rw [← hjEq]; exact hjSub

end LeanQbe.T.Examples.Vibesat.Xor
