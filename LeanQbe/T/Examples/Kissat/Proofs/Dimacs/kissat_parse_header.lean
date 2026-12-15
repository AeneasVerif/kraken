/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dimacs
public import LeanQbe.T.Examples.Kissat.Src.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Soundness Proof for `kissat_parse_header` (`Proofs.Dimacs.kissat_parse_header`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dimacs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Src.Dimacs

private theorem ne_of_not_zext32_eq {bs : List UInt8} {idx : Nat} {k : UInt8}
    (hlt : idx < bs.length)
    (hne : ¬(BitVec.ofInt 8 (Int.ofBytes ((bs.drop idx).take 1))).setWidth 32 =
      BitVec.ofNat 32 k.toNat) :
    bs[idx] ≠ k := by
  have := ofInt_ofBytes_take1 bs idx hlt; grind

private theorem eq_of_zext32_eq {bs : List UInt8} {idx : Nat} {k : UInt8}
    (hlt : idx < bs.length)
    (heq : (BitVec.ofInt 8 (Int.ofBytes ((bs.drop idx).take 1))).setWidth 32 =
      BitVec.ofNat 32 k.toNat) :
    bs[idx] = k := by
  have := ofInt_ofBytes_take1 bs idx hlt; grind

private theorem parseHeaderAfterP_bad_cnf {bs bs1 : List UInt8} {j2 : Nat}
    (hge3 : j2 + 3 ≤ bs.length)
    (hws1 : skipWs1 bs1 = some (bs.drop j2))
    (hbad : bs[j2] ≠ 99 ∨ bs[j2 + 1] ≠ 110 ∨ bs[j2 + 2] ≠ 102) :
    parseHeaderAfterP bs1 = none := by
  have hr2 : bs.drop j2 = bs[j2] :: bs[j2 + 1] :: bs[j2 + 2] :: bs.drop (j2 + 3) := by
    rw [drop_eq_cons_of_lt (by omega), drop_eq_cons_of_lt (by omega),
      drop_eq_cons_of_lt (by omega)]
  rw [hr2] at hws1
  exact parseHeaderAfterP_of_ne hws1 hbad

private theorem sub_lt3_of_mod {cnf_ptr : BitVec 64} {j n : Nat}
    (hbound : cnf_ptr.toNat + n < 2 ^ 64) (hj : j ≤ n)
    (hlt : (2 ^ 64 - (cnf_ptr.toNat + j) % 2 ^ 64 + (cnf_ptr.toNat + n)) % 2 ^ 64 <
      BitVec.toNat (3 : BitVec 64)) :
    n - j < 3 := by
  grind

private theorem ge3_of_not_mod_sub_lt3 {cnf_ptr : BitVec 64} {j n : Nat}
    (hbound : cnf_ptr.toNat + n < 2 ^ 64) (hj : j ≤ n)
    (hlt : ¬(2 ^ 64 - (cnf_ptr.toNat + j) % 2 ^ 64 + (cnf_ptr.toNat + n)) % 2 ^ 64 <
      BitVec.toNat (3 : BitVec 64)) :
    j + 3 ≤ n := by
  grind

public theorem kissat_parse_header_wp (Γ : Env)
    (hSwc : Γ.Has "kissat_skip_ws_comments" kissatSkipWsCommentsSpec)
    (hWs1 : Γ.Has "kissat_skip_ws1" kissatSkipWs1Spec)
    (hNat : Γ.Has "kissat_read_nat" kissatReadNatSpec) :
    ∀ xs m Q X, kissatParseHeaderSpec xs m Q X →
      Func.wp Γ kissat_parse_header_body xs m Q X := by
  rintro ⟨cnf_ptr, cend, d_ptr, ⟨⟩⟩ m Q X ⟨d, bs, R, rfl, hbound, hm, hQ⟩
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_of_spec _ _ ?_
      dsimp only [LeanQbe.T.vals, Arg.val]
      apply hSwc
      · refine ⟨cnf_ptr, bs, 0, Eq (d.At d_ptr) ⋆ R, by simp, rfl, hbound, Nat.zero_le _,
          by fperm, fun j1 _ hj1 hdrop1 => ?_⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj1_eq : j1 = bs.length :=
                cursor_eq_of_mod_le_nat hbound hj1 (by assumption)
              have hnil : skipWsComments bs = [] := by
                simpa using hdrop1.symm.trans (by rw [hj1_eq, List.drop_length])
              rw [parseHeader_of_sw_nil hnil] at hQ; dsimp only at hQ
              exact hQ d m hm
          · ftactic =>
              have hj1_lt : j1 < bs.length :=
                cursor_lt_of_not_mod_le_nat hbound hj1 (by assumption)
              have hne112 : bs[j1] ≠ 112 :=
                ne_of_not_zext32_eq hj1_lt (by assumption)
              have hsw : skipWsComments bs = bs[j1] :: bs.drop (j1 + 1) := by
                simpa using hdrop1.symm.trans (drop_eq_cons_of_lt hj1_lt)
              rw [parseHeader_of_sw_ne112 hsw hne112] at hQ; dsimp only at hQ
              exact hQ d m hm
          · ftactic =>
              have hj1_lt : j1 < bs.length :=
                cursor_lt_of_not_mod_le_nat hbound hj1 (by assumption)
              have hb112 : bs[j1] = 112 :=
                eq_of_zext32_eq hj1_lt (by assumption)
              have hsw : skipWsComments bs = 112 :: bs.drop (j1 + 1) := by
                rw [← hb112]
                simpa using hdrop1.symm.trans (drop_eq_cons_of_lt hj1_lt)
              rw [parseHeader_of_sw_112 hsw] at hQ
              refine wp_call_of_spec _ _ ?_
              dsimp only [LeanQbe.T.vals, Arg.val]
              apply hWs1
              · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 (j1 + 1) }, cnf_ptr, bs,
                  j1 + 1, R, rfl, rfl, hbound, hj1_lt,
                  by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; fperm, ?_⟩
                cases hws1 : skipWs1 (bs.drop (j1 + 1)) with
                | none =>
                  rw [parseHeaderAfterP_of_none hws1] at hQ; dsimp only at hQ
                  dsimp only
                  sym =>
                    fsteps
                    ftactic =>
                      refine hQ { d with cur := cnf_ptr + BitVec.ofNat 64 (j1 + 1) } _ ?_
                      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; fperm
                | some rest2 =>
                  intro j2 m2 hj2 hj2l hdrop2 hm2
                  dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hlt3 := sub_lt3_of_mod hbound hj2l (by assumption)
                        have hlen := congrArg List.length hdrop2
                        simp only [List.length_drop] at hlen
                        have hshort : rest2.length < 3 := by omega
                        rw [parseHeaderAfterP_of_short hws1 hshort] at hQ; dsimp only at hQ
                        refine hQ { d with cur := cnf_ptr + BitVec.ofNat 64 j2 } _ ?_
                        fperm hm2
                    · ftactic =>
                        have hge3 := ge3_of_not_mod_sub_lt3 hbound hj2l (by assumption)
                        have hne99 : bs[j2] ≠ 99 :=
                          ne_of_not_zext32_eq (by omega : j2 < bs.length) (by assumption)
                        rw [← hdrop2] at hws1
                        rw [parseHeaderAfterP_bad_cnf hge3 hws1 (Or.inl hne99)] at hQ
                        dsimp only at hQ
                        refine hQ { d with cur := cnf_ptr + BitVec.ofNat 64 j2 } _ ?_
                        fperm hm2
                    · ftactic =>
                        have hge3 := ge3_of_not_mod_sub_lt3 hbound hj2l (by assumption)
                        have hne110 : bs[j2 + 1] ≠ 110 :=
                          ne_of_not_zext32_eq (by omega : j2 + 1 < bs.length) (by assumption)
                        rw [← hdrop2] at hws1
                        rw [parseHeaderAfterP_bad_cnf hge3 hws1 (Or.inr (Or.inl hne110))] at hQ
                        dsimp only at hQ
                        refine hQ { d with cur := cnf_ptr + BitVec.ofNat 64 j2 } _ ?_
                        fperm hm2
                    · ftactic =>
                        have hge3 := ge3_of_not_mod_sub_lt3 hbound hj2l (by assumption)
                        have hne102 : bs[j2 + 2] ≠ 102 :=
                          ne_of_not_zext32_eq (by omega : j2 + 2 < bs.length) (by assumption)
                        rw [← hdrop2] at hws1
                        rw [parseHeaderAfterP_bad_cnf hge3 hws1 (Or.inr (Or.inr hne102))] at hQ
                        dsimp only at hQ
                        refine hQ { d with cur := cnf_ptr + BitVec.ofNat 64 j2 } _ ?_
                        fperm hm2
                    · ftactic =>
                        have hge3 := ge3_of_not_mod_sub_lt3 hbound hj2l (by assumption)
                        have hc99 : bs[j2] = 99 :=
                          eq_of_zext32_eq (by omega : j2 < bs.length) (by assumption)
                        have hc110 : bs[j2 + 1] = 110 :=
                          eq_of_zext32_eq (by omega : j2 + 1 < bs.length) (by assumption)
                        have hc102 : bs[j2 + 2] = 102 :=
                          eq_of_zext32_eq (by omega : j2 + 2 < bs.length) (by assumption)
                        have hr2 : rest2 = 99 :: 110 :: 102 :: bs.drop (j2 + 3) := by
                          rw [← hdrop2, drop_eq_cons_of_lt (by omega),
                            drop_eq_cons_of_lt (by omega), drop_eq_cons_of_lt (by omega),
                            hc99, hc110, hc102]
                        have hws1' : skipWs1 (bs.drop (j1 + 1)) =
                            some (99 :: 110 :: 102 :: bs.drop (j2 + 3)) := by
                          rw [← hr2]; exact hws1
                        refine wp_call_of_spec _ _ ?_
                        dsimp only [LeanQbe.T.vals, Arg.val]
                        apply hWs1
                        · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 (j2 + 3) },
                            cnf_ptr, bs, j2 + 3, R, ?_, rfl, hbound, hge3, ?_, ?_⟩
                          · bv_omega
                          · rename_i hm_s; dsimp only at hm_s
                            rw [BitVec.ofNat_add, ← BitVec.add_assoc]; fperm hm_s
                          · cases hws2 : skipWs1 (bs.drop (j2 + 3)) with
                            | none =>
                              rw [parseHeaderAfterP_cnf_ws2_none hws1' hws2] at hQ
                              dsimp only at hQ
                              dsimp only
                              sym =>
                                fsteps
                                ftactic =>
                                  refine hQ { d with cur := cnf_ptr + BitVec.ofNat 64 (j2 + 3) }
                                    _ ?_
                                  rename_i hm_s; dsimp only at hm_s
                                  rw [BitVec.ofNat_add, ← BitVec.add_assoc]; fperm hm_s
                            | some bs4 =>
                              intro j4 m4 hj4 hj4l hdrop4 hm4
                              dsimp only
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_call_of_spec _ _ ?_
                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                  apply hNat
                                  · refine ⟨{ d with cur := cnf_ptr + BitVec.ofNat 64 j4 },
                                      cnf_ptr, bs, j4, R, rfl, rfl, hbound, hj4l,
                                      by fperm, ?_⟩
                                    rw [← hdrop4] at hws2
                                    cases hnat1 : parseNat (bs.drop j4) with
                                    | none =>
                                      rw [parseHeaderAfterP_cnf_nat1_none hws1' hws2 hnat1] at hQ
                                      dsimp only at hQ
                                      dsimp only
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          refine hQ
                                            { d with cur := cnf_ptr + BitVec.ofNat 64 j4 } _ ?_
                                          fperm
                                    | some p1 =>
                                      rcases p1 with ⟨mv, bs5⟩
                                      intro j5 m5 hmv_b hj5 hj5l hdrop5 hm5
                                      dsimp only
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_call_of_spec _ _ ?_
                                          dsimp only [LeanQbe.T.vals, Arg.val]
                                          apply hWs1
                                          · refine ⟨{ d with
                                                cur := cnf_ptr + BitVec.ofNat 64 j5,
                                                val := BitVec.ofNat 64 mv },
                                              cnf_ptr, bs, j5, R, rfl, rfl, hbound, hj5l,
                                              by fperm, ?_⟩
                                            cases hws3 : skipWs1 (bs.drop j5) with
                                            | none =>
                                              rw [← hdrop5] at hnat1
                                              rw [parseHeaderAfterP_cnf_ws3_none hws1' hws2 hnat1
                                                hws3] at hQ
                                              dsimp only at hQ
                                              dsimp only
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  refine hQ { d with
                                                    cur := cnf_ptr + BitVec.ofNat 64 j5,
                                                    val := BitVec.ofNat 64 mv } _ ?_
                                                  fperm
                                            | some bs6 =>
                                              intro j6 m6 hj6 hj6l hdrop6 hm6
                                              dsimp only
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine wp_call_of_spec _ _ ?_
                                                  dsimp only [LeanQbe.T.vals, Arg.val]
                                                  apply hNat
                                                  · refine ⟨{ d with
                                                        cur := cnf_ptr + BitVec.ofNat 64 j6,
                                                        val := BitVec.ofNat 64 mv },
                                                      cnf_ptr, bs, j6, R, rfl, rfl, hbound, hj6l,
                                                      by fperm, ?_⟩
                                                    rw [← hdrop6] at hws3
                                                    cases hnat2 : parseNat (bs.drop j6) with
                                                    | none =>
                                                      rw [← hdrop5] at hnat1
                                                      rw [parseHeaderAfterP_cnf_nat2_none hws1' hws2
                                                        hnat1 hws3 hnat2] at hQ
                                                      dsimp only at hQ
                                                      dsimp only
                                                      sym =>
                                                        fsteps
                                                        ftactic =>
                                                          refine hQ { d with
                                                            cur := cnf_ptr + BitVec.ofNat 64 j6,
                                                            val := BitVec.ofNat 64 mv } _ ?_
                                                          fperm
                                                    | some p2 =>
                                                      rcases p2 with ⟨nc, bs7⟩
                                                      intro j7 m7 hnc_b hj7 hj7l hdrop7 hm7
                                                      dsimp only
                                                      rw [← hdrop5] at hnat1
                                                      rw [parseHeaderAfterP_cnf_some hws1' hws2
                                                        hnat1 hws3 hnat2] at hQ
                                                      dsimp only at hQ
                                                      sym =>
                                                        fsteps
                                                        ftactic =>
                                                          refine hQ j7 _ hmv_b hnc_b hj7l
                                                            hdrop7 ?_
                                                          fperm

end LeanQbe.T.Examples.Kissat.Proofs.Dimacs
