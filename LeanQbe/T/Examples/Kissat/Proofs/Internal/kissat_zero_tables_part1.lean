/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_zero_tables_part1
public import LeanQbe.T.Examples.Kissat.Src.Internal
import LeanQbe.T.Examples.Kissat.Proofs.Internal.Basic
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_zero_tables_part1` (`Proofs.Internal.kissat_zero_tables_part1`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Internal

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Src.Internal
open scoped LeanQbe.T.FC

private structure Zt1L1 (mx : Nat) where
  i : BitVec 64
  vals : List (BitVec 8)
  wvals : List (BitVec 8)
  lmrk : List (BitVec 8)
  wvec : List (BitVec 32)
  repr : List (BitVec 32)
  tmk : List (BitVec 32)
  trc : List (BitVec 32)
  hi : i.toNat ≤ 2 * mx
  hlen : vals.length = 2 * mx ∧ wvals.length = 2 * mx ∧ lmrk.length = 2 * mx ∧
    wvec.length = 4 * mx ∧ repr.length = 2 * mx ∧ tmk.length = 2 * mx ∧ trc.length = 2 * mx
  hall : ∀ j < i.toNat,
    vals[j]? = some 0#8 ∧ wvals[j]? = some 0#8 ∧ lmrk[j]? = some 0#8 ∧
    wvec[2 * j]? = some 0#32 ∧ wvec[2 * j + 1]? = some 0#32 ∧
    repr[j]? = some (BitVec.ofNat 32 j) ∧ tmk[j]? = some 0#32 ∧ trc[j]? = some 0#32

private def zt1L1Mem (hp : BitVec 64) (h : FullHdr) (R1 : Mem 64 → Prop) {mx : Nat}
    (st : Zt1L1 mx) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values st.vals ⋆ array (t := i8) h.walk_vals st.wvals ⋆
    array (t := i8) h.lit_mark st.lmrk ⋆ array (t := i32) h.watch_vec st.wvec ⋆
    array (t := i32) h.repr st.repr ⋆ array (t := i32) h.tarjan_mark st.tmk ⋆
    array (t := i32) h.tarjan_reach st.trc ⋆ R1

private structure Zt1Fill (n : Nat) (v : BitVec 32) where
  k : BitVec 64
  xs : List (BitVec 32)
  hk : k.toNat ≤ n
  hxs : xs.length = n
  hall : ∀ j < k.toNat, xs[j]? = some v

private theorem zt1Fill_step {n : Nat} {v : BitVec 32} (st : Zt1Fill n v)
    (hlt : st.k.toNat < n) (hn : n < 2 ^ 64) :
    (st.k + 1#64).toNat ≤ n ∧ (st.xs.set st.k.toNat v).length = n ∧
      ∀ j < (st.k + 1#64).toNat, (st.xs.set st.k.toNat v)[j]? = some v := by
  have hk1 : (st.k + 1#64).toNat = st.k.toNat + 1 := by bv_omega
  refine ⟨by omega, by simp [st.hxs], fun j hj => ?_⟩
  rw [hk1] at hj
  by_cases hje : j = st.k.toNat
  · subst hje; exact List.getElem?_set_self (by rw [st.hxs]; exact hlt)
  · rw [List.getElem?_set_ne (Ne.symm hje)]; exact st.hall j (by omega)

private theorem zt1Fill_done {n : Nat} {v : BitVec 32} (st : Zt1Fill n v) (heq : st.k.toNat = n) :
    st.xs = List.replicate n v :=
  list_eq_replicate_of_forall st.hxs (by simpa [heq] using st.hall)

/-- WP soundness proof for `kissat_zero_tables_part1`. -/
public theorem kissat_zero_tables_part1_wp (Γ : Env) :
    ∀ a m Q X, kissatZeroTables1Spec a m Q X →
      Func.wp Γ kissat_zero_tables_part1_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, vals, wvals, lmrk, wvec, repr, tmk, trc, wstk, mstk, gu, ll, R,
      hmx, hmd, hwcap, hvl, hwvl, hlml, hwvc, hrp, htmk, htrc, hwk, hms, hgu, hll, hm, hQ⟩
  have hmx' := hmx; unfold dimacsBound at hmx'
  let mx := h.max_vars.toNat; let md := h.min_depth.toNat; let wcap := h.wcap.toNat
  let R1 := array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.min_stk mstk ⋆
    array (t := i32) h.glue_used gu ⋆ array (t := i32) h.last_learned ll ⋆ R
  have hnlits : (h.max_vars <<< OfNat.ofNat 1 : BitVec 64) = BitVec.ofNat 64 (2 * mx) :=
    bv64_shl_eq 1 (by omega)
  sym =>
    fsteps_nogrp; ftactic =>
      refine wp_while_record (proj := fun st : Zt1L1 mx => (st.i, ()))
        (μ := fun st => 2 * mx - st.i.toNat) (Inv := fun _ => True)
        (MemPred := zt1L1Mem hp h R1) (R := emp) ?_ ?_
      · intro J hJ; sym => fsteps; ftactic =>
          refine hJ ⟨0#64, vals, wvals, lmrk, wvec, repr, tmk, trc, Nat.zero_le _,
            ⟨hvl, hwvl, hlml, hwvc, hrp, htmk, htrc⟩, fun _ h0 => by cases h0⟩ m trivial ?_
          dsimp only [zt1L1Mem, R1]; framecalc
      · intro J st _ hst hm1 hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hilt : st.i.toNat < 2 * mx := by
                have hc' : st.i.toNat < (h.max_vars <<< OfNat.ofNat 1).toNat := by bv_omega
                rwa [hnlits, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 2 * mx < 2 ^ 64)] at hc'
              have hi1 : (st.i + 1#64).toNat = st.i.toNat + 1 := by bv_omega
              have hshl1 : (st.i <<< (1 : Nat)).toNat = 2 * st.i.toNat := by
                rw [bv64_shl_eq 1 (by omega), BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 2 * st.i.toNat < 2 ^ 64)]
              have hshl1_add : (st.i <<< (1 : Nat) + 1#64).toNat = 2 * st.i.toNat + 1 := by
                rw [BitVec.toNat_add, hshl1, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
              rcases st.hlen with ⟨hv, hwv, hlm, hwvc', hr, htk, htr⟩
              dsimp only [zt1L1Mem] at hm1
              have h1 := lt_of_lt_of_eq hilt hv.symm; have h2 := lt_of_lt_of_eq hilt hwv.symm
              have h3 := lt_of_lt_of_eq hilt hlm.symm
              have h4 : (st.i <<< (((1#32 : BitVec 32).signExtend 64).toNat % 64)).toNat <
                  st.wvec.length := by
                rw [hwvc', show (((1#32 : BitVec 32).signExtend 64).toNat % 64) = 1 from rfl, hshl1]
                omega
              have h5 : (st.i <<< (((1#32 : BitVec 32).signExtend 64).toNat % 64) + 1#64).toNat <
                  st.wvec.length := by
                rw [hwvc', show (((1#32 : BitVec 32).signExtend 64).toNat % 64) = 1 from rfl,
                  hshl1_add]
                omega
              have h6 := lt_of_lt_of_eq hilt hr.symm; have h7 := lt_of_lt_of_eq hilt htk.symm
              have h8 := lt_of_lt_of_eq hilt htr.symm
              have hl1 : st.vals.length ≤ 2 ^ 61 := by omega
              have hl2 : st.wvals.length ≤ 2 ^ 61 := by omega
              have hl3 : st.lmrk.length ≤ 2 ^ 61 := by omega
              have hl4 : st.wvec.length ≤ 2 ^ 61 := by omega
              have hl5 : st.repr.length ≤ 2 ^ 61 := by omega
              have hl6 : st.tmk.length ≤ 2 ^ 61 := by omega
              have hl7 : st.trc.length ≤ 2 ^ 61 := by omega
              sym =>
                fsteps; ftactic =>
                  simp only [show (((1#32 : BitVec 32).signExtend 64).toNat % 64) = 1 from rfl,
                    hshl1, hshl1_add, Nat.div_one] at *
                  refine hJ ⟨st.i + 1#64, st.vals.set st.i.toNat 0#8,
                    st.wvals.set st.i.toNat 0#8, st.lmrk.set st.i.toNat 0#8,
                    (st.wvec.set (2 * st.i.toNat) 0#32).set (2 * st.i.toNat + 1) 0#32,
                    st.repr.set st.i.toNat (st.i.setWidth 32), st.tmk.set st.i.toNat 0#32,
                    st.trc.set st.i.toNat 0#32, by omega,
                    ⟨by simp [hv], by simp [hwv], by simp [hlm], by simp [hwvc'], by simp [hr],
                      by simp [htk], by simp [htr]⟩, fun j hj => ?_⟩
                    _ (by rw [hi1]; omega) trivial ?_
                  · rw [hi1] at hj
                    by_cases hje : j = st.i.toNat
                    · subst hje
                      refine ⟨List.getElem?_set_self (by omega), List.getElem?_set_self (by omega),
                        List.getElem?_set_self (by omega),
                        by rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)],
                        List.getElem?_set_self (by rw [List.length_set]; omega), ?_,
                        List.getElem?_set_self (by omega), List.getElem?_set_self (by omega)⟩
                      rw [List.getElem?_set_self (by omega)]; congr 1
                    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := st.hall j (by omega)
                      simp only [List.getElem?_set_ne (Ne.symm hje),
                        List.getElem?_set_ne (by omega : 2 * st.i.toNat + 1 ≠ 2 * j),
                        List.getElem?_set_ne (by omega : 2 * st.i.toNat ≠ 2 * j),
                        List.getElem?_set_ne (by omega : 2 * st.i.toNat + 1 ≠ 2 * j + 1),
                        List.getElem?_set_ne (by omega : 2 * st.i.toNat ≠ 2 * j + 1)]
                      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
                  · dsimp only [zt1L1Mem]; first | exact ‹_› | framecalc
          · ftactic =>
              have hieq : st.i.toNat = 2 * mx := by
                have hc' : ¬ st.i.toNat < (h.max_vars <<< OfNat.ofNat 1).toNat := by bv_omega
                rw [hnlits, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : 2 * mx < 2 ^ 64)] at hc'
                have := st.hi; omega
              have hall' := st.hall; rw [hieq] at hall'
              rcases st.hlen with ⟨hv, hwv, hlm, hwvc', hr, htk, htr⟩
              have hvals_e := list_eq_replicate_of_forall hv fun j hj => (hall' j hj).1
              have hwvals_e := list_eq_replicate_of_forall hwv fun j hj => (hall' j hj).2.1
              have hlmrk_e := list_eq_replicate_of_forall hlm fun j hj => (hall' j hj).2.2.1
              have hwvec_e : st.wvec = List.replicate (4 * mx) 0#32 := by
                simpa [show 2 * (2 * mx) = 4 * mx by omega] using
                  wvec_eq_replicate_of_pairs (n := 2 * mx) (by rw [hwvc']; omega)
                    fun j hj => ⟨(hall' j hj).2.2.2.1, (hall' j hj).2.2.2.2.1⟩
              have hrepr_e := list_eq_map_range_of_forall hr fun j hj => (hall' j hj).2.2.2.2.2.1
              have htmk_e := list_eq_replicate_of_forall htk fun j hj => (hall' j hj).2.2.2.2.2.2.1
              have htrc_e := list_eq_replicate_of_forall htr fun j hj => (hall' j hj).2.2.2.2.2.2.2
              dsimp only [zt1L1Mem, R1] at hm1
              rw [hvals_e, hwvals_e, hlmrk_e, hwvec_e, hrepr_e, htmk_e, htrc_e] at hm1
              let R0 := Eq (h.At hp) ⋆ array (t := i8) h.values (List.replicate (2 * mx) 0#8) ⋆
                array (t := i8) h.walk_vals (List.replicate (2 * mx) 0#8) ⋆
                array (t := i8) h.lit_mark (List.replicate (2 * mx) 0#8) ⋆
                array (t := i32) h.watch_vec (List.replicate (4 * mx) 0#32) ⋆
                array (t := i32) h.repr ((List.range (2 * mx)).map (BitVec.ofNat 32)) ⋆
                array (t := i32) h.tarjan_mark (List.replicate (2 * mx) 0#32) ⋆
                array (t := i32) h.tarjan_reach (List.replicate (2 * mx) 0#32) ⋆ R
              let wstk' := if 0 < wcap then wstk.set 0 0#32 else wstk
              sym =>
                fsteps_nogrp; ftactic =>
                  refine wp_join_group (ts := [])
                    (fun _ mw => (array (t := i32) h.watch_stk wstk' ⋆
                      array (t := i32) h.min_stk mstk ⋆ array (t := i32) h.glue_used gu ⋆
                      array (t := i32) h.last_learned ll ⋆ R0) mw) ?_ ?_
                  · rintro _ ⟨⟩ mw hmw
                    have hmcnt : h.min_depth <<< OfNat.ofNat 1 = BitVec.ofNat 64 (2 * md) :=
                      bv64_shl_eq 1 (by omega)
                    let R2 := array (t := i32) h.watch_stk wstk' ⋆
                      array (t := i32) h.glue_used gu ⋆ array (t := i32) h.last_learned ll ⋆ R0
                    dsimp only [R0] at hmw
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_while_record (ts := [i64])
                          (proj := fun st : Zt1Fill (2 * md) 0#32 => (st.k, PUnit.unit))
                          (μ := fun st => 2 * md - st.k.toNat) (Inv := fun _ => True)
                          (MemPred := fun s => array (t := i32) h.min_stk s.xs ⋆ R2)
                          (R := emp) ?_ ?_
                        · intro J2 hJ2; sym => fsteps; ftactic =>
                            refine hJ2 ⟨0#64, mstk, Nat.zero_le _, hms, fun _ h0 => by cases h0⟩
                              mw trivial (by dsimp only [R2, R0]; framecalc using hmw)
                        · intro J2 st2 ml2 hst2 hm2 hJ2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hkt : st2.k.toNat < 2 * md := by
                                  have hc' : st2.k.toNat < (h.min_depth <<< OfNat.ofNat 1).toNat :=
                                    by bv_omega
                                  rwa [hmcnt, BitVec.toNat_ofNat,
                                    Nat.mod_eq_of_lt (by omega : 2 * md < 2 ^ 64)] at hc'
                                have hstep := zt1Fill_step st2 hkt (by omega)
                                have hkl := lt_of_lt_of_eq hkt st2.hxs.symm
                                have hlen : st2.xs.length ≤ 2 ^ 61 := by rw [st2.hxs]; omega
                                sym => fsteps; ftactic =>
                                  refine hJ2 ⟨st2.k + 1#64, st2.xs.set st2.k.toNat 0#32, hstep.1,
                                    hstep.2.1, hstep.2.2⟩
                                    _ (by have h1 : (st2.k + 1#64).toNat = st2.k.toNat + 1 := by
                                            bv_omega
                                          dsimp only; rw [h1]; omega)
                                    trivial (by
                                      dsimp only [R2, R0] at *; first | exact ‹_› | framecalc)
                            · ftactic =>
                            have hkeq : st2.k.toNat = 2 * md := by
                              have hc' : ¬ st2.k.toNat < (h.min_depth <<< OfNat.ofNat 1).toNat := by
                                bv_omega
                              rw [hmcnt, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt (by omega : 2 * md < 2 ^ 64)] at hc'
                              have := st2.hk; omega
                            rw [zt1Fill_done st2 hkeq] at hm2
                            let R3 := array (t := i32) h.watch_stk wstk' ⋆
                              array (t := i32) h.min_stk (List.replicate (2 * md) 0#32) ⋆
                              array (t := i32) h.last_learned ll ⋆ R0
                            dsimp only [R2, R0] at hm2
                            sym => fsteps_nogrp; ftactic =>
                              refine wp_while_record (ts := [i64])
                                (proj := fun st : Zt1Fill 64 0#32 => (st.k, ()))
                                (μ := fun st => 64 - st.k.toNat) (Inv := fun _ => True)
                                (MemPred := fun s => array (t := i32) h.glue_used s.xs ⋆ R3)
                                (R := emp) ?_ ?_
                              · intro J3 hJ3; sym => fsteps; ftactic =>
                                  refine hJ3 ⟨0#64, gu, Nat.zero_le _, hgu, fun _ h0 => by cases h0⟩
                                    ml2 trivial (by dsimp only [R3, R0]; framecalc using hm2)
                              · intro J3 st3 ml3 hst3 hm3 hJ3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hkt : st3.k.toNat < 64 := by bv_omega
                                      have hstep := zt1Fill_step st3 hkt (by decide)
                                      have hkl := lt_of_lt_of_eq hkt st3.hxs.symm
                                      have hlen : st3.xs.length ≤ 2 ^ 61 := by rw [st3.hxs]; omega
                                      sym => fsteps; ftactic =>
                                        refine hJ3 ⟨st3.k + 1#64, st3.xs.set st3.k.toNat 0#32,
                                          hstep.1, hstep.2.1, hstep.2.2⟩
                                          _ (by have h1 : (st3.k + 1#64).toNat = st3.k.toNat + 1 :=
                                                  by bv_omega
                                                dsimp only; rw [h1]; omega)
                                          trivial (by dsimp only [R3, R0] at *
                                                      first | exact ‹_› | framecalc)
                                  · ftactic =>
                                      have hkeq3 : st3.k.toNat = 64 := by
                                        have hc' : ¬ st3.k.toNat < 64 := by bv_omega
                                        have := st3.hk; omega
                                      rw [zt1Fill_done st3 hkeq3] at hm3
                                      let R4 := array (t := i32) h.watch_stk wstk' ⋆
                                        array (t := i32) h.min_stk (List.replicate (2 * md) 0#32) ⋆
                                        array (t := i32) h.glue_used (List.replicate 64 0#32) ⋆ R0
                                      dsimp only [R3, R0] at hm3
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine wp_while_record (ts := [i64])
                                            (proj := fun st : Zt1Fill 16 0xFFFFFFFF#32 =>
                                              (st.k, ()))
                                            (μ := fun st => 16 - st.k.toNat) (Inv := fun _ => True)
                                            (MemPred := fun s =>
                                              array (t := i32) h.last_learned s.xs ⋆ R4)
                                            (R := emp) ?_ ?_
                                          · intro J4 hJ4; sym => fsteps; ftactic =>
                                              refine hJ4 ⟨0#64, ll, Nat.zero_le _, hll,
                                                fun _ h0 => by cases h0⟩ ml3 trivial
                                                (by dsimp only [R4, R0]; framecalc using hm3)
                                          · intro J4 st4 _ hst4 hm4 hJ4
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  have hkt : st4.k.toNat < 16 := by bv_omega
                                                  have hstep := zt1Fill_step st4 hkt (by decide)
                                                  have hkl := lt_of_lt_of_eq hkt st4.hxs.symm
                                                  have hlen : st4.xs.length ≤ 2 ^ 61 := by
                                                    rw [st4.hxs]; omega
                                                  sym => fsteps; ftactic =>
                                                    refine hJ4 ⟨st4.k + 1#64,
                                                      st4.xs.set st4.k.toNat 0xFFFFFFFF#32,
                                                      hstep.1, hstep.2.1, hstep.2.2⟩
                                                      _ (by have h1 : (st4.k + 1#64).toNat =
                                                              st4.k.toNat + 1 := by bv_omega
                                                            dsimp only; rw [h1]; omega)
                                                      trivial (by dsimp only [R4, R0] at *
                                                                  first | exact ‹_› | framecalc)
                                              · ftactic =>
                                                  have hkeq4 : st4.k.toNat = 16 := by
                                                    have hc' : ¬ st4.k.toNat < 16 := by bv_omega
                                                    have := st4.hk; omega
                                                  rw [zt1Fill_done st4 hkeq4] at hm4
                                                  sym => fsteps; ftactic =>
                                                    dsimp only [R4, R0] at *
                                                    first | exact ‹_› | framecalc
                  · intro Jw hJw
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hwpos : 0 < wcap := by bv_omega
                          have hkl0 : 0 < wstk.length := by rw [hwk]; exact hwpos
                          have hwl : wstk.length ≤ 2 ^ 61 := by
                            rw [hwk]; unfold dimacsBound at *; omega
                          sym => fsteps; ftactic =>
                            dsimp only [wstk', R0]; simp only [hwpos, ↓reduceIte]; framecalc
                      · ftactic =>
                          have hwz : ¬ 0 < wcap := by bv_omega
                          sym => fsteps; ftactic =>
                            dsimp only [wstk', R0]; simp only [hwz, ↓reduceIte]; framecalc using hm1

end LeanQbe.T.Examples.Kissat.Proofs.Internal