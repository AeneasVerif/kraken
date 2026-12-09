/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Walk.kissat_walk_fit_cbval
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Walk.Deps
public import LeanQbe.T.Examples.Kissat.Src.Walk
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.ArrayView
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# WP Soundness Proof for `kissat_walk_fit_cbval` (`Proofs.Walk.kissat_walk_fit_cbval`)

`framecalc.check = true`, `0` `public section`, `0` `Proof.*` imports.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Walk

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Walk
open LeanQbe.T.Examples.Kissat.Src.Walk

private theorem cb_interp_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec) (hDiv : Γ.Has "f64u_div" f64uDivSpec)
    (sz : BitVec 64) (Jcb : Cont [i64])
    (hJcb : ∀ xs m1, m1 = m → Jcb xs m1) :
    wp Γ Q X
      (.group (sig := [[i64, i64, i64, i64]])
        (fun _ => Blocks.cons (fun (x0, x1, y0, y1, ()) =>
          .call (as := [i64, i64]) (bs := [i64]) "f64u_sub"
            (Arg.var x1, Arg.var x0, ()) fun (dx, ()) =>
          .call (as := [i64, i64]) (bs := [i64]) "f64u_sub"
            (Arg.var y1, Arg.var y0, ()) fun (dy, ()) =>
          .call (as := [i64, i64]) (bs := [i64]) "f64u_sub"
            (Arg.var sz, Arg.var x0, ()) fun (ds, ()) =>
          .call (as := [i64, i64]) (bs := [i64]) "f64u_mul"
            (Arg.var dy, Arg.var ds, ()) fun (num, ()) =>
          .call (as := [i64, i64]) (bs := [i64]) "f64u_div"
            (Arg.var num, Arg.var dx, ()) fun (q, ()) =>
          .call (as := [i64, i64]) (bs := [i64]) "f64u_add"
            (Arg.var q, Arg.var y0, ()) fun (cb, ()) =>
          .jump Jcb (Arg.var cb, ())) .nil)
        fun (Js, ()) =>
        .let_ (Op.mk (.cmp .ule i64 .bool rfl) (Arg.var sz, Arg.imm 4613937818241073152, ()))
          fun (p2, ()) =>
        .jnz (Arg.var p2)
          (.jump Js (Arg.imm 0, Arg.imm 4613937818241073152, Arg.imm 4611686018427387904,
            Arg.imm 4612811918334230528, ()))
          (.group (sig := [[i64, i64, i64, i64]])
            (fun _ => Blocks.cons (fun (a, b, c0, d, ()) =>
              .jump Js (Arg.var a, Arg.var b, Arg.var c0, Arg.var d, ())) .nil)
            fun (Js1, ()) =>
            .let_ (Op.mk (.cmp .ule i64 .bool rfl)
                (Arg.var sz, Arg.imm 4616189618054758400, ())) fun (p3, ()) =>
            .jnz (Arg.var p3)
              (.jump Js1 (Arg.imm 4613937818241073152, Arg.imm 4616189618054758400,
                Arg.imm 4612811918334230528, Arg.imm 4613600048269020365, ()))
              (.group (sig := [[i64, i64, i64, i64]])
                (fun _ => Blocks.cons (fun (a, b, c0, d, ()) =>
                  .jump Js1 (Arg.var a, Arg.var b, Arg.var c0, Arg.var d, ())) .nil)
                fun (Js2, ()) =>
                .let_ (Op.mk (.cmp .ule i64 .bool rfl)
                    (Arg.var sz, Arg.imm 4617315517961601024, ())) fun (p4, ()) =>
                .jnz (Arg.var p4)
                  (.jump Js2 (Arg.imm 4616189618054758400, Arg.imm 4617315517961601024,
                    Arg.imm 4613600048269020365, Arg.imm 4615514078110652826, ()))
                  (.group (sig := [[i64, i64, i64, i64]])
                    (fun _ => Blocks.cons (fun (a, b, c0, d, ()) =>
                      .jump Js2 (Arg.var a, Arg.var b, Arg.var c0, Arg.var d, ())) .nil)
                    fun (Js3, ()) =>
                    .let_ (Op.mk (.cmp .ule i64 .bool rfl)
                        (Arg.var sz, Arg.imm 4618441417868443648, ())) fun (p5, ()) =>
                    .jnz (Arg.var p5)
                      (.jump Js3 (Arg.imm 4617315517961601024, Arg.imm 4618441417868443648,
                        Arg.imm 4615514078110652826, Arg.imm 4617428107952285286, ()))
                      (.jump Js3 (Arg.imm 4618441417868443648, Arg.imm 4619567317775286272,
                        Arg.imm 4617428107952285286, Arg.imm 4620017677738023322, ())))))) m := by
  refine wp_join_group (fun _ m1 => m1 = m) ?_ ?_
  · rintro _ ⟨x0, x1, y0, y1, ⟨⟩⟩ m1 hm1
    sym => fsteps_nogrp; fcall! hSub; fcall! hSub; fcall! hSub; fcall! hMul; fcall! hDiv
           fcall! hAdd; ftactic => exact hJcb _ m1 hm1
  · intro _ hJ0
    sym =>
      fsteps_nogrp
      · ftactic => rfl
      · ftactic =>
          refine wp_join_group (fun _ m1 => m1 = m)
            (fun _ _ m1 hm1 => by sym => fsteps_nogrp; ftactic => exact hm1)
            (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic => rfl
                · ftactic =>
                    refine wp_join_group (fun _ m1 => m1 = m)
                      (fun _ _ m1 hm1 => by sym => fsteps_nogrp; ftactic => exact hm1)
                      (fun _ _ => by
                        sym =>
                          fsteps_nogrp
                          · ftactic => rfl
                          · ftactic =>
                              refine wp_join_group (fun _ m1 => m1 = m)
                                (fun _ _ m1 hm1 => by sym => fsteps_nogrp; ftactic => exact hm1)
                                (fun _ _ => by sym => fsteps_nogrp <;> ftactic => rfl)))

private theorem cb_finish_len {h : FullHdr} {vs : ArrVals}
    {tblL : List (BitVec 64)} {i epsilon : BitVec 64}
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2200_le : 2200 ≤ vs.scratch_buf.length)
    (htblL : tblL.length = 1100) :
    (unpackU64ToU32 ((((tblL.set 1080 i).set 1081 epsilon).set 1082
      (h.rng_state ^^^ (h.walk_cnt_stat + 1#64))).set 1083 1#64) ++
      vs.scratch_buf.drop 2200).length = vs.scratch_buf.length := by
  simp only [List.length_append, unpackU64ToU32_length, List.length_set, htblL,
    List.length_drop, hscr_len]
  omega

private theorem cb_finish_tbl {h : FullHdr} {vs : ArrVals}
    {tblL : List (BitVec 64)} {i epsilon : BitVec 64}
    (htblL : tblL.length = 1100) (hil : i.toNat ≤ 1080) :
    WalkTblExpsOk (unpackU64ToU32 ((((tblL.set 1080 i).set 1081 epsilon).set 1082
      (h.rng_state ^^^ (h.walk_cnt_stat + 1#64))).set 1083 1#64) ++ vs.scratch_buf.drop 2200) := by
  let tblF := (((tblL.set 1080 i).set 1081 epsilon).set 1082
    (h.rng_state ^^^ (h.walk_cnt_stat + 1#64))).set 1083 1#64
  have htblF_len : tblF.length = 1100 := by simp [tblF, htblL]
  refine walkTblExpsOk_unpackU64ToU32 (by rw [htblF_len]; omega) ?_
  have h1080_eq : tblF[1080]?.getD 0#64 = i := by simp [tblF, htblL]
  rwa [h1080_eq]

private theorem cb_finish_mem {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {tblL : List (BitVec 64)} {i epsilon : BitVec 64} {mF : Mem 64}
    (hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat)
    (h2200_le : 2200 ≤ vs.scratch_buf.length)
    (htblL : tblL.length = 1100)
    (hmF : (Eq (h.At hp) ⋆
      array64 h.scratch_buf ((((tblL.set 1080 i).set 1081 epsilon).set 1082
        (h.rng_state ^^^ (h.walk_cnt_stat + 1#64))).set 1083 1#64) ⋆
      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * 2200))
        (vs.scratch_buf.drop 2200) ⋆ R) mF) :
    (Eq (h.At hp) ⋆ ArrSet h walkFitCbvalArrs (vs.set .scratch_buf
      (unpackU64ToU32 ((((tblL.set 1080 i).set 1081 epsilon).set 1082
        (h.rng_state ^^^ (h.walk_cnt_stat + 1#64))).set 1083 1#64) ++
          vs.scratch_buf.drop 2200)) ⋆ R) mF := by
  let tblF := (((tblL.set 1080 i).set 1081 epsilon).set 1082
    (h.rng_state ^^^ (h.walk_cnt_stat + 1#64))).set 1083 1#64
  let scr' := unpackU64ToU32 tblF ++ vs.scratch_buf.drop 2200
  have htblF_len : tblF.length = 1100 := by simp [tblF, htblL]
  have hscr'_len : scr'.length = vs.scratch_buf.length :=
    cb_finish_len hscr_len h2200_le htblL
  simp only [walkFitCbvalArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  change (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) mF
  rw [array_i32_split_at h.scratch_buf scr' 2200 (by omega)]
  have htk : scr'.take 2200 = unpackU64ToU32 tblF := by
    dsimp only [scr']; rw [List.take_left' (by rw [unpackU64ToU32_length, htblF_len])]
  have hdrp : scr'.drop 2200 = vs.scratch_buf.drop 2200 := by
    dsimp only [scr']; rw [List.drop_left' (by rw [unpackU64ToU32_length, htblF_len])]
  rw [htk, hdrp, ← array64_eq_array_i32_unpack]
  framecalc using hmF

public theorem kissat_walk_fit_cbval_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec) (hSub : Γ.Has "f64u_sub" f64uSubSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec) (hDiv : Γ.Has "f64u_div" f64uDivSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec) :
    ∀ a m Q X, walkFitCbvalSpec a m Q X → Func.wp Γ kissat_walk_fit_cbval_body a m Q X := by
  rintro ⟨hp, ncl, tot_lits, ⟨⟩⟩ m Q X ⟨h, vs, R, hsc_lt, hlen, hm, hQ⟩
  have hsc := hsc_lt; unfold dimacsBound at hsc
  have hscr_len : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  simp only [walkFitCbvalArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp] at hm
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ vs.scratch_buf 0#64 m rfl (fun hne => absurd rfl hne) (by
          simp only [walkFitCbvalArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
          framecalc)
    · ftactic =>
        exact hQ vs.scratch_buf 0#64 m rfl (fun hne => absurd rfl hne) (by
          simp only [walkFitCbvalArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
          framecalc)
    · ftactic =>
        have h2208 : 2208 ≤ h.scratch_cap.toNat := by
          have : ¬ h.scratch_cap.toNat < (2208#64 : BitVec 64).toNat := by assumption
          simp only [BitVec.toNat_ofNat] at this; omega
        have h2200_le : 2200 ≤ vs.scratch_buf.length := by omega
        refine wp_join_group (fun _ m1 => m1 = m) ?_ ?_
        · rintro Jcb ⟨cb, ⟨⟩⟩ m_cb hm_cb
          let tbl0 := packU32ToU64 (vs.scratch_buf.take 2200)
          have htbl0_len : tbl0.length = 1100 := by
            simp [tbl0, packU32ToU64_length, List.length_take_of_le h2200_le]
          have hm_pk : (Eq (h.At hp) ⋆ array64 h.scratch_buf tbl0 ⋆
              array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * 2200))
                (vs.scratch_buf.drop 2200) ⋆ R) m_cb := by
            have hsp := array_i32_split_at h.scratch_buf vs.scratch_buf 2200 h2200_le
            have hpk := array_i32_eq_array64_pack h.scratch_buf (vs.scratch_buf.take 2200)
              (by rw [List.length_take_of_le h2200_le])
            rw [hsp, hpk] at hm
            rw [hm_cb]
            framecalc using hm
          clear hm
          sym =>
            fsteps_nogrp
            fcall! hDiv
            ftactic =>
              rename_i base
              refine wp_loop_inv
                (Inv := fun (_, _, i, ()) mL =>
                  ∃ tblL, tblL.length = 1100 ∧ i.toNat ≤ 1080 ∧
                    (Eq (h.At hp) ⋆ array64 h.scratch_buf tblL ⋆
                      array (t := i32) (h.scratch_buf + BitVec.ofNat 64 (4 * 2200))
                        (vs.scratch_buf.drop 2200) ⋆ R) mL)
                (μ := fun (_, _, i, ()) _ => 1080 - i.toNat)
                (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨tbl0, htbl0_len, Nat.zero_le _, hm_pk⟩)
                (fun _ ⟨next, epsilon, i, ⟨⟩⟩ mL ⟨tblL, htblL, hil, hmL⟩ ih => by
                  have hil64 : (1080 : Nat) < 2 ^ 64 := by omega
                  rw [Blocks.get_here]
                  refine wp_join0 (fun mJ => mJ = mL)
                    (fun _ _ rfl => by
                      have h1080 : (1080#64 : BitVec 64).toNat < tblL.length := by
                        simp only [BitVec.toNat_ofNat]; omega
                      have h1081 : (1081#64 : BitVec 64).toNat < tblL.length := by
                        simp only [BitVec.toNat_ofNat]; omega
                      have h1082 : (1082#64 : BitVec 64).toNat < tblL.length := by
                        simp only [BitVec.toNat_ofNat]; omega
                      have h1083 : (1083#64 : BitVec 64).toNat < tblL.length := by
                        simp only [BitVec.toNat_ofNat]; omega
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hQ _ i _
                            (cb_finish_len (epsilon := epsilon) hscr_len h2200_le htblL)
                            (fun _ => cb_finish_tbl (epsilon := epsilon) htblL hil)
                            (cb_finish_mem (epsilon := epsilon) hscr_len h2200_le htblL
                              (by framecalc)))
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hhi : i.toNat < 1080 := by assumption
                            have hi_tbl : i.toNat < tblL.length := by omega
                            sym =>
                              fsteps_nogrp
                              fcall! hMul
                              ftactic =>
                                rename_i next'
                                have hi1 : (i + 1#64).toNat = i.toNat + 1 :=
                                  bv64_add1_lt hhi (by omega)
                                exact ih (next', next, i + 1#64, ()) _
                                  (by dsimp only; rw [hi1]; omega)
                                  ⟨tblL.set i.toNat next, by simp [htblL], by rw [hi1]; omega,
                                    by framecalc⟩
                        · ftactic => rfl
                        · ftactic => rfl))
        · intro Jcb hJcb
          sym =>
            fsteps_nogrp
            · fcall! hFrom; fcall! hFrom; fcall! hDiv
              ftactic =>
                rename_i sz
                exact cb_interp_wp hAdd hSub hMul hDiv sz Jcb hJcb
            · ftactic => rfl

end LeanQbe.T.Examples.Kissat.Proofs.Walk
