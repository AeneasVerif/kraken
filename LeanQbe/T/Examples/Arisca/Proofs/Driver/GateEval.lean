/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Arith
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Ctx
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
meta import LeanQbe.T.Examples.Arisca.Proofs.Lib.C0MemTactics
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import Kraken.Separation

/-!
# Gate Row & Polynomial Evaluation WP Phases (`Arisca.Proofs.Driver.GateEval`)

Proves `ar_do_gate_row_wp` and `ar_do_gate_eval_wp` for `ar_do_gate`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Arisca (Aig)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

private theorem row_shr_and1_ne0 (v : BitVec 64) (t : BitVec 32) (ht : t.toNat < 64) :
    (BitVec.setWidth 32 (v >>> ((BitVec.setWidth 64 t).toNat % 64) &&& 1) ≠ 0#32) ↔
      v.toNat.testBit t.toNat = true := by
  have hvv : v >>> ((BitVec.setWidth 64 t).toNat % 64) = v >>> BitVec.ofNat 64 t.toNat :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt ht])
  rw [hvv, show (1 : BitVec 64) = 1#64 from rfl, gate_bv64_shr_and1_eq v ht]
  cases v.toNat.testBit t.toNat <;> decide

private theorem ar_do_gate_row_wp {Γ : LeanQbe.T.Env}
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    {cx : BitVec 64} {kraw nout nin nl j0 o t n : BitVec 32} {s sO : ArCtxState} {g : Aig}
    {bindArr gY1 : List (BitVec 32)} {gL1 gH1 : List (BitVec 64)}
    {F : Mem 64 → Prop} {mC : Mem 64} {Q : Post [.bool]} {X : XPost} {Jt : Cont [i32, i32]}
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (ho_lt : o.toNat < nout.toNat) (ht64 : t.toNat < 64)
    (hn16 : n.toNat ≤ 16) (hmasks : MasksOk s.modW s.mlo s.mhi) (hnout1 : 1 ≤ s.modW)
    (hsO_eq : sO = { s with rs_n := sO.rs_n, rs_ptop := sO.rs_ptop })
    (hgY1 : 85 ≤ gY1.length) (hgL1 : 16 ≤ gL1.length) (hgH1 : 16 ≤ gH1.length)
    (hMono1 : ∀ i < n.toNat, MonoSliceOk gY1 (5 * i) 80 ∧ (gY1.getD (5 * i) 0#32).toNat ≤ 4)
    (houts : ∀ q < nout.toNat, (s.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (hins : ∀ j < nin.toNat, (s.g_innet.getD j 0#32).toNat < s.n_nets.toNat)
    (hnn30 : s.n_nets.toNat ≤ 0x3FFFFFFF)
    (hmC : (arCtxMem cx sO ⋆ arrayPad i32 s.gsy gY1 ⋆ array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆ F) mC)
    (hFail : Q (false, ⟨⟩) mC)
    (hNext : (∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
      polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
        bv s.modW (cSig g ρ bindArr (2 * (s.g_outs.getD o.toNat 0#32).toNat))) →
      ∀ j', Jt (j', t + 1, ()) mC) :
    wp Γ Q X (gateRowExpr cx s.dense kraw nout nin nl j0 o t n Jt) mC := by
  have hn2 : nin.toNat ≤ 3 := by rcases hnin with rfl | rfl <;> decide
  have ho2 : nout.toNat ≤ 2 := by rcases hnout with rfl | rfl <;> decide
  have hsO_dense : sO.dense = s.dense := by rw [hsO_eq]
  have hsO_gsy : sO.gsy = s.gsy := by rw [hsO_eq]
  have hsO_gcl : sO.gcl = s.gcl := by rw [hsO_eq]
  have hsO_gch : sO.gch = s.gch := by rw [hsO_eq]
  have hsO_nout : sO.modW = s.modW := by rw [hsO_eq]; rfl
  have hsO_mlo : sO.mlo = s.mlo := by rw [hsO_eq]
  have hsO_mhi : sO.mhi = s.mhi := by rw [hsO_eq]
  have hsO_innet : sO.g_innet = s.g_innet := by rw [hsO_eq]
  have hsO_tin : sO.g_tin = s.g_tin := by rw [hsO_eq]
  have hsO_outs : sO.g_outs = s.g_outs := by rw [hsO_eq]
  have hsO_tto : sO.g_tto = s.g_tto := by rw [hsO_eq]
  have hsO_len : ArCtxLengthsOk sO := gate_ctx_ok (cx := cx)
    (R := arrayPad i32 s.gsy gY1 ⋆ array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆ F) (m := mC)
    (by framecalc)
  refine wp_loop_group (fun ki ⟨_jI, sl, sh, i, _⟩ mI =>
    i.toNat ≤ n.toNat ∧ ki = n.toNat - i.toNat ∧ mC = mI ∧
    ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
      coeff128 s.modW sl sh =
        polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 i.toNat)
    ?_ (fun Ji hJi => by
      ar_hsteps
      refine hJi n.toNat (j0, 0#64, 0#64, 0#32, ()) mC
        ⟨Nat.zero_le _, Nat.sub_zero _, rfl, fun ρ _ => ?_⟩
      simp [coeff128, polyEval, polyEvalRange])
  · rintro Ji ki ⟨jI, sl, sh, i, _⟩ mI hrecI ⟨hi_le, rfl, rfl, hCur⟩
    dsimp only at hrecI hi_le hCur ⊢
    ar_hsteps_nogrp
    · have hi_lt : i.toNat < n.toNat := hc
      have hi5 : (5#32 * i).toNat = 5 * i.toNat := bv32_mul5_toNat (by omega)
      have hm_arr : (array (t := i32) sO.gsy gY1 ⋆
          (arCtxMem cx sO ⋆ u32PadTail s.gsy gY1.length ⋆ array64 s.gcl gL1 ⋆
            array64 s.gch gH1 ⋆ F)) mC := by
        rw [arrayPad_u32_unfold] at hmC
        rw [hsO_gsy]
        framecalc
      have hm_rd : (array (t := i32) sO.gsy gY1 ⋆
          (arCtxMem cx sO ⋆ u32PadTail s.gsy gY1.length ⋆ array64 s.gcl gL1 ⋆
            array64 s.gch gH1 ⋆ F)) mC := hm_arr
      have hmlen_lt : 5 * i.toNat < gY1.length := by omega
      have hmlen_lt' : (BitVec.setWidth 64 (5 * i)).toNat +
          (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0)).toNat < gY1.length := by
        rw [bv64_sw_toNat, show (5 : BitVec 32) = 5#32 from rfl, hi5,
          show (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0)).toNat = 0 from rfl]
        omega
      have hm1_bd := hMono1 i.toNat hi_lt
      ar_hsteps_nogrp
      let mlen := gY1[(BitVec.setWidth 64 (5 * i)).toNat +
        (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0)).toNat]'hmlen_lt'
      have hmlen_eq : mlen = gY1.getD (5 * i.toNat) 0#32 := by
        dsimp only [mlen]
        rw [d_getD_eq_getElem gY1 0#32 hmlen_lt]
        congr 1
      have hmlen4 : mlen.toNat ≤ 4 := by rw [hmlen_eq]; exact hm1_bd.2
      refine wp_loop_group (fun kk ⟨_jK, one, k2, _⟩ mK =>
        1 ≤ k2.toNat ∧ k2.toNat ≤ mlen.toNat + 1 ∧ kk = mlen.toNat + 1 - k2.toNat ∧
        mC = mK ∧
        (one = true → ∀ r < k2.toNat - 1, ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
          cSig g ρ bindArr (gY1.getD (5 * i.toNat + 1 + r) 0#32).toNat = true) ∧
        (one = false → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
          ∃ r < mlen.toNat,
            cSig g ρ bindArr (gY1.getD (5 * i.toNat + 1 + r) 0#32).toNat = false))
        ?_ (fun Jk hJk => by
          ar_hsteps
          exact hJk mlen.toNat (jI, true, 1#32, ()) mC
            ⟨by decide, by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega,
             by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega, rfl,
             fun _ r hr => by rw [show (1#32 : BitVec 32).toNat = 1 from rfl] at hr; omega,
             fun h => by cases h⟩)
      · rintro Jk kk ⟨jK, one, k2, _⟩ mK hrecK
          ⟨hk2_1, hk2_le, rfl, rfl, hOneT, hOneF⟩
        dsimp only at hrecK hk2_1 hk2_le hOneT hOneF ⊢
        refine wp_join_group (fun _ mA => mC = mA ∧ (one = false ∨ mlen.toNat < k2.toNat))
          ?_ ?_
        · rintro _ _ mA ⟨rfl, hend⟩
          ar_hsteps_nogrp
          refine wp_join_group (fun ⟨sl', sh', _⟩ mCadd => mC = mCadd ∧
            ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat → coeff128 s.modW sl' sh' =
              polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1
                (i.toNat + 1)) ?_ ?_
          · rintro _ ⟨sl', sh', _⟩ mCadd ⟨rfl, hN⟩
            ar_hsteps_nogrp
            refine hrecI (n.toNat - (i + 1).toNat) (jK, sl', sh', i + 1, ()) mC
              (by rw [bv32_add1_toNat (by omega)]; omega)
              ⟨by rw [bv32_add1_toNat (by omega)]; omega, rfl, rfl, fun ρ hR => ?_⟩
            rw [bv32_add1_toNat (by omega)]; exact hN ρ hR
          · intro Jc hJc
            ar_hsteps_nogrp
            · subst ‹one = true›
              have hgcl_i : i.toNat < gL1.length := by omega
              have hgch_i : i.toNat < gH1.length := by omega
              have hc_mem : (arCtxMem cx sO ⋆ (arrayPad i32 s.gsy gY1 ⋆
                  array64 sO.gcl gL1 ⋆ array64 sO.gch gH1 ⋆ F)) mC := by
                rw [hsO_gcl, hsO_gch]; framecalc using hmC
              ar_hsteps_nogrp
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              refine hCadd _ _ _ _ ⟨sO, _,
                by rw [hsO_nout, hsO_mlo, hsO_mhi]; exact hmasks, hc_mem, fun sl' sh' hadd => ?_⟩
              refine hJc (sl', sh', ()) mC ⟨rfl, fun ρ hR => ?_⟩
              rw [hsO_nout] at hadd
              rw [hadd, show gL1[(BitVec.setWidth 64 i).toNat]' (by
                rw [bv64_sw_toNat]; exact hgcl_i) = gL1.getD i.toNat 0#64 from by
                  rw [d_getD_eq_getElem gL1 0#64 hgcl_i]; congr 1,
                show gH1[(BitVec.setWidth 64 i).toNat]' (by
                  rw [bv64_sw_toNat]; exact hgch_i) = gH1.getD i.toNat 0#64 from by
                    rw [d_getD_eq_getElem gH1 0#64 hgch_i]; congr 1]
              have hmvl := gate_monoValL_iff_one (σ := cSig g ρ bindArr) (gsy := gY1)
                (i := i.toNat) (mlen := mlen.toNat) (k2 := k2.toNat) (one := true)
                (congrArg BitVec.toNat hmlen_eq) (Or.inr (hend.resolve_left (by decide)))
                (fun _ r hr => hOneT rfl r hr ρ hR) (fun h => by cases h)
              rw [← gate_polyEval_step (by omega) (hCur ρ hR), hmvl]
              rfl
            · have honeF : one = false := hc
              subst honeF
              refine hJc (sl, sh, ()) mC ⟨rfl, fun ρ hR => ?_⟩
              have hmvl := gate_monoValL_iff_one (σ := cSig g ρ bindArr) (gsy := gY1)
                (i := i.toNat) (mlen := mlen.toNat) (k2 := k2.toNat) (one := false)
                (congrArg BitVec.toNat hmlen_eq) (Or.inl rfl)
                (fun h => by cases h) (fun _ => hOneF rfl ρ hR)
              simpa [hmvl] using gate_polyEval_step (by omega) (hCur ρ hR)
        · intro Ja hJa
          ar_hsteps_nogrp
          · have hhone : one = true := ‹one = true›
            have hk2_lt : k2.toNat ≤ mlen.toNat := ‹_›
            have hx_lt : (5#32 * i + k2).toNat < gY1.length := by
              rw [BitVec.toNat_add, hi5, Nat.mod_eq_of_lt (by omega)]; omega
            have hx_lt' : (BitVec.setWidth 64 (5 * i + k2)).toNat < gY1.length := by
              rw [bv64_sw_toNat, show (5 : BitVec 32) = 5#32 from rfl]; exact hx_lt
            ar_hsteps_nogrp
            let x := gY1[(BitVec.setWidth 64 (5 * i + k2)).toNat]'hx_lt'
            have hx_lt_nat : 5 * i.toNat + k2.toNat < gY1.length := by
              rw [BitVec.toNat_add, hi5, Nat.mod_eq_of_lt (by omega)] at hx_lt; exact hx_lt
            have hx_eq : x = gY1.getD (5 * i.toNat + k2.toNat) 0#32 := by
              dsimp only [x]
              rw [d_getD_eq_getElem gY1 0#32 hx_lt_nat]
              congr 1; rw [bv64_sw_toNat, show (5 : BitVec 32) = 5#32 from rfl,
                BitVec.toNat_add, hi5, Nat.mod_eq_of_lt (by omega)]
            have hj_in_len : sO.g_innet.length = 3 := hsO_len.g_innet
            have ho_out_len : sO.g_outs.length = 2 := hsO_len.g_outs
            have ho_tto_len : sO.g_tto.length = 2 := hsO_len.g_tto
            have hj_tin_len : sO.g_tin.length = 3 := hsO_len.g_tin
            refine wp_loop_group (fun kj ⟨j, fv, val, _⟩ mJ =>
              j.toNat ≤ nin.toNat ∧ kj = nin.toNat - j.toNat ∧ mC = mJ ∧
              (fv = true → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                (val ≠ 0#32 ↔ cSig g ρ bindArr x.toNat = true)))
              ?_ (fun Jj hJj => by
                ar_hsteps
                exact hJj nin.toNat (0#32, false, 0#32, ()) mC
                  ⟨Nat.zero_le _, Nat.sub_zero _, rfl, fun h => by cases h⟩)
            · rintro Jj kj ⟨j, fv, val, _⟩ mJ hrecJ ⟨hj_le, rfl, rfl, hFv⟩
              dsimp only at hrecJ hj_le hFv ⊢
              ar_hsteps_nogrp
              · have hj_lt : j.toNat < nin.toNat := hc
                have hj_in : j.toNat < sO.g_innet.length := by rw [hj_in_len]; omega
                ar_hsteps_nogrp
                · refine wp_join_group (fun ⟨fv', val', _⟩ mJ2 => mC = mJ2 ∧
                    (fv' = true → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                      (val' ≠ 0#32 ↔ cSig g ρ bindArr x.toNat = true)))
                    (fun _ ⟨fv', val', _⟩ mJ2 ⟨rfl, hFv'⟩ => by
                      ar_hsteps
                      exact hrecJ (nin.toNat - (j + 1).toNat) (j + 1, fv', val', ()) mC
                        (by rw [bv32_add1_toNat (by omega)]; omega)
                        ⟨by rw [bv32_add1_toNat (by omega)]; omega, rfl, rfl, hFv'⟩)
                    (fun Jm hJm => by
                      ar_hsteps_nogrp
                      · exact hJm (fv, val, ()) mC ⟨rfl, hFv⟩
                      · have hfvF : fv = false := ‹fv = false›
                        have hxi_eq : x.toNat = 2 * (s.g_innet.getD j.toNat 0#32).toNat := by
                          have hlhs :
                              gY1[BitVec.toNat (5 : BitVec 32) * i.toNat % 2 ^ 32 + k2.toNat]'
                                (by rw [show BitVec.toNat (5 : BitVec 32) = 5 from rfl,
                                      Nat.mod_eq_of_lt (by omega)]; exact hx_lt_nat) = x := by
                            rw [hx_eq, d_getD_eq_getElem gY1 0#32 hx_lt_nat]
                            congr 1
                            rw [show BitVec.toNat (5 : BitVec 32) = 5 from rfl,
                              Nat.mod_eq_of_lt (by omega)]
                          have h1 := hc
                          have hinj : sO.g_innet[j.toNat]'hj_in = s.g_innet.getD j.toNat 0#32 := by
                            rw [d_getD_eq_getElem s.g_innet 0#32 (by rw [← hsO_innet]; exact hj_in)]
                            simp only [hsO_innet]
                          have hlt32 : 2 * (s.g_innet.getD j.toNat 0#32).toNat < 2 ^ 32 := by
                            have := hins j.toNat hj_lt; omega
                          rw [hlhs, hinj] at h1
                          have h1n := congrArg BitVec.toNat h1
                          rwa [BitVec.toNat_mul, show BitVec.toNat (2 : BitVec 32) = 2 from rfl,
                            Nat.mod_eq_of_lt hlt32] at h1n
                        refine hJm (true, _, ()) mC ⟨rfl, fun _ ρ hR => ?_⟩
                        rw [hxi_eq, ← hR.1 j.toNat hj_lt,
                          show sO.g_tin[j.toNat]'(by omega) = s.g_tin.getD j.toNat 0#64 from by
                            rw [d_getD_eq_getElem s.g_tin 0#64 (by rw [← hsO_tin]; omega)]
                            simp only [hsO_tin]]
                        exact row_shr_and1_ne0 _ t ht64
                      · exact hJm (fv, val, ()) mC ⟨rfl, hFv⟩)
              · refine wp_join_group (fun ⟨fv', val', _⟩ mJ2 => mC = mJ2 ∧
                  (fv' = true → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                    (val' ≠ 0#32 ↔ cSig g ρ bindArr x.toNat = true)))
                  (fun _ ⟨fv', val', _⟩ mJ2 ⟨rfl, hFv'⟩ => by
                    ar_hsteps_nogrp
                    · refine hrecK (mlen.toNat + 1 - (k2 + 1).toNat)
                        (j, decide (val' ≠ 0#32), k2 + 1, ()) mC
                        (by rw [bv32_add1_toNat (by omega)]; omega)
                        ⟨by rw [bv32_add1_toNat (by omega)]; omega,
                         by rw [bv32_add1_toNat (by omega)]; omega, rfl, rfl,
                         fun hd r hr ρ hR => ?_, fun hd ρ hR => ?_⟩
                      · rw [bv32_add1_toNat (by omega)] at hr
                        rcases Nat.eq_or_lt_of_le (show r ≤ k2.toNat - 1 by omega) with rfl | hrlt
                        · have hvne : val' ≠ 0#32 := by simpa using hd
                          rw [show 5 * i.toNat + 1 + (k2.toNat - 1) =
                              5 * i.toNat + k2.toNat by omega, ← hx_eq]
                          exact (hFv' ‹fv' = true› ρ hR).mp hvne
                        · exact hOneT hhone r hrlt ρ hR
                      · refine ⟨k2.toNat - 1, by omega, ?_⟩
                        rw [show 5 * i.toNat + 1 + (k2.toNat - 1) =
                            5 * i.toNat + k2.toNat by omega, ← hx_eq]
                        have hv0 : ¬ (val' ≠ 0#32) := by simpa using hd
                        exact Bool.eq_false_iff.mpr fun hct =>
                          hv0 ((hFv' ‹fv' = true› ρ hR).mpr hct)
                    · exact hFail)
                  (fun Jf hJf => by
                    ar_hsteps_nogrp
                    · exact hJf (fv, val, ()) mC ⟨rfl, hFv⟩
                    · have hfvF : fv = false := ‹fv = false›
                      have hnout2 : nout.toNat = 2 := by
                        have h1 : nout = 2#32 := ‹nout = 2#32›; rw [h1]; decide
                      have hxo_eq : x.toNat = 2 * (s.g_outs.getD 0 0#32).toNat := by
                        have hlhs :
                            gY1[BitVec.toNat (5 : BitVec 32) * i.toNat % 2 ^ 32 + k2.toNat]'
                              (by rw [show BitVec.toNat (5 : BitVec 32) = 5 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]; exact hx_lt_nat) = x := by
                          rw [hx_eq, d_getD_eq_getElem gY1 0#32 hx_lt_nat]
                          congr 1
                          rw [show BitVec.toNat (5 : BitVec 32) = 5 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        have hidx0 : (OfNat.ofNat 0 % 2 ^ 64 *
                            BitVec.toNat (4 : BitVec 64) % 2 ^ 64 / 4 : Nat) = 0 := by decide
                        have h1 := hc
                        have ho0s : sO.g_outs[0]'(by rw [ho_out_len]; decide) =
                            s.g_outs.getD 0 0#32 := by
                          rw [d_getD_eq_getElem s.g_outs 0#32 (by rw [← hsO_outs]; omega)]
                          simp only [hsO_outs]
                        have hlt32 : 2 * (s.g_outs.getD 0 0#32).toNat < 2 ^ 32 := by
                          have := houts 0 (by omega); omega
                        simp only [hidx0, hlhs, ho0s] at h1
                        have h1n := congrArg BitVec.toNat h1
                        rwa [BitVec.toNat_mul, show BitVec.toNat (2 : BitVec 32) = 2 from rfl,
                          Nat.mod_eq_of_lt hlt32] at h1n
                      refine hJf (true, _, ()) mC ⟨rfl, fun _ ρ hR => ?_⟩
                      have hgt0_eq :
                          sO.g_tto[(BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 8).toNat / 8]'
                            (by rw [ho_tto_len]; decide) = s.g_tto.getD 0 0#64 := by
                        rw [d_getD_eq_getElem s.g_tto 0#64 (by rw [← hsO_tto]; omega)]
                        simp only [hsO_tto]; rfl
                      rw [hxo_eq, ← hR.2 0 (by omega), hgt0_eq]
                      exact row_shr_and1_ne0 _ t ht64
                    · exact hJf (fv, val, ()) mC ⟨rfl, hFv⟩
                    · exact hJf (fv, val, ()) mC ⟨rfl, hFv⟩)
          · exact hJa () mC ⟨rfl, Or.inl hc⟩
          · have hk2_not : ¬ k2.toNat ≤ mlen.toNat := hc
            exact hJa () mC ⟨rfl, Or.inr (by omega)⟩
    · exact hFail
    · exact hFail
    · refine hNext (fun ρ hR => ?_) jI
      have hi_eq : i.toNat = n.toNat := by omega
      rw [← hi_eq, ← hCur ρ hR]
      have hsh0 : sh = 0#64 := ‹sh = 0#64›
      have hsl : sl = (s.g_tto.getD o.toNat 0#64 >>> BitVec.ofNat 64 t.toNat) &&& 1#64 := by
        have h1 := ‹sl = _›
        have hgt_eq : sO.g_tto[o.toNat]'(by rw [hsO_len.g_tto]; omega) =
            s.g_tto.getD o.toNat 0#64 := by
          rw [d_getD_eq_getElem s.g_tto 0#64 (by rw [← hsO_tto, hsO_len.g_tto]; omega)]
          simp only [hsO_tto]
        rw [hgt_eq] at h1
        rw [h1, Nat.mod_eq_of_lt ht64, show (1 : BitVec 64) = 1#64 from rfl]
        congr 1
        exact BitVec.eq_of_toNat_eq (by simp)
      rw [hsh0, hsl, gate_bv64_shr_and1_eq _ ht64,
        gate_coeff128_bit hnout1, hR.2 o.toNat ho_lt]

private abbrev GateEvalOutInv (cx : BitVec 64) (s : ArCtxState) (g : Aig)
    (bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (d6 d7 : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (F : Mem 64 → Prop)
    (sO : ArCtxState) (rO rN gY : List (BitVec 32)) (gL gH : List (BitVec 64))
    (rM : List (BitVec 32)) (rL rH : List (BitVec 64)) (rP : List (BitVec 32))
    (mO : Mem 64) : Prop :=
  sO.rs_n.toNat ≤ s.rs_cap.toNat ∧ sO.rs_ptop.toNat ≤ s.rs_pcap.toNat ∧
  sO = { s with rs_n := sO.rs_n, rs_ptop := sO.rs_ptop } ∧
  rO.length = ruleOff.length ∧ rN.length = ruleN.length ∧
  gY.length = gsy.length ∧ gL.length = gcl.length ∧ gH.length = gch.length ∧
  rM.length = rsM.length ∧ rL.length = rsL.length ∧ rH.length = rsH.length ∧
  rP.length = rsPool.length ∧
  monoTotalWords rP rM sO.rs_n.toNat ≤ sO.rs_ptop.toNat ∧
  (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
    SymsBound rP rM sO.rs_n.toNat s.n_nets.toNat) ∧
  (∀ r < sO.rs_n.toNat, MonoSliceOk rP (rM.getD r 0#32).toNat sO.rs_ptop.toNat ∧
    (rP.getD (rM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
  RulesSorted rP rM sO.rs_n.toNat ∧
  (∀ ρ, RulesRep s.modW (cSig g ρ bindArr) sO rO rN rM rL rH rP) ∧
  (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
    arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
    array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
    array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F) mO

/-- Output-rule installation phase WP proof for `ar_do_gate`. -/
public theorem ar_do_gate_eval_wp {Γ : LeanQbe.T.Env}
    (hDcanon : Γ.Has "ar_dcanon" arDcanonSpec)
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hInstall : Γ.Has "ar_install_rule" arInstallRuleSpec)
    {cx : BitVec 64} {kraw nout nin nl : BitVec 32} {s : ArCtxState} {g : Aig}
    {bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {d6 d7 : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)} {rsPool : List (BitVec 32)} {j0 : Val i32}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hkraw : (kraw &&& 255#32) = 6#32 → nout = 2#32)
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    (hnn30 : s.n_nets.toNat ≤ 0x3FFFFFFF) (hrcap30 : s.rs_cap.toNat < 2 ^ 30)
    (hrpcap32 : s.rs_pcap.toNat < 2 ^ 32) (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hnout1 : 1 ≤ s.modW)
    (hd6 : d6.length = 16) (hd7 : d7.length = 16)
    (hgsy : 85 ≤ gsy.length) (hgcl : 16 ≤ gcl.length) (hgch : 16 ≤ gch.length)
    (houts : ∀ o < nout.toNat, (s.g_outs.getD o 0#32).toNat < s.n_nets.toNat)
    (houts_ne : nout.toNat = 2 → s.g_outs.getD 0 0#32 ≠ s.g_outs.getD 1 0#32)
    (hins : ∀ j < nin.toNat, (s.g_innet.getD j 0#32).toNat < s.n_nets.toNat)
    (hrow : ∀ ρ : Nat → Bool, ∃ t < 2 ^ nl.toNat, t < 64 ∧ GateRowOk g bindArr nin nout s ρ t)
    (hVs : ∀ j < 4, (s.g_vs.getD j 0#32).toNat / 2 < s.n_nets.toNat)
    (hrsn : s.rs_n.toNat ≤ s.rs_cap.toNat) (hrspt : s.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hTot : monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat)
    (hRsOk : ∀ r < s.rs_n.toNat,
      (rsPool.getD (rsM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRsSorted : RulesSorted rsPool rsM s.rs_n.toNat)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
      RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool)
    (hm : (arCtxMem cx s ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
      arrayPad i32 s.gsy gsy ⋆ array64 s.gcl gcl ⋆ array64 s.gch gch ⋆
      array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
      array (t := i32) s.partner partnerArr ⋆ rsMem s rsM rsL rsH rsPool ⋆ F) m)
    (hQ : ∀ ok s' ruleOff' ruleN' partnerArr' gsy' gcl' gch' rsM' rsL' rsH' rsPool' m',
      s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
      s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
      ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
      partnerArr'.length = partnerArr.length → gsy'.length = gsy.length →
      gcl'.length = gcl.length → gch'.length = gch.length →
      rsM'.length = rsM.length → rsL'.length = rsL.length →
      rsH'.length = rsH.length → rsPool'.length = rsPool.length →
      (ok = true →
        monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
        (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
          SymsBound rsPool' rsM' s'.rs_n.toNat s.n_nets.toNat) ∧
        (∀ r < s'.rs_n.toNat,
          (rsPool'.getD (rsM'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
        (∀ ρ, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr' ∧
          RulesRep s'.modW (cSig g ρ bindArr) s'
            ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
      (arCtxMem cx s' ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gsy' ⋆ array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆
        array (t := i32) s.rule_off ruleOff' ⋆ array (t := i32) s.rule_n ruleN' ⋆
        array (t := i32) s.partner partnerArr' ⋆ rsMem s' rsM' rsL' rsH' rsPool' ⋆ F) m' →
      Q (ok, ⟨⟩) m') :
    wp Γ Q X (gateEvalExpr cx s.dense kraw nout nin nl j0) m := by
  obtain ⟨hntt_sh, _, hntt64⟩ := gate_ntt_bounds hnl1 hnl6
  have ho2 : nout.toNat ≤ 2 := by rcases hnout with rfl | rfl <;> decide
  let failQ : ∀ sO rO rN gY gL gH rM rL rH rP mO,
      sO.rs_n.toNat ≤ s.rs_cap.toNat → sO.rs_ptop.toNat ≤ s.rs_pcap.toNat →
      sO = { s with rs_n := sO.rs_n, rs_ptop := sO.rs_ptop } →
      rO.length = ruleOff.length → rN.length = ruleN.length →
      gY.length = gsy.length → gL.length = gcl.length → gH.length = gch.length →
      rM.length = rsM.length → rL.length = rsL.length → rH.length = rsH.length →
      rP.length = rsPool.length →
      (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
        array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
        array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F) mO →
      Q (false, ⟨⟩) mO :=
    fun sO rO rN gY gL gH rM rL rH rP mO a b c d e f h1 h2 h3 h4 h5 h6 hmO =>
      hQ false sO rO rN partnerArr gY gL gH rM rL rH rP mO
        a b c d e rfl f h1 h2 h3 h4 h5 h6 (fun h => by cases h) hmO
  ar_hsteps_nogrp
  refine wp_loop_group (fun k ⟨_jO, o, _⟩ mO =>
    o.toNat ≤ nout.toNat ∧ k = nout.toNat - o.toNat ∧
    ∃ sO rO rN gY gL gH rM rL rH rP,
      GateEvalOutInv cx s g bindArr ruleOff ruleN partnerArr d6 d7 gsy gcl gch rsM rsL rsH rsPool F
        sO rO rN gY gL gH rM rL rH rP mO) ?_ ?_
  · rintro J k ⟨jO, o, _⟩ mO hrec ⟨ho_le, rfl, sO, rO, rN, gY, gL, gH, rM, rL, rH, rP, hsnO,
      hsptO, hsO_eq, hrO_l, hrN_l, hgY_l, hgL_l, hgH_l, hrM_l, hrL_l, hrH_l, hrP_l,
      hTotO, hSyO, hSlO, hRsSortedO, hRepO, hmO⟩
    dsimp only at hrec ho_le hTotO hSyO hSlO hRsSortedO hRepO hmO ⊢
    have hsO_len : ArCtxLengthsOk sO := gate_ctx_ok (cx := cx)
      (R := array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
        array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
        array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F)
      (sep_cast hmO (by ac_rfl))
    have hgl_o : sO.g_outs.length = 2 := hsO_len.g_outs
    have hgl_t : sO.g_tto.length = 2 := hsO_len.g_tto
    ar_hsteps_nogrp
    · have ho_lt : o.toNat < nout.toNat := hc
      let pD := if o = 0#32 then s.dense + 768#64 else s.dense + 896#64
      let dD := if o = 0#32 then d6 else d7
      let dOther := if o = 0#32 then d7 else d6
      let pOther := if o = 0#32 then s.dense + 896#64 else s.dense + 768#64
      refine wp_join_group (fun ⟨pSel, _⟩ mS => mS = mO ∧ pSel = pD) ?_ ?_
      · rintro _ ⟨pSel, _⟩ mS ⟨rfl, rfl⟩
        dsimp only
        have hmD : (arCtxMem cx sO ⋆ array64 pD dD ⋆ arrayPad i32 sO.gsy gY ⋆
            array64 sO.gcl gL ⋆ array64 sO.gch gH ⋆
            (array64 pOther dOther ⋆ array (t := i32) s.rule_off rO ⋆
              array (t := i32) s.rule_n rN ⋆ array (t := i32) s.partner partnerArr ⋆
              rsMem sO rM rL rH rP ⋆ F)) mS := by
          rw [show sO.gsy = s.gsy by rw [hsO_eq], show sO.gcl = s.gcl by rw [hsO_eq],
            show sO.gch = s.gch by rw [hsO_eq]]
          by_cases ho0 : o = 0#32
          · simp only [pD, dD, dOther, pOther, ite_eq_left ho0]; exact sep_cast hmO (by ac_rfl)
          · simp only [pD, dD, dOther, pOther, ite_eq_right ho0]; exact sep_cast hmO (by ac_rfl)
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        refine hDcanon _ _ _ _ ⟨sO, dD, gL, gH, gY,
          (array64 pOther dOther ⋆ array (t := i32) s.rule_off rO ⋆
            array (t := i32) s.rule_n rN ⋆ array (t := i32) s.partner partnerArr ⋆
            rsMem sO rM rL rH rP ⋆ F),
          by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl, show sO.mlo = s.mlo by rw [hsO_eq],
            show sO.mhi = s.mhi by rw [hsO_eq]]; exact hmasks,
          by by_cases ho0 : o = 0#32 <;> simp [dD, ho0, hd6, hd7],
          by omega, by omega, by omega, hmD,
          fun n gY1 gL1 gH1 mC hn16 hgY1 hgL1 hgH1 hMono1 hMonoSorted1 _ hmC => ?_⟩
        have hmC' : (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆
            array64 (s.dense + 896#64) d7 ⋆ arrayPad i32 s.gsy gY1 ⋆
            array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
            array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
            array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F) mC := by
          rw [show sO.gsy = s.gsy by rw [hsO_eq], show sO.gcl = s.gcl by rw [hsO_eq],
            show sO.gch = s.gch by rw [hsO_eq]] at hmC
          by_cases ho0 : o = 0#32
          · exact sep_cast hmC (by simp only [pD, dD, dOther, pOther, ite_eq_left ho0]; ac_rfl)
          · exact sep_cast hmC (by simp only [pD, dD, dOther, pOther, ite_eq_right ho0]; ac_rfl)
        ar_hsteps_nogrp
        refine wp_loop_group (fun kt ⟨_jT, t, _⟩ mT =>
          t.toNat ≤ 2 ^ nl.toNat ∧ kt = 2 ^ nl.toNat - t.toNat ∧ mC = mT ∧
          ∀ t0 < t.toNat, ∀ ρ : Nat → Bool, GateRowOk g bindArr nin nout s ρ t0 →
            polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
              bv s.modW (cSig g ρ bindArr (2 * (s.g_outs.getD o.toNat 0#32).toNat)))
          ?_ (fun Jt hJt => by
            ar_hsteps
            exact hJt (2 ^ nl.toNat) (jO, 0#32, ()) mC
              ⟨Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
        · rintro Jt kt ⟨jT, t, _⟩ mT hrecT ⟨ht_le, rfl, rfl, hPrev⟩
          dsimp only at hrecT ht_le hPrev ⊢
          ar_hsteps_nogrp
          · have ht_lt : t.toNat < 2 ^ nl.toNat := by
              have hc' : t.toNat < (1#32 <<< nl).toNat := by simpa [lift2] using hc
              rw [hntt_sh] at hc'; exact hc'
            have ht64 : t.toNat < 64 := lt_of_lt_of_le ht_lt hntt64
            have hmRow : (arCtxMem cx sO ⋆ arrayPad i32 s.gsy gY1 ⋆
                array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
                (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
                  array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
                  array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F)) mC := by
              framecalc using hmC'
            have hFailRow := failQ sO rO rN gY1 gL1 gH1 rM rL rH rP mC
              hsnO hsptO hsO_eq hrO_l hrN_l (hgY1.trans hgY_l) (hgL1.trans hgL_l)
              (hgH1.trans hgH_l) hrM_l hrL_l hrH_l hrP_l hmC'
            change wp Γ Q X (gateRowExpr cx s.dense kraw nout nin nl jT o t n Jt) mC
            refine ar_do_gate_row_wp hCadd (g := g) (bindArr := bindArr) hnout hnin ho_lt ht64 hn16
              hmasks hnout1 hsO_eq (by omega) (by omega) (by omega)
              (fun ii hii => ⟨(hMono1 ii hii).1, (hMono1 ii hii).2.1⟩)
              houts hins hnn30 hmRow hFailRow fun hCurT j' => ?_
            refine hrecT (2 ^ nl.toNat - (t + 1).toNat) (j', t + 1, ()) mC
              (by rw [bv32_add1_toNat (by omega)]; omega)
              ⟨by rw [bv32_add1_toNat (by omega)]; omega, rfl, rfl, fun t0 ht0 ρ hR0 => ?_⟩
            rw [bv32_add1_toNat (by omega)] at ht0
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht0) with rfl | ht0lt
            · exact hCurT ρ hR0
            · exact hPrev t0 ht0lt ρ hR0
          · have ht_eq : t.toNat = 2 ^ nl.toNat := by
              have hnot : ¬t.toNat < (1#32 <<< nl).toNat := by simpa [lift2] using hc
              rw [hntt_sh] at hnot; omega
            have hpoly_ok : ∀ ρ : Nat → Bool,
                polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
                  bv s.modW (cSig g ρ bindArr (2 * (s.g_outs.getD o.toNat 0#32).toNat)) :=
              fun ρ => by
                obtain ⟨t0, ht0, _, hrowT⟩ := hrow ρ
                exact hPrev t0 (by omega) ρ hrowT
            have hmI : (arCtxMem cx sO ⋆ array (t := i32) sO.rule_off rO ⋆
                array (t := i32) sO.rule_n rN ⋆ array (t := i32) sO.partner partnerArr ⋆
                array (t := i32) sO.gsy gY1 ⋆ array64 sO.gcl gL1 ⋆ array64 sO.gch gH1 ⋆
                rsMem sO rM rL rH rP ⋆
                (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
                  u32PadTail s.gsy gY1.length ⋆ F)) mC := by
              rw [show sO.rule_off = s.rule_off by rw [hsO_eq],
                show sO.rule_n = s.rule_n by rw [hsO_eq],
                show sO.partner = s.partner by rw [hsO_eq],
                show sO.gsy = s.gsy by rw [hsO_eq], show sO.gcl = s.gcl by rw [hsO_eq],
                show sO.gch = s.gch by rw [hsO_eq], arrayPad_u32_unfold] at *
              framecalc using hmC'
            ar_hsteps_nogrp
            apply wp_call_of_spec
            dsimp only [vals, Arg.val]
            refine hInstall _ _ _ _ ⟨sO, rO, rN, partnerArr, rM, rL, rH, rP, gY1, gL1, gH1,
              (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
                u32PadTail s.gsy gY1.length ⋆ F),
              (by rw [← d_getD_eq_getElem sO.g_outs 0#32 (by rw [hsO_len.g_outs]; omega),
                    show sO.g_outs = s.g_outs by rw [hsO_eq],
                    show sO.n_nets = s.n_nets by rw [hsO_eq]]
                  exact houts o.toNat ho_lt),
              hn16,
              by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]; exact hnn30,
              by rw [show sO.rs_cap = s.rs_cap by rw [hsO_eq]]; exact hrcap30,
              by rw [show sO.rs_pcap = s.rs_pcap by rw [hsO_eq]]; exact hrpcap32,
              (hRepO (fun _ => false)).1, (hRepO (fun _ => false)).2.1,
              by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]; exact (hRep (fun _ => false)).1.1,
              by rw [show sO.rs_cap = s.rs_cap by rw [hsO_eq]]; exact hsnO,
              by rw [show sO.rs_pcap = s.rs_pcap by rw [hsO_eq]]; exact hsptO,
              (hRepO (fun _ => false)).2.2.2.2.1, (hRepO (fun _ => false)).2.2.2.2.2.1,
              (hRepO (fun _ => false)).2.2.2.2.2.2.1, (hRepO (fun _ => false)).2.2.2.2.2.2.2.1,
              by omega, by omega, by omega,
              by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl, show sO.mlo = s.mlo by rw [hsO_eq],
                show sO.mhi = s.mhi by rw [hsO_eq]]; exact hmasks,
              fun ii hii => ⟨(hMono1 ii hii).1, by have := (hMono1 ii hii).2.1; omega⟩,
              hMonoSorted1, hSlO, hRsSortedO, hTotO,
              ⟨cSig g (fun _ => false) bindArr,
                by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]
                   exact (hRep (fun _ => false)).1⟩,
              hmI,
              fun okI s1 rO1 rN1 rM1 rL1 rH1 rP1 m1 hsn1 hspt1 hs1_eq hrO1 hrN1
                hrM1 hrL1 hrH1 hrP1 hokI hm1 => ?_⟩
            have hs1_base : s1 = { s with rs_n := s1.rs_n, rs_ptop := s1.rs_ptop } := by
              rw [hs1_eq, hsO_eq]
            have hm1' : (arCtxMem cx s1 ⋆ array64 (s.dense + 768#64) d6 ⋆
                array64 (s.dense + 896#64) d7 ⋆ arrayPad i32 s.gsy gY1 ⋆
                array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
                array (t := i32) s.rule_off rO1 ⋆ array (t := i32) s.rule_n rN1 ⋆
                array (t := i32) s.partner partnerArr ⋆ rsMem s1 rM1 rL1 rH1 rP1 ⋆ F) m1 := by
              rw [show s1.rule_off = s.rule_off by rw [hs1_base],
                show s1.rule_n = s.rule_n by rw [hs1_base],
                show s1.partner = s.partner by rw [hs1_base],
                show s1.gsy = s.gsy by rw [hs1_base], show s1.gcl = s.gcl by rw [hs1_base],
                show s1.gch = s.gch by rw [hs1_base]] at hm1
              rw [arrayPad_u32_unfold]
              framecalc using hm1
            cases hokI_b : okI
            · dsimp only
              refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
              ar_hstraight
              exact failQ s1 rO1 rN1 gY1 gL1 gH1 rM1 rL1 rH1 rP1 m1
                (by rw [hsO_eq] at hsn1; exact hsn1) (by rw [hsO_eq] at hspt1; exact hspt1)
                hs1_base (hrO1.trans hrO_l) (hrN1.trans hrN_l)
                (hgY1.trans hgY_l) (hgL1.trans hgL_l) (hgH1.trans hgH_l)
                (hrM1.trans hrM_l) (hrL1.trans hrL_l) (hrH1.trans hrH_l) (hrP1.trans hrP_l) hm1'
            · dsimp only
              refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
              obtain ⟨hTot1, hSy1, hSl1, hRsSorted1, hRep1⟩ := hokI hokI_b
              have hGsyBound :
                  ∀ ii < n.toNat, ∀ x ∈ symListAt gY1 (5 * ii), x / 2 < s.n_nets.toNat := by
                intro ii hii x hx
                obtain ⟨j, hj4, rfl⟩ := (hMono1 ii hii).2.2 x hx
                rw [show sO.g_vs = s.g_vs by rw [hsO_eq]]
                exact hVs j hj4
              ar_hstraight
              refine hrec (nout.toNat - (o + 1).toNat) (jT, o + 1, ()) m1
                (by rw [bv32_add1_toNat (by omega)]; omega)
                ⟨by rw [bv32_add1_toNat (by omega)]; omega, rfl,
                 s1, rO1, rN1, gY1, gL1, gH1, rM1, rL1, rH1, rP1,
                 by rw [hsO_eq] at hsn1; exact hsn1, by rw [hsO_eq] at hspt1; exact hspt1,
                 hs1_base, hrO1.trans hrO_l, hrN1.trans hrN_l,
                 hgY1.trans hgY_l, hgL1.trans hgL_l, hgH1.trans hgH_l,
                 hrM1.trans hrM_l, hrL1.trans hrL_l, hrH1.trans hrH_l, hrP1.trans hrP_l,
                 hTot1, fun hSb => hSy1 s.n_nets.toNat (hSyO hSb) hGsyBound, hSl1, hRsSorted1,
                 fun ρ => by
                   rw [show s.modW = s1.modW by rw [hs1_base]; rfl]
                   refine hRep1 (cSig g ρ bindArr)
                     (by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]; exact (hRep ρ).1) ?_ ?_
                   · rw [show sO.modW = s.modW by rw [hsO_eq]; rfl]; exact hRepO ρ
                   · have ho_eq : sO.g_outs[o.toNat]' (by rw [hsO_len.g_outs]; omega) =
                         s.g_outs.getD o.toNat 0#32 := by
                       rw [d_getD_eq_getElem s.g_outs 0#32
                         (by rw [← show sO.g_outs = s.g_outs by rw [hsO_eq], hsO_len.g_outs]
                             omega)]
                       simp only [show sO.g_outs = s.g_outs by rw [hsO_eq]]
                     rw [show sO.modW = s.modW by rw [hsO_eq]; rfl, ho_eq]
                     exact hpoly_ok ρ,
                 hm1'⟩
      · intro Js hJs
        ar_hsteps_nogrp
        · exact hJs (s.dense + 768#64, ()) mO
            ⟨rfl, by simp only [pD]; rw [ite_eq_left ‹o = 0#32›]⟩
        · exact hJs (s.dense + 896#64, ()) mO
            ⟨rfl, by simp only [pD]; rw [ite_eq_right ‹o ≠ 0#32›]⟩
    · have hpart_len : s.n_nets.toNat ≤ partnerArr.length := (hRep (fun _ => false)).1.1
      refine wp_join_group (fun _ mJ => Q (true, ⟨⟩) mJ)
        (fun _ _ mJ h => by ar_hstraight; exact h) fun Js hJs => ?_
      ar_hsteps_nogrp
      · exact failQ sO rO rN gY gL gH rM rL rH rP mO
          hsnO hsptO hsO_eq hrO_l hrN_l hgY_l hgL_l hgH_l
          hrM_l hrL_l hrH_l hrP_l hmO
      · have hkind6 : (kraw &&& 255#32) = 6#32 := by simpa [Arg.val] using ‹_›
        have hgt0 : sO.g_tto[0]'(by rw [hsO_len.g_tto]; decide) = s.g_tto.getD 0 0#64 := by
          rw [d_getD_eq_getElem s.g_tto 0#64
            (by rw [← show sO.g_tto = s.g_tto by rw [hsO_eq], hsO_len.g_tto]; decide)]
          simp only [show sO.g_tto = s.g_tto by rw [hsO_eq]]
        have hgt1 : sO.g_tto[1]'(by rw [hsO_len.g_tto]; decide) = s.g_tto.getD 1 0#64 := by
          rw [d_getD_eq_getElem s.g_tto 0#64
            (by rw [← show sO.g_tto = s.g_tto by rw [hsO_eq], hsO_len.g_tto]; decide)]
          simp only [show sO.g_tto = s.g_tto by rw [hsO_eq]]
        have hand0 : s.g_tto.getD 0 0#64 &&& s.g_tto.getD 1 0#64 = 0#64 := by
          rw [← hgt0, ← hgt1]; exact hc
        have hnout2 : nout.toNat = 2 := by rw [hkraw hkind6]; decide
        have ho0_lt : (s.g_outs.getD 0 0#32).toNat < partnerArr.length := by
          have := houts 0 (by omega); omega
        have ho1_lt : (s.g_outs.getD 1 0#32).toNat < partnerArr.length := by
          have := houts 1 (by omega); omega
        have h0_v : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4 <
            sO.g_outs.length := by rw [hsO_len.g_outs]; decide
        have h1_v : (4 : BitVec 64).toNat / 4 < sO.g_outs.length := by
          rw [hsO_len.g_outs]; decide
        have h1_v' : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 1) * 4).toNat / 4 = 1 := by decide
        have h0_idx : (BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4 = 0 := by
          decide
        have hgo0 : sO.g_outs[(BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4]'
            h0_v = s.g_outs.getD 0 0#32 := by
          rw [d_getD_eq_getElem s.g_outs 0#32
            (by rw [← show sO.g_outs = s.g_outs by rw [hsO_eq], hsO_len.g_outs]; decide)]
          simp only [show sO.g_outs = s.g_outs by rw [hsO_eq]]; rfl
        have hgo1 : sO.g_outs[(4 : BitVec 64).toNat / 4]'h1_v = s.g_outs.getD 1 0#32 := by
          rw [d_getD_eq_getElem s.g_outs 0#32
            (by rw [← show sO.g_outs = s.g_outs by rw [hsO_eq], hsO_len.g_outs]; decide)]
          simp only [show sO.g_outs = s.g_outs by rw [hsO_eq]]; rfl
        have hgo1' : sO.g_outs[1]'(by rw [hsO_len.g_outs]; decide) = s.g_outs.getD 1 0#32 := hgo1
        have hgo0' : sO.g_outs[0]'(by rw [hsO_len.g_outs]; decide) = s.g_outs.getD 0 0#32 := hgo0
        have hst0_sw : (BitVec.setWidth 64
            (sO.g_outs[(BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4]'h0_v)
            ).toNat < partnerArr.length := by
          rw [bv64_sw_toNat, hgo0]; exact ho0_lt
        have hst0_u :
            (sO.g_outs[(BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4]'h0_v).toNat <
            partnerArr.length := by
          rw [hgo0]; exact ho0_lt
        rw [← show sO.partner = s.partner by rw [hsO_eq]] at hmO
        ar_hstep
        have hst1_sw : (BitVec.setWidth 64 (sO.g_outs[(4 : BitVec 64).toNat / 4]'h1_v)).toNat <
            (partnerArr.set (BitVec.setWidth 64
              (sO.g_outs[(BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4]'h0_v)
              ).toNat (sO.g_outs[(4 : BitVec 64).toNat / 4]'h1_v)).length := by
          simp only [List.length_set]; rw [bv64_sw_toNat, hgo1]; exact ho1_lt
        have hst1_u : (sO.g_outs[(4 : BitVec 64).toNat / 4]'h1_v).toNat <
            (partnerArr.set (BitVec.setWidth 64
              (sO.g_outs[(BitVec.ofNat (OfNat.ofNat 64) (OfNat.ofNat 0) * 4).toNat / 4]'h0_v)
              ).toNat (sO.g_outs[(4 : BitVec 64).toNat / 4]'h1_v)).length := by
          simp only [List.length_set]; rw [hgo1]; exact ho1_lt
        ar_hsteps_nogrp
        let o0 := s.g_outs.getD 0 0#32
        let o1 := s.g_outs.getD 1 0#32
        let pa' := (partnerArr.set o0.toNat o1).set o1.toNat o0
        refine hJs () _ (hQ true sO rO rN pa' gY gL gH rM rL rH rP _
          hsnO hsptO hsO_eq hrO_l hrN_l (by simp [pa']) hgY_l hgL_l hgH_l
          hrM_l hrL_l hrH_l hrP_l
          (fun _ => ⟨hTotO, hSyO, fun r hr => (hSlO r hr).2, hRsSortedO, fun ρ => ?_⟩) (by
            simp only [bv64_sw_toNat, h1_v', h0_idx] at *
            rw [show (BitVec.toNat 4 / 4 : Nat) = 1 from by decide] at *
            rw [hgo0', hgo1', show sO.partner = s.partner by rw [hsO_eq]] at *
            framecalc))
        · refine ⟨?_, by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl]; exact hRepO ρ⟩
          obtain ⟨t, _, ht64, hrowT⟩ := hrow ρ
          have hno := gate_partner_no_both hand0 ht64
          rw [hrowT.2 0 (by omega), hrowT.2 1 (by omega)] at hno
          exact partnerRep_set_pair (hRep ρ).1 (houts 0 (by omega)) (houts 1 (by omega))
            (houts_ne hnout2) hno
      · exact hJs () _ (hQ true sO rO rN partnerArr gY gL gH rM rL rH rP mO
          hsnO hsptO hsO_eq hrO_l hrN_l rfl hgY_l hgL_l hgH_l
          hrM_l hrL_l hrH_l hrP_l
          (fun _ => ⟨hTotO, hSyO, fun r hr => (hSlO r hr).2, hRsSortedO, fun ρ =>
            ⟨(hRep ρ).1, by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl]; exact hRepO ρ⟩⟩) hmO)
  · intro J hJ
    ar_hsteps
    refine hJ nout.toNat (j0, 0#32, ()) m
      ⟨Nat.zero_le _, Nat.sub_zero _, s, ruleOff, ruleN, gsy, gcl, gch, rsM, rsL, rsH, rsPool,
       hrsn, hrspt, by cases s; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTot, id,
       fun r hr => ⟨(hRep (fun _ => false)).2.2.2.2.2.2.2.2.2.1 r hr, hRsOk r hr⟩,
       hRsSorted, fun ρ => (hRep ρ).2, hm⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
