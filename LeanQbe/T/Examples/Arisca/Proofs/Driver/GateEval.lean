/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.GateBase
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude

/-!
# Gate Row & Polynomial Evaluation WP Phases (`Arisca.Proofs.Driver.GateEval`)

Proves `ar_do_gate_row_wp` and `ar_do_gate_eval_wp` for `ar_do_gate`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca (Aig)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

local macro "c0_omega" : tactic =>
  `(tactic| c0_grind [FC.C0Stepper.normIdx_toNat_OfNat])

private theorem gate_wp_jnz_true {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = true) (ht : wp Γ Q X t m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun _ => ht, fun hf => (by cases hc.symm.trans hf)⟩

private theorem gate_wp_jnz_false {Γ : LeanQbe.T.Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {c : Arg Val .bool} {t f : Expr Val Cont rs} {m : Mem 64}
    (hc : c.val = false) (hf : wp Γ Q X f m) :
    wp Γ Q X (.jnz c t f) m :=
  ⟨fun ht => (by cases hc.symm.trans ht), fun _ => hf⟩

private def gateEvalTup (p : Tup Val [i64, i64, i32, i32, i32, i32, i32]) :
    Expr Val Cont [.bool] :=
  gateEvalExpr p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1

c0_subexpr! gateEvalFlat from gateEvalTup at [letSkip 1]

private theorem wp_gateEvalExpr_to_flat {Γ : LeanQbe.T.Env} {Q : Post [.bool]} {X : XPost}
    {cx pD : Val i64} {kraw nout nin nl j0 : Val i32} {m : Mem 64}
    (h : wp Γ Q X (gateEvalFlat cx pD kraw nout nin j0 (1#32 <<< (nl.toNat % 32))) m) :
    wp Γ Q X (gateEvalExpr cx pD kraw nout nin nl j0) m := by
  apply FC.Head.head_wp_shl (va := 1#32) (vb := nl) rfl rfl
  exact FC.Ext.wp_congr_expr
    (gateEvalFlat_eq cx pD kraw nout nin nl j0 (1#32 <<< (nl.toNat % 32))) h

private noncomputable def gateRowFlat (cx pD : Val i64)
    (kraw nout nin nl j0 o t n : Val i32) (Jt : Cont [i32, i32]) : Expr Val Cont [.bool] :=
  match fastToGrp 10 (gateEvalFlat cx pD kraw nout nin 0#32 (1#32 <<< (nl.toNat % 32))) with
  | .group (sig := [[.bits 32, .bits 32]]) bO _ =>
    match fastToJnz 10 (Blocks.get (bO ((fun _ _ => False), ())) .here (j0, o, ())) with
    | .jnz _ (.group (sig := [[.bits 64]]) bSel _) _ =>
      let p := if o = 0#32 then pD + 768#64 else pD + 896#64
      let eCan := match Blocks.get (bSel ((fun _ _ => False), ())) .here (p, ()) with
        | .call (bs := [.bits 32]) _ _ kCan _ => kCan (n, ())
        | e => e
      match fastToGrp 10 eCan with
      | .group (sig := [[.bits 32, .bits 32]]) bT _ =>
        match fastToJnz 10 (Blocks.get (bT (Jt, ())) .here (j0, t, ())) with
        | .jnz _ eI _ => eI
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

private theorem row_shr_and1_ne0 (v : BitVec 64) (t : BitVec 32) (ht : t.toNat < 64) :
    (BitVec.setWidth 32 (v >>> ((BitVec.setWidth 64 t).toNat % 64) &&& 1) ≠ 0#32) ↔
      v.toNat.testBit t.toNat = true := by
  have hvv : v >>> ((BitVec.setWidth 64 t).toNat % 64) = v >>> BitVec.ofNat 64 t.toNat :=
    BitVec.eq_of_toNat_eq (by
      simp [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : t.toNat < 18446744073709551616)])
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
    (hm : (arCtxMem cx sO ⋆ arrayPad i32 s.gsy gY1 ⋆ array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆ F) mC)
    (hFail : Q (false, ⟨⟩) mC)
    (hNext : (∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
      polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
        bv s.modW (cSig g ρ bindArr (2 * (s.g_outs.getD o.toNat 0#32).toNat))) →
      ∀ j', Jt (j', t + 1, ()) mC) :
    wp Γ Q X (gateRowFlat cx s.dense kraw nout nin nl j0 o t n Jt) mC := by
  have hn2 : nin.toNat ≤ 3 := by rcases hnin with rfl | rfl <;> decide
  have ho2 : nout.toNat ≤ 2 := by rcases hnout with rfl | rfl <;> decide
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
  have hsO_len : ArCtxLengthsOk sO := by ar_ctx_lengths
  have hj_in_len : sO.g_innet.length = 3 := hsO_len.g_innet
  have ho_out_len : sO.g_outs.length = 2 := hsO_len.g_outs
  have ho_tto_len : sO.g_tto.length = 2 := hsO_len.g_tto
  have ho_tto : o.toNat < sO.g_tto.length := by rw [ho_tto_len]; omega
  have hj_tin_len : sO.g_tin.length = 3 := hsO_len.g_tin
  refine wp_loop_group (fun ki ⟨_jI, sl, sh, i, _⟩ mI =>
    i.toNat ≤ n.toNat ∧ ki = n.toNat - i.toNat ∧ mC = mI ∧
    ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
      coeff128 s.modW sl sh =
        polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 i.toNat)
    ?_ (fun Ji hJi => by
      have hm_s : Unit → _ := fun _ => hm; clear hm
      sym => fsteps; ftactic =>
        clear hm_s
        refine hJi n.toNat (j0, 0#64, 0#64, 0#32, ()) mC
          ⟨Nat.zero_le _, Nat.sub_zero _, rfl, fun ρ _ => ?_⟩
        simp [coeff128, polyEval, polyEvalRange])
  · rintro Ji ki ⟨jI, sl, sh, i, _⟩ mI hrecI ⟨hi_le, rfl, rfl, hCur⟩
    dsimp only at hi_le hCur ⊢
    have hm_s : Unit → _ := fun _ => hm; clear hm
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hm := hm_s (); clear hm_s
          have hi_lt : i.toNat < n.toNat := by c0_omega
          have hi5 : (5 * i).toNat = 5 * i.toNat := bv32_mul5_toNat (by omega)
          have hmlen_lt : 5 * i.toNat < gY1.length := by omega
          have hmlen_bv : (5 * i).toNat < gY1.length := by rw [hi5]; exact hmlen_lt
          have hm1_bd := hMono1 i.toNat hi_lt
          rw [← hsO_gsy] at hm
          sym => fsteps_nogrp; ftactic =>
            rename_i hm_raw; clear hm_raw
            rw [hsO_gsy] at hm
            let mlen := gY1[5 * i.toNat]'hmlen_lt
            have hmlen_eq : mlen = gY1.getD (5 * i.toNat) 0#32 :=
              (d_getD_eq_getElem gY1 0#32 hmlen_lt).symm
            have hmlen4 : mlen.toNat ≤ 4 := by rw [hmlen_eq]; exact hm1_bd.2
            refine wp_loop_group (ts := [i32, .bool, i32]) (fun kk ⟨_jK, one, k2, _⟩ mK =>
              1 ≤ k2.toNat ∧ k2.toNat ≤ mlen.toNat + 1 ∧ kk = mlen.toNat + 1 - k2.toNat ∧
              mC = mK ∧
              (one = true → ∀ r < k2.toNat - 1, ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                cSig g ρ bindArr (gY1.getD (5 * i.toNat + 1 + r) 0#32).toNat = true) ∧
              (one = false → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                ∃ r < mlen.toNat,
                  cSig g ρ bindArr (gY1.getD (5 * i.toNat + 1 + r) 0#32).toNat = false))
              ?_ (fun Jk hJk => by
                have hm_s : Unit → _ := fun _ => hm; clear hm
                sym => fsteps; ftactic =>
                  clear hm_s
                  exact hJk mlen.toNat (jI, true, 1#32, ()) mC
                    ⟨by decide, by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega,
                     by rw [show (1#32 : BitVec 32).toNat = 1 from rfl]; omega, rfl,
                     fun _ r hr => by rw [show (1#32 : BitVec 32).toNat = 1 from rfl] at hr; omega,
                     fun h => by cases h⟩)
            · rintro Jk kk ⟨jK, one, k2, _⟩ mK hrecK
                ⟨hk2_1, hk2_le, rfl, rfl, hOneT, hOneF⟩
              dsimp only at hk2_1 hk2_le hOneT hOneF ⊢
              refine wp_join_group (fun _ mA => mC = mA ∧ (one = false ∨ mlen.toNat < k2.toNat))
                ?_ ?_
              · rintro _ _ mA ⟨rfl, hend⟩
                refine wp_join_group (fun ⟨sl', sh', _⟩ mCadd => mC = mCadd ∧
                  ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat → coeff128 s.modW sl' sh' =
                    polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1
                      (i.toNat + 1)) ?_ ?_
                · rintro _ ⟨sl', sh', _⟩ mCadd ⟨rfl, hN⟩
                  have hm_s : Unit → _ := fun _ => hm; clear hm
                  sym => fsteps; ftactic =>
                    clear hm_s
                    have hip1 := bv32_add1_toNat (by omega : i.toNat + 1 < 2 ^ 32)
                    refine hrecI (n.toNat - (i + 1).toNat) (jK, sl', sh', i + 1, ()) mC
                      (by omega) ⟨by c0_omega, rfl, rfl, fun ρ hR => ?_⟩
                    rw [hip1]; exact hN ρ hR
                · intro _Jc _hJc
                  have hgcl_i : i.toNat < gL1.length := by omega
                  have hgch_i : i.toNat < gH1.length := by omega
                  rw [← hsO_gcl, ← hsO_gch] at hm
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        rename_i hm_raw; clear hm_raw
                        subst ‹one = true›
                        have hc_mem : (arCtxMem cx sO ⋆ (arrayPad i32 s.gsy gY1 ⋆
                            array64 sO.gcl gL1 ⋆ array64 sO.gch gH1 ⋆ F)) mC :=
                          sep_cast hm (by ac_rfl)
                        clear hm
                        apply gate_wp_call; dsimp only [vals, Arg.val]
                        refine hCadd _ _ _ _ ⟨sO, _,
                          by rw [hsO_nout, hsO_mlo, hsO_mhi]; exact hmasks, hc_mem,
                          fun sl' sh' hadd => ?_⟩
                        clear hc_mem
                        sym => fsteps; ftactic =>
                          refine ⟨rfl, fun ρ hR => ?_⟩
                          rw [hsO_nout] at hadd
                          rw [hadd, ← d_getD_eq_getElem gL1 0#64 hgcl_i,
                            ← d_getD_eq_getElem gH1 0#64 hgch_i]
                          have hmvl := gate_monoValL_iff_one (σ := cSig g ρ bindArr) (gsy := gY1)
                            (i := i.toNat) (mlen := mlen.toNat) (k2 := k2.toNat) (one := true)
                            (congrArg BitVec.toNat hmlen_eq)
                            (Or.inr (hend.resolve_left (by decide)))
                            (fun _ r hr => hOneT rfl r hr ρ hR) (fun h => by cases h)
                          rw [← gate_polyEval_step (by omega) (hCur ρ hR), hmvl]
                          rfl
                    · ftactic =>
                        have honeF : one = false := by assumption
                        subst honeF
                        refine ⟨rfl, fun ρ hR => ?_⟩
                        have hmvl := gate_monoValL_iff_one (σ := cSig g ρ bindArr) (gsy := gY1)
                          (i := i.toNat) (mlen := mlen.toNat) (k2 := k2.toNat) (one := false)
                          (congrArg BitVec.toNat hmlen_eq) (Or.inl rfl)
                          (fun h => by cases h) (fun _ => hOneF rfl ρ hR)
                        simpa [hmvl] using gate_polyEval_step (by omega) (hCur ρ hR)
              · intro _Ja _hJa
                have hm_s : Unit → _ := fun _ => hm; clear hm
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hm := hm_s (); clear hm_s
                      have hhone : one = true := ‹one = true›
                      have hk2_lt : k2.toNat ≤ mlen.toNat := by dsimp only [mlen] at *; c0_omega
                      have hx_lt_nat : 5 * i.toNat + k2.toNat < gY1.length := by omega
                      have hx_lt_bv : (5 * i).toNat + k2.toNat < gY1.length := by
                        rw [hi5]; exact hx_lt_nat
                      have hx_idx_eq :
                          (BitVec.setWidth 64 (5 * i) + BitVec.setWidth 64 k2).toNat =
                            5 * i.toNat + k2.toNat := by
                        rw [BitVec.toNat_add, bv64_sw_toNat, bv64_sw_toNat, hi5,
                          Nat.mod_eq_of_lt (by omega)]
                      have hx_sw :
                          (BitVec.setWidth 64 (5 * i) + BitVec.setWidth 64 k2).toNat <
                            gY1.length := by
                        rw [hx_idx_eq]; exact hx_lt_nat
                      rw [← hsO_gsy] at hm
                      sym => fsteps_nogrp; ftactic =>
                        rename_i hm_raw; clear hm_raw
                        rw [hsO_gsy] at hm
                        let x :=
                          gY1[(BitVec.setWidth 64 (5 * i) + BitVec.setWidth 64 k2).toNat]'hx_sw
                        have hx_eq : x = gY1.getD (5 * i.toNat + k2.toNat) 0#32 := by
                          dsimp only [x]
                          rw [← d_getD_eq_getElem gY1 0#32 hx_sw, hx_idx_eq]
                        refine wp_loop_group (ts := [i32, .bool, i32]) (fun kj ⟨j, fv, val, _⟩ mJ =>
                          j.toNat ≤ nin.toNat ∧ kj = nin.toNat - j.toNat ∧ mC = mJ ∧
                          (fv = true → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                            (val ≠ 0#32 ↔ cSig g ρ bindArr x.toNat = true)))
                          ?_ (fun Jj hJj => by
                            have hm_s : Unit → _ := fun _ => hm; clear hm
                            sym => fsteps; ftactic =>
                              clear hm_s
                              exact hJj nin.toNat (0#32, false, 0#32, ()) mC
                                ⟨Nat.zero_le _, Nat.sub_zero _, rfl, fun h => by cases h⟩)
                        · rintro Jj kj ⟨j, fv, val, _⟩ mJ hrecJ ⟨hj_le, rfl, rfl, hFv⟩
                          dsimp only at hj_le hFv ⊢
                          have hm_s : Unit → _ := fun _ => hm; clear hm
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hm := hm_s (); clear hm_s
                                have hj_lt : j.toNat < nin.toNat := by c0_omega
                                have hj_in : j.toNat < sO.g_innet.length := by rw [hj_in_len]; omega
                                have hj_tin : j.toNat < sO.g_tin.length := by rw [hj_tin_len]; omega
                                refine wp_join_group (fun ⟨fv', val', _⟩ mJ2 => mC = mJ2 ∧
                                  (fv' = true → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                                    (val' ≠ 0#32 ↔ cSig g ρ bindArr x.toNat = true)))
                                  (fun _ ⟨fv', val', _⟩ mJ2 ⟨rfl, hFv'⟩ => by
                                    have hm_s : Unit → _ := fun _ => hm; clear hm
                                    sym => fsteps; ftactic =>
                                      clear hm_s
                                      have hjp1 := bv32_add1_toNat (by omega : j.toNat + 1 < 2 ^ 32)
                                      exact hrecJ (nin.toNat - (j + 1).toNat)
                                        (j + 1, fv', val', ()) mC
                                        (by omega) ⟨by c0_omega, rfl, rfl, hFv'⟩)
                                  (fun _Jm _hJm => by
                                    have hmJ_a : (arCtxMem cx sO ⋆ (arrayPad i32 s.gsy gY1 ⋆
                                        array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆ F)) mC :=
                                      sep_cast hm (by ac_rfl)
                                    have ⟨_, hmJ_g⟩ := arCtxMem_iff_gate.mp hmJ_a
                                    dsimp only [arCtxGateMem] at hmJ_g
                                    clear hm hmJ_a
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨rfl, hFv⟩
                                      · ftactic =>
                                          have hxi_eq : x.toNat =
                                              2 * (s.g_innet.getD j.toNat 0#32).toNat := by
                                            have hinj : sO.g_innet[j.toNat]'hj_in =
                                                s.g_innet.getD j.toNat 0#32 := by
                                              rw [d_getD_eq_getElem s.g_innet 0#32
                                                (by rw [← hsO_innet]; exact hj_in)]
                                              simp only [hsO_innet]
                                            have hlt32 : 2 * (s.g_innet.getD j.toNat 0#32).toNat <
                                                2 ^ 32 := by
                                              have := hins j.toNat hj_lt; omega
                                            have h1 : x = 2#32 * sO.g_innet[j.toNat]'hj_in := by
                                              dsimp only [x]; c0_grind
                                            rw [hinj] at h1
                                            have h1n := congrArg BitVec.toNat h1
                                            rwa [BitVec.toNat_mul,
                                              show (2#32).toNat = 2 from rfl,
                                              Nat.mod_eq_of_lt hlt32] at h1n
                                          refine ⟨rfl, fun _ ρ hR => ?_⟩
                                          rw [hxi_eq, ← hR.1 j.toNat hj_lt,
                                            show sO.g_tin[j.toNat]'hj_tin =
                                                s.g_tin.getD j.toNat 0#64 from by
                                              rw [d_getD_eq_getElem s.g_tin 0#64
                                                (by rw [← hsO_tin]; omega)]
                                              simp only [hsO_tin]]
                                          exact row_shr_and1_ne0 _ t ht64
                                      · ftactic => exact ⟨rfl, hFv⟩)
                            · ftactic =>
                                have hm := hm_s (); clear hm_s
                                refine wp_join_group (fun ⟨fv', val', _⟩ mJ2 => mC = mJ2 ∧
                                  (fv' = true → ∀ ρ, GateRowOk g bindArr nin nout s ρ t.toNat →
                                    (val' ≠ 0#32 ↔ cSig g ρ bindArr x.toNat = true)))
                                  (fun _ ⟨fv', val', _⟩ mJ2 ⟨rfl, hFv'⟩ => by
                                    have hm_s : Unit → _ := fun _ => hm; clear hm
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                          clear hm_s
                                          have hk2p1 :=
                                            bv32_add1_toNat (by omega : k2.toNat + 1 < 2 ^ 32)
                                          refine hrecK (mlen.toNat + 1 - (k2 + 1).toNat)
                                            (j, decide (val' ≠ 0#32), k2 + 1, ()) mC
                                            (by omega) ⟨by c0_omega, by c0_omega,
                                              rfl, rfl, fun hd r hr ρ hR => ?_, fun hd ρ hR => ?_⟩
                                          · try dsimp only at hr
                                            rw [hk2p1] at hr
                                            rcases Nat.eq_or_lt_of_le
                                                (show r ≤ k2.toNat - 1 by omega)
                                              with rfl | hrlt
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
                                              hv0 ((hFv' ‹fv' = true› ρ hR).mpr hct))
                                  (fun _Jf _hJf => by
                                    have hmJ_a : (arCtxMem cx sO ⋆ (arrayPad i32 s.gsy gY1 ⋆
                                        array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆ F)) mC :=
                                      sep_cast hm (by ac_rfl)
                                    have ⟨_, hmJ_g⟩ := arCtxMem_iff_gate.mp hmJ_a
                                    dsimp only [arCtxGateMem] at hmJ_g
                                    clear hm hmJ_a
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact ⟨rfl, hFv⟩
                                      · ftactic =>
                                          have hnout2 : nout.toNat = 2 := by
                                            have h1 : nout = 2#32 := by
                                              try dsimp only [Val] at *
                                              simpa [BitVec.ofNat_eq_ofNat] using ‹nout = 2›
                                            rw [h1]; decide
                                          have hxo_eq : x.toNat =
                                              2 * (s.g_outs.getD 0 0#32).toNat := by
                                            have ho0s : sO.g_outs[0]'(by rw [ho_out_len]; decide) =
                                                s.g_outs.getD 0 0#32 := by
                                              rw [d_getD_eq_getElem s.g_outs 0#32
                                                (by rw [← hsO_outs, ho_out_len]; decide)]
                                              simp only [hsO_outs]
                                            have hlt32 : 2 * (s.g_outs.getD 0 0#32).toNat <
                                                2 ^ 32 := by
                                              have := houts 0 (by omega); omega
                                            have h1 : x = 2#32 *
                                                sO.g_outs[0]'(by rw [ho_out_len]; decide) := by
                                              dsimp only [x]; c0_grind
                                            rw [ho0s] at h1
                                            have h1n := congrArg BitVec.toNat h1
                                            rwa [BitVec.toNat_mul, show (2#32).toNat = 2 from rfl,
                                              Nat.mod_eq_of_lt hlt32] at h1n
                                          refine ⟨rfl, fun _ ρ hR => ?_⟩
                                          have hgt0_eq : sO.g_tto[0]'(by rw [ho_tto_len]; decide) =
                                              s.g_tto.getD 0 0#64 := by
                                            rw [d_getD_eq_getElem s.g_tto 0#64
                                              (by rw [← hsO_tto, ho_tto_len]; decide)]
                                            simp only [hsO_tto]
                                          rw [hxo_eq, ← hR.2 0 (by omega), ← hgt0_eq]
                                          exact row_shr_and1_ne0 _ t ht64
                                      · ftactic => exact ⟨rfl, hFv⟩
                                      · ftactic => exact ⟨rfl, hFv⟩)
                  · ftactic => clear hm_s; exact ⟨rfl, Or.inl (by assumption)⟩
                  · ftactic => clear hm_s; exact ⟨rfl, Or.inr (by dsimp only [mlen] at *; c0_omega)⟩
      · ftactic =>
          have hm := hm_s (); clear hm_s
          have hi_eq : i.toNat = n.toNat := by c0_omega
          have hmC_a : (arCtxMem cx sO ⋆ (arrayPad i32 s.gsy gY1 ⋆ array64 s.gcl gL1 ⋆
              array64 s.gch gH1 ⋆ F)) mC := sep_cast hm (by ac_rfl)
          have ⟨_, hmC_g⟩ := arCtxMem_iff_gate.mp hmC_a
          dsimp only [arCtxGateMem] at hmC_g
          clear hm hmC_a
          sym =>
            fsteps_nogrp
            ftactic =>
              intro ρ hR
              rw [← hi_eq, ← hCur ρ hR]
              have hsh0 : sh = 0#64 := by
                try dsimp only [Val] at *; simpa [BitVec.ofNat_eq_ofNat] using ‹sh = 0›
              have hsl : sl = (s.g_tto.getD o.toNat 0#64 >>> BitVec.ofNat 64 t.toNat) &&& 1#64 := by
                have h1 := ‹sl = _›
                have hgt_eq : sO.g_tto[o.toNat]'(by rw [ho_tto_len]; omega) =
                    s.g_tto.getD o.toNat 0#64 := by
                  rw [d_getD_eq_getElem s.g_tto 0#64 (by rw [← hsO_tto, ho_tto_len]; omega)]
                  simp only [hsO_tto]
                rw [hgt_eq] at h1
                rw [h1, Nat.mod_eq_of_lt (by omega : t.toNat < 2 ^ 64),
                  Nat.mod_eq_of_lt ht64, show (1 : BitVec 64) = 1#64 from rfl]
                congr 1
                exact BitVec.eq_of_toNat_eq (by
                  simp [Nat.mod_eq_of_lt (by omega : t.toNat < 18446744073709551616)])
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

private noncomputable def gatePartnerFlat (cx pD : Val i64)
    (kraw nout nin nl jO o : Val i32) : Expr Val Cont [.bool] :=
  match fastToGrp 10 (gateEvalFlat cx pD kraw nout nin 0#32 (1#32 <<< (nl.toNat % 32))) with
  | .group (sig := [[.bits 32, .bits 32]]) bO _ =>
    match fastToJnz 10 (Blocks.get (bO ((fun _ _ => False), ())) .here (jO, o, ())) with
    | .jnz _ _ ePartner => ePartner
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

private theorem ar_do_gate_partner_wp {Γ : LeanQbe.T.Env}
    {cx : BitVec 64} {kraw nout nin nl jO o : BitVec 32} {s sO : ArCtxState} {g : Aig}
    {bindArr ruleOff ruleN partnerArr rO rN gY rM rP : List (BitVec 32)}
    {d6 d7 gcl gch gL gH rsL rsH rL rH : List (BitVec 64)}
    {gsy rsM rsPool : List (BitVec 32)}
    {F : Mem 64 → Prop} {mO : Mem 64} {Q : Post [.bool]} {X : XPost}
    (hkraw : (kraw &&& 255#32) = 6#32 → nout = 2#32)
    (hnout : nout = 1#32 ∨ nout = 2#32)
    (houts : ∀ q < nout.toNat, (s.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (houts_ne : nout.toNat = 2 → s.g_outs.getD 0 0#32 ≠ s.g_outs.getD 1 0#32)
    (hrow : ∀ ρ : Nat → Bool, ∃ t < 2 ^ nl.toNat, t < 64 ∧ GateRowOk g bindArr nin nout s ρ t)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
      RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool)
    (hsnO : sO.rs_n.toNat ≤ s.rs_cap.toNat) (hsptO : sO.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hsO_eq : sO = { s with rs_n := sO.rs_n, rs_ptop := sO.rs_ptop })
    (hrO_l : rO.length = ruleOff.length) (hrN_l : rN.length = ruleN.length)
    (hgY_l : gY.length = gsy.length) (hgL_l : gL.length = gcl.length)
    (hgH_l : gH.length = gch.length)
    (hrM_l : rM.length = rsM.length) (hrL_l : rL.length = rsL.length)
    (hrH_l : rH.length = rsH.length) (hrP_l : rP.length = rsPool.length)
    (hTotO : monoTotalWords rP rM sO.rs_n.toNat ≤ sO.rs_ptop.toNat)
    (hSyO : SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
      SymsBound rP rM sO.rs_n.toNat s.n_nets.toNat)
    (hSlO : ∀ r < sO.rs_n.toNat, MonoSliceOk rP (rM.getD r 0#32).toNat sO.rs_ptop.toNat ∧
      (rP.getD (rM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRsSortedO : RulesSorted rP rM sO.rs_n.toNat)
    (hRepO : ∀ ρ, RulesRep s.modW (cSig g ρ bindArr) sO rO rN rM rL rH rP)
    (hmO : (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
      arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
      array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
      array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F) mO)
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
          RulesRep s'.modW (cSig g ρ bindArr) s' ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
      (arCtxMem cx s' ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gsy' ⋆ array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆
        array (t := i32) s.rule_off ruleOff' ⋆ array (t := i32) s.rule_n ruleN' ⋆
        array (t := i32) s.partner partnerArr' ⋆ rsMem s' rsM' rsL' rsH' rsPool' ⋆ F) m' →
      Q (ok, ⟨⟩) m') :
    wp Γ Q X (gatePartnerFlat cx s.dense kraw nout nin nl jO o) mO := by
  have hsO_len : ArCtxLengthsOk sO := by ar_ctx_lengths
  have hgl_o : sO.g_outs.length = 2 := hsO_len.g_outs
  have hgl_t : sO.g_tto.length = 2 := hsO_len.g_tto
  have hpart_len : s.n_nets.toNat ≤ partnerArr.length := (hRep (fun _ => false)).1.1
  refine wp_join_group (ts := []) (fun _ mJ => Q (true, ⟨⟩) mJ)
    (fun _ _ mJ h => by sym => fsteps; ftactic => exact h) fun _Js _hJs => ?_
  have ho0_lt : (s.g_outs.getD 0 0#32).toNat < partnerArr.length := by
    have := houts 0 (by rcases hnout with rfl | rfl <;> decide); omega
  have hmO_orig : Unit → _ := fun _ => hmO
  have hmO_p : (arCtxMem cx sO ⋆ (array (t := i32) sO.partner partnerArr ⋆
      (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
        array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
        rsMem sO rM rL rH rP ⋆ F))) mO := by
    rw [show sO.partner = s.partner by rw [hsO_eq]]
    framecalc using hmO
  generalize hRpart : (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
    arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
    array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
    rsMem sO rM rL rH rP ⋆ F) = Rpart at hmO_p
  have ⟨_, hmO_g⟩ := arCtxMem_iff_gate.mp hmO_p
  dsimp only [arCtxGateMem] at hmO_g
  have hblk0_l : sO.blk0.length = 26 := rfl
  have hblk0_pa : sO.blk0[16]'(by omega) = sO.partner := rfl
  clear hmO hmO_p
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ false sO rO rN partnerArr gY gL gH rM rL rH rP mO
          hsnO hsptO hsO_eq hrO_l hrN_l rfl hgY_l hgL_l hgH_l
          hrM_l hrL_l hrH_l hrP_l (fun h => by cases h) (hmO_orig ())
    · ftactic =>
        clear hmO_orig
        have hkind6 : (kraw &&& 255#32) = 6#32 := by c0_omega
        have hgo0_eq : sO.g_outs[0]'(by rw [hgl_o]; decide) = s.g_outs.getD 0 0#32 := by
          rw [d_getD_eq_getElem s.g_outs 0#32
            (by rw [← show sO.g_outs = s.g_outs by rw [hsO_eq], hgl_o]; decide)]
          simp only [show sO.g_outs = s.g_outs by rw [hsO_eq]]
        have hgo1_eq : sO.g_outs[1]'(by rw [hgl_o]; decide) = s.g_outs.getD 1 0#32 := by
          rw [d_getD_eq_getElem s.g_outs 0#32
            (by rw [← show sO.g_outs = s.g_outs by rw [hsO_eq], hgl_o]; decide)]
          simp only [show sO.g_outs = s.g_outs by rw [hsO_eq]]
        have hgt0_eq : sO.g_tto[0]'(by rw [hgl_t]; decide) = s.g_tto.getD 0 0#64 := by
          rw [d_getD_eq_getElem s.g_tto 0#64
            (by rw [← show sO.g_tto = s.g_tto by rw [hsO_eq], hgl_t]; decide)]
          simp only [show sO.g_tto = s.g_tto by rw [hsO_eq]]
        have hgt1_eq : sO.g_tto[1]'(by rw [hgl_t]; decide) = s.g_tto.getD 1 0#64 := by
          rw [d_getD_eq_getElem s.g_tto 0#64
            (by rw [← show sO.g_tto = s.g_tto by rw [hsO_eq], hgl_t]; decide)]
          simp only [show sO.g_tto = s.g_tto by rw [hsO_eq]]
        have hand0 : s.g_tto.getD 0 0#64 &&& s.g_tto.getD 1 0#64 = 0#64 := by
          rw [← hgt0_eq, ← hgt1_eq]
          try dsimp only [Val] at *
          simpa [BitVec.ofNat_eq_ofNat] using (by assumption : sO.g_tto[0] &&& sO.g_tto[1] = 0)
        have hnout2 : nout.toNat = 2 := by rw [hkraw hkind6]; decide
        have ho1_lt : (s.g_outs.getD 1 0#32).toNat < partnerArr.length := by
          have := houts 1 (by omega); omega
        have ho0_idx : (sO.g_outs[0]'(by rw [hgl_o]; decide)).toNat < partnerArr.length := by
          rw [hgo0_eq]; exact ho0_lt
        have ho1_idx : (sO.g_outs[1]'(by rw [hgl_o]; decide)).toNat < partnerArr.length := by
          rw [hgo1_eq]; exact ho1_lt
        have ho0_sw :
            (BitVec.setWidth 64 (sO.g_outs[0]'(by rw [hgl_o]; decide))).toNat <
              partnerArr.length := by
          rw [bv64_sw_toNat]; exact ho0_idx
        have ho1_sw :
            (BitVec.setWidth 64 (sO.g_outs[1]'(by rw [hgl_o]; decide))).toNat <
              (partnerArr.set
                (BitVec.setWidth 64 (sO.g_outs[0]'(by rw [hgl_o]; decide))).toNat
                (sO.g_outs[1]'(by rw [hgl_o]; decide))).length := by
          rw [List.length_set, bv64_sw_toNat]; exact ho1_idx
        sym => fsteps; ftactic =>
          let o0 := s.g_outs.getD 0 0#32
          let o1 := s.g_outs.getD 1 0#32
          let pa' := (partnerArr.set o0.toNat o1).set o1.toNat o0
          refine hQ true sO rO rN pa' gY gL gH rM rL rH rP _
            hsnO hsptO hsO_eq hrO_l hrN_l (by simp [pa']) hgY_l hgL_l hgH_l
            hrM_l hrL_l hrH_l hrP_l
            (fun _ => ⟨hTotO, hSyO, fun r hr => (hSlO r hr).2, hRsSortedO, fun ρ => ?_⟩) ?_
          · refine ⟨?_, by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl]; exact hRepO ρ⟩
            obtain ⟨t, _, ht64, hrowT⟩ := hrow ρ
            have hno := gate_partner_no_both hand0 ht64
            rw [hrowT.2 0 (by omega), hrowT.2 1 (by omega)] at hno
            exact partnerRep_set_pair (hRep ρ).1 (houts 0 (by omega)) (houts 1 (by omega))
              (houts_ne hnout2) hno
          · rw [show (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆
                array64 (s.dense + 896#64) d7 ⋆ arrayPad i32 s.gsy gY ⋆
                array64 s.gcl gL ⋆ array64 s.gch gH ⋆
                array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
                array (t := i32) s.partner pa' ⋆ rsMem sO rM rL rH rP ⋆ F) =
              (arCtxMem cx sO ⋆ (array (t := i32) s.partner pa' ⋆ Rpart)) by
              subst hRpart; ac_rfl]
            refine arCtxMem_iff_gate.mpr ⟨hsO_len, ?_⟩
            rw [show s.partner = sO.partner by rw [hsO_eq]]
            dsimp only [arCtxGateMem, pa', o0, o1]
            simp only [bv64_sw_toNat] at *
            rw [← hgo0_eq, ← hgo1_eq]
            framecalc
    · ftactic =>
        exact hQ true sO rO rN partnerArr gY gL gH rM rL rH rP mO
          hsnO hsptO hsO_eq hrO_l hrN_l rfl hgY_l hgL_l hgH_l
          hrM_l hrL_l hrH_l hrP_l
          (fun _ => ⟨hTotO, hSyO, fun r hr => (hSlO r hr).2, hRsSortedO, fun ρ =>
            ⟨(hRep ρ).1, by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl]; exact hRepO ρ⟩⟩)
          (hmO_orig ())

private theorem gate_install_out_wp {Γ : LeanQbe.T.Env}
    (hInstall : Γ.Has "ar_install_rule" arInstallRuleSpec)
    {cx : BitVec 64} {o n : BitVec 32} {s sO : ArCtxState} {g : Aig}
    {bindArr ruleOff ruleN partnerArr rO rN gY1 rM rP : List (BitVec 32)}
    {d6 d7 gcl gch gL1 gH1 rsL rsH rL rH : List (BitVec 64)}
    {gsy rsM rsPool : List (BitVec 32)}
    {F : Mem 64 → Prop} {mC : Mem 64} {Q : Post [.bool]} {X : XPost}
    {kTrue : Expr Val Cont [.bool]} {nout_val : Nat}
    (ho_lt : o.toNat < nout_val)
    (ho_outs : ∀ q < nout_val, (s.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (ho_out_idx : o.toNat < sO.g_outs.length)
    (hn16 : n.toNat ≤ 16) (hnn30 : s.n_nets.toNat ≤ 0x3FFFFFFF)
    (hrcap30 : s.rs_cap.toNat < 2 ^ 30) (hrpcap32 : s.rs_pcap.toNat < 2 ^ 32)
    (hmasks : MasksOk s.modW s.mlo s.mhi)
    (hgsy : 85 ≤ gsy.length) (hgcl : 16 ≤ gcl.length) (hgch : 16 ≤ gch.length)
    (hVs : ∀ j < 4, (s.g_vs.getD j 0#32).toNat / 2 < s.n_nets.toNat)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
      RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool)
    (hsnO : sO.rs_n.toNat ≤ s.rs_cap.toNat) (hsptO : sO.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hsO_eq : sO = { s with rs_n := sO.rs_n, rs_ptop := sO.rs_ptop })
    (hrO_l : rO.length = ruleOff.length) (hrN_l : rN.length = ruleN.length)
    (hgY1_l : gY1.length = gsy.length) (hgL1_l : gL1.length = gcl.length)
    (hgH1_l : gH1.length = gch.length)
    (hrM_l : rM.length = rsM.length) (hrL_l : rL.length = rsL.length)
    (hrH_l : rH.length = rsH.length) (hrP_l : rP.length = rsPool.length)
    (hTotO : monoTotalWords rP rM sO.rs_n.toNat ≤ sO.rs_ptop.toNat)
    (hSyO : SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
      SymsBound rP rM sO.rs_n.toNat s.n_nets.toNat)
    (hSlO : ∀ r < sO.rs_n.toNat, MonoSliceOk rP (rM.getD r 0#32).toNat sO.rs_ptop.toNat ∧
      (rP.getD (rM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRsSortedO : RulesSorted rP rM sO.rs_n.toNat)
    (hRepO : ∀ ρ, RulesRep s.modW (cSig g ρ bindArr) sO rO rN rM rL rH rP)
    (hMono1 : ∀ i < n.toNat, MonoSliceOk gY1 (5 * i) 80 ∧ (gY1.getD (5 * i) 0#32).toNat ≤ 4 ∧
      ∀ sym ∈ symListAt gY1 (5 * i), ∃ j < 4, sym = (sO.g_vs.getD j 0#32).toNat)
    (hMonoSorted1 : ∀ i < n.toNat, MonoSorted gY1 (5 * i))
    (hpoly_ok : ∀ ρ : Nat → Bool,
      polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
        bv s.modW (cSig g ρ bindArr (2 * (s.g_outs.getD o.toNat 0#32).toNat)))
    (hmC' : (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
      arrayPad i32 s.gsy gY1 ⋆ array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
      array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
      array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F) mC)
    (failQ : ∀ s1 rO1 rN1 gY gL gH rM1 rL1 rH1 rP1 m1,
      s1.rs_n.toNat ≤ s.rs_cap.toNat → s1.rs_ptop.toNat ≤ s.rs_pcap.toNat →
      s1 = { s with rs_n := s1.rs_n, rs_ptop := s1.rs_ptop } →
      rO1.length = ruleOff.length → rN1.length = ruleN.length →
      gY.length = gsy.length → gL.length = gcl.length → gH.length = gch.length →
      rM1.length = rsM.length → rL1.length = rsL.length → rH1.length = rsH.length →
      rP1.length = rsPool.length →
      (arCtxMem cx s1 ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
        array (t := i32) s.rule_off rO1 ⋆ array (t := i32) s.rule_n rN1 ⋆
        array (t := i32) s.partner partnerArr ⋆ rsMem s1 rM1 rL1 rH1 rP1 ⋆ F) m1 →
      Q (false, ⟨⟩) m1)
    (hkTrue : ∀ m1,
      (∃ s1 rO1 rN1 gY gL gH rM1 rL1 rH1 rP1,
        GateEvalOutInv cx s g bindArr ruleOff ruleN partnerArr d6 d7 gsy gcl gch
          rsM rsL rsH rsPool F s1 rO1 rN1 gY gL gH rM1 rL1 rH1 rP1 m1) →
      wp Γ Q X kTrue m1) :
    wp Γ Q X (@Expr.call Val Cont [.bool] "ar_install_rule" [i64, i32, i32] [.bool]
      (Arg.var cx, Arg.var (sO.g_outs[o.toNat]'ho_out_idx), Arg.var n, ())
      (fun p => Expr.jnz (Arg.var p.fst) kTrue (Expr.ret (Arg.imm false, ()))) .auto) mC := by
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
  clear hmC'
  apply gate_wp_call; dsimp only [vals, Arg.val]
  refine hInstall _ _ _ _ ⟨sO, rO, rN, partnerArr, rM, rL, rH, rP, gY1, gL1,
    gH1, (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
      u32PadTail s.gsy gY1.length ⋆ F),
    (by rw [← d_getD_eq_getElem sO.g_outs 0#32 ho_out_idx,
          show sO.g_outs = s.g_outs by rw [hsO_eq],
          show sO.n_nets = s.n_nets by rw [hsO_eq]]
        exact ho_outs o.toNat ho_lt),
    hn16,
    by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]; exact hnn30,
    by rw [show sO.rs_cap = s.rs_cap by rw [hsO_eq]]; exact hrcap30,
    by rw [show sO.rs_pcap = s.rs_pcap by rw [hsO_eq]]; exact hrpcap32,
    (hRepO (fun _ => false)).1, (hRepO (fun _ => false)).2.1,
    by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]
       exact (hRep (fun _ => false)).1.1,
    by rw [show sO.rs_cap = s.rs_cap by rw [hsO_eq]]; exact hsnO,
    by rw [show sO.rs_pcap = s.rs_pcap by rw [hsO_eq]]; exact hsptO,
    (hRepO (fun _ => false)).2.2.2.2.1, (hRepO (fun _ => false)).2.2.2.2.2.1,
    (hRepO (fun _ => false)).2.2.2.2.2.2.1,
    (hRepO (fun _ => false)).2.2.2.2.2.2.2.1,
    by omega, by omega, by omega,
    by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl,
        show sO.mlo = s.mlo by rw [hsO_eq],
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
      array (t := i32) s.partner partnerArr ⋆
      rsMem s1 rM1 rL1 rH1 rP1 ⋆ F) m1 := by
    rw [show s1.rule_off = s.rule_off by rw [hs1_base],
      show s1.rule_n = s.rule_n by rw [hs1_base],
      show s1.partner = s.partner by rw [hs1_base],
      show s1.gsy = s.gsy by rw [hs1_base],
      show s1.gcl = s.gcl by rw [hs1_base],
      show s1.gch = s.gch by rw [hs1_base]] at hm1
    rw [arrayPad_u32_unfold]
    framecalc using hm1
  clear hm1 hmI
  cases hokI_b : okI
  · apply gate_wp_jnz_false rfl
    exact failQ s1 rO1 rN1 gY1 gL1 gH1 rM1 rL1 rH1 rP1 m1
      (by rw [hsO_eq] at hsn1; exact hsn1)
      (by rw [hsO_eq] at hspt1; exact hspt1)
      hs1_base (hrO1.trans hrO_l) (hrN1.trans hrN_l)
      hgY1_l hgL1_l hgH1_l
      (hrM1.trans hrM_l) (hrL1.trans hrL_l) (hrH1.trans hrH_l)
      (hrP1.trans hrP_l) hm1'
  · apply gate_wp_jnz_true rfl
    obtain ⟨hTot1, hSy1, hSl1, hRsSorted1, hRep1⟩ := hokI hokI_b
    have hGsyBound : ∀ ii < n.toNat, ∀ x ∈ symListAt gY1 (5 * ii),
        x / 2 < s.n_nets.toNat := by
      intro ii hii x hx
      obtain ⟨j, hj4, rfl⟩ := (hMono1 ii hii).2.2 x hx
      rw [show sO.g_vs = s.g_vs by rw [hsO_eq]]
      exact hVs j hj4
    exact hkTrue m1 ⟨s1, rO1, rN1, gY1, gL1, gH1, rM1, rL1, rH1, rP1,
      by rw [hsO_eq] at hsn1; exact hsn1,
      by rw [hsO_eq] at hspt1; exact hspt1,
      hs1_base, hrO1.trans hrO_l, hrN1.trans hrN_l,
      hgY1_l, hgL1_l, hgH1_l,
      hrM1.trans hrM_l, hrL1.trans hrL_l, hrH1.trans hrH_l,
      hrP1.trans hrP_l, hTot1,
      fun hSb => hSy1 s.n_nets.toNat (hSyO hSb) hGsyBound,
      hSl1, hRsSorted1,
      fun ρ => by
        rw [show s.modW = s1.modW by rw [hs1_base]; rfl]
        refine hRep1 (cSig g ρ bindArr)
          (by rw [show sO.n_nets = s.n_nets by rw [hsO_eq]]
              exact (hRep ρ).1) ?_ ?_
        · rw [show sO.modW = s.modW by rw [hsO_eq]; rfl]; exact hRepO ρ
        · have ho_eq : sO.g_outs[o.toNat]'ho_out_idx =
              s.g_outs.getD o.toNat 0#32 := by
            rw [d_getD_eq_getElem s.g_outs 0#32
              (by rw [← show sO.g_outs = s.g_outs by rw [hsO_eq]]
                  exact ho_out_idx)]
            simp only [show sO.g_outs = s.g_outs by rw [hsO_eq]]
          rw [show sO.modW = s.modW by rw [hsO_eq]; rfl, ho_eq]
          exact hpoly_ok ρ,
      hm1'⟩

private noncomputable def gateAfterDcanonFlat (cx pD : Val i64)
    (kraw nout nin nl jO o n : Val i32) (J : Cont [i32, i32]) : Expr Val Cont [.bool] :=
  match fastToGrp 10 (gateEvalFlat cx pD kraw nout nin 0#32 (1#32 <<< (nl.toNat % 32))) with
  | .group (sig := [[.bits 32, .bits 32]]) bO _ =>
    match fastToJnz 10 (Blocks.get (bO (J, ())) .here (jO, o, ())) with
    | .jnz _ (.group (sig := [[.bits 64]]) bSel _) _ =>
      let p := if o = 0#32 then pD + 768#64 else pD + 896#64
      match Blocks.get (bSel ((fun _ _ => False), ())) .here (p, ()) with
      | .call (bs := [.bits 32]) _ _ kCan _ => kCan (n, ())
      | e => e
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

private theorem ar_do_gate_after_dcanon_wp {Γ : LeanQbe.T.Env}
    (hCadd : Γ.Has "ar_cadd" arCaddSpec)
    (hInstall : Γ.Has "ar_install_rule" arInstallRuleSpec)
    {cx : BitVec 64} {kraw nout nin nl jO o n : BitVec 32} {s sO : ArCtxState} {g : Aig}
    {bindArr ruleOff ruleN partnerArr rO rN gY1 rM rP : List (BitVec 32)}
    {d6 d7 gcl gch gL1 gH1 rsL rsH rL rH : List (BitVec 64)}
    {gsy rsM rsPool : List (BitVec 32)}
    {F : Mem 64 → Prop} {mC : Mem 64} {Q : Post [.bool]} {X : XPost} {J : Cont [i32, i32]}
    (hnout : nout = 1#32 ∨ nout = 2#32) (hnin : nin = 2#32 ∨ nin = 3#32)
    (hnl1 : 1 ≤ nl.toNat) (hnl6 : nl.toNat ≤ 6)
    (ho_lt : o.toNat < nout.toNat) (ho_out_idx : o.toNat < sO.g_outs.length)
    (hn16 : n.toNat ≤ 16) (hnn30 : s.n_nets.toNat ≤ 0x3FFFFFFF)
    (hrcap30 : s.rs_cap.toNat < 2 ^ 30) (hrpcap32 : s.rs_pcap.toNat < 2 ^ 32)
    (hmasks : MasksOk s.modW s.mlo s.mhi) (hnout1 : 1 ≤ s.modW)
    (hgsy : 85 ≤ gsy.length) (hgcl : 16 ≤ gcl.length) (hgch : 16 ≤ gch.length)
    (houts : ∀ q < nout.toNat, (s.g_outs.getD q 0#32).toNat < s.n_nets.toNat)
    (hins : ∀ j < nin.toNat, (s.g_innet.getD j 0#32).toNat < s.n_nets.toNat)
    (hrow : ∀ ρ : Nat → Bool, ∃ t < 2 ^ nl.toNat, t < 64 ∧ GateRowOk g bindArr nin nout s ρ t)
    (hVs : ∀ j < 4, (s.g_vs.getD j 0#32).toNat / 2 < s.n_nets.toNat)
    (hRep : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
      RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool)
    (hsnO : sO.rs_n.toNat ≤ s.rs_cap.toNat) (hsptO : sO.rs_ptop.toNat ≤ s.rs_pcap.toNat)
    (hsO_eq : sO = { s with rs_n := sO.rs_n, rs_ptop := sO.rs_ptop })
    (hrO_l : rO.length = ruleOff.length) (hrN_l : rN.length = ruleN.length)
    (hgY1_l : gY1.length = gsy.length) (hgL1_l : gL1.length = gcl.length)
    (hgH1_l : gH1.length = gch.length)
    (hrM_l : rM.length = rsM.length) (hrL_l : rL.length = rsL.length)
    (hrH_l : rH.length = rsH.length) (hrP_l : rP.length = rsPool.length)
    (hTotO : monoTotalWords rP rM sO.rs_n.toNat ≤ sO.rs_ptop.toNat)
    (hSyO : SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
      SymsBound rP rM sO.rs_n.toNat s.n_nets.toNat)
    (hSlO : ∀ r < sO.rs_n.toNat, MonoSliceOk rP (rM.getD r 0#32).toNat sO.rs_ptop.toNat ∧
      (rP.getD (rM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hRsSortedO : RulesSorted rP rM sO.rs_n.toNat)
    (hRepO : ∀ ρ, RulesRep s.modW (cSig g ρ bindArr) sO rO rN rM rL rH rP)
    (hMono1 : ∀ i < n.toNat, MonoSliceOk gY1 (5 * i) 80 ∧ (gY1.getD (5 * i) 0#32).toNat ≤ 4 ∧
      ∀ sym ∈ symListAt gY1 (5 * i), ∃ j < 4, sym = (sO.g_vs.getD j 0#32).toNat)
    (hMonoSorted1 : ∀ i < n.toNat, MonoSorted gY1 (5 * i))
    (hmC' : (arCtxMem cx sO ⋆ array64 (s.dense + 768#64) d6 ⋆
      array64 (s.dense + 896#64) d7 ⋆ arrayPad i32 s.gsy gY1 ⋆
      array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
      array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
      array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F) mC)
    (failQ : ∀ s1 rO1 rN1 gY gL gH rM1 rL1 rH1 rP1 m1,
      s1.rs_n.toNat ≤ s.rs_cap.toNat → s1.rs_ptop.toNat ≤ s.rs_pcap.toNat →
      s1 = { s with rs_n := s1.rs_n, rs_ptop := s1.rs_ptop } →
      rO1.length = ruleOff.length → rN1.length = ruleN.length →
      gY.length = gsy.length → gL.length = gcl.length → gH.length = gch.length →
      rM1.length = rsM.length → rL1.length = rsL.length → rH1.length = rsH.length →
      rP1.length = rsPool.length →
      (arCtxMem cx s1 ⋆ array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
        arrayPad i32 s.gsy gY ⋆ array64 s.gcl gL ⋆ array64 s.gch gH ⋆
        array (t := i32) s.rule_off rO1 ⋆ array (t := i32) s.rule_n rN1 ⋆
        array (t := i32) s.partner partnerArr ⋆ rsMem s1 rM1 rL1 rH1 rP1 ⋆ F) m1 →
      Q (false, ⟨⟩) m1)
    (hNextO : ∀ jT m1,
      (∃ s1 rO1 rN1 gY gL gH rM1 rL1 rH1 rP1,
        GateEvalOutInv cx s g bindArr ruleOff ruleN partnerArr d6 d7 gsy gcl gch
          rsM rsL rsH rsPool F s1 rO1 rN1 gY gL gH rM1 rL1 rH1 rP1 m1) →
      J (jT, o + 1, ()) m1) :
    wp Γ Q X (gateAfterDcanonFlat cx s.dense kraw nout nin nl jO o n J) mC := by
  obtain ⟨hntt_sh, _, hntt64⟩ := gate_ntt_bounds hnl1 hnl6
  refine wp_loop_group (ts := [i32, i32]) (fun kt ⟨_jT, t, _⟩ mT =>
    t.toNat ≤ 2 ^ nl.toNat ∧ kt = 2 ^ nl.toNat - t.toNat ∧ mC = mT ∧
    ∀ t0 < t.toNat, ∀ ρ : Nat → Bool, GateRowOk g bindArr nin nout s ρ t0 →
      polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
        bv s.modW (cSig g ρ bindArr (2 * (s.g_outs.getD o.toNat 0#32).toNat)))
    ?_ (fun Jt hJt => by
      apply FC.Head.head_wp_jump rfl rfl
      exact hJt (2 ^ nl.toNat) (jO, 0#32, ()) mC
        ⟨Nat.zero_le _, Nat.sub_zero _, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
  · rintro Jt kt ⟨jT, t, ⟨⟩⟩ mT hrecT ⟨ht_le, rfl, rfl, hPrev⟩
    dsimp only at ht_le hPrev ⊢
    have hmC'_s : Unit → _ := fun _ => hmC'; clear hmC'
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmC' := hmC'_s (); clear hmC'_s
          have ht_lt : t.toNat < 2 ^ nl.toNat := by
            have hc' : t.toNat < (1#32 <<< (nl.toNat % 32)).toNat := by
              try dsimp only [lift2, Val] at *
              simpa [BitVec.ofNat_eq_ofNat] using (by assumption : t.toNat < _)
            rw [Nat.mod_eq_of_lt (by omega : nl.toNat < 32), ← BitVec.shiftLeft_eq',
              hntt_sh] at hc'
            exact hc'
          have ht64 : t.toNat < 64 := Nat.lt_of_lt_of_le ht_lt hntt64
          have hmRow : (arCtxMem cx sO ⋆ arrayPad i32 s.gsy gY1 ⋆
              array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
              (array64 (s.dense + 768#64) d6 ⋆ array64 (s.dense + 896#64) d7 ⋆
                array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
                array (t := i32) s.partner partnerArr ⋆ rsMem sO rM rL rH rP ⋆ F)) mC :=
            sep_cast hmC' (by ac_rfl)
          have hFailRow := failQ sO rO rN gY1 gL1 gH1 rM rL rH rP mC
            hsnO hsptO hsO_eq hrO_l hrN_l hgY1_l hgL1_l hgH1_l hrM_l hrL_l hrH_l hrP_l hmC'
          refine FC.Ext.wp_congr_expr
            (rfl : _ = gateRowFlat cx s.dense kraw nout nin nl jT o t n Jt) ?_
          refine ar_do_gate_row_wp hCadd (g := g) (bindArr := bindArr) hnout hnin ho_lt
            ht64 hn16 hmasks hnout1 hsO_eq (by omega) (by omega) (by omega)
            (fun ii hii => ⟨(hMono1 ii hii).1, (hMono1 ii hii).2.1⟩)
            houts hins hnn30 hmRow hFailRow fun hCurT j' => ?_
          have htp1 := bv32_add1_toNat (by omega : t.toNat + 1 < 2 ^ 32)
          refine hrecT (2 ^ nl.toNat - (t + 1).toNat) (j', t + 1, ()) mC
            (by omega) ⟨by c0_omega, rfl, rfl, fun t0 ht0 ρ hR0 => ?_⟩
          rw [htp1] at ht0
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht0) with rfl | ht0lt
          · exact hCurT ρ hR0
          · exact hPrev t0 ht0lt ρ hR0
      · ftactic =>
          have hmC' := hmC'_s (); clear hmC'_s
          have ht_eq : t.toNat = 2 ^ nl.toNat := by
            have hnot : ¬ t.toNat < (1#32 <<< (nl.toNat % 32)).toNat := by
              try dsimp only [lift2, Val] at *
              simpa [BitVec.ofNat_eq_ofNat] using (by assumption : ¬ t.toNat < _)
            rw [Nat.mod_eq_of_lt (by omega : nl.toNat < 32), ← BitVec.shiftLeft_eq',
              hntt_sh] at hnot
            omega
          have hpoly_ok : ∀ ρ : Nat → Bool,
              polyEval s.modW (cSig g ρ bindArr) gY1 gsyMOff gL1 gH1 n.toNat =
                bv s.modW (cSig g ρ bindArr
                  (2 * (s.g_outs.getD o.toNat 0#32).toNat)) :=
            fun ρ => by
              obtain ⟨t0, ht0, _, hrowT⟩ := hrow ρ
              exact hPrev t0 (by omega) ρ hrowT
          have hmC'_orig : Unit → _ := fun _ => hmC'
          have hmC'_a : (arCtxMem cx sO ⋆ (array64 (s.dense + 768#64) d6 ⋆
              array64 (s.dense + 896#64) d7 ⋆ arrayPad i32 s.gsy gY1 ⋆
              array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
              array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
              array (t := i32) s.partner partnerArr ⋆
              rsMem sO rM rL rH rP ⋆ F)) mC := sep_cast hmC' (by ac_rfl)
          generalize hRinst : (array64 (s.dense + 768#64) d6 ⋆
            array64 (s.dense + 896#64) d7 ⋆ arrayPad i32 s.gsy gY1 ⋆
            array64 s.gcl gL1 ⋆ array64 s.gch gH1 ⋆
            array (t := i32) s.rule_off rO ⋆ array (t := i32) s.rule_n rN ⋆
            array (t := i32) s.partner partnerArr ⋆
            rsMem sO rM rL rH rP ⋆ F) = Rinst at hmC'_a
          have ⟨_, hmC_g⟩ := arCtxMem_iff_gate.mp hmC'_a
          dsimp only [arCtxGateMem] at hmC_g
          clear hmC' hmC'_a hRinst
          sym => fsteps_nogrp; ftactic =>
            clear hmC_g
            refine gate_install_out_wp hInstall ho_lt houts ho_out_idx hn16 hnn30
              hrcap30 hrpcap32 hmasks hgsy hgcl hgch hVs hRep hsnO hsptO hsO_eq
              hrO_l hrN_l hgY1_l hgL1_l hgH1_l hrM_l hrL_l hrH_l hrP_l
              hTotO hSyO hSlO hRsSortedO hRepO hMono1 hMonoSorted1 hpoly_ok
              (hmC'_orig ()) failQ fun m1 hInv1 => ?_
            apply FC.Head.head_wp_add rfl rfl
            apply FC.Head.head_wp_jump rfl rfl
            exact hNextO jT m1 hInv1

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
  apply wp_gateEvalExpr_to_flat
  have hm_s : Unit → _ := fun _ => hm; clear hm
  sym => fsteps_nogrp; ftactic =>
    have hm := hm_s (); clear hm_s
    refine wp_loop_group (fun k ⟨_jO, o, _⟩ mO =>
      o.toNat ≤ nout.toNat ∧ k = nout.toNat - o.toNat ∧
      ∃ sO rO rN gY gL gH rM rL rH rP,
        GateEvalOutInv cx s g bindArr ruleOff ruleN partnerArr d6 d7 gsy gcl gch
          rsM rsL rsH rsPool F sO rO rN gY gL gH rM rL rH rP mO) ?_ ?_
    · rintro J k ⟨jO, o, ⟨⟩⟩ mO hrec ⟨ho_le, rfl, sO, rO, rN, gY, gL, gH, rM, rL, rH, rP, hsnO,
        hsptO, hsO_eq, hrO_l, hrN_l, hgY_l, hgL_l, hgH_l, hrM_l, hrL_l, hrH_l, hrP_l,
        hTotO, hSyO, hSlO, hRsSortedO, hRepO, hmO⟩
      dsimp only at ho_le hTotO hSyO hSlO hRsSortedO hRepO hmO ⊢
      have hsO_len : ArCtxLengthsOk sO := by ar_ctx_lengths
      have hgl_o : sO.g_outs.length = 2 := hsO_len.g_outs
      have hmO_s : Unit → _ := fun _ => hmO; clear hmO
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hmO := hmO_s (); clear hmO_s
            have ho_lt : o.toNat < nout.toNat := by c0_omega
            have ho_out_idx : o.toNat < sO.g_outs.length := by rw [hgl_o]; omega
            let pD := if o = 0#32 then s.dense + 768#64 else s.dense + 896#64
            let dD := if o = 0#32 then d6 else d7
            let dOther := if o = 0#32 then d7 else d6
            let pOther := if o = 0#32 then s.dense + 896#64 else s.dense + 768#64
            refine wp_join_group (ts := [i64]) (fun ⟨pSel, _⟩ mS => mS = mO ∧ pSel = pD) ?_ ?_
            · rintro _ ⟨pSel, ⟨⟩⟩ mS ⟨rfl, rfl⟩
              have hmD : (arCtxMem cx sO ⋆ array64 pD dD ⋆ arrayPad i32 sO.gsy gY ⋆
                  array64 sO.gcl gL ⋆ array64 sO.gch gH ⋆
                  (array64 pOther dOther ⋆ array (t := i32) s.rule_off rO ⋆
                    array (t := i32) s.rule_n rN ⋆ array (t := i32) s.partner partnerArr ⋆
                    rsMem sO rM rL rH rP ⋆ F)) mS := by
                rw [show sO.gsy = s.gsy by rw [hsO_eq], show sO.gcl = s.gcl by rw [hsO_eq],
                  show sO.gch = s.gch by rw [hsO_eq]]
                by_cases ho0 : o = 0#32
                · simp only [pD, dD, dOther, pOther, ite_eq_left ho0]
                  exact sep_cast hmO (by ac_rfl)
                · simp only [pD, dD, dOther, pOther, ite_eq_right ho0]
                  exact sep_cast hmO (by ac_rfl)
              apply gate_wp_call; dsimp only [vals, Arg.val]
              refine hDcanon _ _ _ _ ⟨sO, dD, gL, gH, gY,
                (array64 pOther dOther ⋆ array (t := i32) s.rule_off rO ⋆
                  array (t := i32) s.rule_n rN ⋆ array (t := i32) s.partner partnerArr ⋆
                  rsMem sO rM rL rH rP ⋆ F),
                by rw [show sO.modW = s.modW by rw [hsO_eq]; rfl,
                     show sO.mlo = s.mlo by rw [hsO_eq],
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
                · exact sep_cast hmC
                    (by simp only [pD, dD, dOther, pOther, ite_eq_left ho0]; ac_rfl)
                · exact sep_cast hmC
                    (by simp only [pD, dD, dOther, pOther, ite_eq_right ho0]; ac_rfl)
              clear hmD hmC hmO
              have hgY1_l : gY1.length = gsy.length := hgY1.trans hgY_l
              have hgL1_l : gL1.length = gcl.length := hgL1.trans hgL_l
              have hgH1_l : gH1.length = gch.length := hgH1.trans hgH_l
              refine FC.Ext.wp_congr_expr
                (rfl : _ = gateAfterDcanonFlat cx s.dense kraw nout nin nl jO o n J) ?_
              refine ar_do_gate_after_dcanon_wp hCadd hInstall hnout hnin hnl1 hnl6
                ho_lt ho_out_idx hn16 hnn30 hrcap30 hrpcap32 hmasks hnout1
                hgsy hgcl hgch houts hins hrow hVs hRep hsnO hsptO hsO_eq
                hrO_l hrN_l hgY1_l hgL1_l hgH1_l hrM_l hrL_l hrH_l hrP_l
                hTotO hSyO hSlO hRsSortedO hRepO hMono1 hMonoSorted1 hmC' failQ
                fun jT m1 hInv1 => ?_
              have hop1 := bv32_add1_toNat (by omega : o.toNat + 1 < 2 ^ 32)
              exact hrec (nout.toNat - (o + 1).toNat) (jT, o + 1, ()) m1
                (by omega) ⟨by c0_omega, rfl, hInv1⟩
            · intro _Js _hJs
              have hmO_s : Unit → _ := fun _ => hmO; clear hmO
              sym =>
                fsteps_nogrp
                · ftactic =>
                    clear hmO_s
                    refine ⟨rfl, ?_⟩
                    simp only [pD]
                    rw [ite_eq_left (by
                      try dsimp only [Val] at *
                      simpa [BitVec.ofNat_eq_ofNat] using ‹o = 0›)]
                    rfl
                · ftactic =>
                    clear hmO_s
                    refine ⟨rfl, ?_⟩
                    simp only [pD]
                    rw [ite_eq_right (by
                      try dsimp only [Val] at *
                      simpa [BitVec.ofNat_eq_ofNat] using ‹¬ o = 0›)]
                    rfl
        · ftactic =>
            have hmO := hmO_s (); clear hmO_s
            change wp Γ Q X (gatePartnerFlat cx s.dense kraw nout nin nl jO o) mO
            exact ar_do_gate_partner_wp hkraw hnout houts houts_ne hrow hRep
              hsnO hsptO hsO_eq hrO_l hrN_l hgY_l hgL_l hgH_l hrM_l hrL_l hrH_l hrP_l
              hTotO hSyO hSlO hRsSortedO hRepO hmO
              (fun ok s' rO' rN' pa' gY' gL' gH' rM' rL' rH' rP' m'
                  a b c d e f g h1 h2 h3 h4 h5 h6 hok hm' =>
                hQ ok s' rO' rN' pa' gY' gL' gH' rM' rL' rH' rP' m'
                  a b c d e f g h1 h2 h3 h4 h5 h6 hok hm')
    · intro J hJ; have hm_s : Unit → _ := fun _ => hm; clear hm; sym => fsteps; ftactic =>
        have hm := hm_s (); clear hm_s
        refine hJ nout.toNat (j0, 0#32, ()) m
          ⟨Nat.zero_le _, Nat.sub_zero _, s, ruleOff, ruleN, gsy, gcl, gch, rsM, rsL, rsH, rsPool,
           hrsn, hrspt, by cases s; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTot, id,
           fun r hr => ⟨(hRep (fun _ => false)).2.2.2.2.2.2.2.2.2.1 r hr, hRsOk r hr⟩,
           hRsSorted, fun ρ => (hRep ρ).2, hm⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
