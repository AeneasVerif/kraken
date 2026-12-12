/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnFarkas
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsBnPrim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic

/-!
# Mode 1 (`LcnfC0BigNum`) WP Proof for `lia_dvdcomb_bn` (`GrindCheckers.Cutsat.ProofsBnDvdComb`)

Complete FrameCalc WP soundness proof (`<= std3`, `set_option framecalc.check true`)
for `lia_dvdcomb_bn`, satisfying `liaStepBnAccSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem dc_sep_mul_in {A1 A2 B1 B2 T R : Mem 64 → Prop} {m : Mem 64}
    (h : ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ T ⋆ R) m) :
    (A2 ⋆ B2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_mul_out {A2 B2 T A1 B1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A2 ⋆ B2 ⋆ T ⋆ (A1 ⋆ B1 ⋆ R)) m) :
    ((A1 ⋆ A2) ⋆ (B1 ⋆ B2) ⋆ T ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_chk_m1 {FD T0 T1 D W Q Rf : Mem 64 → Prop} {m : Mem 64}
    (h : (FD ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ Rf) m) :
    (W ⋆ FD ⋆ T0 ⋆ (T1 ⋆ D ⋆ Q ⋆ Rf)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_chk_m2 {W FD T0 T1 D Q Rf : Mem 64 → Prop} {m : Mem 64}
    (h : (W ⋆ FD ⋆ T0 ⋆ (T1 ⋆ D ⋆ Q ⋆ Rf)) m) :
    (Q ⋆ D ⋆ T1 ⋆ (FD ⋆ T0 ⋆ W ⋆ Rf)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_chk_cmp {Q D T1 FD T0 W Rf : Mem 64 → Prop} {m : Mem 64}
    (h : (Q ⋆ D ⋆ T1 ⋆ (FD ⋆ T0 ⋆ W ⋆ Rf)) m) :
    (T0 ⋆ T1 ⋆ (FD ⋆ D ⋆ W ⋆ Q ⋆ Rf)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_chk_out {Q D T1 FD T0 W Rf : Mem 64 → Prop} {m : Mem 64}
    (h : (Q ⋆ D ⋆ T1 ⋆ (FD ⋆ T0 ⋆ W ⋆ Rf)) m) :
    (FD ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ Rf) m := sep_cast h (by ac_rfl)
private theorem dc_sep_cd_in {FD Fpre Fpost T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : ((FD ⋆ (Fpre ⋆ Fpost)) ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m) :
    (FD ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (Fpre ⋆ Fpost ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_cd_out {FD T0 T1 D W Q Fpre Fpost R : Mem 64 → Prop} {m : Mem 64}
    (h : (FD ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (Fpre ⋆ Fpost ⋆ R)) m) :
    ((FD ⋆ (Fpre ⋆ Fpost)) ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_hdr {C M HDR Fpre1 Fpre2 A T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ (HDR ⋆ (Fpre1 ⋆ Fpre2)) ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m) :
    (HDR ⋆ (Fpre1 ⋆ Fpre2 ⋆ D ⋆ (C ⋆ M ⋆ A ⋆ T0 ⋆ T1 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_cp {P1 P2 Fpre D1 D2 Rrest : Mem 64 → Prop} {m : Mem 64}
    (h : ((P1 ⋆ P2) ⋆ (Fpre ⋆ (D1 ⋆ D2) ⋆ Rrest)) m) :
    (P2 ⋆ D2 ⋆ (P1 ⋆ D1 ⋆ Fpre ⋆ Rrest)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_cp_out {P2 D2 P1 D1 Fpre C M A T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (P2 ⋆ D2 ⋆ (P1 ⋆ D1 ⋆ Fpre ⋆ (C ⋆ M ⋆ A ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (C ⋆ M ⋆ ((P1 ⋆ P2) ⋆ Fpre) ⋆ A ⋆ T0 ⋆ T1 ⋆ (D1 ⋆ D2) ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_loop {C M F A T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ (D ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_step {C M F A T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ (D ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_mod_in {C M F A T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ (D ⋆ R)) m) :
    (F ⋆ A ⋆ (C ⋆ M ⋆ D ⋆ T0 ⋆ T1 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_mod_c {A1 F1 Arest C M D T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ F1 ⋆ (Arest ⋆ (C ⋆ M ⋆ D ⋆ T0 ⋆ T1 ⋆ R))) m) :
    (A1 ⋆ D ⋆ F1 ⋆ T0 ⋆ T1 ⋆ (Arest ⋆ C ⋆ M ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_mod_back {A1 D F1 T0 T1 Arest C M R : Mem 64 → Prop} {m : Mem 64}
    (h : (A1 ⋆ D ⋆ F1 ⋆ T0 ⋆ T1 ⋆ (Arest ⋆ C ⋆ M ⋆ R)) m) :
    (A1 ⋆ F1 ⋆ (Arest ⋆ (C ⋆ M ⋆ D ⋆ T0 ⋆ T1 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_mod_out {F A C M D T0 T1 R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (C ⋆ M ⋆ D ⋆ T0 ⋆ T1 ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_fin_in {C M F A T0 T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ (D ⋆ R)) m) :
    (F ⋆ A ⋆ T0 ⋆ (C ⋆ M ⋆ T1 ⋆ D ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_ft_fin_out {F A T0 C M T1 D R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ T0 ⋆ (C ⋆ M ⋆ T1 ⋆ D ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_js_rd {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m) :
    (C ⋆ M ⋆ Q ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_js_re {C M Q F A T0 T1 D W R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ Q ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_js_ma_in {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m) :
    (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ (C ⋆ M ⋆ D ⋆ Q ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_js_ma_out {F A W T0 T1 C M D Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ W ⋆ T0 ⋆ T1 ⋆ (C ⋆ M ⋆ D ⋆ Q ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_js_cd_in {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m) :
    (F ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (C ⋆ M ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_js_cd_out {F T0 T1 D W Q C M A R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (C ⋆ M ⋆ A ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_lf_oj_in {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (D ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_lf_oj_out {C M F A T0 T1 W Q D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (D ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_lf_ft_in {C M F A T0 T1 W Q D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (D ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ (W ⋆ Q ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_lf_ft_out {C M F A T0 T1 D W Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ (W ⋆ Q ⋆ R)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ R) m := sep_cast h (by ac_rfl)
private theorem dc_sep_wp_sp {C M F A T R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T ⋆ R) m) : (T ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m :=
  sep_cast h (by ac_rfl)
private theorem dc_sep_wp_rj {C M F A T0 T1 D W Q T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (T5 ⋆ R)) m) :
    (T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_wp_rj_out {T C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ A ⋆ T ⋆ R) m :=
  sep_cast h (by ac_rfl)
private theorem dc_sep_wp_rd {T0 T1 D W Q T5 C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ T5 ⋆ (C ⋆ M ⋆ F ⋆ A ⋆ R)) m) :
    (C ⋆ M ⋆ D ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (T5 ⋆ R))) m := sep_cast h (by ac_rfl)
private theorem dc_sep_wp_rd_out {C M D F A T0 T1 W Q T5 R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ D ⋆ (F ⋆ A ⋆ T0 ⋆ T1 ⋆ W ⋆ Q ⋆ (T5 ⋆ R))) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ (T5 ⋆ R)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_wp_f2 {C M F A T0 T1 D W Q T5 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ (W ⋆ (Q ⋆ T5))))))))) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ T5) m := sep_cast h (by ac_rfl)
private theorem dc_sep_wp_zero {C M F A T0 T1 D W Q T5 : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (M ⋆ (F ⋆ (A ⋆ (T0 ⋆ (T1 ⋆ (D ⋆ (W ⋆ (Q ⋆ T5))))))))) m) :
    (A ⋆ (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ T5)) m := sep_cast h (by ac_rfl)
private theorem dc_sep_wp_lf {A C M F T0 T1 D W Q T5 : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (C ⋆ M ⋆ F ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ T5)) m) :
    (C ⋆ M ⋆ F ⋆ A ⋆ T0 ⋆ T1 ⋆ D ⋆ W ⋆ Q ⋆ T5) m := sep_cast h (by ac_rfl)

/-! ## 4. `lia_dvdcomb_bn` Helpers & Main Theorem -/

private theorem bn_mul_sbn_pair_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    {pA pB out : BitVec 64} {aXs bXs tXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {maxLimbs cap : Nat} {na nb : BitVec 64} {k : BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hmlLe : maxLimbs ≤ 64) (hcapEq : cap = 2 * maxLimbs + 2)
    (haWf : sbnSlotWf aXs 0 maxLimbs) (hbWf : sbnSlotWf bXs 0 maxLimbs)
    (htLen : tXs.length = cap + 2) (hna : na = aXs.getD 1 0#64) (hnb : nb = bXs.getD 1 0#64)
    (hm : (array64 pA aXs ⋆ array64 pB bXs ⋆ array64 out tXs ⋆ R) m)
    (hCont : ∀ (tXs' : List (BitVec 64)) (m' : Mem 64),
      tXs'.length = cap + 2 →
      limbLenNat (limbsVal ((aXs.drop 2).take (aXs.getD 1 0#64).toNat) *
        limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat)) ≤ cap + 2 →
      limbsVal (tXs'.take (limbLenNat (limbsVal ((aXs.drop 2).take (aXs.getD 1 0#64).toNat) *
        limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat)))) =
        limbsVal ((aXs.drop 2).take (aXs.getD 1 0#64).toNat) *
          limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat) →
      (array64 pA aXs ⋆ array64 pB bXs ⋆ array64 out tXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat (limbsVal ((aXs.drop 2).take
        (aXs.getD 1 0#64).toNat) *
        limbsVal ((bXs.drop 2).take (bXs.getD 1 0#64).toNat))), ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
      (Arg.var (pA + 2#64 * 8#64), Arg.var na, Arg.var (pB + 2#64 * 8#64), Arg.var nb,
       Arg.var out, ()) k) m := by
  have h16 : (2#64 : BitVec 64) * 8#64 = 16#64 := rfl
  have haL := haWf.1; have haLe := haWf.2.2.1; have hbL := hbWf.1; have hbLe := hbWf.2.2.1
  simp only [Nat.zero_add] at haL haLe hbL hbLe
  have hmSplit : (array64 (pA + 2#64 * 8#64) (aXs.drop 2) ⋆
      array64 (pB + 2#64 * 8#64) (bXs.drop 2) ⋆ array64 out tXs ⋆
      (array64 pA (aXs.take 2) ⋆ array64 pB (bXs.take 2) ⋆ R)) m := by
    rw [sbnSlot_split2 pA aXs (by omega), sbnSlot_split2 pB bXs (by omega)] at hm
    rw [h16]; exact dc_sep_mul_in hm
  clear hm; apply wp_call_of_spec; apply hMul
  dsimp only [vals, Tup.map]; repeat rw [arg_val_var]
  dsimp only [bnMulSpec]; rw [hna, hnb]
  refine ⟨aXs.drop 2, bXs.drop 2, tXs, _, by simp only [List.length_drop]; omega,
    by simp only [List.length_drop]; omega, by omega, by omega, hmSplit, ?_⟩
  intro tXs' m' ht' hlnLe hprod hm'
  have hmRe : (array64 pA aXs ⋆ array64 pB bXs ⋆ array64 out tXs' ⋆ R) m' := by
    rw [h16] at hm'; rw [sbnSlot_split2 pA aXs (by omega), sbnSlot_split2 pB bXs (by omega)]
    exact dc_sep_mul_out hm'
  exact hCont tXs' m' (by omega) (by omega) hprod hmRe

private theorem lia_dvdcomb_bn_check_dvd_inner {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    {pFd tmp0 tmp1 dSlot wSlot qSlot : BitVec 64}
    {fdSl t0 t1 dXs wXs qXs : List (BitVec 64)} {Rf : Mem 64 → Prop} {m : Mem 64}
    (cfg : BnStepCfg) {dnBv : BitVec 64} {Jchk : Cont []}
    (hfdSlLen : fdSl.length = cfg.ss) (ht0Len : t0.length = cfg.cap + 2)
    (ht1Len : t1.length = cfg.cap + 2) (hdLen : dXs.length = cfg.cap + 2)
    (hwLen : wXs.length = cfg.cap + 2) (hqLen : qXs.length = cfg.cap + 2)
    (hfdSlWf : sbnSlotWf fdSl 0 cfg.maxLimbs)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hdnEq : dnBv = dXs.getD 1 0#64)
    (hwWf : sbnSlotWf wXs 0 cfg.maxLimbs) (hqWf : sbnSlotWf qXs 0 cfg.maxLimbs)
    (hm : (array64 pFd fdSl ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf) m)
    (hFail : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 pFd fdSl ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf) m' → Q (0#64, ()) m')
    (hNext : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 pFd fdSl ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf) m' →
      decodeSbnAt dXs 0 ∣ decodeSbnAt wXs 0 * decodeSbnAt fdSl 0 → Jchk () m') :
    wp Γ Q X (dvdCheckInnerE pFd tmp0 tmp1 dSlot wSlot qSlot dnBv Jchk) m := by
  have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hssEq := cfg.ssEq
  have hcapEq := cfg.capEq
  have hw1 : wXs[8 / 8]'(by omega) = wXs.getD 1 0#64 := by
    simp [List.getD_eq_getElem?_getD, show 1 < wXs.length by omega]
  have hfd1 : fdSl[8 / 8]'(by omega) = fdSl.getD 1 0#64 := by
    simp [List.getD_eq_getElem?_getD, show 1 < fdSl.length by omega]
  have hq1 : qXs[8 / 8]'(by omega) = qXs.getD 1 0#64 := by
    simp [List.getD_eq_getElem?_getD, show 1 < qXs.length by omega]
  unfold dvdCheckInnerE; dsimp only [eOp, eCmp, ePtrAdd, eLoad, eRet0]
  sym =>
    fsteps_nogrp
    · tactic => exact hFail t0 t1 m ht0Len ht1Len hm
    · tactic => exact hFail t0 t1 m ht0Len ht1Len hm
    · tactic => exact hFail t0 t1 m ht0Len ht1Len hm
    · tactic =>
        have hfd0Eq : fdSl.getD 0 0#64 = 0#64 := by
          have h0 : fdSl[0]'(by omega) = 0 := by assumption
          simp [List.getD_eq_getElem?_getD, show 0 < fdSl.length by omega, h0]
        refine bn_mul_sbn_pair_call hMul (R := array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆
            array64 qSlot qXs ⋆ Rf) hmlLe hcapEq hwWf hfdSlWf ht0Len hw1 hfd1 (dc_sep_chk_m1 hm) ?_
        intro t0' m1 ht0' hlnLe hprod0 hm1
        sym =>
          fsteps_nogrp
          · tactic =>
              refine bn_mul_sbn_pair_call hMul (m := m1) (R := array64 pFd fdSl ⋆ array64 tmp0 t0' ⋆
                  array64 wSlot wXs ⋆ Rf) hmlLe hcapEq hqWf hdWf ht1Len hq1 hdnEq
                (dc_sep_chk_m2 hm1) ?_
              intro t1' m2 ht1' hrnLe hprod1 hm2
              let prod0 := limbsVal ((wXs.drop 2).take (wXs.getD 1 0#64).toNat) *
                limbsVal ((fdSl.drop 2).take (fdSl.getD 1 0#64).toNat)
              let prod1 := limbsVal ((qXs.drop 2).take (qXs.getD 1 0#64).toNat) *
                limbsVal ((dXs.drop 2).take (dXs.getD 1 0#64).toNat)
              have hlnNat : (BitVec.ofNat 64 (limbLenNat prod0)).toNat = limbLenNat prod0 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [prod0]; omega)]
              have hrnNat : (BitVec.ofNat 64 (limbLenNat prod1)).toNat = limbLenNat prod1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [prod1]; omega)]
              apply wp_call_of_spec; apply hCmp
              dsimp only [vals, Tup.map]; repeat rw [arg_val_var]
              dsimp only [bnCmpSpec]
              refine ⟨t0', t1', array64 pFd fdSl ⋆ array64 dSlot dXs ⋆
                array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf,
                by rw [hlnNat, ht0']; exact hlnLe, by rw [hrnNat, ht1']; exact hrnLe,
                dc_sep_chk_cmp hm2, ?_⟩
              sym =>
                fsteps_nogrp
                · tactic => exact hFail t0' t1' m2 ht0' ht1' (dc_sep_chk_out hm2)
                · tactic =>
                    have hcmp0 :
                        cmpResult64 (limbsVal (t0'.take (BitVec.ofNat 64 (limbLenNat prod0)).toNat))
                          (limbsVal (t1'.take (BitVec.ofNat 64 (limbLenNat prod1)).toNat)) =
                          0#64 := by assumption
                    have heqProd : prod0 = prod1 := by
                      have h1 := cmpResult64_eq0 _ _ hcmp0
                      rw [hlnNat, hrnNat, hprod0, hprod1] at h1; exact h1
                    exact hNext t0' t1' m2 ht0' ht1' (dc_sep_chk_out hm2)
                      (dvd_of_mul_mag_eq wXs qXs dXs fdSl hd0 hfd0Eq heqProd)

private theorem lia_dvdcomb_bn_check_dvd {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    {facts tmp0 tmp1 dSlot wSlot qSlot : BitVec 64}
    {fs t0 t1 dXs wXs qXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (cfg : BnStepCfg) {fid : Nat} {fbaseBv dnBv : BitVec 64} {Jchk : Cont []}
    (hfbaseEq : fbaseBv.toNat = fid * cfg.fstr)
    (hfbaseBnd : fid * cfg.fstr + cfg.fstr ≤ fs.length)
    (_hfbaseLt : fid * cfg.fstr + cfg.fstr < 2 ^ 32)
    (ht0Len : t0.length = cfg.cap + 2) (ht1Len : t1.length = cfg.cap + 2)
    (hdLen : dXs.length = cfg.cap + 2) (hwLen : wXs.length = cfg.cap + 2)
    (hqLen : qXs.length = cfg.cap + 2)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hdnEq : dnBv = dXs.getD 1 0#64)
    (hwWf : sbnSlotWf wXs 0 cfg.maxLimbs) (hqWf : sbnSlotWf qXs 0 cfg.maxLimbs)
    (hfWf : bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr fid)
    (hm : (array64 facts fs ⋆ array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆
      array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m)
    (hFail : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 facts fs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m' → Q (0#64, ()) m')
    (hNext : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 facts fs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆
        array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m' →
      decodeSbnAt dXs 0 ∣ decodeSbnAt wXs 0 * decodeSbnAt fs (fid * cfg.fstr + 1) → Jchk () m') :
    wp Γ Q X (dvdCheckE facts tmp0 tmp1 dSlot wSlot qSlot fbaseBv dnBv Jchk) m := by
  have hssEq := cfg.ssEq; have hfstrEq := cfg.fstrEq
  have h1ss : 1 + cfg.ss ≤ cfg.fstr := by
    have : 1 * cfg.ss ≤ (cfg.nVars + 2) * cfg.ss := Nat.mul_le_mul_right cfg.ss (by omega); omega
  let fdOff := fid * cfg.fstr + 1
  have hfdBnd : fdOff + cfg.ss ≤ fs.length := by omega
  let fdSl := (fs.drop fdOff).take cfg.ss
  have hfdSlLen : fdSl.length = cfg.ss := by simp [fdSl]; omega
  have hfdSlWf : sbnSlotWf fdSl 0 cfg.maxLimbs :=
    sbnSlotWf_slice_of fs fdOff cfg.maxLimbs cfg.ss hssEq hfdBnd
      (by simpa [fdOff] using hfWf 0 (by omega))
  have hfdAddr : facts + fbaseBv * 8#64 + 1#64 * 8#64 = facts + BitVec.ofNat 64 (8 * fdOff) := by
    rw [BitVec.add_assoc]
    have hb : fbaseBv = BitVec.ofNat 64 (fid * cfg.fstr) :=
      BitVec.eq_of_toNat_eq (by
        rw [hfbaseEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hfbaseEq ▸ fbaseBv.isLt)])
    have h1 : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
    have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
    rw [hb, h1, h8]; simp only [← BitVec.ofNat_add, ← BitVec.ofNat_mul]; congr 2; omega
  have hsliceFd := array64_slice_out facts fs fdOff cfg.ss hfdBnd
  let Rf : Mem 64 → Prop := array64 facts (fs.take fdOff) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (fdOff + cfg.ss))) (fs.drop (fdOff + cfg.ss)) ⋆ R
  have hmSplit : (array64 (facts + fbaseBv * 8#64 + 1#64 * 8#64) fdSl ⋆
      array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs ⋆
      array64 qSlot qXs ⋆ Rf) m := by
    dsimp only [Rf]; rw [hfdAddr]; rw [hsliceFd] at hm; exact dc_sep_cd_in hm
  have hRejoin : ∀ (t0' t1' : List (BitVec 64)) (m' : Mem 64),
      (array64 (facts + fbaseBv * 8#64 + 1#64 * 8#64) fdSl ⋆ array64 tmp0 t0' ⋆
        array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ Rf) m' →
      (array64 facts fs ⋆ array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆
        array64 wSlot wXs ⋆ array64 qSlot qXs ⋆ R) m' := fun t0' t1' m' hm' => by
    dsimp only [Rf] at hm'; rw [hfdAddr] at hm'; rw [hsliceFd]; exact dc_sep_cd_out hm'
  clear hm; dsimp only [dvdCheckE, ePtrAdd, eOp]
  sym =>
    fsteps_nogrp
    · tactic =>
        refine lia_dvdcomb_bn_check_dvd_inner hCmp hMul cfg hfdSlLen ht0Len ht1Len hdLen hwLen
          hqLen hfdSlWf hdWf hd0 hdnEq hwWf hqWf hmSplit
          (fun t0' t1' m' ht0' ht1' hm' => hFail t0' t1' m' ht0' ht1' (hRejoin t0' t1' m' hm'))
          (fun t0' t1' m' ht0' ht1' hm' hdvdSl => by
            rw [decodeSbnAt_slice fs fdOff cfg.maxLimbs cfg.ss hssEq hfdBnd
              (by simpa [fdOff] using (hfWf 0 (by omega)).2.2.1)] at hdvdSl
            exact hNext t0' t1' m' ht0' ht1' (hRejoin t0' t1' m' hm') hdvdSl)

private theorem lia_dvdcomb_bn_finish_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec)
    {cert mPtr facts acc tmp0 tmp1 dSlot : BitVec 64}
    {cs msJ fs asJ t0J t1J dXs : List (BitVec 64)} {R : Mem 64 → Prop} {mJ : Mem 64}
    (cfg : BnStepCfg) {dnBv rflag : BitVec 64}
    (hmsJLen : msJ.length = 16) (hfsLen : fs.length = cfg.maxFacts * cfg.fstr)
    (hasJLen : asJ.length = (cfg.nVars + 1) * cfg.astr) (ht0JLen : t0J.length = cfg.cap + 2)
    (ht1JLen : t1J.length = cfg.cap + 2) (hdLen : dXs.length = cfg.cap + 2)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hd1Ne : dXs.getD 1 0#64 ≠ 0#64) (hdnEq : dnBv = dXs.getD 1 0#64)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hAccWfJ : ∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap)
    (hInv : ∀ ctx,
      (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      decodeSbnAt dXs 0 ∣ accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr)
    (hmJ : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ R) mJ)
    (hFail : ∀ (fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' t0' t1' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length →
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ R) m' →
      ms' = msJ.set 1 (cfg.nfBv + 1#64) →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i) →
      (∀ i, i < cfg.nFacts + 1 → bnFactSlotsWf fs' cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      (∀ ctx,
        (∀ i, i < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i).holds ctx) →
        (decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr cfg.nFacts).holds ctx) → Q (1#64, ()) m') :
    wp Γ Q X
      (eOp (.mul i64) (Arg.var cfg.nfBv) (Arg.var cfg.fstrBv) fun dst =>
      eStore facts (Arg.var dst) (Arg.imm 2)
      (ePtrAdd facts (Arg.var dst) fun pd => ePtrAdd pd (Arg.imm 1) fun odiv =>
      eStore odiv (Arg.imm 0) (Arg.imm 0)
      (eStore odiv (Arg.imm 1) (Arg.var dnBv)
      (ePtrAdd odiv (Arg.imm 2) fun od2 => ePtrAdd dSlot (Arg.imm 2) fun ds2 =>
      Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
        (Arg.var od2, Arg.var ds2, Arg.var dnBv, ()) fun _ =>
      Expr.group (sig := [[i64]])
        (fun Js => Blocks.cons (fun ps =>
          eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
          Expr.jnz (Arg.var c)
            (factSlotAddrE facts dst ps.fst cfg.ssBv fun pOslot =>
              Expr.group (sig := [[i64]])
                (fun _ => Blocks.cons (fun pOk =>
                  eCmp .eq (Arg.var pOk.fst) (Arg.imm 0) fun ok0 =>
                  Expr.jnz (Arg.var ok0) eRet0
                    (eOp (.add i64) (Arg.var ps.fst) (Arg.imm 1) fun s1 =>
                      Expr.jump Js.fst (Arg.var s1, ()))) Blocks.nil)
                fun Jok =>
                  eCmp .ne (Arg.var rflag) (Arg.imm 0) fun rf =>
                  Expr.jnz (Arg.var rf)
                    (accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                      Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                        "sbn_finish_mod"
                        (Arg.var pAcc, Arg.var dSlot, Arg.var pOslot, Arg.var tmp0, Arg.var tmp1,
                         Arg.var cfg.capBv, ()) fun r => Expr.jump Jok.fst (Arg.var r.fst, ()))
                    (accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                      Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_finish"
                        (Arg.var pAcc, Arg.var pOslot, Arg.var tmp0, Arg.var cfg.capBv,
                         Arg.var cfg.mlBv, ()) fun r => Expr.jump Jok.fst (Arg.var r.fst, ())))
            (metaWriteNf1Ret1E mPtr cfg.nfBv)) Blocks.nil)
        fun Js => Expr.jump Js.fst (Arg.imm 0, ()))))) mJ := by
  have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hssEq := cfg.ssEq
  have hfstrEq := cfg.fstrEq; have hcapEq := cfg.capEq; have hastrEq := cfg.astrEq
  have hcapBv := cfg.capBvEq
  have ⟨hdstBnd, hdstLt, h1ss, hdstEq, _, _, _, hdstAddr⟩ := bn_dst_facts cfg facts fs hfsLen
  have hhdrBnd : cfg.nFacts * cfg.fstr + (1 + cfg.ss) ≤ fs.length := by omega
  have hsliceHdr := array64_slice_out facts fs (cfg.nFacts * cfg.fstr) (1 + cfg.ss) hhdrBnd
  generalize hhdrSlEq : (fs.drop (cfg.nFacts * cfg.fstr)).take (1 + cfg.ss) = hdrSl
  have hhdrLen : hdrSl.length = 1 + cfg.ss := by rw [← hhdrSlEq]; simp; omega
  let Fpre : Mem 64 → Prop := array64 facts (fs.take (cfg.nFacts * cfg.fstr)) ⋆
    array64 (facts + BitVec.ofNat 64 (8 * (cfg.nFacts * cfg.fstr + (1 + cfg.ss))))
      (fs.drop (cfg.nFacts * cfg.fstr + (1 + cfg.ss)))
  let Rrest : Mem 64 → Prop := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 acc asJ ⋆
    array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ R
  let Rhdr : Mem 64 → Prop := Fpre ⋆ array64 dSlot dXs ⋆ Rrest
  have hmHdr : (array64 (facts + (cfg.nfBv * cfg.fstrBv) * 8#64) hdrSl ⋆ Rhdr) mJ := by
    rw [hdstAddr, ← hhdrSlEq]; rw [hsliceHdr] at hmJ; dsimp only [Rhdr, Fpre, Rrest]
    exact dc_sep_ft_hdr hmJ
  have ⟨_, _, hdTrim, hdDecEq, hdPos⟩ :=
    sbnSlotWf_pos_of_neg0_lenPos dXs cfg.maxLimbs hdWf hd0 hd1Ne
  have hdnLe : dnBv.toNat ≤ cfg.maxLimbs := by rw [hdnEq]; exact hdWf.2.2.1
  clear hmJ; dsimp only [eOp, ePtrAdd, eStore]
  sym =>
    fsteps_nogrp
    · tactic =>
        rename_i m1 pk1 pk1Eq hpk1 hm1 m2 pk2 pk2Eq hpk2 hm2 m3 pk3 pk3Eq hpk3 hm3
        let pDst := facts + (cfg.nfBv * cfg.fstrBv) * 8#64
        have hpk3Eq : pk3 = 2#64 :: 0#64 :: dnBv :: hdrSl.drop 3 := by
          rw [pk3Eq, pk2Eq, pk1Eq]; exact list_set012_eq hdrSl 2#64 0#64 dnBv (by omega)
        have hsplit3 : ∀ bs : List (BitVec 64), array64 pDst (2#64 :: 0#64 :: dnBv :: bs) =
            (array64 pDst [2#64, 0#64, dnBv] ⋆ array64 (pDst + 24#64) bs) := fun bs => by
          simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
            show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] using
            array64_append pDst [2#64, 0#64, dnBv] bs
        have h24 : pDst + 1#64 * 8#64 + 2#64 * 8#64 = pDst + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        have h16 : (2#64 : BitVec 64) * 8#64 = 16#64 := rfl
        have hmCopy : (array64 (pDst + 1#64 * 8#64 + 2#64 * 8#64) (hdrSl.drop 3) ⋆
            array64 (dSlot + 2#64 * 8#64) (dXs.drop 2) ⋆
            (array64 pDst [2#64, 0#64, dnBv] ⋆ array64 dSlot (dXs.take 2) ⋆
              Fpre ⋆ Rrest)) m3 := by
          rw [hpk3Eq, hsplit3] at hm3; dsimp only [Rhdr] at hm3
          rw [sbnSlot_split2 dSlot dXs (by omega)] at hm3; rw [h24, h16]
          exact dc_sep_ft_cp hm3
        clear hm1 hm2 hm3; apply wp_call_of_spec; apply hCopy
        dsimp only [vals, Tup.map]; repeat rw [arg_val_var]
        dsimp only [bnCopySpec]
        refine ⟨hdrSl.drop 3, dXs.drop 2, _, by simp [hhdrLen]; omega, by simp [hdLen]; omega,
          hmCopy, ?_⟩
        intro m4 hm4
        let body' := (dXs.drop 2).take dnBv.toNat ++ (hdrSl.drop 3).drop dnBv.toNat
        let odiv' := 0#64 :: dnBv :: body'
        let fs4 := fs.take (cfg.nFacts * cfg.fstr) ++ (2#64 :: odiv') ++
          fs.drop (cfg.nFacts * cfg.fstr + (1 + cfg.ss))
        have hbody'Len : body'.length = cfg.maxLimbs := by
          simp [body', hhdrLen, List.length_take_of_le (show dnBv.toNat ≤ (dXs.drop 2).length
            by simp [hdLen]; omega)]; omega
        have hodiv'Len : odiv'.length = cfg.ss := by simp [odiv', hbody'Len]; omega
        have hm4Re : (array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 facts fs4 ⋆ array64 acc asJ ⋆
            array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ R) m4 := by
          have h24' : facts + cfg.nfBv * cfg.fstrBv * (8 : BitVec 64) +
              (1 : BitVec 64) * (8 : BitVec 64) + (2 : BitVec 64) * (8 : BitVec 64) =
              pDst + 24#64 := by dsimp only [pDst]; rw [BitVec.add_assoc]; rfl
          have h16' : (2 : BitVec 64) * (8 : BitVec 64) = 16#64 := rfl
          rw [h24', h16'] at hm4
          rw [← array64_slice_in facts fs (2#64 :: odiv') (cfg.nFacts * cfg.fstr) (1 + cfg.ss)
            hhdrBnd (by simp [hodiv'Len]; omega), ← hdstAddr, hsplit3 body',
            sbnSlot_split2 dSlot dXs (by omega)]
          dsimp only [Fpre, Rrest, pDst] at hm4 ⊢; exact dc_sep_ft_cp_out hm4
        have hdnBvEq : dnBv = BitVec.ofNat 64 dnBv.toNat := (bv64_ofNat_toNat dnBv).symm
        have ⟨hodivWf0, hodivDec0⟩ := sbnSlotWf_of_trimmed_copy 0#64 (dXs.drop 2) (hdrSl.drop 3)
          cfg.maxLimbs dnBv.toNat hmlLe hdnLe (by simp [hdLen]; omega) (by simp [hhdrLen]; omega)
          (Or.inl rfl) (fun _ => rfl) (by rw [hdnEq]; exact hdTrim)
        have hodivWf : sbnSlotWf odiv' 0 cfg.maxLimbs := by
          dsimp only [odiv', body']; rwa [← hdnBvEq] at hodivWf0
        have hodivDec : decodeSbnAt odiv' 0 = decodeSbnAt dXs 0 := by
          have h1 : decodeSbnAt odiv' 0 = Int.ofNat (limbsVal ((dXs.drop 2).take dnBv.toNat)) := by
            dsimp only [odiv', body']; rw [← hdnBvEq] at hodivDec0; simpa using hodivDec0
          rw [h1, hdnEq, ← hdDecEq]
        have ⟨hfs4Len, hfs4Kind, hfs4Slot0, hfs4Div⟩ := sbnSlotWf_splice_cons fs odiv' 2#64
          (cfg.nFacts * cfg.fstr) cfg.maxLimbs cfg.ss hssEq hhdrBnd hodiv'Len hodivWf
        rw [hodivDec] at hfs4Div
        have hfs4Pres := bnFact_splice_preserves_lt fs (2#64 :: odiv') cfg.nVars cfg.maxLimbs
          cfg.ss cfg.fstr cfg.nFacts (cfg.nFacts * cfg.fstr) (1 + cfg.ss) hssEq hfstrEq hhdrBnd
          (by simp [hodiv'Len]; omega) (le_refl _) hfWfAll
        let valFn : Nat → Int := fun u =>
          if rflag ≠ 0#64 then (accBnVal asJ (u * cfg.astr) cfg.cap).emod (decodeSbnAt dXs 0)
          else accBnVal asJ (u * cfg.astr) cfg.cap
        refine bn_finish_s_loop (fs0 := fs) (m4 := m4) cfg (kW := 2#64) valFn
          (R := array64 dSlot dXs ⋆ R)
          hmsJLen (by omega) hfsLen ht0JLen ht1JLen hfs4Pres hfs4Kind hfs4Slot0
          (dc_sep_ft_loop hm4Re)
          ?_ ?_
        · intro Js s fsF t0F t1F mF hsLt hfsFLen ht0FLen ht1FLen hfoBnd hmF hStepNext
          have hoAddr := bn_fact_slot_ptr_eq facts (cfg.nfBv * cfg.fstrBv) s cfg.ssBv cfg.nVars
            cfg.ss (cfg.nFacts * cfg.fstr) cfg.nvLe cfg.ssLe cfg.ssBvEq hdstEq hsLt
          refine wp_join_tup _ _ (fun ⟨ok, ()⟩ mOk =>
            ∃ oSl' t01 t11 : List (BitVec 64), (ok = 0#64 ∨ ok = 1#64) ∧
              oSl'.length = cfg.ss ∧ t01.length = cfg.cap + 2 ∧ t11.length = cfg.cap + 2 ∧
              let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
              (array64 cert cs ⋆ array64 mPtr msJ ⋆
                array64 facts (fsF.take oOff ++ oSl' ++ fsF.drop (oOff + cfg.ss)) ⋆
                array64 acc asJ ⋆ array64 tmp0 t01 ⋆ array64 tmp1 t11 ⋆
                array64 dSlot dXs ⋆ R) mOk ∧
              (ok = 1#64 → sbnSlotWf oSl' 0 cfg.maxLimbs ∧ decodeSbnAt oSl' 0 = valFn s.toNat))
            ?_ ?_
          · rintro ⟨ok, ⟨⟩⟩ mOk ⟨oSl', t01, t11, hok01, ho'L, ht01, ht11, hmOk, hOkPost⟩
            let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
            refine wp_eq0_jnz hok01 (fun _ => hFail _ t01 t11 mOk
              (by rw [list_splice_length fsF oSl' oOff cfg.ss hfoBnd ho'L, hfsFLen]) ht01 ht11 hmOk)
              fun hok1 => ?_
            have ⟨hwf', hval'⟩ := hOkPost hok1
            change Js (s + 1#64, ()) mOk
            exact hStepNext oSl' t01 t11 mOk ho'L ht01 ht11 (dc_sep_ft_loop hmOk) hwf' hval'
          · intro Jok hJok
            dsimp only [eCmp]
            sym =>
              fsteps_nogrp
              · tactic =>
                  have hrfNe : rflag ≠ 0#64 := by assumption
                  have hsaBnd : s.toNat * cfg.astr + cfg.astr ≤ asJ.length := by
                    rw [hasJLen, ← Nat.succ_mul]; exact Nat.mul_le_mul_right cfg.astr (by omega)
                  have haccAddr := bn_acc_ptr_eq acc s cfg.astrBv cfg.nVars cfg.astr cfg.nvLe
                    cfg.astrLe cfg.astrBvEq hsLt
                  let accOff := s.toNat * cfg.astr
                  let oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss
                  let accSl := (asJ.drop accOff).take cfg.astr
                  let oSl := (fsF.drop oOff).take cfg.ss
                  have haccSlLen : accSl.length = cfg.astr := by simp [accSl]; omega
                  have hoSlLen : oSl.length = cfg.ss := by simp [oSl]; omega
                  dsimp only [accSlotAddrE, eOp, ePtrAdd]
                  sym =>
                    fsteps
                    · tactic =>
                        apply wp_call_of_spec; apply hFinMod
                        dsimp only [vals, Tup.map]; repeat rw [arg_val_var]
                        dsimp only [sbnFinishModSpec]
                        have hmSplit := bn_slice_acc_fact (m := mF) (R := array64 cert cs ⋆
                          array64 mPtr msJ ⋆ array64 dSlot dXs ⋆ array64 tmp0 t0F ⋆
                          array64 tmp1 t1F ⋆ R) hsaBnd hfoBnd haccAddr hoAddr (dc_sep_ft_mod_in hmF)
                        clear hmF
                        have hAccSlWf : accBnWf accSl 0 cfg.capBv.toNat := by
                          rw [hcapBv]
                          exact accBnWf_slice_of asJ accOff cfg.cap cfg.astr hastrEq hsaBnd
                            (hAccWfJ s.toNat hsLt)
                        refine ⟨accSl, dXs, oSl, t0F, t1F, cfg.maxLimbs, _, hmlPos, hmlLe,
                          by omega, hAccSlWf,
                          hdWf, by omega, by omega, by omega, by omega, by omega, by omega,
                          by omega, by omega, dc_sep_ft_mod_c hmSplit, ?_⟩
                        intro ret oSl' t0' t1' m' hret ho'L ht0' ht1' hm' hok
                        have hmRe := bn_splice_fact_rejoin_acc (m := m') (fSl' := oSl')
                          (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 dSlot dXs ⋆
                            array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ R)
                          hsaBnd hfoBnd (by omega) haccAddr hoAddr (dc_sep_ft_mod_back hm')
                        clear hm'
                        refine hJok (ret, ()) m' ⟨oSl', t0', t1', hret, by omega, by omega,
                          by omega, dc_sep_ft_mod_out hmRe, fun h1 => ?_⟩
                        have ⟨_, hwf', hval'⟩ := hok h1
                        rw [hcapBv, accBnVal_slice asJ accOff cfg.cap cfg.astr hastrEq hsaBnd
                          (hAccWfJ s.toNat hsLt)] at hval'
                        dsimp only [accOff] at hval'
                        exact ⟨hwf', by dsimp only [valFn]; simp [hrfNe, hval']⟩
              · tactic =>
                  have hrfEq : rflag = 0#64 := by assumption
                  refine sbn_finish_slot_call hFin cfg (mF := mF)
                    (oOff := cfg.nFacts * cfg.fstr + 1 + (1 + s.toNat) * cfg.ss)
                    (R := array64 cert cs ⋆ array64 mPtr msJ ⋆ array64 tmp1 t1F ⋆
                      array64 dSlot dXs ⋆ R)
                    hasJLen ht0FLen hfoBnd hsLt hoAddr (hAccWfJ s.toNat hsLt)
                    (dc_sep_ft_fin_in hmF) ?_
                  intro ret oSl' t0' m' hret ho'L ht0' hm' hok
                  refine hJok (ret, ()) m' ⟨oSl', t0', t1F, hret, ho'L, ht0', ht1FLen,
                    dc_sep_ft_fin_out hm', fun h1 => by
                      have ⟨hwf', hval'⟩ := hok h1
                      exact ⟨hwf', by dsimp only [valFn]; simp [hrfEq, hval']⟩⟩
        · intro ms' fsF t0F t1F m' hms' hfsF ht0F ht1F hm' hmsEq hFPres hFWf hFk hFdiv hFvals
          refine hOk ms' fsF t0F t1F m' hms' hfsF ht0F ht1F (dc_sep_ft_step hm') hmsEq hFPres hFWf
            fun ctx hAll =>
              (GrindScalarCoeff.bigNum cfg.nVars cfg.maxFacts 0 cfg.maxLimbs cfg.ss cfg.fstr
                cfg.cap cfg.astr).dvdcomb_rule_holds ctx asJ fsF cfg.nFacts (decodeSbnAt dXs 0)
                (decide (rflag ≠ 0#64)) hdPos
                (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hFk]; rfl)
                (by unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only; rw [hFdiv, hfs4Div])
                (by
                  unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                  by_cases hrf : rflag = 0#64
                  · simp only [hrf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                      ↓reduceIte]
                    simpa [valFn, hrf] using hFvals 0 (by omega)
                  · simp only [hrf, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
                    simpa [valFn, hrf] using hFvals 0 (by omega))
                (fun v hv => by
                  have hv' : v < cfg.nVars := hv
                  unfold GrindScalarCoeff.bigNum decodeBnFact; dsimp only
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_range hv', Option.map_some, Option.getD_some]
                  by_cases hrf : rflag = 0#64
                  · simp only [hrf, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
                      ↓reduceIte]
                    simpa [valFn, hrf, show 1 + (v + 1) = 2 + v by omega]
                      using hFvals (v + 1) (by omega)
                  · simp only [hrf, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
                    simpa [valFn, hrf, show 1 + (v + 1) = 2 + v by omega]
                      using hFvals (v + 1) (by omega))
                (hInv ctx hAll)

private theorem lia_dvdcomb_bn_j_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCmp : Γ.Has "bn_cmp" bnCmpSpec) (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hRead : Γ.Has "sbn_read" sbnReadSpec) (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec)
    {cert cwords mPtr facts acc tmp0 tmp1 dSlot wSlot qSlot : BitVec 64}
    {cs ms ms2 fs asJ t0J t1J dXs wXs' qJ : List (BitVec 64)} {R : Mem 64 → Prop} {m2 : Mem 64}
    (cfg : BnStepCfg) {off0 : Nat} {Jj : Cont [i64]} {j fid dnBv : BitVec 64}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hidLt : fid.toNat < cfg.nFacts) (hms2L : ms2.length = 16)
    (hfsLen : fs.length = cfg.maxFacts * cfg.fstr) (hasJL : asJ.length = (cfg.nVars + 1) * cfg.astr)
    (ht0JL : t0J.length = cfg.cap + 2) (ht1JL : t1J.length = cfg.cap + 2)
    (hdLen : dXs.length = cfg.cap + 2) (hw'L : wXs'.length = cfg.cap + 2)
    (hqJL : qJ.length = cfg.cap + 2)
    (hms2P : ∀ idx, idx < 16 → idx ≠ 10 → ms2.getD idx 0#64 = ms.getD idx 0#64)
    (hoff2G : off0 ≤ (ms2.getD 10 0#64).toNat) (hoff2L : (ms2.getD 10 0#64).toNat ≤ cs.length)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hdnEq : dnBv = dXs.getD 1 0#64) (hwWf' : sbnSlotWf wXs' 0 cfg.maxLimbs)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hAccWfJ : ∀ u, u < cfg.nVars + 1 → accBnWf asJ (u * cfg.astr) cfg.cap)
    (hInvJ : ∀ ctx,
      (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      decodeSbnAt dXs 0 ∣ accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr)
    (hm2 : (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
      array64 qSlot qJ ⋆ R) m2)
    (hFail : ∀ (ms' as' t0' t1' q' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → as'.length = asJ.length → t0'.length = cfg.cap + 2 →
      t1'.length = cfg.cap + 2 → q'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs ⋆ array64 acc as' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
        array64 qSlot q' ⋆ R) m' → Q (0#64, ()) m')
    (hRec : ∀ (msN asN t0N t1N qN : List (BitVec 64)) (mN : Mem 64),
      msN.length = 16 → asN.length = asJ.length → t0N.length = cfg.cap + 2 →
      t1N.length = cfg.cap + 2 → qN.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr msN ⋆ array64 facts fs ⋆ array64 acc asN ⋆
        array64 tmp0 t0N ⋆ array64 tmp1 t1N ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
        array64 qSlot qN ⋆ R) mN →
      (∀ idx, idx < 16 → idx ≠ 10 → msN.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (msN.getD 10 0#64).toNat → (msN.getD 10 0#64).toNat ≤ cs.length →
      (∀ u, u < cfg.nVars + 1 → accBnWf asN (u * cfg.astr) cfg.cap) →
      (∀ ctx,
        (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
        decodeSbnAt dXs 0 ∣ accBnEval ctx asN cfg.nVars cfg.cap cfg.astr) →
      Jj (j + 1#64, ()) mN) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
        (Arg.var cert, Arg.var cwords, Arg.var mPtr, Arg.var qSlot, Arg.var cfg.mlBv, ()) fun rQ =>
      eCmp .eq (Arg.var rQ.fst) (Arg.imm 0) fun q0 =>
      Expr.jnz (Arg.var q0) eRet0
        (eOp (.mul i64) (Arg.var fid) (Arg.var cfg.fstrBv) fun fbase =>
        eLoad facts (Arg.var fbase) fun fkind =>
        Expr.group (sig := [[]])
          (fun _ => Blocks.cons (fun _ =>
            sbnMulAccLoopE facts acc wSlot tmp0 tmp1 fbase cfg
              (eOp (.add i64) (Arg.var j) (Arg.imm 1) fun j1 =>
                Expr.jump Jj (Arg.var j1, ()))) Blocks.nil)
          fun Jchk =>
            eCmp .eq (Arg.var fkind) (Arg.imm 2) fun c2 =>
            Expr.jnz (Arg.var c2)
              (dvdCheckE facts tmp0 tmp1 dSlot wSlot qSlot fbase dnBv Jchk.fst)
              (eCmp .ne (Arg.var fkind) (Arg.imm 1) fun c1 =>
                Expr.jnz (Arg.var c1) eRet0 (Expr.jump Jchk.fst ())))) m2 := by
  have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hcapEq := cfg.capEq
  have hmlBv := cfg.mlBvEq
  apply wp_call_of_spec; apply hRead
  dsimp only [vals, Tup.map]; repeat rw [arg_val_var]
  dsimp only [sbnReadSpec]
  refine ⟨cs, ms2, qJ, array64 facts fs ⋆ array64 acc asJ ⋆ array64 tmp0 t0J ⋆
      array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆ R,
    hcw, hcsLt, hms2L, hoff2L, by omega, by omega, by omega, by omega, dc_sep_js_rd hm2, ?_⟩
  intro retQ ms3 qXs' m3 hretQ hms3Len hq'Len hm3 hReadQOk
  have hm3Re : (array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
      array64 tmp0 t0J ⋆ array64 tmp1 t1J ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
      array64 qSlot qXs' ⋆ R) m3 := by clear hm2; exact dc_sep_js_re hm3
  refine wp_eq0_jnz hretQ
    (fun _ => hFail ms3 asJ t0J t1J qXs' m3 hms3Len rfl ht0JL ht1JL (hq'Len.trans hqJL) hm3Re)
    fun hretQ1 => ?_
  have ⟨hms3Pres, hoff3Gt, hoff3Le, hqWf'⟩ := hReadQOk hretQ1; rw [hmlBv] at hqWf'
  have hms3Pres0 : ∀ idx, idx < 16 → idx ≠ 10 → ms3.getD idx 0#64 = ms.getD idx 0#64 :=
    fun idx hi h10 => by rw [hms3Pres idx hi h10, hms2P idx hi h10]
  have hoff3Ge : off0 ≤ (ms3.getD 10 0#64).toNat := by omega
  have ⟨hfbaseBnd, hfbaseLt, hfbaseEq, hfbMul8, hfbDiv8, hfkindEq⟩ :=
    bn_fbase_facts cfg fs fid hfsLen hidLt
  have hfstrPos : 1 ≤ cfg.fstr := by have := cfg.fstrEq; omega
  have hfkindEq' := hfkindEq (by omega)
  clear hm3 hm2; dsimp only [eOp, eLoad, ePtrAdd]
  sym =>
    fsteps_nogrp
    · tactic =>
        refine wp_join_tup _ _ (fun _ mChk =>
          ∃ t0C t1C : List (BitVec 64), t0C.length = cfg.cap + 2 ∧ t1C.length = cfg.cap + 2 ∧
            (array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 facts fs ⋆ array64 acc asJ ⋆
              array64 tmp0 t0C ⋆ array64 tmp1 t1C ⋆ array64 dSlot dXs ⋆ array64 wSlot wXs' ⋆
              array64 qSlot qXs' ⋆ R) mChk ∧
            (((decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 2 ∧
                decodeSbnAt dXs 0 ∣ decodeSbnAt wXs' 0 *
                  (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).div) ∨
             (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 1)) ?_ ?_
        · rintro ⟨⟩ mChk ⟨t0C, t1C, ht0C, ht1C, hmChk, hOkKind⟩
          refine sbn_mul_acc_loop hMulAcc cfg (fbaseBv := fid * cfg.fstrBv) (m := mChk)
            (R := array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 dSlot dXs ⋆
              array64 qSlot qXs' ⋆ R)
            hasJL hfbaseEq hfbaseBnd hfbaseLt hw'L ht0C ht1C hwWf' (hfWfAll fid.toNat hidLt)
            hAccWfJ (dc_sep_js_ma_in hmChk)
            (fun as' t0' t1' m' hal' ht0' ht1' hm' =>
              hFail ms3 as' t0' t1' qXs' m' hms3Len hal' ht0' ht1' (hq'Len.trans hqJL)
                (dc_sep_js_ma_out hm')) ?_
          intro asS t0S t1S mS hasSL ht0SL ht1SL hmS hAccWfS hSdone
          change Jj (j + 1#64, ()) mS
          refine hRec ms3 asS t0S t1S qXs' mS hms3Len hasSL ht0SL ht1SL (hq'Len.trans hqJL)
            (dc_sep_js_ma_out hmS) hms3Pres0 hoff3Ge hoff3Le hAccWfS fun ctx hAll => ?_
          rw [accBnEval_add_mul_fact ctx asJ asS fs (decodeSbnAt wXs' 0) cfg.nVars cfg.ss cfg.fstr
            cfg.cap cfg.astr fid.toNat hSdone]
          exact dvdcomb_bn_step_holds ctx _ (decodeSbnAt wXs' 0) (decodeSbnAt dXs 0)
            (accBnEval ctx asJ cfg.nVars cfg.cap cfg.astr) (hAll fid.toNat hidLt) hOkKind
            (hInvJ ctx hAll)
        · intro Jchk hJchk
          dsimp only [eCmp, eRet0]
          sym =>
            fsteps_nogrp
            · tactic =>
                have hfkEq2 : fs[fid.toNat * cfg.fstr]'(by omega) = 2 := by
                  simpa only [hfbDiv8] using
                    (by assumption :
                      fs[fid.toNat * cfg.fstrBv.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
                        by rw [hfbDiv8]; omega) = 2)
                have hkind2 : (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr fid.toNat).kind = 2 := by
                  rw [← hfkindEq', hfkEq2]; rfl
                refine lia_dvdcomb_bn_check_dvd hCmp hMul cfg (m := m3)
                  (fbaseBv := fid * cfg.fstrBv) (dnBv := dnBv)
                  (R := array64 cert cs ⋆ array64 mPtr ms3 ⋆ array64 acc asJ ⋆ R)
                  hfbaseEq hfbaseBnd hfbaseLt ht0JL ht1JL hdLen hw'L (hq'Len.trans hqJL)
                  hdWf hd0 hdnEq hwWf' hqWf' (hfWfAll fid.toNat hidLt) (dc_sep_js_cd_in hm3Re)
                  (fun t0' t1' m' ht0' ht1' hm' =>
                    hFail ms3 asJ t0' t1' qXs' m' hms3Len rfl ht0' ht1' (hq'Len.trans hqJL)
                      (dc_sep_js_cd_out hm')) ?_
                intro t0' t1' m' ht0' ht1' hm' hdvd
                exact hJchk () m' ⟨t0', t1', ht0', ht1', dc_sep_js_cd_out hm',
                  Or.inl ⟨hkind2, hdvd⟩⟩
            · tactic =>
                exact hFail ms3 asJ t0J t1J qXs' m3 hms3Len rfl ht0JL ht1JL (hq'Len.trans hqJL)
                  hm3Re
            · tactic =>
                have hfkEq1 : fs[fid.toNat * cfg.fstr]'(by omega) = 1 := by
                  simpa only [hfbDiv8] using
                    (by assumption :
                      fs[fid.toNat * cfg.fstrBv.toNat % 2 ^ 64 * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(
                        by rw [hfbDiv8]; omega) = 1)
                exact hJchk () m3 ⟨t0J, t1J, ht0JL, ht1JL, hm3Re,
                  Or.inr (by rw [← hfkindEq', hfkEq1]; rfl)⟩

private theorem lia_dvdcomb_bn_loop_and_finish {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec) (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec)
    {cert cwords mPtr facts acc tmp0 tmp1 dSlot wSlot qSlot : BitVec 64}
    {cs ms ms2 fs asZ t0 t1 dXs w0 q0 : List (BitVec 64)} {R : Mem 64 → Prop} {mZ : Mem 64}
    (cfg : BnStepCfg) {off0 : Nat} {dnBv rflag kBv : BitVec 64}
    (hcw : cwords.toNat = cs.length) (hcsLt : cs.length < 2 ^ 58)
    (hms2Len : ms2.length = 16) (hfsLen : fs.length = cfg.maxFacts * cfg.fstr)
    (hasZLen : asZ.length = (cfg.nVars + 1) * cfg.astr)
    (ht0L : t0.length = cfg.cap + 2) (ht1L : t1.length = cfg.cap + 2)
    (hdLen : dXs.length = cfg.cap + 2) (hw0L : w0.length = cfg.cap + 2)
    (hq0L : q0.length = cfg.cap + 2)
    (hms2Pres : ∀ idx, idx < 16 → idx ≠ 10 → ms2.getD idx 0#64 = ms.getD idx 0#64)
    (hoff2Ge : off0 ≤ (ms2.getD 10 0#64).toNat) (hoff2Le : (ms2.getD 10 0#64).toNat ≤ cs.length)
    (hdWf : sbnSlotWf dXs 0 cfg.maxLimbs) (hd0 : dXs.getD 0 0#64 = 0#64)
    (hd1Ne : dXs.getD 1 0#64 ≠ 0#64) (hdnEq : dnBv = dXs.getD 1 0#64)
    (hfWfAll : ∀ i, i < cfg.nFacts → bnFactSlotsWf fs cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i)
    (hZAll : ∀ u, u < cfg.nVars + 1 →
      accBnWf asZ (u * cfg.astr) cfg.cap ∧ accBnVal asZ (u * cfg.astr) cfg.cap = 0)
    (hmZ : (array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆ array64 acc asZ ⋆
      array64 tmp0 t0 ⋆ array64 tmp1 t1 ⋆ array64 dSlot dXs ⋆ array64 wSlot w0 ⋆
      array64 qSlot q0 ⋆ R) mZ)
    (hFail : ∀ (ms' fs' as' t0' t1' w' q' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = asZ.length →
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 → w'.length = cfg.cap + 2 →
      q'.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ array64 wSlot w' ⋆
        array64 qSlot q' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (msJ ms' fs' asJ t0' t1' wJ qJ : List (BitVec 64)) (m' : Mem 64),
      msJ.length = 16 → ms'.length = 16 → fs'.length = fs.length → asJ.length = asZ.length →
      t0'.length = cfg.cap + 2 → t1'.length = cfg.cap + 2 → wJ.length = cfg.cap + 2 →
      qJ.length = cfg.cap + 2 →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc asJ ⋆
        array64 tmp0 t0' ⋆ array64 tmp1 t1' ⋆ array64 dSlot dXs ⋆ array64 wSlot wJ ⋆
        array64 qSlot qJ ⋆ R) m' →
      (∀ idx, idx < 16 → idx ≠ 10 → msJ.getD idx 0#64 = ms.getD idx 0#64) →
      off0 ≤ (msJ.getD 10 0#64).toNat → (msJ.getD 10 0#64).toNat ≤ cs.length →
      ms' = msJ.set 1 (cfg.nfBv + 1#64) →
      (∀ i, i < cfg.nFacts →
        decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr i =
          decodeBnFact fs cfg.nVars cfg.ss cfg.fstr i) →
      (∀ i, i < cfg.nFacts + 1 → bnFactSlotsWf fs' cfg.nVars cfg.maxLimbs cfg.ss cfg.fstr i) →
      (∀ ctx,
        (∀ idx, idx < cfg.nFacts → (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
        (decodeBnFact fs' cfg.nVars cfg.ss cfg.fstr cfg.nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jj => Blocks.cons (fun pj =>
          eCmp .ult (Arg.var pj.fst) (Arg.var kBv) fun c =>
          Expr.jnz (Arg.var c)
            (readIdAndWE cert cwords mPtr wSlot cfg fun fid =>
              Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sbn_read"
                (Arg.var cert, Arg.var cwords, Arg.var mPtr, Arg.var qSlot, Arg.var cfg.mlBv, ())
                fun rQ =>
              eCmp .eq (Arg.var rQ.fst) (Arg.imm 0) fun q0c =>
              Expr.jnz (Arg.var q0c) eRet0
                (eOp (.mul i64) (Arg.var fid) (Arg.var cfg.fstrBv) fun fbase =>
                eLoad facts (Arg.var fbase) fun fkind =>
                Expr.group (sig := [[]])
                  (fun _ => Blocks.cons (fun _ =>
                    sbnMulAccLoopE facts acc wSlot tmp0 tmp1 fbase cfg
                      (eOp (.add i64) (Arg.var pj.fst) (Arg.imm 1) fun j1 =>
                        Expr.jump Jj.fst (Arg.var j1, ()))) Blocks.nil)
                  fun Jchk =>
                    eCmp .eq (Arg.var fkind) (Arg.imm 2) fun c2 =>
                    Expr.jnz (Arg.var c2)
                      (dvdCheckE facts tmp0 tmp1 dSlot wSlot qSlot fbase dnBv Jchk.fst)
                      (eCmp .ne (Arg.var fkind) (Arg.imm 1) fun c1 =>
                        Expr.jnz (Arg.var c1) eRet0 (Expr.jump Jchk.fst ()))))
            (eOp (.mul i64) (Arg.var cfg.nfBv) (Arg.var cfg.fstrBv) fun dst =>
              eStore facts (Arg.var dst) (Arg.imm 2)
                (ePtrAdd facts (Arg.var dst) fun pd => ePtrAdd pd (Arg.imm 1) fun odiv =>
                  eStore odiv (Arg.imm 0) (Arg.imm 0)
                    (eStore odiv (Arg.imm 1) (Arg.var dnBv)
                      (ePtrAdd odiv (Arg.imm 2) fun od2 => ePtrAdd dSlot (Arg.imm 2) fun ds2 =>
                        Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                          (Arg.var od2, Arg.var ds2, Arg.var dnBv, ()) fun _ =>
                        Expr.group (sig := [[i64]])
                          (fun Js => Blocks.cons (fun ps =>
                            eCmp .ult (Arg.var ps.fst) (Arg.var cfg.nslotsBv) fun c =>
                            Expr.jnz (Arg.var c)
                              (factSlotAddrE facts dst ps.fst cfg.ssBv fun pOslot =>
                                Expr.group (sig := [[i64]])
                                  (fun _ => Blocks.cons (fun pOk =>
                                    eCmp .eq (Arg.var pOk.fst) (Arg.imm 0) fun ok0 =>
                                    Expr.jnz (Arg.var ok0) eRet0
                                      (eOp (.add i64) (Arg.var ps.fst) (Arg.imm 1) fun s1 =>
                                        Expr.jump Js.fst (Arg.var s1, ()))) Blocks.nil)
                                  fun Jok =>
                                    eCmp .ne (Arg.var rflag) (Arg.imm 0) fun rf =>
                                    Expr.jnz (Arg.var rf)
                                      (accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                                        Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                          (bs := [i64]) "sbn_finish_mod"
                                          (Arg.var pAcc, Arg.var dSlot, Arg.var pOslot,
                                           Arg.var tmp0, Arg.var tmp1, Arg.var cfg.capBv, ())
                                          fun r => Expr.jump Jok.fst (Arg.var r.fst, ()))
                                      (accSlotAddrE acc ps.fst cfg.astrBv fun pAcc =>
                                        Expr.call (as := [i64, i64, i64, i64, i64])
                                          (bs := [i64]) "sbn_finish"
                                          (Arg.var pAcc, Arg.var pOslot, Arg.var tmp0,
                                           Arg.var cfg.capBv, Arg.var cfg.mlBv, ())
                                          fun r => Expr.jump Jok.fst (Arg.var r.fst, ())))
                              (metaWriteNf1Ret1E mPtr cfg.nfBv)) Blocks.nil)
                          fun Js => Expr.jump Js.fst (Arg.imm 0, ())))))) Blocks.nil)
        fun Jj => Expr.jump Jj.fst (Arg.imm 0, ())) mZ := by
  have hEval0 : ∀ ctx, accBnEval ctx asZ cfg.nVars cfg.cap cfg.astr = 0 :=
    fun ctx => accBnEval_zero ctx asZ cfg.nVars cfg.cap cfg.astr (fun u hu => (hZAll u hu).2)
  refine bn_outer_j_loop hRead (ms := ms) (ms0 := ms2) (m := mZ) cfg (off0 := off0)
    (fun asX => ∀ ctx, (∀ idx, idx < cfg.nFacts →
      (decodeBnFact fs cfg.nVars cfg.ss cfg.fstr idx).holds ctx) →
      decodeSbnAt dXs 0 ∣ accBnEval ctx asX cfg.nVars cfg.cap cfg.astr)
    (R := array64 dSlot dXs ⋆ R) hcw hcsLt hasZLen hms2Len hms2Pres hoff2Ge hoff2Le
    ht0L ht1L hw0L hq0L (fun u hu => (hZAll u hu).1)
    (fun ctx _ => by rw [hEval0 ctx]; exact Int.dvd_zero _) (dc_sep_lf_oj_in hmZ)
    (fun ms' as' t0' t1' w' q' m' hml' hal' ht0' ht1' hw' hq' hm' =>
      hFail ms' fs as' t0' t1' w' q' m' hml' rfl hal' ht0' ht1' hw' hq'
        (dc_sep_lf_oj_out hm')) ?_ ?_
  · intro Jj j fid ms2' asJ t0J t1J wXs' qJ m2' _ hidLt hms2L hasJL ht0JL ht1JL hw'L hqJL
      hm2' hms2P hoff2G hoff2L hwWf' hAccWfJ hInvJ hRec
    refine lia_dvdcomb_bn_j_step hCmp hMul hRead hMulAcc cfg (off0 := off0) (m2 := m2')
      (R := R) hcw hcsLt hidLt hms2L hfsLen (by rw [hasJL, hasZLen]) ht0JL ht1JL hdLen hw'L hqJL
      hms2P hoff2G hoff2L hdWf hd0 hdnEq hwWf' hfWfAll hAccWfJ hInvJ (dc_sep_lf_oj_out hm2') ?_ ?_
    · intro ms' as' t0' t1' q' m' hml' hal' ht0' ht1' hq' hm'
      exact hFail ms' fs as' t0' t1' wXs' q' m' hml' rfl (hal'.trans hasJL) ht0' ht1' hw'L hq' hm'
    · intro msN asN t0N t1N qN mN hmlN halN ht0N ht1N hqN hmN hP hGe hLe hWfN hInvN
      exact hRec msN asN t0N t1N wXs' qN mN hmlN (halN.trans hasJL) ht0N ht1N hw'L hqN
        (dc_sep_lf_oj_in hmN) hP hGe hLe hWfN hInvN
  · intro msJ asJ t0J t1J wJ qJ mJ hmsJLen hasJLen ht0J ht1J hwJ hqJ hmJ
      hmsJPres hoffJGe hoffJLe hAccWfJ hInvJ
    refine lia_dvdcomb_bn_finish_tail hCopy hFin hFinMod cfg (mJ := mJ)
      (R := array64 wSlot wJ ⋆ array64 qSlot qJ ⋆ R)
      hmsJLen hfsLen (by rw [hasJLen, hasZLen]) ht0J ht1J hdLen hdWf hd0 hd1Ne hdnEq hfWfAll
      hAccWfJ hInvJ (dc_sep_lf_ft_in hmJ)
      (fun fs' t0' t1' m' hfl' ht0' ht1' hm' =>
        hFail msJ fs' asJ t0' t1' wJ qJ m' hmsJLen hfl' hasJLen ht0' ht1' hwJ hqJ
          (dc_sep_lf_ft_out hm')) ?_
    intro ms' fs' t0' t1' m' hms'Len hfs'Len ht0' ht1' hm' hms'Eq hFPres hFWf hFholds
    exact hOk msJ ms' fs' asJ t0' t1' wJ qJ m' hmsJLen hms'Len hfs'Len hasJLen ht0' ht1' hwJ hqJ
      (dc_sep_lf_ft_out hm') hmsJPres hoffJGe hoffJLe hms'Eq hFPres hFWf hFholds

/-- WP soundness of `lia_dvdcomb_bn(cert, cwords, meta, facts, acc, tmp)`. -/
public theorem lia_dvdcomb_bn_wp (Γ : Env)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hRead : Γ.Has "sbn_read" sbnReadSpec)
    (hMulAcc : Γ.Has "sbn_mul_acc" sbnMulAccSpec) (hFin : Γ.Has "sbn_finish" sbnFinishSpec)
    (hFinMod : Γ.Has "sbn_finish_mod" sbnFinishModSpec) :
    ∀ xs m Q X, liaStepBnAccSpec xs m Q X → Func.wp Γ lia_dvdcomb_bn_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, tmp, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, ts, R, hcw, hcsLt, hcfg, hnfLe, hoffLe, hfsLen, hasLen, htsLen,
      hfWfAll, hm, hQ⟩
  have hmsLen : ms.length = 16 := hcfg.1
  have hms : ∀ k (hk : k < 16), ms[k]'(by omega) = ms.getD k 0#64 := fun k hk => by
    simp [List.getD_eq_getElem?_getD, hmsLen, hk]
  let off0 := (ms.getD 10 0#64).toNat
  have hFail0 : ∀ (ms' fs' as' ts' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 16 → fs'.length = fs.length → as'.length = as.length → ts'.length = ts.length →
      (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
        array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' → Q (0#64, ()) m' :=
    fun ms' fs' as' ts' m' hml hfl hal htl hm' =>
      hQ 0#64 ms' fs' as' ts' m' (Or.inl rfl) hml hfl hal htl hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_dvdcomb_bn_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 ms fs as ts m hmsLen rfl rfl rfl hm
    · tactic =>
        have hnfLt : (ms.getD 1 0#64).toNat < (ms.getD 2 0#64).toNat := by
          have h1 : ¬ (ms[16 / 8]'(by omega)).toNat ≤ (ms[8 / 8]'(by omega)).toNat := by assumption
          rw [hms 1 (by omega), hms 2 (by omega)] at h1; omega
        obtain ⟨cfg, hnvC, hnfC, hmfC, hmlC, hssC, hfstrC, hcapC, hastrC,
            hnfBvC, hmlBvC, hssBvC, hfstrBvC, hcapBvC, hastrBvC, hnslotsBvC⟩ :=
          BnStepCfg.exists_ofMeta ms hcfg hnfLt
        rw [← hmfC, ← hfstrC] at hfsLen; rw [← hnvC, ← hastrC] at hasLen
        rw [← hcapC] at htsLen
        rw [← hnvC, ← hnfC, ← hmlC, ← hssC, ← hfstrC] at hfWfAll
        simp only [hnfBvC, hmlBvC, hssBvC, hfstrBvC, hcapBvC, hastrBvC]
        obtain ⟨t0, t1, d0, w0, q0, t5, ht0L, ht1L, hd0L, hw0L, hq0L, ht5L, hmSplit⟩ :=
          bn_tmp_split6_ex cfg htsLen (dc_sep_wp_sp hm)
        let tstr := cfg.cap + 2
        let T5 : Mem 64 → Prop := array64 (tmp + BitVec.ofNat 64 (8 * (5 * tstr))) t5 ⋆ R
        have hJoin : ∀ (ms' fs' as' t0' t1' d' w' q' : List (BitVec 64)) (m' : Mem 64),
            t0'.length = tstr → t1'.length = tstr → d'.length = tstr →
            w'.length = tstr → q'.length = tstr →
            (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
              array64 tmp t0' ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1' ⋆
              array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) d' ⋆
              array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) w' ⋆
              array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) q' ⋆ T5) m' →
            ∃ ts' : List (BitVec 64), ts'.length = ts.length ∧
              (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆
                array64 acc as' ⋆ array64 tmp ts' ⋆ R) m' :=
          fun ms' fs' as' t0' t1' d' w' q' m' ht0' ht1' hd' hw' hq' hm' => by
            obtain ⟨ts', hts', hm''⟩ := bn_tmp_rejoin_of_split6 (tmp := tmp) (m := m') cfg
              ht0' ht1' hd' hw' hq' ht5L
              (R := array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R)
              (by dsimp only [T5] at hm'; exact dc_sep_wp_rj hm')
            exact ⟨ts', by rw [hts', htsLen], by clear hm'; exact dc_sep_wp_rj_out hm''⟩
        have hFailT : ∀ (ms' fs' as' t0' t1' d' w' q' : List (BitVec 64)) (m' : Mem 64),
            ms'.length = 16 → fs'.length = fs.length → as'.length = as.length →
            t0'.length = tstr → t1'.length = tstr → d'.length = tstr →
            w'.length = tstr → q'.length = tstr →
            (array64 cert cs ⋆ array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆
              array64 tmp t0' ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1' ⋆
              array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) d' ⋆
              array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) w' ⋆
              array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) q' ⋆ T5) m' → Q (0#64, ()) m' :=
          fun ms' fs' as' t0' t1' d' w' q' m' hml' hfl' hal' ht0' ht1' hd' hw' hq' hm' =>
            match hJoin ms' fs' as' t0' t1' d' w' q' m' ht0' ht1' hd' hw' hq' hm' with
            | ⟨ts', hts', hm''⟩ => hFail0 ms' fs' as' ts' m' hml' hfl' hal' hts' hm''
        have hmlPos := cfg.mlPos; have hmlLe := cfg.mlLe; have hcapEq := cfg.capEq
        have hmlBv := cfg.mlBvEq
        clear hm; apply wp_call_of_spec; apply hRead
        dsimp only [vals, Tup.map]; repeat rw [arg_val_var]
        dsimp only [sbnReadSpec]
        refine ⟨cs, ms, d0, array64 facts fs ⋆ array64 acc as ⋆ array64 tmp t0 ⋆
            array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1 ⋆
            array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) w0 ⋆
            array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) q0 ⋆ T5,
          hcw, hcsLt, hmsLen, hoffLe, by omega, by omega, by omega, by omega,
          by dsimp only [T5]; exact dc_sep_wp_rd hmSplit, ?_⟩
        intro ret ms1 dXs m1 hret hms1Len hdLen hm1 hReadOk
        have hm1Re : (array64 cert cs ⋆ array64 mPtr ms1 ⋆ array64 facts fs ⋆ array64 acc as ⋆
            array64 tmp t0 ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1 ⋆
            array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) dXs ⋆
            array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) w0 ⋆
            array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) q0 ⋆ T5) m1 := by
          dsimp only [T5]; exact dc_sep_wp_rd_out hm1
        refine wp_eq0_jnz hret
          (fun _ => hFailT ms1 fs as t0 t1 dXs w0 q0 m1 hms1Len rfl rfl ht0L ht1L
            (by omega) hw0L hq0L hm1Re) fun hret1 => ?_
        have ⟨hms1Pres, hoff1Gt, hoff1Le, hdWf⟩ := hReadOk hret1
        rw [hmlBv] at hdWf
        have hms1_10 : ms1[80 / 8]'(by omega) = ms1.getD 10 0#64 := by
          simp [List.getD_eq_getElem?_getD, hms1Len]
        have hoff1Lt58 : (ms1[80 / 8]'(by omega)).toNat < 2 ^ 58 := by rw [hms1_10]; omega
        clear hm1
        sym =>
          fsteps_nogrp
          · tactic =>
              exact hFailT ms1 fs as t0 t1 dXs w0 q0 m1 hms1Len rfl rfl ht0L ht1L
                (by omega) hw0L hq0L hm1Re
          · tactic =>
              exact hFailT ms1 fs as t0 t1 dXs w0 q0 m1 hms1Len rfl rfl ht0L ht1L
                (by omega) hw0L hq0L hm1Re
          · tactic =>
              exact hFailT ms1 fs as t0 t1 dXs w0 q0 m1 hms1Len rfl rfl ht0L ht1L
                (by omega) hw0L hq0L hm1Re
          · tactic =>
              rename_i m2 ms2 ms2Eq hms2 hm2
              exact hFailT ms2 fs as t0 t1 dXs w0 q0 m2 (by omega) rfl rfl ht0L ht1L
                (by omega) hw0L hq0L (dc_sep_wp_f2 hm2)
          · tactic =>
              rename_i m2 ms2 ms2Eq hms2 hm2 _
              exact hFailT ms2 fs as t0 t1 dXs w0 q0 m2 (by omega) rfl rfl ht0L ht1L
                (by omega) hw0L hq0L (dc_sep_wp_f2 hm2)
          · tactic =>
              rename_i m2 ms2 ms2Eq hms2 hm2 _
              have hd0 : dXs.getD 0 0#64 = 0#64 := by
                have h0 : dXs[0]'(by omega) = 0 := by assumption
                simp [List.getD_eq_getElem?_getD, show 0 < dXs.length by omega, h0]
              have hdnEq : dXs[8 / 8]'(by omega) = dXs.getD 1 0#64 := by
                simp [List.getD_eq_getElem?_getD, show 1 < dXs.length by omega]
              have hd1Ne : dXs.getD 1 0#64 ≠ 0#64 := by
                have hne' : dXs[8 / 8]'(by omega) ≠ 0 := by assumption
                rwa [← hdnEq]
              let off1 := (ms1.getD 10 0#64).toNat
              have ⟨hoff1_2, hc80, hc81, _, hcr1⟩ :=
                bn_cert_hdr2 cs ms1 cwords hcw hcsLt hms1Len hoff1Le (by assumption)
              let rflag := cs[off1]'(by omega); let kBv := cs[off1 + 1]'(by omega)
              have hkLe : kBv.toNat ≤ 0x0fffffff := by
                have hmax : BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) = 0x0fffffff := rfl
                have hgt : ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                    (cs[off1 + 1]'(by omega)).toNat := by
                  simpa only [hcr1] using (by assumption :
                    ¬ BitVec.toNat (OfNat.ofNat 268435455 : BitVec 64) <
                      (cs[((ms1[80 / 8]'(by omega)).toNat + 1) % 2 ^ 64 *
                        (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hcr1]; omega)).toNat)
                dsimp only [kBv]; omega
              have hrfMatch : cs[(ms1[80 / 8]'(by omega) * 8#64).toNat / 8]'(by
                  rw [hc80]; omega) = rflag := by simp only [hc80]; rfl
              have hkMatch : cs[((ms1[80 / 8]'(by omega) + 1#64) * 8#64).toNat / 8]'(by
                  rw [hc81]; omega) = kBv := by simp only [hc81]; rfl
              simp only [hrfMatch, hkMatch]
              have hms2Eq' : ms2 = ms1.set 10 (ms1.getD 10 0#64 + 2#64) := by rw [ms2Eq, hms1_10]
              have ⟨hms2Len', hms2Pres1, hms2_10⟩ :=
                meta_pres_set10 ms1 (ms1.getD 10 0#64 + 2#64) hms1Len
              rw [← hms2Eq'] at hms2Len' hms2Pres1 hms2_10
              have hms2Pres : ∀ idx, idx < 16 → idx ≠ 10 →
                  ms2.getD idx 0#64 = ms.getD idx 0#64 := fun idx hi h10 => by
                rw [hms2Pres1 idx hi h10, hms1Pres idx hi h10]
              have hoff2Eq : (ms2.getD 10 0#64).toNat = off1 + 2 := by
                rw [hms2_10]; exact bv64_add_k_toNat _ 2 (by omega)
              have hoff2Ge : off0 ≤ (ms2.getD 10 0#64).toNat := by omega
              have hoff2Le : (ms2.getD 10 0#64).toNat ≤ cs.length := by omega
              simp only [hnslotsBvC]
              refine accBn_zero_loop (acc := acc) (m := m2) cfg
                (R := array64 cert cs ⋆ array64 mPtr ms2 ⋆ array64 facts fs ⋆
                  array64 tmp t0 ⋆ array64 (tmp + (cfg.capBv + 2#64) * 8#64) t1 ⋆
                  array64 (tmp + (2#64 * (cfg.capBv + 2#64)) * 8#64) dXs ⋆
                  array64 (tmp + (3#64 * (cfg.capBv + 2#64)) * 8#64) w0 ⋆
                  array64 (tmp + (4#64 * (cfg.capBv + 2#64)) * 8#64) q0 ⋆ T5)
                hasLen (dc_sep_wp_zero hm2) ?_
              intro asZ mZ hasZLen hmZ hZAll
              refine lia_dvdcomb_bn_loop_and_finish hCopy hCmp hMul hRead hMulAcc hFin hFinMod
                cfg (off0 := off0) (ms := ms) (mZ := mZ) (R := T5)
                hcw hcsLt hms2Len' hfsLen (by rw [hasZLen, hasLen]) ht0L ht1L (hdLen.trans hd0L)
                hw0L hq0L hms2Pres hoff2Ge hoff2Le hdWf hd0 hd1Ne hdnEq hfWfAll hZAll
                (dc_sep_wp_lf hmZ)
                (fun ms' fs' as' t0' t1' w' q' m' hml' hfl' hal' ht0' ht1' hw' hq' hm' =>
                  hFailT ms' fs' as' t0' t1' dXs w' q' m' hml' hfl' (hal'.trans hasZLen) ht0' ht1'
                    (hdLen.trans hd0L) hw' hq' hm') ?_
              intro msJ ms' fs' asJ t0' t1' wJ qJ m' hmsJLen hms'Len hfs'Len hasJLen ht0' ht1'
                hwJ hqJ hm' hmsJPres hoffJGe hoffJLe hms'Eq hFPres hFWf hFholds
              obtain ⟨ts', hts', hm''⟩ := hJoin ms' fs' asJ t0' t1' dXs wJ qJ m' ht0' ht1'
                (hdLen.trans hd0L) hwJ hqJ hm'
              have hms'Eq' : ms' = msJ.set 1 (ms.getD 1 0#64 + 1#64) := by
                rw [hms'Eq, ← hnfBvC]
                exact congrArg (fun x => msJ.set 1 (x + 1#64)) (hms 1 (by omega))
              have hmfLe : (ms.getD 2 0#64).toNat ≤ 4096 := by rw [← hmfC]; exact cfg.mfLe
              have ⟨hsame, hsp, hnf', h10'⟩ :=
                meta_sameCfg_of_set1 ms msJ hmsLen hmsJLen hmsJPres (by omega)
              rw [← hms'Eq'] at hsame hsp hnf' h10'
              refine hQ 1#64 ms' fs' asJ ts' m' (Or.inr rfl) hms'Len hfs'Len
                (hasJLen.trans hasZLen) hts' hm'' fun _ => ⟨hsame, hsp, hnf', by omega,
                  by rw [h10']; exact hoffJGe, by rw [h10']; exact hoffJLe,
                  by rw [← hnvC, ← hnfC, ← hssC, ← hfstrC]; exact hFPres,
                  by rw [← hnvC, ← hnfC, ← hmlC, ← hssC, ← hfstrC]; exact hFWf,
                  fun ctx hAll => by
                    rw [← hnvC, ← hnfC, ← hssC, ← hfstrC] at hAll ⊢
                    exact hFholds ctx hAll⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
