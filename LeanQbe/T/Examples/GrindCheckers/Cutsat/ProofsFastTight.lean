/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Spec
import LeanQbe.T.Examples.GrindCheckers.Cutsat.ProofsCommon
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# Mode 0 WP Proof: `lia_dvdtight_fast` (`GrindCheckers.Cutsat.ProofsFastTight`)

Complete FrameCalc WP soundness proof (`<= std3`, zero `sorry`, `set_option framecalc.check true`)
for Mode 0 (`i64`/`i128`) divisibility tightening (`OP_DVD_TIGHT`: `dvd_le_tight_mod`),
unified onto `RuleSemantics` (`GrindScalarCoeff.i64`, `dvdtight_rule_holds`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.GrindCheckers.Cutsat

open Std Std.ExtHashMap
open Int.Internal.Linear (Context)
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open scoped LeanQbe.T.FC

private theorem dtf_sep_r3 {A B R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ R)) m) :
    (A ⋆ B ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_sp {A C T R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (C ⋆ T) ⋆ R) m) :
    (A ⋆ C ⋆ (T ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_jn {A C T R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ C ⋆ (T ⋆ R)) m) :
    (A ⋆ (C ⋆ T) ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_far_afr {F A R : Mem 64 → Prop} {m : Mem 64} (h : (F ⋆ A ⋆ R) m) :
    (A ⋆ (F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_afr_far {F A R : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (F ⋆ R)) m) :
    (F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_a4dfr_r {A4 Ad F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ Ad ⋆ (F ⋆ R)) m) : (A4 ⋆ (Ad ⋆ F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_a4dfr_l {A4 Ad F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ (Ad ⋆ F ⋆ R)) m) : (A4 ⋆ Ad ⋆ (F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_mfa_amfr {M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ R) m) : (A ⋆ (M ⋆ F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_amfr_mfa {M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (M ⋆ F ⋆ R)) m) : (M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_a4dmfr_r {A4 Ad M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ Ad ⋆ (M ⋆ F ⋆ R)) m) : (A4 ⋆ (Ad ⋆ M ⋆ F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_a4dmfr_l {A4 Ad M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ (Ad ⋆ M ⋆ F ⋆ R)) m) : (A4 ⋆ Ad ⋆ (M ⋆ F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_a4dmfr_jn {A4 Ad M F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ (Ad ⋆ M ⋆ F ⋆ R)) m) : ((A4 ⋆ Ad) ⋆ (M ⋆ F ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_fin_sp {A4 Ad M C Ft Fd R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ (Ad ⋆ M ⋆ (C ⋆ (Ft ⋆ Fd)) ⋆ R)) m) :
    (A4 ⋆ C ⋆ (Ft ⋆ Fd ⋆ Ad ⋆ M ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_fin_jn {A4 Ad M C Ft Fd R : Mem 64 → Prop} {m : Mem 64}
    (h : (A4 ⋆ C ⋆ (Ft ⋆ Fd ⋆ Ad ⋆ M ⋆ R)) m) :
    ((C ⋆ (Ft ⋆ Fd)) ⋆ (A4 ⋆ Ad) ⋆ (M ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_famr_mfa {F A M R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (M ⋆ R)) m) : (M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_m_f_ar {M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ (F ⋆ (A ⋆ R))) m) : (M ⋆ F ⋆ (A ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_mfar_mfa {M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ (A ⋆ R)) m) : (M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_cmfa_facm {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ M ⋆ F ⋆ A ⋆ R) m) : (F ⋆ A ⋆ (C ⋆ M ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_facm_cmfa {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (C ⋆ M ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_facm_mfac {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (F ⋆ A ⋆ (C ⋆ M ⋆ R)) m) : (M ⋆ F ⋆ A ⋆ (C ⋆ R)) m := sep_cast h (by ac_rfl)

private theorem dtf_sep_mfac_cmfa {C M F A R : Mem 64 → Prop} {m : Mem 64}
    (h : (M ⋆ F ⋆ A ⋆ (C ⋆ R)) m) : (C ⋆ M ⋆ F ⋆ A ⋆ R) m := sep_cast h (by ac_rfl)

/-! ## 1. Pure Helpers & Shared `acc128` WP Combinators -/

private theorem acc0_zero_val_drop (as : List (BitVec 64)) (hlen : 4 ≤ as.length) :
    let a4 := (((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64
    acc128Val (a4.take 4) 0 = 0 ∧ a4.drop 4 = as.drop 4 := by
  rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
  all_goals first | exact ⟨rfl, rfl⟩ | (simp at hlen)

private theorem bv64_dvd_of_umod_zero (d g : BitVec 64) (h : d % g = 0#64) :
    Int.ofNat g.toNat ∣ Int.ofNat d.toNat := by
  have h0 : d.toNat % g.toNat = 0 := by
    have := congrArg BitVec.toNat h; simpa [BitVec.toNat_umod] using this
  exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)

private theorem bv64_delta_toInt (r g : BitVec 64)
    (hgLt : g.toNat < 2 ^ 63) (hrLt : r.toNat < g.toNat) :
    (if r = 0#64 then 0#64 else g - r).toInt =
      if r.toInt = 0 then 0 else Int.ofNat g.toNat - r.toInt := by
  have hrInt : r.toInt = Int.ofNat r.toNat := bv64_toInt_of_lt_pow63 r (Nat.lt_trans hrLt hgLt)
  by_cases hr0 : r = 0#64
  · subst hr0; rfl
  · have hrNPos : 0 < r.toNat := Nat.pos_of_ne_zero fun h0 => hr0 (BitVec.eq_of_toNat_eq h0)
    have hrIntNe : r.toInt ≠ 0 := by
      rw [hrInt]; intro h0; have : r.toNat = 0 := Int.ofNat.inj h0; omega
    simp only [hr0, hrIntNe, ↓reduceIte]
    have hsubNat : (g - r).toNat = g.toNat - r.toNat :=
      BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hrLt))
    rw [bv64_toInt_of_lt_pow63 (g - r) (by omega), hsubNat, hrInt]
    exact Int.ofNat_sub (Nat.le_of_lt hrLt)

private abbrev eAccZero4 (acc : BitVec 64) (k : Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opMul (.imm 0) (.imm 8)) fun a0a =>
  Expr.let_ (opAdd (.var acc) (.var a0a.fst)) fun a0 =>
  Expr.store (t := i64) (.imm 0) (.var a0.fst)
  (Expr.let_ (opMul (.imm 1) (.imm 8)) fun a1a =>
  Expr.let_ (opAdd (.var acc) (.var a1a.fst)) fun a1 =>
  Expr.store (t := i64) (.imm 0) (.var a1.fst)
  (Expr.let_ (opMul (.imm 2) (.imm 8)) fun a2a =>
  Expr.let_ (opAdd (.var acc) (.var a2a.fst)) fun a2 =>
  Expr.store (t := i64) (.imm 0) (.var a2.fst)
  (Expr.let_ (opMul (.imm 3) (.imm 8)) fun a3a =>
  Expr.let_ (opAdd (.var acc) (.var a3a.fst)) fun a3 =>
  Expr.store (t := i64) (.imm 0) (.var a3.fst) k)))

private abbrev eAccFinModTail (acc gVal ok1 ok2 : BitVec 64)
    (cont : BitVec 64 → Expr Val Cont [i64]) : Expr Val Cont [i64] :=
  Expr.let_ (opCmp .eq (.var ok1) (.imm 0)) fun o1z =>
  Expr.jnz (.var o1z.fst) eDivRet0
  (Expr.let_ (opCmp .eq (.var ok2) (.imm 0)) fun o2z =>
  Expr.jnz (.var o2z.fst) eDivRet0
  (Expr.let_ (opMul (.imm 4) (.imm 8)) fun a4a =>
  Expr.let_ (opAdd (.var acc) (.var a4a.fst)) fun a4 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_finish_mod"
    (.var acc, .var gVal, .var a4.fst, ()) fun ok3 =>
  Expr.let_ (opCmp .eq (.var ok3.fst) (.imm 0)) fun o3z =>
  Expr.jnz (.var o3z.fst) eDivRet0
  (Expr.let_ (opMul (.imm 4) (.imm 8)) fun r4a =>
  Expr.let_ (opAdd (.var acc) (.var r4a.fst)) fun r4 =>
  Expr.load i64 (.var r4.fst) cont)))

private theorem wp_acc_zero4 {Γ : Env} {Q : Post [i64]} {X : XPost}
    {acc : BitVec 64} {as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont [i64]} (has4 : 4 ≤ as.length) (hm : (array64 acc as ⋆ R) m)
    (hk : ∀ sl0 m4, sl0.length = 4 → acc128Val sl0 0 = 0 →
      (array64 acc sl0 ⋆ array64 (acc + BitVec.ofNat 64 (8 * 4)) (as.drop 4) ⋆ R) m4 →
      wp Γ Q X k m4) :
    wp Γ Q X (eAccZero4 acc k) m := by
  dsimp only [eAccZero4, opMul, opAdd]
  sym =>
    fsteps
    · tactic =>
        rename_i m1 a1 a1Eq ha1 hm1 m2 a2 a2Eq ha2 hm2 m3 a3 a3Eq ha3 hm3 m4 a4 a4Eq ha4 hm4
        have ha4Eq : a4 = (((as.set 0 0#64).set 1 0#64).set 2 0#64).set 3 0#64 := by
          rw [a4Eq, a3Eq, a2Eq, a1Eq]
        have ⟨hz, hdrop⟩ := acc0_zero_val_drop as has4
        have hm4' : (array64 acc (a4.take 4) ⋆
            array64 (acc + BitVec.ofNat 64 (8 * 4)) (as.drop 4) ⋆ R) m4 := by
          rw [array64_split_at acc a4 4 (by omega)] at hm4
          rw [ha4Eq, hdrop, ← ha4Eq] at hm4; exact hm4
        exact hk (a4.take 4) m4 (by simp; omega) (ha4Eq ▸ hz) hm4'

private theorem wp_acc_mul_add_call {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    {acc wVal xVal : BitVec 64} {w x : Arg Val i64} (hw : w.val = wVal) (hx : x.val = xVal)
    {sl : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {k : BitVec 64 × PUnit → Expr Val Cont [i64]}
    (hsl : sl.length = 4) (hm : (array64 acc sl ⋆ R) m)
    (hk : ∀ ok sl' m', (ok = 0#64 ∨ ok = 1#64) → sl'.length = 4 → (array64 acc sl' ⋆ R) m' →
      (ok = 1#64 → acc128Val sl' 0 = acc128Val sl 0 + wVal.toInt * xVal.toInt) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
      (.var acc, w, x, ()) k) m := by
  apply wp_call_of_spec; apply hMulAdd
  exact ⟨sl, R, hsl, hm, fun ok sl' m' h1 h2 h3 h4 =>
    hk ok sl' m' h1 h2 h3 (by rw [← hw, ← hx]; exact h4)⟩

private theorem wp_acc_fin_mod_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {acc gVal ok1 ok2 : BitVec 64} {sl2 asRest : List (BitVec 64)}
    {R : Mem 64 → Prop} {m6 : Mem 64} {cont : BitVec 64 → Expr Val Cont [i64]}
    (hsl2 : sl2.length = 4) (hrest1 : 1 ≤ asRest.length)
    (hok1 : ok1 = 0#64 ∨ ok1 = 1#64) (hok2 : ok2 = 0#64 ∨ ok2 = 1#64)
    (hm6 : (array64 acc sl2 ⋆ array64 (acc + BitVec.ofNat 64 (8 * 4)) asRest ⋆ R) m6)
    (hFail : ∀ as' m', as'.length = 4 + asRest.length → (array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hCont : ∀ rVal as7 m7, ok1 = 1#64 → ok2 = 1#64 → as7.length = 4 + asRest.length →
      (array64 acc as7 ⋆ R) m7 →
      0 < gVal.toNat ∧ gVal.toNat < 2 ^ 63 ∧
      rVal.toInt = (acc128Val sl2 0).emod (Int.ofNat gVal.toNat) ∧ rVal.toNat < gVal.toNat →
      wp Γ Q X (cont rVal) m7) :
    wp Γ Q X (eAccFinModTail acc gVal ok1 ok2 cont) m6 := by
  have hm6Re : (array64 acc (sl2 ++ asRest) ⋆ R) m6 := by
    rw [array64_append, hsl2]; exact hm6
  dsimp only [eAccFinModTail, opCmp, opMul, opAdd, eDivRet0]
  refine wp_eq_imm_jnz (fun _ => hFail (sl2 ++ asRest) m6 (by simp [hsl2]) hm6Re) fun hne1 => ?_
  refine wp_eq_imm_jnz (fun _ => hFail (sl2 ++ asRest) m6 (by simp [hsl2]) hm6Re) fun hne2 => ?_
  have hok1E := bv64_eq1 hok1 hne1; have hok2E := bv64_eq1 hok2 hne2
  rcases asRest with _ | ⟨v4, tail⟩
  · simp at hrest1
  have hm6Sp : (array64 acc sl2 ⋆ cell64 (acc + 4#64 * 8#64) v4 ⋆
      (array64 (acc + 32#64 + 8#64) tail ⋆ R)) m6 := by
    change (array64 acc sl2 ⋆ array64 (acc + 32#64) (v4 :: tail) ⋆ R) m6 at hm6
    rw [array64] at hm6
    have h32 : (4#64 : BitVec 64) * 8#64 = 32#64 := rfl
    rw [h32]; clear hm6Re; exact dtf_sep_sp hm6
  clear hm6 hm6Re
  sym =>
    fsteps_nogrp
    · tactic =>
        apply wp_call_of_spec; apply hFinMod
        dsimp only [vals, Tup.map]; rw [arg_val_var, arg_val_var, arg_val_var]
        refine ⟨sl2, v4, array64 (acc + 32#64 + 8#64) tail ⋆ R, hsl2, hm6Sp, ?_⟩
        intro ok3 rVal m7 hok3 hm7 hmod
        let as7 := sl2 ++ rVal :: tail
        have has7Len : as7.length = 4 + (v4 :: tail).length := by simp [as7, hsl2]
        have hm7Re : (array64 acc as7 ⋆ R) m7 := by
          have h1 : (array64 acc sl2 ⋆ array64 (acc + BitVec.ofNat 64 (8 * 4)) (rVal :: tail) ⋆
              R) m7 := by
            have h32 : (4 : BitVec 64) * 8 = 32#64 := rfl
            rw [h32] at hm7
            change (array64 acc sl2 ⋆ (cell64 (acc + 32#64) rVal ⋆
              array64 (acc + 32#64 + 8#64) tail) ⋆ R) m7
            exact dtf_sep_jn hm7
          dsimp only [as7]; rw [array64_append, hsl2]; exact h1
        clear hm7
        refine wp_eq_imm_jnz (fun _ => hFail as7 m7 has7Len hm7Re) fun hne3 => ?_
        have hok3E := bv64_eq1 hok3 hne3
        have hrGet : as7[4]'(by omega) = rVal := by
          simp [as7, List.getElem_append_right (Nat.le_of_eq hsl2), hsl2]
        sym =>
          fsteps_nogrp
          · tactic =>
              rw [show as7[32 / 8]'(by omega) = rVal from hrGet]
              exact hCont rVal as7 m7 hok1E hok2E has7Len hm7Re (hmod hok3E)

/-! ## 2. Coefficient-Divisibility Loop Helper (`lia_dvdtight_fast_v_loop`) -/

private theorem lia_dvdtight_fast_v_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {facts acc : BitVec 64} {fs as : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {nVars stride idDvd idLe : Nat}
    {nVarsBv bDvdBv bLeBv tVal gVal : BitVec 64}
    {exitExpr : Expr Val Cont [i64]}
    (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536) (hstrEq : stride = nVars + 3)
    (has5 : 5 ≤ as.length)
    (hbdEq : bDvdBv.toNat = idDvd * stride) (hblEq : bLeBv.toNat = idLe * stride)
    (hbdBnd : idDvd * stride + stride ≤ fs.length)
    (hblBnd : idLe * stride + stride ≤ fs.length)
    (hbdLt : idDvd * stride < 2 ^ 58) (hblLt : idLe * stride < 2 ^ 58)
    (htNeMin : tVal ≠ 0x8000000000000000#64)
    (hm : (array64 facts fs ⋆ array64 acc as ⋆ R) m)
    (hFail : ∀ as' m', as'.length = as.length →
      (array64 facts fs ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hExit : ∀ asV mV, asV.length = as.length →
      (array64 facts fs ⋆ array64 acc asV ⋆ R) mV →
      (∀ u, u < nVars →
        Int.ofNat gVal.toNat ∣
          ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
            tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt)) →
      wp Γ Q X exitExpr mV) :
    wp Γ Q X
      (Expr.group (sig := [[i64]])
        (fun Jv =>
          Blocks.cons
            (fun pv =>
              Expr.let_ (opCmp .ult (.var pv.fst) (.var nVarsBv)) fun pc =>
              Expr.jnz (.var pc.fst)
                (eAccZero4 acc
                  (Expr.let_ (opAdd (.var bLeBv) (.imm 3)) fun fl1 =>
                  Expr.let_ (opAdd (.var fl1.fst) (.var pv.fst)) fun fl2 =>
                  Expr.let_ (opMul (.var fl2.fst) (.imm 8)) fun fl3 =>
                  Expr.let_ (opAdd (.var facts) (.var fl3.fst)) fun fl4 =>
                  Expr.load i64 (.var fl4.fst) fun ldL =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
                    (.var acc, .imm 1, .var ldL, ()) fun ok1 =>
                  Expr.let_ (opAdd (.var bDvdBv) (.imm 3)) fun fd1 =>
                  Expr.let_ (opAdd (.var fd1.fst) (.var pv.fst)) fun fd2 =>
                  Expr.let_ (opMul (.var fd2.fst) (.imm 8)) fun fd3 =>
                  Expr.let_ (opAdd (.var facts) (.var fd3.fst)) fun fd4 =>
                  Expr.load i64 (.var fd4.fst) fun ldD =>
                  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
                    (.var acc, .var (0#64 - tVal), .var ldD, ()) fun ok2 =>
                  eAccFinModTail acc gVal ok1.fst ok2.fst fun ldR =>
                  Expr.let_ (opCmp .ne (.var ldR) (.imm 0)) fun rnz =>
                  Expr.jnz (.var rnz.fst) eDivRet0
                  (Expr.let_ (opAdd (.var pv.fst) (.imm 1)) fun pv1 =>
                  Expr.jump Jv.fst (.var pv1.fst, ()))))
                exitExpr)
            Blocks.nil)
        fun Jv => Expr.jump Jv.fst (.imm 0, ())) m := by
  have hnegT : (0#64 - tVal).toInt = -tVal.toInt := bv64_neg_toInt tVal htNeMin
  let I_v : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v, ()⟩ mV =>
      ∃ asV : List (BitVec 64),
        asV.length = as.length ∧ (array64 facts fs ⋆ array64 acc asV ⋆ R) mV ∧
        v.toNat ≤ nVars ∧
        ∀ u, u < v.toNat →
          Int.ofNat gVal.toNat ∣
            ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
              tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt)
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v
    (fun Jv hJv => hJv (0#64, ()) m ⟨as, rfl, hm, Nat.zero_le _,
      fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro Jv ⟨v, ⟨⟩⟩ mV ⟨asV, hasVLen, hmV, hvLe, hVDvd⟩ hVRec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := v) (fun hvCond => ?_) (fun hvNot =>
    hExit asV mV hasVLen hmV (fun u hu => hVDvd u (by omega)))
  have hvLt : v.toNat < nVars := by omega
  have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
  have hlv : ((bLeBv + 3#64 + v) * 8#64).toNat / 8 = idLe * stride + 3 + v.toNat := by
    have h1 := bv64_add3_mul8_div8 bLeBv 3#64 v (by rw [hblEq, h3]; omega)
    rw [hblEq, h3] at h1; exact h1
  have hdv : ((bDvdBv + 3#64 + v) * 8#64).toNat / 8 = idDvd * stride + 3 + v.toNat := by
    have h1 := bv64_add3_mul8_div8 bDvdBv 3#64 v (by rw [hbdEq, h3]; omega)
    rw [hbdEq, h3] at h1; exact h1
  refine wp_acc_zero4 (as := asV) (R := array64 facts fs ⋆ R) (by omega) (dtf_sep_far_afr hmV) ?_
  intro sl0 m4 hsl0 hzero hm4
  dsimp only [opAdd, opMul]
  sym =>
    fsteps_nogrp
    · tactic =>
        refine wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsl0
          (R := array64 (acc + BitVec.ofNat 64 (8 * 4)) (asV.drop 4) ⋆ array64 facts fs ⋆ R)
          (dtf_sep_a4dfr_r hm4) ?_
        intro ok1 sl1 m5 hok1 hsl1 hm5 hval1
        sym =>
          fsteps_nogrp
          · tactic =>
              refine wp_acc_mul_add_call hMulAdd (arg_val_var _) (arg_val_var _) hsl1
                (R := array64 (acc + BitVec.ofNat 64 (8 * 4)) (asV.drop 4) ⋆ array64 facts fs ⋆ R)
                hm5 ?_
              intro ok2 sl2 m6 hok2 hsl2 hm6 hval2
              refine wp_acc_fin_mod_tail hFinMod (asRest := asV.drop 4) (R := array64 facts fs ⋆ R)
                hsl2 (by simp; omega) hok1 hok2 (dtf_sep_a4dfr_l hm6)
                (fun as' m' hal hm' =>
                  hFail as' m' (by simp at hal; omega) (dtf_sep_afr_far hm')) ?_
              intro rVal as7 m7 hok1E hok2E has7Len hm7 ⟨_, _, hmodEq, _⟩
              refine wp_ne_imm_jnz
                (fun _ => hFail as7 m7 (by simp at has7Len; omega) (dtf_sep_afr_far hm7))
                fun hr0 => ?_
              have hsum : acc128Val sl2 0 =
                  (fs.getD (idLe * stride + 3 + v.toNat) 0#64).toInt -
                    tVal.toInt * (fs.getD (idDvd * stride + 3 + v.toNat) 0#64).toInt := by
                have h1 := hval1 hok1E; have h2 := hval2 hok2E
                rw [hzero] at h1; rw [h2, h1, hnegT]
                have h1i : (1 : BitVec 64).toInt = 1 := rfl
                rw [h1i, Int.zero_add, Int.one_mul, Int.neg_mul,
                  show fs[((bLeBv + 3#64 + v) * 8#64).toNat / 8]'(by rw [hlv]; omega) =
                    fs.getD (idLe * stride + 3 + v.toNat) 0#64 from by
                      rw [getD0_eq_getElem _ _ (by omega)]; exact getElem_eq_idx64 fs _ _ hlv,
                  show fs[((bDvdBv + 3#64 + v) * 8#64).toNat / 8]'(by rw [hdv]; omega) =
                    fs.getD (idDvd * stride + 3 + v.toNat) 0#64 from by
                      rw [getD0_eq_getElem _ _ (by omega)]; exact getElem_eq_idx64 fs _ _ hdv]
                omega
              rw [hr0, hsum] at hmodEq
              have hdvdV := dvd_of_emod_zero hmodEq.symm
              have hv1 : (v + 1#64).toNat = v.toNat + 1 := bv64_add1_toNat v (by omega)
              refine hVRec (v + 1#64, ()) m7 (by dsimp only; omega)
                ⟨as7, by simp at has7Len; omega, dtf_sep_afr_far hm7, by omega, fun u hu => ?_⟩
              by_cases heq : u = v.toNat
              · rw [heq]; exact hdvdV
              · exact hVDvd u (by omega)

/-! ## 3. Copy-Loop + Constant-Tightening Tail (`lia_dvdtight_fast_const_tail`) -/

private abbrev eFastTightCopyLoop
    (mPtr facts nVarsBv nfBv dstBv bLeBv offNext : BitVec 64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]])
    (fun J2 =>
      Blocks.cons
        (fun pv2 =>
          Expr.let_ (opCmp .ult (.var pv2.fst) (.var nVarsBv)) fun pc =>
          Expr.jnz (.var pc.fst)
            (Expr.let_ (opAdd (.var dstBv) (.imm 3)) fun pd1 =>
            Expr.let_ (opAdd (.var pd1.fst) (.var pv2.fst)) fun pd2 =>
            Expr.let_ (opMul (.var pd2.fst) (.imm 8)) fun pd3 =>
            Expr.let_ (opAdd (.var facts) (.var pd3.fst)) fun pd4 =>
            Expr.let_ (opAdd (.var bLeBv) (.imm 3)) fun ps1 =>
            Expr.let_ (opAdd (.var ps1.fst) (.var pv2.fst)) fun ps2 =>
            Expr.let_ (opMul (.var ps2.fst) (.imm 8)) fun ps3 =>
            Expr.let_ (opAdd (.var facts) (.var ps3.fst)) fun ps4 =>
            Expr.load i64 (.var ps4.fst) fun ldV =>
            Expr.store (t := i64) (.var ldV) (.var pd4.fst)
            (Expr.let_ (opAdd (.var pv2.fst) (.imm 1)) fun pvN =>
            Expr.jump J2.fst (.var pvN.fst, ())))
            (Expr.let_ (opMul (.imm 1) (.imm 8)) fun pm1a =>
            Expr.let_ (opAdd (.var mPtr) (.var pm1a.fst)) fun pm1 =>
            Expr.let_ (opAdd (.var nfBv) (.imm 1)) fun pnf1 =>
            Expr.store (t := i64) (.var pnf1.fst) (.var pm1.fst)
            (Expr.let_ (opMul (.imm 6) (.imm 8)) fun pm6a =>
            Expr.let_ (opAdd (.var mPtr) (.var pm6a.fst)) fun pm6 =>
            Expr.store (t := i64) (.var offNext) (.var pm6.fst)
            (Expr.ret (.imm (t := i64) 1, ())))))
        Blocks.nil)
    fun J2 => Expr.jump J2.fst (.imm 0, ())

private theorem lia_dvdtight_fast_copy_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {mPtr facts : BitVec 64} {ms fs0 ff2 : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {nVars nFacts maxFacts stride idLe : Nat}
    {nVarsBv nfBv bLeBv dstBv offNext newC : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3)
    (hnfLt : nFacts < maxFacts) (hidLeLt : idLe < nFacts)
    (hfsLen : ff2.length = fs0.length) (hfs0Len : fs0.length = maxFacts * stride)
    (hnfBv : nfBv = ms.getD 1 0#64)
    (hblEq : bLeBv.toNat = idLe * stride) (hdstEq : dstBv.toNat = nFacts * stride)
    (hPre : ∀ idx, idx < nFacts →
      decodeFastFact ff2 nVars stride idx = decodeFastFact fs0 nVars stride idx)
    (hk0 : ff2.getD (nFacts * stride) 0#64 = 0#64)
    (hd0 : ff2.getD (nFacts * stride + 1) 0#64 = 0#64)
    (hc0 : ff2.getD (nFacts * stride + 2) 0#64 = newC)
    (hm : (array64 mPtr ms ⋆ array64 facts ff2 ⋆ R) m)
    (hDone : ∀ (ms' fs' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs0.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs0 nVars stride idx) →
      fs'.getD (nFacts * stride) 0#64 = 0#64 →
      fs'.getD (nFacts * stride + 1) 0#64 = 0#64 →
      fs'.getD (nFacts * stride + 2) 0#64 = newC →
      (∀ u, u < nVars → fs'.getD (nFacts * stride + 3 + u) 0#64 =
        fs0.getD (idLe * stride + 3 + u) 0#64) →
      Q (1#64, ()) m') :
    wp Γ Q X (eFastTightCopyLoop mPtr facts nVarsBv nfBv dstBv bLeBv offNext) m := by
  have hdstBnd : nFacts * stride + stride ≤ fs0.length := hfs0Len ▸ mul_step_le hnfLt
  have hblBnd : idLe * stride + stride ≤ fs0.length := hfs0Len ▸ mul_step_le (by omega)
  have hmaxLt : maxFacts * stride < 2 ^ 35 := by
    have := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega); omega
  let I_v2 : BitVec 64 × PUnit → Mem 64 → Prop :=
    fun ⟨v2, ()⟩ m2 =>
      ∃ fs2 : List (BitVec 64),
        fs2.length = fs0.length ∧ (array64 mPtr ms ⋆ array64 facts fs2 ⋆ R) m2 ∧
        v2.toNat ≤ nVars ∧
        (∀ idx, idx < nFacts →
          decodeFastFact fs2 nVars stride idx = decodeFastFact fs0 nVars stride idx) ∧
        fs2.getD (nFacts * stride) 0#64 = 0#64 ∧
        fs2.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
        fs2.getD (nFacts * stride + 2) 0#64 = newC ∧
        ∀ u, u < v2.toNat →
          fs2.getD (nFacts * stride + 3 + u) 0#64 = fs0.getD (idLe * stride + 3 + u) 0#64
  refine wp_while_record_mem id (fun p => nVars - p.1.toNat) I_v2
    (fun J2 hJ2 => hJ2 (0#64, ()) m
      ⟨ff2, hfsLen, hm, Nat.zero_le _, hPre, hk0, hd0, hc0,
        fun _ hu => absurd hu (Nat.not_lt_zero _)⟩) ?_
  rintro J2 ⟨v2, ⟨⟩⟩ m2 ⟨fs2, hfs2Len, hm2, hv2Le, h2Pre, h2k, h2d, h2c, h2cp⟩ h2Rec
  dsimp only [Blocks.get, id_eq]
  refine wp_ult_jnz (a := v2) (fun hv2Cond => ?_) (fun hv2Not => ?_)
  · have hv2Lt : v2.toNat < nVars := by omega
    have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
    have hbl2 : ((bLeBv + 3#64 + v2) * 8#64).toNat / 8 = idLe * stride + 3 + v2.toNat := by
      have h1 := bv64_add3_mul8_div8 bLeBv 3#64 v2 (by rw [hblEq, h3]; omega)
      rw [hblEq, h3] at h1; exact h1
    have hdt2 : ((dstBv + 3#64 + v2) * 8#64).toNat / 8 = nFacts * stride + 3 + v2.toNat := by
      have h1 := bv64_add3_mul8_div8 dstBv 3#64 v2 (by rw [hdstEq, h3]; omega)
      rw [hdstEq, h3] at h1; exact h1
    have hv21 : (v2 + 1).toNat = v2.toNat + 1 := bv64_add1_toNat v2 (by omega)
    dsimp only [opAdd, opMul]
    sym =>
      fsteps
      · tactic => exact Nat.sub_lt_sub_left hv2Lt (hv21 ▸ Nat.lt_succ_self _)
      · tactic =>
          rename_i m' fs' fs'Eq hfs' hm'
          have hsrcEq : fs2[idLe * stride + 3 + v2.toNat]'(by omega) =
              fs0.getD (idLe * stride + 3 + v2.toNat) 0#64 := by
            have hget := congrArg (fun f => f.coeffs[v2.toNat]?) (h2Pre idLe hidLeLt)
            have hint : (fs2.getD (idLe * stride + 3 + v2.toNat) 0#64).toInt =
                (fs0.getD (idLe * stride + 3 + v2.toNat) 0#64).toInt := by
              simpa [decodeFastFact, hv2Lt] using hget
            rw [← BitVec.eq_of_toInt_eq hint, getD0_eq_getElem _ _ (by omega)]
          have hfs'Eq : fs' = fs2.set (nFacts * stride + 3 + v2.toNat)
              (fs0.getD (idLe * stride + 3 + v2.toNat) 0#64) := by
            rw [fs'Eq, hdt2]; congr 1; simp only [hbl2]; exact hsrcEq
          refine ⟨fs', by omega, dtf_sep_r3 hm', by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro idx hidx
            rw [hfs'Eq, decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (by omega) idx hidx]
            exact h2Pre idx hidx
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by omega)]; exact h2k
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by omega)]; exact h2d
          · rw [hfs'Eq, getD0_set_ne _ _ _ _ (by omega)]; exact h2c
          · intro u hu; rw [hfs'Eq]
            by_cases heq : u = v2.toNat
            · rw [heq, getD0_set_self _ _ _ (by omega)]
            · rw [getD0_set_ne _ _ _ _ (by omega)]; exact h2cp u (by omega)
  · have hv2Eq : v2.toNat = nVars := by omega
    dsimp only [opAdd, opMul]
    sym =>
      fsteps
      · tactic =>
          rename_i mm1 mp1 mp1Eq hmp1 hmm1 mm2 mp2 mp2Eq hmp2 hmm2
          exact hDone mp2 fs2 mm2 (by omega) hfs2Len (dtf_sep_r3 hmm2) (by rw [mp2Eq, mp1Eq, hnfBv])
            h2Pre h2k h2d h2c (fun u hu => h2cp u (by omega))

private abbrev eFastTightFinTail
    (mPtr facts acc nVarsBv nfBv strBv bLeBv dlt offNext : BitVec 64) : Expr Val Cont [i64] :=
  eAccZero4 acc
  (Expr.let_ (opAdd (.var bLeBv) (.imm 2)) fun cl1 =>
  Expr.let_ (opMul (.var cl1.fst) (.imm 8)) fun cl2 =>
  Expr.let_ (opAdd (.var facts) (.var cl2.fst)) fun cl3 =>
  Expr.load i64 (.var cl3.fst) fun ldCL2 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
    (.var acc, .imm 1, .var ldCL2, ()) fun oks1 =>
  Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
    (.var acc, .imm 1, .var dlt, ()) fun oks2 =>
  Expr.let_ (opCmp .eq (.var oks1.fst) (.imm 0)) fun s1z =>
  Expr.jnz (.var s1z.fst) eDivRet0
  (Expr.let_ (opCmp .eq (.var oks2.fst) (.imm 0)) fun s2z =>
  Expr.jnz (.var s2z.fst) eDivRet0
  (Expr.let_ (opMul (.var nfBv) (.var strBv)) fun dst =>
  Expr.let_ (opMul (.var dst.fst) (.imm 8)) fun dp1 =>
  Expr.let_ (opAdd (.var facts) (.var dp1.fst)) fun dp2 =>
  Expr.let_ (opMul (.imm 2) (.imm 8)) fun dp3 =>
  Expr.let_ (opAdd (.var dp2.fst) (.var dp3.fst)) fun dp4 =>
  Expr.call (as := [i64, i64]) (bs := [i64]) "lia_acc128_finish"
    (.var acc, .var dp4.fst, ()) fun oks3 =>
  Expr.let_ (opCmp .eq (.var oks3.fst) (.imm 0)) fun s3z =>
  Expr.jnz (.var s3z.fst) eDivRet0
  (Expr.let_ (opMul (.var dst.fst) (.imm 8)) fun f0a =>
  Expr.let_ (opAdd (.var facts) (.var f0a.fst)) fun f0 =>
  Expr.store (t := i64) (.imm 0) (.var f0.fst)
  (Expr.let_ (opAdd (.var dst.fst) (.imm 1)) fun f1a =>
  Expr.let_ (opMul (.var f1a.fst) (.imm 8)) fun f1b =>
  Expr.let_ (opAdd (.var facts) (.var f1b.fst)) fun f1 =>
  Expr.store (t := i64) (.imm 0) (.var f1.fst)
  (eFastTightCopyLoop mPtr facts nVarsBv nfBv dst.fst bLeBv offNext))))))

private theorem lia_dvdtight_fast_fin_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    {mPtr facts acc : BitVec 64} {ms fs as7 : List (BitVec 64)} {R : Mem 64 → Prop} {m7 : Mem 64}
    {nVars nFacts maxFacts stride idDvd idLe : Nat}
    {nVarsBv nfBv strBv bLeBv tVal gVal rVal dlt offNext : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3) (hstrBv : strBv.toNat = stride)
    (hnfLt : nFacts < maxFacts) (hidDvdLt : idDvd < nFacts) (hidLeLt : idLe < nFacts)
    (hfsLen : fs.length = maxFacts * stride) (has5 : 5 ≤ as7.length)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hblEq : bLeBv.toNat = idLe * stride)
    (hgPos : 0 < gVal.toNat) (hgLt63 : gVal.toNat < 2 ^ 63) (hrLtG : rVal.toNat < gVal.toNat)
    (hdlt : dlt = if rVal = 0#64 then 0#64 else gVal - rVal)
    (hrModEq : rVal.toInt = ((fs.getD (idLe * stride + 2) 0#64).toInt -
      tVal.toInt * (fs.getD (idDvd * stride + 2) 0#64).toInt).emod (Int.ofNat gVal.toNat))
    (hDvdKind : fs.getD (idDvd * stride) 0#64 = 2#64)
    (hLeKind : fs.getD (idLe * stride) 0#64 = 0#64)
    (hgd : Int.ofNat gVal.toNat ∣ Int.ofNat (fs.getD (idDvd * stride + 1) 0#64).toNat)
    (hVDvd : ∀ u, u < nVars →
      Int.ofNat gVal.toNat ∣
        ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
          tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt))
    (hm7 : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as7 ⋆ R) m7)
    (hFail : ∀ fs' as' m', fs'.length = fs.length → as'.length = as7.length →
      (array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' as' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length → as'.length = as7.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx) →
      (∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X (eFastTightFinTail mPtr facts acc nVarsBv nfBv strBv bLeBv dlt offNext) m7 := by
  have ⟨hdstEq, hdstBnd, hd0, hd1, _⟩ :=
    fast_slot_mul_props nfBv strBv nVars nFacts maxFacts stride fs.length
      hnvLe hmfLe hstrEq hnfLt hfsLen hnfVal hstrBv
  have hblBnd : idLe * stride + stride ≤ fs.length := hfsLen ▸ mul_step_le (by omega)
  have hmaxLt : maxFacts * stride < 2 ^ 35 := by
    have := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega); omega
  have hlc : ((bLeBv + 2#64) * 8#64).toNat / 8 = idLe * stride + 2 :=
    (bv_mul8_div8 hblEq (by omega)).2.2.2
  refine wp_acc_zero4 (as := as7) (R := array64 mPtr ms ⋆ array64 facts fs ⋆ R)
    (by omega) (dtf_sep_mfa_amfr hm7) ?_
  intro sl0 m4 hsl0 hzero2 hm4
  dsimp only [opAdd, opMul, opCmp, eDivRet0]
  sym =>
    fsteps_nogrp
    · tactic =>
        refine wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsl0
          (R := array64 (acc + BitVec.ofNat 64 (8 * 4)) (as7.drop 4) ⋆
            array64 mPtr ms ⋆ array64 facts fs ⋆ R) (dtf_sep_a4dmfr_r hm4) ?_
        intro oks1 sll1 m8 hoks1 hsll1 hm8 hvals1
        refine wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsll1
          (R := array64 (acc + BitVec.ofNat 64 (8 * 4)) (as7.drop 4) ⋆
            array64 mPtr ms ⋆ array64 facts fs ⋆ R) hm8 ?_
        intro oks2 sll2 m9 hoks2 hsll2 hm9 hvals2
        let as9 := sll2 ++ as7.drop 4
        have has9Len : as9.length = as7.length := by simp [as9, hsll2]; omega
        have hm9Re : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc as9 ⋆ R) m9 := by
          have h1 : (array64 acc as9 ⋆ (array64 mPtr ms ⋆ array64 facts fs ⋆ R)) m9 := by
            dsimp only [as9]; rw [array64_append, hsll2]; exact dtf_sep_a4dmfr_jn hm9
          clear hm9; exact dtf_sep_amfr_mfa h1
        refine wp_eq_imm_jnz (fun _ => hFail fs as9 m9 rfl has9Len hm9Re) fun hne1 => ?_
        refine wp_eq_imm_jnz (fun _ => hFail fs as9 m9 rfl has9Len hm9Re) fun hne2 => ?_
        have hoks1E := bv64_eq1 hoks1 hne1; have hoks2E := bv64_eq1 hoks2 hne2
        have hdst2Addr : facts + (nfBv * strBv) * (8 : BitVec 64) +
            (2 : BitVec 64) * (8 : BitVec 64) =
            facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2)) := by
          rw [BitVec.add_assoc]; congr 1
          have h1 := addr_mul8_add 0#64 (nFacts * stride) 2#64 2 (by omega) rfl (by decide)
          have h2 : (nfBv * strBv) * (8 : BitVec 64) = BitVec.ofNat 64 (8 * (nFacts * stride)) := by
            simpa [BitVec.zero_add] using addr_mul8 0#64 (nfBv * strBv) (nFacts * stride) hdstEq
          rw [h2]; simpa [BitVec.zero_add] using h1
        have hm9Fin : (array64 acc sll2 ⋆
            cell64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2)))
              (fs[nFacts * stride + 2]'(by omega)) ⋆
            (array64 facts (fs.take (nFacts * stride + 2)) ⋆
              array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + 1)))
                (fs.drop (nFacts * stride + 2 + 1)) ⋆
              array64 (acc + BitVec.ofNat 64 (8 * 4)) (as7.drop 4) ⋆
              array64 mPtr ms ⋆ R)) m9 := by
          rw [array64_cell_out facts fs (nFacts * stride + 2) (by omega)] at hm9
          clear hm9Re; exact dtf_sep_fin_sp hm9
        clear hm9 hm9Re
        sym =>
          fsteps_nogrp
          · tactic =>
              apply wp_call_of_spec; apply hFin
              dsimp only [vals, Tup.map]; rw [arg_val_var, arg_val_var]
              dsimp only [liaAcc128FinishSpec]; rw [hdst2Addr]
              refine ⟨sll2, fs[nFacts * stride + 2]'(by omega), _, hsll2, hm9Fin, ?_⟩
              intro oks3 newC m10 hoks3 hm10 hnewC
              let fs10 := fs.set (nFacts * stride + 2) newC
              have hfs10Len : fs10.length = fs.length := by simp [fs10]
              have hm10Re : (array64 mPtr ms ⋆ array64 facts fs10 ⋆ array64 acc as9 ⋆ R) m10 := by
                have h1 : ((cell64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2))) newC ⋆
                    (array64 facts (fs.take (nFacts * stride + 2)) ⋆
                      array64 (facts + BitVec.ofNat 64 (8 * (nFacts * stride + 2 + 1)))
                        (fs.drop (nFacts * stride + 2 + 1)))) ⋆
                    array64 acc as9 ⋆ (array64 mPtr ms ⋆ R)) m10 := by
                  dsimp only [as9]; rw [array64_append, hsll2]; exact dtf_sep_fin_jn hm10
                rw [array64_cell_in facts fs (nFacts * stride + 2) newC (by omega)] at h1
                clear hm10; exact dtf_sep_famr_mfa h1
              clear hm10
              refine wp_eq_imm_jnz (fun _ => hFail fs10 as9 m10 hfs10Len has9Len hm10Re)
                fun hne3 => ?_
              have hoks3E := bv64_eq1 hoks3 hne3
              sym =>
                fsteps_nogrp
                · tactic =>
                    rename_i mf1 ff1 ff1Eq hff1 hmf1 mf2 ff2 ff2Eq hff2 hmf2
                    have hnewCInt : newC.toInt =
                        (fs.getD (idLe * stride + 2) 0#64).toInt +
                          let r := ((fs.getD (idLe * stride + 2) 0#64).toInt -
                            tVal.toInt * (fs.getD (idDvd * stride + 2) 0#64).toInt).emod
                            (Int.ofNat gVal.toNat)
                          if r = 0 then 0 else Int.ofNat gVal.toNat - r := by
                      have h1 := hvals1 hoks1E; have h2 := hvals2 hoks2E; have h3 := hnewC hoks3E
                      rw [hzero2] at h1; rw [h3, h2, h1]
                      have h1i : (1 : BitVec 64).toInt = 1 := rfl
                      rw [h1i, Int.zero_add, Int.one_mul, Int.one_mul,
                        show fs[((bLeBv + 2#64) * 8#64).toNat / 8]'(by rw [hlc]; omega) =
                          fs.getD (idLe * stride + 2) 0#64 from by
                            rw [getD0_eq_getElem _ _ (by omega)]; exact getElem_eq_idx64 fs _ _ hlc,
                        hdlt, bv64_delta_toInt rVal gVal hgLt63 hrLtG, hrModEq]
                    have hff2Eq : ff2 = ((fs.set (nFacts * stride + 2) newC).set
                        (nFacts * stride) 0#64).set (nFacts * stride + 1) 0#64 := by
                      rw [ff2Eq, ff1Eq, hd0, hd1]
                    have hff2Pre : ∀ idx, idx < nFacts →
                        decodeFastFact ff2 nVars stride idx = decodeFastFact fs nVars stride idx :=
                      fun idx hidx => by
                        rw [hff2Eq,
                          decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq
                            (Nat.le_add_right _ 1) idx hidx,
                          decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq (Nat.le_refl _) idx hidx,
                          decodeFastFact_set_ge _ _ _ nFacts _ _ hstrEq
                            (Nat.le_add_right _ 2) idx hidx]
                    have hff2Hdr : ff2.getD (nFacts * stride) 0#64 = 0#64 ∧
                        ff2.getD (nFacts * stride + 1) 0#64 = 0#64 ∧
                        ff2.getD (nFacts * stride + 2) 0#64 = newC := by
                      rw [hff2Eq]
                      exact ⟨by rw [getD0_set_ne _ _ _ _ (by omega),
                          getD0_set_self _ _ _ (by simp only [List.length_set]; omega)],
                        getD0_set_self _ _ _ (by simp; omega),
                        by rw [getD0_set_ne _ _ _ _ (by omega), getD0_set_ne _ _ _ _ (by omega),
                             getD0_set_self _ _ _ (by omega)]⟩
                    refine lia_dvdtight_fast_copy_loop (R := array64 acc as9 ⋆ R) (fs0 := fs)
                      (ff2 := ff2) (dstBv := nfBv * strBv) (newC := newC)
                      hmsLen hnvEq hnvLe hmfLe hstrEq hnfLt hidLeLt (by omega) hfsLen
                      hnfBv hblEq hdstEq hff2Pre hff2Hdr.1 hff2Hdr.2.1 hff2Hdr.2.2
                      (dtf_sep_m_f_ar hmf2) ?_
                    intro ms' fs' m' hms'Len hfs'Len hm' hms'Eq h2Pre h2k h2d h2c h2cp
                    refine hOk ms' fs' as9 m' hms'Len hfs'Len has9Len
                      (dtf_sep_mfar_mfa hm') hms'Eq h2Pre (fun ctx hAll => ?_)
                    refine (GrindScalarCoeff.i64 nVars 0 0 stride).dvdtight_rule_holds ctx fs fs'
                      idDvd idLe nFacts tVal.toInt (Int.ofNat gVal.toNat) (Int.ofNat_lt.mpr hgPos)
                      (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
                          rw [hDvdKind]; rfl)
                      (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [hLeKind]; rfl)
                      (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; rw [h2k]; rfl)
                      (hAll idDvd hidDvdLt) (hAll idLe hidLeLt)
                      (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only; exact hgd)
                      (fun u hu => by
                        have hu' : u < nVars := hu
                        unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_range hu', Option.map_some, Option.getD_some]
                        exact congrArg BitVec.toInt (h2cp u hu'))
                      (fun u hu => by
                        have hu' : u < nVars := hu
                        unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                          List.getElem?_range hu', Option.map_some, Option.getD_some]
                        exact hVDvd u hu')
                      (by unfold GrindScalarCoeff.i64 decodeFastFact; dsimp only
                          rw [h2c]; exact hnewCInt)

private theorem lia_dvdtight_fast_const_tail {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec)
    {mPtr facts acc : BitVec 64} {ms fs asV : List (BitVec 64)} {R : Mem 64 → Prop} {mV : Mem 64}
    {nVars nFacts maxFacts stride idDvd idLe : Nat}
    {nVarsBv nfBv strBv bDvdBv bLeBv tVal gVal offNext : BitVec 64}
    (hmsLen : ms.length = 8) (hnvEq : nVarsBv.toNat = nVars) (hnvLe : nVars ≤ 65536)
    (hmfLe : maxFacts ≤ 65536) (hstrEq : stride = nVars + 3) (hstrBv : strBv.toNat = stride)
    (hnfLt : nFacts < maxFacts) (hidDvdLt : idDvd < nFacts) (hidLeLt : idLe < nFacts)
    (hfsLen : fs.length = maxFacts * stride) (has5 : 5 ≤ asV.length)
    (hnfBv : nfBv = ms.getD 1 0#64) (hnfVal : nfBv.toNat = nFacts)
    (hbdEq : bDvdBv.toNat = idDvd * stride) (hblEq : bLeBv.toNat = idLe * stride)
    (htNeMin : tVal ≠ 0x8000000000000000#64) (hgPos : 0 < gVal.toNat) (hgLt63 : gVal.toNat < 2 ^ 63)
    (hDvdKind : fs.getD (idDvd * stride) 0#64 = 2#64)
    (hLeKind : fs.getD (idLe * stride) 0#64 = 0#64)
    (hgd : Int.ofNat gVal.toNat ∣ Int.ofNat (fs.getD (idDvd * stride + 1) 0#64).toNat)
    (hVDvd : ∀ u, u < nVars →
      Int.ofNat gVal.toNat ∣
        ((fs.getD (idLe * stride + 3 + u) 0#64).toInt -
          tVal.toInt * (fs.getD (idDvd * stride + 3 + u) 0#64).toInt))
    (hmV : (array64 mPtr ms ⋆ array64 facts fs ⋆ array64 acc asV ⋆ R) mV)
    (hFail : ∀ fs' as' m', fs'.length = fs.length → as'.length = asV.length →
      (array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' → Q (0#64, ()) m')
    (hOk : ∀ (ms' fs' as' : List (BitVec 64)) (m' : Mem 64),
      ms'.length = 8 → fs'.length = fs.length → as'.length = asV.length →
      (array64 mPtr ms' ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      ms' = (ms.set 1 (ms.getD 1 0#64 + 1#64)).set 6 offNext →
      (∀ idx, idx < nFacts →
        decodeFastFact fs' nVars stride idx = decodeFastFact fs nVars stride idx) →
      (∀ ctx, (∀ idx, idx < nFacts → (decodeFastFact fs nVars stride idx).holds ctx) →
        (decodeFastFact fs' nVars stride nFacts).holds ctx) →
      Q (1#64, ()) m') :
    wp Γ Q X
      (eAccZero4 acc
        (Expr.let_ (opAdd (.var bLeBv) (.imm 2)) fun fl1 =>
        Expr.let_ (opMul (.var fl1.fst) (.imm 8)) fun fl2 =>
        Expr.let_ (opAdd (.var facts) (.var fl2.fst)) fun fl3 =>
        Expr.load i64 (.var fl3.fst) fun ldCL =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
          (.var acc, .imm 1, .var ldCL, ()) fun okc1 =>
        Expr.let_ (opAdd (.var bDvdBv) (.imm 2)) fun fd1 =>
        Expr.let_ (opMul (.var fd1.fst) (.imm 8)) fun fd2 =>
        Expr.let_ (opAdd (.var facts) (.var fd2.fst)) fun fd3 =>
        Expr.load i64 (.var fd3.fst) fun ldCD =>
        Expr.call (as := [i64, i64, i64]) (bs := [i64]) "lia_acc128_mul_add"
          (.var acc, .var (0#64 - tVal), .var ldCD, ()) fun okc2 =>
        eAccFinModTail acc gVal okc1.fst okc2.fst fun ldR =>
        Expr.group (sig := [[i64]])
          (fun _ =>
            Blocks.cons
              (fun pDlt =>
                eFastTightFinTail mPtr facts acc nVarsBv nfBv strBv bLeBv pDlt.fst offNext)
              Blocks.nil)
          fun Jd =>
            Expr.let_ (opCmp .eq (.var ldR) (.imm 0)) fun rz =>
            Expr.jnz (.var rz.fst) (Expr.jump Jd.fst (.imm 0, ()))
              (Expr.let_ { sig := [i64, i64], code := OpCode.sub i64, args :=
                (.var gVal, .var ldR, ()) } fun gr =>
              Expr.jump Jd.fst (.var gr.fst, ())))) mV := by
  have hnegT : (0#64 - tVal).toInt = -tVal.toInt := bv64_neg_toInt tVal htNeMin
  have hbdBnd : idDvd * stride + stride ≤ fs.length := hfsLen ▸ mul_step_le (by omega)
  have hblBnd : idLe * stride + stride ≤ fs.length := hfsLen ▸ mul_step_le (by omega)
  have hmaxLt : maxFacts * stride < 2 ^ 35 := by
    have := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega); omega
  have hlc : ((bLeBv + 2#64) * 8#64).toNat / 8 = idLe * stride + 2 :=
    (bv_mul8_div8 hblEq (by omega)).2.2.2
  have hdc : ((bDvdBv + 2#64) * 8#64).toNat / 8 = idDvd * stride + 2 :=
    (bv_mul8_div8 hbdEq (by omega)).2.2.2
  refine wp_acc_zero4 (as := asV) (R := array64 mPtr ms ⋆ array64 facts fs ⋆ R)
    (by omega) (dtf_sep_mfa_amfr hmV) ?_
  intro sl0 m4 hsl0 hzero hm4
  dsimp only [opAdd, opMul]
  sym =>
    fsteps_nogrp
    · tactic =>
        refine wp_acc_mul_add_call hMulAdd (arg_val_imm _) (arg_val_var _) hsl0
          (R := array64 (acc + BitVec.ofNat 64 (8 * 4)) (asV.drop 4) ⋆
            array64 mPtr ms ⋆ array64 facts fs ⋆ R) (dtf_sep_a4dmfr_r hm4) ?_
        intro okc1 sl1 m5 hokc1 hsl1 hm5 hval1
        sym =>
          fsteps_nogrp
          · tactic =>
              refine wp_acc_mul_add_call hMulAdd (arg_val_var _) (arg_val_var _) hsl1
                (R := array64 (acc + BitVec.ofNat 64 (8 * 4)) (asV.drop 4) ⋆
                  array64 mPtr ms ⋆ array64 facts fs ⋆ R) hm5 ?_
              intro okc2 sl2 m6 hokc2 hsl2 hm6 hval2
              refine wp_acc_fin_mod_tail hFinMod (asRest := asV.drop 4)
                (R := array64 mPtr ms ⋆ array64 facts fs ⋆ R)
                hsl2 (by simp; omega) hokc1 hokc2 (dtf_sep_a4dmfr_l hm6)
                (fun as' m' hal hm' => hFail fs as' m' rfl (by simp at hal; omega)
                  (dtf_sep_amfr_mfa hm'))
                ?_
              intro rVal as7 m7 hokc1E hokc2E has7Len hm7 ⟨_, _, hrModEq, hrLtG⟩
              have hcSum : acc128Val sl2 0 =
                  (fs.getD (idLe * stride + 2) 0#64).toInt -
                    tVal.toInt * (fs.getD (idDvd * stride + 2) 0#64).toInt := by
                have h1 := hval1 hokc1E; have h2 := hval2 hokc2E
                rw [hzero] at h1; rw [h2, h1, hnegT]
                have h1i : (1 : BitVec 64).toInt = 1 := rfl
                rw [h1i, Int.zero_add, Int.one_mul, Int.neg_mul,
                  show fs[((bLeBv + 2#64) * 8#64).toNat / 8]'(by rw [hlc]; omega) =
                    fs.getD (idLe * stride + 2) 0#64 from by
                      rw [getD0_eq_getElem _ _ (by omega)]; exact getElem_eq_idx64 fs _ _ hlc,
                  show fs[((bDvdBv + 2#64) * 8#64).toNat / 8]'(by rw [hdc]; omega) =
                    fs.getD (idDvd * stride + 2) 0#64 from by
                      rw [getD0_eq_getElem _ _ (by omega)]; exact getElem_eq_idx64 fs _ _ hdc]
                omega
              rw [hcSum] at hrModEq
              have has7Len' : as7.length = asV.length := by simp at has7Len; omega
              refine wp_join_tup _ _ (fun ⟨dlt, ()⟩ mD => mD = m7 ∧
                dlt = if rVal = 0#64 then 0#64 else gVal - rVal) ?_ ?_
              · rintro ⟨dlt, ⟨⟩⟩ mD ⟨rfl, hdlt⟩
                exact lia_dvdtight_fast_fin_tail hMulAdd hFin (as7 := as7) hmsLen hnvEq hnvLe hmfLe
                  hstrEq hstrBv hnfLt hidDvdLt hidLeLt hfsLen (by omega) hnfBv hnfVal
                  hblEq hgPos hgLt63 hrLtG hdlt hrModEq hDvdKind hLeKind hgd hVDvd
                  (by clear hmV; exact dtf_sep_amfr_mfa hm7)
                  (fun fs' as' m' hfl hal hm' => hFail fs' as' m' hfl (by omega) hm')
                  (fun ms' fs' as' m' hml hfl hal hm' hmE hp hh =>
                    hOk ms' fs' as' m' hml hfl (by omega) hm' hmE hp hh)
              · intro Jd hJd
                exact wp_eq_imm_jnz
                  (fun h0 => hJd (0#64, ()) m7 ⟨rfl, by rw [show rVal = 0#64 from h0]; rfl⟩)
                  (fun hne => hJd (gVal - rVal, ()) m7
                    ⟨rfl, (ite_eq_right (fun h => absurd h hne)).symm⟩)

/-! ## 4. `lia_dvdtight_fast_wp` -/

/-- WP soundness of `lia_dvdtight_fast`. -/
public theorem lia_dvdtight_fast_wp (Γ : Env)
    (hMulAdd : Γ.Has "lia_acc128_mul_add" liaAcc128MulAddSpec)
    (hFin : Γ.Has "lia_acc128_finish" liaAcc128FinishSpec)
    (hFinMod : Γ.Has "lia_acc128_finish_mod" liaAcc128FinishModSpec) :
    ∀ xs m Q X, liaStepFastAccSpec xs m Q X → Func.wp Γ lia_dvdtight_fast_body xs m Q X := by
  rintro ⟨cert, cwords, mPtr, facts, acc, ⟨⟩⟩ m Q X
    ⟨cs, ms, fs, as, R, hcwords, hcsLt, hmsLen, hnvLe, hmfLe, hmfPos, hnfLe,
      hstrEq, hfsLen, hasLen, hoffLe, hm, hQ⟩
  let nVars := (ms.getD 0 0#64).toNat; let nFacts := (ms.getD 1 0#64).toNat
  let maxFacts := (ms.getD 2 0#64).toNat; let stride := (ms.getD 5 0#64).toNat
  let off0 := (ms.getD 6 0#64).toNat
  have ⟨hms0, _, hms1, hms2, _, _, hms5, hms6, _⟩ := fast_meta_idx ms hmsLen
  have has5 : 5 ≤ as.length := by omega
  have hFail0 : ∀ (fs' as' : List (BitVec 64)) (m' : Mem 64),
      fs'.length = fs.length → as'.length = as.length →
      (array64 cert cs ⋆ array64 mPtr ms ⋆ array64 facts fs' ⋆ array64 acc as' ⋆ R) m' →
      Q (0#64, ()) m' :=
    fun fs' as' m' hfl hal hm' =>
      hQ 0#64 ms fs' as' m' (Or.inl rfl) hmsLen hfl hal hm' (fun h => absurd h (by decide))
  unfold Func.wp lia_dvdtight_fast_body
  sym =>
    fsteps_nogrp
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic => exact hFail0 fs as m rfl rfl hm
    · tactic =>
        rename_i hcNf hcOff hcIdD hcIdL hcT hcG0
        have hnfLt : nFacts < maxFacts := by
          rw [hms1, hms2] at hcNf; dsimp only [nFacts, maxFacts]; omega
        have hoffLt58 : off0 < 2 ^ 58 := Nat.lt_of_le_of_lt hoffLe hcsLt
        have hoff4 : off0 + 4 ≤ cs.length := by
          have h4 : BitVec.toNat (4 : BitVec 64) = 4 := rfl
          rw [hms6, hcwords, h4, Nat.mod_eq_of_lt (show off0 + 4 < 2 ^ 64 by omega)] at hcOff
          omega
        have ho0 : off0 < cs.length := by omega
        have ho1 : off0 + 1 < cs.length := by omega
        have ho2 : off0 + 2 < cs.length := by omega
        have ho3 : off0 + 3 < cs.length := by omega
        let idDvd := cs[off0]'ho0; let idLe := cs[off0 + 1]'ho1
        let tVal := cs[off0 + 2]'ho2; let gVal := cs[off0 + 3]'ho3
        have ⟨hc80, hcr0, hc81, hc82⟩ := bv_mul8_div8 (x := ms.getD 6 0#64) rfl hoffLt58
        have hc83 : ((ms.getD 6 0#64 + 3#64) * 8#64).toNat / 8 = off0 + 3 :=
          bv64_add_k_mul8_div8 _ 3 (by omega)
        have hcr1 := nat_add_k_mul8_div8 (ms.getD 6 0#64).toNat 1 (by omega)
        have hcr2 := nat_add_k_mul8_div8 (ms.getD 6 0#64).toNat 2 (by omega)
        have hcr3 := nat_add_k_mul8_div8 (ms.getD 6 0#64).toNat 3 (by omega)
        have hidDvdLt : idDvd.toNat < nFacts := by
          simp only [hms6, hcr0, hms1] at hcIdD; dsimp only [idDvd, nFacts, off0] at hcIdD ⊢; omega
        have hidLeLt : idLe.toNat < nFacts := by
          simp only [hms6, hcr1, hms1] at hcIdL; dsimp only [idLe, nFacts, off0] at hcIdL ⊢; omega
        have htNeMin : tVal ≠ 0x8000000000000000#64 := by
          simp only [hms6, hcr2] at hcT; exact hcT
        have hgPos : 0 < gVal.toNat := by
          simp only [hms6, hcr3] at hcG0
          exact Nat.pos_of_ne_zero fun h0 => hcG0 (BitVec.eq_of_toNat_eq h0)
        have hgLt63 : gVal.toNat < 2 ^ 63 := by
          simp only [hms6, hcr3] at hc
          have hm' : BitVec.toNat (9223372036854775808 : BitVec 64) = 2 ^ 63 := by decide
          rw [hm'] at hc; exact Nat.lt_of_not_le hc
        clear hcNf hcIdD hcIdL hcT hcG0 hc
        have hm6Lt : 6 < ms.length := by omega
        have hcm0 : ∀ h, cs[(ms[6]'hm6Lt * 8#64).toNat / 8]'h = idDvd := fun _ =>
          getElem_eq_idx64 cs _ _ (by rw [hms6]; exact hc80)
        have hcm1 : ∀ h, cs[((ms[6]'hm6Lt + 1#64) * 8#64).toNat / 8]'h = idLe := fun _ =>
          getElem_eq_idx64 cs _ _ (by rw [hms6]; exact hc81)
        have hcm2 : ∀ h, cs[((ms[6]'hm6Lt + 2#64) * 8#64).toNat / 8]'h = tVal := fun _ =>
          getElem_eq_idx64 cs _ _ (by rw [hms6]; exact hc82)
        have hcm3 : ∀ h, cs[((ms[6]'hm6Lt + 3#64) * 8#64).toNat / 8]'h = gVal := fun _ =>
          getElem_eq_idx64 cs _ _ (by rw [hms6]; exact hc83)
        have ⟨hbdEq, hbdBnd, _, _, _⟩ := fast_slot_mul_props idDvd (ms[40 / 8]'(by omega))
          nVars idDvd.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq (by omega) hfsLen rfl
          (by rw [hms5])
        have ⟨hblEq, hblBnd, _, _, _⟩ := fast_slot_mul_props idLe (ms[40 / 8]'(by omega))
          nVars idLe.toNat maxFacts stride fs.length hnvLe hmfLe hstrEq (by omega) hfsLen rfl
          (by rw [hms5])
        have hmaxLt : maxFacts * stride < 2 ^ 35 := by
          have := Nat.mul_le_mul hmfLe (show stride ≤ 65539 by omega)
          dsimp only [maxFacts]; omega
        dsimp only [maxFacts, stride] at hmaxLt
        have hbdLt58 : idDvd.toNat * stride < 2 ^ 58 := by
          have := Nat.mul_le_mul_right stride (show idDvd.toNat ≤ maxFacts by omega)
          dsimp only [maxFacts, stride] at this; omega
        have hblLt58 : idLe.toNat * stride < 2 ^ 58 := by
          have := Nat.mul_le_mul_right stride (show idLe.toNat ≤ maxFacts by omega)
          dsimp only [maxFacts, stride] at this; omega
        simp only [hcm0, hcm1, hcm2, hcm3]; clear hcm0 hcm1 hcm2 hcm3
        generalize hbdV : idDvd * ms[40 / 8]'(by omega) = bDvdBv at hbdEq ⊢
        generalize hblV : idLe * ms[40 / 8]'(by omega) = bLeBv at hblEq ⊢
        have ⟨_, hbd0r, hbd1, _⟩ := bv_mul8_div8 hbdEq hbdLt58
        have ⟨_, hbl0r, _, _⟩ := bv_mul8_div8 hblEq hblLt58
        sym =>
          fsteps_nogrp
          · tactic => exact hFail0 fs as m rfl rfl hm
          · tactic => exact hFail0 fs as m rfl rfl hm
          · tactic => exact hFail0 fs as m rfl rfl hm
          · tactic =>
              have hDvdKind : fs.getD (idDvd.toNat * stride) 0#64 = 2#64 := by
                have h : fs[bDvdBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hbd0r]; omega) =
                    2#64 := by assumption
                rw [getD0_eq_getElem _ _ (by omega)]; simpa only [hbd0r] using h
              have hLeKind : fs.getD (idLe.toNat * stride) 0#64 = 0#64 := by
                have h : fs[bLeBv.toNat * (8 % 2 ^ 64) % 2 ^ 64 / 8]'(by rw [hbl0r]; omega) =
                    0#64 := by assumption
                rw [getD0_eq_getElem _ _ (by omega)]; simpa only [hbl0r] using h
              have hgd : Int.ofNat gVal.toNat ∣
                  Int.ofNat (fs.getD (idDvd.toNat * stride + 1) 0#64).toNat := by
                have h : fs[((bDvdBv + 1#64) * 8#64).toNat / 8]'(by rw [hbd1]; omega) % gVal =
                    0#64 := by assumption
                rw [getD0_eq_getElem _ _ (by omega)]
                exact bv64_dvd_of_umod_zero _ gVal (by simpa only [hbd1] using h)
              refine lia_dvdtight_fast_v_loop hMulAdd hFinMod
                (R := array64 cert cs ⋆ array64 mPtr ms ⋆ R)
                (nVarsBv := ms[0]'(by omega)) (tVal := tVal) (gVal := gVal)
                (by rw [hms0]) hnvLe hstrEq has5 hbdEq hblEq hbdBnd hblBnd
                hbdLt58 hblLt58 htNeMin
                (dtf_sep_cmfa_facm hm)
                (fun as' m' hal hm' => hFail0 fs as' m' rfl hal (dtf_sep_facm_cmfa hm')) ?_
              intro asV mV hasVLen hmV hVDvd
              refine lia_dvdtight_fast_const_tail hMulAdd hFin hFinMod
                (R := array64 cert cs ⋆ R) (ms := ms) (fs := fs) (asV := asV)
                (nVarsBv := ms[0]'(by omega)) (nfBv := ms[8 / 8]'(by omega))
                (strBv := ms[40 / 8]'(by omega)) (tVal := tVal) (gVal := gVal)
                (offNext := ms[48 / 8]'(by omega) + 4#64)
                hmsLen (by rw [hms0]) hnvLe hmfLe hstrEq (by rw [hms5])
                hnfLt hidDvdLt hidLeLt hfsLen (by omega) hms1 (by rw [hms1])
                hbdEq hblEq htNeMin hgPos hgLt63 hDvdKind hLeKind hgd hVDvd
                (dtf_sep_facm_mfac hmV)
                (fun fs' as' m' hfl hal hm' => hFail0 fs' as' m' hfl (by omega)
                  (dtf_sep_mfac_cmfa hm')) ?_
              intro ms' fs' as' m' hms'Len hfs'Len has'Len hm' hms'Eq hFPres hFHolds
              refine hQ 1#64 ms' fs' as' m' (Or.inr rfl) hms'Len hfs'Len (by omega)
                (dtf_sep_mfac_cmfa hm') (fun _ => ?_)
              have hoffN : (ms[48 / 8]'(by omega) + 4#64).toNat = off0 + 4 := by
                rw [hms6]; exact bv64_add_k_toNat _ 4 (by omega)
              have ⟨hCfg, h3, h1, h6Ge, h6Le⟩ := fast_meta_set16_post ms ms'
                (ms[48 / 8]'(by omega) + 4#64) nFacts maxFacts cs.length hmsLen rfl hnfLt hmfLe
                (hoffN.symm ▸ Nat.le_add_right off0 4) (hoffN.symm ▸ hoff4)
                (by rw [hms'Eq]; congr 2; rw [← hms1])
              exact ⟨⟨hms'Len, hCfg.1, hCfg.2.1, hCfg.2.2.1, hCfg.2.2.2⟩,
                h3, h1, hnfLt, h6Ge, h6Le, hFPres, hFHolds⟩

end LeanQbe.T.Examples.GrindCheckers.Cutsat
