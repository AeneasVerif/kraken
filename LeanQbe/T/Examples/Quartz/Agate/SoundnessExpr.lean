/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.SoundnessBase

/-!
# Per-Operator Expression Lowering Soundness (`Agate.SoundnessExpr`)

Modular soundness lemmas for `lowerClampUVal`, `lowerClampSVal`, `lowerNatSubVal`,
`lowerNatDivPow2Val`, `lowerIntNatAbsVal`, `lowerIntEdivPow2Val`, `lowerShNatVal`, and
`lowerIteMathVal`, imported by `Agate.Soundness` to prove `lowerExpr_sound`.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

public section

theorem lowerClampUVal_sound {envQ envF} {w : Nat} {ml : MathLowered}
    {fe : FlatQExpr (.bits w)} {v : Nat}
    (hr : ml.rng.contains (v : Int))
    (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp (v : Int))
    (hok : lowerClampUVal w ml = .ok fe) :
    (fe.toPhoas envQ envF).interp = clampNatVal w v := by
  unfold lowerClampUVal at hok
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hsub1 : ((2 ^ w - 1 : Nat) : Int) = ((2 ^ w : Nat) : Int) - 1 := by omega
  by_cases h1 : ml.rng.hi ≤ ((2 ^ w : Nat) : Int) - 1
  · simp only [h1, ↓reduceIte] at hok
    have hcm := coerceMod_sound hm hok
    have hle : v ≤ 2 ^ w - 1 :=
      Int.ofNat_le.mp (hsub1 ▸ Int.le_trans hr.2 h1)
    have hmin : min (v) (2 ^ w - 1) = v := Nat.min_eq_left hle
    simp only [clampNatVal, hmin]
    simpa [BitVec.ofInt_natCast] using hcm
  · simp only [h1, ↓reduceIte] at hok
    by_cases h2 : ml.rng.lo ≥ ((2 ^ w : Nat) : Int) - 1
    · simp only [h2, ↓reduceIte, Except.ok.injEq] at hok; subst hok
      have hge : 2 ^ w - 1 ≤ v :=
        Int.ofNat_le.mp (Int.le_trans (hsub1 ▸ h2) hr.1)
      have hmin : min (v) (2 ^ w - 1) = 2 ^ w - 1 := Nat.min_eq_right hge
      simp only [clampNatVal, hmin]
      rfl
    · simp only [h2, ↓reduceIte] at hok
      let w0 := max ml.rng.width (minUnsignedWidth (2 ^ w - 1))
      cases hce : coerceExact w0 ml with
      | error _ => simp [hce, w0] at hok
      | ok fe =>
        simp only [w0] at hce
        simp only [hce] at hok; cases hok
        have hfe := coerceExact_sound hm hce
        have hn_lt : v < 2 ^ w0 := nat_lt_pow_max (nat_lt_pow_width hr)
        have hlim_lt : 2 ^ w - 1 < 2 ^ w0 :=
          Nat.lt_of_lt_of_le (lt_two_pow_minUnsignedWidth (2 ^ w - 1))
            (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
        have hfe_nat : (fe.toPhoas envQ envF).interp.toNat = v := by
          rw [hfe]; exact decode_ofInt_nat_lt hn_lt
        have hlim_nat : (BitVec.ofNat w0 (2 ^ w - 1)).toNat = 2 ^ w - 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlim_lt
        change (if BitVec.ofBool ((BitVec.ofNat w0 (2 ^ w - 1)).ult (fe.toPhoas envQ envF).interp)
          != 0#1
                then BitVec.ofNat w (2 ^ w - 1)
                else ((mkResize false w fe).toPhoas envQ envF).interp) =
               BitVec.ofNat w (min (v) (2 ^ w - 1))
        rw [ofBool_ne_zero, BitVec.ult_eq_decide, hfe_nat, hlim_nat, mkResize_interp]
        by_cases hgt : 2 ^ w - 1 < v
        · simp only [hgt, decide_true, ↓reduceIte]
          rw [Nat.min_eq_right (Nat.le_of_lt hgt)]
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, resizeBv]
          rw [Nat.min_eq_left (Nat.le_of_not_lt hgt), ← BitVec.ofNat_toNat, hfe_nat]

theorem lowerClampSVal_sound {envQ envF} {maxW w : Nat} {ml : MathLowered}
    {fe : FlatQExpr (.bits w)} {v : Int}
    (hr : ml.rng.contains v)
    (hm : ml.mode.ok (ml.expr.toPhoas envQ envF).interp v)
    (hok : lowerClampSVal maxW w ml = .ok fe) :
    (fe.toPhoas envQ envF).interp = clampIntVal w v := by
  unfold lowerClampSVal at hok
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok; rfl
  · have hwb : (w == 0) = false := beq_false_of_ne hw0
    simp only [hwb, Bool.false_eq_true, ↓reduceIte] at hok
    have hpow : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    have h1 := hr.1; have h2 := hr.2
    by_cases hno : (!decide (ml.rng.lo < -((2 ^ (w - 1) : Nat) : Int)) &&
                    !decide (ml.rng.hi > ((2 ^ (w - 1) : Nat) : Int) - 1)) = true
    · simp only [hno, ↓reduceIte] at hok
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hno
      have hcm := coerceMod_sound hm hok
      have hgeLo : -((2 ^ (w - 1) : Nat) : Int) ≤ v :=
        Int.le_trans (Int.not_lt.mp hno.1) h1
      have hleHi : v ≤ ((2 ^ (w - 1) : Nat) : Int) - 1 :=
        Int.le_trans h2 (Int.not_lt.mp hno.2)
      have hcl : min (max (v) (-((2 ^ (w - 1) : Nat) : Int)))
                     (((2 ^ (w - 1) : Nat) : Int) - 1) = v := by
        rw [Int.max_eq_left hgeLo, Int.min_eq_left hleHi]
      simp only [clampIntVal, hwb, Bool.false_eq_true, ↓reduceIte]
      change _ = BitVec.ofInt w (min (max (v) (-((2 ^ (w - 1) : Nat) : Int)))
                                     (((2 ^ (w - 1) : Nat) : Int) - 1))
      rw [hcl]; exact hcm
    · simp only [hno, Bool.false_eq_true, ↓reduceIte] at hok
      let loW : Int := -((2 ^ (w - 1) : Nat) : Int)
      let hiW : Int := ((2 ^ (w - 1) : Nat) : Int) - 1
      let rCmp := ml.rng.join (Interval.ofBvSigned w)
      cases hcw : checkWidth maxW rCmp with
      | error _ => simp [hcw, rCmp] at hok
      | ok _ =>
        simp only [rCmp] at hcw; simp only [hcw] at hok
        cases hce : coerceExact rCmp.width ml with
        | error _ => simp [hce, rCmp] at hok
        | ok fe =>
          simp only [rCmp] at hce; simp only [hce] at hok; cases hok
          have hfe := coerceExact_sound hm hce
          have hdz : decodeBv rCmp.width rCmp.isSigned (fe.toPhoas envQ envF).interp = v := by
            rw [hfe]; exact decodeBv_ofInt_interval (Interval.contains_join_left hr)
          have hlo_in : rCmp.contains loW := Interval.contains_join_right (by
            unfold Interval.ofBvSigned; simp only [hw0, ↓reduceDIte, Interval.contains, loW]
            exact ⟨Int.le_refl _, by omega⟩)
          have hhi_in : rCmp.contains hiW := Interval.contains_join_right (by
            unfold Interval.ofBvSigned; simp only [hw0, ↓reduceDIte, Interval.contains, hiW]
            exact ⟨by omega, Int.le_refl _⟩)
          have hdlo : decodeBv rCmp.width rCmp.isSigned (BitVec.ofInt rCmp.width loW) = loW :=
            decodeBv_ofInt_interval hlo_in
          have hdhi : decodeBv rCmp.width rCmp.isSigned (BitVec.ofInt rCmp.width hiW) = hiW :=
            decodeBv_ofInt_interval hhi_in
          have ⟨_, hlt_lo, _⟩ := cmp_bv_eq hdz hdlo
          have ⟨_, hgt_hi, _⟩ := cmp_bv_eq hdhi hdz
          have htr : ((mkResize rCmp.isSigned w fe).toPhoas envQ envF).interp =
            BitVec.ofInt w (v) := by
            rw [mkResize_interp, ← hdz, ofInt_decodeBv_eq_resizeBv]
          have hlo_lt_hi : loW ≤ hiW := by
            change -((2 ^ (w - 1) : Nat) : Int) ≤ ((2 ^ (w - 1) : Nat) : Int) - 1; omega
          have hcmpHi : ∀ (p : Bool),
              ((if p then
                FlatQExpr.ite (.binop (.compare rCmp.isSigned .gt) fe (.const (BitVec.ofInt
                  rCmp.width hiW)))
                  (.const (BitVec.ofInt w hiW)) (mkResize rCmp.isSigned w fe)
               else mkResize rCmp.isSigned w fe).toPhoas envQ envF).interp =
              (if p && decide (hiW < v) then BitVec.ofInt w hiW else BitVec.ofInt w (v)) := by
            intro p; cases p
            · simpa using htr
            · simp only [↓reduceIte, Bool.true_and]
              change (if BitVec.ofBool (Bool.casesOn rCmp.isSigned
                          ((BitVec.ofInt rCmp.width hiW).ult (fe.toPhoas envQ envF).interp)
                          ((BitVec.ofInt rCmp.width hiW).slt (fe.toPhoas envQ envF).interp)) != 0#1
                      then BitVec.ofInt w hiW
                      else ((mkResize rCmp.isSigned w fe).toPhoas envQ envF).interp) = _
              rw [ofBool_ne_zero]
              have hg' : (Bool.casesOn rCmp.isSigned ((BitVec.ofInt rCmp.width hiW).ult (fe.toPhoas
                envQ envF).interp)
                          ((BitVec.ofInt rCmp.width hiW).slt (fe.toPhoas envQ envF).interp)) =
                            decide (hiW < v) := by
                cases hs : rCmp.isSigned <;> simpa [hs] using hgt_hi
              rw [hg', htr]
          have hcl_res : ∀ (pLo pHi : Bool),
              (pLo = false → loW ≤ v) → (pHi = false → v ≤ hiW) →
              ((if pLo then
                  FlatQExpr.ite (.binop (.compare rCmp.isSigned .lt) fe (.const (BitVec.ofInt
                    rCmp.width loW)))
                    (.const (BitVec.ofInt w loW))
                    (if pHi then
                      FlatQExpr.ite (.binop (.compare rCmp.isSigned .gt) fe (.const (BitVec.ofInt
                        rCmp.width hiW)))
                        (.const (BitVec.ofInt w hiW)) (mkResize rCmp.isSigned w fe)
                     else mkResize rCmp.isSigned w fe)
                else
                  if pHi then
                    FlatQExpr.ite (.binop (.compare rCmp.isSigned .gt) fe (.const (BitVec.ofInt
                      rCmp.width hiW)))
                      (.const (BitVec.ofInt w hiW)) (mkResize rCmp.isSigned w fe)
                  else mkResize rCmp.isSigned w fe).toPhoas envQ envF).interp =
              BitVec.ofInt w (min (max (v) loW) hiW) := by
            intro pLo pHi hLoF hHiF
            have hclamp_eq : ∀ (z : Int), (pLo = false → loW ≤ z) → (pHi = false → z ≤ hiW) →
                (if pLo && decide (z < loW) then loW
                 else if pHi && decide (hiW < z) then hiW else z) = min (max z loW) hiW := by
              intro z hL hH; cases pLo <;> cases pHi <;> simp only [Bool.false_and, Bool.true_and,
                Bool.false_eq_true, ↓reduceIte]
              · have := hL rfl; have := hH rfl; omega
              · have := hL rfl; by_cases hgt : hiW < z <;> simp [hgt] <;> omega
              · have := hH rfl; by_cases hlt : z < loW <;> simp [hlt] <;> omega
              · by_cases hlt : z < loW
                · simp [hlt]; omega
                · by_cases hgt : hiW < z <;> simp [hlt, hgt] <;> omega
            rw [← hclamp_eq (v) hLoF hHiF]
            cases pLo
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
              rw [hcmpHi pHi]; cases (pHi && decide (hiW < v)) <;> rfl
            · simp only [↓reduceIte, Bool.true_and]
              change (if BitVec.ofBool (Bool.casesOn rCmp.isSigned
                          ((fe.toPhoas envQ envF).interp.ult (BitVec.ofInt rCmp.width loW))
                          ((fe.toPhoas envQ envF).interp.slt (BitVec.ofInt rCmp.width loW))) != 0#1
                      then BitVec.ofInt w loW
                      else ((if pHi then
                               FlatQExpr.ite (.binop (.compare rCmp.isSigned .gt) fe (.const
                                 (BitVec.ofInt rCmp.width hiW)))
                                 (.const (BitVec.ofInt w hiW)) (mkResize rCmp.isSigned w fe)
                             else mkResize rCmp.isSigned w fe).toPhoas envQ envF).interp) = _
              rw [ofBool_ne_zero]
              have hl' : (Bool.casesOn rCmp.isSigned ((fe.toPhoas envQ envF).interp.ult
                (BitVec.ofInt rCmp.width loW))
                           ((fe.toPhoas envQ envF).interp.slt (BitVec.ofInt rCmp.width loW))) =
                             decide (v < loW) := by
                cases hs : rCmp.isSigned <;> simpa [hs] using hlt_lo
              rw [hl', hcmpHi pHi]
              cases decide (v < loW)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases (pHi && decide (hiW < v)) <;> rfl
              · rfl
          simp only [clampIntVal, hwb, Bool.false_eq_true, ↓reduceIte]
          simpa only [decide_eq_true_eq] using
            hcl_res (decide (ml.rng.lo < loW)) (decide (ml.rng.hi > hiW))
              (fun h => by
                simp only [decide_eq_false_iff_not] at h
                have hge : loW ≤ ml.rng.lo := Int.not_lt.mp h
                exact Int.le_trans hge h1)
              (fun h => by
                simp only [decide_eq_false_iff_not] at h
                have hle : ml.rng.hi ≤ hiW := Int.not_lt.mp h
                exact Int.le_trans h2 hle)
  -- Exact Nat operations

theorem lowerNatSubVal_sound {envQ envF} {maxW : Nat} {d : Demand}
    {la lb res : MathLowered} {va vb : Nat}
    (hra : la.rng.contains (va : Int))
    (hma : la.mode.ok (la.expr.toPhoas envQ envF).interp (va : Int))
    (hrb : lb.rng.contains (vb : Int))
    (hmb : lb.mode.ok (lb.expr.toPhoas envQ envF).interp (vb : Int))
    (hok : lowerNatSubVal maxW d la lb = .ok res) :
    res.rng.contains ((va - vb : Nat) : Int) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp ((va - vb : Nat) : Int) := by
  unfold lowerNatSubVal at hok
  have hr : (la.rng.natSub lb.rng).contains ((va - vb : Nat) : Int) :=
    Interval.contains_natSub hra hrb
  cases hc : (la.rng.natSub lb.rng).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    have hvc := isConst_eq hc hr
    change (mkConstMath c d).rng.contains ((va - vb : Nat) : Int) ∧
           (mkConstMath c d).mode.ok ((mkConstMath c d).expr.toPhoas envQ envF).interp
             ((va - vb : Nat) : Int)
    rw [hvc]; exact mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    by_cases hge : la.rng.lo ≥ lb.rng.hi
    · simp only [hge, ↓reduceIte] at hok
      have hge_nat : vb ≤ va :=
        Int.ofNat_le.mp (Int.le_trans hrb.2 (Int.le_trans hge hra.1))
      have hsub_eq : ((va - vb : Nat) : Int) =
                     (va : Int) - (vb : Int) :=
        Int.ofNat_sub hge_nat
      cases d with
      | mod k =>
        cases hca : coerceMod k la with
        | error _ => simp [hca] at hok
        | ok fa =>
          cases hcb : coerceMod k lb with
          | error _ => simp [hca, hcb] at hok
          | ok fb =>
            simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
            refine ⟨hr, ?_⟩
            change (fa.toPhoas envQ envF).interp - (fb.toPhoas envQ envF).interp =
                   BitVec.ofInt k ((va - vb : Nat) : Int)
            rw [coerceMod_sound hma hca, coerceMod_sound hmb hcb, ofInt_sub_hom, hsub_eq]
      | exact =>
        let rj := la.rng.join lb.rng
        cases hcw : checkWidth maxW rj with
        | error _ => simp [hcw, rj] at hok
        | ok _ =>
          simp only [rj] at hcw; simp only [hcw] at hok
          cases hca : coerceExact rj.width la with
          | error _ => simp [hca, rj] at hok
          | ok fa =>
            cases hcb : coerceExact rj.width lb with
            | error _ => simp [hca, hcb, rj] at hok
            | ok fb =>
              simp only [rj] at hca hcb
              simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
              refine ⟨hr, ?_⟩
              simp only [ValMode.ok, mkResize_interp, resizeBv, Bool.false_eq_true, ↓reduceIte]
              have hfa := coerceExact_sound hma hca
              have hfb := coerceExact_sound hmb hcb
              have hna_lt : va < 2 ^ rj.width :=
                nat_lt_pow_width (Interval.contains_join_left hra)
              have hdiff_lt : va - vb < 2 ^ (la.rng.join lb.rng).width :=
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) hna_lt
              have hdiff_lt2 : va - vb < 2 ^ (la.rng.natSub lb.rng).width :=
                nat_lt_pow_width hr
              change decodeBv _ false (((fa.toPhoas envQ envF).interp - (fb.toPhoas envQ
                envF).interp).setWidth _) =
                     ((va - vb : Nat) : Int)
              rw [hfa, hfb, ofInt_sub_hom, ← hsub_eq, BitVec.ofInt_natCast]
              simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt, Nat.mod_eq_of_lt hdiff_lt2]
    · simp only [hge, ↓reduceIte] at hok
      let rj := la.rng.join lb.rng
      cases hcw : checkWidth maxW rj with
      | error _ => simp [hcw, rj] at hok
      | ok _ =>
        simp only [rj] at hcw; simp only [hcw] at hok
        cases hca : coerceExact rj.width la with
        | error _ => simp [hca, rj] at hok
        | ok fa =>
          cases hcb : coerceExact rj.width lb with
          | error _ => simp [hca, hcb, rj] at hok
          | ok fb =>
            simp only [rj] at hca hcb
            simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
            refine ⟨hr, ?_⟩
            have hfa := coerceExact_sound hma hca
            have hfb := coerceExact_sound hmb hcb
            have hna_lt : va < 2 ^ rj.width :=
              nat_lt_pow_width (Interval.contains_join_left hra)
            have hnb_lt : vb < 2 ^ rj.width :=
              nat_lt_pow_width (Interval.contains_join_right hrb)
            have hfa_nat : (fa.toPhoas envQ envF).interp.toNat = va := by
              rw [hfa]; exact decode_ofInt_nat_lt hna_lt
            have hfb_nat : (fb.toPhoas envQ envF).interp.toNat = vb := by
              rw [hfb]; exact decode_ofInt_nat_lt hnb_lt
            have hdiff_lt2 : va - vb < 2 ^ (la.rng.natSub lb.rng).width :=
              nat_lt_pow_width hr
            change decodeBv (la.rng.natSub lb.rng).width false
              (((mkResize false (la.rng.natSub lb.rng).width
                (.ite (.binop (.compare false .lt) fa fb) (.const 0#rj.width) (.binop .sub fa
                  fb))).toPhoas envQ envF).interp) =
              ((va - vb : Nat) : Int)
            rw [mkResize_interp]
            change decodeBv (la.rng.natSub lb.rng).width false
              (resizeBv false (la.rng.natSub lb.rng).width
                (if BitVec.ofBool ((fa.toPhoas envQ envF).interp.ult (fb.toPhoas envQ envF).interp)
                  != 0#1
                 then 0#rj.width
                   else (fa.toPhoas envQ envF).interp - (fb.toPhoas envQ envF).interp)) = _
            rw [ofBool_ne_zero, BitVec.ult_eq_decide, hfa_nat, hfb_nat]
            by_cases hlt : va < vb
            · simp only [hlt, decide_true, ↓reduceIte, resizeBv, Bool.false_eq_true]
              have hz : va - vb = 0 :=
                Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
              simp [decodeBv, hz]
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, resizeBv]
              have hsub_eq : ((va - vb : Nat) : Int) =
                             (va : Int) - (vb : Int) :=
                Int.ofNat_sub (Nat.le_of_not_lt hlt)
              have hdiff_lt : va - vb < 2 ^ (la.rng.join lb.rng).width :=
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) hna_lt
              rw [hfa, hfb, ofInt_sub_hom, ← hsub_eq, BitVec.ofInt_natCast]
              simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiff_lt, Nat.mod_eq_of_lt hdiff_lt2]

theorem lowerNatDivPow2Val_sound {envQ envF} {k : Nat} {d : Demand}
    {le res : MathLowered} {v : Nat}
    (hr : le.rng.contains (v : Int))
    (hm : le.mode.ok (le.expr.toPhoas envQ envF).interp (v : Int))
    (hok : lowerNatDivPow2Val k d le = .ok res) :
    res.rng.contains ((v / 2 ^ k : Nat) : Int) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp ((v / 2 ^ k : Nat) : Int) := by
  unfold lowerNatDivPow2Val at hok
  have hr' : (le.rng.edivPow2 k).contains ((v / 2 ^ k : Nat) : Int) := by
    have := Interval.contains_edivPow2 k hr
    rwa [← Int.natCast_ediv] at this
  cases hc : (le.rng.edivPow2 k).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    have hvc := isConst_eq hc hr'
    simpa [hvc] using mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
      simpa [ValMode.ok] using And.intro hr hm
    · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hok
      rcases le with ⟨r0, mode, expr⟩
      cases mode with
      | mod _ => simp at hok
      | exact w1 s1 =>
        cases s1 with
        | false =>
          simp only [ValMode.ok, decodeBv, Bool.false_eq_true, ↓reduceIte] at hm
          have hnat : (expr.toPhoas envQ envF).interp.toNat = v := by omega
          by_cases hkw : k < w1
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            refine ⟨hr', ?_⟩
            change decodeBv (w1 - k) false ((expr.toPhoas envQ envF).interp.extractLsb' k (w1 - k))
              =
                   ((v / 2 ^ k : Nat) : Int)
            simp only [decodeBv, Bool.false_eq_true, ↓reduceIte]
            rw [extractLsb'_edivPow2_unsigned, hnat]
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            have hlt : v < 2 ^ k := by
              have hlt1 : (expr.toPhoas envQ envF).interp.toNat < 2 ^ w1 :=
                (expr.toPhoas envQ envF).interp.isLt
              have hle : 2 ^ w1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hkw)
              rw [← hnat]; exact Nat.lt_of_lt_of_le hlt1 hle
            have hz : v / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
            simpa [hz] using mkConstMath_sound envQ envF 0 d
        | true =>
          cases hce : coerceExact r0.width ⟨r0, .exact w1 true, expr⟩ with
          | error _ => simp [hce] at hok
          | ok fe =>
            simp only [hce] at hok
            have hfe := coerceExact_sound hm hce
            have hnat : (fe.toPhoas envQ envF).interp.toNat = v := by
              rw [hfe]; exact decode_ofInt_nat_lt (nat_lt_pow_width hr)
            by_cases hkw : k < r0.width
            · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              refine ⟨hr', ?_⟩
              change decodeBv (r0.width - k) false ((fe.toPhoas envQ envF).interp.extractLsb' k
                (r0.width - k)) =
                     ((v / 2 ^ k : Nat) : Int)
              simp only [decodeBv, Bool.false_eq_true, ↓reduceIte]
              rw [extractLsb'_edivPow2_unsigned, hnat]
            · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              have hlt : v < 2 ^ k := by
                have h1 := nat_lt_pow_width hr
                have hle : 2 ^ r0.width ≤ 2 ^ k :=
                  Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hkw)
                exact Nat.lt_of_lt_of_le h1 hle
              have hz : v / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
              simpa [hz] using mkConstMath_sound envQ envF 0 d

theorem lowerIntNatAbsVal_sound {envQ envF} {maxW : Nat} {d : Demand}
    {le res : MathLowered} {v : Int}
    (hr : le.rng.contains v)
    (hm : le.mode.ok (le.expr.toPhoas envQ envF).interp v)
    (hok : lowerIntNatAbsVal maxW d le = .ok res) :
    res.rng.contains (v.natAbs : Int) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (v.natAbs : Int) := by
  unfold lowerIntNatAbsVal at hok
  have hr' : le.rng.natAbs.contains ((v).natAbs : Int) := Interval.contains_natAbs hr
  cases hc : le.rng.natAbs.isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    have hvc := isConst_eq hc hr'
    simpa [hvc] using mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    by_cases hnn : le.rng.lo ≥ 0
    · simp only [hnn, ↓reduceIte, Except.ok.injEq] at hok; subst hok
      have habs : ((v).natAbs : Int) = v := by have := hr.1; omega
      simpa [habs] using And.intro hr hm
    · simp only [hnn, ↓reduceIte] at hok
      cases hcw : checkWidth maxW le.rng.natAbs with
      | error _ => simp [hcw] at hok
      | ok _ =>
        simp only [hcw] at hok
        by_cases hnp : le.rng.hi ≤ 0
        · simp only [hnp, ↓reduceIte] at hok
          cases hce : coerceExact le.rng.natAbs.width le with
          | error _ => simp [hce] at hok
          | ok fe =>
            simp only [hce] at hok; cases hok
            refine ⟨hr', ?_⟩
            have habs : ((v).natAbs : Int) = -(v) := by have := hr.2; omega
            change decodeBv _ false (-(fe.toPhoas envQ envF).interp) = _
            rw [coerceExact_sound hm hce, ofInt_neg_hom, ← habs]
            exact decodeBv_ofInt_unsigned (by omega) (by have := nat_lt_pow_width hr'; omega)
        · simp only [hnp, ↓reduceIte] at hok
          let wCmp := max le.rng.width le.rng.natAbs.width
          cases hce : coerceExact wCmp le with
          | error _ => simp [hce, wCmp] at hok
          | ok fe =>
            simp only [wCmp] at hce
            simp only [hce] at hok; cases hok
            refine ⟨hr', ?_⟩
            have hfe := coerceExact_sound hm hce
            have hloNeg : le.rng.lo < 0 := by omega
            have hdz : decodeBv wCmp true (fe.toPhoas envQ envF).interp = v := by
              rw [hfe]
              exact decodeBv_ofInt_signed_max hloNeg (Nat.le_max_left _ _) hr
            have hd0 : decodeBv wCmp true (0#wCmp) = 0 := by simp [decodeBv]
            have ⟨_, hlt, _⟩ := cmp_bv_eq hdz hd0
            simp only [↓reduceIte] at hlt
            change decodeBv le.rng.natAbs.width false
              (((mkResize false le.rng.natAbs.width
                (.ite (.binop (.compare true .lt) fe (.const 0#wCmp)) (.unop .opp fe) fe)).toPhoas
                  envQ envF).interp) =
              ((v).natAbs : Int)
            rw [mkResize_interp]
            change decodeBv le.rng.natAbs.width false
              (resizeBv false le.rng.natAbs.width
                (if BitVec.ofBool ((fe.toPhoas envQ envF).interp.slt 0#wCmp) != 0#1
                 then -(fe.toPhoas envQ envF).interp else (fe.toPhoas envQ envF).interp)) = _
            rw [ofBool_ne_zero, hlt]
            have habs_lt : (v).natAbs < 2 ^ le.rng.natAbs.width := nat_lt_pow_width hr'
            have habs_lt_cmp : (v).natAbs < 2 ^ (max le.rng.width le.rng.natAbs.width) :=
              Nat.lt_of_lt_of_le habs_lt (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
            by_cases hz : v < 0
            · simp only [hz, decide_true, ↓reduceIte, resizeBv, Bool.false_eq_true]
              have habs : ((v).natAbs : Int) = -(v) :=
                Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hz)
              have hbv : (-(fe.toPhoas envQ envF).interp).setWidth le.rng.natAbs.width =
                         BitVec.ofNat le.rng.natAbs.width (v).natAbs := by
                rw [hfe, ofInt_neg_hom, ← habs, BitVec.ofInt_natCast]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt habs_lt_cmp, Nat.mod_eq_of_lt habs_lt]
              rw [hbv]
              simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt habs_lt]
            · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, resizeBv]
              have habs : ((v).natAbs : Int) = v :=
                Int.natAbs_of_nonneg (Int.not_lt.mp hz)
              have hbv : (fe.toPhoas envQ envF).interp.setWidth le.rng.natAbs.width =
                         BitVec.ofNat le.rng.natAbs.width (v).natAbs := by
                rw [hfe]
                conv => lhs; rw [← habs]
                rw [BitVec.ofInt_natCast]
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt habs_lt_cmp, Nat.mod_eq_of_lt habs_lt]
              rw [hbv]
              simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt habs_lt]

theorem lowerIntEdivPow2Val_sound {envQ envF} {k : Nat} {d : Demand}
    {le res : MathLowered} {v : Int}
    (hr : le.rng.contains v)
    (hm : le.mode.ok (le.expr.toPhoas envQ envF).interp v)
    (hok : lowerIntEdivPow2Val k d le = .ok res) :
    res.rng.contains (v / ((2 ^ k : Nat) : Int)) ∧
    res.mode.ok (res.expr.toPhoas envQ envF).interp (v / ((2 ^ k : Nat) : Int)) := by
  unfold lowerIntEdivPow2Val at hok
  have hr' := Interval.contains_edivPow2 k hr
  cases hc : (le.rng.edivPow2 k).isConst? with
  | some c =>
    simp only [hc, Except.ok.injEq] at hok; subst hok
    have hvc := isConst_eq hc hr'
    change (mkConstMath c d).rng.contains (v / ((2 ^ k : Nat) : Int)) ∧
           (mkConstMath c d).mode.ok ((mkConstMath c d).expr.toPhoas envQ envF).interp (v / ((2 ^ k
             : Nat) : Int))
    rw [hvc]; exact mkConstMath_sound envQ envF c d
  | none =>
    simp only [hc] at hok
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
      simpa [ValMode.ok] using And.intro hr hm
    · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hok
      rcases le with ⟨r0, mode, expr⟩
      cases mode with
      | mod _ => simp at hok
      | exact w1 s1 =>
        cases s1 with
        | false =>
          simp only [ValMode.ok, decodeBv, Bool.false_eq_true, ↓reduceIte] at hm
          by_cases hkw : k < w1
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            refine ⟨hr', ?_⟩
            change decodeBv (w1 - k) false ((expr.toPhoas envQ envF).interp.extractLsb' k (w1 - k))
              =
                   v / ((2 ^ k : Nat) : Int)
            simp only [decodeBv, Bool.false_eq_true, ↓reduceIte]
            rw [extractLsb'_edivPow2_unsigned, ← hm, Int.natCast_ediv]
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            have hlt : (expr.toPhoas envQ envF).interp.toNat < 2 ^ k :=
              Nat.lt_of_lt_of_le (expr.toPhoas envQ envF).interp.isLt
                (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hkw))
            have hz : v / ((2 ^ k : Nat) : Int) = 0 := by
              rw [← hm, ← Int.natCast_ediv, Nat.div_eq_of_lt hlt]; rfl
            change (mkConstMath 0 d).rng.contains (v / ((2 ^ k : Nat) : Int)) ∧
                   (mkConstMath 0 d).mode.ok ((mkConstMath 0 d).expr.toPhoas envQ envF).interp (v /
                     ((2 ^ k : Nat) : Int))
            rw [hz]; exact mkConstMath_sound envQ envF 0 d
        | true =>
          simp only [ValMode.ok, decodeBv, ↓reduceIte] at hm
          by_cases hkw : k < w1
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            refine ⟨hr', ?_⟩
            change decodeBv (w1 - k) true ((expr.toPhoas envQ envF).interp.extractLsb' k (w1 - k)) =
                   v / ((2 ^ k : Nat) : Int)
            simp only [decodeBv, ↓reduceIte]
            rw [extractLsb'_edivPow2_signed k hkw, hm]
          · simp only [hkw, ↓reduceIte] at hok
            by_cases hw1 : w1 > 0
            · simp only [hw1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              refine ⟨hr', ?_⟩
              change decodeBv 1 true ((expr.toPhoas envQ envF).interp.extractLsb' (w1 - 1) 1) =
                     v / ((2 ^ k : Nat) : Int)
              simp only [decodeBv, ↓reduceIte]
              rw [msb_edivPow2_signed_ge k hw1 (by omega), hm]
            · simp only [hw1, ↓reduceIte, Except.ok.injEq] at hok; subst hok
              have hw0 : w1 = 0 := by omega
              subst hw0
              have hbv0 : (expr.toPhoas envQ envF).interp = 0#0 := Subsingleton.elim _ _
              rw [hbv0] at hm
              have hz0 : v = 0 := by simpa using hm.symm
              have hdiv0 : v / ((2 ^ k : Nat) : Int) = 0 := by rw [hz0]; simp
              change (mkConstMath 0 d).rng.contains (v / ((2 ^ k : Nat) : Int)) ∧
                     (mkConstMath 0 d).mode.ok ((mkConstMath 0 d).expr.toPhoas envQ envF).interp (v
                       / ((2 ^ k : Nat) : Int))
              rw [hdiv0]; exact mkConstMath_sound envQ envF 0 d

theorem lowerShNatVal_sound {envQ envF} {kind : AShiftKind} {w : Nat}
    {fx : FlatQExpr (.bits w)} {lsh : MathLowered} {fe : FlatQExpr (.bits w)}
    {vx : BitVec w} {vsh : Nat}
    (hfx : (fx.toPhoas envQ envF).interp = vx)
    (hrsh : lsh.rng.contains (vsh : Int))
    (hmsh : lsh.mode.ok (lsh.expr.toPhoas envQ envF).interp (vsh : Int))
    (hok : lowerShNatVal kind fx lsh = .ok fe) :
    (fe.toPhoas envQ envF).interp = kind.eval vx vsh := by
  unfold lowerShNatVal at hok
  by_cases hw0 : w = 0
  · subst hw0
    simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok
    subst hok; exact Subsingleton.elim _ _
  · simp only [beq_false_of_ne hw0, Bool.false_eq_true, ↓reduceIte] at hok
    cases hck : lsh.rng.isConst? with
    | some ck =>
      simp only [hck] at hok
      have hs_eq : (vsh : Int) = ck := isConst_eq hck hrsh
      have hk_eq : ck.toNat = vsh := by rw [← hs_eq, Int.toNat_natCast]
      by_cases hk0 : ck.toNat = 0
      · simp only [hk0, beq_self_eq_true, ↓reduceIte, Except.ok.injEq] at hok; subst hok
        have hs0 : vsh = 0 := by rw [← hk_eq, hk0]
        simp only [hs0]
        rw [hfx]; cases kind <;> simp [AShiftKind.eval]
      · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hok
        cases kind with
        | shl =>
          by_cases hkw : ck.toNat < w
          · simp only [hkw, ↓reduceDIte, Except.ok.injEq] at hok; subst hok
            have hsum : ck.toNat + (w - ck.toNat) = w := by omega
            simp only [AShiftKind.eval]
            rw [cast_flat_interp hsum, ← hk_eq]
            change ((((fx.toPhoas envQ envF).interp.extractLsb' 0 (w - ck.toNat) ++
              0#ck.toNat).cast (Nat.add_comm (w - ck.toNat) ck.toNat)).cast hsum) = _
            rw [hfx]; exact bv_shl_const hkw _
          · simp only [hkw, ↓reduceDIte, Except.ok.injEq] at hok; subst hok
            change 0#w = AShiftKind.shl.eval (vx) (vsh)
            rw [← hk_eq]; exact (bv_shift_ge_eq .shl (by omega) (Nat.le_of_not_lt hkw) (vx)).symm
        | lshr =>
          by_cases hkw : ck.toNat < w
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            change (fx.toPhoas envQ envF).interp.extractLsb' ck.toNat w = (vx) >>> (vsh)
            rw [hfx, ← hk_eq]; exact bv_lshr_const _
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            change 0#w = AShiftKind.lshr.eval (vx) (vsh)
            rw [← hk_eq]; exact (bv_shift_ge_eq .lshr (by omega) (Nat.le_of_not_lt hkw) (vx)).symm
        | ashr =>
          by_cases hkw : ck.toNat < w
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            change ((fx.toPhoas envQ envF).interp.extractLsb' ck.toNat (w - ck.toNat)).signExtend w
              =
                   (vx).sshiftRight (vsh)
            rw [hfx, ← hk_eq]; exact bv_ashr_const_lt hkw _
          · simp only [hkw, ↓reduceIte, Except.ok.injEq] at hok; subst hok
            change ((fx.toPhoas envQ envF).interp.extractLsb' (w - 1) 1).signExtend w =
                   (vx).sshiftRight (vsh)
            rw [hfx, ← hk_eq]; exact bv_ashr_const_ge (by omega) (Nat.le_of_not_lt hkw) _
    | none =>
      simp only [hck] at hok
      by_cases hlt : lsh.rng.hi < ((2 ^ w : Nat) : Int)
      · simp only [hlt, ↓reduceIte] at hok
        cases hce : coerceExact w lsh with
        | error _ => simp [hce] at hok
        | ok fsh =>
          simp only [hce] at hok; cases hok
          have hfsh := coerceExact_sound hmsh hce
          have hsh_lt : vsh < 2 ^ w := Int.ofNat_lt.mp (Int.lt_of_le_of_lt hrsh.2 hlt)
          have hsh_nat : (fsh.toPhoas envQ envF).interp.toNat = vsh := by
            rw [hfsh]; exact decode_ofInt_nat_lt hsh_lt
          cases kind
          · change (fx.toPhoas envQ envF).interp <<< (fsh.toPhoas envQ envF).interp.toNat =
            (vx) <<< (vsh)
            rw [hfx, hsh_nat]
          · change (fx.toPhoas envQ envF).interp >>> (fsh.toPhoas envQ envF).interp.toNat =
            (vx) >>> (vsh)
            rw [hfx, hsh_nat]
          · change (fx.toPhoas envQ envF).interp.sshiftRight (fsh.toPhoas envQ envF).interp.toNat =
            (vx).sshiftRight (vsh)
            rw [hfx, hsh_nat]
      · simp only [hlt, ↓reduceIte] at hok
        let cw := max lsh.rng.width (minUnsignedWidth w)
        cases hce : coerceExact cw lsh with
        | error _ => simp [hce, cw] at hok
        | ok fshC =>
          simp only [cw] at hce
          simp only [hce] at hok; cases hok
          have hfshC := coerceExact_sound hmsh hce
          have hsh_lt : vsh < 2 ^ cw := nat_lt_pow_max (nat_lt_pow_width hrsh)
          have hw_lt : w < 2 ^ cw :=
            Nat.lt_of_lt_of_le (lt_two_pow_minUnsignedWidth w)
              (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))
          have hshC_nat : (fshC.toPhoas envQ envF).interp.toNat = vsh := by
            rw [hfshC]; exact decode_ofInt_nat_lt hsh_lt
          have hwC_nat : (BitVec.ofNat cw w).toNat = w := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw_lt
          cases kind
          · change (if BitVec.ofBool ((fshC.toPhoas envQ envF).interp.ult (BitVec.ofNat cw w)) !=
            0#1
                    then (fx.toPhoas envQ envF).interp <<< ((mkResize false w fshC).toPhoas envQ
                      envF).interp.toNat
                    else 0#w) = (vx) <<< (vsh)
            rw [ofBool_ne_zero, BitVec.ult_eq_decide, hshC_nat, hwC_nat]
            by_cases hs_in : vsh < w
            · simp only [hs_in, decide_true, ↓reduceIte]
              have hsh_lt_w : vsh < 2 ^ w := Nat.lt_trans hs_in Nat.lt_two_pow_self
              have hres_nat : ((mkResize false w fshC).toPhoas envQ envF).interp.toNat = vsh := by
                rw [mkResize_interp]; simp [resizeBv, BitVec.toNat_setWidth, hshC_nat,
                  Nat.mod_eq_of_lt hsh_lt_w]
              rw [hfx, hres_nat]
            · simp only [hs_in, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact (bv_shift_ge_eq .shl (by omega) (Nat.le_of_not_lt hs_in) (vx)).symm
          · change (if BitVec.ofBool ((fshC.toPhoas envQ envF).interp.ult (BitVec.ofNat cw w)) !=
            0#1
                    then (fx.toPhoas envQ envF).interp >>> ((mkResize false w fshC).toPhoas envQ
                      envF).interp.toNat
                    else 0#w) = (vx) >>> (vsh)
            rw [ofBool_ne_zero, BitVec.ult_eq_decide, hshC_nat, hwC_nat]
            by_cases hs_in : vsh < w
            · simp only [hs_in, decide_true, ↓reduceIte]
              have hsh_lt_w : vsh < 2 ^ w := Nat.lt_trans hs_in Nat.lt_two_pow_self
              have hres_nat : ((mkResize false w fshC).toPhoas envQ envF).interp.toNat = vsh := by
                rw [mkResize_interp]; simp [resizeBv, BitVec.toNat_setWidth, hshC_nat,
                  Nat.mod_eq_of_lt hsh_lt_w]
              rw [hfx, hres_nat]
            · simp only [hs_in, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact (bv_shift_ge_eq .lshr (by omega) (Nat.le_of_not_lt hs_in) (vx)).symm
          · change (if BitVec.ofBool ((fshC.toPhoas envQ envF).interp.ult (BitVec.ofNat cw w)) !=
            0#1
                    then (fx.toPhoas envQ envF).interp.sshiftRight ((mkResize false w fshC).toPhoas
                      envQ envF).interp.toNat
                    else ((fx.toPhoas envQ envF).interp.extractLsb' (w - 1) 1).signExtend w) =
                   (vx).sshiftRight (vsh)
            rw [ofBool_ne_zero, BitVec.ult_eq_decide, hshC_nat, hwC_nat]
            by_cases hs_in : vsh < w
            · simp only [hs_in, decide_true, ↓reduceIte]
              have hsh_lt_w : vsh < 2 ^ w := Nat.lt_trans hs_in Nat.lt_two_pow_self
              have hres_nat : ((mkResize false w fshC).toPhoas envQ envF).interp.toNat = vsh := by
                rw [mkResize_interp]; simp [resizeBv, BitVec.toNat_setWidth, hshC_nat,
                  Nat.mod_eq_of_lt hsh_lt_w]
              rw [hfx, hres_nat]
            · simp only [hs_in, decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [hfx]
              exact bv_ashr_const_ge (by omega) (Nat.le_of_not_lt hs_in) _

theorem lowerIteMathVal_sound_true {envQ envF} {maxW : Nat} {d : Demand}
    {fc : FlatQExpr .bool} {la lb res : MathLowered} {va : Int}
    (hfc : ((fc.toPhoas envQ envF).interp != 0#1) = true)
    (hra : la.rng.contains va)
    (hma : la.mode.ok (la.expr.toPhoas envQ envF).interp va)
    (hok : lowerIteMathVal maxW d fc la lb = .ok res) :
    res.rng.contains va ∧ res.mode.ok (res.expr.toPhoas envQ envF).interp va := by
  unfold lowerIteMathVal at hok
  have hrj : (la.rng.join lb.rng).contains va := Interval.contains_join_left hra
  cases hcv' : (la.rng.join lb.rng).isConst? with
  | some cv =>
    simp only [hcv', Except.ok.injEq] at hok; subst hok
    have hveq := isConst_eq hcv' hrj
    rw [hveq]; exact mkConstMath_sound envQ envF cv d
  | none =>
    simp only [hcv'] at hok
    cases d with
    | mod k =>
      cases hca : coerceMod k la with
      | error _ => simp [hca] at hok
      | ok fa =>
        cases hcb : coerceMod k lb with
        | error _ => simp [hca, hcb] at hok
        | ok fb =>
          simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
          refine ⟨hrj, ?_⟩
          have hma' := coerceMod_sound hma hca
          change (if (fc.toPhoas envQ envF).interp != 0#1
                  then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) =
                 BitVec.ofInt k va
          rw [hfc]; exact hma'
    | exact =>
      cases hchk : checkWidth maxW (la.rng.join lb.rng) with
      | error _ => simp [hchk] at hok
      | ok _ =>
        simp only [hchk] at hok
        cases hca : coerceExact (la.rng.join lb.rng).width la with
        | error _ => simp [hca] at hok
        | ok fa =>
          cases hcb : coerceExact (la.rng.join lb.rng).width lb with
          | error _ => simp [hca, hcb] at hok
          | ok fb =>
            simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
            refine ⟨hrj, ?_⟩
            have hma' := coerceExact_sound hma hca
            change decodeBv (la.rng.join lb.rng).width (la.rng.join lb.rng).isSigned
              (if (fc.toPhoas envQ envF).interp != 0#1
               then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) = va
            rw [hfc]; simp only [↓reduceIte, hma']
            exact decodeBv_ofInt_interval hrj

theorem lowerIteMathVal_sound_false {envQ envF} {maxW : Nat} {d : Demand}
    {fc : FlatQExpr .bool} {la lb res : MathLowered} {vb : Int}
    (hfc : ((fc.toPhoas envQ envF).interp != 0#1) = false)
    (hrb : lb.rng.contains vb)
    (hmb : lb.mode.ok (lb.expr.toPhoas envQ envF).interp vb)
    (hok : lowerIteMathVal maxW d fc la lb = .ok res) :
    res.rng.contains vb ∧ res.mode.ok (res.expr.toPhoas envQ envF).interp vb := by
  unfold lowerIteMathVal at hok
  have hrj : (la.rng.join lb.rng).contains vb := Interval.contains_join_right hrb
  cases hcv' : (la.rng.join lb.rng).isConst? with
  | some cv =>
    simp only [hcv', Except.ok.injEq] at hok; subst hok
    have hveq := isConst_eq hcv' hrj
    rw [hveq]; exact mkConstMath_sound envQ envF cv d
  | none =>
    simp only [hcv'] at hok
    cases d with
    | mod k =>
      cases hca : coerceMod k la with
      | error _ => simp [hca] at hok
      | ok fa =>
        cases hcb : coerceMod k lb with
        | error _ => simp [hca, hcb] at hok
        | ok fb =>
          simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
          refine ⟨hrj, ?_⟩
          have hmb' := coerceMod_sound hmb hcb
          change (if (fc.toPhoas envQ envF).interp != 0#1
                  then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) =
                 BitVec.ofInt k vb
          rw [hfc]; exact hmb'
    | exact =>
      cases hchk : checkWidth maxW (la.rng.join lb.rng) with
      | error _ => simp [hchk] at hok
      | ok _ =>
        simp only [hchk] at hok
        cases hca : coerceExact (la.rng.join lb.rng).width la with
        | error _ => simp [hca] at hok
        | ok fa =>
          cases hcb : coerceExact (la.rng.join lb.rng).width lb with
          | error _ => simp [hca, hcb] at hok
          | ok fb =>
            simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
            refine ⟨hrj, ?_⟩
            have hmb' := coerceExact_sound hmb hcb
            change decodeBv (la.rng.join lb.rng).width (la.rng.join lb.rng).isSigned
              (if (fc.toPhoas envQ envF).interp != 0#1
               then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) = vb
            rw [hfc]; simp only [Bool.false_eq_true, ↓reduceIte, hmb']
            exact decodeBv_ofInt_interval hrj

theorem lowerIteBase_sound_true {envA envQ envL envF} {maxW : Nat} {qt : QType}
    {c : AExpr (.base .bool)} {a b : AExpr (.base qt)} {res : FlatQExpr qt}
    (hrel : EnvRel envA envQ envL)
    (hcv : (c.interp envA envF != 0#1) = true)
    (ihc : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d c = .ok res → LoweredOk envQ envF res (c.interp envA envF))
    (iha : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d a = .ok res → LoweredOk envQ envF res (a.interp envA envF))
    (hok : lowerExpr maxW envL .exact (.ite c a b) = .ok res) :
    LoweredOk envQ envF res ((AExpr.ite c a b).interp envA envF) := by
  obtain ⟨envT, hrt, hrelT⟩ := refineLEnv_sound hrel c true hcv
  simp only [lowerExpr, hrt] at hok
  cases hrf : refineLEnv envL c false with
  | none =>
    simp only [hrf] at hok
    simpa [LoweredOk, AExpr.interp, hcv] using iha hrelT hok
  | some envF' =>
    simp only [hrf] at hok
    cases hc : lowerExpr maxW envL .exact c with
    | error _ => simp [hc] at hok
    | ok fc =>
      cases ha : lowerExpr maxW envT .exact a with
      | error _ => simp [hc, ha] at hok
      | ok fa =>
        cases hb : lowerExpr maxW envF' .exact b with
        | error _ => simp [hc, ha, hb] at hok
        | ok fb =>
          simp only [hc, ha, hb] at hok; cases hok
          have hfc := ihc hrel hc
          change (if (fc.toPhoas envQ envF).interp != 0#1
                  then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) =
                 (if c.interp envA envF != 0#1 then a.interp envA envF else b.interp envA envF)
          rw [hfc, hcv]; exact iha hrelT ha

theorem lowerIteBase_sound_false {envA envQ envL envF} {maxW : Nat} {qt : QType}
    {c : AExpr (.base .bool)} {a b : AExpr (.base qt)} {res : FlatQExpr qt}
    (hrel : EnvRel envA envQ envL)
    (hcv : (c.interp envA envF != 0#1) = false)
    (ihc : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d c = .ok res → LoweredOk envQ envF res (c.interp envA envF))
    (ihb : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d b = .ok res → LoweredOk envQ envF res (b.interp envA envF))
    (hok : lowerExpr maxW envL .exact (.ite c a b) = .ok res) :
    LoweredOk envQ envF res ((AExpr.ite c a b).interp envA envF) := by
  obtain ⟨envF', hrf, hrelF⟩ := refineLEnv_sound hrel c false hcv
  simp only [lowerExpr, hrf] at hok
  cases hrt : refineLEnv envL c true with
  | none =>
    simp only [hrt] at hok
    simpa [LoweredOk, AExpr.interp, hcv] using ihb hrelF hok
  | some envT =>
    simp only [hrt] at hok
    cases hc : lowerExpr maxW envL .exact c with
    | error _ => simp [hc] at hok
    | ok fc =>
      cases ha : lowerExpr maxW envT .exact a with
      | error _ => simp [hc, ha] at hok
      | ok fa =>
        cases hb : lowerExpr maxW envF' .exact b with
        | error _ => simp [hc, ha, hb] at hok
        | ok fb =>
          simp only [hc, ha, hb] at hok; cases hok
          have hfc := ihc hrel hc
          change (if (fc.toPhoas envQ envF).interp != 0#1
                  then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) =
                 (if c.interp envA envF != 0#1 then a.interp envA envF else b.interp envA envF)
          rw [hfc, hcv]; exact ihb hrelF hb

theorem lowerIteNat_sound {envA envQ envL envF} {maxW : Nat} {d : Demand}
    {c : AExpr (.base .bool)} {a b : AExpr .nat} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ihc : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d c = .ok res → LoweredOk envQ envF res (c.interp envA envF))
    (iha : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d a = .ok res → LoweredOk envQ envF res (a.interp envA envF))
    (ihb : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d b = .ok res → LoweredOk envQ envF res (b.interp envA envF))
    (hok : lowerExpr maxW envL d (.ite c a b) = .ok res) :
    LoweredOk envQ envF res ((AExpr.ite c a b).interp envA envF) := by
  cases hcv : (c.interp envA envF != 0#1) with
  | true =>
    obtain ⟨envT, hrt, hrelT⟩ := refineLEnv_sound hrel c true hcv
    simp only [lowerExpr, hrt] at hok
    cases hrf : refineLEnv envL c false with
    | none => simp only [hrf] at hok; simpa [LoweredOk, AExpr.interp, hcv] using iha hrelT hok
    | some envF' =>
      simp only [hrf] at hok
      cases hc : lowerExpr maxW envL .exact c with
      | error _ => simp [hc] at hok
      | ok fc =>
        cases ha : lowerExpr maxW envT d a with
        | error _ => simp [hc, ha] at hok
        | ok la =>
          cases hb : lowerExpr maxW envF' d b with
          | error _ => simp [hc, ha, hb] at hok
          | ok lb =>
            simp only [hc, ha, hb] at hok
            have hfc := ihc hrel hc
            have ⟨hra, hma⟩ := iha hrelT ha
            simpa [LoweredOk, AExpr.interp, hcv] using
              lowerIteMathVal_sound_true (hfc.symm ▸ hcv) hra hma hok
  | false =>
    obtain ⟨envF', hrf, hrelF⟩ := refineLEnv_sound hrel c false hcv
    simp only [lowerExpr, hrf] at hok
    cases hrt : refineLEnv envL c true with
    | none => simp only [hrt] at hok; simpa [LoweredOk, AExpr.interp, hcv] using ihb hrelF hok
    | some envT =>
      simp only [hrt] at hok
      cases hc : lowerExpr maxW envL .exact c with
      | error _ => simp [hc] at hok
      | ok fc =>
        cases ha : lowerExpr maxW envT d a with
        | error _ => simp [hc, ha] at hok
        | ok la =>
          cases hb : lowerExpr maxW envF' d b with
          | error _ => simp [hc, ha, hb] at hok
          | ok lb =>
            simp only [hc, ha, hb] at hok
            have hfc := ihc hrel hc
            have ⟨hrb, hmb⟩ := ihb hrelF hb
            simpa [LoweredOk, AExpr.interp, hcv] using
              lowerIteMathVal_sound_false (hfc.symm ▸ hcv) hrb hmb hok

theorem lowerIteInt_sound {envA envQ envL envF} {maxW : Nat} {d : Demand}
    {c : AExpr (.base .bool)} {a b : AExpr .int} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ihc : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d c = .ok res → LoweredOk envQ envF res (c.interp envA envF))
    (iha : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d a = .ok res → LoweredOk envQ envF res (a.interp envA envF))
    (ihb : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d b = .ok res → LoweredOk envQ envF res (b.interp envA envF))
    (hok : lowerExpr maxW envL d (.ite c a b) = .ok res) :
    LoweredOk envQ envF res ((AExpr.ite c a b).interp envA envF) := by
  cases hcv : (c.interp envA envF != 0#1) with
  | true =>
    obtain ⟨envT, hrt, hrelT⟩ := refineLEnv_sound hrel c true hcv
    simp only [lowerExpr, hrt] at hok
    cases hrf : refineLEnv envL c false with
    | none => simp only [hrf] at hok; simpa [LoweredOk, AExpr.interp, hcv] using iha hrelT hok
    | some envF' =>
      simp only [hrf] at hok
      cases hc : lowerExpr maxW envL .exact c with
      | error _ => simp [hc] at hok
      | ok fc =>
        cases ha : lowerExpr maxW envT d a with
        | error _ => simp [hc, ha] at hok
        | ok la =>
          cases hb : lowerExpr maxW envF' d b with
          | error _ => simp [hc, ha, hb] at hok
          | ok lb =>
            simp only [hc, ha, hb] at hok
            have hfc := ihc hrel hc
            have ⟨hra, hma⟩ := iha hrelT ha
            simpa [LoweredOk, AExpr.interp, hcv] using
              lowerIteMathVal_sound_true (hfc.symm ▸ hcv) hra hma hok
  | false =>
    obtain ⟨envF', hrf, hrelF⟩ := refineLEnv_sound hrel c false hcv
    simp only [lowerExpr, hrf] at hok
    cases hrt : refineLEnv envL c true with
    | none => simp only [hrt] at hok; simpa [LoweredOk, AExpr.interp, hcv] using ihb hrelF hok
    | some envT =>
      simp only [hrt] at hok
      cases hc : lowerExpr maxW envL .exact c with
      | error _ => simp [hc] at hok
      | ok fc =>
        cases ha : lowerExpr maxW envT d a with
        | error _ => simp [hc, ha] at hok
        | ok la =>
          cases hb : lowerExpr maxW envF' d b with
          | error _ => simp [hc, ha, hb] at hok
          | ok lb =>
            simp only [hc, ha, hb] at hok
            have hfc := ihc hrel hc
            have ⟨hrb, hmb⟩ := ihb hrelF hb
            simpa [LoweredOk, AExpr.interp, hcv] using
              lowerIteMathVal_sound_false (hfc.symm ▸ hcv) hrb hmb hok

theorem lowerVar_sound {envA envQ envL envF} {maxW : Nat} {t : AType} {idx : Nat}
    {d : Demand} {res : Lowered t}
    (hrel : EnvRel envA envQ envL)
    (hok : lowerExpr maxW envL d (.var t idx) = .ok res) :
    LoweredOk envQ envF res ((AExpr.var t idx).interp envA envF) := by
  cases t with
  | base qt =>
    simp only [lowerExpr] at hok
    cases hlu : lookupLEnv envL idx with
    | none => simp [hlu] at hok
    | some ent =>
      cases ent with
      | base qt' =>
        simp only [hlu] at hok
        by_cases heq : qt' = qt
        · subst heq; simp only [↓reduceDIte] at hok; cases hok
          exact lookup_base hrel idx qt' hlu
        · simp [heq] at hok
      | math _ _ _ => simp [hlu] at hok
  | nat =>
    simp only [lowerExpr] at hok
    cases hlu : lookupLEnv envL idx with
    | none => simp [hlu] at hok
    | some ent =>
      cases ent with
      | base _ => simp [hlu] at hok
      | math ta r m =>
        cases ta with
        | base _ => simp [hlu] at hok
        | nat => simp only [hlu] at hok; cases hok; exact lookup_nat hrel idx r m hlu
        | int => simp [hlu] at hok
  | int =>
    simp only [lowerExpr] at hok
    cases hlu : lookupLEnv envL idx with
    | none => simp [hlu] at hok
    | some ent =>
      cases ent with
      | base _ => simp [hlu] at hok
      | math ta r m =>
        cases ta with
        | base _ => simp [hlu] at hok
        | nat => simp [hlu] at hok
        | int => simp only [hlu] at hok; cases hok; exact lookup_int hrel idx r m hlu

theorem lowerNatModPow2_sound {envA envQ envL envF} {maxW k : Nat} {e : AExpr .nat}
    {d : Demand} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ih : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d e = .ok res → LoweredOk envQ envF res (e.interp envA envF))
    (hok : lowerExpr maxW envL d (.natModPow2 k e) = .ok res) :
    LoweredOk envQ envF res ((AExpr.natModPow2 k e).interp envA envF) := by
  simp only [lowerExpr] at hok
  by_cases hk0 : k = 0
  · subst hk0; simp only [beq_self_eq_true, ↓reduceIte] at hok
    cases hok; simpa [LoweredOk, AExpr.interp] using mkConstMath_sound envQ envF 0 d
  · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hok
    cases he : lowerExpr maxW envL (.mod k) e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih hrel he
      have hr' : (le.rng.emodPow2 k).contains ((e.interp envA envF % 2 ^ k : Nat) : Int) := by
        have := Interval.contains_emodPow2 k hr
        rwa [← Int.natCast_emod] at this
      cases hc : (le.rng.emodPow2 k).isConst? with
      | some c =>
        simp only [hc, Except.ok.injEq] at hok; subst hok
        have hvc := isConst_eq hc hr'
        change (mkConstMath c d).rng.contains ((e.interp envA envF % 2 ^ k : Nat) : Int) ∧
               (mkConstMath c d).mode.ok ((mkConstMath c d).expr.toPhoas envQ envF).interp
                 ((e.interp envA envF % 2 ^ k : Nat) : Int)
        rw [hvc]; exact mkConstMath_sound envQ envF c d
      | none =>
        simp only [hc] at hok
        cases hcm : coerceMod k le with
        | error _ => simp [hcm] at hok
        | ok fk =>
          simp only [hcm, Except.ok.injEq] at hok; subst hok
          refine ⟨hr', ?_⟩
          have hfk := coerceMod_sound hm hcm
          change decodeBv k false (fk.toPhoas envQ envF).interp =
            ((e.interp envA envF % 2 ^ k : Nat) : Int)
          simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, hfk,
            BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem lowerIntNeg_sound {envA envQ envL envF} {maxW : Nat} {e : AExpr .int}
    {d : Demand} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ih : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d e = .ok res → LoweredOk envQ envF res (e.interp envA envF))
    (hok : lowerExpr maxW envL d (.intNeg e) = .ok res) :
    LoweredOk envQ envF res ((AExpr.intNeg e).interp envA envF) := by
  simp only [lowerExpr] at hok
  cases he : lowerExpr maxW envL d e with
  | error _ => simp [he] at hok
  | ok le =>
    simp only [he] at hok
    have ⟨hr, hm⟩ := ih hrel he
    have hr' := Interval.contains_neg hr
    cases hc : le.rng.neg.isConst? with
    | some c =>
      simp only [hc, Except.ok.injEq] at hok; subst hok
      have hvc := isConst_eq hc hr'
      simpa [LoweredOk, AExpr.interp, hvc] using mkConstMath_sound envQ envF c d
    | none =>
      simp only [hc] at hok
      cases d with
      | mod k =>
        cases hcm : coerceMod k le with
        | error _ => simp [hcm] at hok
        | ok fe =>
          simp only [hcm, Except.ok.injEq] at hok; subst hok
          refine ⟨hr', ?_⟩
          change -(fe.toPhoas envQ envF).interp = BitVec.ofInt k (-(e.interp envA envF))
          rw [coerceMod_sound hm hcm, ofInt_neg_hom]
      | exact =>
        cases hcw : checkWidth maxW le.rng.neg with
        | error _ => simp [hcw] at hok
        | ok _ =>
          simp only [hcw] at hok
          cases hce : coerceExact le.rng.neg.width le with
          | error _ => simp [hce] at hok
          | ok fe =>
            simp only [hce] at hok; cases hok
            refine ⟨hr', ?_⟩
            change decodeBv _ _ (-(fe.toPhoas envQ envF).interp) = _
            rw [coerceExact_sound hm hce, ofInt_neg_hom]
            exact decodeBv_ofInt_interval hr'

theorem lowerIntEmodPow2_sound {envA envQ envL envF} {maxW k : Nat} {e : AExpr .int}
    {d : Demand} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ih : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d e = .ok res → LoweredOk envQ envF res (e.interp envA envF))
    (hok : lowerExpr maxW envL d (.intEmodPow2 k e) = .ok res) :
    LoweredOk envQ envF res ((AExpr.intEmodPow2 k e).interp envA envF) := by
  simp only [lowerExpr] at hok
  by_cases hk0 : k = 0
  · subst hk0; simp only [beq_self_eq_true, ↓reduceIte] at hok; cases hok
    have h1 : e.interp envA envF % ((2 ^ 0 : Nat) : Int) = 0 := by
      change e.interp envA envF % 1 = 0; exact Int.emod_one _
    simpa [LoweredOk, AExpr.interp, h1] using mkConstMath_sound envQ envF 0 d
  · simp only [beq_false_of_ne hk0, Bool.false_eq_true, ↓reduceIte] at hok
    cases he : lowerExpr maxW envL (.mod k) e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih hrel he
      have hnn : 0 ≤ e.interp envA envF % ((2 ^ k : Nat) : Int) :=
        Int.emod_nonneg (e.interp envA envF) (by have := Nat.two_pow_pos k; omega)
      have hr' : (le.rng.emodPow2 k).contains ((e.interp envA envF % ((2 ^ k : Nat) : Int)).toNat :
        Int) := by
        rw [Int.toNat_of_nonneg hnn]
        exact Interval.contains_emodPow2 k hr
      cases hc : (le.rng.emodPow2 k).isConst? with
      | some c =>
        simp only [hc, Except.ok.injEq] at hok; subst hok
        have hvc := isConst_eq hc hr'
        change (mkConstMath c d).rng.contains ((e.interp envA envF % ((2 ^ k : Nat) : Int)).toNat :
          Int) ∧
               (mkConstMath c d).mode.ok ((mkConstMath c d).expr.toPhoas envQ envF).interp
                 ((e.interp envA envF % ((2 ^ k : Nat) : Int)).toNat : Int)
        rw [hvc]; exact mkConstMath_sound envQ envF c d
      | none =>
        simp only [hc] at hok
        cases hcm : coerceMod k le with
        | error _ => simp [hcm] at hok
        | ok fk =>
          simp only [hcm, Except.ok.injEq] at hok; subst hok
          refine ⟨hr', ?_⟩
          have hfk := coerceMod_sound hm hcm
          change decodeBv k false (fk.toPhoas envQ envF).interp =
                 ((e.interp envA envF % ((2 ^ k : Nat) : Int)).toNat : Int)
          simp only [decodeBv, Bool.false_eq_true, ↓reduceIte, hfk, BitVec.toNat_ofInt]

theorem lowerGetNat_sound {envA envQ envL envF} {maxW n : Nat} {qt : QType}
    {arr : AExpr (.base (.array qt n))} {i : AExpr .nat} {d : Demand}
    {res : FlatQExpr qt}
    (hrel : EnvRel envA envQ envL)
    (iharr : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d arr = .ok res → LoweredOk envQ envF res (arr.interp envA envF))
    (ihi : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d i = .ok res → LoweredOk envQ envF res (i.interp envA envF))
    (hok : lowerExpr maxW envL d (.getNat arr i) = .ok res) :
    LoweredOk envQ envF res ((AExpr.getNat arr i).interp envA envF) := by
  simp only [lowerExpr] at hok
  cases harr : lowerExpr maxW envL .exact arr with
  | error _ => simp [harr] at hok
  | ok farr =>
    cases hi : lowerExpr maxW envL .exact i with
    | error _ => simp [harr, hi] at hok
    | ok li =>
      simp only [harr, hi] at hok
      cases hce : coerceExact li.rng.width li with
      | error _ => simp [hce] at hok
      | ok fi =>
        simp only [hce] at hok; cases hok
        have ⟨hri, hmi⟩ := ihi hrel hi
        have hfi := coerceExact_sound hmi hce
        have hnat : (fi.toPhoas envQ envF).interp.toNat = i.interp envA envF := by
          rw [hfi]; exact decode_ofInt_nat_lt (nat_lt_pow_width hri)
        change (farr.toPhoas envQ envF).interp.getD _ (fi.toPhoas envQ envF).interp.toNat =
               (arr.interp envA envF).getD _ (i.interp envA envF)
        rw [iharr hrel harr, hnat]; rfl

theorem lowerNatShlConst_sound {envA envQ envL envF} {maxW k : Nat} {e : AExpr .nat}
    {d : Demand} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ih : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d e = .ok res → LoweredOk envQ envF res (e.interp envA envF))
    (hok : lowerExpr maxW envL d (.natShlConst k e) = .ok res) :
    LoweredOk envQ envF res ((AExpr.natShlConst k e).interp envA envF) := by
  simp only [lowerExpr] at hok
  cases d with
  | exact =>
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih hrel he
      simpa [LoweredOk, AExpr.interp, Int.natCast_mul] using lowerShlConstVal_sound hr hm hok
  | mod m =>
    cases he : lowerExpr maxW envL (if k < m then .mod (m - k) else .mod 0) e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih hrel he
      simpa [LoweredOk, AExpr.interp, Int.natCast_mul] using lowerShlConstVal_sound hr hm hok
-- Exact Int operations

theorem lowerIntShlConst_sound {envA envQ envL envF} {maxW k : Nat} {e : AExpr .int}
    {d : Demand} {res : MathLowered}
    (hrel : EnvRel envA envQ envL)
    (ih : ∀ {envA envQ envL d res}, EnvRel envA envQ envL →
      lowerExpr maxW envL d e = .ok res → LoweredOk envQ envF res (e.interp envA envF))
    (hok : lowerExpr maxW envL d (.intShlConst k e) = .ok res) :
    LoweredOk envQ envF res ((AExpr.intShlConst k e).interp envA envF) := by
  simp only [lowerExpr] at hok
  cases d with
  | exact =>
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih hrel he
      exact lowerShlConstVal_sound hr hm hok
  | mod m =>
    cases he : lowerExpr maxW envL (if k < m then .mod (m - k) else .mod 0) e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih hrel he
      exact lowerShlConstVal_sound hr hm hok
-- Comparisons

end

end LeanQbe.T.Examples.Quartz.Agate
