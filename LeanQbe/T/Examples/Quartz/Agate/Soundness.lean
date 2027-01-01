/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Agate.SoundnessBase
public import LeanQbe.T.Examples.Quartz.Agate.SoundnessExpr
meta import LeanQbe.T.Native.Std3Guard

/-!
# End-to-End Agate Compiler Soundness & Automatic `QFns.Wf` (`Agate.Soundness`)

Proves `lowerExpr_sound`, `lowerEExpr_sound`, `compileAgateBody_sound`, `compileAgate_sound`,
and `compileAgate_wf` strictly `<= std3` (`#assert_std3`, zero sorry).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option compiler.extract_closed false

namespace LeanQbe.T.Examples.Quartz.Agate

open LeanQbe.T.Examples.Quartz

public section

theorem lowerExpr_sound {maxW : Nat} {t : AType} (e : AExpr t) :
    ∀ {envA envQ envL envF} {d : Demand} {res : Lowered t},
      EnvRel envA envQ envL →
      lowerExpr maxW envL d e = .ok res →
      LoweredOk envQ envF res (e.interp envA envF) := by
  induction e with
  | const c =>
    intro _ _ _ _ _ _ _ hok
    simp only [lowerExpr] at hok; cases hok; rfl
  | natLit n =>
    intro _ envQ _ envF d res _ hok
    simp only [lowerExpr] at hok; cases hok
    exact mkConstMath_sound envQ envF (n : Int) d
  | intLit z =>
    intro _ envQ _ envF d res _ hok
    simp only [lowerExpr] at hok; cases hok
    exact mkConstMath_sound envQ envF z d
  | var t idx =>
    intro envA envQ envL envF d res hrel hok; exact lowerVar_sound hrel hok
  | toNat e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok fe =>
      simp only [he] at hok; cases hok
      have h1 := ih (envF := envF) hrel he
      simp only [LoweredOk, AExpr.interp] at h1 ⊢
      rw [h1]
      exact decodeBv_ofBvUnsigned (e.interp envA envF)
  | toInt e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok fe =>
      simp only [he] at hok; cases hok
      have h1 := ih (envF := envF) hrel he
      simp only [LoweredOk, AExpr.interp] at h1 ⊢
      rw [h1]
      exact decodeBv_ofBvSigned (e.interp envA envF)
  | natToInt e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL d e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok; cases hok
      exact ih hrel he
  | ofNat w e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL (.mod w) e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok
      have ⟨_, hm⟩ := ih (envF := envF) hrel he
      have hcm := coerceMod_sound hm hok
      simpa [LoweredOk, AExpr.interp, BitVec.ofInt_natCast] using hcm
  | ofInt w e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL (.mod w) e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok
      have ⟨_, hm⟩ := ih (envF := envF) hrel he
      exact coerceMod_sound hm hok
  | fitU w e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok
      cases hfit : ml.rng.fitsUnsigned w with
      | true =>
        simp only [hfit, ↓reduceIte] at hok
        have ⟨_, hm⟩ := ih (envF := envF) hrel he
        have hcm := coerceMod_sound hm hok
        simpa [LoweredOk, AExpr.interp, BitVec.ofInt_natCast] using hcm
      | false => simp [hfit] at hok
  | fitS w e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok
      cases hfit : ml.rng.fitsSigned w with
      | true =>
        simp only [hfit, ↓reduceIte] at hok
        have ⟨_, hm⟩ := ih (envF := envF) hrel he
        exact coerceMod_sound hm hok
      | false => simp [hfit] at hok
  | clampU w e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih (envF := envF) hrel he
      exact lowerClampUVal_sound hr hm hok
  | clampS w e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok ml =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih (envF := envF) hrel he
      exact lowerClampSVal_sound hr hm hok
  | natAdd a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL d a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL d b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp, Int.natCast_add] using
          lowerAddSub_sound (isSub := false) hra hma hrb hmb hok
  | natSub a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        exact lowerNatSubVal_sound hra hma hrb hmb hok
  | natMul a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL d a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL d b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp, Int.natCast_mul] using
          lowerMul_sound hra hma hrb hmb hok
  | natMin a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        have h := lowerMinMax_sound (isMax := false) hra hma hrb hmb hok
        have hmin : ((min (a.interp envA envF) (b.interp envA envF) : Nat) : Int) =
                    min (a.interp envA envF : Int) (b.interp envA envF : Int) := by omega
        simpa [LoweredOk, AExpr.interp, hmin] using h
  | natMax a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        have h := lowerMinMax_sound (isMax := true) hra hma hrb hmb hok
        have hmax : ((max (a.interp envA envF) (b.interp envA envF) : Nat) : Int) =
                    max (a.interp envA envF : Int) (b.interp envA envF : Int) := by omega
        simpa [LoweredOk, AExpr.interp, hmax] using h
  | natDivPow2 k e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih (envF := envF) hrel he
      exact lowerNatDivPow2Val_sound hr hm hok
  | natModPow2 k e ih =>
    intro envA envQ envL envF d res hrel hok; exact lowerNatModPow2_sound hrel (ih (envF :=
      envF)) hok
  | natShlConst k e ih =>
    intro envA envQ envL envF d res hrel hok
    exact lowerNatShlConst_sound hrel (ih (envF := envF)) hok
  | intAdd a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL d a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL d b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        exact lowerAddSub_sound (isSub := false) hra hma hrb hmb hok
  | intSub a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL d a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL d b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        exact lowerAddSub_sound (isSub := true) hra hma hrb hmb hok
  | intMul a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL d a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL d b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        exact lowerMul_sound hra hma hrb hmb hok
  | intMin a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        exact lowerMinMax_sound (isMax := false) hra hma hrb hmb hok
  | intMax a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
        have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        exact lowerMinMax_sound (isMax := true) hra hma hrb hmb hok
  | intNeg e ih =>
    intro envA envQ envL envF d res hrel hok; exact lowerIntNeg_sound hrel (ih (envF := envF)) hok
  | intNatAbs e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih (envF := envF) hrel he
      exact lowerIntNatAbsVal_sound hr hm hok
  | intEdivPow2 k e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok le =>
      simp only [he] at hok
      have ⟨hr, hm⟩ := ih (envF := envF) hrel he
      exact lowerIntEdivPow2Val_sound hr hm hok
  | intEmodPow2 k e ih =>
    intro envA envQ envL envF d res hrel hok; exact lowerIntEmodPow2_sound hrel (ih (envF :=
      envF)) hok
  | intShlConst k e ih =>
    intro envA envQ envL envF d res hrel hok
    exact lowerIntShlConst_sound hrel (ih (envF := envF)) hok
  | natEq a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha; have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        have hc := lowerCmp_sound (kind := 0) hra hma hrb hmb hok
        simp only [beq_self_eq_true, ↓reduceIte] at hc
        have heq : ((a.interp envA envF : Int) == (b.interp envA envF : Int)) =
                   (a.interp envA envF == b.interp envA envF) := by
          by_cases h : a.interp envA envF = b.interp envA envF
          · simp [h]
          · rw [beq_false_of_ne h]; exact beq_false_of_ne (fun h' => h (Int.natCast_inj.mp h'))
        simpa [LoweredOk, AExpr.interp, heq] using hc
  | natLt a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha; have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp] using lowerCmp_sound (kind := 1) hra hma hrb hmb hok
  | natLe a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha; have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp] using lowerCmp_sound (kind := 2) hra hma hrb hmb hok
  | intEq a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha; have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp] using lowerCmp_sound (kind := 0) hra hma hrb hmb hok
  | intLt a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha; have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp] using lowerCmp_sound (kind := 1) hra hma hrb hmb hok
  | intLe a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok la =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok lb =>
        simp only [ha, hb] at hok
        have ⟨hra, hma⟩ := iha (envF := envF) hrel ha; have ⟨hrb, hmb⟩ := ihb (envF := envF) hrel hb
        simpa [LoweredOk, AExpr.interp] using lowerCmp_sound (kind := 2) hra hma hrb hmb hok
  -- Hardware ops & Nat-indexed upgrades
  | get p r i ihr ihi =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases hr : lowerExpr maxW envL .exact r with
    | error _ => simp [hr] at hok
    | ok fr =>
      cases hi : lowerExpr maxW envL .exact i with
      | error _ => simp [hr, hi] at hok
      | ok fi =>
        simp only [hr, hi] at hok; cases hok
        change p.get (fr.toPhoas envQ envF).interp (fi.toPhoas envQ envF).interp =
               p.get (r.interp envA envF) (i.interp envA envF)
        rw [ihr hrel hr, ihi hrel hi]
  | getNat arr i iharr ihi =>
    intro envA envQ envL envF d res hrel hok
    exact lowerGetNat_sound hrel (iharr (envF := envF)) (ihi (envF := envF)) hok
  | shNat kind x sh ihx ihsh =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases hx : lowerExpr maxW envL .exact x with
    | error _ => simp [hx] at hok
    | ok fx =>
      cases hsh : lowerExpr maxW envL .exact sh with
      | error _ => simp [hx, hsh] at hok
      | ok lsh =>
        simp only [hx, hsh] at hok
        have hfx := ihx (envF := envF) hrel hx
        have ⟨hrsh, hmsh⟩ := ihsh (envF := envF) hrel hsh
        exact lowerShNatVal_sound hfx hrsh hmsh hok
  | qUnop op e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok fe =>
      simp only [he] at hok; cases hok
      change op.interp (fe.toPhoas envQ envF).interp = op.interp (e.interp envA envF)
      rw [ih hrel he]
  | qBinop op a b iha ihb =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases ha : lowerExpr maxW envL .exact a with
    | error _ => simp [ha] at hok
    | ok fa =>
      cases hb : lowerExpr maxW envL .exact b with
      | error _ => simp [ha, hb] at hok
      | ok fb =>
        simp only [ha, hb] at hok; cases hok
        change op.interp (fa.toPhoas envQ envF).interp (fb.toPhoas envQ envF).interp =
               op.interp (a.interp envA envF) (b.interp envA envF)
        rw [iha hrel ha, ihb hrel hb]
  | ite c a b ihc iha ihb =>
    rename_i t
    intro envA envQ envL envF d res hrel hok
    cases t with
    | base qt =>
      cases hcv : (c.interp envA envF != 0#1) with
      | true =>
        exact lowerIteBase_sound_true hrel hcv (ihc (envF := envF)) (iha (envF := envF)) hok
      | false =>
        exact lowerIteBase_sound_false hrel hcv (ihc (envF := envF)) (ihb (envF := envF)) hok
    | nat =>
      exact lowerIteNat_sound hrel (ihc (envF := envF)) (iha (envF := envF)) (ihb (envF := envF))
        hok
    | int =>
      exact lowerIteInt_sound hrel (ihc (envF := envF)) (iha (envF := envF)) (ihb (envF := envF))
        hok
  | call fidx e ih =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerExpr] at hok
    cases he : lowerExpr maxW envL .exact e with
    | error _ => simp [he] at hok
    | ok fe =>
      simp only [he] at hok; cases hok
      change (lookupFlatCall envF fidx (fe.toPhoas envQ envF)).interp =
             lookupACall envF fidx (e.interp envA envF)
      rw [lookupFlatCall_interp, ih hrel he]

private theorem flat_ite_interp {t : QType} (envQ : FlatVarEnv QType.interp) (envF : AFnEnv)
    (c : FlatQExpr .bool) (a b : FlatQEExpr t) :
    ((FlatQEExpr.ite c a b).toPhoas envQ envF).interp =
    if (c.toPhoas envQ envF).interp != 0#1 then (a.toPhoas envQ envF).interp
    else (b.toPhoas envQ envF).interp := rfl

private theorem qeexpr_case_interp {l r t : QType}
    (s : QExpr QType.interp QType.interpFn (.either l r))
    (onL : l.interp → QEExpr QType.interp QType.interpFn t)
    (onR : r.interp → QEExpr QType.interp QType.interpFn t) :
    (QEExpr.case s onL onR).interp =
    match s.interp with | .inl v => (onL v).interp | .inr v => (onR v).interp := by
  simp only [QEExpr.interp]
  cases s.interp <;> rfl

private theorem flat_case_interp {l r t : QType} (envQ : FlatVarEnv QType.interp) (envF : AFnEnv)
    (s : FlatQExpr (.either l r)) (onL onR : FlatQEExpr t) :
    ((FlatQEExpr.case s onL onR).toPhoas envQ envF).interp =
    match (s.toPhoas envQ envF).interp with
    | .inl v => (onL.toPhoas (⟨l, v⟩ :: envQ) envF).interp
    | .inr v => (onR.toPhoas (⟨r, v⟩ :: envQ) envF).interp :=
  qeexpr_case_interp (s.toPhoas envQ envF)
    (fun v => onL.toPhoas (⟨l, v⟩ :: envQ) envF)
    (fun v => onR.toPhoas (⟨r, v⟩ :: envQ) envF)

private theorem wrapLetE_sound {envQ envF} {h : String} {qt : QType} {a : FlatQExpr qt}
    {t : AType} {b : ELowered t} {v : t.interp}
    (hb : ELoweredOk (⟨qt, (a.toPhoas envQ envF).interp⟩ :: envQ) envF b v) :
    ELoweredOk envQ envF (wrapLetE h a b) v := by
  cases t <;> exact hb

private theorem wrapBind_sound {envQ envF} {h : String} {qt : QType} {a : FlatQEExpr qt}
    {t : AType} {b : ELowered t} {v : t.interp}
    (hb : ELoweredOk (⟨qt, (a.toPhoas envQ envF).interp⟩ :: envQ) envF b v) :
    ELoweredOk envQ envF (wrapBind h a b) v := by
  cases t <;> exact hb

private theorem joinMathE_left {envQOuter envQBranch envF} {maxW : Nat} {d : Demand}
    {mkNode : ∀ {qt}, FlatQEExpr qt → FlatQEExpr qt → FlatQEExpr qt}
    {la lb res : MathELowered} {v : Int}
    (hNode : ∀ {qt} (fa fb : FlatQEExpr qt),
      ((mkNode fa fb).toPhoas envQOuter envF).interp = (fa.toPhoas envQBranch envF).interp)
    (hra : la.rng.contains v) (hma : la.mode.ok (la.expr.toPhoas envQBranch envF).interp v)
    (hok : joinMathE maxW d mkNode la lb = .ok res) :
    res.rng.contains v ∧ res.mode.ok (res.expr.toPhoas envQOuter envF).interp v := by
  unfold joinMathE at hok
  have hrj := Interval.contains_join_left hra (b := lb.rng)
  cases d with
  | mod k =>
    cases hca : coerceEMod k la with
    | error _ => simp [hca] at hok
    | ok fa =>
      cases hcb : coerceEMod k lb with
      | error _ => simp [hca, hcb] at hok
      | ok fb =>
        simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
        refine ⟨hrj, ?_⟩
        simp only [ValMode.ok, hNode]
        exact coerceEMod_sound hma hca
  | exact =>
    cases hcw : checkWidth maxW (la.rng.join lb.rng) with
    | error _ => simp [hcw] at hok
    | ok _ =>
      simp only [hcw] at hok
      cases hca : coerceEExact (la.rng.join lb.rng).width la with
      | error _ => simp [hca] at hok
      | ok fa =>
        cases hcb : coerceEExact (la.rng.join lb.rng).width lb with
        | error _ => simp [hca, hcb] at hok
        | ok fb =>
          simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
          refine ⟨hrj, ?_⟩
          simp only [ValMode.ok, hNode]
          rw [coerceEExact_sound hma hca]
          exact decodeBv_ofInt_interval hrj

private theorem joinMathE_right {envQOuter envQBranch envF} {maxW : Nat} {d : Demand}
    {mkNode : ∀ {qt}, FlatQEExpr qt → FlatQEExpr qt → FlatQEExpr qt}
    {la lb res : MathELowered} {v : Int}
    (hNode : ∀ {qt} (fa fb : FlatQEExpr qt),
      ((mkNode fa fb).toPhoas envQOuter envF).interp = (fb.toPhoas envQBranch envF).interp)
    (hrb : lb.rng.contains v) (hmb : lb.mode.ok (lb.expr.toPhoas envQBranch envF).interp v)
    (hok : joinMathE maxW d mkNode la lb = .ok res) :
    res.rng.contains v ∧ res.mode.ok (res.expr.toPhoas envQOuter envF).interp v := by
  unfold joinMathE at hok
  have hrj := Interval.contains_join_right hrb (a := la.rng)
  cases d with
  | mod k =>
    cases hca : coerceEMod k la with
    | error _ => simp [hca] at hok
    | ok fa =>
      cases hcb : coerceEMod k lb with
      | error _ => simp [hca, hcb] at hok
      | ok fb =>
        simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
        refine ⟨hrj, ?_⟩
        simp only [ValMode.ok, hNode]
        exact coerceEMod_sound hmb hcb
  | exact =>
    cases hcw : checkWidth maxW (la.rng.join lb.rng) with
    | error _ => simp [hcw] at hok
    | ok _ =>
      simp only [hcw] at hok
      cases hca : coerceEExact (la.rng.join lb.rng).width la with
      | error _ => simp [hca] at hok
      | ok fa =>
        cases hcb : coerceEExact (la.rng.join lb.rng).width lb with
        | error _ => simp [hca, hcb] at hok
        | ok fb =>
          simp only [hca, hcb, Except.ok.injEq] at hok; subst hok
          refine ⟨hrj, ?_⟩
          simp only [ValMode.ok, hNode]
          rw [coerceEExact_sound hmb hcb]
          exact decodeBv_ofInt_interval hrj

set_option maxHeartbeats 600000 in
theorem lowerEExpr_sound {maxW : Nat} {t : AType} (e : AEExpr t) :
    ∀ {envA envQ envL envF} {d : Demand} {res : ELowered t},
      EnvRel envA envQ envL →
      lowerEExpr maxW envL d e = .ok res →
      ELoweredOk envQ envF res (e.interp envA envF) := by
  induction e with
  | ret e =>
    rename_i t
    intro envA envQ envL envF d res hrel hok
    cases t with
    | base _ =>
      simp only [lowerEExpr] at hok
      cases he : lowerExpr maxW envL .exact e with
      | error _ => simp [he] at hok
      | ok fe =>
        simp only [he] at hok; cases hok
        exact lowerExpr_sound e hrel he
    | nat =>
      simp only [lowerEExpr] at hok
      cases he : lowerExpr maxW envL d e with
      | error _ => simp [he] at hok
      | ok ml =>
        simp only [he] at hok; cases hok
        exact lowerExpr_sound e hrel he
    | int =>
      simp only [lowerEExpr] at hok
      cases he : lowerExpr maxW envL d e with
      | error _ => simp [he] at hok
      | ok ml =>
        simp only [he] at hok; cases hok
        exact lowerExpr_sound e hrel he
  | letE h a body ihb =>
    rename_i tx t
    intro envA envQ envL envF d res hrel hok
    cases tx with
    | base qt =>
      simp only [lowerEExpr] at hok
      cases ha : lowerExpr maxW envL .exact a with
      | error _ => simp [ha] at hok
      | ok fa =>
        cases hb : lowerEExpr maxW (.base qt :: envL) d body with
        | error _ => simp [ha, hb] at hok
        | ok fb =>
          simp only [ha, hb, Except.ok.injEq] at hok; subst hok
          have hfa := lowerExpr_sound a (envF := envF) hrel ha
          have hrel' : EnvRel (⟨.base qt, a.interp envA envF⟩ :: envA)
                              (⟨qt, (fa.toPhoas envQ envF).interp⟩ :: envQ) (.base qt :: envL) := by
            rw [hfa]; exact .consBase hrel
          exact wrapLetE_sound (ihb hrel' hb)
    | nat =>
      simp only [lowerEExpr] at hok
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      cases ha : lowerExpr maxW envL dA a with
      | error _ => simp [ha, dA] at hok
      | ok la =>
        simp only [dA] at ha
        cases hb : lowerEExpr maxW (.math .nat la.rng la.mode :: envL) d body with
        | error _ => simp [ha, hb] at hok
        | ok fb =>
          simp only [ha, hb, Except.ok.injEq] at hok; subst hok
          have ⟨hra, hma⟩ := lowerExpr_sound a (envF := envF) hrel ha
          have hrel' : EnvRel (⟨.nat, a.interp envA envF⟩ :: envA)
                              (⟨.bits la.mode.width, (la.expr.toPhoas envQ envF).interp⟩ :: envQ)
                              (.math .nat la.rng la.mode :: envL) :=
            .consNat hra hma hrel
          exact wrapLetE_sound (ihb hrel' hb)
    | int =>
      simp only [lowerEExpr] at hok
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      cases ha : lowerExpr maxW envL dA a with
      | error _ => simp [ha, dA] at hok
      | ok la =>
        simp only [dA] at ha
        cases hb : lowerEExpr maxW (.math .int la.rng la.mode :: envL) d body with
        | error _ => simp [ha, hb] at hok
        | ok fb =>
          simp only [ha, hb, Except.ok.injEq] at hok; subst hok
          have ⟨hra, hma⟩ := lowerExpr_sound a (envF := envF) hrel ha
          have hrel' : EnvRel (⟨.int, a.interp envA envF⟩ :: envA)
                              (⟨.bits la.mode.width, (la.expr.toPhoas envQ envF).interp⟩ :: envQ)
                              (.math .int la.rng la.mode :: envL) :=
            .consInt hra hma hrel
          exact wrapLetE_sound (ihb hrel' hb)
  | bind h a body iha ihb =>
    rename_i tx t
    intro envA envQ envL envF d res hrel hok
    cases tx with
    | base qt =>
      simp only [lowerEExpr] at hok
      cases ha : lowerEExpr maxW envL .exact a with
      | error _ => simp [ha] at hok
      | ok fa =>
        cases hb : lowerEExpr maxW (.base qt :: envL) d body with
        | error _ => simp [ha, hb] at hok
        | ok fb =>
          simp only [ha, hb, Except.ok.injEq] at hok; subst hok
          have hfa := iha (envF := envF) hrel ha
          have hrel' : EnvRel (⟨.base qt, a.interp envA envF⟩ :: envA)
                              (⟨qt, (fa.toPhoas envQ envF).interp⟩ :: envQ) (.base qt :: envL) := by
            rw [hfa]; exact .consBase hrel
          exact wrapBind_sound (ihb hrel' hb)
    | nat =>
      simp only [lowerEExpr] at hok
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      cases ha : lowerEExpr maxW envL dA a with
      | error _ => simp [ha, dA] at hok
      | ok la =>
        simp only [dA] at ha
        cases hb : lowerEExpr maxW (.math .nat la.rng la.mode :: envL) d body with
        | error _ => simp [ha, hb] at hok
        | ok fb =>
          simp only [ha, hb, Except.ok.injEq] at hok; subst hok
          have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
          have hrel' : EnvRel (⟨.nat, a.interp envA envF⟩ :: envA)
                              (⟨.bits la.mode.width, (la.expr.toPhoas envQ envF).interp⟩ :: envQ)
                              (.math .nat la.rng la.mode :: envL) :=
            .consNat hra hma hrel
          exact wrapBind_sound (ihb hrel' hb)
    | int =>
      simp only [lowerEExpr] at hok
      let dA := (varDemandEExpr 4 0 d body).getD .exact
      cases ha : lowerEExpr maxW envL dA a with
      | error _ => simp [ha, dA] at hok
      | ok la =>
        simp only [dA] at ha
        cases hb : lowerEExpr maxW (.math .int la.rng la.mode :: envL) d body with
        | error _ => simp [ha, hb] at hok
        | ok fb =>
          simp only [ha, hb, Except.ok.injEq] at hok; subst hok
          have ⟨hra, hma⟩ := iha (envF := envF) hrel ha
          have hrel' : EnvRel (⟨.int, a.interp envA envF⟩ :: envA)
                              (⟨.bits la.mode.width, (la.expr.toPhoas envQ envF).interp⟩ :: envQ)
                              (.math .int la.rng la.mode :: envL) :=
            .consInt hra hma hrel
          exact wrapBind_sound (ihb hrel' hb)
  | ite c a b iha ihb =>
    rename_i t
    intro envA envQ envL envF d res hrel hok
    cases hcv : (c.interp envA envF != 0#1) with
    | true =>
      obtain ⟨envT, hrt, hrelT⟩ := refineLEnv_sound hrel c true hcv
      cases t with
      | base qt =>
        simp only [lowerEExpr, hrt] at hok
        cases hrf : refineLEnv envL c false with
        | none =>
          simp only [hrf] at hok
          simpa [ELoweredOk, AEExpr.interp, hcv] using iha hrelT hok
        | some envF' =>
          simp only [hrf] at hok
          cases hc : lowerExpr maxW envL .exact c with
          | error _ => simp [hc] at hok
          | ok fc =>
            cases ha : lowerEExpr maxW envT .exact a with
            | error _ => simp [hc, ha] at hok
            | ok fa =>
              cases hb : lowerEExpr maxW envF' .exact b with
              | error _ => simp [hc, ha, hb] at hok
              | ok fb =>
                simp only [hc, ha, hb] at hok; cases hok
                have hfc := lowerExpr_sound c (envF := envF) hrel hc
                change (if (fc.toPhoas envQ envF).interp != 0#1
                        then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) =
                       (if c.interp envA envF != 0#1 then a.interp envA envF
                         else b.interp envA envF)
                rw [hfc, hcv]; exact iha hrelT ha
      | nat =>
        simp only [lowerEExpr, hrt] at hok
        cases hrf : refineLEnv envL c false with
        | none =>
          simp only [hrf] at hok
          simpa [ELoweredOk, AEExpr.interp, hcv] using iha hrelT hok
        | some envF' =>
          simp only [hrf] at hok
          cases hc : lowerExpr maxW envL .exact c with
          | error _ => simp [hc] at hok
          | ok fc =>
            cases ha : lowerEExpr maxW envT d a with
            | error _ => simp [hc, ha] at hok
            | ok la =>
              cases hb : lowerEExpr maxW envF' d b with
              | error _ => simp [hc, ha, hb] at hok
              | ok lb =>
                simp only [hc, ha, hb] at hok
                have hfc := lowerExpr_sound c (envF := envF) hrel hc
                have ⟨hra, hma⟩ := iha (envF := envF) hrelT ha
                simpa [ELoweredOk, AEExpr.interp, hcv] using
                  joinMathE_left (envQOuter := envQ) (envQBranch := envQ)
                    (fun fa fb => by rw [flat_ite_interp, hfc, hcv]; rfl)
                    hra hma hok
      | int =>
        simp only [lowerEExpr, hrt] at hok
        cases hrf : refineLEnv envL c false with
        | none =>
          simp only [hrf] at hok
          simpa [ELoweredOk, AEExpr.interp, hcv] using iha hrelT hok
        | some envF' =>
          simp only [hrf] at hok
          cases hc : lowerExpr maxW envL .exact c with
          | error _ => simp [hc] at hok
          | ok fc =>
            cases ha : lowerEExpr maxW envT d a with
            | error _ => simp [hc, ha] at hok
            | ok la =>
              cases hb : lowerEExpr maxW envF' d b with
              | error _ => simp [hc, ha, hb] at hok
              | ok lb =>
                simp only [hc, ha, hb] at hok
                have hfc := lowerExpr_sound c (envF := envF) hrel hc
                have ⟨hra, hma⟩ := iha (envF := envF) hrelT ha
                simpa [ELoweredOk, AEExpr.interp, hcv] using
                  joinMathE_left (envQOuter := envQ) (envQBranch := envQ)
                    (fun fa fb => by rw [flat_ite_interp, hfc, hcv]; rfl)
                    hra hma hok
    | false =>
      obtain ⟨envF', hrf, hrelF⟩ := refineLEnv_sound hrel c false hcv
      cases t with
      | base qt =>
        simp only [lowerEExpr, hrf] at hok
        cases hrt : refineLEnv envL c true with
        | none =>
          simp only [hrt] at hok
          simpa [ELoweredOk, AEExpr.interp, hcv] using ihb hrelF hok
        | some envT =>
          simp only [hrt] at hok
          cases hc : lowerExpr maxW envL .exact c with
          | error _ => simp [hc] at hok
          | ok fc =>
            cases ha : lowerEExpr maxW envT .exact a with
            | error _ => simp [hc, ha] at hok
            | ok fa =>
              cases hb : lowerEExpr maxW envF' .exact b with
              | error _ => simp [hc, ha, hb] at hok
              | ok fb =>
                simp only [hc, ha, hb] at hok; cases hok
                have hfc := lowerExpr_sound c (envF := envF) hrel hc
                change (if (fc.toPhoas envQ envF).interp != 0#1
                        then (fa.toPhoas envQ envF).interp else (fb.toPhoas envQ envF).interp) =
                       (if c.interp envA envF != 0#1 then a.interp envA envF
                         else b.interp envA envF)
                rw [hfc, hcv]; exact ihb hrelF hb
      | nat =>
        simp only [lowerEExpr, hrf] at hok
        cases hrt : refineLEnv envL c true with
        | none =>
          simp only [hrt] at hok
          simpa [ELoweredOk, AEExpr.interp, hcv] using ihb hrelF hok
        | some envT =>
          simp only [hrt] at hok
          cases hc : lowerExpr maxW envL .exact c with
          | error _ => simp [hc] at hok
          | ok fc =>
            cases ha : lowerEExpr maxW envT d a with
            | error _ => simp [hc, ha] at hok
            | ok la =>
              cases hb : lowerEExpr maxW envF' d b with
              | error _ => simp [hc, ha, hb] at hok
              | ok lb =>
                simp only [hc, ha, hb] at hok
                have hfc := lowerExpr_sound c (envF := envF) hrel hc
                have ⟨hrb, hmb⟩ := ihb (envF := envF) hrelF hb
                simpa [ELoweredOk, AEExpr.interp, hcv] using
                  joinMathE_right (envQOuter := envQ) (envQBranch := envQ)
                    (fun fa fb => by rw [flat_ite_interp, hfc, hcv]; rfl)
                    hrb hmb hok
      | int =>
        simp only [lowerEExpr, hrf] at hok
        cases hrt : refineLEnv envL c true with
        | none =>
          simp only [hrt] at hok
          simpa [ELoweredOk, AEExpr.interp, hcv] using ihb hrelF hok
        | some envT =>
          simp only [hrt] at hok
          cases hc : lowerExpr maxW envL .exact c with
          | error _ => simp [hc] at hok
          | ok fc =>
            cases ha : lowerEExpr maxW envT d a with
            | error _ => simp [hc, ha] at hok
            | ok la =>
              cases hb : lowerEExpr maxW envF' d b with
              | error _ => simp [hc, ha, hb] at hok
              | ok lb =>
                simp only [hc, ha, hb] at hok
                have hfc := lowerExpr_sound c (envF := envF) hrel hc
                have ⟨hrb, hmb⟩ := ihb (envF := envF) hrelF hb
                simpa [ELoweredOk, AEExpr.interp, hcv] using
                  joinMathE_right (envQOuter := envQ) (envQBranch := envQ)
                    (fun fa fb => by rw [flat_ite_interp, hfc, hcv]; rfl)
                    hrb hmb hok
  | case s onL onR ihL ihR =>
    rename_i l r t
    intro envA envQ envL envF d res hrel hok
    cases t with
    | base qt =>
      simp only [lowerEExpr] at hok
      cases hs : lowerExpr maxW envL .exact s with
      | error _ => simp [hs] at hok
      | ok fs =>
        cases hL : lowerEExpr maxW (.base l :: envL) .exact onL with
        | error _ => simp [hs, hL] at hok
        | ok fL =>
          cases hR : lowerEExpr maxW (.base r :: envL) .exact onR with
          | error _ => simp [hs, hL, hR] at hok
          | ok fR =>
            simp only [hs, hL, hR] at hok; cases hok
            have hfs := lowerExpr_sound s (envF := envF) hrel hs
            dsimp only [ELoweredOk, AEExpr.interp]
            rw [flat_case_interp envQ envF fs fL fR, hfs]
            cases hsv : s.interp envA envF with
            | inl v => exact ihL (.consBase hrel) hL
            | inr v => exact ihR (.consBase hrel) hR
    | nat =>
      simp only [lowerEExpr] at hok
      cases hs : lowerExpr maxW envL .exact s with
      | error _ => simp [hs] at hok
      | ok fs =>
        cases hL : lowerEExpr maxW (.base l :: envL) d onL with
        | error _ => simp [hs, hL] at hok
        | ok fL =>
          cases hR : lowerEExpr maxW (.base r :: envL) d onR with
          | error _ => simp [hs, hL, hR] at hok
          | ok fR =>
            simp only [hs, hL, hR] at hok
            have hfs := lowerExpr_sound s (envF := envF) hrel hs
            cases hsv : s.interp envA envF with
            | inl v =>
              have ⟨hrL, hmL⟩ := ihL (envF := envF) (.consBase (v := v) hrel) hL
              simpa [ELoweredOk, AEExpr.interp, hsv] using
                joinMathE_left (envQOuter := envQ) (envQBranch := ⟨l, v⟩ :: envQ)
                  (fun fa fb => by rw [flat_case_interp, hfs, hsv])
                  hrL hmL hok
            | inr v =>
              have ⟨hrR, hmR⟩ := ihR (envF := envF) (.consBase (v := v) hrel) hR
              simpa [ELoweredOk, AEExpr.interp, hsv] using
                joinMathE_right (envQOuter := envQ) (envQBranch := ⟨r, v⟩ :: envQ)
                  (fun fa fb => by rw [flat_case_interp, hfs, hsv])
                  hrR hmR hok
    | int =>
      simp only [lowerEExpr] at hok
      cases hs : lowerExpr maxW envL .exact s with
      | error _ => simp [hs] at hok
      | ok fs =>
        cases hL : lowerEExpr maxW (.base l :: envL) d onL with
        | error _ => simp [hs, hL] at hok
        | ok fL =>
          cases hR : lowerEExpr maxW (.base r :: envL) d onR with
          | error _ => simp [hs, hL, hR] at hok
          | ok fR =>
            simp only [hs, hL, hR] at hok
            have hfs := lowerExpr_sound s (envF := envF) hrel hs
            cases hsv : s.interp envA envF with
            | inl v =>
              have ⟨hrL, hmL⟩ := ihL (envF := envF) (.consBase (v := v) hrel) hL
              simpa [ELoweredOk, AEExpr.interp, hsv] using
                joinMathE_left (envQOuter := envQ) (envQBranch := ⟨l, v⟩ :: envQ)
                  (fun fa fb => by rw [flat_case_interp, hfs, hsv])
                  hrL hmL hok
            | inr v =>
              have ⟨hrR, hmR⟩ := ihR (envF := envF) (.consBase (v := v) hrel) hR
              simpa [ELoweredOk, AEExpr.interp, hsv] using
                joinMathE_right (envQOuter := envQ) (envQBranch := ⟨r, v⟩ :: envQ)
                  (fun fa fb => by rw [flat_case_interp, hfs, hsv])
                  hrR hmR hok
  | upd p i s v =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerEExpr] at hok
    cases hi : lowerExpr maxW envL .exact i with
    | error _ => simp [hi] at hok
    | ok fi =>
      cases hs : lowerExpr maxW envL .exact s with
      | error _ => simp [hi, hs] at hok
      | ok fs =>
        cases hv : lowerExpr maxW envL .exact v with
        | error _ => simp [hi, hs, hv] at hok
        | ok fv =>
          simp only [hi, hs, hv] at hok; cases hok
          change p.upd (fs.toPhoas envQ envF).interp (fi.toPhoas envQ envF).interp (fun _ =>
            (fv.toPhoas envQ envF).interp) =
                 p.upd (s.interp envA envF) (i.interp envA envF) (fun _ => v.interp envA envF)
          rw [lowerExpr_sound i (envF := envF) hrel hi, lowerExpr_sound s (envF := envF) hrel hs,
              lowerExpr_sound v (envF := envF) hrel hv]
  | updNat i arr v =>
    intro envA envQ envL envF d res hrel hok
    simp only [lowerEExpr] at hok
    cases hi : lowerExpr maxW envL .exact i with
    | error _ => simp [hi] at hok
    | ok li =>
      cases harr : lowerExpr maxW envL .exact arr with
      | error _ => simp [hi, harr] at hok
      | ok farr =>
        cases hv : lowerExpr maxW envL .exact v with
        | error _ => simp [hi, harr, hv] at hok
        | ok fv =>
          simp only [hi, harr, hv] at hok
          cases hce : coerceExact li.rng.width li with
          | error _ => simp [hce] at hok
          | ok fi =>
            simp only [hce] at hok; cases hok
            have ⟨hri, hmi⟩ := lowerExpr_sound i (envF := envF) hrel hi
            have hfi := coerceExact_sound hmi hce
            have hnat : (fi.toPhoas envQ envF).interp.toNat = i.interp envA envF := by
              rw [hfi]; exact decode_ofInt_nat_lt (nat_lt_pow_width hri)
            change (farr.toPhoas envQ envF).interp.modify (fi.toPhoas envQ envF).interp.toNat
                     (fun _ => (fv.toPhoas envQ envF).interp) =
                   (arr.interp envA envF).modify (i.interp envA envF) (fun _ => v.interp envA envF)
            rw [lowerExpr_sound arr (envF := envF) hrel harr, lowerExpr_sound v (envF :=
              envF) hrel hv, hnat]

/-! ## 7. Crown-Jewel End-to-End Compiler Theorems (`<= std3`, Zero Sorry) -/

/-- End-to-end semantic soundness of `compileAgateBody`: the compiled Quartz `FlatQEExpr`
evaluates to the exact mathematical value of the Agate `AEExpr` for every input and callee env. -/
theorem compileAgateBody_sound {maxW : Nat} {a b : QType}
    (body : AEExpr (.base b)) (fbody : FlatQEExpr b)
    (hok : compileAgateBody maxW (a := a) body = .ok fbody)
    (envF : AFnEnv) (x : a.interp) :
    (fbody.toPhoas [⟨a, x⟩] envF).interp = body.interp [⟨.base a, x⟩] envF :=
  lowerEExpr_sound body (.consBase .nil) hok

/-- Automatic PHOAS parametricity (`QEExprRel`) of any compiled `compileAgateBody`. -/
theorem compileAgateBody_rel {maxW : Nat} {a b : QType}
    {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {f1 : FlatFnEnv fn1} {f2 : FlatFnEnv fn2} {Γf : QFnCtx fn1 fn2}
    (hF : FlatFnEnvRel f1 f2 Γf)
    (body : AEExpr (.base b)) (fbody : FlatQEExpr b)
    (_hok : compileAgateBody maxW (a := a) body = .ok fbody)
    (x1 : var1 a) (x2 : var2 a) :
    QEExprRel [⟨a, (x1, x2)⟩] Γf (fbody.toPhoas [⟨a, x1⟩] f1) (fbody.toPhoas [⟨a, x2⟩] f2) :=
  FlatQEExpr.toPhoas_rel (.cons .nil) hF fbody

/-- End-to-end semantic soundness of `compileAgate` with arbitrary ambient callee env `envF`. -/
theorem compileAgate_sound_env {maxW : Nat} {a b : QType} (h : AFns a b) :
    ∀ {f : FlatQFns a b} (envF : AFnEnv),
      compileAgate maxW h = .ok f →
      ∀ (x : a.interp),
        (f.toPhoas (var := QType.interp) (fn := QType.interpFn) envF).interp x =
        h.interp envF x := by
  induction h with
  | letFn fnH argH body cont ih =>
    rename_i fa fb _ _
    intro f envF hok x
    simp only [compileAgate] at hok
    cases hb : lowerEExpr maxW [.base fa] .exact body with
    | error _ => simp [hb] at hok
    | ok fbody =>
      cases hc : compileAgate maxW cont with
      | error _ => simp [hb, hc] at hok
      | ok fcont =>
        simp only [hb, hc] at hok; cases hok
        have hfn : (fun y => (fbody.toPhoas [⟨fa, y⟩] envF).interp) =
                   (fun y => body.interp [⟨.base fa, y⟩] envF) := by
          funext y; exact lowerEExpr_sound body (.consBase .nil) hb
        change (fcont.toPhoas (⟨(fa, fb), fun y => (fbody.toPhoas [⟨fa,
          y⟩] envF).interp⟩ :: envF)).interp x =
               cont.interp (⟨(fa, fb), fun y => body.interp [⟨.base fa, y⟩] envF⟩ :: envF) x
        rw [hfn]
        exact ih _ hc x
  | retFn fnH argH body =>
    rename_i a' _
    intro f envF hok x
    simp only [compileAgate] at hok
    cases hb : lowerEExpr maxW [.base a'] .exact body with
    | error _ => simp [hb] at hok
    | ok fbody =>
      simp only [hb] at hok; cases hok
      exact lowerEExpr_sound body (.consBase .nil) hb

/-- **Main Soundness Theorem (`compileAgate_sound`):**
For every well-typed, statically bounded Agate module `h : AFns a b` compiled to `f : FlatQFns a b`,
interpreting the lowered Quartz `QFns` in Quartz's exact `BitVec` semantics yields **the exact
mathematical value** of `h.interp [] x` for all inputs `x`. -/
theorem compileAgate_sound {maxW : Nat} {a b : QType}
    (h : AFns a b) (f : FlatQFns a b) (hok : compileAgate maxW h = .ok f) (x : a.interp) :
    (f.toPhoas (var := QType.interp) (fn := QType.interpFn) []).interp x = h.interp [] x :=
  compileAgate_sound_env h [] hok x

/-- **Main Well-Formedness Theorem (`compileAgate_wf`):**
Every compiled Agate module is automatically parametrically well-formed (`QFns.Wf`). -/
theorem compileAgate_wf {maxW : Nat} {a b : QType}
    (h : AFns a b) (f : FlatQFns a b) (_hok : compileAgate maxW h = .ok f) :
    QFns.Wf (fun var fn => f.toPhoas (var := var) (fn := fn) []) :=
  fun _ _ _ _ => FlatQFns.toPhoas_rel .nil f

#assert_std3 lowerExpr_sound
#assert_std3 lowerEExpr_sound
#assert_std3 compileAgateBody_sound
#assert_std3 compileAgateBody_rel
#assert_std3 compileAgate_sound
#assert_std3 compileAgate_wf

end

end LeanQbe.T.Examples.Quartz.Agate
