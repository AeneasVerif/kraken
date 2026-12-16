/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `chp_has_u16` (`Proofs.Ssl.Tls13Server.chp_has_u16`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem bv64_and1_eq_zero_iff (n : BitVec 64) :
    (n &&& 1#64 = 0#64) ↔ n.toNat % 2 = 0 := by
  constructor
  · intro h
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1
    simpa using h1
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simpa using h

public theorem chp_has_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU16 : Γ.Has "chp_u16" (chpU16Spec ro)) :
    ∀ xs m Q X, chpHasU16Spec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ chp_has_u16_body xs m Q X := by
  rintro ⟨p, byteLen, needle, ⟨⟩⟩ m Q X hPre
  dsimp only [chpHasU16Spec] at hPre
  by_cases hodd : byteLen.toNat % 2 ≠ 0
  · rw [ite_eq_left hodd] at hPre
    have handNe : byteLen &&& 1#64 ≠ 0#64 := fun h => hodd ((bv64_and1_eq_zero_iff byteLen).mp h)
    dsimp only [Func.wpRoInd, chp_has_u16_body]
    sym => fsteps_nogrp
  · rw [ite_eq_right hodd] at hPre
    have heven : byteLen.toNat % 2 = 0 := Classical.not_not.mp hodd
    have hand0 : byteLen &&& 1#64 = 0#64 := (bv64_and1_eq_zero_iff byteLen).mpr heven
    obtain ⟨bs, hbsL, hbr, hQ⟩ := hPre
    have hPureEq : chpHasU16Pure bs needle = chpHasU16From bs needle bs.length 0 := by
      simp [chpHasU16Pure, hbsL, heven]
    rw [hPureEq] at hQ
    have hbsMax : bs.length < 2 ^ 64 := by rw [hbsL]; exact byteLen.isLt
    dsimp only [Func.wpRoInd, chp_has_u16_body]
    sym =>
      fsteps_nogrp
      ftactic =>
        let Inv : Nat → Tup Val [i64] → Mem 64 → Prop := fun n (i, ()) ml =>
          ml = m ∧ i.toNat ≤ byteLen.toNat ∧ i.toNat % 2 = 0 ∧
          n = byteLen.toNat - i.toNat ∧
          chpHasU16From bs needle bs.length 0 = chpHasU16From bs needle n i.toNat
        refine wpRoInd_loop_group _ _ Inv ?_ ?_
        · rintro Js n ⟨i, ⟨⟩⟩ ml hRec ⟨rfl, hle, hiEv, rfl, hEq⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hilt
                have hfit : i.toNat + 2 ≤ bs.length := by omega
                have hbr2 := bytesReadable_of_two hfit hbsMax hbr
                rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hbr2
                have hStep : chpHasU16From bs needle (byteLen.toNat - i.toNat) i.toNat =
                    if beU16 bs i.toNat == needle then true
                    else chpHasU16From bs needle (byteLen.toNat - (i.toNat + 2)) (i.toNat + 2) := by
                  have hpos : byteLen.toNat - i.toNat = (byteLen.toNat - i.toNat - 1) + 1 := by
                    omega
                  conv => lhs; rw [hpos]; unfold chpHasU16From
                  simp only [show i.toNat < bs.length by omega, ↓reduceIte]
                  split
                  · rfl
                  · exact chpHasU16From_fuel_mono bs needle (byteLen.toNat - i.toNat - 1)
                      (byteLen.toNat - (i.toNat + 2)) (i.toNat + 2) (by omega) (by omega)
                refine ⟨fun r m1 => r = (beU16 [bs.getD i.toNat 0, bs.getD (i.toNat + 1) 0] 0, ()) ∧
                    m1 = ml, X,
                  hU16 _ ml _ X ⟨bs.getD i.toNat 0, bs.getD (i.toNat + 1) 0, hbr2, ⟨rfl, rfl⟩⟩,
                  ?_, fun _ _ _ _ h => h⟩
                rintro ⟨v, ⟨⟩⟩ m1 ⟨hv, rfl⟩; cases hv
                have hvEq : beU16 [bs.getD i.toNat 0, bs.getD (i.toNat + 1) 0] 0 =
                    beU16 bs i.toNat := by simp [beU16]
                rw [hvEq]
                by_cases hhit : beU16 bs i.toNat = needle
                · rw [hhit, beq_self_eq_true, ite_eq_left rfl] at hStep
                  rw [hEq, hStep] at hQ
                  sym => fsteps_nogrp
                · rw [beq_false_of_ne hhit, ite_eq_right (by decide)] at hStep
                  sym =>
                    fsteps_nogrp
                    tactic =>
                      have hi2 : (i + 2#64).toNat = i.toNat + 2 := by
                        rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl,
                          Nat.mod_eq_of_lt (by omega)]
                      refine hRec (byteLen.toNat - (i + 2#64).toNat) (i + 2#64, ()) _
                        (by omega) ⟨rfl, by omega, by omega, rfl, ?_⟩
                      rw [hi2, hEq, hStep]
            · ftactic =>
                rename_i hige
                have h0 : byteLen.toNat - i.toNat = 0 := by omega
                rw [h0] at hEq
                simp only [chpHasU16From] at hEq
                rw [hEq] at hQ
                exact hQ
        · intro Js hJ
          sym =>
            fsteps_nogrp
            tactic =>
              refine hJ byteLen.toNat (0#64, ()) m ⟨rfl, by simp, rfl, by simp, ?_⟩
              rw [hbsL]; rfl

#assert_std3 chp_has_u16_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
