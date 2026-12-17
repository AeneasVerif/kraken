/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_rsa_mont_r2`

Proves `bssl_rsa_mont_r2_wp` against `bsslRsaMontR2Spec`: zero-initializes `rr[0..k)`, sets
`rr[0] = 1`, and runs `128 * k` calls to `bssl_rsa_limbs_double_mod` matching
`Ref.RsaPss.montR2ModN`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open scoped LeanQbe.T.FC

private theorem limbsDoubleModN_succ_right :
    ∀ (s : Nat) (r n : List UInt64),
      limbsDoubleMod (limbsDoubleModN s r n) n = limbsDoubleModN (s + 1) r n
  | 0, _, _ => rfl
  | s + 1, r, n => by
    dsimp only [limbsDoubleModN]
    exact limbsDoubleModN_succ_right s (limbsDoubleMod r n) n

private theorem limbsDoubleModN_length :
    ∀ (s : Nat) (r n : List UInt64), r.length = n.length →
      (limbsDoubleModN s r n).length = n.length
  | 0, _, _, h => h
  | s + 1, r, n, h => by
    dsimp only [limbsDoubleModN]
    apply limbsDoubleModN_length s _ n
    dsimp only [limbsDoubleMod]
    split
    · -- limbsSubRaw preserves length
      have hshL : (limbsShl1Aux r 0).1.length = n.length := by
        have : ∀ (xs : List UInt64) (c : UInt64), (limbsShl1Aux xs c).1.length = xs.length := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons _ rest ih => intro c; simp [limbsShl1Aux, ih]
        rw [this, h]
      have hsubL : ∀ (a b : List UInt64) (bw : UInt64), a.length = b.length →
          (limbsSubRawAux a b bw).1.length = a.length := by
        intro a; induction a with
        | nil => intro b _ hb; cases b with | nil => simp [limbsSubRawAux] | cons _ _ => simp at hb
        | cons _ as ih =>
          intro b bw hb; cases b with
          | nil => simp at hb
          | cons _ bs => simp [limbsSubRawAux, ih bs _ (Nat.succ.inj hb)]
      exact (hsubL _ _ _ hshL).trans hshL
    · have : ∀ (xs : List UInt64) (c : UInt64), (limbsShl1Aux xs c).1.length = xs.length := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons _ rest ih => intro c; simp [limbsShl1Aux, ih]
      rw [this, h]

/-- FrameCalc V2.9 WP proof for `bssl_rsa_mont_r2`. -/
public theorem bssl_rsa_mont_r2_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDbl : Γ.Has "bssl_rsa_limbs_double_mod" bsslRsaLimbsDoubleModSpec) :
    ∀ a m Q X, bsslRsaMontR2Spec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_mont_r2_body a m Q X := by
  rintro ⟨rrPtr, nPtr, k, ⟨⟩⟩ m Q X ⟨nLimbs, R, hnL, hkLe, hm, hrN, hQ⟩
  have hmax64 : rsaMaxLimbs = 64 := rfl
  obtain ⟨initArr, hinitL, hmArr⟩ :=
    region_to_array64 k.toNat rrPtr R m (by omega) hm
  unfold Func.wpRoInd bssl_rsa_mont_r2_body
  let nU := bvLimbsToU64 nLimbs
  -- Loop 1: zero-initialize rr[0..k)
  let Inv1 : Tup Val [i64] → Mem 64 → Prop := fun (idx, ()) ml =>
    idx.toNat ≤ k.toNat ∧
    (array64 rrPtr (List.replicate idx.toNat 0#64 ++ initArr.drop idx.toNat) ⋆ R) ml
  refine rsa_wpRoInd_loop_inv Inv1 (fun (idx, ()) _ => k.toNat - idx.toNat)
    (fun J hJ => hJ (0#64, ()) m ⟨Nat.zero_le _, by simpa using hmArr⟩)
    (fun J (idx, ()) ml ⟨hile, hml⟩ ih => ?_)
  by_cases hlt : idx.toNat < k.toNat
  · let cur := List.replicate idx.toNat 0#64 ++ initArr.drop idx.toNat
    have hcurL : cur.length = k.toNat := by simp [cur, hinitL]; omega
    have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) :=
      bv64_mul8_eq_ofNat idx (by omega)
    obtain ⟨hst, hml'⟩ := store_u64_array64 idx.toNat (by omega : idx.toNat < cur.length) 0#64 hml
    have hcurSet : cur.set idx.toNat 0#64 =
        List.replicate (idx.toNat + 1) 0#64 ++ initArr.drop (idx.toNat + 1) := by
      dsimp only [cur]
      rw [List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : idx.toNat < initArr.length),
        List.set_cons_zero, List.replicate_succ', List.append_assoc, List.singleton_append]
    have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    have hml'Eq : (array64 rrPtr (cur.set idx.toNat 0#64) ⋆ R)
        (Mem.storeInt ml (rrPtr + idx * 8#64) 8 (0#64).toInt) := by
      have hstEq : storeMem ml i64 (rrPtr + BitVec.ofNat 64 (8 * idx.toNat)) 0#64 =
          Mem.storeInt ml (rrPtr + idx * 8#64) 8 (0#64).toInt := by
        rw [← hmul]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]
        rw [BitVec.setWidth_eq]
      rwa [hstEq] at hml'
    have hdec : k.toNat - (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        k.toNat - idx.toNat := by
      rw [hidx1]; omega
    have hult : idx.ult k = true := by simp [BitVec.ult, hlt]
    dsimp only [Blocks.get]
    sym =>
      fsteps_nogrp
      tactic => exact hdec
      tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hcurSet]; exact hml'Eq⟩
  · have hidxEq : idx.toNat = k.toNat := by omega
    have hult : idx.ult k = false := by simp [BitVec.ult, hlt]
    rw [hidxEq, ← hinitL, List.drop_length, List.append_nil, hinitL] at hml
    dsimp only [Blocks.get]
    by_cases hk0 : k = 0#64
    · subst hk0
      sym => fsteps_nogrp; tactic =>
        have hmr2 : u64LimbsToBv (montR2ModN nU) = [] := by
          have hn0 : nU.length = 0 := by simp [nU, bvLimbsToU64_length, hnL]
          simp [montR2ModN, hn0, u64LimbsToBv]
        have hnil : List.replicate (0#64 : BitVec 64).toNat (0#64 : BitVec 64) = [] := rfl
        rw [hnil] at hml; rw [hmr2]; exact hml
    · have hkPos : 0 < k.toNat := by
        have : k.toNat ≠ 0 := fun h => hk0 (BitVec.eq_of_toNat_eq h); omega
      let initU : List UInt64 := (1 : UInt64) :: List.replicate (k.toNat - 1) 0
      have hinitULen : initU.length = nU.length := by
        simp [initU, nU, bvLimbsToU64_length, hnL]; omega
      obtain ⟨hst0, hml0⟩ := store_u64_array64 0 (by simp [hkPos]) 1#64 hml
      have hset0 : (List.replicate k.toNat 0#64).set 0 1#64 = u64LimbsToBv initU := by
        cases hkEq : k.toNat with
        | zero => omega
        | succ k' =>
          have hsub1 : k.toNat - 1 = k' := by omega
          simp [initU, u64LimbsToBv, List.replicate_succ, hsub1]
      rw [hset0] at hml0
      have hshl7 : (k <<< ((BitVec.signExtend 64 7#32).toNat % 64)).toNat = 128 * k.toNat := by
        have hs7 : (BitVec.signExtend 64 7#32).toNat % 64 = 7 := by decide
        rw [hs7, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega)]
        omega
      let steps := k <<< ((BitVec.signExtend 64 7#32).toNat % 64)
      sym => fsteps_nogrp; tactic =>
        rename_i m_st pk pk_h _ hm_st
        -- Loop 2: 128 * k doublings
        let Inv2 : Tup Val [i64] → Mem 64 → Prop := fun (s, ()) m2 =>
          s.toNat ≤ 128 * k.toNat ∧
          (array64 rrPtr (u64LimbsToBv (limbsDoubleModN s.toNat initU nU)) ⋆ R) m2
        have hpkEq : pk = u64LimbsToBv initU := by
          rw [pk_h]; simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_div] using hset0
        rw [hpkEq] at hm_st
        refine rsa_wpRoInd_loop_inv Inv2 (fun (s, ()) _ => 128 * k.toNat - s.toNat)
          (fun J2 hJ2 => hJ2 (0#64, ()) m_st ⟨Nat.zero_le _, by
            change (array64 rrPtr (u64LimbsToBv initU) ⋆ R) m_st
            exact hm_st⟩)
          (fun J2 (s, ()) m2 ⟨hsle, hm2⟩ ih2 => ?_)
        by_cases hslt : s.toNat < 128 * k.toNat
        · have hult2 : s.ult steps = true := by
            simp only [BitVec.ult, steps, hshl7, decide_eq_true_eq]; exact hslt
          have hcurLen2 : (u64LimbsToBv (limbsDoubleModN s.toNat initU nU)).length = k.toNat := by
            rw [u64LimbsToBv_length, limbsDoubleModN_length _ _ _ hinitULen]
            simp [nU, bvLimbsToU64_length, hnL]
          have hs1 : (s + BitVec.signExtend 64 (1 : BitVec 32)).toNat = s.toNat + 1 := by
            have h1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
            rw [h1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          dsimp only [Blocks.get]
          sym => fsteps_nogrp; tactic =>
            refine rsa_wpRoInd_call_has hDbl
              (fun _ m3 => (array64 rrPtr (u64LimbsToBv
                (limbsDoubleModN (s.toNat + 1) initU nU)) ⋆ R) m3)
              ⟨u64LimbsToBv (limbsDoubleModN s.toNat initU nU), nLimbs, R,
                hcurLen2, hnL, hkLe, hm2, hrN, fun _ hm3 => by
                  rw [bvLimbsToU64_u64LimbsToBv, limbsDoubleModN_succ_right] at hm3
                  exact hm3⟩
              fun _ m3 hm3 => by
                have hdec2 : 128 * k.toNat - (s + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
                    128 * k.toNat - s.toNat := by
                  rw [hs1]; omega
                sym =>
                  fsteps_nogrp
                  tactic => exact hdec2
                  tactic => exact ⟨by rw [hs1]; omega, by rw [hs1]; exact hm3⟩
        · have hsEq : s.toNat = 128 * k.toNat := by omega
          have hult2 : s.ult steps = false := by
            simp only [BitVec.ult, steps, hshl7, decide_eq_false_iff_not]; exact hslt
          have hmr2 : limbsDoubleModN s.toNat initU nU = montR2ModN nU := by
            have hnLen : nU.length = k.toNat := by simp [nU, bvLimbsToU64_length, hnL]
            dsimp only [montR2ModN]
            rw [hnLen, show (k.toNat == 0) = false from beq_eq_false_iff_ne.mpr (by omega), hsEq]
            rfl
          dsimp only [Blocks.get]
          sym => fsteps_nogrp; tactic =>
            rw [hmr2] at hm2; exact hm2

#assert_std3 bssl_rsa_mont_r2_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
