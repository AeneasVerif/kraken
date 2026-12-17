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
# FrameCalc V2.9 WP Proof of `bssl_rsa_limbs_double_mod`

Proves `bssl_rsa_limbs_double_mod_wp` against `bsslRsaLimbsDoubleModSpec`: in-place shift-left-1
loop + conditional `bssl_rsa_limbs_ge` + `bssl_rsa_limbs_sub_raw` matching
`Ref.RsaPss.limbsDoubleMod`.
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

private theorem limbsShl1Aux_append :
    ∀ (r1 r2 : List UInt64) (c : UInt64),
      let res1 := limbsShl1Aux r1 c
      let res2 := limbsShl1Aux r2 res1.2
      limbsShl1Aux (r1 ++ r2) c = (res1.1 ++ res2.1, res2.2)
  | [], r2, c => by simp [limbsShl1Aux]
  | v :: vs, r2, c => by
    simp only [List.cons_append, limbsShl1Aux, limbsShl1Aux_append vs r2 (v >>> 63)]

private theorem limbsShl1Aux_length :
    ∀ (r : List UInt64) (c : UInt64), (limbsShl1Aux r c).1.length = r.length
  | [], _ => rfl
  | _ :: vs, c => by simp [limbsShl1Aux, limbsShl1Aux_length vs]

private theorem limbsShl1_take_succ (r : List UInt64) (i : Nat) (hi : i < r.length) :
    let res := limbsShl1Aux (r.take i) 0
    let v := r[i]'hi
    limbsShl1Aux (r.take (i + 1)) 0 = (res.1 ++ [(v <<< 1) ||| res.2], v >>> 63) := by
  rw [List.take_succ_eq_append_getElem hi]
  simpa [limbsShl1Aux] using limbsShl1Aux_append (r.take i) [r[i]'hi] 0

/-- FrameCalc V2.9 WP proof for `bssl_rsa_limbs_double_mod`. -/
public theorem bssl_rsa_limbs_double_mod_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hGe : Γ.Has "bssl_rsa_limbs_ge" bsslRsaLimbsGeSpec)
    (hSub : Γ.Has "bssl_rsa_limbs_sub_raw" bsslRsaLimbsSubRawSpec) :
    ∀ a m Q X, bsslRsaLimbsDoubleModSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_limbs_double_mod_body a m Q X := by
  rintro ⟨rPtr, nPtr, k, ⟨⟩⟩ m Q X ⟨rLimbs, nLimbs, R, hrL, hnL, hkLe, hm, hrN, hQ⟩
  unfold Func.wpRoInd bssl_rsa_limbs_double_mod_body
  let rU := bvLimbsToU64 rLimbs
  let nU := bvLimbsToU64 nLimbs
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (carry, idx, ()) ml =>
    idx.toNat ≤ k.toNat ∧
    let res := limbsShl1Aux (rU.take idx.toNat) 0
    carry = res.2.toBitVec ∧
    (array64 rPtr (u64LimbsToBv res.1 ++ rLimbs.drop idx.toNat) ⋆ R) ml
  refine rsa_wpRoInd_loop_inv Inv (fun (_, idx, ()) _ => k.toNat - idx.toNat)
    (fun J hJ => hJ (0#64, 0#64, ()) m ⟨Nat.zero_le _, by simp [limbsShl1Aux],
      by simpa [limbsShl1Aux, u64LimbsToBv] using hm⟩)
    (fun J (carry, idx, ()) ml ⟨hile, hcarry, hml⟩ ih => ?_)
  have hmax64 : rsaMaxLimbs = 64 := rfl
  by_cases hlt : idx.toNat < k.toNat
  · have hiR : idx.toNat < rLimbs.length := by omega
    have hiU : idx.toNat < rU.length := by simp only [rU, bvLimbsToU64_length]; exact hiR
    let res := limbsShl1Aux (rU.take idx.toNat) 0
    have hresLen : res.1.length = idx.toNat := by
      rw [limbsShl1Aux_length, List.length_take_of_le (by omega)]
    let cur := u64LimbsToBv res.1 ++ rLimbs.drop idx.toNat
    have hcurLen : cur.length = k.toNat := by
      simp only [cur, List.length_append, u64LimbsToBv_length, hresLen, List.length_drop]; omega
    have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) :=
      bv64_mul8_eq_ofNat idx (by have := rsaMaxLimbs; omega)
    let v := rLimbs[idx.toNat]'hiR
    have hldV : loadVal (roLoadMem ro.mem ml) i64 (rPtr + idx * 8#64) = some v := by
      rw [hmul]
      have hld := load_u64_array64_ro (ro := ro) idx.toNat (by omega : idx.toNat < cur.length) hml
      have hle : (u64LimbsToBv res.1).length ≤ idx.toNat := by
        rw [u64LimbsToBv_length, hresLen]; exact Nat.le_refl _
      have hget : cur[idx.toNat]'(by omega) = v := by
        simp only [cur, List.getElem_append_right hle, u64LimbsToBv_length, hresLen,
          Nat.sub_self, List.getElem_drop, Nat.add_zero, v]
      rwa [hget] at hld
    let nv : BitVec 64 := (v <<< 1) ||| carry
    let nc : BitVec 64 := v >>> 63
    obtain ⟨hst, hml'⟩ := store_u64_array64 idx.toNat (by omega : idx.toNat < cur.length) nv hml
    have hcurSet : cur.set idx.toNat nv =
        u64LimbsToBv (limbsShl1Aux (rU.take (idx.toNat + 1)) 0).1 ++
        rLimbs.drop (idx.toNat + 1) := by
      rw [limbsShl1_take_succ rU idx.toNat hiU]; dsimp only
      have hrU_i : rU[idx.toNat]'hiU = UInt64.ofBitVec v := by simp [rU, bvLimbsToU64, v]
      have hnvEq : ((rU[idx.toNat]'hiU <<< 1) ||| res.2).toBitVec = nv := by
        rw [hrU_i]; dsimp only [nv]; rw [hcarry]; rfl
      rw [show u64LimbsToBv (res.1 ++ [(rU[idx.toNat]'hiU <<< 1) ||| res.2]) =
          u64LimbsToBv res.1 ++ [nv] by
        simp only [u64LimbsToBv, List.map_append, List.map_singleton, hnvEq]]
      have hpref : (u64LimbsToBv res.1).length = idx.toNat := by
        rw [u64LimbsToBv_length, hresLen]
      dsimp only [cur]
      rw [List.set_append_right _ _ (by omega), hpref, Nat.sub_self,
        List.drop_eq_getElem_cons hiR, List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hncEq : nc = (limbsShl1Aux (rU.take (idx.toNat + 1)) 0).2.toBitVec := by
      rw [limbsShl1_take_succ rU idx.toNat hiU]; dsimp only
      have hrU_i : rU[idx.toNat]'hiU = UInt64.ofBitVec v := by simp [rU, bvLimbsToU64, v]
      rw [hrU_i]; rfl
    have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    have hs1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
    have hs63 : (BitVec.signExtend 64 (63 : BitVec 32)).toNat % 64 = 63 := by decide
    have hdiv : (idx * 8#64).toNat / 8 = idx.toNat := by
      rw [hmul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hgetCur : cur[idx.toNat]'(by omega) = v := by
      have hle : (u64LimbsToBv res.1).length ≤ idx.toNat := by
        rw [u64LimbsToBv_length, hresLen]; exact Nat.le_refl _
      simp only [cur, List.getElem_append_right hle, u64LimbsToBv_length, hresLen,
        Nat.sub_self, List.getElem_drop, Nat.add_zero, v]
    have hml'Eq : (array64 rPtr (cur.set idx.toNat nv) ⋆ R)
        (Mem.storeInt ml (rPtr + idx * 8#64) 8
          (cur[(idx * 8#64).toNat / 8]'(by omega) <<< 1 ||| carry).toInt) := by
      have hnvCur : cur[(idx * 8#64).toNat / 8]'(by omega) <<< 1 ||| carry = nv := by
        simp only [hdiv, hgetCur, nv]
      rw [hnvCur]
      have hstEq : storeMem ml i64 (rPtr + BitVec.ofNat 64 (8 * idx.toNat)) nv =
          Mem.storeInt ml (rPtr + idx * 8#64) 8 nv.toInt := by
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
      tactic => exact ⟨by rw [hidx1]; omega, by
        rw [hidx1, hs63]
        change cur[(idx * 8#64).toNat / 8]'(by omega) >>> 63 = _
        simp only [hdiv, hgetCur]; exact hncEq, by
        rw [hidx1, ← hcurSet]; exact hml'Eq⟩
  · have hidxEq : idx.toNat = k.toNat := by omega
    have hult : idx.ult k = false := by simp [BitVec.ult, hlt]
    have hrULen : rU.length = k.toNat := by simp [rU, bvLimbsToU64_length, hrL]
    have htakeAll : rU.take idx.toNat = rU := by rw [hidxEq, ← hrULen, List.take_length]
    have hdropAll : rLimbs.drop idx.toNat = [] := by rw [hidxEq, ← hrL, List.drop_length]
    rw [htakeAll] at hcarry hml
    rw [hdropAll, List.append_nil] at hml
    let shU := (limbsShl1Aux rU 0).1
    let cU := (limbsShl1Aux rU 0).2
    let shBv := u64LimbsToBv shU
    have hshLen : shBv.length = k.toNat := by
      simp only [shBv, shU, u64LimbsToBv_length, limbsShl1Aux_length, rU, bvLimbsToU64_length, hrL]
    dsimp only [Blocks.get]
    by_cases hc0 : carry = 0#64
    · have hcU0 : cU = 0 := by
        apply UInt64.eq_of_toBitVec_eq; rw [← hcarry, hc0]; rfl
      sym => fsteps_nogrp; tactic =>
        have hrSh : Limbs64Readable ml rPtr shBv := ⟨R, hml⟩
        have hrN_m : Limbs64Readable ml nPtr nLimbs := by
          rcases sep_iff.mp hml with ⟨m1, m2, hu, hd, _, hR2⟩
          obtain ⟨R', hm2⟩ := hrN m2 hR2
          exact ⟨R' ⋆ Eq m1, by
            have h1 : (Eq m1 ⋆ (array64 nPtr nLimbs ⋆ R')) ml :=
              sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hm2⟩
            fperm h1⟩
        refine rsa_wpRoInd_call_has hGe
          (fun r m1 => m1 = ml ∧ r.1 = (if limbsGe shU nU then 1#32 else 0#32))
          ⟨shBv, nLimbs, hshLen, hnL, hkLe, hrSh, hrN_m, by
            rw [show bvLimbsToU64 shBv = shU from bvLimbsToU64_u64LimbsToBv shU]; exact ⟨rfl, rfl⟩⟩
          fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1, hrc⟩ => by
            subst hm1; subst hrc
            cases hge : limbsGe shU nU with
            | true =>
              simp only [↓reduceIte]
              sym => fsteps_nogrp; tactic =>
                refine rsa_wpRoInd_call_has hSub
                  (fun _ m2 => (array64 rPtr (u64LimbsToBv (limbsSubRaw shU nU).1) ⋆ R) m2)
                  ⟨hkLe, Or.inl ⟨rfl, shBv, nLimbs, R, hshLen, hnL, hml, hrN, fun _ hm2 => by
                    rw [show bvLimbsToU64 shBv = shU from bvLimbsToU64_u64LimbsToBv shU] at hm2
                    exact hm2⟩⟩
                  fun _ m2 hm2 => by
                    have hdm : limbsDoubleMod rU nU = (limbsSubRaw shU nU).1 := by
                      dsimp only [limbsDoubleMod]; simp [shU, hge]
                    sym => fsteps_nogrp; tactic => exact hdm ▸ hm2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              sym => fsteps_nogrp; tactic =>
                have hdm : limbsDoubleMod rU nU = shU := by
                  dsimp only [limbsDoubleMod]; simp [shU, cU, hcU0, hge]
                exact hdm ▸ hml
    · have hcUne : cU ≠ 0 := fun h => hc0 (hcarry.trans (congrArg UInt64.toBitVec h))
      have hcU1 : (cU != 0) = true := bne_iff_ne.mpr hcUne
      sym => fsteps_nogrp; tactic =>
        refine rsa_wpRoInd_call_has hSub
          (fun _ m2 => (array64 rPtr (u64LimbsToBv (limbsSubRaw shU nU).1) ⋆ R) m2)
          ⟨hkLe, Or.inl ⟨rfl, shBv, nLimbs, R, hshLen, hnL, hml, hrN, fun _ hm2 => by
            rw [show bvLimbsToU64 shBv = shU from bvLimbsToU64_u64LimbsToBv shU] at hm2
            exact hm2⟩⟩
          fun _ m2 hm2 => by
            have hdm : limbsDoubleMod rU nU = (limbsSubRaw shU nU).1 := by
              dsimp only [limbsDoubleMod]; simp [shU, cU, hcU1]
            sym => fsteps_nogrp; tactic => exact hdm ▸ hm2

#assert_std3 bssl_rsa_limbs_double_mod_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
