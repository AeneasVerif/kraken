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
# FrameCalc V2.9 WP Proof of `bssl_rsa_limbs_sub_raw`

Proves `bssl_rsa_limbs_sub_raw_wp` against `bsslRsaLimbsSubRawSpec`: multi-limb unsigned
subtraction with borrow matching `Ref.RsaPss.limbsSubRaw`, supporting both in-place (`out = a`)
and disjoint (`region out (8 * k)`) outputs.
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

private theorem limbsSubRawAux_append :
    ∀ (a1 b1 a2 b2 : List UInt64) (bw : UInt64), a1.length = b1.length →
      let r1 := limbsSubRawAux a1 b1 bw
      let r2 := limbsSubRawAux a2 b2 r1.2
      limbsSubRawAux (a1 ++ a2) (b1 ++ b2) bw = (r1.1 ++ r2.1, r2.2)
  | [], [], a2, b2, bw, _ => by simp [limbsSubRawAux]
  | x :: xs, y :: ys, a2, b2, bw, hlen => by
    simp only [List.cons_append, limbsSubRawAux]
    let bw1 : UInt64 := if x < y then 1 else 0
    let bw2 : UInt64 := if x - y < bw then 1 else 0
    have ih := limbsSubRawAux_append xs ys a2 b2 (bw1 ||| bw2) (Nat.succ.inj hlen)
    rw [ih]

private theorem limbsSubRaw_take_succ (a b : List UInt64) (i : Nat)
    (hiA : i < a.length) (hiB : i < b.length) :
    let r := limbsSubRawAux (a.take i) (b.take i) 0
    let ai := a[i]'hiA
    let bi := b[i]'hiB
    let d1 := ai - bi
    let b1 : UInt64 := if ai < bi then 1 else 0
    let d2 := d1 - r.2
    let b2 : UInt64 := if d1 < r.2 then 1 else 0
    limbsSubRawAux (a.take (i + 1)) (b.take (i + 1)) 0 = (r.1 ++ [d2], b1 ||| b2) := by
  rw [List.take_succ_eq_append_getElem hiA, List.take_succ_eq_append_getElem hiB]
  have hlen : (a.take i).length = (b.take i).length := by
    rw [List.length_take_of_le (Nat.le_of_lt hiA), List.length_take_of_le (Nat.le_of_lt hiB)]
  have h := limbsSubRawAux_append (a.take i) (b.take i) [a[i]'hiA] [b[i]'hiB] 0 hlen
  simpa [limbsSubRawAux] using h

private theorem limbsSubRawAux_length :
    ∀ (a b : List UInt64) (bw : UInt64), a.length = b.length →
      (limbsSubRawAux a b bw).1.length = a.length
  | [], [], _, _ => by simp [limbsSubRawAux]
  | _ :: xs, _ :: ys, bw, h => by
    simp [limbsSubRawAux, limbsSubRawAux_length xs ys _ (Nat.succ.inj h)]

private theorem limbs_sub_raw_core (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (outPtr aPtr bPtr k : BitVec 64) (aLimbs bLimbs initOut : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hkLe : k.toNat ≤ rsaMaxLimbs)
    (haL : aLimbs.length = k.toNat) (hbL : bLimbs.length = k.toNat)
    (hoL : initOut.length = k.toNat)
    (hm : (array64 outPtr initOut ⋆ R) m)
    (hreadA : outPtr = aPtr ∧ initOut = aLimbs ∨ FrameLimbs64Readable R aPtr aLimbs)
    (hreadB : FrameLimbs64Readable R bPtr bLimbs)
    (hQ : let res := limbsSubRaw (bvLimbsToU64 aLimbs) (bvLimbsToU64 bLimbs)
      ∀ m', (array64 outPtr (u64LimbsToBv res.1) ⋆ R) m' → Q (res.2.toBitVec, ()) m') :
    Func.wpRoInd ro Γ Ψ bssl_rsa_limbs_sub_raw_body (outPtr, aPtr, bPtr, k, ()) m Q X := by
  unfold Func.wpRoInd bssl_rsa_limbs_sub_raw_body
  let aU := bvLimbsToU64 aLimbs
  let bU := bvLimbsToU64 bLimbs
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (bw, idx, ()) ml =>
    idx.toNat ≤ k.toNat ∧
    let r := limbsSubRawAux (aU.take idx.toNat) (bU.take idx.toNat) 0
    bw = r.2.toBitVec ∧
    (array64 outPtr (u64LimbsToBv r.1 ++ initOut.drop idx.toNat) ⋆ R) ml
  refine rsa_wpRoInd_loop_inv Inv (fun (_, idx, ()) _ => k.toNat - idx.toNat)
    (fun J hJ => hJ (0#64, 0#64, ()) m ⟨Nat.zero_le _, by simp [limbsSubRawAux],
      by simpa [limbsSubRawAux, u64LimbsToBv] using hm⟩)
    (fun J (bw, idx, ()) ml ⟨hile, hbw, hml⟩ ih => ?_)
  have hmax64 : rsaMaxLimbs = 64 := rfl
  by_cases hlt : idx.toNat < k.toNat
  · have hiA : idx.toNat < aLimbs.length := by omega
    have hiB : idx.toNat < bLimbs.length := by omega
    have hiU_A : idx.toNat < aU.length := by simp only [aU, bvLimbsToU64_length]; exact hiA
    have hiU_B : idx.toNat < bU.length := by simp only [bU, bvLimbsToU64_length]; exact hiB
    let r := limbsSubRawAux (aU.take idx.toNat) (bU.take idx.toNat) 0
    have hrLen : r.1.length = idx.toNat := by
      have ht : (aU.take idx.toNat).length = (bU.take idx.toNat).length := by
        rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
      rw [limbsSubRawAux_length _ _ _ ht, List.length_take_of_le (by omega)]
    let cur := u64LimbsToBv r.1 ++ initOut.drop idx.toNat
    have hcurLen : cur.length = k.toNat := by
      simp only [cur, List.length_append, u64LimbsToBv_length, hrLen, List.length_drop]; omega
    have hmul : idx * 8#64 = BitVec.ofNat 64 (8 * idx.toNat) :=
      bv64_mul8_eq_ofNat idx (by have := rsaMaxLimbs; omega)
    have hldA : loadVal (roLoadMem ro.mem ml) i64 (aPtr + idx * 8#64) =
        some (aLimbs[idx.toNat]'hiA) := by
      rw [hmul]
      rcases hreadA with ⟨rfl, hlim⟩ | hrA
      · have hld := load_u64_array64_ro (ro := ro) idx.toNat (by omega : idx.toNat < cur.length) hml
        have hle : (u64LimbsToBv r.1).length ≤ idx.toNat := by
          rw [u64LimbsToBv_length, hrLen]; exact Nat.le_refl _
        have hget : cur[idx.toNat]'(by omega) = aLimbs[idx.toNat]'hiA := by
          simp only [cur, List.getElem_append_right hle, u64LimbsToBv_length, hrLen,
            Nat.sub_self, List.getElem_drop, Nat.add_zero, hlim]
        rwa [hget] at hld
      · exact load_u64_frame_ro idx.toNat hiA hml hrA
    have hldB : loadVal (roLoadMem ro.mem ml) i64 (bPtr + idx * 8#64) =
        some (bLimbs[idx.toNat]'hiB) := by
      rw [hmul]; exact load_u64_frame_ro idx.toNat hiB hml hreadB
    let ai := aLimbs[idx.toNat]'hiA
    let bi := bLimbs[idx.toNat]'hiB
    let d1 := ai - bi
    let b1 : BitVec 64 := if ai.ult bi then 1#64 else 0#64
    let d2 := d1 - bw
    let b2 : BitVec 64 := if d1.ult bw then 1#64 else 0#64
    obtain ⟨hst, hml'⟩ := store_u64_array64 idx.toNat (by omega : idx.toNat < cur.length) d2 hml
    have hcurSet : cur.set idx.toNat d2 =
        u64LimbsToBv (limbsSubRawAux (aU.take (idx.toNat + 1)) (bU.take (idx.toNat + 1)) 0).1 ++
        initOut.drop (idx.toNat + 1) := by
      have hsucc := limbsSubRaw_take_succ aU bU idx.toNat hiU_A hiU_B
      rw [hsucc]; dsimp only
      have haU_i : aU[idx.toNat]'hiU_A = UInt64.ofBitVec ai := by simp [aU, bvLimbsToU64, ai]
      have hbU_i : bU[idx.toNat]'hiU_B = UInt64.ofBitVec bi := by simp [bU, bvLimbsToU64, bi]
      have hd2Eq : (aU[idx.toNat]'hiU_A - bU[idx.toNat]'hiU_B - r.2).toBitVec = d2 := by
        rw [haU_i, hbU_i]; dsimp only [d2, d1]; rw [hbw]; rfl
      rw [show u64LimbsToBv (r.1 ++ [aU[idx.toNat]'hiU_A - bU[idx.toNat]'hiU_B - r.2]) =
          u64LimbsToBv r.1 ++ [d2] by
        simp only [u64LimbsToBv, List.map_append, List.map_singleton, hd2Eq]]
      have hpref : (u64LimbsToBv r.1).length = idx.toNat := by
        rw [u64LimbsToBv_length, hrLen]
      dsimp only [cur]
      rw [List.set_append_right _ _ (by omega), hpref, Nat.sub_self,
        List.drop_eq_getElem_cons (by omega : idx.toNat < initOut.length),
        List.set_cons_zero, List.append_assoc, List.singleton_append]
    have hbwNext : (b1 ||| b2) =
        (limbsSubRawAux (aU.take (idx.toNat + 1)) (bU.take (idx.toNat + 1)) 0).2.toBitVec := by
      have hsucc := limbsSubRaw_take_succ aU bU idx.toNat hiU_A hiU_B
      rw [hsucc]; dsimp only
      have haU_i : aU[idx.toNat]'hiU_A = UInt64.ofBitVec ai := by simp [aU, bvLimbsToU64, ai]
      have hbU_i : bU[idx.toNat]'hiU_B = UInt64.ofBitVec bi := by simp [bU, bvLimbsToU64, bi]
      rw [haU_i, hbU_i]
      have h1 : b1 =
          (if UInt64.ofBitVec ai < UInt64.ofBitVec bi then (1 : UInt64) else 0).toBitVec := by
        dsimp only [b1]
        by_cases hc : ai.toNat < bi.toNat
        · have hlt1 : ai.ult bi = true := by simp [BitVec.ult, hc]
          have hlt2 : UInt64.ofBitVec ai < UInt64.ofBitVec bi := hc
          simp [hlt1, hlt2]
        · have hlt1 : ai.ult bi = false := by simp [BitVec.ult, hc]
          have hlt2 : ¬ (UInt64.ofBitVec ai < UInt64.ofBitVec bi) := hc
          simp [hlt1, hlt2]
      have h2 : b2 = (if UInt64.ofBitVec ai - UInt64.ofBitVec bi < r.2 then
          (1 : UInt64) else 0).toBitVec := by
        dsimp only [b2, d1]; rw [hbw]
        by_cases hc : (ai - bi).toNat < r.2.toNat
        · have hlt1 : (ai - bi).ult r.2.toBitVec = true := by
            simp only [BitVec.ult, decide_eq_true_eq]; exact hc
          have hlt2 : UInt64.ofBitVec ai - UInt64.ofBitVec bi < r.2 := hc
          change (if (ai - bi).ult r.2.toBitVec = true then 1#64 else 0#64) = _
          simp only [hlt1, hlt2, ↓reduceIte]; rfl
        · have hlt1 : (ai - bi).ult r.2.toBitVec = false := by
            simp only [BitVec.ult, decide_eq_false_iff_not]; exact hc
          have hlt2 : ¬ (UInt64.ofBitVec ai - UInt64.ofBitVec bi < r.2) := hc
          change (if (ai - bi).ult r.2.toBitVec = true then 1#64 else 0#64) = _
          simp only [hlt1, hlt2, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [h1, h2]; rfl
    have hidx1 : (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat = idx.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by have := k.isLt; omega)]
    have hml'Eq : (array64 outPtr (cur.set idx.toNat d2) ⋆ R)
        (Mem.storeInt ml (outPtr + idx * 8#64) 8 (ai - bi - bw).toInt) := by
      have hstEq : storeMem ml i64 (outPtr + BitVec.ofNat 64 (8 * idx.toNat)) d2 =
          Mem.storeInt ml (outPtr + idx * 8#64) 8 (ai - bi - bw).toInt := by
        rw [← hmul]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64, d2, d1]
        rw [BitVec.setWidth_eq]
      rwa [hstEq] at hml'
    have hdec : k.toNat - (idx + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
        k.toNat - idx.toNat := by
      rw [hidx1]; omega
    have hult : idx.ult k = true := by simp [BitVec.ult, hlt]
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      refine ⟨ai, hldA, bi, hldB, ?_⟩
      by_cases h1 : ai.toNat < bi.toNat <;> by_cases h2 : d1.toNat < bw.toNat
      · have hb1 : b1 = 1#64 := by simp [b1, BitVec.ult, h1]
        have hb2 : b2 = 1#64 := by simp [b2, BitVec.ult, h2]
        have hd1ToNat : (2 ^ 64 - bi.toNat + ai.toNat) % 2 ^ 64 = d1.toNat := by
          dsimp only [d1]; rw [BitVec.toNat_sub]
        sym =>
          fsteps_nogrp
          tactic => exact hdec
          tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hbwNext, hb1, hb2]; rfl,
            by rw [hidx1, ← hcurSet]; exact hml'Eq⟩
      · have hb1 : b1 = 1#64 := by simp [b1, BitVec.ult, h1]
        have hb2 : b2 = 0#64 := by simp [b2, BitVec.ult, h2]
        have hd1ToNat : (2 ^ 64 - bi.toNat + ai.toNat) % 2 ^ 64 = d1.toNat := by
          dsimp only [d1]; rw [BitVec.toNat_sub]
        sym =>
          fsteps_nogrp
          tactic => exact hdec
          tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hbwNext, hb1, hb2]; rfl,
            by rw [hidx1, ← hcurSet]; exact hml'Eq⟩
      · have hb1 : b1 = 0#64 := by simp [b1, BitVec.ult, h1]
        have hb2 : b2 = 1#64 := by simp [b2, BitVec.ult, h2]
        have hd1ToNat : (2 ^ 64 - bi.toNat + ai.toNat) % 2 ^ 64 = d1.toNat := by
          dsimp only [d1]; rw [BitVec.toNat_sub]
        sym =>
          fsteps_nogrp
          tactic => exact hdec
          tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hbwNext, hb1, hb2]; rfl,
            by rw [hidx1, ← hcurSet]; exact hml'Eq⟩
      · have hb1 : b1 = 0#64 := by simp [b1, BitVec.ult, h1]
        have hb2 : b2 = 0#64 := by simp [b2, BitVec.ult, h2]
        have hd1ToNat : (2 ^ 64 - bi.toNat + ai.toNat) % 2 ^ 64 = d1.toNat := by
          dsimp only [d1]; rw [BitVec.toNat_sub]
        sym =>
          fsteps_nogrp
          tactic => exact hdec
          tactic => exact ⟨by rw [hidx1]; omega, by rw [hidx1, ← hbwNext, hb1, hb2]; rfl,
            by rw [hidx1, ← hcurSet]; exact hml'Eq⟩
  · have hidxEq : idx.toNat = k.toNat := by omega
    have hult : idx.ult k = false := by simp [BitVec.ult, hlt]
    have haUL : aU.length = k.toNat := by simp [aU, bvLimbsToU64_length, haL]
    have hbUL : bU.length = k.toNat := by simp [bU, bvLimbsToU64_length, hbL]
    have hta : aU.take idx.toNat = aU := by rw [hidxEq, ← haUL, List.take_length]
    have htb : bU.take idx.toNat = bU := by rw [hidxEq, ← hbUL, List.take_length]
    have hdo : initOut.drop idx.toNat = [] := by rw [hidxEq, ← hoL, List.drop_length]
    rw [hta, htb] at hbw hml
    rw [hdo, List.append_nil] at hml
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      rw [hbw]; exact hQ ml hml

/-- FrameCalc V2.9 WP proof for `bssl_rsa_limbs_sub_raw`. -/
public theorem bssl_rsa_limbs_sub_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslRsaLimbsSubRawSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_limbs_sub_raw_body a m Q X := by
  rintro ⟨outPtr, aPtr, bPtr, k, ⟨⟩⟩ m Q X ⟨hkLe, hcases⟩
  rcases hcases with ⟨rfl, aLimbs, bLimbs, R, haL, hbL, hm, hrB, hQ⟩ |
    ⟨aLimbs, bLimbs, R, haL, hbL, hm, hrA, hrB, hQ⟩
  · exact limbs_sub_raw_core ro Γ Ψ outPtr outPtr bPtr k aLimbs bLimbs aLimbs R m Q X
      hkLe haL hbL haL hm (Or.inl ⟨rfl, rfl⟩) hrB hQ
  · have hmax64 : rsaMaxLimbs = 64 := rfl
    obtain ⟨initOut, hoL, hmArr⟩ := region_to_array64 k.toNat outPtr R m (by omega) hm
    exact limbs_sub_raw_core ro Γ Ψ outPtr aPtr bPtr k aLimbs bLimbs initOut R m Q X
      hkLe haL hbL hoL hmArr (Or.inr hrA) hrB hQ

#assert_std3 bssl_rsa_limbs_sub_raw_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
