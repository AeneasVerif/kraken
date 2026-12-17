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
# FrameCalc V2.9 WP Proof of `rsa_cios_mul_add`

Proves `rsa_cios_mul_add_wp` against `rsaCiosMulAddSpec`: CIOS Step 1 `t := ciosMulAdd t b ai`
on a `(k + 2)`-limb accumulator calling `bssl_rsa_mul64_128`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Digest.Digests
open scoped LeanQbe.T.FC

private theorem ciosMulAddLoop_length : ∀ (ts bs : List UInt64) (ai c : UInt64),
    ts.length = bs.length → (ciosMulAddLoop ts bs ai c).1.length = ts.length
  | [], [], _, _, _ => rfl
  | _ :: ts, _ :: bs, ai, c, h => by
    simp only [ciosMulAddLoop, List.length_cons] at h ⊢
    exact congrArg Nat.succ (ciosMulAddLoop_length ts bs ai _ (Nat.succ.inj h))
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private theorem ciosMulAddLoop_snoc : ∀ (ts bs : List UInt64) (t b ai c : UInt64),
    ts.length = bs.length →
    ciosMulAddLoop (ts ++ [t]) (bs ++ [b]) ai c =
      let r := ciosMulAddLoop ts bs ai c
      let p := mul64Split ai b
      let s1 := t + p.1
      let c1 : UInt64 := if s1 < t then 1 else 0
      let s2 := s1 + r.2
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      (r.1 ++ [s2], p.2 + c1 + c2)
  | [], [], t, b, ai, c, _ => rfl
  | t0 :: ts, b0 :: bs, t, b, ai, c, h => by
    simp only [List.cons_append, ciosMulAddLoop]
    rw [ciosMulAddLoop_snoc ts bs t b ai _ (Nat.succ.inj (by simpa using h))]
    rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h

private theorem ciosMulAddLoop_take_succ (tU bU : List UInt64) (ai : UInt64) (i : Nat)
    (hiT : i < tU.length) (hiB : i < bU.length) :
    ciosMulAddLoop (tU.take (i + 1)) (bU.take (i + 1)) ai 0 =
      let r := ciosMulAddLoop (tU.take i) (bU.take i) ai 0
      let p := mul64Split ai (bU[i]'hiB)
      let s1 := tU[i]'hiT + p.1
      let c1 : UInt64 := if s1 < tU[i]'hiT then 1 else 0
      let s2 := s1 + r.2
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      (r.1 ++ [s2], p.2 + c1 + c2) := by
  rw [List.take_succ_eq_append_getElem hiT, List.take_succ_eq_append_getElem hiB]
  exact ciosMulAddLoop_snoc (tU.take i) (bU.take i) (tU[i]'hiT) (bU[i]'hiB) ai 0
    (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])

private theorem bv64_ult_iff_u64_lt (x y : BitVec 64) :
    (UInt64.ofBitVec x < UInt64.ofBitVec y) ↔ x.toNat < y.toNat := Iff.rfl

private theorem list_drop_two {α : Type _} (xs : List α) (k : Nat) (h : xs.length = k + 2) :
    xs.drop k = [xs[k]'(by omega), xs[k + 1]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_nil_of_le (by omega)]

/-- FrameCalc V2.9 WP proof for `rsa_cios_mul_add`. -/
public theorem rsa_cios_mul_add_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMul : Γ.Has "bssl_rsa_mul64_128" bsslRsaMul64128Spec) :
    ∀ a m Q X, rsaCiosMulAddSpec a m Q X →
      Func.wpRoInd ro Γ Ψ rsa_cios_mul_add_body a m Q X := by
  rintro ⟨tPtr, bPtr, ai, k, ⟨⟩⟩ m Q X ⟨tLimbs, bLimbs, R, htL, hbL, hkLe, hm, hrB, hQ⟩
  unfold Func.wpRoInd rsa_cios_mul_add_body
  have hmax64 : rsaMaxLimbs = 64 := rfl
  let tU := bvLimbsToU64 tLimbs
  let bU := bvLimbsToU64 bLimbs
  let aiU := UInt64.ofBitVec ai
  have htUL : tU.length = k.toNat + 2 := by simp [tU, bvLimbsToU64_length, htL]
  have hbUL : bU.length = k.toNat := by simp [bU, bvLimbsToU64_length, hbL]
  let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (c, j, ()) ml =>
    j.toNat ≤ k.toNat ∧
    let r := ciosMulAddLoop (tU.take j.toNat) (bU.take j.toNat) aiU 0
    c = r.2.toBitVec ∧
    (array64 tPtr (u64LimbsToBv r.1 ++ tLimbs.drop j.toNat) ⋆ R) ml
  refine rsa_wpRoInd_loop_inv Inv (fun (_, j, ()) _ => k.toNat - j.toNat)
    (fun J hJ => hJ (0#64, 0#64, ()) m ⟨Nat.zero_le _, rfl,
      by simpa [ciosMulAddLoop, u64LimbsToBv] using hm⟩)
    (fun J (c, j, ()) ml ⟨hjle, hc, hml⟩ ih => ?_)
  by_cases hlt : j.toNat < k.toNat
  · have hjT : j.toNat < tLimbs.length := by omega
    have hjB : j.toNat < bLimbs.length := by omega
    have hjUT : j.toNat < tU.length := by omega
    have hjUB : j.toNat < bU.length := by omega
    let r := ciosMulAddLoop (tU.take j.toNat) (bU.take j.toNat) aiU 0
    have hrLen : r.1.length = j.toNat := by
      have htl : (tU.take j.toNat).length = (bU.take j.toNat).length := by
        rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
      rw [ciosMulAddLoop_length _ _ _ _ htl, List.length_take_of_le (by omega)]
    let cur := u64LimbsToBv r.1 ++ tLimbs.drop j.toNat
    have hcurLen : cur.length = k.toNat + 2 := by
      simp only [cur, List.length_append, u64LimbsToBv_length, hrLen, List.length_drop]; omega
    have hmul : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) := bv64_mul8_eq_ofNat j (by omega)
    let tj := tLimbs[j.toNat]'hjT
    let bj := bLimbs[j.toNat]'hjB
    have hgetCur : cur[j.toNat]'(by omega) = tj := by
      have hle : (u64LimbsToBv r.1).length ≤ j.toNat := by
        rw [u64LimbsToBv_length, hrLen]; exact Nat.le_refl _
      simp only [cur, List.getElem_append_right hle, u64LimbsToBv_length, hrLen,
        Nat.sub_self, List.getElem_drop, Nat.add_zero, tj]
    have hldB : loadVal (roLoadMem ro.mem ml) i64 (bPtr + j * 8#64) = some bj := by
      rw [hmul]; exact load_u64_frame_ro j.toNat hjB hml hrB
    have hldT : loadVal (roLoadMem ro.mem ml) i64 (tPtr + j * 8#64) = some tj := by
      rw [hmul]
      have h := load_u64_array64_ro (ro := ro) j.toNat (by omega : j.toNat < cur.length) hml
      rwa [hgetCur] at h
    let prod := mul64Split aiU (UInt64.ofBitVec bj)
    let lo : BitVec 64 := prod.1.toBitVec
    let hi : BitVec 64 := prod.2.toBitVec
    let s1 : BitVec 64 := tj + lo
    let c1 : BitVec 64 := if s1.toNat < tj.toNat then 1#64 else 0#64
    let s2 : BitVec 64 := s1 + c
    let c2 : BitVec 64 := if s2.toNat < s1.toNat then 1#64 else 0#64
    have hcurSet : cur.set j.toNat s2 =
        u64LimbsToBv (ciosMulAddLoop (tU.take (j.toNat + 1)) (bU.take (j.toNat + 1)) aiU 0).1 ++
        tLimbs.drop (j.toNat + 1) := by
      rw [ciosMulAddLoop_take_succ tU bU aiU j.toNat hjUT hjUB]; dsimp only
      have htUi : tU[j.toNat]'hjUT = UInt64.ofBitVec tj := by simp [tU, bvLimbsToU64, tj]
      have hbUi : bU[j.toNat]'hjUB = UInt64.ofBitVec bj := by simp [bU, bvLimbsToU64, bj]
      have hs2Eq : (tU[j.toNat]'hjUT + (mul64Split aiU (bU[j.toNat]'hjUB)).1 + r.2).toBitVec =
          s2 := by
        rw [htUi, hbUi]; dsimp only [s2, s1, lo, prod]; rw [hc]; rfl
      rw [show u64LimbsToBv (r.1 ++ [tU[j.toNat]'hjUT +
          (mul64Split aiU (bU[j.toNat]'hjUB)).1 + r.2]) = u64LimbsToBv r.1 ++ [s2] by
        simp only [u64LimbsToBv, List.map_append, List.map_singleton, hs2Eq]]
      have hpref : (u64LimbsToBv r.1).length = j.toNat := by rw [u64LimbsToBv_length, hrLen]
      dsimp only [cur]
      rw [List.set_append_right _ _ (by omega), hpref, Nat.sub_self,
        List.drop_eq_getElem_cons hjT, List.set_cons_zero, List.append_assoc,
        List.singleton_append]
    have hcNext : hi + c1 + c2 =
        (ciosMulAddLoop (tU.take (j.toNat + 1)) (bU.take (j.toNat + 1)) aiU 0).2.toBitVec := by
      rw [ciosMulAddLoop_take_succ tU bU aiU j.toNat hjUT hjUB]; dsimp only
      have htUi : tU[j.toNat]'hjUT = UInt64.ofBitVec tj := by simp [tU, bvLimbsToU64, tj]
      have hbUi : bU[j.toNat]'hjUB = UInt64.ofBitVec bj := by simp [bU, bvLimbsToU64, bj]
      rw [htUi, hbUi]
      have h1 : c1 = (if UInt64.ofBitVec tj + prod.1 < UInt64.ofBitVec tj then
          (1 : UInt64) else 0).toBitVec := by
        dsimp only [c1, s1, lo]
        by_cases h : (tj + prod.1.toBitVec).toNat < tj.toNat
        · have hu : UInt64.ofBitVec tj + prod.1 < UInt64.ofBitVec tj := h
          rw [ite_eq_left h, ite_eq_left hu]; rfl
        · have hu : ¬ (UInt64.ofBitVec tj + prod.1 < UInt64.ofBitVec tj) := h
          rw [ite_eq_right h, ite_eq_right hu]; rfl
      have h2 : c2 = (if UInt64.ofBitVec tj + prod.1 + r.2 < UInt64.ofBitVec tj + prod.1 then
          (1 : UInt64) else 0).toBitVec := by
        dsimp only [c2, s2, s1, lo]
        by_cases h : (tj + prod.1.toBitVec + c).toNat < (tj + prod.1.toBitVec).toNat
        · have hu : UInt64.ofBitVec tj + prod.1 + r.2 < UInt64.ofBitVec tj + prod.1 := by
            change (tj + prod.1.toBitVec + r.2.toBitVec).toNat < (tj + prod.1.toBitVec).toNat
            rwa [← hc]
          rw [ite_eq_left h, ite_eq_left hu]; rfl
        · have hu : ¬ (UInt64.ofBitVec tj + prod.1 + r.2 < UInt64.ofBitVec tj + prod.1) := by
            change ¬ ((tj + prod.1.toBitVec + r.2.toBitVec).toNat < (tj + prod.1.toBitVec).toNat)
            rwa [← hc]
          rw [ite_eq_right h, ite_eq_right hu]; rfl
      rw [h1, h2]; rfl
    have hj1 : (j + BitVec.signExtend 64 (1 : BitVec 32)).toNat = j.toNat + 1 := by
      have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
      rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hdec : k.toNat - (j + BitVec.signExtend 64 (1 : BitVec 32)).toNat < k.toNat - j.toNat := by
      rw [hj1]; omega
    dsimp only [Blocks.get]
    sym => fsteps_nogrp; tactic =>
      rename_i hiPtr hiBs _ hhiL _ m1 hm1 _ _ m1z hm1z
      have hm1zReg : (region hiPtr 8 ⋆ Eq ml) m1z := by
        rw [bytes_eq_eq_At] at hm1z
        exact eq_At_to_region_sep (Int.toBytes_length 8 _) (by fperm hm1z)
      have hldB1 : loadVal (roLoadMem ro.mem m1z) i64 (bPtr + j * 8#64) = some bj := by
        rcases sep_iff.mp (by fperm hm1zReg : (Eq ml ⋆ region hiPtr 8) m1z) with
          ⟨_, mH, hu, hd, rfl, _⟩
        have h1 : ((array64 tPtr cur ⋆ R) ⋆ Eq mH) m1z := sep_iff.mpr ⟨ml, mH, hu, hd, hml, rfl⟩
        rw [hmul]
        have h2 : (array64 tPtr cur ⋆ (R ⋆ Eq mH)) m1z := by fperm h1
        exact load_u64_frame_ro j.toNat hjB h2 fun mr hmr => by
          rcases sep_iff.mp hmr with ⟨mR, _, huR, hdR, hR, rfl⟩
          obtain ⟨R', hmR⟩ := hrB mR hR
          exact ⟨R' ⋆ Eq mH, by
            have h3 : ((array64 bPtr bLimbs ⋆ R') ⋆ Eq mH) mr :=
              sep_iff.mpr ⟨mR, mH, huR, hdR, hmR, rfl⟩
            fperm h3⟩
      refine ⟨bj, hldB1, ?_⟩
      refine rsa_wpRoInd_call_has hMul
        (fun r m2 => r.1 = lo ∧ (cell64 hiPtr hi ⋆ Eq ml) m2)
        (by
          dsimp only [bsslRsaMul64128Spec, vals, Arg.val]
          exact ⟨Eq ml, hm1zReg, fun m2 hm2 => ⟨rfl, hm2⟩⟩)
        fun ⟨loV, ⟨⟩⟩ m2 ⟨hlo, hm2⟩ => by
          subst hlo
          have hldHi2 : loadVal (roLoadMem ro.mem m2) i64 hiPtr = some hi := load_cell64_ro hm2
          have hm2Reg : (Eq ml ⋆ region hiPtr 8) m2 := by
            have h := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h)) hm2
            fperm h
          rcases sep_iff.mp hm2Reg with ⟨_, mH, huH, hdH, rfl, hmH⟩
          have hm2Arr : (array64 tPtr cur ⋆ (R ⋆ Eq mH)) m2 := by
            have h1 : ((array64 tPtr cur ⋆ R) ⋆ Eq mH) m2 :=
              sep_iff.mpr ⟨ml, mH, huH, hdH, hml, rfl⟩
            fperm h1
          have hldT2 : loadVal (roLoadMem ro.mem m2) i64 (tPtr + j * 8#64) = some tj := by
            rw [hmul]
            have h := load_u64_array64_ro (ro := ro) j.toNat
              (by omega : j.toNat < cur.length) hm2Arr
            rwa [hgetCur] at h
          obtain ⟨_, hm2St⟩ := store_u64_array64 j.toNat (by omega : j.toNat < cur.length) s2 hm2Arr
          have hm2StEq : (array64 tPtr (cur.set j.toNat s2) ⋆ (R ⋆ Eq mH))
              (Mem.storeInt m2 (tPtr + j * 8#64) 8 s2.toInt) := by
            have hstEq : storeMem m2 i64 (tPtr + BitVec.ofNat 64 (8 * j.toNat)) s2 =
                Mem.storeInt m2 (tPtr + j * 8#64) 8 s2.toInt := by
              rw [← hmul]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]
              rw [BitVec.setWidth_eq]
            rwa [hstEq] at hm2St
          have hm2Reclaim : ∃ m3, (Eq m3 ⋆ region hiPtr 8)
              (Mem.storeInt m2 (tPtr + j * 8#64) 8 s2.toInt) ∧
              (array64 tPtr (cur.set j.toNat s2) ⋆ R) m3 := by
            have h1 : ((array64 tPtr (cur.set j.toNat s2) ⋆ R) ⋆ Eq mH)
                (Mem.storeInt m2 (tPtr + j * 8#64) 8 s2.toInt) := by fperm hm2StEq
            rcases sep_iff.mp h1 with ⟨m3, _, hu3, hd3, hm3, rfl⟩
            exact ⟨m3, sep_iff.mpr ⟨m3, mH, hu3, hd3, rfl, hmH⟩, hm3⟩
          have hm2Cell : (array64 tPtr cur ⋆ (R ⋆ cell64 hiPtr hi)) m2 := by
            rcases sep_iff.mp (by fperm hm2 : (Eq ml ⋆ cell64 hiPtr hi) m2) with
              ⟨_, mC, huC, hdC, rfl, hC⟩
            have h1 : ((array64 tPtr cur ⋆ R) ⋆ cell64 hiPtr hi) m2 :=
              sep_iff.mpr ⟨ml, mC, huC, hdC, hml, hC⟩
            fperm h1
          obtain ⟨_, hm2StCell⟩ := store_u64_array64 j.toNat (by omega : j.toNat < cur.length)
            s2 hm2Cell
          have hldHi3 : loadVal (roLoadMem ro.mem (Mem.storeInt m2 (tPtr + j * 8#64) 8 s2.toInt))
              i64 hiPtr = some hi := by
            have hstEq : storeMem m2 i64 (tPtr + BitVec.ofNat 64 (8 * j.toNat)) s2 =
                Mem.storeInt m2 (tPtr + j * 8#64) 8 s2.toInt := by
              rw [← hmul]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]
              rw [BitVec.setWidth_eq]
            rw [hstEq] at hm2StCell
            exact load_cell64_ro (by fperm hm2StCell)
          obtain ⟨m3, hm3Rec, hm3Arr⟩ := hm2Reclaim
          refine ⟨tj, hldT2, ?_⟩
          by_cases h1 : s1.toNat < tj.toNat <;> by_cases h2 : s2.toNat < s1.toNat
          · have hc1 : c1 = 1#64 := by simp [c1, h1]
            have hc2 : c2 = 1#64 := by simp [c2, h2]
            have hs1N : (tj.toNat + lo.toNat) % 2 ^ 64 = s1.toNat := BitVec.toNat_add _ _
            have hs2N : (s1.toNat + c.toNat) % 2 ^ 64 = s2.toNat := BitVec.toNat_add _ _
            sym => fsteps_nogrp; tactic =>
              refine ⟨m3, hm3Rec, ?_⟩
              sym =>
                fsteps_nogrp
                tactic => exact hdec
                tactic => exact ⟨by rw [hj1]; omega,
                  by rw [hj1, ← hcNext, hc1, hc2]; rfl,
                  by rw [hj1, ← hcurSet]; exact hm3Arr⟩
          · have hc1 : c1 = 1#64 := by simp [c1, h1]
            have hc2 : c2 = 0#64 := by simp [c2, h2]
            have hs1N : (tj.toNat + lo.toNat) % 2 ^ 64 = s1.toNat := BitVec.toNat_add _ _
            have hs2N : (s1.toNat + c.toNat) % 2 ^ 64 = s2.toNat := BitVec.toNat_add _ _
            sym => fsteps_nogrp; tactic =>
              refine ⟨m3, hm3Rec, ?_⟩
              sym =>
                fsteps_nogrp
                tactic => exact hdec
                tactic => exact ⟨by rw [hj1]; omega,
                  by rw [hj1, ← hcNext, hc1, hc2]; rfl,
                  by rw [hj1, ← hcurSet]; exact hm3Arr⟩
          · have hc1 : c1 = 0#64 := by simp [c1, h1]
            have hc2 : c2 = 1#64 := by simp [c2, h2]
            have hs1N : (tj.toNat + lo.toNat) % 2 ^ 64 = s1.toNat := BitVec.toNat_add _ _
            have hs2N : (s1.toNat + c.toNat) % 2 ^ 64 = s2.toNat := BitVec.toNat_add _ _
            sym => fsteps_nogrp; tactic =>
              refine ⟨m3, hm3Rec, ?_⟩
              sym =>
                fsteps_nogrp
                tactic => exact hdec
                tactic => exact ⟨by rw [hj1]; omega,
                  by rw [hj1, ← hcNext, hc1, hc2]; rfl,
                  by rw [hj1, ← hcurSet]; exact hm3Arr⟩
          · have hc1 : c1 = 0#64 := by simp [c1, h1]
            have hc2 : c2 = 0#64 := by simp [c2, h2]
            have hs1N : (tj.toNat + lo.toNat) % 2 ^ 64 = s1.toNat := BitVec.toNat_add _ _
            have hs2N : (s1.toNat + c.toNat) % 2 ^ 64 = s2.toNat := BitVec.toNat_add _ _
            sym => fsteps_nogrp; tactic =>
              refine ⟨m3, hm3Rec, ?_⟩
              sym =>
                fsteps_nogrp
                tactic => exact hdec
                tactic => exact ⟨by rw [hj1]; omega,
                  by rw [hj1, ← hcNext, hc1, hc2]; rfl,
                  by rw [hj1, ← hcurSet]; exact hm3Arr⟩
  · have hjEq : j.toNat = k.toNat := by omega
    rw [hjEq, ← hbUL, List.take_length, hbUL] at hc hml
    let r := ciosMulAddLoop (tU.take k.toNat) bU aiU 0
    have hrLen : r.1.length = k.toNat := by
      rw [ciosMulAddLoop_length _ _ _ _ (by rw [List.length_take_of_le (by omega), hbUL]),
        List.length_take_of_le (by omega)]
    have hdrop2 : tLimbs.drop k.toNat = [tLimbs[k.toNat]'(by omega),
        tLimbs[k.toNat + 1]'(by omega)] := list_drop_two tLimbs k.toNat htL
    rw [hdrop2] at hml
    let tk := tLimbs[k.toNat]'(by omega)
    let tk1 := tLimbs[k.toNat + 1]'(by omega)
    let curEnd := u64LimbsToBv r.1 ++ [tk, tk1]
    have hcurEndL : curEnd.length = k.toNat + 2 := by
      simp only [curEnd, List.length_append, u64LimbsToBv_length, hrLen, List.length_cons,
        List.length_nil]
    have hmulK : k * 8#64 = BitVec.ofNat 64 (8 * k.toNat) := bv64_mul8_eq_ofNat k (by omega)
    have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hmulK1 : (k + (1 : BitVec 64)) * 8#64 = BitVec.ofNat 64 (8 * (k.toNat + 1)) := by
      rw [bv64_mul8_eq_ofNat _ (by rw [hk1]; omega), hk1]
    have hprefK : (u64LimbsToBv r.1).length = k.toNat := by rw [u64LimbsToBv_length, hrLen]
    have hgetK : curEnd[k.toNat]'(by omega) = tk := by
      simp [curEnd, List.getElem_append_right (by rw [hprefK]; exact Nat.le_refl _), hprefK]
    have hgetK1 : curEnd[k.toNat + 1]'(by omega) = tk1 := by
      have hle : (u64LimbsToBv r.1).length ≤ k.toNat + 1 := by rw [hprefK]; omega
      dsimp only [curEnd]
      rw [List.getElem_append_right hle]
      simp only [hprefK, show k.toNat + 1 - k.toNat = 1 by omega]; rfl
    have hldK : loadVal (roLoadMem ro.mem ml) i64 (tPtr + k * 8#64) = some tk := by
      rw [hmulK]
      have h := load_u64_array64_ro (ro := ro) k.toNat (by omega : k.toNat < curEnd.length) hml
      rwa [hgetK] at h
    let sk := tk + c
    let ck : BitVec 64 := if sk.toNat < tk.toNat then 1#64 else 0#64
    obtain ⟨hokK, hstK⟩ := store_u64_array64 k.toNat (by omega : k.toNat < curEnd.length) sk hml
    have hsetK : curEnd.set k.toNat sk = u64LimbsToBv r.1 ++ [sk, tk1] := by
      dsimp only [curEnd]
      rw [List.set_append_right _ _ (by rw [hprefK]; exact Nat.le_refl _), hprefK, Nat.sub_self,
        List.set_cons_zero]
    rw [hsetK] at hstK
    let curMid := u64LimbsToBv r.1 ++ [sk, tk1]
    have hcurMidL : curMid.length = k.toNat + 2 := by
      simp only [curMid, List.length_append, u64LimbsToBv_length, hrLen, List.length_cons,
        List.length_nil]
    obtain ⟨hokK1, hstK1⟩ := store_u64_array64 (k.toNat + 1)
      (by omega : k.toNat + 1 < curMid.length) (tk1 + ck) hstK
    have hsetK1 : curMid.set (k.toNat + 1) (tk1 + ck) = u64LimbsToBv r.1 ++ [sk, tk1 + ck] := by
      dsimp only [curMid]
      rw [List.set_append_right _ _ (by rw [hprefK]; omega), hprefK,
        show k.toNat + 1 - k.toNat = 1 by omega, List.set_cons_succ, List.set_cons_zero]
    rw [hsetK1] at hstK1
    have hfinEq : u64LimbsToBv (ciosMulAdd tU bU aiU) = u64LimbsToBv r.1 ++ [sk, tk1 + ck] := by
      dsimp only [ciosMulAdd]
      rw [hbUL]
      have htkD : tU.getD k.toNat 0 = UInt64.ofBitVec tk := by
        simp [tU, bvLimbsToU64, List.getD, htL, tk]
      have htk1D : tU.getD (k.toNat + 1) 0 = UInt64.ofBitVec tk1 := by
        simp [tU, bvLimbsToU64, List.getD, htL, tk1]
      rw [htkD, htk1D]
      have hskU : (UInt64.ofBitVec tk + r.2).toBitVec = sk := by dsimp only [sk]; rw [hc]; rfl
      have hckU : (if UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk then
          (1 : UInt64) else 0).toBitVec = ck := by
        dsimp only [ck, sk]
        by_cases h : (tk + c).toNat < tk.toNat
        · have hu : UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk := by
            change (tk + r.2.toBitVec).toNat < tk.toNat; rwa [← hc]
          rw [ite_eq_left h, ite_eq_left hu]; rfl
        · have hu : ¬ (UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk) := by
            change ¬ ((tk + r.2.toBitVec).toNat < tk.toNat); rwa [← hc]
          rw [ite_eq_right h, ite_eq_right hu]; rfl
      have htk1U : (UInt64.ofBitVec tk1 + (if UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk then
          (1 : UInt64) else 0)).toBitVec = tk1 + ck := by
        rw [← hckU]; rfl
      simp only [u64LimbsToBv, List.map_append, List.map_cons, List.map_nil]
      change List.map UInt64.toBitVec r.1 ++
        [(UInt64.ofBitVec tk + r.2).toBitVec,
          (UInt64.ofBitVec tk1 + (if UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk then
            (1 : UInt64) else 0)).toBitVec] = _
      rw [hskU, htk1U]
    have hst1Eq : storeMem ml i64 (tPtr + BitVec.ofNat 64 (8 * k.toNat)) sk =
        Mem.storeInt ml (tPtr + k * 8#64) 8 sk.toInt := by
      rw [← hmulK]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]; rw [BitVec.setWidth_eq]
    have hst2Eq : storeMem (Mem.storeInt ml (tPtr + k * 8#64) 8 sk.toInt) i64
        (tPtr + BitVec.ofNat 64 (8 * (k.toNat + 1))) (tk1 + ck) =
        Mem.storeInt (Mem.storeInt ml (tPtr + k * 8#64) 8 sk.toInt)
          (tPtr + (k + (1 : BitVec 64)) * 8#64) 8 (tk1 + ck).toInt := by
      rw [← hmulK1]; dsimp only [storeMem, toBits, Ty.bytes, Ty.size, i64]; rw [BitVec.setWidth_eq]
    have hokK' : storeOk ml i64 (tPtr + k * 8#64) := by rwa [hmulK]
    have hokK1' : storeOk (storeMem ml i64 (tPtr + k * 8#64) sk) i64
        (tPtr + (k + (1 : BitVec 64)) * 8#64) := by
      rw [hmulK, hmulK1]; exact hokK1
    have hldK1' : loadVal (roLoadMem ro.mem (storeMem ml i64 (tPtr + k * 8#64) sk)) i64
        (tPtr + (k + (1 : BitVec 64)) * 8#64) = some tk1 := by
      rw [hmulK, hmulK1]
      have h := load_u64_array64_ro (ro := ro) (k.toNat + 1)
        (by omega : k.toNat + 1 < curMid.length) hstK
      have hg : curMid[k.toNat + 1]'(by omega) = tk1 := by
        have hle : (u64LimbsToBv r.1).length ≤ k.toNat + 1 := by rw [hprefK]; omega
        dsimp only [curMid]
        rw [List.getElem_append_right hle]
        simp only [hprefK, show k.toNat + 1 - k.toNat = 1 by omega]; rfl
      rwa [hg] at h
    have hmFinQ : Q () (storeMem (storeMem ml i64 (tPtr + k * 8#64) sk) i64
        (tPtr + (k + (1 : BitVec 64)) * 8#64) (tk1 + ck)) := by
      apply hQ; rw [hfinEq, hmulK, hmulK1]; exact hstK1
    clear hml hstK hstK1 hst1Eq hst2Eq hfinEq hm
    dsimp only [Blocks.get]
    by_cases hck : sk.toNat < tk.toNat
    · have hck1 : ck = 1#64 := by simp [ck, hck]
      have hskN : (tk.toNat + c.toNat) % 2 ^ 64 = sk.toNat := BitVec.toNat_add _ _
      sym => fsteps_nogrp; tactic =>
        refine ⟨tk, hldK, ?_⟩
        sym => fsteps_nogrp; tactic =>
          refine ⟨hokK', ?_⟩
          sym => fsteps_nogrp; tactic =>
            refine ⟨tk1, hldK1', ?_⟩
            sym => fsteps_nogrp; tactic =>
              refine ⟨hokK1', ?_⟩
              sym => fsteps_nogrp; tactic =>
                rw [hck1] at hmFinQ; exact hmFinQ
    · have hck0 : ck = 0#64 := by simp [ck, hck]
      have hskN : (tk.toNat + c.toNat) % 2 ^ 64 = sk.toNat := BitVec.toNat_add _ _
      sym => fsteps_nogrp; tactic =>
        refine ⟨tk, hldK, ?_⟩
        sym => fsteps_nogrp; tactic =>
          refine ⟨hokK', ?_⟩
          sym => fsteps_nogrp; tactic =>
            refine ⟨tk1, hldK1', ?_⟩
            sym => fsteps_nogrp; tactic =>
              refine ⟨hokK1', ?_⟩
              sym => fsteps_nogrp; tactic =>
                rw [hck0] at hmFinQ; exact hmFinQ

#assert_std3 rsa_cios_mul_add_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
