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
# FrameCalc V2.9 WP Proof of `rsa_cios_reduce_step`

Proves `rsa_cios_reduce_step_wp` against `rsaCiosReduceStepSpec`: CIOS Step 2 word reduction
`t := ciosReduceStep t n n0` on a `(k + 2)`-limb accumulator (`k ≥ 1`) calling
`bssl_rsa_mul64_128`.
-/

set_option autoImplicit false
-- preflight: allow-maxhb: variable-width 64-limb CIOS Montgomery reduction loop WP proof
set_option maxHeartbeats 1200000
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

private theorem ciosRedLoop_length : ∀ (ts ns : List UInt64) (m c : UInt64),
    ts.length = ns.length → (ciosRedLoop ts ns m c).1.length = ts.length
  | [], [], _, _, _ => rfl
  | _ :: ts, _ :: ns, m, c, h => by
    simp only [ciosRedLoop, List.length_cons] at h ⊢
    exact congrArg Nat.succ (ciosRedLoop_length ts ns m _ (Nat.succ.inj h))
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private theorem ciosRedLoop_snoc : ∀ (ts ns : List UInt64) (t n m c : UInt64),
    ts.length = ns.length →
    ciosRedLoop (ts ++ [t]) (ns ++ [n]) m c =
      let r := ciosRedLoop ts ns m c
      let p := mul64Split m n
      let s1 := t + p.1
      let c1 : UInt64 := if s1 < t then 1 else 0
      let s2 := s1 + r.2
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      (r.1 ++ [s2], p.2 + c1 + c2)
  | [], [], _, _, _, _, _ => rfl
  | t0 :: ts, n0 :: ns, t, n, m, c, h => by
    simp only [List.cons_append, ciosRedLoop]
    rw [ciosRedLoop_snoc ts ns t n m _ (Nat.succ.inj (by simpa using h))]
    rfl
  | [], _ :: _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h

private theorem ciosRedLoop_take_succ (tU nU : List UInt64) (m cStart : UInt64) (i : Nat)
    (hiT : i + 1 < tU.length) (hiN : i + 1 < nU.length) :
    ciosRedLoop ((tU.drop 1).take (i + 1)) ((nU.drop 1).take (i + 1)) m cStart =
      let r := ciosRedLoop ((tU.drop 1).take i) ((nU.drop 1).take i) m cStart
      let p := mul64Split m (nU[i + 1]'hiN)
      let s1 := tU[i + 1]'hiT + p.1
      let c1 : UInt64 := if s1 < tU[i + 1]'hiT then 1 else 0
      let s2 := s1 + r.2
      let c2 : UInt64 := if s2 < s1 then 1 else 0
      (r.1 ++ [s2], p.2 + c1 + c2) := by
  have hiTd : i < (tU.drop 1).length := by rw [List.length_drop]; omega
  have hiNd : i < (nU.drop 1).length := by rw [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem hiTd, List.take_succ_eq_append_getElem hiNd]
  have hgetT : (tU.drop 1)[i]'hiTd = tU[i + 1]'hiT := by
    rw [List.getElem_drop]; congr 1; omega
  have hgetN : (nU.drop 1)[i]'hiNd = nU[i + 1]'hiN := by
    rw [List.getElem_drop]; congr 1; omega
  rw [hgetT, hgetN]
  exact ciosRedLoop_snoc ((tU.drop 1).take i) ((nU.drop 1).take i)
    (tU[i + 1]'hiT) (nU[i + 1]'hiN) m cStart
    (by rw [List.length_take_of_le (by omega), List.length_take_of_le (by omega)])

private theorem list_drop_three {α : Type _} (xs : List α) (k : Nat) (hk : 1 ≤ k)
    (h : xs.length = k + 2) :
    xs.drop (k - 1) = [xs[k - 1]'(by omega), xs[k]'(by omega), xs[k + 1]'(by omega)] := by
  rw [List.drop_eq_getElem_cons (by omega), show k - 1 + 1 = k by omega,
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_nil_of_le (by omega)]

private theorem ciosReduceStep_tail_eq (tU nU : List UInt64) (n0U cStartU : UInt64)
    (t0 nLimb0 tk tk1 c : BitVec 64) (k : Nat) (hnL : nU.length = k)
    (ht0 : tU.getD 0 0 = UInt64.ofBitVec t0) (hn0 : nU.getD 0 0 = UInt64.ofBitVec nLimb0)
    (htk : tU.getD k 0 = UInt64.ofBitVec tk) (htk1 : tU.getD (k + 1) 0 = UInt64.ofBitVec tk1)
    (hcSt : (mul64Split (UInt64.ofBitVec t0 * n0U) (UInt64.ofBitVec nLimb0)).2 +
      (if UInt64.ofBitVec t0 +
        (mul64Split (UInt64.ofBitVec t0 * n0U) (UInt64.ofBitVec nLimb0)).1 <
        UInt64.ofBitVec t0 then (1 : UInt64) else 0) = cStartU)
    (hc : c = (ciosRedLoop ((tU.drop 1).take (k - 1)) (nU.drop 1)
      (UInt64.ofBitVec t0 * n0U) cStartU).2.toBitVec) :
    let r := ciosRedLoop ((tU.drop 1).take (k - 1)) (nU.drop 1) (UInt64.ofBitVec t0 * n0U) cStartU
    let sk := tk + c
    let ck : BitVec 64 := if sk.toNat < tk.toNat then 1#64 else 0#64
    u64LimbsToBv (ciosReduceStep tU nU n0U) = u64LimbsToBv r.1 ++ [sk, tk1 + ck, 0#64] := by
  dsimp only [ciosReduceStep]
  rw [hnL, ht0, hn0, htk, htk1, hcSt]
  let r := ciosRedLoop ((tU.drop 1).take (k - 1)) (nU.drop 1) (UInt64.ofBitVec t0 * n0U) cStartU
  let sk := tk + c
  let ck : BitVec 64 := if sk.toNat < tk.toNat then 1#64 else 0#64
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
  have htk1U : (UInt64.ofBitVec tk1 +
      (if UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk then (1 : UInt64) else 0)).toBitVec =
      tk1 + ck := by rw [← hckU]; rfl
  simp only [u64LimbsToBv, List.map_append, List.map_cons, List.map_nil]
  change List.map UInt64.toBitVec r.1 ++
    [(UInt64.ofBitVec tk + r.2).toBitVec,
      (UInt64.ofBitVec tk1 + (if UInt64.ofBitVec tk + r.2 < UInt64.ofBitVec tk then
        (1 : UInt64) else 0)).toBitVec, (0 : UInt64).toBitVec] = _
  rw [hskU, htk1U]; rfl

private theorem ciosRedLoop_step_eq (tU nU : List UInt64) (tLimbs : List (BitVec 64))
    (mU cStartU : UInt64) (tj nj c : BitVec 64) (j : Nat)
    (hjPos : 1 ≤ j) (hjT : j < tLimbs.length) (hjUT : j < tU.length) (hjUN : j < nU.length)
    (htU : tU[j]'hjUT = UInt64.ofBitVec tj) (hnU : nU[j]'hjUN = UInt64.ofBitVec nj)
    (hc : c = (ciosRedLoop ((tU.drop 1).take (j - 1)) ((nU.drop 1).take (j - 1))
      mU cStartU).2.toBitVec)
    (hrLen : (ciosRedLoop ((tU.drop 1).take (j - 1)) ((nU.drop 1).take (j - 1)) mU cStartU).1.length
      = j - 1) :
    let r := ciosRedLoop ((tU.drop 1).take (j - 1)) ((nU.drop 1).take (j - 1)) mU cStartU
    let cur := u64LimbsToBv r.1 ++ tLimbs.drop (j - 1)
    let prod := mul64Split mU (UInt64.ofBitVec nj)
    let s1 := tj + prod.1.toBitVec
    let c1 : BitVec 64 := if s1.toNat < tj.toNat then 1#64 else 0#64
    let s2 := s1 + c
    let c2 : BitVec 64 := if s2.toNat < s1.toNat then 1#64 else 0#64
    cur.set (j - 1) s2 =
      u64LimbsToBv (ciosRedLoop ((tU.drop 1).take j) ((nU.drop 1).take j) mU cStartU).1 ++
      tLimbs.drop j ∧
    prod.2.toBitVec + c1 + c2 =
      (ciosRedLoop ((tU.drop 1).take j) ((nU.drop 1).take j) mU cStartU).2.toBitVec := by
  have hjeq : j = (j - 1) + 1 := by omega
  let r := ciosRedLoop ((tU.drop 1).take (j - 1)) ((nU.drop 1).take (j - 1)) mU cStartU
  let prod := mul64Split mU (UInt64.ofBitVec nj)
  let s1 := tj + prod.1.toBitVec
  let c1 : BitVec 64 := if s1.toNat < tj.toNat then 1#64 else 0#64
  let s2 := s1 + c
  let c2 : BitVec 64 := if s2.toNat < s1.toNat then 1#64 else 0#64
  have hts := ciosRedLoop_take_succ tU nU mU cStartU (j - 1) (by omega) (by omega)
  have hts' : ciosRedLoop ((tU.drop 1).take j) ((nU.drop 1).take j) mU cStartU =
      let p := mul64Split mU (UInt64.ofBitVec nj)
      let u1 := UInt64.ofBitVec tj + p.1
      let uc1 : UInt64 := if u1 < UInt64.ofBitVec tj then 1 else 0
      let u2 := u1 + r.2
      let uc2 : UInt64 := if u2 < u1 then 1 else 0
      (r.1 ++ [u2], p.2 + uc1 + uc2) := by
    have ht1 : tU[(j - 1) + 1]'(by omega) = UInt64.ofBitVec tj := by
      simpa only [← hjeq] using htU
    have hn1 : nU[(j - 1) + 1]'(by omega) = UInt64.ofBitVec nj := by
      simpa only [← hjeq] using hnU
    rw [ht1, hn1] at hts
    simpa only [← hjeq] using hts
  constructor
  · rw [hts']; dsimp only
    have hs2Eq : (UInt64.ofBitVec tj + prod.1 + r.2).toBitVec = s2 := by
      dsimp only [s2, s1, prod]; rw [hc]; rfl
    rw [show u64LimbsToBv (r.1 ++ [UInt64.ofBitVec tj + prod.1 + r.2]) =
        u64LimbsToBv r.1 ++ [s2] by
      simp only [u64LimbsToBv, List.map_append, List.map_singleton, hs2Eq]]
    have hpref : (u64LimbsToBv r.1).length = j - 1 := by rw [u64LimbsToBv_length, hrLen]
    change (u64LimbsToBv r.1 ++ tLimbs.drop (j - 1)).set (j - 1) s2 = _
    rw [List.set_append_right _ _ (by omega), hpref, Nat.sub_self,
      List.drop_eq_getElem_cons (by omega : j - 1 < tLimbs.length),
      List.set_cons_zero, List.append_assoc, List.singleton_append, ← hjeq]
  · rw [hts']; dsimp only
    have h1 : c1 = (if UInt64.ofBitVec tj + prod.1 < UInt64.ofBitVec tj then
        (1 : UInt64) else 0).toBitVec := by
      dsimp only [c1, s1]
      by_cases h : (tj + prod.1.toBitVec).toNat < tj.toNat
      · have hu : UInt64.ofBitVec tj + prod.1 < UInt64.ofBitVec tj := h
        rw [ite_eq_left h, ite_eq_left hu]; rfl
      · have hu : ¬ (UInt64.ofBitVec tj + prod.1 < UInt64.ofBitVec tj) := h
        rw [ite_eq_right h, ite_eq_right hu]; rfl
    have h2 : c2 = (if UInt64.ofBitVec tj + prod.1 + r.2 <
        UInt64.ofBitVec tj + prod.1 then (1 : UInt64) else 0).toBitVec := by
      dsimp only [c2, s2, s1]
      by_cases h : (tj + prod.1.toBitVec + c).toNat < (tj + prod.1.toBitVec).toNat
      · have hu : UInt64.ofBitVec tj + prod.1 + r.2 < UInt64.ofBitVec tj + prod.1 := by
          change (tj + prod.1.toBitVec + r.2.toBitVec).toNat < (tj + prod.1.toBitVec).toNat
          rwa [← hc]
        rw [ite_eq_left h, ite_eq_left hu]; rfl
      · have hu : ¬ (UInt64.ofBitVec tj + prod.1 + r.2 < UInt64.ofBitVec tj + prod.1) := by
          change ¬ ((tj + prod.1.toBitVec + r.2.toBitVec).toNat < (tj + prod.1.toBitVec).toNat)
          rwa [← hc]
        rw [ite_eq_right h, ite_eq_right hu]; rfl
    change prod.2.toBitVec + c1 + c2 = _
    rw [h1, h2]; rfl

/-- FrameCalc V2.9 WP proof for `rsa_cios_reduce_step`. -/
public theorem rsa_cios_reduce_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMul : Γ.Has "bssl_rsa_mul64_128" bsslRsaMul64128Spec) :
    ∀ a m Q X, rsaCiosReduceStepSpec a m Q X →
      Func.wpRoInd ro Γ Ψ rsa_cios_reduce_step_body a m Q X := by
  rintro ⟨tPtr, nPtr, n0, k, ⟨⟩⟩ m Q X ⟨tLimbs, nLimbs, R, hkPos, htL, hnL, hkLe, hm, hrN, hQ⟩
  unfold Func.wpRoInd rsa_cios_reduce_step_body
  have hmax64 : rsaMaxLimbs = 64 := rfl
  let tU := bvLimbsToU64 tLimbs
  let nU := bvLimbsToU64 nLimbs
  let n0U := UInt64.ofBitVec n0
  have htUL : tU.length = k.toNat + 2 := by simp [tU, bvLimbsToU64_length, htL]
  have hnUL : nU.length = k.toNat := by simp [nU, bvLimbsToU64_length, hnL]
  let t0 := tLimbs[0]'(by omega)
  let nLimb0 := nLimbs[0]'(by omega)
  let mv : BitVec 64 := t0 * n0
  let mU : UInt64 := UInt64.ofBitVec mv
  let prod0 := mul64Split mU (UInt64.ofBitVec nLimb0)
  let lo0 : BitVec 64 := prod0.1.toBitVec
  let hi0 : BitVec 64 := prod0.2.toBitVec
  let s0 : BitVec 64 := t0 + lo0
  let c0 : BitVec 64 := if s0.toNat < t0.toNat then 1#64 else 0#64
  let cStart : BitVec 64 := hi0 + c0
  let cStartU : UInt64 := UInt64.ofBitVec cStart
  have h0m : BitVec.signExtend 64 (0 : BitVec 32) * 8#64 = BitVec.ofNat 64 (8 * 0) := by decide
  have hldT0 : loadVal (roLoadMem ro.mem m) i64
      (tPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8#64) = some t0 := by
    rw [h0m]; exact load_u64_array64_ro 0 (by omega) hm
  sym => fsteps_nogrp; tactic =>
    rename_i hi0Ptr hi0Bs _ hhi0L _ m1 hm1 _ _ m1z hm1z
    have hm1zReg : (region hi0Ptr 8 ⋆ Eq m) m1z := by
      rw [bytes_eq_eq_At] at hm1z
      exact eq_At_to_region_sep (Int.toBytes_length 8 _) (by fperm hm1z)
    have hldN0_1 : loadVal (roLoadMem ro.mem m1z) i64
        (nPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8#64) = some nLimb0 := by
      rcases sep_iff.mp (by fperm hm1zReg : (Eq m ⋆ region hi0Ptr 8) m1z) with
        ⟨_, mH, hu, hd, rfl, _⟩
      have h1 : (array64 tPtr tLimbs ⋆ (R ⋆ Eq mH)) m1z := by
        have h2 : ((array64 tPtr tLimbs ⋆ R) ⋆ Eq mH) m1z := sep_iff.mpr ⟨m, mH, hu, hd, hm, rfl⟩
        fperm h2
      rw [h0m]
      exact load_u64_frame_ro 0 (by omega) h1 fun mr hmr => by
        rcases sep_iff.mp hmr with ⟨mR, _, huR, hdR, hR, rfl⟩
        obtain ⟨R', hmR⟩ := hrN mR hR
        exact ⟨R' ⋆ Eq mH, by
          have h3 : ((array64 nPtr nLimbs ⋆ R') ⋆ Eq mH) mr :=
            sep_iff.mpr ⟨mR, mH, huR, hdR, hmR, rfl⟩
          fperm h3⟩
    refine ⟨nLimb0, hldN0_1, ?_⟩
    refine rsa_wpRoInd_call_has (hint := .auto) hMul
      (fun r m2 => r.1 = lo0 ∧ (cell64 hi0Ptr hi0 ⋆ Eq m) m2)
      (by
        dsimp only [bsslRsaMul64128Spec, vals, Arg.val]
        exact ⟨Eq m, hm1zReg, fun m2 hm2 => ⟨rfl, hm2⟩⟩)
        fun ⟨lo0V, ⟨⟩⟩ m2 ⟨hlo0, hm2⟩ => by
          subst hlo0
          have hldHi0 : loadVal (roLoadMem ro.mem m2) i64 hi0Ptr = some hi0 := load_cell64_ro hm2
          have hm2Reg : (Eq m ⋆ region hi0Ptr 8) m2 := by
            have h := sep_mono (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h)) hm2
            fperm h
          rcases sep_iff.mp hm2Reg with ⟨_, mH, huH, hdH, rfl, hmH⟩
          let Rext : Mem 64 → Prop := R ⋆ Eq mH
          have hm2Arr : (array64 tPtr tLimbs ⋆ Rext) m2 := by
            have h1 : ((array64 tPtr tLimbs ⋆ R) ⋆ Eq mH) m2 :=
              sep_iff.mpr ⟨m, mH, huH, hdH, hm, rfl⟩
            dsimp only [Rext]; fperm h1
          have hrN_ext : FrameLimbs64Readable Rext nPtr nLimbs := by
            intro mr hmr; rcases sep_iff.mp hmr with ⟨mR, _, huR, hdR, hR, rfl⟩
            obtain ⟨R', hmR⟩ := hrN mR hR
            exact ⟨R' ⋆ Eq mH, by
              have h1 : ((array64 nPtr nLimbs ⋆ R') ⋆ Eq mH) mr :=
                sep_iff.mpr ⟨mR, mH, huR, hdR, hmR, rfl⟩
              fperm h1⟩
          have hldT0_2 : loadVal (roLoadMem ro.mem m2) i64
              (tPtr + BitVec.signExtend 64 (0 : BitVec 32) * 8#64) = some t0 := by
            rw [h0m]; exact load_u64_array64_ro 0 (by omega) hm2Arr
          have hs0N : (t0.toNat + lo0.toNat) % 2 ^ 64 = s0.toNat := BitVec.toNat_add _ _
          have hcStU : (prod0.2 + (if UInt64.ofBitVec t0 + prod0.1 < UInt64.ofBitVec t0 then
              (1 : UInt64) else 0)) = cStartU := by
            apply UInt64.toBitVec_inj.mp
            dsimp only [cStartU, cStart, c0, hi0, s0, lo0]
            by_cases h : (t0 + prod0.1.toBitVec).toNat < t0.toNat
            · have hu : UInt64.ofBitVec t0 + prod0.1 < UInt64.ofBitVec t0 := h
              rw [ite_eq_left h, ite_eq_left hu]; rfl
            · have hu : ¬ (UInt64.ofBitVec t0 + prod0.1 < UInt64.ofBitVec t0) := h
              rw [ite_eq_right h, ite_eq_right hu]; rfl
          refine ⟨t0, hldT0_2, ?_⟩
          clear hm2 hm2Reg hm1z hm1 hm hm1zReg hldT0 hldN0_1 hldT0_2
          sym => fsteps_nogrp; all_goals tactic =>
            refine ⟨hi0, hldHi0, ?_⟩
            sym => fsteps_nogrp; tactic =>
              let Inv : Tup Val [i64, i64] → Mem 64 → Prop := fun (c, j, ()) ml =>
                1 ≤ j.toNat ∧ j.toNat ≤ k.toNat ∧
                let r := ciosRedLoop ((tU.drop 1).take (j.toNat - 1))
                  ((nU.drop 1).take (j.toNat - 1)) mU cStartU
                c = r.2.toBitVec ∧
                (array64 tPtr (u64LimbsToBv r.1 ++ tLimbs.drop (j.toNat - 1)) ⋆ Rext) ml
              refine rsa_wpRoInd_loop_inv Inv (fun (_, j, ()) _ => k.toNat - j.toNat)
                (fun J hJ => by
                  have hcInit : hi0 + (if s0.toNat < t0.toNat then 1#64 else 0#64) =
                      cStartU.toBitVec := rfl
                  first
                  | (have h1 : s0.toNat < t0.toNat := by rw [← hs0N]; assumption
                     exact hJ (hi0 + 1#64, 1#64, ()) m2
                       ⟨by decide, hkPos, by
                         simp only [ciosRedLoop, show (1#64 : BitVec 64).toNat - 1 = 0 from rfl,
                           List.take_zero]
                         rw [← hcInit, ite_eq_left h1],
                        by simpa [ciosRedLoop, u64LimbsToBv] using hm2Arr⟩)
                  | (have h0 : ¬ (s0.toNat < t0.toNat) := by rw [← hs0N]; assumption
                     exact hJ (hi0 + 0#64, 1#64, ()) m2
                       ⟨by decide, hkPos, by
                         simp only [ciosRedLoop, show (1#64 : BitVec 64).toNat - 1 = 0 from rfl,
                           List.take_zero]
                         rw [← hcInit, ite_eq_right h0],
                        by simpa [ciosRedLoop, u64LimbsToBv] using hm2Arr⟩))
                (fun J (c, j, ()) ml ⟨hjge, hjle, hc, hml⟩ ih => ?_)
              clear hm2Arr
              by_cases hlt : j.toNat < k.toNat
              · have hjT : j.toNat < tLimbs.length := by omega
                have hjN : j.toNat < nLimbs.length := by omega
                let r := ciosRedLoop ((tU.drop 1).take (j.toNat - 1))
                  ((nU.drop 1).take (j.toNat - 1)) mU cStartU
                have hrLen : r.1.length = j.toNat - 1 := by
                  have htl : ((tU.drop 1).take (j.toNat - 1)).length =
                      ((nU.drop 1).take (j.toNat - 1)).length := by
                    rw [List.length_take_of_le (by rw [List.length_drop]; omega),
                      List.length_take_of_le (by rw [List.length_drop]; omega)]
                  rw [ciosRedLoop_length _ _ _ _ htl,
                    List.length_take_of_le (by rw [List.length_drop]; omega)]
                let cur := u64LimbsToBv r.1 ++ tLimbs.drop (j.toNat - 1)
                have hcurLen : cur.length = k.toNat + 2 := by
                  simp only [cur, List.length_append, u64LimbsToBv_length, hrLen,
                    List.length_drop]; omega
                have hmul : j * 8#64 = BitVec.ofNat 64 (8 * j.toNat) :=
                  bv64_mul8_eq_ofNat j (by omega)
                have hjm1 : (j - (1 : BitVec 64)).toNat = j.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ j.toNat; omega)]
                  rfl
                have hmulM1 : (j - (1 : BitVec 64)) * 8#64 =
                    BitVec.ofNat 64 (8 * (j.toNat - 1)) := by
                  rw [bv64_mul8_eq_ofNat _ (by rw [hjm1]; omega), hjm1]
                let tj := tLimbs[j.toNat]'hjT
                let nj := nLimbs[j.toNat]'hjN
                have hgetCurJ : cur[j.toNat]'(by omega) = tj := by
                  have hle : (u64LimbsToBv r.1).length ≤ j.toNat := by
                    rw [u64LimbsToBv_length, hrLen]; omega
                  simp only [cur, List.getElem_append_right hle, u64LimbsToBv_length, hrLen,
                    List.getElem_drop, tj]
                  congr 1; omega
                let prod := mul64Split mU (UInt64.ofBitVec nj)
                let lo : BitVec 64 := prod.1.toBitVec
                let hi : BitVec 64 := prod.2.toBitVec
                let s1 : BitVec 64 := tj + lo
                let c1 : BitVec 64 := if s1.toNat < tj.toNat then 1#64 else 0#64
                let s2 : BitVec 64 := s1 + c
                let c2 : BitVec 64 := if s2.toNat < s1.toNat then 1#64 else 0#64
                obtain ⟨hcurSet, hcNext⟩ := ciosRedLoop_step_eq tU nU tLimbs mU cStartU tj nj c
                  j.toNat hjge hjT (by omega) (by omega)
                  (by simp [tU, bvLimbsToU64, tj]) (by simp [nU, bvLimbsToU64, nj]) hc hrLen
                have hj1 : (j + BitVec.signExtend 64 (1 : BitVec 32)).toNat = j.toNat + 1 := by
                  have hs1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
                  rw [hs1, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hdec : k.toNat - (j + BitVec.signExtend 64 (1 : BitVec 32)).toNat <
                    k.toNat - j.toNat := by rw [hj1]; omega
                dsimp only [Blocks.get]
                sym => fsteps_nogrp; tactic =>
                  rename_i hiPtr hiBs _ hhiL _ ma hma _ _ maz hmaz
                  have hmazReg : (region hiPtr 8 ⋆ Eq ml) maz := by
                    rw [bytes_eq_eq_At] at hmaz
                    exact eq_At_to_region_sep (Int.toBytes_length 8 _) (by fperm hmaz)
                  have hldNj : loadVal (roLoadMem ro.mem maz) i64 (nPtr + j * 8#64) = some nj := by
                    rcases sep_iff.mp (by fperm hmazReg : (Eq ml ⋆ region hiPtr 8) maz) with
                      ⟨_, mHi, hu, hd, rfl, _⟩
                    have h1 : (array64 tPtr cur ⋆ (Rext ⋆ Eq mHi)) maz := by
                      have h2 : ((array64 tPtr cur ⋆ Rext) ⋆ Eq mHi) maz :=
                        sep_iff.mpr ⟨ml, mHi, hu, hd, hml, rfl⟩
                      fperm h2
                    rw [hmul]
                    exact load_u64_frame_ro j.toNat hjN h1 fun mr hmr => by
                      rcases sep_iff.mp hmr with ⟨mR, _, huR, hdR, hR, rfl⟩
                      obtain ⟨R', hmR⟩ := hrN_ext mR hR
                      exact ⟨R' ⋆ Eq mHi, by
                        have h3 : ((array64 nPtr nLimbs ⋆ R') ⋆ Eq mHi) mr :=
                          sep_iff.mpr ⟨mR, mHi, huR, hdR, hmR, rfl⟩
                        fperm h3⟩
                  refine ⟨nj, hldNj, ?_⟩
                  refine rsa_wpRoInd_call_has (hint := .auto) hMul
                    (fun r mb => r.1 = lo ∧ (cell64 hiPtr hi ⋆ Eq ml) mb)
                    (by
                      dsimp only [bsslRsaMul64128Spec, vals, Arg.val]
                      exact ⟨Eq ml, hmazReg, fun mb hmb => ⟨rfl, hmb⟩⟩)
                    fun ⟨loV, ⟨⟩⟩ mb ⟨hlo, hmb⟩ => by
                      subst hlo
                      have hmbReg : (Eq ml ⋆ region hiPtr 8) mb := by
                        have h := sep_mono
                          (fun _ h => cell_to_region (b := 8) ((cell64_eq_cell _ _) ▸ h)) hmb
                        fperm h
                      rcases sep_iff.mp hmbReg with ⟨_, mHi, huHi, hdHi, rfl, hmHi⟩
                      have hmbArr : (array64 tPtr cur ⋆ (Rext ⋆ Eq mHi)) mb := by
                        have h1 : ((array64 tPtr cur ⋆ Rext) ⋆ Eq mHi) mb :=
                          sep_iff.mpr ⟨ml, mHi, huHi, hdHi, hml, rfl⟩
                        fperm h1
                      have hldTj : loadVal (roLoadMem ro.mem mb) i64 (tPtr + j * 8#64) =
                          some tj := by
                        rw [hmul]
                        have h := load_u64_array64_ro (ro := ro) j.toNat
                          (by omega : j.toNat < cur.length) hmbArr
                        rwa [hgetCurJ] at h
                      obtain ⟨hokMb, hmbSt⟩ := store_u64_array64 (j.toNat - 1)
                        (by omega : j.toNat - 1 < cur.length) s2 hmbArr
                      have hokMb' : storeOk mb i64 (tPtr + (j - (1 : BitVec 64)) * 8#64) := by
                        rwa [hmulM1]
                      have hstEq : storeMem mb i64
                          (tPtr + BitVec.ofNat 64 (8 * (j.toNat - 1))) s2 =
                          storeMem mb i64 (tPtr + (j - (1 : BitVec 64)) * 8#64) s2 := by
                        rw [← hmulM1]
                      rw [hstEq] at hmbSt
                      have hmbCell : (array64 tPtr cur ⋆ (Rext ⋆ cell64 hiPtr hi)) mb := by
                        rcases sep_iff.mp (by fperm hmb : (Eq ml ⋆ cell64 hiPtr hi) mb) with
                          ⟨_, mC, huC, hdC, rfl, hC⟩
                        have h1 : ((array64 tPtr cur ⋆ Rext) ⋆ cell64 hiPtr hi) mb :=
                          sep_iff.mpr ⟨ml, mC, huC, hdC, hml, hC⟩
                        fperm h1
                      obtain ⟨_, hmbStC⟩ := store_u64_array64 (j.toNat - 1)
                        (by omega : j.toNat - 1 < cur.length) s2 hmbCell
                      rw [hstEq] at hmbStC
                      have hldHi3 : loadVal (roLoadMem ro.mem
                          (storeMem mb i64 (tPtr + (j - (1 : BitVec 64)) * 8#64) s2))
                          i64 hiPtr = some hi := load_cell64_ro (by fperm hmbStC)
                      have hmbRec : ∃ mc, (Eq mc ⋆ region hiPtr 8)
                          (storeMem mb i64 (tPtr + (j - (1 : BitVec 64)) * 8#64) s2) ∧
                          (array64 tPtr (cur.set (j.toNat - 1) s2) ⋆ Rext) mc := by
                        have h1 : ((array64 tPtr (cur.set (j.toNat - 1) s2) ⋆ Rext) ⋆ Eq mHi)
                            (storeMem mb i64 (tPtr + (j - (1 : BitVec 64)) * 8#64) s2) :=
                          by fperm hmbSt
                        rcases sep_iff.mp h1 with ⟨mc, _, hu3, hd3, hmc, rfl⟩
                        exact ⟨mc, sep_iff.mpr ⟨mc, mHi, hu3, hd3, rfl, hmHi⟩, hmc⟩
                      obtain ⟨mc, hmcRec, hmcArr⟩ := hmbRec
                      have hs1N : (tj.toNat + lo.toNat) % 2 ^ 64 = s1.toNat := BitVec.toNat_add _ _
                      have hs2N : (s1.toNat + c.toNat) % 2 ^ 64 = s2.toNat := BitVec.toNat_add _ _
                      have hmcBox : True → (Eq mc ⋆ region hiPtr 8)
                          (storeMem mb i64 (tPtr + (j - (1 : BitVec 64)) * 8#64) s2) :=
                        fun _ => hmcRec
                      clear hma hmaz hmazReg hmb hmbReg hmbArr hmbCell hmbSt hmbStC hml hmcRec
                      refine ⟨tj, hldTj, ?_⟩
                      by_cases h1 : s1.toNat < tj.toNat <;> by_cases h2 : s2.toNat < s1.toNat <;> (
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨hokMb', ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨hi, hldHi3, ?_⟩
                            sym => fsteps_nogrp; tactic =>
                              refine ⟨mc, hmcBox trivial, ?_⟩
                              sym =>
                                fsteps_nogrp
                                tactic => exact hdec
                                tactic => exact ⟨by rw [hj1]; omega, by rw [hj1]; omega,
                                  by rw [hj1, Nat.add_sub_cancel, ← hcNext]
                                     change hi + _ + _ = prod.2.toBitVec + c1 + c2
                                     simp only [c1, c2, h1, h2, ↓reduceIte]; rfl,
                                  by rw [hj1, Nat.add_sub_cancel, ← hcurSet]; exact hmcArr⟩)
              · -- Tail: j = k
                have hjEq : j.toNat = k.toNat := by omega
                rw [hjEq] at hc hml
                have hnDropL : (nU.drop 1).length = k.toNat - 1 := by rw [List.length_drop, hnUL]
                rw [← hnDropL, List.take_length, hnDropL] at hc hml
                let r := ciosRedLoop ((tU.drop 1).take (k.toNat - 1)) (nU.drop 1) mU cStartU
                have hrLen : r.1.length = k.toNat - 1 := by
                  rw [ciosRedLoop_length _ _ _ _
                    (by rw [List.length_take_of_le (by rw [List.length_drop]; omega), hnDropL]),
                    List.length_take_of_le (by rw [List.length_drop]; omega)]
                rw [list_drop_three tLimbs k.toNat hkPos htL] at hml
                let tkm1 := tLimbs[k.toNat - 1]'(by omega)
                let tk := tLimbs[k.toNat]'(by omega)
                let tk1 := tLimbs[k.toNat + 1]'(by omega)
                let curEnd := u64LimbsToBv r.1 ++ [tkm1, tk, tk1]
                have hprefK : (u64LimbsToBv r.1).length = k.toNat - 1 := by
                  rw [u64LimbsToBv_length, hrLen]
                have hcurEndL : curEnd.length = k.toNat + 2 := by
                  simp only [curEnd, List.length_append, hprefK, List.length_cons,
                    List.length_nil]; omega
                have hkm1 : (k - (1 : BitVec 64)).toNat = k.toNat - 1 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ k.toNat; omega)]
                  rfl
                have hk1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hmulKm1 : (k - (1 : BitVec 64)) * 8#64 =
                    BitVec.ofNat 64 (8 * (k.toNat - 1)) := by
                  rw [bv64_mul8_eq_ofNat _ (by rw [hkm1]; omega), hkm1]
                have hmulK : k * 8#64 = BitVec.ofNat 64 (8 * k.toNat) :=
                  bv64_mul8_eq_ofNat k (by omega)
                have hmulK1 : (k + (1 : BitVec 64)) * 8#64 =
                    BitVec.ofNat 64 (8 * (k.toNat + 1)) := by
                  rw [bv64_mul8_eq_ofNat _ (by rw [hk1]; omega), hk1]
                have hldK : loadVal (roLoadMem ro.mem ml) i64 (tPtr + k * 8#64) = some tk := by
                  rw [hmulK]
                  have h := load_u64_array64_ro (ro := ro) k.toNat
                    (by omega : k.toNat < curEnd.length) hml
                  have hg : curEnd[k.toNat]'(by omega) = tk := by
                    have hle : (u64LimbsToBv r.1).length ≤ k.toNat := by rw [hprefK]; omega
                    dsimp only [curEnd]; rw [List.getElem_append_right hle]
                    simp only [hprefK, show k.toNat - (k.toNat - 1) = 1 by omega]; rfl
                  rwa [hg] at h
                let sk := tk + c
                let ck : BitVec 64 := if sk.toNat < tk.toNat then 1#64 else 0#64
                obtain ⟨hok1, hst1⟩ := store_u64_array64 (k.toNat - 1)
                  (by omega : k.toNat - 1 < curEnd.length) sk hml
                have hset1 : curEnd.set (k.toNat - 1) sk = u64LimbsToBv r.1 ++ [sk, tk, tk1] := by
                  dsimp only [curEnd]
                  rw [List.set_append_right _ _ (by rw [hprefK]; exact Nat.le_refl _), hprefK,
                    Nat.sub_self, List.set_cons_zero]
                rw [hset1] at hst1
                let curM1 := u64LimbsToBv r.1 ++ [sk, tk, tk1]
                have hcurM1L : curM1.length = k.toNat + 2 := by
                  simp only [curM1, List.length_append, hprefK, List.length_cons,
                    List.length_nil]; omega
                obtain ⟨hok2, hst2⟩ := store_u64_array64 k.toNat
                  (by omega : k.toNat < curM1.length) (tk1 + ck) hst1
                have hset2 : curM1.set k.toNat (tk1 + ck) =
                    u64LimbsToBv r.1 ++ [sk, tk1 + ck, tk1] := by
                  dsimp only [curM1]
                  rw [List.set_append_right _ _ (by rw [hprefK]; omega), hprefK,
                    show k.toNat - (k.toNat - 1) = 1 by omega, List.set_cons_succ,
                    List.set_cons_zero]
                rw [hset2] at hst2
                let curM2 := u64LimbsToBv r.1 ++ [sk, tk1 + ck, tk1]
                have hcurM2L : curM2.length = k.toNat + 2 := by
                  simp only [curM2, List.length_append, hprefK, List.length_cons,
                    List.length_nil]; omega
                obtain ⟨hok3, hst3⟩ := store_u64_array64 (k.toNat + 1)
                  (by omega : k.toNat + 1 < curM2.length) 0#64 hst2
                have hset3 : curM2.set (k.toNat + 1) 0#64 =
                    u64LimbsToBv r.1 ++ [sk, tk1 + ck, 0#64] := by
                  dsimp only [curM2]
                  rw [List.set_append_right _ _ (by rw [hprefK]; omega), hprefK,
                    show k.toNat + 1 - (k.toNat - 1) = 2 by omega,
                    List.set_cons_succ, List.set_cons_succ, List.set_cons_zero]
                rw [hset3] at hst3
                have hfinEq : u64LimbsToBv (ciosReduceStep tU nU n0U) =
                    u64LimbsToBv r.1 ++ [sk, tk1 + ck, 0#64] :=
                  ciosReduceStep_tail_eq tU nU n0U cStartU t0 nLimb0 tk tk1 c k.toNat
                    hnUL (by simp [tU, bvLimbsToU64, List.getD, htL, t0])
                    (by simp [nU, bvLimbsToU64, List.getD, hnL, hkPos, nLimb0])
                    (by simp [tU, bvLimbsToU64, List.getD, htL, tk])
                    (by simp [tU, bvLimbsToU64, List.getD, htL, tk1]) hcStU hc
                let mS1 := storeMem ml i64 (tPtr + (k - (1 : BitVec 64)) * 8#64) sk
                let mS2 := storeMem mS1 i64 (tPtr + k * 8#64) (tk1 + ck)
                let mS3 := storeMem mS2 i64 (tPtr + (k + (1 : BitVec 64)) * 8#64) 0#64
                have hok1' : storeOk ml i64 (tPtr + (k - (1 : BitVec 64)) * 8#64) := by
                  rwa [hmulKm1]
                have hok2' : storeOk mS1 i64 (tPtr + k * 8#64) := by
                  dsimp only [mS1]; rw [hmulKm1, hmulK]; exact hok2
                have hok3' : storeOk mS2 i64 (tPtr + (k + (1 : BitVec 64)) * 8#64) := by
                  dsimp only [mS2, mS1]; rw [hmulKm1, hmulK, hmulK1]; exact hok3
                have hldK1 : loadVal (roLoadMem ro.mem mS1) i64
                    (tPtr + (k + (1 : BitVec 64)) * 8#64) = some tk1 := by
                  dsimp only [mS1]; rw [hmulKm1, hmulK1]
                  have h := load_u64_array64_ro (ro := ro) (k.toNat + 1)
                    (by omega : k.toNat + 1 < curM1.length) hst1
                  have hg : curM1[k.toNat + 1]'(by omega) = tk1 := by
                    have hle : (u64LimbsToBv r.1).length ≤ k.toNat + 1 := by rw [hprefK]; omega
                    dsimp only [curM1]; rw [List.getElem_append_right hle]
                    simp only [hprefK, show k.toNat + 1 - (k.toNat - 1) = 2 by omega]; rfl
                  rwa [hg] at h
                have hmFin : ∃ mOut, (Eq mOut ⋆ region hi0Ptr 8) mS3 ∧
                    (array64 tPtr (u64LimbsToBv (ciosReduceStep tU nU n0U)) ⋆ R) mOut := by
                  rw [← hfinEq] at hst3
                  have hst3' : (array64 tPtr (u64LimbsToBv (ciosReduceStep tU nU n0U)) ⋆ Rext)
                      mS3 := by
                    dsimp only [mS3, mS2, mS1]; rw [hmulKm1, hmulK, hmulK1]; exact hst3
                  have h1 : ((array64 tPtr (u64LimbsToBv (ciosReduceStep tU nU n0U)) ⋆ R) ⋆
                      Eq mH) mS3 := by dsimp only [Rext] at hst3'; fperm hst3'
                  rcases sep_iff.mp h1 with ⟨mOut, _, huO, hdO, hmO, rfl⟩
                  exact ⟨mOut, sep_iff.mpr ⟨mOut, mH, huO, hdO, rfl, hmH⟩, hmO⟩
                obtain ⟨mOut, hmOutRec, hmOutArr⟩ := hmFin
                have hmOutQ : Q () mOut := hQ mOut hmOutArr
                have hskN : (tk.toNat + c.toNat) % 2 ^ 64 = sk.toNat := BitVec.toNat_add _ _
                clear hml hst1 hst2 hst3 hfinEq hmOutArr
                dsimp only [Blocks.get]
                by_cases hck : sk.toNat < tk.toNat
                · have hck1 : ck = 1#64 := by simp [ck, hck]
                  have hok3_1 : storeOk (storeMem (storeMem ml i64
                      (tPtr + (k - (1 : BitVec 64)) * 8#64) sk) i64 (tPtr + k * 8#64) (tk1 + 1#64))
                      i64 (tPtr + (k + (1 : BitVec 64)) * 8#64) := by
                    dsimp only [mS2, mS1] at hok3'; rwa [hck1] at hok3'
                  have hmRec1 : (Eq mOut ⋆ region hi0Ptr 8)
                      (storeMem (storeMem (storeMem ml i64 (tPtr + (k - (1 : BitVec 64)) * 8#64) sk)
                        i64 (tPtr + k * 8#64) (tk1 + 1#64)) i64
                        (tPtr + (k + (1 : BitVec 64)) * 8#64) 0#64) := by
                    dsimp only [mS3, mS2, mS1] at hmOutRec; rwa [hck1] at hmOutRec
                  sym => fsteps_nogrp; tactic =>
                    refine ⟨tk, hldK, ?_⟩
                    sym => fsteps_nogrp; tactic =>
                      refine ⟨hok1', ?_⟩
                      sym => fsteps_nogrp; tactic =>
                        refine ⟨tk1, hldK1, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨hok2', ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨hok3_1, ?_⟩
                            sym => fsteps_nogrp; tactic =>
                              refine ⟨mOut, hmRec1, ?_⟩
                              sym => fsteps_nogrp; tactic => exact hmOutQ
                · have hck0 : ck = 0#64 := by simp [ck, hck]
                  have hok3_0 : storeOk (storeMem (storeMem ml i64
                      (tPtr + (k - (1 : BitVec 64)) * 8#64) sk) i64 (tPtr + k * 8#64) (tk1 + 0#64))
                      i64 (tPtr + (k + (1 : BitVec 64)) * 8#64) := by
                    dsimp only [mS2, mS1] at hok3'; rwa [hck0] at hok3'
                  have hmRec0 : (Eq mOut ⋆ region hi0Ptr 8)
                      (storeMem (storeMem (storeMem ml i64 (tPtr + (k - (1 : BitVec 64)) * 8#64) sk)
                        i64 (tPtr + k * 8#64) (tk1 + 0#64)) i64
                        (tPtr + (k + (1 : BitVec 64)) * 8#64) 0#64) := by
                    dsimp only [mS3, mS2, mS1] at hmOutRec; rwa [hck0] at hmOutRec
                  sym => fsteps_nogrp; tactic =>
                    refine ⟨tk, hldK, ?_⟩
                    sym => fsteps_nogrp; tactic =>
                      refine ⟨hok1', ?_⟩
                      sym => fsteps_nogrp; tactic =>
                        refine ⟨tk1, hldK1, ?_⟩
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨hok2', ?_⟩
                          sym => fsteps_nogrp; tactic =>
                            refine ⟨hok3_0, ?_⟩
                            sym => fsteps_nogrp; tactic =>
                              refine ⟨mOut, hmRec0, ?_⟩
                              sym => fsteps_nogrp; tactic => exact hmOutQ

#assert_std3 rsa_cios_reduce_step_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
