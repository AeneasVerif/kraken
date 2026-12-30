/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiKrawczykWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 WP Proofs: Ray–NURBS AABB Exclusion & Krawczyk Certifier (Export 7)
  (`BRep/Proofs/NurbsSsiKrawczykWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`100% #assert_std3`) total-correctness WP proofs for the 7 Krawczyk ray-patch functions:
1. `nurbsSsi_bern_bound_wp` (fn 30)
2. `nurbsSsi_patch_val_iv_wp` (fn 31)
3. `nurbsSsi_ray_f_iv_wp` (fn 32)
4. `nurbsSsi_krawczyk_m_entry_wp` (fn 33)
5. `nurbsSsi_krawczyk_yf_entry_wp` (fn 34)
6. `nurbsSsi_ray_misses_aabb_wp` (fn 35)
7. `nurbsSsi_ray_patch_krawczyk_cert_wp` (fn 37 **[EXPORT 7]**)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 0. Private FrameCalc Control & Load/Store Helpers -/
private theorem nk_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (P : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ xs m, P xs m → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs m, P xs m → wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_join_group P hbody hentry
private theorem nk_loop {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Nat → Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ (J : Cont ts), (∀ n xs m, Inv n xs m → J xs m) → wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) n xs m,
      (∀ n' ys m', n' < n → Inv n' ys m' → J ys m') → Inv n xs m →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here xs) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_loop_group Inv hbody hentry
private theorem nk_wp_load64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {m : Mem 64} {a : BitVec 64} {aArg : Arg Val i64} {v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (heq : aArg.val = a) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 aArg k) m := by
  refine ⟨v, ?_, hk⟩; rwa [heq]
private theorem nk_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a w0 : BitVec 64} {v : Arg Val i64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (h : (cell64 a w0 ⋆ R) m)
    (hk : ∀ m', NsHoldPost ((cell64 a v.val ⋆ R) m') → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := by
  obtain ⟨st, hm'⟩ := store_cell64 v.val h; exact ⟨st, hk _ ⟨hm'⟩⟩

/-! ## 30. `brep_nurbs_bern_bound` -/
private theorem nk_bern_step {a b r : Nat} (ha : a ≤ 16384) (hb : b ≤ 16384) (hr : r ≤ 16383) :
    (BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 r) >>> (14 : Nat) =
      BitVec.ofNat 64 ((a * b + r) / 16384) := by
  have hm := Nat.mul_le_mul ha hb
  rw [nk_mul_ofNat, nk_add_ofNat, nk_shr_ofNat (by omega) (by decide)]

/-- 30. `brep_nurbs_bern_bound`: exact Bernstein basis interval endpoint scaled by `16384`. -/
public theorem nurbsSsi_bern_bound_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiBernBoundSpec xs m Q X →
      Func.wp Γ brep_nurbs_bern_bound.body xs m Q X := by
  dsimp only [brep_nurbs_bern_bound, nurbsSsiBernBoundSpec]
  rintro ⟨dBv, idxBv, loBv, hiBv, imBv, ⟨⟩⟩ m Q X
    ⟨d, idx, loS, hiS, isMax, hd3, hidx, hlo0, hloHi, hhiB, rfl, rfl, rfl, rfl, rfl, hQ⟩
  unfold nurbsSsiBernScale at hhiB
  have hloEq := nk_ofInt_toNat hlo0; have hhiEq := nk_ofInt_toNat (by omega : 0 ≤ hiS)
  have hsEq (x : Int) (h0 : 0 ≤ x) (hb : x ≤ 16384) :
      (16384 : BitVec 64) - BitVec.ofNat 64 x.toNat = BitVec.ofNat 64 (16384 - x).toNat := by
    rw [show 16384 - x = ((16384 - x.toNat : Nat) : Int) by omega, Int.toNat_natCast]
    exact nk_sub_ofNat (a := 16384) (b := x.toNat) (by omega) (by decide)
  rw [hloEq, hhiEq]; dsimp only [Func.wp, brep_nurbs_bern_bound_body]
  by_cases hd0 : d = 0
  · subst hd0; sym => fsteps_nogrp; all_goals ftactic => exact hQ
  sym => fsteps_nogrp; ftactic =>
  let u : Nat := (if !isMax then loS else hiS).toNat
  let s : Nat := (if !isMax then 16384 - hiS else 16384 - loS).toNat
  let rnd : Nat := if !isMax then 0 else 16383
  have hu : u ≤ 16384 := by dsimp [u]; cases isMax <;> simp <;> omega
  have hs : s ≤ 16384 := by dsimp [s]; cases isMax <;> simp <;> omega
  have hr : rnd ≤ 16383 := by dsimp [rnd]; cases isMax <;> simp
  apply nk_join (ts := [i64]) (fun (uBv, ()) ml => m = ml ∧ uBv = BitVec.ofNat 64 u)
  · intro _ _; cases isMax <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)
  rintro _ ⟨uBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (sBv, ()) ml => m = ml ∧ sBv = BitVec.ofNat 64 s)
  · intro _ _; cases isMax <;> (sym => fsteps_nogrp; ftactic =>
      exact ⟨rfl, by dsimp only [s]; apply hsEq <;> omega⟩)
  rintro _ ⟨sBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (rBv, ()) ml => m = ml ∧ rBv = BitVec.ofNat 64 rnd)
  · intro _ _; cases isMax <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)
  rintro _ ⟨rBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  have hQ' : ∀ (n : Nat), nurbsSsiBernBound d idx loS hiS isMax = (n : Int) →
      Q (BitVec.ofNat 64 n, ()) m := fun n hn => by rwa [hn, ns_bv64_ofInt_ofNat] at hQ
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
  · sym => fsteps_nogrp; ftactic =>
    apply nk_join (ts := [i64]) (fun (resBv, ()) ml =>
      m = ml ∧ resBv = BitVec.ofNat 64 (if idx = 0 then s else u))
    · intro _ _; rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl <;>
        (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)
    rintro _ ⟨resBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
    exact hQ' _ (by unfold nurbsSsiBernBound nurbsSsiBernScale; simp only [show (1 : Nat) ≠ 0 by
      decide, ↓reduceIte]; dsimp only [u, s]; by_cases hi0 : idx = 0 <;> simp [hi0])
  · rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl <;>
      (sym => fsteps_nogrp; ftactic =>
        (try rw [nk_bern_step hs hs hr]); (try rw [nk_bern_step hu hs hr])
        (try rw [nk_bern_step hu hu hr])
        (try rw [show (2 : BitVec 64) = BitVec.ofNat 64 2 from rfl, nk_mul_ofNat])
        exact hQ' _ (by
          unfold nurbsSsiBernBound nurbsSsiBernScale; dsimp only [u, s, rnd]
          simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide,
            show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          rw [nk_int_div16384] <;> exact nk_int_mul_ofNat 2 _))
  · rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3) with rfl | rfl | rfl | rfl <;>
      (sym => fsteps_nogrp; ftactic =>
        have hs2 := nk_mul_div16384_le hs hs hr; have hu2 := nk_mul_div16384_le hu hu hr
        (try rw [nk_bern_step hs hs hr]); (try rw [nk_bern_step hu hu hr])
        (try rw [nk_bern_step hs2 hs hr]); (try rw [nk_bern_step hu hs2 hr])
        (try rw [nk_bern_step hu2 hs hr]); (try rw [nk_bern_step hu2 hu hr])
        (try rw [show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, nk_mul_ofNat])
        exact hQ' _ (by
          unfold nurbsSsiBernBound nurbsSsiBernScale; dsimp only [u, s, rnd]
          simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
            show (3 : Nat) ≠ 2 by decide, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
          rw [nk_int_div16384] <;> exact nk_int_mul_ofNat 3 _))


/-! ## 31. `brep_nurbs_patch_val_iv` -/
private theorem nk_idx0_eq {iBv jBv : BitVec 64} (hi : iBv.toNat ≤ 3) (hj : jBv.toNat ≤ 3) :
    (iBv <<< (2 : Nat)) + jBv = BitVec.ofNat 64 (iBv.toNat * 4 + jBv.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ns_bv64_ofNat_toNat (by omega)]
private theorem nk_bern_prod_shr14 {a b : Int} {r : Nat}
    (ha0 : 0 ≤ a) (haB : a ≤ 49152) (hb0 : 0 ≤ b) (hbB : b ≤ 49152) (hr : r ≤ 16383) :
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b + BitVec.ofNat 64 r) >>> (14 : Nat) =
      BitVec.ofInt 64 (((a.toNat * b.toNat + r) / 16384 : Nat) : Int) := by
  have hm := Nat.mul_le_mul (show a.toNat ≤ 49152 by omega) (show b.toNat ≤ 49152 by omega)
  rw [nk_ofInt_toNat ha0, nk_ofInt_toNat hb0, nk_mul_ofNat, nk_add_ofNat,
      nk_shr_ofNat (by omega) (by decide), ns_bv64_ofInt_ofNat]
private theorem nk_bern_prod_shr14_0 {a b : Int}
    (ha0 : 0 ≤ a) (haB : a ≤ 49152) (hb0 : 0 ≤ b) (hbB : b ≤ 49152) :
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b) >>> (14 : Nat) =
      BitVec.ofInt 64 (((a.toNat * b.toNat) / 16384 : Nat) : Int) := by
  have hm := Nat.mul_le_mul (show a.toNat ≤ 49152 by omega) (show b.toNat ≤ 49152 by omega)
  rw [nk_ofInt_toNat ha0, nk_ofInt_toNat hb0, nk_mul_ofNat,
      nk_shr_ofNat (by omega) (by decide), ns_bv64_ofInt_ofNat]
private theorem nk_patchValIv_coeff_i64 {pm : NurbsSsiPatchModel} {i j mode comp : Nat}
    (hp : NurbsSsiPatchValid pm 256 16) (hm : mode ≤ 2) (hc : comp < 4)
    (hi : i ≤ if mode = 1 then pm.degU - 1 else pm.degU)
    (hj : j ≤ if mode = 2 then pm.degV - 1 else pm.degV) :
    let mult : Int := if mode = 1 then (pm.degU : Int) else if mode = 2 then (pm.degV : Int) else 1
    let idx0 := i * 4 + j; let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl idx0) comp
    NurbsSsiInI64 (if mode = 0 then v0 else mult * (nurbsSsiCtrlComp
      (nurbsSsiCtrlAt pm.ctrl (if mode = 1 then idx0 + 4 else idx0 + 1)) comp - v0)) :=
  ns_inI64_of_sym (nk_patchValIv_coeff_sym hp hm hc hi hj) (by split <;> omega)

/-- 31. `brep_nurbs_patch_val_iv`: exact patch `H/W/∂H/∂W` interval endpoint scaled by `16384`. -/
public theorem nurbsSsi_patch_val_iv_wp (Γ : Env)
    (hBern : Γ.Has "brep_nurbs_bern_bound" nurbsSsiBernBoundSpec) :
    ∀ xs m Q X, nurbsSsiPatchValIvSpec xs m Q X →
      Func.wp Γ brep_nurbs_patch_val_iv.body xs m Q X := by
  dsimp only [brep_nurbs_patch_val_iv, nurbsSsiPatchValIvSpec]
  rintro ⟨pPtr, ivU, ivV, ckBv, imBv, ⟨⟩⟩ m Q X
    ⟨pm, uLoS, uHiS, vLoS, vHiS, mode, comp, isMax, hpV, hu0, huLe, huB, hv0, hvLe, hvB,
      hm2, hc4, rfl, rfl, rfl, rfl, hRo, hQ⟩
  have ⟨_, hdu1, hdu3, hdv1, hdv3, _⟩ := hpV; rcases hRo with ⟨_, _, _, hLDu, hLDv, hCtrlRo⟩
  have huLN : uLoS.toNat < 65536 := by unfold nurbsSsiBernScale at huB; omega
  have huHN : uHiS.toNat < 65536 := by unfold nurbsSsiBernScale at huB; omega
  have hvLN : vLoS.toNat < 65536 := by unfold nurbsSsiBernScale at hvB; omega
  have hvHN : vHiS.toNat < 65536 := by unfold nurbsSsiBernScale at hvB; omega
  let buDeg := if mode = 1 then pm.degU - 1 else pm.degU
  let bvDeg := if mode = 2 then pm.degV - 1 else pm.degV
  let mult : Int := if mode = 1 then (pm.degU : Int) else if mode = 2 then (pm.degV : Int) else 1
  have hbu3 : buDeg ≤ 3 := by dsimp only [buDeg]; split <;> omega
  have hbv3 : bvDeg ≤ 3 := by dsimp only [bvDeg]; split <;> omega
  have hbuU : buDeg ≤ pm.degU := by dsimp only [buDeg]; split <;> omega
  have hbvV : bvDeg ≤ pm.degV := by dsimp only [bvDeg]; split <;> omega
  have hbuM1 : mode = 1 → buDeg = pm.degU - 1 := fun h => by simp [buDeg, h]
  have hbvM2 : mode = 2 → bvDeg = pm.degV - 1 := fun h => by simp [bvDeg, h]
  let cellTerm (ii jj : Nat) : Int :=
    let bLo : Int := (((nurbsSsiBernBound buDeg ii uLoS uHiS false).toNat *
      (nurbsSsiBernBound bvDeg jj vLoS vHiS false).toNat) / 16384 : Nat)
    let bHi : Int := (((nurbsSsiBernBound buDeg ii uLoS uHiS true).toNat *
      (nurbsSsiBernBound bvDeg jj vLoS vHiS true).toNat + 16383) / 16384 : Nat)
    let idx0 := ii * 4 + jj; let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl idx0) comp
    let coeff := if mode = 0 then v0 else mult * (nurbsSsiCtrlComp
      (nurbsSsiCtrlAt pm.ctrl (if mode = 1 then idx0 + 4 else idx0 + 1)) comp - v0)
    if !isMax then (if 0 ≤ coeff then coeff * bLo else coeff * bHi)
    else (if 0 ≤ coeff then coeff * bHi else coeff * bLo)
  let outerVal (n : Nat) : Int := (List.range n).foldl
    (fun a ii => (List.range (bvDeg + 1)).foldl (fun b jj => b + cellTerm ii jj) a) 0
  have hFinalEq : outerVal (buDeg + 1) =
      nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode comp isMax := by
    unfold nurbsSsiPatchValIv nurbsSsiPatchIndices; dsimp [outerVal]
    rw [nk_foldl_flatMap_range]; congr 1; funext a ii; rw [List.foldl_map]; rfl
  dsimp only [Func.wp, brep_nurbs_patch_val_iv_body]
  sym => fsteps_nogrp; ftactic =>
  apply ns_wp_load64 hLDu; sym => fsteps_nogrp; ftactic =>
  apply ns_wp_load64 hLDv; sym => fsteps_nogrp; ftactic =>
  rw [nk_unpack16_hi huLN huHN, nk_unpack16_lo huLN huHN, nk_unpack16_hi hvLN hvHN,
      nk_unpack16_lo hvLN hvHN, nk_unpack2_hi (by omega) hc4, nk_unpack2_lo (by omega) hc4,
      ← nk_ofInt_toNat hu0, ← nk_ofInt_toNat (by omega : 0 ≤ uHiS),
      ← nk_ofInt_toNat hv0, ← nk_ofInt_toNat (by omega : 0 ≤ vHiS)]
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofNat 64 buDeg)
  · intro _ _; rcases (by omega : mode = 0 ∨ mode = 1 ∨ mode = 2) with hM | hM | hM <;>
      (rw [hM]; sym => fsteps; ftactic =>
       refine ⟨rfl, ?_⟩; simp [buDeg, hM]
       try exact nk_sub_ofNat (a := pm.degU) (b := 1) (by omega) (by omega))
  rintro _ ⟨buBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofNat 64 bvDeg)
  · intro _ _; rcases (by omega : mode = 0 ∨ mode = 1 ∨ mode = 2) with hM | hM | hM <;>
      (rw [hM]; sym => fsteps; ftactic =>
       refine ⟨rfl, ?_⟩; simp [bvDeg, hM]
       try exact nk_sub_ofNat (a := pm.degV) (b := 1) (by omega) (by omega))
  rintro _ ⟨bvBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 mult)
  · intro _ _; rcases (by omega : mode = 0 ∨ mode = 1 ∨ mode = 2) with hM | hM | hM <;>
      (rw [hM]; sym => fsteps; ftactic =>
       exact ⟨rfl, by simp [mult, hM]⟩)
  rintro _ ⟨mBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
  apply nk_loop (ts := [i64, i64]) (fun fuel (accBv, iBv, ()) ml =>
    m = ml ∧ iBv.toNat ≤ buDeg + 1 ∧ fuel = buDeg + 1 - iBv.toNat ∧
    accBv = BitVec.ofInt 64 (outerVal iBv.toNat))
  · intro J hJ; sym => fsteps_nogrp; ftactic =>
    exact hJ (buDeg + 1) _ _ ⟨rfl, by simp, by simp, rfl⟩
  rintro J fuel ⟨accBv, iBv, ⟨⟩⟩ ml hIH ⟨rfl, hiLe, hfuel, rfl⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiB : iBv.toNat ≤ buDeg := by
        have := ns_bv64_ofNat_toNat (n := buDeg) (by omega); omega
      apply wp_call_of_spec; apply hBern
      refine ⟨buDeg, iBv.toNat, uLoS, uHiS, false, by omega, hiB, hu0, huLe, huB,
        rfl, (nk_ofNat_toNat_eq iBv).symm, rfl, rfl, rfl, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hBern
      refine ⟨buDeg, iBv.toNat, uLoS, uHiS, true, by omega, hiB, hu0, huLe, huB,
        rfl, (nk_ofNat_toNat_eq iBv).symm, rfl, rfl, rfl, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      have hbuLR := nk_bernBound_range (by omega) hiB hu0 huLe huB (isMax := false)
      have hbuHR := nk_bernBound_range (by omega) hiB hu0 huLe huB (isMax := true)
      let innerVal (jj : Nat) : Int :=
        (List.range jj).foldl (fun b k => b + cellTerm iBv.toNat k) (outerVal iBv.toNat)
      apply nk_loop (ts := [i64, i64]) (fun fuelJ (accInBv, jBv, ()) ml =>
        m = ml ∧ jBv.toNat ≤ bvDeg + 1 ∧ fuelJ = bvDeg + 1 - jBv.toNat ∧
        accInBv = BitVec.ofInt 64 (innerVal jBv.toNat))
      · intro JJ hJJ; sym => fsteps_nogrp; ftactic =>
        exact hJJ (bvDeg + 1) _ _ ⟨rfl, by simp, by simp, rfl⟩
      rintro JJ fuelJ ⟨accInBv, jBv, ⟨⟩⟩ ml hIHJ ⟨rfl, hjLe, hfuelJ, rfl⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hjB : jBv.toNat ≤ bvDeg := by
            have := ns_bv64_ofNat_toNat (n := bvDeg) (by omega); omega
          apply wp_call_of_spec; apply hBern
          refine ⟨bvDeg, jBv.toNat, vLoS, vHiS, false, by omega, hjB, hv0, hvLe, hvB,
            rfl, (nk_ofNat_toNat_eq jBv).symm, rfl, rfl, rfl, ?_⟩
          sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hBern
          refine ⟨bvDeg, jBv.toNat, vLoS, vHiS, true, by omega, hjB, hv0, hvLe, hvB,
            rfl, (nk_ofNat_toNat_eq jBv).symm, rfl, rfl, rfl, ?_⟩
          sym => fsteps_nogrp; ftactic =>
          have hbvLR := nk_bernBound_range (by omega) hjB hv0 hvLe hvB (isMax := false)
          have hbvHR := nk_bernBound_range (by omega) hjB hv0 hvLe hvB (isMax := true)
          rw [show (16383 : BitVec 64) = BitVec.ofNat 64 16383 from rfl,
              nk_bern_prod_shr14_0 hbuLR.1 hbuLR.2 hbvLR.1 hbvLR.2,
              nk_bern_prod_shr14 hbuHR.1 hbuHR.2 hbvHR.1 hbvHR.2 (by decide),
              nk_idx0_eq (by omega) (by omega)]
          let idx0 := iBv.toNat * 4 + jBv.toNat
          let v0 := nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl idx0) comp
          rcases hCtrlRo iBv.toNat jBv.toNat (by omega) (by omega) with
            ⟨_, _, _, _, hL0x, hL0y, hL0z, hL0w⟩
          apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 v0)
          · intro _ _; have hA0 := nk_patch_ctrl_addr pPtr (idx := idx0) (by omega)
            rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3) with hC | hC | hC | hC <;>
              (rw [hC]; sym => fsteps; ftactic =>
                first
                | apply nk_wp_load64_eq hL0x (by dsimp [Arg.val]; exact hA0)
                | apply nk_wp_load64_eq hL0y (by dsimp [Arg.val]; exact congrArg (· + 8#64) hA0)
                | apply nk_wp_load64_eq hL0z (by dsimp [Arg.val]; exact congrArg (· + 16#64) hA0)
                | apply nk_wp_load64_eq hL0w (by dsimp [Arg.val]; exact congrArg (· + 24#64) hA0)
                sym => fsteps; ftactic => exact ⟨rfl, by dsimp only [v0, idx0]; rw [hC]; rfl⟩)
          rintro _ ⟨v0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          let coeff := if mode = 0 then v0 else mult * (nurbsSsiCtrlComp
            (nurbsSsiCtrlAt pm.ctrl (if mode = 1 then idx0 + 4 else idx0 + 1)) comp - v0)
          apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 coeff)
          · intro _ _
            by_cases hM0 : mode = 0
            · rw [hM0]; sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [coeff, hM0]⟩
            · let i1 := if mode = 1 then iBv.toNat + 1 else iBv.toNat
              let j1 := if mode = 1 then jBv.toNat else jBv.toNat + 1
              have hi1 : i1 ≤ pm.degU := by
                by_cases h1 : mode = 1
                · simp only [i1, h1, ↓reduceIte]; have := hbuM1 h1; omega
                · simp only [i1, h1, ↓reduceIte]; omega
              have hj1 : j1 ≤ pm.degV := by
                by_cases h1 : mode = 1
                · simp only [j1, h1, ↓reduceIte]; omega
                · simp only [j1, h1, ↓reduceIte]; have := hbvM2 (by omega); omega
              have hIdxE : (if mode = 1 then idx0 + 4 else idx0 + 1) = i1 * 4 + j1 := by
                by_cases h1 : mode = 1 <;> simp only [i1, j1, idx0, h1, ↓reduceIte] <;> omega
              rcases hCtrlRo i1 j1 hi1 hj1 with ⟨_, _, _, _, hLx, hLy, hLz, hLw⟩
              sym => fsteps_nogrp; ftactic =>
              apply nk_join (ts := [i64]) (fun (idx1Bv, ()) ml =>
                m = ml ∧ idx1Bv = BitVec.ofNat 64 (i1 * 4 + j1))
              · intro _ _; rcases (by omega : mode = 1 ∨ mode = 2) with hM | hM <;>
                  (rw [hM]; sym => fsteps_nogrp; ftactic =>
                   refine ⟨rfl, ?_⟩
                   first
                   | rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, nk_add_ofNat]
                     congr 1; simp only [i1, j1, hM, ↓reduceIte]; omega
                   | rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, nk_add_ofNat]
                     congr 1; simp only [i1, j1, hM, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
                     omega)
              rintro _ ⟨idx1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              apply nk_join (ts := [i64]) (fun (v1Bv, ()) ml =>
                m = ml ∧ v1Bv = BitVec.ofInt 64
                  (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i1 * 4 + j1)) comp))
              · intro _ _; have hA1 := nk_patch_ctrl_addr pPtr (idx := i1 * 4 + j1) (by omega)
                rcases (by omega : comp = 0 ∨ comp = 1 ∨ comp = 2 ∨ comp = 3) with
                  hC | hC | hC | hC <;> (rw [hC]; sym => fsteps; ftactic =>
                    first
                    | apply nk_wp_load64_eq hLx (by dsimp [Arg.val]; exact hA1)
                    | apply nk_wp_load64_eq hLy (by dsimp [Arg.val]; exact congrArg (· + 8#64) hA1)
                    | apply nk_wp_load64_eq hLz (by dsimp [Arg.val]; exact congrArg (· + 16#64) hA1)
                    | apply nk_wp_load64_eq hLw (by dsimp [Arg.val]; exact congrArg (· + 24#64) hA1)
                    sym => fsteps; ftactic => exact ⟨rfl, by rw [hC]; rfl⟩)
              rintro _ ⟨v1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
              refine ⟨rfl, ?_⟩; rw [ns_bv64_ofInt_sub, ns_bv64_ofInt_mul]
              dsimp only [coeff]; rw [ite_eq_right hM0, hIdxE]
          rintro _ ⟨cBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          have hCI := nk_patchValIv_coeff_i64 hpV hm2 hc4 hiB hjB
          apply nk_join (ts := [i64]) (fun (accN, ()) ml =>
            m = ml ∧ accN = BitVec.ofInt 64 (innerVal jBv.toNat + cellTerm iBv.toNat jBv.toNat))
          · intro _ _
            cases isMax <;> (sym => fsteps_nogrp; ftactic =>
              apply nk_join (ts := [i64]) (fun (tBv, ()) ml =>
                m = ml ∧ tBv = BitVec.ofInt 64 (cellTerm iBv.toNat jBv.toNat))
              · intro _ _
                sym =>
                fsteps_nogrp
                · ftactic =>
                    have h := (by assumption : BitVec.sle 0 _ = true); rw [nk_sle0_iff hCI] at h
                    refine ⟨rfl, ?_⟩; rw [ns_bv64_ofInt_mul]; congr 1; dsimp only [cellTerm]
                    first
                    | rw [show (!false) = true from rfl, ite_eq_left rfl,
                          ite_eq_left (of_decide_eq_true h)]
                    | rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true,
                          ite_eq_left (of_decide_eq_true h)]
                · ftactic =>
                    have h := (by assumption : BitVec.sle 0 _ = false); rw [nk_sle0_iff hCI] at h
                    refine ⟨rfl, ?_⟩; rw [ns_bv64_ofInt_mul]; congr 1; dsimp only [cellTerm]
                    first
                    | rw [show (!false) = true from rfl, ite_eq_left rfl,
                          ite_eq_right (of_decide_eq_false h)]
                    | rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true,
                          ite_eq_right (of_decide_eq_false h)]
              rintro _ ⟨tBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
              sym => fsteps_nogrp; ftactic => exact ⟨rfl, ns_bv64_ofInt_add _ _⟩)
          rintro _ ⟨accN, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
          have hj1 := nk_add1_toNat (x := jBv) (by omega)
          refine hIHJ (bvDeg + 1 - (jBv.toNat + 1)) _ _ (by omega)
            ⟨rfl, by rw [hj1]; omega, by rw [hj1], ?_⟩
          rw [hj1]; dsimp only [innerVal]; rw [nk_foldl_range_step]
      · ftactic =>
          have hjEnd : jBv.toNat = bvDeg + 1 := by
            have := ns_bv64_ofNat_toNat (n := bvDeg) (by omega); omega
          have hi1 := nk_add1_toNat (x := iBv) (by omega)
          refine hIH (buDeg + 1 - (iBv.toNat + 1)) _ _ (by omega)
            ⟨rfl, by rw [hi1]; omega, by rw [hi1], ?_⟩
          rw [hi1, hjEnd]; dsimp only [outerVal, innerVal]
          rw [nk_foldl_range_step (n := iBv.toNat)]
  · ftactic =>
      have hiEnd : iBv.toNat = buDeg + 1 := by
        have := ns_bv64_ofNat_toNat (n := buDeg) (by omega); omega
      rw [hiEnd, hFinalEq]; exact hQ

/-! ## 32. `brep_nurbs_ray_f_iv` -/

/-- 32. `brep_nurbs_ray_f_iv`: exact residual `F(m)` or Jacobian `J(B)` interval endpoint. -/
public theorem nurbsSsi_ray_f_iv_wp (Γ : Env)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec)
    (hCeil : Γ.Has "brep_nurbs_ceil_div" nurbsSsiCeilDivSpec)
    (hValIv : Γ.Has "brep_nurbs_patch_val_iv" nurbsSsiPatchValIvSpec)
    (hIvMul : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec) :
    ∀ xs m Q X, nurbsSsiRayFIvSpec xs m Q X →
      Func.wp Γ brep_nurbs_ray_f_iv.body xs m Q X := by
  dsimp only [brep_nurbs_ray_f_iv, nurbsSsiRayFIvSpec]
  rintro ⟨rPtr, pPtr, bPtr, kaBv, imBv, ⟨⟩⟩ m Q X
    ⟨ray, pm, box, hint, mode, axis, isMax, hpV, hrV, hm3, ha3, rfl, rfl,
      hRayRo, hPatchRo, hBoxRo, hQ⟩
  rcases hrV with ⟨hsc1, hsc16, hox, hoy, hoz, hdx, hdy, hdz, _, hbd1, hbd1024,
    hu0, huLt, huBd, hv0, hvLt, hvBd, ht0, htLt, htBd, _, _, _, _⟩
  rcases hRayRo with ⟨_, _, _, _, _, _, _, hLOx, hLOy, hLOz, hLDx, hLDy, hLDz, hLSc⟩
  rcases hBoxRo with ⟨_, _, _, _, _, _, _, hLULo, hLUHi, hLVLo, hLVHi, hLTLo, hLTHi, hLBden⟩
  have ⟨hu01, hv01, ht01, huS, hvS, htsS⟩ :=
    nk_ray_box_scales (mode := mode) hbd1 hbd1024 hu0 huLt huBd hv0 hvLt hvBd ht0 htLt htBd
  let bden := box.boxDen.toNat
  have hbdBv : BitVec.ofInt 64 box.boxDen = BitVec.ofNat 64 bden := nk_ofInt_toNat (by omega)
  let u0 := if mode = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2 else box.uLo
  let u1 := if mode = 0 then u0 else box.uHi
  let v0 := if mode = 0 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2 else box.vLo
  let v1 := if mode = 0 then v0 else box.vHi
  let t0 := if mode = 0 then nurbsSsiFloorDiv (box.tLo + box.tHi) 2 else box.tLo
  let t1 := if mode = 0 then t0 else box.tHi
  let uLoS := nurbsSsiFloorDiv (u0 * nurbsSsiBernScale) bden
  let uHiS := nurbsSsiCeilDiv (u1 * nurbsSsiBernScale) bden
  let vLoS := nurbsSsiFloorDiv (v0 * nurbsSsiBernScale) bden
  let vHiS := nurbsSsiCeilDiv (v1 * nurbsSsiBernScale) bden
  let da := nurbsSsiRayD ray axis
  change 0 ≤ u0 ∧ u0 ≤ u1 ∧ u1 ≤ box.boxDen at hu01
  change 0 ≤ v0 ∧ v0 ≤ v1 ∧ v1 ≤ box.boxDen at hv01
  change 0 ≤ t0 ∧ t0 ≤ t1 ∧ t1 ≤ 16 * box.boxDen at ht01
  change 0 ≤ uLoS ∧ uLoS ≤ uHiS ∧ uHiS ≤ nurbsSsiBernScale at huS
  change 0 ≤ vLoS ∧ vLoS ≤ vHiS ∧ vHiS ≤ nurbsSsiBernScale at hvS
  have hdaB : nurbsSsiInSym da 256 := by
    dsimp [da]; unfold nurbsSsiRayD
    rcases (by omega : axis = 0 ∨ axis = 1 ∨ axis = 2) with rfl | rfl | rfl <;> simp [hdx, hdy, hdz]
  have hwB (m' : Nat) (hm' : m' ≤ 2) (im : Bool) :
      nurbsSsiInSym (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS m' 3 im) 120000000 := by
    simpa using nk_patchValIv_bound hpV huS.1 huS.2.1 huS.2.2 hvS.1 hvS.2.1 hvS.2.2
      (mode := m') (comp := 3) (isMax := im) hm' (by decide)
  dsimp only [Func.wp, brep_nurbs_ray_f_iv_body]
  sym => fsteps_nogrp; ftactic => apply ns_wp_load64 hLBden; sym => fsteps_nogrp; ftactic =>
  rw [nk_unpack2_hi (by omega) (by omega : axis < 4),
      nk_unpack2_lo (by omega) (by omega : axis < 4), hbdBv]
  have hM4 : mode = 0 ∨ mode = 1 ∨ mode = 2 ∨ mode = 3 := by omega
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 u0)
  · intro _ _; rcases hM4 with hM | hM | hM | hM <;>
      (rw [hM]; sym => fsteps_nogrp; ftactic =>
       apply ns_wp_load64 hLULo; sym => fsteps_nogrp; ftactic =>
       first | exact ⟨rfl, by simp [u0, hM]⟩
             | (apply ns_wp_load64 hLUHi; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFloor
                refine nk_floor2_spec (by unfold nurbsSsiInSym; omega) rfl rfl ?_
                sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [u0, hM]⟩))
  rintro _ ⟨u0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 u1)
  · intro _ _; rcases hM4 with hM | hM | hM | hM <;>
      (rw [hM]; sym => fsteps_nogrp; ftactic =>
       first | exact ⟨rfl, by simp [u1, hM]⟩
             | (apply ns_wp_load64 hLUHi; sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, by simp [u1, hM]⟩))
  rintro _ ⟨u1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 v0)
  · intro _ _; rcases hM4 with hM | hM | hM | hM <;>
      (rw [hM]; sym => fsteps_nogrp; ftactic =>
       apply ns_wp_load64 hLVLo; sym => fsteps_nogrp; ftactic =>
       first | exact ⟨rfl, by simp [v0, hM]⟩
             | (apply ns_wp_load64 hLVHi; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFloor
                refine nk_floor2_spec (by unfold nurbsSsiInSym; omega) rfl rfl ?_
                sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [v0, hM]⟩))
  rintro _ ⟨v0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 v1)
  · intro _ _; rcases hM4 with hM | hM | hM | hM <;>
      (rw [hM]; sym => fsteps_nogrp; ftactic =>
       first | exact ⟨rfl, by simp [v1, hM]⟩
             | (apply ns_wp_load64 hLVHi; sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, by simp [v1, hM]⟩))
  rintro _ ⟨v1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 t0)
  · intro _ _; rcases hM4 with hM | hM | hM | hM <;>
      (rw [hM]; sym => fsteps_nogrp; ftactic =>
       apply ns_wp_load64 hLTLo; sym => fsteps_nogrp; ftactic =>
       first | exact ⟨rfl, by simp [t0, hM]⟩
             | (apply ns_wp_load64 hLTHi; sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hFloor
                refine nk_floor2_spec (by unfold nurbsSsiInSym; omega) rfl rfl ?_
                sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [t0, hM]⟩))
  rintro _ ⟨t0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 t1)
  · intro _ _; rcases hM4 with hM | hM | hM | hM <;>
      (rw [hM]; sym => fsteps_nogrp; ftactic =>
       first | exact ⟨rfl, by simp [t1, hM]⟩
             | (apply ns_wp_load64 hLTHi; sym => fsteps_nogrp; ftactic =>
                exact ⟨rfl, by simp [t1, hM]⟩))
  rintro _ ⟨t1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  have hBs : ∀ x : Int, 0 ≤ x → x ≤ 16 * box.boxDen →
      nurbsSsiInSym (x * nurbsSsiBernScale) (2 ^ 61) := fun x h1 h2 => by
    unfold nurbsSsiInSym nurbsSsiBernScale; omega
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hFloor
  refine nk_floorS_spec (hBs u0 hu01.1 (by omega)) (by omega) (by omega) rfl rfl ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCeil
  refine nk_ceilS_spec (hBs u1 (by omega) (by omega)) (by omega) (by omega) rfl rfl ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hFloor
  refine nk_floorS_spec (hBs v0 hv01.1 (by omega)) (by omega) (by omega) rfl rfl ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCeil
  refine nk_ceilS_spec (hBs v1 (by omega) (by omega)) (by omega) (by omega) rfl rfl ?_
  sym => fsteps_nogrp; ftactic =>
  rw [nk_ofInt_toNat huS.1, nk_ofInt_toNat (by omega : 0 ≤ uHiS), nk_ofInt_toNat hvS.1,
      nk_ofInt_toNat (by omega : 0 ≤ vHiS), nk_pack16 (by omega) (by omega),
      nk_pack16 (by omega) (by omega)]
  apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 da)
  · intro _ _; rcases (by omega : axis = 0 ∨ axis = 1 ∨ axis = 2) with hA | hA | hA <;>
      (rw [hA]; sym => fsteps; ftactic =>
       first | apply ns_wp_load64 hLDx | apply ns_wp_load64 hLDy | apply ns_wp_load64 hLDz
       sym => fsteps; ftactic => exact ⟨rfl, by simp [da, nurbsSsiRayD, hA]⟩)
  rintro _ ⟨daBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hmEq3 : mode = 3 := by
        have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 mode = (3 : BitVec 64))
        rw [ns_bv64_ofNat_toNat (by omega)] at h; exact h
      apply wp_call_of_spec; apply hValIv
      refine ⟨pm, uLoS, uHiS, vLoS, vHiS, 0, 3, false, hpV, huS.1, huS.2.1, huS.2.2,
        hvS.1, hvS.2.1, hvS.2.2, by decide, by decide, rfl, rfl, rfl, rfl, hPatchRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hValIv
      refine ⟨pm, uLoS, uHiS, vLoS, vHiS, 0, 3, true, hpV, huS.1, huS.2.1, huS.2.2,
        hvS.1, hvS.2.1, hvS.2.2, by decide, by decide, rfl, rfl, rfl, rfl, hPatchRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      have hndB : nurbsSsiInSym (-da) 256 := by unfold nurbsSsiInSym at hdaB ⊢; omega
      apply wp_call_of_spec; apply hIvMul
      refine nk_ivMul_spec_of_sym (by decide) (by decide) (by decide) (by decide)
        (hwB 0 (by decide) false) (hwB 0 (by decide) true) hndB hndB rfl rfl
        (nk_neg_ofInt da) (nk_neg_ofInt da) rfl ?_
      sym => fsteps_nogrp; ftactic =>
      subst hmEq3; unfold nurbsSsiRayFIv at hQ; simp only [↓reduceIte] at hQ; exact hQ
  · ftactic =>
      have hmNe3 : mode ≠ 3 := fun h =>
        (by assumption : BitVec.ofNat 64 mode ≠ (3 : BitVec 64)) (by rw [h]; rfl)
      let oa := nurbsSsiRayO ray axis
      have hoaB : nurbsSsiInSym oa 256 := by
        dsimp [oa]; unfold nurbsSsiRayO
        rcases (by omega : axis = 0 ∨ axis = 1 ∨ axis = 2) with rfl | rfl | rfl <;>
          simp [hox, hoy, hoz]
      apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 oa)
      · intro _ _; rcases (by omega : axis = 0 ∨ axis = 1 ∨ axis = 2) with hA | hA | hA <;>
          (rw [hA]; sym => fsteps; ftactic =>
           first | apply ns_wp_load64 hLOx | apply ns_wp_load64 hLOy | apply ns_wp_load64 hLOz
           sym => fsteps; ftactic => exact ⟨rfl, by simp [oa, nurbsSsiRayO, hA]⟩)
      rintro _ ⟨oaBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hFloor
      refine nk_floorS_spec (hBs t0 ht01.1 (by omega)) (by omega) (by omega) rfl rfl ?_
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hCeil
      refine nk_ceilS_spec (hBs t1 (by omega) ht01.2.2) (by omega) (by omega) rfl rfl ?_
      sym => fsteps_nogrp; ftactic =>
      let tsLo := nurbsSsiFloorDiv (t0 * nurbsSsiBernScale) bden
      let tsHi := nurbsSsiCeilDiv (t1 * nurbsSsiBernScale) bden
      change nurbsSsiInSym tsLo 262144 ∧ nurbsSsiInSym tsHi 262144 at htsS
      apply wp_call_of_spec; apply hIvMul
      refine nk_ivMul_spec_of_sym (isMax := false) (by decide) (by decide) (by decide) (by decide)
        htsS.1 htsS.2 hdaB hdaB rfl rfl rfl rfl rfl ?_
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hIvMul
      refine nk_ivMul_spec_of_sym (isMax := true) (by decide) (by decide) (by decide) (by decide)
        htsS.1 htsS.2 hdaB hdaB rfl rfl rfl rfl rfl ?_
      sym => fsteps_nogrp; ftactic =>
      apply ns_wp_load64 hLSc; sym => fsteps_nogrp; ftactic =>
      have hhCk : (BitVec.ofNat 64 mode <<< (2 : Nat)) + BitVec.ofNat 64 axis =
          BitVec.ofNat 64 (mode * 4 + axis) := by
        rw [nk_shl_ofNat (by omega) (by decide), nk_add_ofNat]
      have hwCk : (BitVec.ofNat 64 mode <<< (2 : Nat)) + (3 : BitVec 64) =
          BitVec.ofNat 64 (mode * 4 + 3) := by
        rw [nk_shl_ofNat (by omega) (by decide),
            show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, nk_add_ofNat]
      apply wp_call_of_spec; apply hValIv
      refine ⟨pm, uLoS, uHiS, vLoS, vHiS, mode, axis, isMax, hpV, huS.1, huS.2.1, huS.2.2,
        hvS.1, hvS.2.1, hvS.2.2, by omega, by omega, rfl, rfl, hhCk, rfl, hPatchRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hValIv
      refine ⟨pm, uLoS, uHiS, vLoS, vHiS, mode, 3, false, hpV, huS.1, huS.2.1, huS.2.2,
        hvS.1, hvS.2.1, hvS.2.2, by omega, by decide, rfl, rfl, hwCk, rfl, hPatchRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hValIv
      refine ⟨pm, uLoS, uHiS, vLoS, vHiS, mode, 3, true, hpV, huS.1, huS.2.1, huS.2.2,
        hvS.1, hvS.2.1, hvS.2.2, by omega, by decide, rfl, rfl, hwCk, rfl, hPatchRo, ?_⟩
      have hrB (im : Bool) : nurbsSsiInSym (oa * nurbsSsiBernScale +
          nurbsSsiIvMul tsLo tsHi da da im) 72000000 := by
        have := nk_ivMul_sym (isMax := im) (by decide : (0 : Int) ≤ 256) htsS.1 htsS.2 hdaB hdaB
        unfold nurbsSsiBernScale; unfold nurbsSsiInSym at hoaB this ⊢; omega
      have hrEq (im : Bool) : BitVec.ofInt 64 oa * (16384 : BitVec 64) +
          BitVec.ofInt 64 (nurbsSsiIvMul tsLo tsHi da da im) =
          BitVec.ofInt 64 (oa * nurbsSsiBernScale + nurbsSsiIvMul tsLo tsHi da da im) := by
        rw [show (16384 : BitVec 64) = BitVec.ofInt 64 16384 from rfl,
            ns_bv64_ofInt_mul, ns_bv64_ofInt_add]
      have hpS (im : Bool) : nurbsSsiInSym (nurbsSsiIvMul
          (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode 3 false)
          (nurbsSsiPatchValIv pm uLoS uHiS vLoS vHiS mode 3 true)
          (oa * nurbsSsiBernScale + nurbsSsiIvMul tsLo tsHi da da false)
          (oa * nurbsSsiBernScale + nurbsSsiIvMul tsLo tsHi da da true) im) (2 ^ 61) := by
        have := nk_ivMul_sym (isMax := im) (by decide : (0 : Int) ≤ 72000000)
          (hwB mode (by omega) false) (hwB mode (by omega) true) (hrB false) (hrB true)
        unfold nurbsSsiInSym at this ⊢; omega
      cases isMax with
      | false =>
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hIvMul
        refine nk_ivMul_spec_of_sym (isMax := true) (by decide) (by decide) (by decide) (by decide)
          (hwB mode (by omega) false) (hwB mode (by omega) true) (hrB false) (hrB true)
          rfl rfl (hrEq false) (hrEq true) rfl ?_
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hCeil
        refine ⟨_, 16384, hpS true, by decide, by decide, rfl, rfl, ?_⟩
        sym => fsteps_nogrp; ftactic =>
        rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]
        dsimp only [bden, u0, u1, v0, v1, t0, t1, uLoS, uHiS, vLoS, vHiS, tsLo, tsHi, oa, da]
        unfold nurbsSsiRayFIv at hQ; simp only [hmNe3, Bool.not_false, ↓reduceIte] at hQ; exact hQ
      | true =>
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hIvMul
        refine nk_ivMul_spec_of_sym (isMax := false) (by decide) (by decide) (by decide) (by decide)
          (hwB mode (by omega) false) (hwB mode (by omega) true) (hrB false) (hrB true)
          rfl rfl (hrEq false) (hrEq true) rfl ?_
        sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hFloor
        refine ⟨_, 16384, hpS false, by decide, by decide, rfl, rfl, ?_⟩
        sym => fsteps_nogrp; ftactic =>
        rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]
        dsimp only [bden, u0, u1, v0, v1, t0, t1, uLoS, uHiS, vLoS, vHiS, tsLo, tsHi, oa, da]
        unfold nurbsSsiRayFIv at hQ
        simp only [hmNe3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hQ; exact hQ

/-! ## 33–34. `brep_nurbs_krawczyk_m_entry` & `brep_nurbs_krawczyk_yf_entry` -/

/-- 33. `brep_nurbs_krawczyk_m_entry`: exact `(I - Y · J(B))_{r,c}` interval endpoint. -/
public theorem nurbsSsi_krawczyk_m_entry_wp (Γ : Env)
    (hRayFIv : Γ.Has "brep_nurbs_ray_f_iv" nurbsSsiRayFIvSpec)
    (hIvMul : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec) :
    ∀ xs m Q X, nurbsSsiKrawczykMEntrySpec xs m Q X →
      Func.wp Γ brep_nurbs_krawczyk_m_entry.body xs m Q X := by
  dsimp only [brep_nurbs_krawczyk_m_entry, nurbsSsiKrawczykMEntrySpec]
  rintro ⟨rPtr, pPtr, bPtr, hPtr, rfBv, ⟨⟩⟩ m Q X
    ⟨ray, pm, box, hint, row, col, isMax, hpV, hrV, hrow, hcol, rfl,
      hRayRo, hPatchRo, hBoxRo, hHintRo, hQ⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyAll⟩ := hrV
  rcases hHintRo with ⟨_, _, hLYDen, hLHintY⟩
  let fN := row * 8 + col * 2 + if isMax then 1 else 0
  have hfLt : fN < 2 ^ 64 := by dsimp [fN]; split <;> omega
  have hRowU : BitVec.ofNat 64 fN >>> (3 : Nat) = BitVec.ofNat 64 row := by
    rw [nk_shr_ofNat hfLt (by decide)]; congr 1; dsimp [fN]; split <;> omega
  have hColU : (BitVec.ofNat 64 fN >>> (1 : Nat)) &&& (3 : BitVec 64) = BitVec.ofNat 64 col := by
    rw [nk_shr_ofNat hfLt (by decide)]
    change BitVec.ofNat 64 (fN / 2) &&& BitVec.ofNat 64 (2 ^ 2 - 1) = _
    rw [bv_and_pow2_sub_one (by omega)]; congr 1; dsimp [fN]; split <;> omega
  have hImU : BitVec.ofNat 64 fN &&& (1 : BitVec 64) = (if isMax then 1#64 else 0#64) := by
    rw [bv_and_one hfLt]; cases isMax
    · change BitVec.ofNat 64 ((row * 8 + col * 2 + 0) % 2) = BitVec.ofNat 64 0; congr 1; omega
    · change BitVec.ofNat 64 ((row * 8 + col * 2 + 1) % 2) = BitVec.ofNat 64 1; congr 1; omega
  dsimp only [fN] at hRowU hColU hImU
  have hJMode : BitVec.ofNat 64 col + (1 : BitVec 64) = BitVec.ofNat 64 (col + 1) := by
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, nk_add_ofNat]
  let term (kk : Nat) : Int :=
    nurbsSsiIvMul (nurbsSsiHintAt hint (row * 3 + kk)) (nurbsSsiHintAt hint (row * 3 + kk))
      (nurbsSsiRayFIv ray pm box (col + 1) kk false)
      (nurbsSsiRayFIv ray pm box (col + 1) kk true) (!isMax)
  dsimp only [Func.wp, brep_nurbs_krawczyk_m_entry_body]
  sym => fsteps_nogrp; ftactic =>
  rw [hRowU, hColU, hImU, hJMode]
  apply nk_loop (ts := [i64, i64]) (fun fuel (sumBv, kBv, ()) ml =>
    m = ml ∧ kBv.toNat ≤ 3 ∧ fuel = 3 - kBv.toNat ∧
    sumBv = BitVec.ofInt 64 ((List.range kBv.toNat).foldl (fun a kk => a + term kk) 0))
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ 3 _ _ ⟨rfl, by simp, by simp, rfl⟩
  rintro J fuel ⟨sumBv, kBv, ⟨⟩⟩ ml hIH ⟨rfl, hkLe, hfuel, rfl⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hk3 : kBv.toNat < 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      apply nk_wp_load64_eq (hLHintY (row * 3 + kBv.toNat) (by omega)).2
        (by dsimp [Arg.val]; exact nk_hint_row_addr hPtr hrow hk3)
      sym => fsteps_nogrp; ftactic =>
      have hka : (BitVec.ofNat 64 (col + 1) <<< (2 : Nat)) + kBv =
          BitVec.ofNat 64 ((col + 1) * 4 + kBv.toNat) := by
        rw [nk_shl_ofNat (by omega) (by decide), ← nk_ofNat_toNat_eq kBv, nk_add_ofNat,
            ns_bv64_ofNat_toNat (by omega)]
      apply wp_call_of_spec; apply hRayFIv
      refine ⟨ray, pm, box, hint, col + 1, kBv.toNat, false, hpV, hrV, by omega, hk3,
        hka, rfl, hRayRo, hPatchRo, hBoxRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hRayFIv
      refine ⟨ray, pm, box, hint, col + 1, kBv.toNat, true, hpV, hrV, by omega, hk3,
        hka, rfl, hRayRo, hPatchRo, hBoxRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply nk_join (ts := [i64]) (fun (flBv, ()) ml =>
        m = ml ∧ flBv = if !isMax then 1#64 else 0#64)
      · intro _ _; cases isMax <;> (sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩)
      rintro _ ⟨flBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
      have hyB := hyAll (row * 3 + kBv.toNat) (by omega)
      apply wp_call_of_spec; apply hIvMul
      refine nk_ivMul_spec_of_sym (by decide) (by decide) (by decide) (by decide)
        hyB hyB (nk_rayFIv_bound hpV hrV (by omega) hk3)
        (nk_rayFIv_bound hpV hrV (by omega) hk3) rfl rfl rfl rfl rfl ?_
      sym => fsteps_nogrp; ftactic =>
      have hk1 := nk_add1_toNat (x := kBv) (by omega)
      refine hIH (3 - (kBv.toNat + 1)) _ _ (by omega) ⟨rfl, by rw [hk1]; omega, by rw [hk1], ?_⟩
      rw [hk1, nk_foldl_range_step, ns_bv64_ofInt_add]
  ftactic =>
  have hk3 : kBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
  apply nk_join (ts := [i64]) (fun (dBv, ()) ml =>
    m = ml ∧ dBv = BitVec.ofInt 64 (if row = col then nurbsSsiBernScale * hint.yDen else 0))
  · intro _ _; by_cases hrc : row = col
    · rw [hrc]; sym => fsteps_nogrp; ftactic =>
      apply ns_wp_load64 hLYDen; sym => fsteps_nogrp; ftactic =>
      refine ⟨rfl, ?_⟩
      rw [show (16384 : BitVec 64) = BitVec.ofInt 64 nurbsSsiBernScale from rfl,
          ns_bv64_ofInt_mul]; simp [hrc]
    · rcases (by omega : (row = 0 ∧ col = 1) ∨ (row = 0 ∧ col = 2) ∨ (row = 1 ∧ col = 0) ∨
          (row = 1 ∧ col = 2) ∨ (row = 2 ∧ col = 0) ∨ (row = 2 ∧ col = 1)) with
        ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩ | ⟨hR, hC⟩ <;>
        (rw [hR, hC]; sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [hR, hC]⟩)
  rintro _ ⟨dBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
  sym => fsteps_nogrp; ftactic => rw [ns_bv64_ofInt_sub, hk3, nk_foldl_range3]; exact hQ

/-- 34. `brep_nurbs_krawczyk_yf_entry`: exact `(Y · F(m))_r` interval endpoint. -/
public theorem nurbsSsi_krawczyk_yf_entry_wp (Γ : Env)
    (hRayFIv : Γ.Has "brep_nurbs_ray_f_iv" nurbsSsiRayFIvSpec)
    (hIvMul : Γ.Has "brep_nurbs_iv_mul" nurbsSsiIvMulSpec) :
    ∀ xs m Q X, nurbsSsiKrawczykYfEntrySpec xs m Q X →
      Func.wp Γ brep_nurbs_krawczyk_yf_entry.body xs m Q X := by
  dsimp only [brep_nurbs_krawczyk_yf_entry, nurbsSsiKrawczykYfEntrySpec]
  rintro ⟨rPtr, pPtr, bPtr, hPtr, rfBv, ⟨⟩⟩ m Q X
    ⟨ray, pm, box, hint, row, isMax, hpV, hrV, hrow, rfl,
      hRayRo, hPatchRo, hBoxRo, hHintRo, hQ⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hyAll⟩ := hrV
  rcases hHintRo with ⟨_, _, _, hLHintY⟩
  let fN := row * 2 + if isMax then 1 else 0
  have hfLt : fN < 2 ^ 64 := by dsimp [fN]; split <;> omega
  have hRowU : BitVec.ofNat 64 fN >>> (1 : Nat) = BitVec.ofNat 64 row := by
    rw [nk_shr_ofNat hfLt (by decide)]; congr 1; dsimp [fN]; split <;> omega
  have hImU : BitVec.ofNat 64 fN &&& (1 : BitVec 64) = (if isMax then 1#64 else 0#64) := by
    rw [bv_and_one hfLt]; cases isMax
    · change BitVec.ofNat 64 ((row * 2 + 0) % 2) = BitVec.ofNat 64 0; congr 1; omega
    · change BitVec.ofNat 64 ((row * 2 + 1) % 2) = BitVec.ofNat 64 1; congr 1; omega
  dsimp only [fN] at hRowU hImU
  let term (kk : Nat) : Int :=
    nurbsSsiIvMul (nurbsSsiHintAt hint (row * 3 + kk)) (nurbsSsiHintAt hint (row * 3 + kk))
      (nurbsSsiRayFIv ray pm box 0 kk false) (nurbsSsiRayFIv ray pm box 0 kk true) isMax
  dsimp only [Func.wp, brep_nurbs_krawczyk_yf_entry_body]
  sym => fsteps_nogrp; ftactic =>
  rw [hRowU, hImU]
  apply nk_loop (ts := [i64, i64]) (fun fuel (sumBv, kBv, ()) ml =>
    m = ml ∧ kBv.toNat ≤ 3 ∧ fuel = 3 - kBv.toNat ∧
    sumBv = BitVec.ofInt 64 ((List.range kBv.toNat).foldl (fun a kk => a + term kk) 0))
  · intro J hJ; sym => fsteps_nogrp; ftactic => exact hJ 3 _ _ ⟨rfl, by simp, by simp, rfl⟩
  rintro J fuel ⟨sumBv, kBv, ⟨⟩⟩ ml hIH ⟨rfl, hkLe, hfuel, rfl⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hk3 : kBv.toNat < 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      apply nk_wp_load64_eq (hLHintY (row * 3 + kBv.toNat) (by omega)).2
        (by dsimp [Arg.val]; exact nk_hint_row_addr hPtr hrow hk3)
      sym => fsteps_nogrp; ftactic =>
      have hka : kBv = BitVec.ofNat 64 (0 * 4 + kBv.toNat) := by
        rw [Nat.zero_mul, Nat.zero_add]; exact (nk_ofNat_toNat_eq kBv).symm
      apply wp_call_of_spec; apply hRayFIv
      refine ⟨ray, pm, box, hint, 0, kBv.toNat, false, hpV, hrV, by decide, hk3,
        hka, rfl, hRayRo, hPatchRo, hBoxRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hRayFIv
      refine ⟨ray, pm, box, hint, 0, kBv.toNat, true, hpV, hrV, by decide, hk3,
        hka, rfl, hRayRo, hPatchRo, hBoxRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      have hyB := hyAll (row * 3 + kBv.toNat) (by omega)
      apply wp_call_of_spec; apply hIvMul
      refine nk_ivMul_spec_of_sym (by decide) (by decide) (by decide) (by decide)
        hyB hyB (nk_rayFIv_bound hpV hrV (by decide) hk3)
        (nk_rayFIv_bound hpV hrV (by decide) hk3) rfl rfl rfl rfl rfl ?_
      sym => fsteps_nogrp; ftactic =>
      have hk1 := nk_add1_toNat (x := kBv) (by omega)
      refine hIH (3 - (kBv.toNat + 1)) _ _ (by omega) ⟨rfl, by rw [hk1]; omega, by rw [hk1], ?_⟩
      rw [hk1, nk_foldl_range_step, ns_bv64_ofInt_add]
  ftactic =>
  have hk3 : kBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
  rw [hk3, nk_foldl_range3]; exact hQ


/-! ## 35. `brep_nurbs_ray_misses_aabb` -/
private def nkSlabIter (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel) :
    Nat → Bool × Int × Int × Bool × Int × Int
  | 0 => (false, 0, 1, false, 0, 1)
  | n + 1 => nurbsSsiRaySlabStep ray pm n (nkSlabIter ray pm n)
private theorem nk_raySlabStep_missed (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (ax : Nat) (mn md : Int) (hm : Bool) (xn xd : Int) :
    (nurbsSsiRaySlabStep ray pm ax (true, mn, md, hm, xn, xd)).1 = true := rfl
private theorem nk_rayMisses_of_step_true {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {k : Nat} (hk : k < 3) (hstep : (nkSlabIter ray pm (k + 1)).1 = true) :
    nurbsSsiRayMissesAabb ray pm = true := by
  have hprop : ∀ j, j ≥ k + 1 → (nkSlabIter ray pm j).1 = true := by
    intro j hj; induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : j = k
      · subst heq; exact hstep
      · have hp := ih (by omega); cases hj' : nkSlabIter ray pm j with
        | mk m0 r0 =>
          rcases r0 with ⟨a0, b0, c0, d0, e0⟩; rw [hj'] at hp; dsimp at hp; subst hp
          change (nurbsSsiRaySlabStep ray pm j (nkSlabIter ray pm j)).1 = true
          rw [hj']; exact nk_raySlabStep_missed ray pm j a0 b0 c0 d0 e0
  have h3 := hprop 3 (by omega); unfold nurbsSsiRayMissesAabb
  change (let (missed, mn, md, hm, xn, xd) := nkSlabIter ray pm 3
    decide (missed = true ∨ (hm = true ∧ xn * md < mn * xd))) = true
  cases h3e : nkSlabIter ray pm 3 with
  | mk m3 r3 => rcases r3 with ⟨_, _, _, _, _⟩; rw [h3e] at h3; dsimp at h3; subst h3; simp

/-- 35. `brep_nurbs_ray_misses_aabb`: exact 3-axis AABB ray-exclusion slab test. -/
public theorem nurbsSsi_ray_misses_aabb_wp (Γ : Env)
    (hAxisBnd : Γ.Has "brep_nurbs_patch_axis_bound" nurbsSsiPatchAxisBoundSpec) :
    ∀ xs m Q X, nurbsSsiRayMissesAabbSpec xs m Q X →
      Func.wp Γ brep_nurbs_ray_misses_aabb.body xs m Q X := by
  dsimp only [brep_nurbs_ray_misses_aabb, nurbsSsiRayMissesAabbSpec]
  rintro ⟨rPtr, pPtr, ⟨⟩⟩ m Q X ⟨ray, pm, box, hint, hpV, hrV, hRayRo, hPatchRo, hQ⟩
  rcases hrV with ⟨hsc1, hsc16, hox, hoy, hoz, hdx, hdy, hdz, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _⟩
  rcases hRayRo with ⟨_, _, _, _, _, _, _, hLOx, hLOy, hLOz, hLDx, hLDy, hLDz, hLSc⟩
  let slabIter := nkSlabIter ray pm
  dsimp only [Func.wp, brep_nurbs_ray_misses_aabb_body]; sym => fsteps_nogrp; ftactic =>
  apply nk_loop (ts := [i64, i64, i64, i64, i64, i64])
    (fun fuel (mnBv, mdBv, xnBv, xdBv, hmBv, axBv, ()) ml =>
      m = ml ∧ axBv.toNat ≤ 3 ∧ fuel = 3 - axBv.toNat ∧
      ∃ (mn md xn xd : Int) (hm : Bool), slabIter axBv.toNat = (false, mn, md, hm, xn, xd) ∧
        nurbsSsiInSym mn 5000000 ∧ 1 ≤ md ∧ md ≤ 262144 ∧ nurbsSsiInSym xn 5000000 ∧
        1 ≤ xd ∧ xd ≤ 262144 ∧ mnBv = BitVec.ofInt 64 mn ∧ mdBv = BitVec.ofInt 64 md ∧
        xnBv = BitVec.ofInt 64 xn ∧ xdBv = BitVec.ofInt 64 xd ∧ hmBv = (if hm then 1#64 else 0#64))
  · intro J hJ; sym => fsteps_nogrp; ftactic =>
    exact hJ 3 _ _ ⟨rfl, by simp, by simp, 0, 1, 0, 1, false, rfl, by unfold nurbsSsiInSym; omega,
      by omega, by omega, by unfold nurbsSsiInSym; omega, by omega, by omega,
      rfl, rfl, rfl, rfl, rfl⟩
  rintro J fuel ⟨mnBv, mdBv, xnBv, xdBv, hmBv, axBv, ⟨⟩⟩ ml hIH ⟨rfl, haxLe, hfuel, minN, minD,
    maxN, maxD, hasMax, hIter, hMinNB, hMinD1, hMinD2, hMaxNB, hMaxD1, hMaxD2,
    rfl, rfl, rfl, rfl, rfl⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hax3 : axBv.toNat < 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      let ax := axBv.toNat; have hAxBv : axBv = BitVec.ofNat 64 ax := (nk_ofNat_toNat_eq axBv).symm
      apply wp_call_of_spec; apply hAxisBnd
      refine ⟨pm, 256, 16, ax, false, hpV, by decide, by decide, hax3, hAxBv, rfl, hPatchRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hAxisBnd
      refine ⟨pm, 256, 16, ax, true, hpV, by decide, by decide, hax3, hAxBv, rfl, hPatchRo, ?_⟩
      sym => fsteps_nogrp; ftactic =>
      let lo := nurbsSsiPatchAxisBound pm ax false; let hi := nurbsSsiPatchAxisBound pm ax true
      let oa := nurbsSsiRayO ray ax; let da := nurbsSsiRayD ray ax
      have hloB := nk_patchAxisBound_bound hpV hax3 (isMax := false)
      have hhiB := nk_patchAxisBound_bound hpV hax3 (isMax := true)
      have hoaB : nurbsSsiInSym oa 256 := by
        dsimp [oa]; unfold nurbsSsiRayO
        rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = 2) with h | h | h <;> simp [h, hox, hoy, hoz]
      have hdaB : nurbsSsiInSym da 256 := by
        dsimp [da]; unfold nurbsSsiRayD
        rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = 2) with h | h | h <;> simp [h, hdx, hdy, hdz]
      apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 oa)
      · intro _ _; rw [hAxBv]
        rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = 2) with hA | hA | hA <;>
          (rw [hA]; sym => fsteps; ftactic =>
            first | apply ns_wp_load64 hLOx | apply ns_wp_load64 hLOy | apply ns_wp_load64 hLOz
            sym => fsteps; ftactic => exact ⟨rfl, by simp [oa, nurbsSsiRayO, hA]⟩)
      rintro _ ⟨oaBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 da)
      · intro _ _; rw [hAxBv]
        rcases (by omega : ax = 0 ∨ ax = 1 ∨ ax = 2) with hA | hA | hA <;>
          (rw [hA]; sym => fsteps; ftactic =>
            first | apply ns_wp_load64 hLDx | apply ns_wp_load64 hLDy | apply ns_wp_load64 hLDz
            sym => fsteps; ftactic => exact ⟨rfl, by simp [da, nurbsSsiRayD, hA]⟩)
      rintro _ ⟨daBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      sym => fsteps_nogrp; ftactic =>
      apply ns_wp_load64 hLSc; sym => fsteps_nogrp; ftactic =>
      apply ns_wp_load64 hLSc; sym => fsteps_nogrp; ftactic =>
      let aLo := lo * ray.scaleDen - nurbsSsiAabbScale * oa
      let aHi := hi * ray.scaleDen - nurbsSsiAabbScale * oa
      have h1024 : (1024 : BitVec 64) = BitVec.ofInt 64 nurbsSsiAabbScale := rfl
      have hscS : nurbsSsiInSym ray.scaleDen 16 := by unfold nurbsSsiInSym; omega
      have haLoB : nurbsSsiInSym aLo 5000000 := by
        have h1 := nk_sym_mul (by decide : (0 : Int) ≤ 16) hloB hscS
        dsimp [aLo, lo, oa, ax] at hoaB ⊢; unfold nurbsSsiAabbScale
        unfold nurbsSsiInSym at h1 hoaB ⊢; omega
      have haHiB : nurbsSsiInSym aHi 5000000 := by
        have h1 := nk_sym_mul (by decide : (0 : Int) ≤ 16) hhiB hscS
        dsimp [aHi, hi, oa, ax] at hoaB ⊢; unfold nurbsSsiAabbScale
        unfold nurbsSsiInSym at h1 hoaB ⊢; omega
      have haLoI := ns_inI64_of_sym haLoB (by decide)
      have haHiI := ns_inI64_of_sym haHiB (by decide)
      have hdaI := ns_inI64_of_sym hdaB (by decide)
      rw [show BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm ax false) *
            BitVec.ofInt 64 ray.scaleDen - (1024 : BitVec 64) *
            BitVec.ofInt 64 oa = BitVec.ofInt 64 aLo by
            rw [h1024, ns_bv64_ofInt_mul, ns_bv64_ofInt_mul, ns_bv64_ofInt_sub],
          show BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm ax true) *
            BitVec.ofInt 64 ray.scaleDen - (1024 : BitVec 64) *
            BitVec.ofInt 64 oa = BitVec.ofInt 64 aHi by
            rw [h1024, ns_bv64_ofInt_mul, ns_bv64_ofInt_mul, ns_bv64_ofInt_sub]]
      apply nk_join (ts := [i64, i64, i64, i64, i64])
        (fun (mnBv, mdBv, xnBv, xdBv, hmBv, ()) ml => m = ml ∧
          ∃ (mn md xn xd : Int) (hm : Bool), slabIter (ax + 1) = (false, mn, md, hm, xn, xd) ∧
            nurbsSsiInSym mn 5000000 ∧ 1 ≤ md ∧ md ≤ 262144 ∧ nurbsSsiInSym xn 5000000 ∧
            1 ≤ xd ∧ xd ≤ 262144 ∧ mnBv = BitVec.ofInt 64 mn ∧ mdBv = BitVec.ofInt 64 md ∧
            xnBv = BitVec.ofInt 64 xn ∧ xdBv = BitVec.ofInt 64 xd ∧
            hmBv = (if hm then 1#64 else 0#64))
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hda0 := (ns_bv64_ofInt_eq_iff (b := 0) hdaI (by unfold NurbsSsiInI64; omega)).mp
              (by assumption)
            have hgt := nk_gt0_t haLoI (by assumption)
            dsimp only [da] at hda0; dsimp only [aLo, lo, oa] at hgt
            rw [nk_rayMisses_of_step_true hax3 (by
              change (nurbsSsiRaySlabStep ray pm ax (slabIter ax)).1 = true
              rw [hIter]; unfold nurbsSsiRaySlabStep
              simp only [Bool.false_eq_true, ↓reduceIte, hda0, hgt, true_or])] at hQ; exact hQ
        · ftactic =>
            have hda0 := (ns_bv64_ofInt_eq_iff (b := 0) hdaI (by unfold NurbsSsiInI64; omega)).mp
              (by assumption)
            have hlt := nk_lt0_t haHiI (by assumption)
            dsimp only [da] at hda0; dsimp only [aHi, hi, oa] at hlt
            rw [nk_rayMisses_of_step_true hax3 (by
              change (nurbsSsiRaySlabStep ray pm ax (slabIter ax)).1 = true
              rw [hIter]; unfold nurbsSsiRaySlabStep
              simp only [Bool.false_eq_true, ↓reduceIte, hda0, hlt, or_true])] at hQ; exact hQ
        · ftactic =>
            have hda0 := (ns_bv64_ofInt_eq_iff (b := 0) hdaI (by unfold NurbsSsiInI64; omega)).mp
              (by assumption)
            have hnor : ¬(0 < aLo ∨ aHi < 0) := by
              have := nk_gt0_f haLoI (by assumption); have := nk_lt0_f haHiI (by assumption); omega
            dsimp only [da] at hda0; dsimp only [aLo, aHi, lo, hi, oa] at hnor
            refine ⟨rfl, minN, minD, maxN, maxD, hasMax, ?_, hMinNB, hMinD1, hMinD2, hMaxNB, hMaxD1,
              hMaxD2, rfl, rfl, rfl, rfl, rfl⟩
            change nurbsSsiRaySlabStep ray pm ax (slabIter ax) = _
            rw [hIter]; unfold nurbsSsiRaySlabStep
            simp only [Bool.false_eq_true, ↓reduceIte, hda0, hnor]
        ftactic =>
        have hdaNe : da ≠ 0 := fun h =>
          (by assumption : BitVec.ofInt 64 da ≠ (0 : BitVec 64)) (by rw [h]; rfl)
        let cLo := if 0 < da then aLo else -aHi; let cHi := if 0 < da then aHi else -aLo
        let cD := if 0 < da then nurbsSsiAabbScale * da else -(nurbsSsiAabbScale * da)
        have hcLoB : nurbsSsiInSym cLo 5000000 := by
          dsimp [cLo]; unfold nurbsSsiInSym at haLoB haHiB ⊢; split <;> omega
        have hcHiB : nurbsSsiInSym cHi 5000000 := by
          dsimp [cHi]; unfold nurbsSsiInSym at haLoB haHiB ⊢; split <;> omega
        have hcDB : 1 ≤ cD ∧ cD ≤ 262144 := by
          dsimp [cD]; unfold nurbsSsiAabbScale; unfold nurbsSsiInSym at hdaB; split <;> omega
        have hcHiI := ns_inI64_of_sym hcHiB (by decide)
        apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 cLo)
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by simp [cLo, nk_gt0_t hdaI (by assumption)]⟩
          · ftactic => exact ⟨rfl, by rw [nk_neg_ofInt]; simp [cLo, nk_gt0_f hdaI (by assumption)]⟩
        rintro _ ⟨cLoBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 cHi)
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by simp [cHi, nk_gt0_t hdaI (by assumption)]⟩
          · ftactic => exact ⟨rfl, by rw [nk_neg_ofInt]; simp [cHi, nk_gt0_f hdaI (by assumption)]⟩
        rintro _ ⟨cHiBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 cD)
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic => exact ⟨rfl, by
              rw [h1024, ns_bv64_ofInt_mul]; simp [cD, nk_gt0_t hdaI (by assumption)]⟩
          · ftactic => exact ⟨rfl, by
              rw [h1024, ns_bv64_ofInt_mul, nk_neg_ofInt]; simp [cD, nk_gt0_f hdaI (by assumption)]⟩
        rintro _ ⟨cDBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hle := nk_le0_t hcHiI (by assumption)
            dsimp only [da] at hdaNe; dsimp only [cHi, aHi, aLo, hi, lo, oa, da] at hle
            rw [nk_rayMisses_of_step_true hax3 (by
              change (nurbsSsiRaySlabStep ray pm ax (slabIter ax)).1 = true
              rw [hIter]; unfold nurbsSsiRaySlabStep
              simp only [Bool.false_eq_true, ↓reduceIte, hdaNe, hle])] at hQ; exact hQ
        ftactic =>
        have hgt0 := nk_le0_f hcHiI (by assumption)
        have hMinDS : nurbsSsiInSym minD 262144 := by unfold nurbsSsiInSym; omega
        have hMaxDS : nurbsSsiInSym maxD 262144 := by unfold nurbsSsiInSym; omega
        have hcDS : nurbsSsiInSym cD 262144 := by unfold nurbsSsiInSym; omega
        let minN' := if minN * cD < cLo * minD then cLo else minN
        let minD' := if minN * cD < cLo * minD then cD else minD
        let hasMax' := if !hasMax ∨ cHi * maxD < maxN * cD then true else hasMax
        let maxN' := if !hasMax ∨ cHi * maxD < maxN * cD then cHi else maxN
        let maxD' := if !hasMax ∨ cHi * maxD < maxN * cD then cD else maxD
        apply nk_join (ts := [i64, i64]) (fun (nBv, dBv, ()) ml =>
          m = ml ∧ nBv = BitVec.ofInt 64 minN' ∧ dBv = BitVec.ofInt 64 minD')
        · intro _ _
          have hCmp := nk_slt_mul_iff (by decide) (by decide) (by decide) (by decide)
            hMinNB hcDS hcLoB hMinDS
          sym =>
          fsteps_nogrp
          · ftactic =>
              have h := of_decide_eq_true (hCmp ▸ (by assumption : BitVec.slt _ _ = true))
              exact ⟨rfl, by simp [minN', h], by simp [minD', h]⟩
          · ftactic =>
              have h := of_decide_eq_false (hCmp ▸ (by assumption : BitVec.slt _ _ = false))
              exact ⟨rfl, by simp [minN', h], by simp [minD', h]⟩
        rintro _ ⟨nBv, dBv, ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩
        apply nk_join (ts := [i64, i64, i64]) (fun (xnBv, xdBv, hmBv, ()) ml => m = ml ∧
          xnBv = BitVec.ofInt 64 maxN' ∧ xdBv = BitVec.ofInt 64 maxD' ∧
          hmBv = (if hasMax' then 1#64 else 0#64))
        · intro _ _; cases hasMax with
          | false => sym => fsteps; ftactic =>
            exact ⟨rfl, by simp [maxN'], by simp [maxD'], by simp [hasMax']⟩
          | true =>
            have hCmp := nk_slt_mul_iff (by decide) (by decide) (by decide) (by decide)
              hcHiB hMaxDS hMaxNB hcDS
            sym =>
            fsteps
            · ftactic =>
                have h := of_decide_eq_true (hCmp ▸ (by assumption : BitVec.slt _ _ = true))
                exact ⟨rfl, by simp [maxN', h], by simp [maxD', h], by simp [hasMax']⟩
            · ftactic =>
                have h := of_decide_eq_false (hCmp ▸ (by assumption : BitVec.slt _ _ = false))
                exact ⟨rfl, by simp [maxN', h], by simp [maxD', h], by simp [hasMax']⟩
        rintro _ ⟨xnBv, xdBv, hmBv, ⟨⟩⟩ _ ⟨rfl, rfl, rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
        refine ⟨rfl, minN', minD', maxN', maxD', hasMax', ?_,
          by dsimp [minN']; split <;> assumption, by dsimp [minD']; split <;> omega,
          by dsimp [minD']; split <;> omega, by dsimp [maxN']; split <;> assumption,
          by dsimp [maxD']; split <;> omega, by dsimp [maxD']; split <;> omega,
          rfl, rfl, rfl, rfl, rfl⟩
        change nurbsSsiRaySlabStep ray pm ax (slabIter ax) = _
        rw [hIter]; unfold nurbsSsiRaySlabStep
        dsimp only [da] at hdaNe; dsimp only [cHi, aHi, aLo, hi, lo, oa, da] at hgt0
        simp only [Bool.false_eq_true, ↓reduceIte, hdaNe, hgt0]
        dsimp [minN', minD', hasMax', maxN', maxD', cLo, cHi, cD, aLo, aHi, lo, hi, oa, da]
        split <;> split <;> split <;> rfl
      rintro _ ⟨mnBv, mdBv, xnBv, xdBv, hmBv, ⟨⟩⟩ _ ⟨rfl, mn, md, xn, xd, hm, hIt1, h1, h2, h3, h4,
        h5, h6, rfl, rfl, rfl, rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
      have hax1 := nk_add1_toNat (x := axBv) (by omega)
      exact hIH (3 - (ax + 1)) _ _ (by omega) ⟨rfl, by rw [hax1]; omega, by rw [hax1],
        mn, md, xn, xd, hm, by rw [hax1]; exact hIt1,
        h1, h2, h3, h4, h5, h6, rfl, rfl, rfl, rfl, rfl⟩
  · ftactic =>
      have hax3 : axBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      rw [hax3] at hIter; cases hasMax
      · exact absurd rfl (by assumption)
      · have hCmp := nk_slt_mul_iff (by decide) (by decide) (by decide) (by decide)
          hMaxNB (show nurbsSsiInSym minD 262144 by unfold nurbsSsiInSym; omega)
          hMinNB (show nurbsSsiInSym maxD 262144 by unfold nurbsSsiInSym; omega)
        have h := of_decide_eq_true (hCmp ▸ (by assumption : BitVec.slt _ _ = true))
        have hMissEq : nurbsSsiRayMissesAabb ray pm = true := by
          unfold nurbsSsiRayMissesAabb; change (let (missed, mn, md, hm, xn, xd) := slabIter 3
            decide (missed = true ∨ (hm = true ∧ xn * md < mn * xd))) = _; rw [hIter]; simp [h]
        rw [hMissEq] at hQ; exact hQ
  · ftactic =>
      have hax3 : axBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      rw [hax3] at hIter; cases hasMax
      · exact absurd rfl (by assumption)
      · have hCmp := nk_slt_mul_iff (by decide) (by decide) (by decide) (by decide)
          hMaxNB (show nurbsSsiInSym minD 262144 by unfold nurbsSsiInSym; omega)
          hMinNB (show nurbsSsiInSym maxD 262144 by unfold nurbsSsiInSym; omega)
        have h := of_decide_eq_false (hCmp ▸ (by assumption : BitVec.slt _ _ = false))
        have hMissEq : nurbsSsiRayMissesAabb ray pm = false := by
          unfold nurbsSsiRayMissesAabb; change (let (missed, mn, md, hm, xn, xd) := slabIter 3
            decide (missed = true ∨ (hm = true ∧ xn * md < mn * xd))) = _; rw [hIter]; simp [h]
        rw [hMissEq] at hQ; exact hQ
  · ftactic =>
      have hax3 : axBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      rw [hax3] at hIter; cases hasMax
      · have hMissEq : nurbsSsiRayMissesAabb ray pm = false := by
          unfold nurbsSsiRayMissesAabb; change (let (missed, mn, md, hm, xn, xd) := slabIter 3
            decide (missed = true ∨ (hm = true ∧ xn * md < mn * xd))) = _; rw [hIter]; simp
        rw [hMissEq] at hQ; exact hQ
      · exact absurd (by assumption : (1#64 : BitVec 64) = 0#64) (by decide)

/-! ## 37. **[EXPORT 7]** `brep_nurbs_ray_patch_krawczyk_cert` -/
private noncomputable def nkMa (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r c : Nat) : Int :=
  let lo := nurbsSsiKrawczykMEntry ray pm box hint r c false
  let hi := nurbsSsiKrawczykMEntry ray pm box hint r c true
  let a0 := if lo < 0 then -lo else lo; let a1 := if hi < 0 then -hi else hi
  if a1 ≤ a0 then a0 else a1
private noncomputable def nkColStep (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r c : Nat)
    (st : Bool × Int × Int) : Bool × Int × Int :=
  let (ai, rs, mr) := st; let sm := nurbsSsiBernScale * hint.yDen; let m := nkMa ray pm box hint r c
  let ru := box.uHi - nurbsSsiFloorDiv (box.uLo + box.uHi) 2
  let rv := box.vHi - nurbsSsiFloorDiv (box.vLo + box.vHi) 2
  let rt := box.tHi - nurbsSsiFloorDiv (box.tLo + box.tHi) 2
  let rc := if c = 0 then ru else if c = 1 then rv else rt
  (decide (ai = true ∧ m < sm), rs + m, if m < sm then mr + m * rc else mr)
private noncomputable def nkRowStep (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r : Nat) (acc : Int × Bool) :
    Int × Bool :=
  let (normInf, allIn) := acc; let sm := nurbsSsiBernScale * hint.yDen
  let um := nurbsSsiFloorDiv (box.uLo + box.uHi) 2
  let vm := nurbsSsiFloorDiv (box.vLo + box.vHi) 2
  let tm := nurbsSsiFloorDiv (box.tLo + box.tHi) 2
  let ma0 := nkMa ray pm box hint r 0; let ma1 := nkMa ray pm box hint r 1
  let ma2 := nkMa ray pm box hint r 2; let rowSum := ma0 + ma1 + ma2
  let ok0 := allIn ∧ ma0 < sm ∧ ma1 < sm ∧ ma2 < sm ∧ rowSum < sm
  let mRad := (if ma0 < sm then ma0 * (box.uHi - um) else 0) +
    (if ma1 < sm then ma1 * (box.vHi - vm) else 0) +
    (if ma2 < sm then ma2 * (box.tHi - tm) else 0)
  let ok1 := if !ok0 then false else
    let yfLo := nurbsSsiKrawczykYfEntry ray pm box hint r false
    let yfHi := nurbsSsiKrawczykYfEntry ray pm box hint r true; let lim := 16 * sm
    let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
    let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
    let mI := if r = 0 then um else if r = 1 then vm else tm
    if yfLo < -lim ∨ lim < yfLo ∨ yfHi < -lim ∨ lim < yfHi then false
    else yfHi * box.boxDen + mRad < (mI - loI) * sm ∧ (-yfLo) * box.boxDen + mRad < (hiI - mI) * sm
  (if normInf < rowSum then rowSum else normInf, ok1)
private noncomputable def nkColIter (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r : Nat) (allIn0 : Bool) :
    Nat → Bool × Int × Int
  | 0 => (allIn0, 0, 0)
  | c + 1 => nkColStep ray pm box hint r c (nkColIter ray pm box hint r allIn0 c)
private noncomputable def nkRowIter (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) : Nat → Int × Bool
  | 0 => (0, true)
  | r + 1 => nkRowStep ray pm box hint r (nkRowIter ray pm box hint r)
private theorem nk_rayKrawczyk_row_eq (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel)
    (hNoMiss : nurbsSsiRayMissesAabb ray pm = false) (hDetNe : nurbsSsiHintDet hint ≠ 0) :
    let sm := nurbsSsiBernScale * hint.yDen
    let (normInf, allIn) := nkRowIter ray pm box hint 3
    nurbsSsiRayKrawczyk ray pm box hint =
      if allIn ∧ normInf < sm then ⟨nurbsSsiRayUniqueHit, normInf, sm, nurbsSsiHintDet hint⟩
      else ⟨nurbsSsiRayIndet, normInf, sm, nurbsSsiHintDet hint⟩ := by
  unfold nurbsSsiRayKrawczyk; dsimp only
  simp only [hNoMiss, Bool.false_eq_true, ↓reduceIte, hDetNe]; rfl
private theorem nk_col3_eq (ray : NurbsSsiRayModel) (pm : NurbsSsiPatchModel)
    (box : NurbsSsiRayBoxModel) (hint : NurbsSsiHintModel) (r : Nat) (allIn0 : Bool) :
    let sm := nurbsSsiBernScale * hint.yDen
    let st3 := nkColIter ray pm box hint r allIn0 3
    st3.2.1 = nkMa ray pm box hint r 0 + nkMa ray pm box hint r 1 + nkMa ray pm box hint r 2 ∧
    st3.2.2 = (if nkMa ray pm box hint r 0 < sm then
        nkMa ray pm box hint r 0 * (box.uHi - nurbsSsiFloorDiv (box.uLo + box.uHi) 2) else 0) +
      (if nkMa ray pm box hint r 1 < sm then
        nkMa ray pm box hint r 1 * (box.vHi - nurbsSsiFloorDiv (box.vLo + box.vHi) 2) else 0) +
      (if nkMa ray pm box hint r 2 < sm then
        nkMa ray pm box hint r 2 * (box.tHi - nurbsSsiFloorDiv (box.tLo + box.tHi) 2) else 0) ∧
    st3.1 = decide (allIn0 = true ∧ nkMa ray pm box hint r 0 < sm ∧
      nkMa ray pm box hint r 1 < sm ∧ nkMa ray pm box hint r 2 < sm) := by
  dsimp only [nkColIter, nkColStep]; refine ⟨by omega, ?_, ?_⟩
  · simp only [show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; split <;> split <;> split <;> omega
  · cases allIn0 <;> by_cases h0 : nkMa ray pm box hint r 0 < nurbsSsiBernScale * hint.yDen <;>
      by_cases h1 : nkMa ray pm box hint r 1 < nurbsSsiBernScale * hint.yDen <;>
      by_cases h2 : nkMa ray pm box hint r 2 < nurbsSsiBernScale * hint.yDen <;> simp [h0, h1, h2]
private theorem nk_box_mids {ray : NurbsSsiRayModel} {box : NurbsSsiRayBoxModel}
    {hint : NurbsSsiHintModel} (hrV : NurbsSsiRayInputsValid ray box hint) :
    (box.uLo ≤ nurbsSsiFloorDiv (box.uLo + box.uHi) 2 ∧
     nurbsSsiFloorDiv (box.uLo + box.uHi) 2 ≤ box.uHi) ∧
    (box.vLo ≤ nurbsSsiFloorDiv (box.vLo + box.vHi) 2 ∧
     nurbsSsiFloorDiv (box.vLo + box.vHi) 2 ≤ box.vHi) ∧
    (box.tLo ≤ nurbsSsiFloorDiv (box.tLo + box.tHi) 2 ∧
     nurbsSsiFloorDiv (box.tLo + box.tHi) 2 ≤ box.tHi) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, huLt, _, _, hvLt, _, _, htLt, _, _, _, _, _⟩ := hrV
  exact ⟨nk_floorDiv_range (by decide) (by omega) (by omega),
    nk_floorDiv_range (by decide) (by omega) (by omega),
    nk_floorDiv_range (by decide) (by omega) (by omega)⟩
private theorem nk_mrad_step {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {r c : Nat} {ai : Bool} {rs mr : Int}
    (hrV : NurbsSsiRayInputsValid ray box hint)
    (hmr0 : 0 ≤ mr) (hmrB : mr ≤ (c : Int) * 280000000000) :
    let st' := nkColStep ray pm box hint r c (ai, rs, mr)
    0 ≤ st'.2.2 ∧ st'.2.2 ≤ ((c + 1 : Nat) : Int) * 280000000000 := by
  have ⟨hum, hvm, htm⟩ := nk_box_mids hrV
  have ⟨_, _, _, _, _, _, _, _, _, hbd1, hbd1024, hu0, huLt, huBd, hv0, hvLt, hvBd,
    ht0, htLt, htBd, _, hyD1, hyD1024, _⟩ := hrV
  have hma0 : 0 ≤ nkMa ray pm box hint r c := by
    unfold nkMa; dsimp only; split <;> split <;> split <;> omega
  dsimp only [nkColStep]; split
  · rename_i hlt
    have hrcB : 0 ≤ (if c = 0 then box.uHi - nurbsSsiFloorDiv (box.uLo + box.uHi) 2
        else if c = 1 then box.vHi - nurbsSsiFloorDiv (box.vLo + box.vHi) 2
        else box.tHi - nurbsSsiFloorDiv (box.tLo + box.tHi) 2) ∧
        (if c = 0 then box.uHi - nurbsSsiFloorDiv (box.uLo + box.uHi) 2
        else if c = 1 then box.vHi - nurbsSsiFloorDiv (box.vLo + box.vHi) 2
        else box.tHi - nurbsSsiFloorDiv (box.tLo + box.tHi) 2) ≤ 16384 := by
      by_cases h0 : c = 0
      · simp only [h0, ↓reduceIte]; omega
      · by_cases h1 : c = 1 <;> simp only [h0, h1, ↓reduceIte] <;> omega
    have h1 := Int.mul_nonneg hma0 hrcB.1
    have h2 := Int.mul_le_mul (show nkMa ray pm box hint r c ≤ 16777216 by
      unfold nurbsSsiBernScale at hlt; omega) hrcB.2 hrcB.1 (by decide)
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
  · simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
private theorem nk_a01_ma_bounds {lo hi : Int}
    (hlo : nurbsSsiInSym lo 8000000000000000) (hhi : nurbsSsiInSym hi 8000000000000000) :
    let a0 := if lo < 0 then -lo else lo; let a1 := if hi < 0 then -hi else hi
    let m := if a1 ≤ a0 then a0 else a1
    NurbsSsiInI64 lo ∧ NurbsSsiInI64 hi ∧ NurbsSsiInI64 a0 ∧ NurbsSsiInI64 a1 ∧
    0 ≤ m ∧ m ≤ 8000000000000000 ∧ NurbsSsiInI64 m := by
  dsimp only; unfold NurbsSsiInI64; unfold nurbsSsiInSym at hlo hhi
  refine ⟨by omega, by omega, by split <;> omega, by split <;> omega, ?_, ?_, ?_⟩ <;>
    split <;> split <;> split <;> omega
private theorem nk_lhs_rhs_i64 {ray : NurbsSsiRayModel} {box : NurbsSsiRayBoxModel}
    {hint : NurbsSsiHintModel} {r : Nat} {yfLo yfHi mRad : Int}
    (hrV : NurbsSsiRayInputsValid ray box hint) (hr3 : r < 3)
    (hmr0 : 0 ≤ mRad) (hmrB : mRad ≤ 3 * 280000000000)
    (hIn : -(16 * (nurbsSsiBernScale * hint.yDen)) ≤ yfLo ∧
           yfLo ≤ 16 * (nurbsSsiBernScale * hint.yDen) ∧
           -(16 * (nurbsSsiBernScale * hint.yDen)) ≤ yfHi ∧
           yfHi ≤ 16 * (nurbsSsiBernScale * hint.yDen)) :
    let sm := nurbsSsiBernScale * hint.yDen
    let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
    let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
    let mI := if r = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2
              else if r = 1 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2
              else nurbsSsiFloorDiv (box.tLo + box.tHi) 2
    NurbsSsiInI64 ((mI - loI) * sm) ∧ NurbsSsiInI64 (yfHi * box.boxDen + mRad) ∧
    NurbsSsiInI64 ((hiI - mI) * sm) ∧ NurbsSsiInI64 ((-yfLo) * box.boxDen + mRad) := by
  have ⟨hum, hvm, htm⟩ := nk_box_mids hrV
  have ⟨_, _, _, _, _, _, _, _, _, hbd1, hbd1024, hu0, huLt, huBd, hv0, hvLt, hvBd,
    ht0, htLt, htBd, _, hyD1, hyD1024, _⟩ := hrV
  have hsmS : nurbsSsiInSym (nurbsSsiBernScale * hint.yDen) 16777216 := by
    unfold nurbsSsiInSym nurbsSsiBernScale; omega
  have hbdS : nurbsSsiInSym box.boxDen 1024 := by unfold nurbsSsiInSym; omega
  have hp1 := nk_sym_mul (by decide) (show nurbsSsiInSym yfHi 268435456 by
    unfold nurbsSsiInSym; unfold nurbsSsiBernScale at hIn; omega) hbdS
  have hp2 := nk_sym_mul (by decide) (show nurbsSsiInSym (-yfLo) 268435456 by
    unfold nurbsSsiInSym; unfold nurbsSsiBernScale at hIn; omega) hbdS
  dsimp only
  let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
  let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
  let mI := if r = 0 then nurbsSsiFloorDiv (box.uLo + box.uHi) 2
            else if r = 1 then nurbsSsiFloorDiv (box.vLo + box.vHi) 2
            else nurbsSsiFloorDiv (box.tLo + box.tHi) 2
  have hd1 : nurbsSsiInSym (mI - loI) 16384 := by
    dsimp [mI, loI]; unfold nurbsSsiInSym
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp <;> omega
  have hd2 : nurbsSsiInSym (hiI - mI) 16384 := by
    dsimp [hiI, mI]; unfold nurbsSsiInSym
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp <;> omega
  exact ⟨ns_inI64_of_sym (nk_sym_mul (by decide) hd1 hsmS) (by decide),
    by unfold NurbsSsiInI64; unfold nurbsSsiInSym at hp1; omega,
    ns_inI64_of_sym (nk_sym_mul (by decide) hd2 hsmS) (by decide),
    by unfold NurbsSsiInI64; unfold nurbsSsiInSym at hp2; omega⟩
private theorem nk_sle_sub_mul_add {a b s y d mr : Int}
    (hL : NurbsSsiInI64 ((a - b) * s)) (hR : NurbsSsiInI64 (y * d + mr)) :
    BitVec.sle ((BitVec.ofInt 64 a - BitVec.ofInt 64 b) * BitVec.ofInt 64 s)
      (BitVec.ofInt 64 y * BitVec.ofInt 64 d + BitVec.ofInt 64 mr) =
    decide ((a - b) * s ≤ y * d + mr) := by
  rw [ns_bv64_ofInt_sub, ns_bv64_ofInt_mul, ns_bv64_ofInt_mul, ns_bv64_ofInt_add,
      ns_bv64_sle_iff hL hR]
private theorem nk_sle_sub_mul_neg_add {a b s y d mr : Int}
    (hL : NurbsSsiInI64 ((a - b) * s)) (hR : NurbsSsiInI64 ((-y) * d + mr)) :
    BitVec.sle ((BitVec.ofInt 64 a - BitVec.ofInt 64 b) * BitVec.ofInt 64 s)
      (((0 : BitVec 64) - BitVec.ofInt 64 y) * BitVec.ofInt 64 d + BitVec.ofInt 64 mr) =
    decide ((a - b) * s ≤ (-y) * d + mr) := by
  rw [nk_neg_ofInt, ns_bv64_ofInt_sub, ns_bv64_ofInt_mul, ns_bv64_ofInt_mul, ns_bv64_ofInt_add,
      ns_bv64_sle_iff hL hR]
private theorem nk_mk_rayOutAt {outPtr : BitVec 64} {o : NurbsSsiRayOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSt : o.status < 2 ^ 64) (hNn : NurbsSsiInI64 o.normNum)
    (hNd : NurbsSsiInI64 o.normDen) (hDy : NurbsSsiInI64 o.detY)
    (h : (cell64 outPtr (BitVec.ofNat 64 o.status) ⋆
          cell64 (outPtr + 8#64) (BitVec.ofInt 64 o.normNum) ⋆
          cell64 (outPtr + 16#64) (BitVec.ofInt 64 o.normDen) ⋆
          cell64 (outPtr + 24#64) (BitVec.ofInt 64 o.detY) ⋆ R) m) :
    (NurbsSsiRayOutAt outPtr o ⋆ R) m :=
  ns_sep_weaken_l (by fperm h : ((cell64 _ _ ⋆ cell64 _ _ ⋆ cell64 _ _ ⋆ cell64 _ _) ⋆ R) m)
    fun _ hc => ⟨hSt, hNn, hNd, hDy, hc⟩
private theorem nk_krawczyk_col_addr {rowBv colBv : BitVec 64}
    (hrow : rowBv.toNat < 3) (hcol : colBv.toNat < 3) :
    (rowBv <<< (3 : Nat)) + (colBv <<< (1 : Nat)) =
      BitVec.ofNat 64 (rowBv.toNat * 8 + colBv.toNat * 2 + 0) ∧
    (rowBv <<< (3 : Nat)) + (colBv <<< (1 : Nat)) + (1 : BitVec 64) =
      BitVec.ofNat 64 (rowBv.toNat * 8 + colBv.toNat * 2 + 1) := by
  have h1 : (rowBv <<< (3 : Nat)) + (colBv <<< (1 : Nat)) =
      BitVec.ofNat 64 (rowBv.toNat * 8 + colBv.toNat * 2 + 0) := by
    rw [← nk_ofNat_toNat_eq rowBv, ← nk_ofNat_toNat_eq colBv,
        nk_shl_ofNat (by omega) (by decide), nk_shl_ofNat (by omega) (by decide), nk_add_ofNat,
        ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega)]; rfl
  refine ⟨h1, ?_⟩
  rw [h1, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, nk_add_ofNat]
private theorem nk_krawczyk_yf_addr {rowBv : BitVec 64} (hrow : rowBv.toNat < 3) :
    rowBv <<< (1 : Nat) = BitVec.ofNat 64 (rowBv.toNat * 2 + 0) ∧
    (rowBv <<< (1 : Nat)) + (1 : BitVec 64) = BitVec.ofNat 64 (rowBv.toNat * 2 + 1) := by
  have h1 : rowBv <<< (1 : Nat) = BitVec.ofNat 64 (rowBv.toNat * 2 + 0) := by
    rw [← nk_ofNat_toNat_eq rowBv, nk_shl_ofNat (by omega) (by decide),
        ns_bv64_ofNat_toNat (by omega)]; rfl
  refine ⟨h1, ?_⟩
  rw [h1, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, nk_add_ofNat]
private theorem nk_det_bv_eq (hint : NurbsSsiHintModel) :
    BitVec.ofInt 64 (nurbsSsiHintAt hint 0) *
      (BitVec.ofInt 64 (nurbsSsiHintAt hint 4) * BitVec.ofInt 64 (nurbsSsiHintAt hint 8) -
       BitVec.ofInt 64 (nurbsSsiHintAt hint 5) * BitVec.ofInt 64 (nurbsSsiHintAt hint 7)) -
    BitVec.ofInt 64 (nurbsSsiHintAt hint 1) *
      (BitVec.ofInt 64 (nurbsSsiHintAt hint 3) * BitVec.ofInt 64 (nurbsSsiHintAt hint 8) -
       BitVec.ofInt 64 (nurbsSsiHintAt hint 5) * BitVec.ofInt 64 (nurbsSsiHintAt hint 6)) +
    BitVec.ofInt 64 (nurbsSsiHintAt hint 2) *
      (BitVec.ofInt 64 (nurbsSsiHintAt hint 3) * BitVec.ofInt 64 (nurbsSsiHintAt hint 7) -
       BitVec.ofInt 64 (nurbsSsiHintAt hint 4) * BitVec.ofInt 64 (nurbsSsiHintAt hint 6)) =
    BitVec.ofInt 64 (nurbsSsiHintDet hint) := by
  simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_sub, ns_bv64_ofInt_add]; rfl
private theorem nk_ldY {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {hPtr : BitVec 64} {hint : NurbsSsiHintModel} (k : Nat) (hk : k < 9)
    (hH : NurbsSsiHintRoAt hPtr hint m) {aArg : Arg Val i64} {k' : BitVec 64 → Expr Val Cont rs}
    (heq : aArg.val = hPtr + BitVec.ofNat 64 (8 * k))
    (hNext : wp Γ Q X (k' (BitVec.ofInt 64 (nurbsSsiHintAt hint k))) m) :
    wp Γ Q X (Expr.load i64 aArg k') m := nk_wp_load64_eq (hH.2.2.2 k hk).2 heq hNext
private theorem nk_inLim_of_false {yL yH lim : Int}
    (hYL : NurbsSsiInI64 yL) (hYH : NurbsSsiInI64 yH)
    (hL : NurbsSsiInI64 lim) (hNL : NurbsSsiInI64 (-lim))
    (h1 : BitVec.slt (BitVec.ofInt 64 yL) (0 - BitVec.ofInt 64 lim) = false)
    (h2 : BitVec.slt (BitVec.ofInt 64 lim) (BitVec.ofInt 64 yL) = false)
    (h3 : BitVec.slt (BitVec.ofInt 64 yH) (0 - BitVec.ofInt 64 lim) = false)
    (h4 : BitVec.slt (BitVec.ofInt 64 lim) (BitVec.ofInt 64 yH) = false) :
    -lim ≤ yL ∧ yL ≤ lim ∧ -lim ≤ yH ∧ yH ≤ lim := by
  rw [nk_neg_ofInt] at h1 h3
  have := nk_slt_f hYL hNL h1; have := nk_slt_f hL hYL h2
  have := nk_slt_f hYH hNL h3; have := nk_slt_f hL hYH h4; omega
private theorem nk_ok0_of_lt {allIn0 : Bool} {m0 m1 m2 rs sm : Int} (hlt : rs < sm) :
    (if decide (allIn0 = true ∧ m0 < sm ∧ m1 < sm ∧ m2 < sm) then 1#64 else 0#64) =
    (if decide (allIn0 = true ∧ m0 < sm ∧ m1 < sm ∧ m2 < sm ∧ rs < sm) then 1#64 else 0#64) := by
  cases allIn0 <;> by_cases h0 : m0 < sm <;> by_cases h1 : m1 < sm <;>
    by_cases h2 : m2 < sm <;> simp [h0, h1, h2, hlt]

private theorem nk_abs_neg {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.slt (BitVec.ofInt 64 v) 0 = true) :
    (0 : BitVec 64) - BitVec.ofInt 64 v = BitVec.ofInt 64 (if v < 0 then -v else v) := by
  rw [nk_neg_ofInt, ite_eq_left (nk_lt0_t hv h)]
private theorem nk_abs_pos {v : Int} (hv : NurbsSsiInI64 v)
    (h : BitVec.slt (BitVec.ofInt 64 v) 0 = false) :
    BitVec.ofInt 64 v = BitVec.ofInt 64 (if v < 0 then -v else v) := by
  rw [ite_eq_right (nk_lt0_f hv h)]
private theorem nk_lim_i64 {yDen : Int} (h1 : 1 ≤ yDen) (h2 : yDen ≤ 1024) :
    NurbsSsiInI64 (16 * (nurbsSsiBernScale * yDen)) ∧
    NurbsSsiInI64 (-(16 * (nurbsSsiBernScale * yDen))) := by
  unfold NurbsSsiInI64 nurbsSsiBernScale; omega
private theorem nk_out_unpack {outPtr : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (NurbsSsiRayOutSlot outPtr ⋆ R) m) :
    ∃ v0 v1 v2 v3,
      (cell64 outPtr v0 ⋆ (cell64 (outPtr + 8#64) v1 ⋆
        (cell64 (outPtr + 16#64) v2 ⋆ (cell64 (outPtr + 24#64) v3 ⋆ R)))) m := by
  obtain ⟨v0, v1, v2, v3, h4⟩ := ns_word64Slots_unpack4 hm
  exact ⟨v0, v1, v2, v3, by fperm h4⟩
private theorem nk_out_s1 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ R)))) m) : (B ⋆ (A ⋆ (C ⋆ (D ⋆ R)))) m := by fperm h
private theorem nk_out_s2 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ (C ⋆ (D ⋆ R)))) m) : (C ⋆ (A ⋆ (B ⋆ (D ⋆ R)))) m := by fperm h
private theorem nk_out_s3 {A B C D R : Mem 64 → Prop} {m : Mem 64}
    (h : (C ⋆ (A ⋆ (B ⋆ (D ⋆ R)))) m) : (D ⋆ (A ⋆ (B ⋆ (C ⋆ R)))) m := by fperm h
private theorem nk_out_pack {outPtr : BitVec 64} {o : NurbsSsiRayOutModel}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hSt : o.status < 2 ^ 64) (hNn : NurbsSsiInI64 o.normNum)
    (hNd : NurbsSsiInI64 o.normDen) (hDy : NurbsSsiInI64 o.detY)
    (h : (cell64 (outPtr + 24#64) (BitVec.ofInt 64 o.detY) ⋆
      (cell64 outPtr (BitVec.ofNat 64 o.status) ⋆
        (cell64 (outPtr + 8#64) (BitVec.ofInt 64 o.normNum) ⋆
          (cell64 (outPtr + 16#64) (BitVec.ofInt 64 o.normDen) ⋆ R)))) m) :
    (NurbsSsiRayOutAt outPtr o ⋆ R) m :=
  nk_mk_rayOutAt hSt hNn hNd hDy (by fperm h)
private theorem nk_not_outLim {yL yH lim : Int}
    (h : -lim ≤ yL ∧ yL ≤ lim ∧ -lim ≤ yH ∧ yH ≤ lim) :
    ¬(yL < -lim ∨ lim < yL ∨ yH < -lim ∨ lim < yH) := by omega
private theorem nk_aG_f1 {a b : Prop} [Decidable a] [Decidable b] (h : ¬a) :
    (0#64 : BitVec 64) = if decide (a ∧ b) then 1#64 else 0#64 := by simp [h]
private theorem nk_aG_f2 {a b : Prop} [Decidable a] [Decidable b] (h : ¬b) :
    (0#64 : BitVec 64) = if decide (a ∧ b) then 1#64 else 0#64 := by simp [h]
private theorem nk_aG_t {a b : Prop} [Decidable a] [Decidable b] (ha : a) (hb : b) :
    (1#64 : BitVec 64) = if decide (a ∧ b) then 1#64 else 0#64 := by simp [ha, hb]
private theorem nk_ray_prelude_bounds {ray : NurbsSsiRayModel} {box : NurbsSsiRayBoxModel}
    {hint : NurbsSsiHintModel} (hr : NurbsSsiRayInputsValid ray box hint) :
    let sm := nurbsSsiBernScale * hint.yDen
    NurbsSsiInI64 (nurbsSsiHintDet hint) ∧ NurbsSsiInI64 sm ∧
    nurbsSsiInSym (box.uLo + box.uHi) (2 ^ 61) ∧ nurbsSsiInSym (box.vLo + box.vHi) (2 ^ 61) ∧
    nurbsSsiInSym (box.tLo + box.tHi) (2 ^ 61) ∧
    NurbsSsiInI64 (16 * sm) ∧ NurbsSsiInI64 (-(16 * sm)) := by
  have ⟨_, _, _, _, _, _, _, _, _, hbd1, hbd1024, hu0, huLt, huBd, hv0, hvLt, hvBd,
    ht0, htLt, htBd, _, hyD1, hyD1024, hyAll⟩ := hr
  refine ⟨ns_inI64_of_sym (nk_hintDet_bound hyAll) (by decide),
    by unfold NurbsSsiInI64 nurbsSsiBernScale; omega,
    by unfold nurbsSsiInSym; omega, by unfold nurbsSsiInSym; omega, by unfold nurbsSsiInSym; omega,
    nk_lim_i64 hyD1 hyD1024⟩
private theorem nk_cert_null_wp (Γ : Env) {rPtr pPtr bPtr hPtr outPtr : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hNull : rPtr = 0#64 ∨ pPtr = 0#64 ∨ bPtr = 0#64 ∨ hPtr = 0#64 ∨ outPtr = 0#64)
    (hQ : Q (0#64, ()) m) :
    Func.wp Γ brep_nurbs_ray_patch_krawczyk_cert.body
      (rPtr, pPtr, bPtr, hPtr, outPtr, ()) m Q X := by
  dsimp only [brep_nurbs_ray_patch_krawczyk_cert, Func.wp, brep_nurbs_ray_patch_krawczyk_cert_body]
  rcases hNull with rfl | rfl | rfl | rfl | rfl <;>
    (sym => fsteps_nogrp; all_goals ftactic => exact hQ)

private theorem nk_cert_early_wp (Γ : Env)
    (hCheckPatch : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec)
    (hCheckRay : Γ.Has "brep_nurbs_check_ray_inputs" nurbsSsiCheckRayInputsSpec)
    (hMisses : Γ.Has "brep_nurbs_ray_misses_aabb" nurbsSsiRayMissesAabbSpec)
    {rPtr pPtr bPtr hPtr outPtr : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {R : Mem 64 → Prop}
    (hrNe : rPtr ≠ 0#64) (hpNe : pPtr ≠ 0#64) (hbNe : bPtr ≠ 0#64)
    (hhNe : hPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64)
    (hm : (NurbsSsiRayOutSlot outPtr ⋆ R) m)
    (hR : ∀ mR, R mR → NurbsSsiRayRoAt rPtr ray mR ∧ NurbsSsiPatchRoAt pPtr pm mR ∧
      NurbsSsiRayBoxRoAt bPtr box mR ∧ NurbsSsiHintRoAt hPtr hint mR)
    (hQ : ∀ rc m',
      (rc = 1#64 ↔ NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint) →
      (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → (NurbsSsiRayOutAt outPtr (nurbsSsiRayKrawczyk ray pm box hint) ⋆ R) m') →
      (rc = 0#64 → (NurbsSsiRayOutSlot outPtr ⋆ R) m') → Q (rc, ()) m')
    (hEarly : ¬(NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint ∧
      nurbsSsiRayMissesAabb ray pm = false ∧ nurbsSsiHintDet hint ≠ 0)) :
    Func.wp Γ brep_nurbs_ray_patch_krawczyk_cert.body
      (rPtr, pPtr, bPtr, hPtr, outPtr, ()) m Q X := by
  have hRayRo := ns_frame_ray hm fun mR h => (hR mR h).1
  have hPatchRo := ns_frame_patch hm fun mR h => (hR mR h).2.1
  have hBoxRo := ns_frame_rayBox hm fun mR h => (hR mR h).2.2.1
  have hHintRo := ns_frame_hint hm fun mR h => (hR mR h).2.2.2
  dsimp only [brep_nurbs_ray_patch_krawczyk_cert, Func.wp, brep_nurbs_ray_patch_krawczyk_cert_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCheckPatch
  refine Or.inr ⟨pm, 256, 16, hpNe, by decide, by decide, rfl, rfl, hPatchRo, ?_⟩
  intro rc1 hrc1Iff hrc1Bin; rcases hrc1Bin with rfl | rfl
  · have hFail : Q (0#64, ()) m := hQ 0#64 m (ns_fail0_iff fun h =>
      (by decide : 0#64 ≠ 1#64) (hrc1Iff.mpr h.1)) (Or.inl rfl) (fun h => absurd h (by decide))
      (fun _ => hm)
    sym => fsteps_nogrp; all_goals ftactic => exact hFail
  have hPatchV := hrc1Iff.mp rfl
  have hPatchAct := ns_patchRo_to_active hPatchV.2.2.1 hPatchV.2.2.2.2.1 hPatchRo
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCheckRay
  refine Or.inr ⟨ray, box, hint, hrNe, hbNe, hhNe, hRayRo, hBoxRo, hHintRo, ?_⟩
  intro rc2 hrc2Iff hrc2Bin; rcases hrc2Bin with rfl | rfl
  · have hFail : Q (0#64, ()) m := hQ 0#64 m (ns_fail0_iff fun h =>
      (by decide : 0#64 ≠ 1#64) (hrc2Iff.mpr h.2)) (Or.inl rfl) (fun h => absurd h (by decide))
      (fun _ => hm)
    sym => fsteps_nogrp; all_goals ftactic => exact hFail
  have hRayV := hrc2Iff.mp rfl
  have hQOk : ∀ m', (NurbsSsiRayOutAt outPtr (nurbsSsiRayKrawczyk ray pm box hint) ⋆ R) m' →
      Q (1#64, ()) m' := fun m' hOut => hQ 1#64 m' ⟨fun _ => ⟨hPatchV, hRayV⟩, fun _ => rfl⟩
    (Or.inr rfl) (fun _ => hOut) (fun h => absurd h (by decide))
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hMisses
  refine ⟨ray, pm, box, hint, hPatchV, hRayV, hRayRo, hPatchAct, ?_⟩
  cases hMiss : nurbsSsiRayMissesAabb ray pm
  case true =>
    sym =>
      fsteps_nogrp; ftactic =>
        obtain ⟨_, _, _, _, h0⟩ := nk_out_unpack hm; apply nk_st h0; intro m1 h1
      fsteps_nogrp; ftactic => apply nk_st (nk_out_s1 h1.val); intro m2 h2
      fsteps_nogrp; ftactic => apply nk_st (nk_out_s2 h2.val); intro m3 h3
      fsteps_nogrp; ftactic => apply nk_st (nk_out_s3 h3.val); intro m4 h4h
      fsteps_nogrp; ftactic =>
        dsimp [Arg.val] at h4h; refine hQOk m4 ?_
        unfold nurbsSsiRayKrawczyk; simp only [hMiss, ↓reduceIte]
        exact nk_out_pack (by dsimp only; decide) (by unfold NurbsSsiInI64; dsimp only; omega)
          (by unfold NurbsSsiInI64; dsimp only; omega) (by unfold NurbsSsiInI64; dsimp only; omega)
          h4h.val
  have ⟨hDetI, hSmI, _, _, _, _, _⟩ := nk_ray_prelude_bounds hRayV
  let sm := nurbsSsiBernScale * hint.yDen; let detY := nurbsSsiHintDet hint
  have hSmEq : (16384 : BitVec 64) * BitVec.ofInt 64 hint.yDen = BitVec.ofInt 64 sm := by
    rw [show (16384 : BitVec 64) = BitVec.ofInt 64 nurbsSsiBernScale from rfl, ns_bv64_ofInt_mul]
  sym =>
  fsteps_nogrp; ftactic => apply ns_wp_load64 hHintRo.2.2.1
  fsteps_nogrp; ftactic => apply nk_ldY 4 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 8 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 5 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 7 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 3 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 8 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 5 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 6 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 3 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 7 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 4 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 6 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 0 (by decide) hHintRo (by simp [Arg.val])
  fsteps_nogrp; ftactic => apply nk_ldY 1 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 2 (by decide) hHintRo rfl
  fsteps_nogrp
  · ftactic =>
      rw [nk_det_bv_eq] at *; rw [hSmEq]
      have hDet0 := (ns_bv64_ofInt_eq_iff (b := 0) hDetI (by unfold NurbsSsiInI64; omega)).mp
        (by assumption)
      obtain ⟨_, _, _, _, h0⟩ := nk_out_unpack hm; apply nk_st h0; intro m1 h1
    fsteps_nogrp; ftactic => apply nk_st (nk_out_s1 h1.val); intro m2 h2
    fsteps_nogrp; ftactic => apply nk_st (nk_out_s2 h2.val); intro m3 h3
    fsteps_nogrp; ftactic => apply nk_st (nk_out_s3 h3.val); intro m4 h4h
    fsteps_nogrp; ftactic =>
      dsimp [Arg.val] at h4h; refine hQOk m4 ?_
      unfold nurbsSsiRayKrawczyk; simp only [hMiss, Bool.false_eq_true, ↓reduceIte, hDet0]
      exact nk_out_pack (by dsimp only; decide) (by unfold NurbsSsiInI64; dsimp only; omega)
        hSmI (by unfold NurbsSsiInI64; dsimp only; omega) h4h.val
  · ftactic =>
      rw [nk_det_bv_eq] at *
      exact absurd ⟨hPatchV, hRayV, hMiss, fun h =>
        (by assumption : BitVec.ofInt 64 detY ≠ (0 : BitVec 64))
          (by dsimp only [detY]; rw [h]; rfl)⟩ hEarly

private theorem nk_cert_main_wp (Γ : Env)
    (hCheckPatch : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec)
    (hCheckRay : Γ.Has "brep_nurbs_check_ray_inputs" nurbsSsiCheckRayInputsSpec)
    (hMisses : Γ.Has "brep_nurbs_ray_misses_aabb" nurbsSsiRayMissesAabbSpec)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec)
    (hMEntry : Γ.Has "brep_nurbs_krawczyk_m_entry" nurbsSsiKrawczykMEntrySpec)
    (hYfEntry : Γ.Has "brep_nurbs_krawczyk_yf_entry" nurbsSsiKrawczykYfEntrySpec)
    {rPtr pPtr bPtr hPtr outPtr : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {ray : NurbsSsiRayModel} {pm : NurbsSsiPatchModel}
    {box : NurbsSsiRayBoxModel} {hint : NurbsSsiHintModel} {R : Mem 64 → Prop}
    (hrNe : rPtr ≠ 0#64) (hpNe : pPtr ≠ 0#64) (hbNe : bPtr ≠ 0#64)
    (hhNe : hPtr ≠ 0#64) (hoNe : outPtr ≠ 0#64)
    (hm : (NurbsSsiRayOutSlot outPtr ⋆ R) m)
    (hR : ∀ mR, R mR → NurbsSsiRayRoAt rPtr ray mR ∧ NurbsSsiPatchRoAt pPtr pm mR ∧
      NurbsSsiRayBoxRoAt bPtr box mR ∧ NurbsSsiHintRoAt hPtr hint mR)
    (hQOk : ∀ m', (NurbsSsiRayOutAt outPtr (nurbsSsiRayKrawczyk ray pm box hint) ⋆ R) m' →
      Q (1#64, ()) m')
    (hPatchV : NurbsSsiPatchValid pm 256 16)
    (hRayV : NurbsSsiRayInputsValid ray box hint)
    (hMiss : nurbsSsiRayMissesAabb ray pm = false)
    (hDetNe : nurbsSsiHintDet hint ≠ 0) :
    Func.wp Γ brep_nurbs_ray_patch_krawczyk_cert.body
      (rPtr, pPtr, bPtr, hPtr, outPtr, ()) m Q X := by
  have hRayRo := ns_frame_ray hm fun mR h => (hR mR h).1
  have hPatchRo := ns_frame_patch hm fun mR h => (hR mR h).2.1
  have hBoxRo := ns_frame_rayBox hm fun mR h => (hR mR h).2.2.1
  have hHintRo := ns_frame_hint hm fun mR h => (hR mR h).2.2.2
  have hPatchAct := ns_patchRo_to_active hPatchV.2.2.1 hPatchV.2.2.2.2.1 hPatchRo
  have hLULo := hBoxRo.2.2.2.2.2.2.2.1; have hLUHi := hBoxRo.2.2.2.2.2.2.2.2.1
  have hLVLo := hBoxRo.2.2.2.2.2.2.2.2.2.1; have hLVHi := hBoxRo.2.2.2.2.2.2.2.2.2.2.1
  have hLTLo := hBoxRo.2.2.2.2.2.2.2.2.2.2.2.1
  have hLTHi := hBoxRo.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLBden := hBoxRo.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ⟨hDetI, hSmI, hFu, hFv, hFt, hLimI0, hNLimI0⟩ := nk_ray_prelude_bounds hRayV
  let sm := nurbsSsiBernScale * hint.yDen
  have hSmEq : (16384 : BitVec 64) * BitVec.ofInt 64 hint.yDen = BitVec.ofInt 64 sm := by
    rw [show (16384 : BitVec 64) = BitVec.ofInt 64 nurbsSsiBernScale from rfl, ns_bv64_ofInt_mul]
  dsimp only [brep_nurbs_ray_patch_krawczyk_cert, Func.wp, brep_nurbs_ray_patch_krawczyk_cert_body]
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCheckPatch
  refine Or.inr ⟨pm, 256, 16, hpNe, by decide, by decide, rfl, rfl, hPatchRo, ?_⟩
  intro rc1 hrc1Iff hrc1Bin; rcases hrc1Bin with rfl | rfl
  · exact absurd (hrc1Iff.mpr hPatchV) (by decide)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hCheckRay
  refine Or.inr ⟨ray, box, hint, hrNe, hbNe, hhNe, hRayRo, hBoxRo, hHintRo, ?_⟩
  intro rc2 hrc2Iff hrc2Bin; rcases hrc2Bin with rfl | rfl
  · exact absurd (hrc2Iff.mpr hRayV) (by decide)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hMisses
  refine ⟨ray, pm, box, hint, hPatchV, hRayV, hRayRo, hPatchAct, ?_⟩
  rw [hMiss]
  sym =>
  fsteps_nogrp; ftactic => apply ns_wp_load64 hHintRo.2.2.1
  fsteps_nogrp; ftactic => apply nk_ldY 4 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 8 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 5 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 7 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 3 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 8 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 5 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 6 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 3 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 7 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 4 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 6 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 0 (by decide) hHintRo (by simp [Arg.val])
  fsteps_nogrp; ftactic => apply nk_ldY 1 (by decide) hHintRo rfl
  fsteps_nogrp; ftactic => apply nk_ldY 2 (by decide) hHintRo rfl
  fsteps_nogrp
  · ftactic =>
      rw [nk_det_bv_eq] at *
      exact absurd ((ns_bv64_ofInt_eq_iff (b := 0) hDetI (by unfold NurbsSsiInI64; omega)).mp
        (by assumption)) hDetNe
  ftactic =>
    rw [nk_det_bv_eq] at *; rw [hSmEq]; apply ns_wp_load64 hLULo
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLUHi
  fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hFloor; refine nk_floor2_spec hFu rfl rfl ?_
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLVLo
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLVHi
  fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hFloor; refine nk_floor2_spec hFv rfl rfl ?_
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLTLo
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLTHi
  fsteps_nogrp; ftactic => apply wp_call_of_spec; apply hFloor; refine nk_floor2_spec hFt rfl rfl ?_
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLUHi
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLVHi
  fsteps_nogrp; ftactic => apply ns_wp_load64 hLTHi
  fsteps_nogrp; ftactic =>
  let um := nurbsSsiFloorDiv (box.uLo + box.uHi) 2; let vm := nurbsSsiFloorDiv (box.vLo + box.vHi) 2
  let tm := nurbsSsiFloorDiv (box.tLo + box.tHi) 2
  let ru := box.uHi - um; let rv := box.vHi - vm; let rt := box.tHi - tm
  rw [ns_bv64_ofInt_sub, ns_bv64_ofInt_sub, ns_bv64_ofInt_sub]
  let rowIter := nkRowIter ray pm box hint
  have hFinal := nk_rayKrawczyk_row_eq ray pm box hint hMiss hDetNe
  clear hrNe hpNe hbNe hhNe hoNe hCheckPatch hCheckRay hMisses hFloor hR hPatchRo hMiss hDetNe
    hSmEq hFu hFv hFt hrc1Iff hrc2Iff
  apply nk_loop (ts := [i64, i64, i64]) (fun fuel (normBv, allInBv, rowBv, ()) ml =>
    m = ml ∧ rowBv.toNat ≤ 3 ∧ fuel = 3 - rowBv.toNat ∧ 0 ≤ (rowIter rowBv.toNat).1 ∧
    (rowIter rowBv.toNat).1 ≤ 24000000000000000 ∧
    normBv = BitVec.ofInt 64 (rowIter rowBv.toNat).1 ∧
    allInBv = (if (rowIter rowBv.toNat).2 then 1#64 else 0#64))
  · intro J hJ; sym => fsteps_nogrp; ftactic =>
    exact hJ 3 _ _ ⟨rfl, by simp, by simp, by simp [rowIter, nkRowIter],
      by simp [rowIter, nkRowIter], rfl, rfl⟩
  rintro J fuel ⟨normBv, allInBv, rowBv, ⟨⟩⟩ ml hIH ⟨rfl, hrLe, hfuel, hNiLo, hNiHi, rfl, rfl⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hr3 : rowBv.toNat < 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      let r := rowBv.toNat; let normInf := (rowIter r).1; let allIn0 := (rowIter r).2
      change 0 ≤ normInf at hNiLo; change normInf ≤ 24000000000000000 at hNiHi
      let colIter := nkColIter ray pm box hint r allIn0
      apply nk_loop (ts := [i64, i64, i64, i64])
        (fun fuelC (aiBv, rsBv, mrBv, colBv, ()) ml =>
          m = ml ∧ colBv.toNat ≤ 3 ∧ fuelC = 3 - colBv.toNat ∧ 0 ≤ (colIter colBv.toNat).2.1 ∧
          (colIter colBv.toNat).2.1 ≤ (colBv.toNat : Int) * 8000000000000000 ∧
          0 ≤ (colIter colBv.toNat).2.2 ∧
          (colIter colBv.toNat).2.2 ≤ (colBv.toNat : Int) * 280000000000 ∧
          aiBv = (if (colIter colBv.toNat).1 then 1#64 else 0#64) ∧
          rsBv = BitVec.ofInt 64 (colIter colBv.toNat).2.1 ∧
          mrBv = BitVec.ofInt 64 (colIter colBv.toNat).2.2)
      · intro JC hJC; sym => fsteps_nogrp; ftactic =>
        exact hJC 3 _ _ ⟨rfl, by simp, by simp, by simp [colIter, nkColIter],
          by simp [colIter, nkColIter], by simp [colIter, nkColIter],
          by simp [colIter, nkColIter], rfl, rfl, rfl⟩
      rintro JC fuelC ⟨aiBv, rsBv, mrBv, colBv, ⟨⟩⟩ ml hIHC
        ⟨rfl, hcLe, hfuelC, hrs0, hrsB, hmr0, hmrB, rfl, rfl, rfl⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hc3 : colBv.toNat < 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
          let c := colBv.toNat
          have ⟨hA0, hA1⟩ := nk_krawczyk_col_addr hr3 hc3
          sym =>
          fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hMEntry
            refine ⟨ray, pm, box, hint, r, c, false, hPatchV, hRayV, hr3, hc3, hA0,
              hRayRo, hPatchAct, hBoxRo, hHintRo, ?_⟩
          fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hMEntry
          refine ⟨ray, pm, box, hint, r, c, true, hPatchV, hRayV, hr3, hc3, hA1,
            hRayRo, hPatchAct, hBoxRo, hHintRo, ?_⟩
          dsimp only
          let mLo := nurbsSsiKrawczykMEntry ray pm box hint r c false
          let mHi := nurbsSsiKrawczykMEntry ray pm box hint r c true
          have ⟨hmLoI, hmHiI, ha0I, ha1I, hma0, hmaHi, hmaI⟩ := nk_a01_ma_bounds
            (nk_krawczykMEntry_bound hPatchV hRayV hr3 hc3 (isMax := false))
            (nk_krawczykMEntry_bound hPatchV hRayV hr3 hc3 (isMax := true))
          change 0 ≤ nkMa ray pm box hint r c at hma0
          change nkMa ray pm box hint r c ≤ 8000000000000000 at hmaHi
          change NurbsSsiInI64 (nkMa ray pm box hint r c) at hmaI
          let a0 := if mLo < 0 then -mLo else mLo; let a1 := if mHi < 0 then -mHi else mHi
          apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 a0)
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, nk_abs_neg hmLoI (by assumption)⟩
            · ftactic => exact ⟨rfl, nk_abs_pos hmLoI (by assumption)⟩
          rintro _ ⟨a0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 a1)
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, nk_abs_neg hmHiI (by assumption)⟩
            · ftactic => exact ⟨rfl, nk_abs_pos hmHiI (by assumption)⟩
          rintro _ ⟨a1Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          apply nk_join (ts := [i64]) (fun (x, ()) ml =>
            m = ml ∧ x = BitVec.ofInt 64 (nkMa ray pm box hint r c))
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic => exact ⟨rfl, by
                unfold nkMa; rw [ite_eq_left (nk_sle_t ha1I ha0I (by assumption))]⟩
            · ftactic => exact ⟨rfl, by
                unfold nkMa; rw [ite_eq_right (nk_sle_f ha1I ha0I (by assumption))]⟩
          rintro _ ⟨maBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
          let rcV := if c = 0 then ru else if c = 1 then rv else rt
          apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 rcV)
          · intro _ _
            have hColBv : colBv = BitVec.ofNat 64 c := (nk_ofNat_toNat_eq colBv).symm
            rw [hColBv]; rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with hC | hC | hC <;>
              (rw [hC]; sym => fsteps; ftactic =>
               exact ⟨rfl, by dsimp only [rcV, ru, rv, rt, um, vm, tm]; rw [hC]; rfl⟩)
          rintro _ ⟨rcBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          apply nk_join (ts := [i64, i64]) (fun (ai', mr', ()) ml => m = ml ∧
            ai' = (if (colIter (c + 1)).1 then 1#64 else 0#64) ∧
            mr' = BitVec.ofInt 64 (colIter (c + 1)).2.2)
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hnl : ¬(nkMa ray pm box hint r c < sm) := by
                  have := nk_sle_t hSmI hmaI (by assumption); omega
                dsimp only [sm] at hnl
                exact ⟨rfl, by dsimp [colIter, nkColIter, nkColStep]; simp [hnl],
                  by dsimp [colIter, nkColIter, nkColStep]; rw [ite_eq_right hnl]⟩
            · ftactic =>
                have hlt : nkMa ray pm box hint r c < sm := by
                  have := nk_sle_f hSmI hmaI (by assumption); omega
                dsimp only [sm] at hlt
                refine ⟨rfl, ?_, (by
                  rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_add]
                  dsimp only [colIter, nkColIter, nkColStep, rcV, ru, rv, rt, um, vm, tm]
                  rw [ite_eq_left hlt])⟩
                dsimp only [colIter, nkColIter, nkColStep]
                by_cases hAi : (nkColIter ray pm box hint r allIn0 colBv.toNat).1 = true <;>
                  simp [c, hAi, hlt]
          rintro _ ⟨ai', mr', ⟨⟩⟩ _ ⟨rfl, rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
          have hc1 := nk_add1_toNat (x := colBv) (by omega)
          have hmrS := nk_mrad_step hRayV hmr0 hmrB (pm := pm) (r := r) (c := c)
            (ai := (colIter c).1) (rs := (colIter c).2.1)
          refine hIHC (3 - (c + 1)) _ _ (by omega) ⟨rfl, by rw [hc1]; omega, by rw [hc1],
            by rw [hc1]; change 0 ≤ (colIter colBv.toNat).2.1 + nkMa ray pm box hint r c; omega,
            (by
              rw [hc1]
              change (colIter colBv.toNat).2.1 + nkMa ray pm box hint r c ≤
                ((colBv.toNat + 1 : Nat) : Int) * 8000000000000000
              rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
              exact Int.add_le_add hrsB hmaHi),
            by rw [hc1]; exact hmrS.1, by rw [hc1]; exact hmrS.2,
            by rw [hc1], by rw [hc1]; exact ns_bv64_ofInt_add _ _, by rw [hc1]⟩
      ftactic =>
      have hc3 : colBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
      rw [hc3] at hrs0 hrsB hmr0 hmrB ⊢
      have ⟨hRsEq, hMrEq, hAiEq⟩ := nk_col3_eq ray pm box hint r allIn0
      let rowSum := nkMa ray pm box hint r 0 + nkMa ray pm box hint r 1 + nkMa ray pm box hint r 2
      let mRad :=
        (if nkMa ray pm box hint r 0 < sm then nkMa ray pm box hint r 0 * ru else 0) +
        (if nkMa ray pm box hint r 1 < sm then nkMa ray pm box hint r 1 * rv else 0) +
        (if nkMa ray pm box hint r 2 < sm then nkMa ray pm box hint r 2 * rt else 0)
      rw [hRsEq] at hrs0 hrsB ⊢; rw [hMrEq] at hmr0 hmrB ⊢; rw [hAiEq]
      change 0 ≤ rowSum at hrs0; change rowSum ≤ 3 * 8000000000000000 at hrsB
      change 0 ≤ mRad at hmr0; change mRad ≤ 3 * 280000000000 at hmrB
      have hRsI : NurbsSsiInI64 rowSum := by unfold NurbsSsiInI64; omega
      have hNiI : NurbsSsiInI64 normInf := by unfold NurbsSsiInI64; omega
      let normInf' := if normInf < rowSum then rowSum else normInf
      let ok0 : Bool := decide (allIn0 = true ∧ nkMa ray pm box hint r 0 < sm ∧
        nkMa ray pm box hint r 1 < sm ∧ nkMa ray pm box hint r 2 < sm ∧ rowSum < sm)
      apply nk_join (ts := [i64]) (fun (nBv, ()) ml => m = ml ∧ nBv = BitVec.ofInt 64 normInf')
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic => exact ⟨rfl, by
            dsimp only [normInf']; rw [ite_eq_left (nk_slt_t hNiI hRsI (by assumption))]⟩
        · ftactic => exact ⟨rfl, by
            dsimp only [normInf']; rw [ite_eq_right (nk_slt_f hNiI hRsI (by assumption))]⟩
      rintro _ ⟨nBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      apply nk_join (ts := [i64]) (fun (aBv, ()) ml => m = ml ∧ aBv = (if ok0 then 1#64 else 0#64))
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic =>
            have := nk_sle_t hSmI hRsI (by assumption)
            exact ⟨rfl, by simp [ok0, show ¬(rowSum < sm) by omega]⟩
        · ftactic =>
            have := nk_sle_f hSmI hRsI (by assumption); exact ⟨rfl, nk_ok0_of_lt (by omega)⟩
      rintro _ ⟨aBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
      apply nk_join (ts := [i64]) (fun (aBv2, ()) ml =>
        m = ml ∧ aBv2 = (if (rowIter (r + 1)).2 then 1#64 else 0#64))
      · intro _ _; cases hOk0 : ok0
        case false =>
          sym => fsteps_nogrp; ftactic =>
          refine ⟨rfl, ?_⟩
          change 0#64 = if (nkRowStep ray pm box hint r (rowIter r)).2 then 1#64 else 0#64
          dsimp only [ok0, allIn0, rowSum, sm] at hOk0
          unfold nkRowStep; dsimp only
          simp only [hOk0, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        clear hIH hFinal hNiLo hNiHi hNiI hRsI hrs0 hrsB hRsEq hMrEq hAiEq hDetI hQOk hm hMEntry
        have ⟨hYf0, hYf1⟩ := nk_krawczyk_yf_addr hr3
        sym =>
        fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hYfEntry
          refine ⟨ray, pm, box, hint, r, false, hPatchV, hRayV, hr3, hYf0,
            hRayRo, hPatchAct, hBoxRo, hHintRo, ?_⟩
        fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hYfEntry
          refine ⟨ray, pm, box, hint, r, true, hPatchV, hRayV, hr3, hYf1,
            hRayRo, hPatchAct, hBoxRo, hHintRo, ?_⟩
        fsteps_nogrp; ftactic =>
        let yfLo := nurbsSsiKrawczykYfEntry ray pm box hint r false
        let yfHi := nurbsSsiKrawczykYfEntry ray pm box hint r true; let lim := 16 * sm
        let loI := if r = 0 then box.uLo else if r = 1 then box.vLo else box.tLo
        let hiI := if r = 0 then box.uHi else if r = 1 then box.vHi else box.tHi
        let mI := if r = 0 then um else if r = 1 then vm else tm
        rw [show (16 : BitVec 64) * BitVec.ofInt 64 sm = BitVec.ofInt 64 lim from by
          rw [show (16 : BitVec 64) = BitVec.ofInt 64 16 from rfl, ns_bv64_ofInt_mul]]
        have hRowBv : rowBv = BitVec.ofNat 64 r := (nk_ofNat_toNat_eq rowBv).symm
        apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 loI)
        · intro _ _; rw [hRowBv]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hR | hR | hR
          · rw [hR]
            sym =>
            fsteps; ftactic => apply ns_wp_load64 hLULo
            fsteps; ftactic => exact ⟨rfl, by dsimp only [loI]; rw [hR]; rfl⟩
          · rw [hR]
            sym =>
            fsteps; ftactic => apply ns_wp_load64 hLVLo
            fsteps; ftactic => exact ⟨rfl, by dsimp only [loI]; rw [hR]; rfl⟩
          · rw [hR]
            sym =>
            fsteps; ftactic => apply ns_wp_load64 hLTLo
            fsteps; ftactic => exact ⟨rfl, by dsimp only [loI]; rw [hR]; rfl⟩
        rintro _ ⟨loBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 hiI)
        · intro _ _; rw [hRowBv]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hR | hR | hR
          · rw [hR]
            sym =>
            fsteps; ftactic => apply ns_wp_load64 hLUHi
            fsteps; ftactic => exact ⟨rfl, by dsimp only [hiI]; rw [hR]; rfl⟩
          · rw [hR]
            sym =>
            fsteps; ftactic => apply ns_wp_load64 hLVHi
            fsteps; ftactic => exact ⟨rfl, by dsimp only [hiI]; rw [hR]; rfl⟩
          · rw [hR]
            sym =>
            fsteps; ftactic => apply ns_wp_load64 hLTHi
            fsteps; ftactic => exact ⟨rfl, by dsimp only [hiI]; rw [hR]; rfl⟩
        rintro _ ⟨hiBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply nk_join (ts := [i64]) (fun (x, ()) ml => m = ml ∧ x = BitVec.ofInt 64 mI)
        · intro _ _; rw [hRowBv]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hR | hR | hR <;>
            (rw [hR]; sym => fsteps; ftactic =>
             exact ⟨rfl, by dsimp only [mI, um, vm, tm]; rw [hR]; rfl⟩)
        rintro _ ⟨mBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        have hYfLI : NurbsSsiInI64 yfLo := ns_inI64_of_sym
          (nk_krawczykYfEntry_bound hPatchV hRayV hr3 (isMax := false)) (by decide)
        have hYfHI : NurbsSsiInI64 yfHi := ns_inI64_of_sym
          (nk_krawczykYfEntry_bound hPatchV hRayV hr3 (isMax := true)) (by decide)
        have hLimI : NurbsSsiInI64 lim := hLimI0
        have hNLimI : NurbsSsiInI64 (-lim) := hNLimI0
        have hRowSt2 : (rowIter (r + 1)).2 =
            if yfLo < -lim ∨ lim < yfLo ∨ yfHi < -lim ∨ lim < yfHi then false
            else decide (yfHi * box.boxDen + mRad < (mI - loI) * sm ∧
              (-yfLo) * box.boxDen + mRad < (hiI - mI) * sm) := by
          change (nkRowStep ray pm box hint r (rowIter r)).2 = _
          dsimp only [ok0, allIn0, rowSum, sm] at hOk0
          unfold nkRowStep; dsimp only
          simp only [hOk0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
        clear hLULo hLUHi hLVLo hLVHi hLTLo hLTHi hRowBv hOk0 hYf0 hYf1 hRayRo hPatchAct
          hBoxRo hHintRo hYfEntry hPatchV hSmI hLimI0 hNLimI0 hIHC hcLe hfuelC hc3 hrLe hfuel
        apply nk_join (ts := [i64]) (fun (aF, ()) ml =>
          m = ml ∧ aF = (if (rowIter (r + 1)).2 then 1#64 else 0#64))
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic =>
              have h := (by assumption : BitVec.slt _ _ = true); rw [nk_neg_ofInt] at h
              rw [hRowSt2, ite_eq_left (Or.inl (nk_slt_t hYfLI hNLimI h))]; exact ⟨rfl, rfl⟩
          · ftactic =>
              rw [hRowSt2, ite_eq_left (Or.inr (Or.inl (nk_slt_t hLimI hYfLI (by assumption))))]
              exact ⟨rfl, rfl⟩
          · ftactic =>
              have h := (by assumption : BitVec.slt _ _ = true); rw [nk_neg_ofInt] at h
              rw [hRowSt2, ite_eq_left (Or.inr (Or.inr (Or.inl (nk_slt_t hYfHI hNLimI h))))]
              exact ⟨rfl, rfl⟩
          · ftactic =>
              rw [hRowSt2,
                ite_eq_left (Or.inr (Or.inr (Or.inr (nk_slt_t hLimI hYfHI (by assumption)))))]
              exact ⟨rfl, rfl⟩
          ftactic =>
          have hInLim := nk_inLim_of_false hYfLI hYfHI hLimI hNLimI
            (by assumption) (by assumption) (by assumption) (by assumption)
          sym =>
          fsteps_nogrp; ftactic => apply ns_wp_load64 hLBden
          fsteps_nogrp; ftactic => apply ns_wp_load64 hLBden
          fsteps_nogrp; ftactic =>
          have ⟨hLL, hRL, hLH, hRH⟩ := nk_lhs_rhs_i64 hRayV hr3 hmr0 hmrB hInLim
          have hCL := nk_sle_sub_mul_add hLL hRL; have hCH := nk_sle_sub_mul_neg_add hLH hRH
          apply nk_join (ts := [i64]) (fun (aG, ()) ml =>
            m = ml ∧ aG = if decide (yfHi * box.boxDen + mRad < (mI - loI) * sm ∧
              (-yfLo) * box.boxDen + mRad < (hiI - mI) * sm) then 1#64 else 0#64)
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic =>
                have := of_decide_eq_true (hCL ▸ (by assumption : BitVec.sle _ _ = true))
                exact ⟨rfl, nk_aG_f1 (by
                  dsimp only [mI, loI, sm, um, vm, tm, yfHi, mRad, ru, rv, rt, r] at *; omega)⟩
            · ftactic =>
                have := of_decide_eq_true (hCH ▸ (by assumption : BitVec.sle _ _ = true))
                exact ⟨rfl, nk_aG_f2 (by
                  dsimp only [mI, hiI, sm, um, vm, tm, yfLo, mRad, ru, rv, rt, r] at *; omega)⟩
            · ftactic =>
                have := of_decide_eq_false (hCL ▸ (by assumption :
                  BitVec.sle ((BitVec.ofInt 64 mI - BitVec.ofInt 64 loI) * _) _ = false))
                have := of_decide_eq_false (hCH ▸ (by assumption :
                  BitVec.sle ((BitVec.ofInt 64 hiI - BitVec.ofInt 64 mI) * _) _ = false))
                exact ⟨rfl, nk_aG_t
                  (by dsimp only [mI, loI, sm, um, vm, tm, yfHi, mRad, ru, rv, rt, r] at *; omega)
                  (by dsimp only [mI, hiI, sm, um, vm, tm, yfLo, mRad, ru, rv, rt, r] at *; omega)⟩
          rintro _ ⟨aG, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
            rw [hRowSt2, ite_eq_right (nk_not_outLim hInLim)]; exact ⟨rfl, rfl⟩
        rintro _ ⟨aF, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic => exact ⟨rfl, rfl⟩
      rintro _ ⟨aBv2, ⟨⟩⟩ _ ⟨rfl, rfl⟩; sym => fsteps_nogrp; ftactic =>
      have hr1 := nk_add1_toNat (x := rowBv) (by omega)
      have hNi1 : (rowIter (r + 1)).1 = normInf' := rfl
      refine hIH (3 - (r + 1)) _ _ (by omega) ⟨rfl, by rw [hr1]; omega, by rw [hr1],
        by rw [hr1, hNi1]; dsimp [normInf']; split <;> omega,
        by rw [hr1, hNi1]; dsimp [normInf']; split <;> omega, by rw [hr1, hNi1], by rw [hr1]⟩
  ftactic =>
  have hr3 : rowBv.toNat = 3 := by have : (3 : BitVec 64).toNat = 3 := rfl; omega
  rw [hr3] at hNiLo hNiHi ⊢; let normInf := (rowIter 3).1
  change 0 ≤ normInf at hNiLo; change normInf ≤ 24000000000000000 at hNiHi
  have hNiI : NurbsSsiInI64 normInf := by unfold NurbsSsiInI64; omega
  apply nk_join (ts := []) (fun () ml => m = ml ∧ ¬((rowIter 3).2 = true ∧ normInf < sm))
  · intro _ _; cases hAllIn : (rowIter 3).2 with
    | false => sym => fsteps_nogrp; ftactic => exact ⟨rfl, by simp [hAllIn]⟩
    | true =>
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hHit := nk_slt_t hNiI hSmI (by assumption)
          sym =>
            fsteps_nogrp; ftactic =>
              obtain ⟨_, _, _, _, h0⟩ := nk_out_unpack hm; apply nk_st h0; intro m1 h1
            fsteps_nogrp; ftactic => apply nk_st (nk_out_s1 h1.val); intro m2 h2
            fsteps_nogrp; ftactic => apply nk_st (nk_out_s2 h2.val); intro m3 h3
            fsteps_nogrp; ftactic => apply nk_st (nk_out_s3 h3.val); intro m4 h4h
            fsteps_nogrp; ftactic =>
              dsimp [Arg.val] at h4h; rw [hFinal, ite_eq_left ⟨hAllIn, hHit⟩]
              exact nk_out_pack (by dsimp only; decide) hNiI hSmI hDetI h4h.val
      · ftactic =>
          have hNotLt := nk_slt_f hNiI hSmI (by assumption)
          exact ⟨rfl, fun h => hNotLt h.2⟩
  rintro _ ⟨⟩ _ ⟨rfl, hNotHit⟩
  sym =>
    fsteps_nogrp; ftactic =>
      obtain ⟨_, _, _, _, h0⟩ := nk_out_unpack hm; apply nk_st h0; intro m1 h1
    fsteps_nogrp; ftactic => apply nk_st (nk_out_s1 h1.val); intro m2 h2
    fsteps_nogrp; ftactic => apply nk_st (nk_out_s2 h2.val); intro m3 h3
    fsteps_nogrp; ftactic => apply nk_st (nk_out_s3 h3.val); intro m4 h4h
    fsteps_nogrp; ftactic =>
      dsimp [Arg.val] at h4h
      have hFin' : nurbsSsiRayKrawczyk ray pm box hint =
          if (rowIter 3).2 = true ∧ normInf < sm then
            { status := 1, normNum := normInf, normDen := sm, detY := nurbsSsiHintDet hint }
          else { status := 0, normNum := normInf, normDen := sm, detY := nurbsSsiHintDet hint } :=
        hFinal
      rw [hFin', ite_eq_right hNotHit]
      exact nk_out_pack (by dsimp only; decide) hNiI hSmI hDetI h4h.val

/-- 37. **[EXPORT 7]** `brep_nurbs_ray_patch_krawczyk_cert`: two-way total-correctness WP. -/
public theorem nurbsSsi_ray_patch_krawczyk_cert_wp (Γ : Env)
    (hCheckPatch : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec)
    (hCheckRay : Γ.Has "brep_nurbs_check_ray_inputs" nurbsSsiCheckRayInputsSpec)
    (hMisses : Γ.Has "brep_nurbs_ray_misses_aabb" nurbsSsiRayMissesAabbSpec)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec)
    (hMEntry : Γ.Has "brep_nurbs_krawczyk_m_entry" nurbsSsiKrawczykMEntrySpec)
    (hYfEntry : Γ.Has "brep_nurbs_krawczyk_yf_entry" nurbsSsiKrawczykYfEntrySpec) :
    ∀ xs m Q X, nurbsSsiRayPatchKrawczykCertSpec xs m Q X →
      Func.wp Γ brep_nurbs_ray_patch_krawczyk_cert.body xs m Q X := by
  dsimp only [brep_nurbs_ray_patch_krawczyk_cert, nurbsSsiRayPatchKrawczykCertSpec]
  rintro ⟨rPtr, pPtr, bPtr, hPtr, outPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ⟩ |
    ⟨ray, pm, box, hint, R, hrNe, hpNe, hbNe, hhNe, hoNe, hm, hR, hQ⟩)
  · exact nk_cert_null_wp Γ hNull hQ
  by_cases hOk : NurbsSsiPatchValid pm 256 16 ∧ NurbsSsiRayInputsValid ray box hint ∧
      nurbsSsiRayMissesAabb ray pm = false ∧ nurbsSsiHintDet hint ≠ 0
  · exact nk_cert_main_wp Γ hCheckPatch hCheckRay hMisses hFloor hMEntry hYfEntry
      hrNe hpNe hbNe hhNe hoNe hm hR (fun m' hOut => hQ 1#64 m'
        ⟨fun _ => ⟨hOk.1, hOk.2.1⟩, fun _ => rfl⟩ (Or.inr rfl) (fun _ => hOut)
        (fun h => absurd h (by decide))) hOk.1 hOk.2.1 hOk.2.2.1 hOk.2.2.2
  · exact nk_cert_early_wp Γ hCheckPatch hCheckRay hMisses
      hrNe hpNe hbNe hhNe hoNe hm hR hQ hOk

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_bern_bound_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_val_iv_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_ray_f_iv_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_krawczyk_m_entry_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_krawczyk_yf_entry_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_ray_misses_aabb_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_ray_patch_krawczyk_cert_wp

end LeanQbe.T.Examples.BRep.Proofs
