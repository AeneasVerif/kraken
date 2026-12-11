/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.CaMat
public import LeanQbe.T.Examples.Flint.Spec.CaFull
public import LeanQbe.T.Examples.Flint.Proofs.CaMath
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaTailKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc WP Soundness Proofs for Calcium `CaMat` Core (`Flint/Proofs/CaMat.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `8` core functions of `Flint/Src/CaMat.lean`:
`ca_mat_zero`, `ca_mat_one`, `ca_mat_set`, `ca_mat_hilbert`, `ca_mat_sub`,
`ca_mat_trace`, `ca_mat_is_fmpq`, `ca_mat_to_fmpq_mat`.
(`ca_mat_dft` lives in `CaMatDft.lean`; `ca_mat_mul`/`ca_mat_det` in `CaMatOps.lean`;
`ca_mat_charpoly`/`ca_mat_eigenvalues` in `CaMatSpec.lean`.)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.CaMat
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Spec.CaDeps
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Shared `CaMat` Arithmetic & List Helpers -/

private theorem nat_mul_lt_pow32 {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    a * b < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt ha hb) (by decide)

private theorem bv64_mul_nat {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  have hab := nat_mul_lt_pow32 ha hb
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 64)]

private theorem bv64_mul_add_nat {a b c : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16)
  (hc : c < 2 ^ 16) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  have hab := nat_mul_lt_pow32 ha hb
  rw [bv64_mul_nat ha hb]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a * b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a * b + c < 2 ^ 64)]

private theorem list_ofFn_succ_append {α : Type _} {n : Nat} (f : Nat → α) :
    List.ofFn (fun idx : Fin (n + 1) => f idx.1) =
      List.ofFn (fun idx : Fin n => f idx.1) ++ [f n] := by
  apply List.ext_getElem (by simp)
  intro k hk1 hk2
  rw [List.getElem_ofFn]
  by_cases hkn : k < n
  · rw [List.getElem_append_left (by simp; exact hkn), List.getElem_ofFn]
  · have hke : k = n := by simp at hk1; omega
    subst hke; rw [List.getElem_append_right (by simp)]; simp

/-! ## 2. `ca_mat_zero_wp` (Fn 95) & `ca_mat_one_wp` (Fn 96) -/

theorem ca_mat_zero_wp (Γ : Env) (hZero : Γ.Has "ca_zero" caZeroFullSpec) :
    ∀ xs m Q X, caMatZeroFullSpec xs m Q X → Func.wp Γ ca_mat_zero.body xs m Q X := by
  rintro ⟨ctx, matPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, r, c, R, hst, har, hm, hQ⟩
  obtain ⟨ePtr, hr, hc, hmRaw⟩ := caMatFullSlot_to_raw
    (by framecalc using hm : (CaMatFullSlot matPtr r c ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrcNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mat_zero, ca_mat_zero_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 r, loadVal_cell64 (by framecalc using hmRaw),
    BitVec.ofNat 64 c, loadVal_cell64 (by framecalc using hmRaw), ?_⟩
  rw [bv64_mul_nat hr hc]
  let Inv : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ r * c ∧ ari.Wf ∧ ar.Extends ari
  let MemI : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
    CaCtxFullAt L ctx st ari cs ⋆ cell64 matPtr ePtr ⋆
    cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆
    CaFullArrayAt st ePtr (List.replicate i (.rat 0)) ⋆
    CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * i)) (r * c - i) ⋆ R
  refine wp_while_record (α := Nat × ArenaState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r * c - s.1) Inv MemI emp
    (fun J hJ => by
      wp_unfold
      refine hJ (0, ar) m ⟨Nat.zero_le _, har, ArenaState.Extends.refl ar⟩ ?_
      dsimp only [MemI]; simp only [List.replicate_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
        BitVec.add_zero]; framecalc using hmRaw)
    (fun J ⟨i, ari⟩ ml ⟨hiLe, hari, hExtI⟩ hml ih => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtN : i < r * c := by rw [hiNat, hrcNat] at hiLt; exact hiLt
    dsimp only [MemI] at hml
    refine ⟨ePtr, loadVal_cell64 (by framecalc using hml), ?_⟩
    rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
    rw [show r * c - i = 1 + (r * c - (i + 1)) by omega, caFullSlotsAt_add_eq,
      show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hml
    simp only [CaFullSlotsAt] at hml
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨L, st, ari, cs, _, hst, hari, by framecalc using hml, fun ari' m1 hari' hExt1 hm1 => ?_⟩
    dsimp only; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
    have hMem' : (MemI (i + 1, ari') ⋆ emp) m1 := by
      dsimp only [MemI]
      rw [show List.replicate (i + 1) (CaElemRef.rat 0) =
            List.replicate i (CaElemRef.rat 0) ++ [CaElemRef.rat 0] by simp [List.replicate_succ'],
        caFullArrayAt_append_eq, List.length_replicate]
      simp only [CaFullArrayAt]; framecalc using hm1
    exact ih (i + 1, ari') m1 (by omega)
      ⟨by omega, hari', ArenaState.Extends.trans hExtI hExt1⟩ hMem'
  · have hiEq : i = r * c := by rw [hiNat, hrcNat] at hiGe; omega
    subst hiEq; dsimp only [MemI] at hml
    simp only [Nat.sub_self, CaFullSlotsAt] at hml
    have hMat : (CaCtxFullAt L ctx st ari cs ⋆
        CaMatFullAt st matPtr r c (List.replicate (r * c) (.rat 0)) ⋆ R) ml := by
      have hR : (CaMatRaw st matPtr ePtr r c (List.replicate (r * c) (.rat 0)) ⋆
          (CaCtxFullAt L ctx st ari cs ⋆ R)) ml := by unfold CaMatRaw; framecalc using hml
      have hF := caMatRaw_to_full List.length_replicate hr hc hR; framecalc using hF
    exact hQ ari ml hari hExtI hMat

theorem ca_mat_one_wp (Γ : Env)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hOne : Γ.Has "ca_one" caOneFullSpec) :
    ∀ xs m Q X, caMatOneFullSpec xs m Q X → Func.wp Γ ca_mat_one.body xs m Q X := by
  rintro ⟨ctx, matPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, r, c, R, hst, har, hm, hQ⟩
  obtain ⟨ePtr, hr, hc, hmRaw⟩ := caMatFullSlot_to_raw
    (by framecalc using hm : (CaMatFullSlot matPtr r c ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrNat : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcNat : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let fEntry : Nat → CaElemRef := fun k => if k / c = k % c then .rat 1 else .rat 0
  let pref : Nat → List CaElemRef := fun k => List.ofFn fun idx : Fin k => fEntry idx.1
  dsimp only [Func.wp, ca_mat_one, ca_mat_one_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 r, loadVal_cell64 (by framecalc using hmRaw),
    BitVec.ofNat 64 c, loadVal_cell64 (by framecalc using hmRaw), ?_⟩
  let InvO : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ r ∧ ari.Wf ∧ ar.Extends ari
  let MemO : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
    CaCtxFullAt L ctx st ari cs ⋆ cell64 matPtr ePtr ⋆
    cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆
    CaFullArrayAt st ePtr (pref (i * c)) ⋆
    CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * c))) (r * c - i * c) ⋆ R
  refine wp_while_record (α := Nat × ArenaState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r - s.1) InvO MemO emp
    (fun Jo hJo => by
      wp_unfold
      refine hJo (0, ar) m ⟨Nat.zero_le _, har, ArenaState.Extends.refl ar⟩ ?_
      dsimp only [MemO, pref]; rw [Nat.zero_mul]
      simp only [List.ofFn_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      framecalc using hmRaw)
    (fun Jo ⟨i, ari⟩ mlo ⟨hiLe, hari, hExtI⟩ hmlo iho => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtR : i < r := by rw [hiNat, hrNat] at hiLt; exact hiLt
    let InvJ : Nat × ArenaState → Prop := fun ⟨j, arj⟩ => j ≤ c ∧ arj.Wf ∧ ar.Extends arj
    let MemJ : Nat × ArenaState → Mem 64 → Prop := fun ⟨j, arj⟩ =>
      CaCtxFullAt L ctx st arj cs ⋆ cell64 matPtr ePtr ⋆
      cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆
      CaFullArrayAt st ePtr (pref (i * c + j)) ⋆
      CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * c + j))) (r * c - (i * c + j)) ⋆ R
    refine wp_while_record (α := Nat × ArenaState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => c - s.1) InvJ MemJ emp
      (fun Jj hJj => by
        wp_unfold
        exact hJj (0, ari) mlo ⟨Nat.zero_le _, hari, hExtI⟩
          (by dsimp only [MemJ]; dsimp only [MemO] at hmlo; simp only
            [Nat.add_zero]; framecalc using hmlo))
      (fun Jj ⟨j, arj⟩ mlj ⟨hjLe, harj, hExtJ⟩ hmlj ihj => ?_)
    have hjNat : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
    · have hjLtC : j < c := by rw [hjNat, hcNat] at hjLt; exact hjLt
      have hidxLt : i * c + j < r * c := by
        calc i * c + j < i * c + c := by omega
          _ = (i + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ r * c := Nat.mul_le_mul_right c (by omega)
      rw [bv64_mul_add_nat (by omega) hc (by omega)]
      dsimp only [MemJ] at hmlj
      rw [show r * c - (i * c + j) = 1 + (r * c - (i * c + j + 1)) by omega,
        caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmlj
      simp only [CaFullSlotsAt] at hmlj
      have hdiv : (i * c + j) / c = i := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjLtC, Nat.add_zero]
      have hmod : (i * c + j) % c = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjLtC]
      refine wp_join0 (fun m1 => ∃ ar1, ar1.Wf ∧ ar.Extends ar1 ∧ (MemJ (j + 1, ar1) ⋆ emp) m1)
        (fun _ m1 ⟨ar1, har1, hExt1, hm1⟩ => by
          simp only [Blocks.get]; wp_unfold; rw [bv64_ofNat_add_one (by omega)]
          exact ihj (j + 1, ar1) m1 (by omega) ⟨by omega, har1, hExt1⟩ hm1)
        (fun Jnext hJnext => ?_)
      fbranch hijEq hijNe
      · wp_unfold
        have hij : i = j := by have := congrArg BitVec.toNat hijEq; rwa [hiNat, hjNat] at this
        refine ⟨ePtr, loadVal_cell64 (by framecalc using hmlj), ?_⟩
        rw [show BitVec.ofNat 64 (i * c + j) * 144 =
          BitVec.ofNat 64 (144 * (i * c + j)) from bv64_mul_144_eq _]
        refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, arj, cs, _, hst, harj, by framecalc using hmlj,
          fun ar1 m1 har1 hExt1 hm1 => ?_⟩
        dsimp only; wp_unfold
        refine hJnext m1 ⟨ar1, har1, ArenaState.Extends.trans hExtJ hExt1, ?_⟩
        dsimp only [MemJ]
        have hf : fEntry (i * c + j) = .rat 1 := by
          dsimp only [fEntry]; rw [hdiv, hmod, hij]; simp only [↓reduceIte]
        rw [show i * c + (j + 1) = (i * c + j) + 1 by omega,
          show pref (i * c + j + 1) = pref (i * c + j) ++ [.rat 1] by
            rw [← hf]; exact list_ofFn_succ_append fEntry,
          caFullArrayAt_append_eq, show (pref (i * c + j)).length = i * c + j by simp [pref]]
        simp only [CaFullArrayAt]; dsimp only [pref, fEntry] at hm1 ⊢; framecalc using hm1
      · wp_unfold
        have hij : i ≠ j := fun h => hijNe (by rw [h])
        refine ⟨ePtr, loadVal_cell64 (by framecalc using hmlj), ?_⟩
        rw [show BitVec.ofNat 64 (i * c + j) * 144 =
          BitVec.ofNat 64 (144 * (i * c + j)) from bv64_mul_144_eq _]
        refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
        refine ⟨L, st, arj, cs, _, hst, harj, by framecalc using hmlj,
          fun ar1 m1 har1 hExt1 hm1 => ?_⟩
        dsimp only; wp_unfold
        refine hJnext m1 ⟨ar1, har1, ArenaState.Extends.trans hExtJ hExt1, ?_⟩
        dsimp only [MemJ]
        have hf : fEntry (i * c + j) = .rat 0 := by
          dsimp only [fEntry]; rw [hdiv, hmod, ite_eq_right_iff.mpr (fun h => absurd h hij)]
        rw [show i * c + (j + 1) = (i * c + j) + 1 by omega,
          show pref (i * c + j + 1) = pref (i * c + j) ++ [.rat 0] by
            rw [← hf]; exact list_ofFn_succ_append fEntry,
          caFullArrayAt_append_eq, show (pref (i * c + j)).length = i * c + j by simp [pref]]
        simp only [CaFullArrayAt]; dsimp only [pref, fEntry] at hm1 ⊢; framecalc using hm1
    · have hjEq : j = c := by rw [hjNat, hcNat] at hjGe; omega
      subst j; rw [bv64_ofNat_add_one (by omega)]
      refine iho (i + 1, arj) mlj (by omega) ⟨by omega, harj, hExtJ⟩ ?_
      dsimp only [MemO]; dsimp only [MemJ] at hmlj
      rw [show (i + 1) * c = i * c + c by rw [Nat.add_mul, Nat.one_mul]]; framecalc using hmlj
  · have hiEq : i = r := by rw [hiNat, hrNat] at hiGe; omega
    subst i; dsimp only [MemO] at hmlo
    simp only [Nat.sub_self, CaFullSlotsAt] at hmlo
    have hMat : (CaCtxFullAt L ctx st ari cs ⋆ CaMatFullAt st matPtr r c (pref (r * c)) ⋆ R) mlo :=
      by
      have hR : (CaMatRaw st matPtr ePtr r c (pref (r * c)) ⋆
          (CaCtxFullAt L ctx st ari cs ⋆ R)) mlo := by unfold CaMatRaw; framecalc using hmlo
      have hF := caMatRaw_to_full (m := mlo) (by simp only [pref, List.length_ofFn]) hr hc hR
      framecalc using hF
    exact hQ ari mlo hari hExtI hMat

/-! ## 3. `ca_mat_set_wp` (Fn 97) & `ca_mat_hilbert_wp` (Fn 98) -/

theorem ca_mat_set_wp (Γ : Env) (hSet : Γ.Has "ca_set" caSetFullSpec) :
    ∀ xs m Q X, caMatSetFullSpec xs m Q X → Func.wp Γ ca_mat_set.body xs m Q X := by
  rintro ⟨ctx, resPtr, matPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, r, c, es, R, hst, har, hwfEs, hm, hQ⟩
  dsimp only [Func.wp, ca_mat_set, ca_mat_set_body]
  by_cases hEq : resPtr = matPtr
  · subst hEq; simp only [↓reduceIte] at hm
    obtain ⟨ePtr, hlen, hr, hc, hmRaw⟩ := caMatFullAt_to_raw
      (by framecalc using hm : (CaMatFullAt st resPtr r c es ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
    wp_unfold
    refine ⟨BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
      BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ hmRaw, ?_⟩
    fbranch hbad _hok; · exact absurd rfl hbad
    refine ⟨BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ hmRaw,
      BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
    fbranch hbad2 _hok2; · exact absurd rfl hbad2
    have hF := caMatRaw_to_full hlen hr hc hmRaw
    refine (hQ 1#64 ar m (Or.inr rfl) har (ArenaState.Extends.refl ar)).1 rfl ?_
    simp only [↓reduceIte]; framecalc using hF
  · simp only [hEq, ↓reduceIte] at hm
    obtain ⟨eR, hr, hc, hmR⟩ := caMatFullSlot_to_raw
      (by framecalc using hm : (CaMatFullSlot resPtr r c ⋆
        (CaCtxFullAt L ctx st ar cs ⋆ CaMatFullAt st matPtr r c es ⋆ R)) m)
    obtain ⟨eM, hlen, _, _, hmM⟩ := caMatFullAt_to_raw
      (by framecalc using hmR : (CaMatFullAt st matPtr r c es ⋆
        (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR (r * c) ⋆
         CaCtxFullAt L ctx st ar cs ⋆ R)) m)
    have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
    have hrcNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    wp_unfold
    refine ⟨BitVec.ofNat 64 r, loadVal_cell64 (by framecalc using hmM),
      BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ hmM, ?_⟩
    fbranch hbad _hok; · exact absurd rfl hbad
    refine ⟨BitVec.ofNat 64 c, loadVal_cell64 (by framecalc using hmM),
      BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ hmM, ?_⟩
    fbranch hbad2 _hok2; · exact absurd rfl hbad2
    fbranch hbad3 _hok3; · exact absurd hbad3 hEq
    refine ⟨BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ hmM,
      BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ hmM, ?_⟩
    rw [bv64_mul_nat hr hc]
    let Inv : Nat × ArenaState → Prop := fun ⟨i, ari⟩ => i ≤ r * c ∧ ari.Wf ∧ ar.Extends ari
    let MemI : Nat × ArenaState → Mem 64 → Prop := fun ⟨i, ari⟩ =>
      CaCtxFullAt L ctx st ari cs ⋆ cell64 resPtr eR ⋆
      cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆
      CaFullArrayAt st eR (es.take i) ⋆
      CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * i)) (r * c - i) ⋆
      CaMatRaw st matPtr eM r c es ⋆ R
    refine wp_while_record (α := Nat × ArenaState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r * c - s.1) Inv MemI emp
      (fun J hJ => by
        wp_unfold
        refine hJ (0, ar) m ⟨Nat.zero_le _, har, ArenaState.Extends.refl ar⟩ ?_
        dsimp only [MemI]; simp only [List.take_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero,
          BitVec.add_zero]; framecalc using hmM)
      (fun J ⟨i, ari⟩ ml ⟨hiLe, hari, hExtI⟩ hml ih => ?_)
    have hiNat : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
    · have hiLtN : i < r * c := by rw [hiNat, hrcNat] at hiLt; exact hiLt
      dsimp only [MemI] at hml
      refine ⟨eR, loadVal_cell64 (by framecalc using hml),
        eM, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hml), ?_⟩
      rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
      rw [show r * c - i = 1 + (r * c - (i + 1)) by omega, caFullSlotsAt_add_eq,
        show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hml
      simp only [CaFullSlotsAt] at hml
      have hUp : (CaCtxFullAt L ctx st ari cs ⋆
          CaUnaryPre L st cs (eR + BitVec.ofNat 64 (144 * i)) (eM + BitVec.ofNat 64 (144 * i))
            (es[i]'(by omega))
            (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR (es.take i) ⋆
             CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1)) ⋆
             CaMatRaw st matPtr eM r c es ⋆ R)) ml := by
        obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
          (by framecalc using hml : (CaCtxFullAt L ctx st ari cs ⋆
            (CaFullSlot (eR + BitVec.ofNat 64 (144 * i)) ⋆
             (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR (es.take i) ⋆
              CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1)) ⋆
              CaMatRaw st matPtr eM r c es ⋆ R))) ml)
        exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
          caFullSlot_caReads_to_unaryPre (L := L) (st := st) (cs := cs) hB
            (fun mR hR => caMatRaw_getElem_reads st matPtr eM r c es (by omega : i < es.length)
              (R := cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR (es.take i) ⋆
                CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1)) ⋆ R)
              (by framecalc using hR))⟩
      refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
      refine ⟨L, st, ari, cs, es[i]'(by omega), _, hst, hari,
        hwfEs _ (List.getElem_mem (by omega)), hUp, fun rc1 ari1 m1 hrc1 hari1 hExt1 => ?_⟩
      dsimp only; refine ⟨fun h1 hm1 => ?_, fun h0 hm1 => ?_⟩
      · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
        wp_unfold; rw [bv64_ofNat_add_one (by omega)]
        have hMem' : (MemI (i + 1, ari1) ⋆ emp) m1 := by
          dsimp only [MemI]
          rw [List.take_succ_eq_append_getElem (by omega : i < es.length),
            caFullArrayAt_append_eq, List.length_take_of_le (by omega)]
          simp only [CaFullArrayAt]; framecalc using hm1
        exact ih (i + 1, ari1) m1 (by omega)
          ⟨by omega, hari1, ArenaState.Extends.trans hExtI hExt1⟩ hMem'
      · subst h0; fbranch _hok hbad
        · wp_unfold
          have hS := sep_mono (P' := CaFullSlotsAt eR (es.take i).length)
            (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
            (by framecalc using hm1 : (CaFullArrayAt st eR (es.take i) ⋆ _) m1)
          rw [List.length_take_of_le (by omega)] at hS
          obtain ⟨mR0, mO0, hu0, hd0, hR0, hO0⟩ := sep_iff.mp
            (by framecalc using hS :
              ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR i ⋆
                CaFullSlot (eR + BitVec.ofNat 64 (144 * i)) ⋆
                CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (i + 1))) (r * c - (i + 1))) ⋆
               (CaCtxFullAt L ctx st ari1 cs ⋆ CaMatRaw st matPtr eM r c es ⋆ R)) m1)
          have hSl : CaMatFullSlot resPtr r c mR0 := by
            refine ⟨eR, hr, hc, ?_⟩
            rw [show r * c = i + (1 + (r * c - (i + 1))) by omega,
              caFullSlotsAt_add_eq, caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide,
              bv64_mul_144_succ]
            simp only [CaFullSlotsAt]; framecalc using hR0
          have hTot := sep_iff.mpr ⟨mR0, mO0, hu0, hd0, hSl, hO0⟩
          have hMF := caMatRaw_to_full hlen hr hc
            (by framecalc using hTot : (CaMatRaw st matPtr eM r c es ⋆ _) m1)
          exact (hQ 0#64 ari1 m1 (Or.inl rfl) hari1 (ArenaState.Extends.trans hExtI hExt1)).2 rfl
            (by simp only [hEq, ↓reduceIte]; framecalc using hMF)
        · exact absurd rfl hbad
    · have hiEq : i = r * c := by rw [hiNat, hrcNat] at hiGe; omega
      subst hiEq; dsimp only [MemI] at hml
      simp only [Nat.sub_self, CaFullSlotsAt] at hml
      rw [show es.take (r * c) = es by rw [← hlen, List.take_length]] at hml
      have hRF : (CaMatFullAt st resPtr r c es ⋆
          (CaCtxFullAt L ctx st ari cs ⋆ CaMatRaw st matPtr eM r c es ⋆ R)) ml := by
        obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp
          (by framecalc using hml :
            ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR es) ⋆
             (CaCtxFullAt L ctx st ari cs ⋆ CaMatRaw st matPtr eM r c es ⋆ R)) ml)
        exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨eR, hlen, hr, hc, h1⟩, h2⟩
      have hMF := caMatRaw_to_full (m := ml) hlen hr hc
        (by framecalc using hRF : (CaMatRaw st matPtr eM r c es ⋆
          (CaCtxFullAt L ctx st ari cs ⋆ CaMatFullAt st resPtr r c es ⋆ R)) ml)
      exact (hQ 1#64 ari ml (Or.inr rfl) hari hExtI).1 rfl
        (by simp only [hEq, ↓reduceIte]; framecalc using hMF)

theorem ca_mat_hilbert_wp (Γ : Env)
    (hBi : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hInit : Γ.Has "ca_init" caInitFullSpec) :
    ∀ xs m Q X, caMatHilbertFullSpec xs m Q X → Func.wp Γ ca_mat_hilbert.body xs m Q X := by
  rintro ⟨ctx, matPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, r, c, R, hst, har, hm, hQ⟩
  obtain ⟨ePtr, hr, hc, hmRaw⟩ := caMatFullSlot_to_raw
    (by framecalc using hm : (CaMatFullSlot matPtr r c ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrNat : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcNat : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let fH : Nat → CaElemRef := fun k => .rat ((1 : Rat) / (((k / c) + (k % c) + 1 : Nat) : Rat))
  let pref : Nat → List CaElemRef := fun k => List.ofFn fun idx : Fin k => fH idx.1
  dsimp only [Func.wp, ca_mat_hilbert, ca_mat_hilbert_body]
  wp_unfold
  have hCtx0 : (CaCtxFullAt L ctx st ar cs ⋆
      (cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt ePtr (r * c) ⋆ R)) m := by
    framecalc using hmRaw
  refine ⟨L.polyPtr, caCtxFullAt_load_poly hCtx0, L.poolPtr, caCtxFullAt_load_pool hCtx0,
    BitVec.ofNat 64 r, loadVal_cell64 (by framecalc using hmRaw),
    BitVec.ofNat 64 c, loadVal_cell64 (by framecalc using hmRaw), ?_⟩
  let InvO : Nat × PoolState × ArenaState → Prop :=
    fun ⟨i, sti, ari⟩ => i ≤ r ∧ CaPolyStep st sti ar ari
  let MemO : Nat × PoolState × ArenaState → Mem 64 → Prop := fun ⟨i, sti, ari⟩ =>
    CaCtxFullAt L ctx sti ari cs ⋆ cell64 matPtr ePtr ⋆
    cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆
    CaFullArrayAt sti ePtr (pref (i * c)) ⋆
    CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * c))) (r * c - i * c) ⋆ R
  refine wp_while_record (α := Nat × PoolState × ArenaState)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r - s.1) InvO MemO emp
    (fun Jo hJo => by
      wp_unfold
      refine hJo (0, st, ar) m ⟨Nat.zero_le _, ⟨hst, PoolState.Extends.refl st, har,
        ArenaState.Extends.refl ar⟩⟩ ?_
      dsimp only [MemO, pref]; rw [Nat.zero_mul]
      simp only [List.ofFn_zero, CaFullArrayAt, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      framecalc using hmRaw)
    (fun Jo ⟨i, sti, ari⟩ mlo ⟨hiLe, hStepI⟩ hmlo iho => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtR : i < r := by rw [hiNat, hrNat] at hiLt; exact hiLt
    let InvJ : Nat × PoolState × ArenaState → Prop :=
      fun ⟨j, stj, arj⟩ => j ≤ c ∧ CaPolyStep st stj ar arj
    let MemJ : Nat × PoolState × ArenaState → Mem 64 → Prop := fun ⟨j, stj, arj⟩ =>
      CaCtxFullAt L ctx stj arj cs ⋆ cell64 matPtr ePtr ⋆
      cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆
      CaFullArrayAt stj ePtr (pref (i * c + j)) ⋆
      CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * c + j))) (r * c - (i * c + j)) ⋆ R
    refine wp_while_record (α := Nat × PoolState × ArenaState)
      (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => c - s.1) InvJ MemJ emp
      (fun Jj hJj => by
        wp_unfold
        exact hJj (0, sti, ari) mlo ⟨Nat.zero_le _, hStepI⟩
          (by dsimp only [MemJ]; dsimp only [MemO] at hmlo; simp only
            [Nat.add_zero]; framecalc using hmlo))
      (fun Jj ⟨j, stj, arj⟩ mlj ⟨hjLe, hStepJ⟩ hmlj ihj => ?_)
    have hjNat : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Blocks.get]; wp_unfold; fbranch hjLt hjGe
    · have hjLtC : j < c := by rw [hjNat, hcNat] at hjLt; exact hjLt
      have hidxLt : i * c + j < r * c := by
        calc i * c + j < i * c + c := by omega
          _ = (i + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ r * c := Nat.mul_le_mul_right c (by omega)
      have hij1Bv : BitVec.ofNat 64 i + BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (i + j + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hij1Int : (BitVec.ofNat 64 (i + j + 1)).toInt = ((i + j + 1 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : 2 * (i + j + 1) < 2 ^ 64) h)]
      rw [hij1Bv]
      dsimp only [MemJ] at hmlj
      obtain ⟨Fp, hSpP, hMonoP, hReP⟩ := caCtxFullAt_split_pool
        (by framecalc using hmlj : (CaCtxFullAt L ctx stj arj cs ⋆ _) mlj)
      refine wp_call_spec hBi ?_; dsimp only [vals, Arg.val]
      refine ⟨stj, _, hStepJ.1, by framecalc using hSpP, fun d st1 m1 hst1 hExt1 hdDen hm1 => ?_⟩
      dsimp only
      have hm1Ctx : (CaCtxFullAt L ctx st1 arj cs ⋆ cell64 matPtr ePtr ⋆
          cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆
          CaFullArrayAt st1 ePtr (pref (i * c + j)) ⋆
          CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * c + j))) (r * c - (i * c + j)) ⋆
          R) m1 := by
        have h1 := sep_mono (P' := Fp st1) (fun _ h => hMonoP stj st1 _ hExt1 h)
          (by framecalc using hm1 : (Fp stj ⋆ _) m1)
        have h2 := hReP st1 _ m1 (by framecalc using h1)
        have h3 := sep_mono (P' := CaFullArrayAt st1 ePtr (pref (i * c + j)))
          (fun _ h => CaFullArrayAt.mono hExt1 h)
          (by dsimp only [pref, fH] at h2 ⊢; framecalc using h2 :
            (CaFullArrayAt stj ePtr (pref (i * c + j)) ⋆ _) m1)
        framecalc using h3
      fbranch hd0 hdNz
      · wp_unfold
        have hS := sep_mono (P' := CaFullSlotsAt ePtr (pref (i * c + j)).length)
          (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
          (by framecalc using hm1Ctx : (CaFullArrayAt st1 ePtr (pref (i * c + j)) ⋆ _) m1)
        rw [show (pref (i * c + j)).length = i * c + j by simp [pref]] at hS
        obtain ⟨mM, mO, hu, hd, hM, hO⟩ := sep_iff.mp
          (by framecalc using hS :
            ((cell64 matPtr ePtr ⋆ cell64 (matPtr + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (matPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt ePtr (i * c + j) ⋆
              CaFullSlotsAt (ePtr + BitVec.ofNat 64 (144 * (i * c + j))) (r * c - (i * c + j))) ⋆
             (CaCtxFullAt L ctx st1 arj cs ⋆ R)) m1)
        have hSl : CaMatFullSlot matPtr r c mM := by
          refine ⟨ePtr, hr, hc, ?_⟩
          rw [show r * c = (i * c + j) + (r * c - (i * c + j)) by omega, caFullSlotsAt_add_eq]
          framecalc using hM
        have hTot := sep_iff.mpr ⟨mM, mO, hu, hd, hSl, hO⟩
        exact (hQ 0#64 st1 arj m1 (Or.inl rfl)
          ⟨hst1, PoolState.Extends.trans hStepJ.2.1 hExt1, hStepJ.2.2.1, hStepJ.2.2.2⟩).2 rfl
          (by framecalc using hTot)
      · wp_unfold
        have hdVal : BigInt.Denotes st1 d ((i + j + 1 : Nat) : Int) := by
          rcases hdDen with rfl | hDen
          · exact absurd rfl hdNz
          · rwa [hij1Int] at hDen
        refine ⟨ePtr, loadVal_cell64 (by framecalc using hm1Ctx), ?_⟩
        rw [bv64_mul_add_nat (by omega) hc (by omega),
          show BitVec.ofNat 64 (i * c + j) * 144 =
            BitVec.ofNat 64 (144 * (i * c + j)) from bv64_mul_144_eq _]
        rw [show r * c - (i * c + j) = 1 + (r * c - (i * c + j + 1)) by omega,
          caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hm1Ctx
        simp only [CaFullSlotsAt] at hm1Ctx
        obtain ⟨ar1, har1, hExtA1, hm1Hdr⟩ := caCtxFullAt_retire_slot hStepJ.2.2.1
          (by framecalc using hm1Ctx : (CaCtxFullAt L ctx st1 arj cs ⋆
            CaFullSlot (ePtr + BitVec.ofNat 64 (144 * (i * c + j))) ⋆ _) m1)
        refine wp_call_spec hInit ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, _, hst1, by framecalc using hm1Hdr, fun m2 hm2 => ?_⟩
        dsimp only; wp_unfold
        obtain ⟨hok0, hok1, hm3⟩ := caInitAt_store_unit_frac (n := i + j + 1) (by omega) hdVal
          (by framecalc using hm2 :
            (CaInitAt st1 (ePtr + BitVec.ofNat 64 (144 * (i * c + j))) ⋆ _) m2)
        rw [show (16 : BitVec 64) = 16#64 from rfl, show (3 : BitVec 64) = 3#64 from rfl,
          show (24 : BitVec 64) = 24#64 from rfl]
        refine ⟨hok0, hok1, ?_⟩
        rw [bv64_ofNat_add_one (by omega)]
        let m3 :=
          storeMem (storeMem m2 i64 (ePtr + BitVec.ofNat 64 (144 * (i * c + j)) + 16#64) 3#64)
          i64 (ePtr + BitVec.ofNat 64 (144 * (i * c + j)) + 24#64) d
        have hm3' : (CaFullAt st1 (ePtr + BitVec.ofNat 64 (144 * (i * c + j)))
            (.rat ((1 : Rat) / ((i + j + 1 : Nat) : Rat))) ⋆ _) m3 := hm3
        have hdiv : (i * c + j) / c = i := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjLtC, Nat.add_zero]
        have hmod : (i * c + j) % c = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjLtC]
        have hf : fH (i * c + j) = .rat ((1 : Rat) / ((i + j + 1 : Nat) : Rat)) := by
          dsimp only [fH]; rw [hdiv, hmod]
        refine ihj (j + 1, st1, ar1) m3 (by omega)
          ⟨by omega, ⟨hst1, PoolState.Extends.trans hStepJ.2.1 hExt1, har1,
            ArenaState.Extends.trans hStepJ.2.2.2 hExtA1⟩⟩ ?_
        dsimp only [MemJ]
        rw [show i * c + (j + 1) = (i * c + j) + 1 by omega,
          show pref (i * c + j + 1) = pref (i * c + j) ++
            [.rat ((1 : Rat) / ((i + j + 1 : Nat) : Rat))] by
            rw [← hf]; exact list_ofFn_succ_append fH,
          caFullArrayAt_append_eq, show (pref (i * c + j)).length = i * c + j by simp [pref]]
        simp only [CaFullArrayAt]; dsimp only [pref, fH] at hm3' ⊢; framecalc using hm3'
    · have hjEq : j = c := by rw [hjNat, hcNat] at hjGe; omega
      subst j; rw [bv64_ofNat_add_one (by omega)]
      refine iho (i + 1, stj, arj) mlj (by omega) ⟨by omega, hStepJ⟩ ?_
      dsimp only [MemO]; dsimp only [MemJ] at hmlj
      rw [show (i + 1) * c = i * c + c by rw [Nat.add_mul, Nat.one_mul]]; framecalc using hmlj
  · have hiEq : i = r := by rw [hiNat, hrNat] at hiGe; omega
    subst i; dsimp only [MemO] at hmlo
    simp only [Nat.sub_self, CaFullSlotsAt] at hmlo
    have hMat :
      (CaCtxFullAt L ctx sti ari cs ⋆ CaMatFullAt sti matPtr r c (pref (r * c)) ⋆ R) mlo := by
      have hR : (CaMatRaw sti matPtr ePtr r c (pref (r * c)) ⋆
          (CaCtxFullAt L ctx sti ari cs ⋆ R)) mlo := by unfold CaMatRaw; framecalc using hmlo
      have hF := caMatRaw_to_full (m := mlo) (by simp only [pref, List.length_ofFn]) hr hc hR
      framecalc using hF
    exact (hQ 1#64 sti ari mlo (Or.inr rfl) hStepI).1 rfl hMat

/-! ## 5. `ca_mat_sub_wp` (Fn 101) -/

private def caMatSubRest (resPtr aPtr bPtr : BitVec 64) (r c : Nat) (esA esB : List CaElemRef)
    (st : PoolState) : Mem 64 → Prop :=
  if resPtr = aPtr then if resPtr = bPtr then emp else CaMatFullAt st bPtr r c esB
  else if resPtr = bPtr then CaMatFullAt st aPtr r c esA
  else if aPtr = bPtr then CaMatFullAt st aPtr r c esA
  else CaMatFullAt st aPtr r c esA ⋆ CaMatFullAt st bPtr r c esB

private theorem caMatSub_repack_slot {resPtr eR : BitVec 64} {r c k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hr : r < 2 ^ 16) (hc : c < 2 ^ 16) (hk : k < r * c)
    (hm : (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR k ⋆
      CaFullSlot (eR + BitVec.ofNat 64 (144 * k)) ⋆
      CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (k + 1))) (r * c - (k + 1)) ⋆ F) m) :
    (CaMatFullSlot resPtr r c ⋆ F) m := by
  obtain ⟨mM, mO, hu, hd, hM, hO⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
        cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullSlotsAt eR k ⋆
        CaFullSlot (eR + BitVec.ofNat 64 (144 * k)) ⋆
        CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (k + 1))) (r * c - (k + 1))) ⋆ F) m)
  refine sep_iff.mpr ⟨mM, mO, hu, hd, ⟨eR, hr, hc, ?_⟩, hO⟩
  rw [show r * c = k + (1 + (r * c - (k + 1))) by omega,
    caFullSlotsAt_add_eq, caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide, bv64_mul_144_succ]
  simp only [CaFullSlotsAt]; framecalc using hM

private theorem caMatSub_repack_full {st : PoolState} {resPtr eR : BitVec 64} {r c : Nat}
    {out : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hout : out.length = r * c) (hr : r < 2 ^ 16) (hc : c < 2 ^ 16)
    (hm : (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR out ⋆ F) m) :
    (CaMatFullAt st resPtr r c out ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp
    (by framecalc using hm :
      ((cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
        cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt st eR out) ⋆ F) m)
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨eR, hout, hr, hc, h1⟩, h2⟩

private theorem caMatSub_step_append {s s'' : PoolState} {eR : BitVec 64}
    {out : List CaElemRef} {xr : CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hExt : s.Extends s'')
    (hm : (CaFullAt s'' (eR + BitVec.ofNat 64 (144 * out.length)) xr ⋆
      CaFullArrayAt s eR out ⋆ F) m) :
    (CaFullArrayAt s'' eR (out ++ [xr]) ⋆ F) m := by
  have h1 := sep_mono (P' := CaFullArrayAt s'' eR out) (fun _ h => CaFullArrayAt.mono hExt h)
    (by framecalc using hm : (CaFullArrayAt s eR out ⋆ _) m)
  rw [caFullArrayAt_append_eq]; simp only [CaFullArrayAt]; framecalc using h1

private theorem caMatSub_drop_slots {s : PoolState} {eR : BitVec 64}
    {out es : List CaElemRef} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (CaFullArrayAt s eR out ⋆
      CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
        (es.drop (out.length + 1)) ⋆ F) m) :
    (CaFullSlotsAt eR out.length ⋆
      CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
        (es.length - (out.length + 1)) ⋆ F) m := by
  have hS1 := sep_mono (P' := CaFullSlotsAt eR out.length)
    (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
    (by framecalc using hm : (CaFullArrayAt s eR out ⋆ _) m)
  have hS2 := sep_mono (P' := CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
      (es.drop (out.length + 1)).length)
    (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
    (by framecalc using hS1 : (CaFullArrayAt s
      (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (es.drop (out.length + 1)) ⋆ _) m)
  rw [List.length_drop] at hS2; framecalc using hS2

/-- Unify all 5 aliasing cases of `caMatSubFullSpec` into a streaming loop invariant `Pack`. -/
private theorem caMatSub_unpack_raw {L : CaCtxLayout} {st : PoolState}
    {resPtr aPtr bPtr : BitVec 64} {r c : Nat} {esA esB : List CaElemRef}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ((if resPtr = aPtr then
        if resPtr = bPtr then fun m0 => esA = esB ∧ CaMatFullAt st resPtr r c esA m0
        else CaMatFullAt st resPtr r c esA ⋆ CaMatFullAt st bPtr r c esB
      else if resPtr = bPtr then CaMatFullAt st resPtr r c esB ⋆ CaMatFullAt st aPtr r c esA
      else if aPtr = bPtr then
        fun m0 => esA = esB ∧ (CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r c esA) m0
      else CaMatFullSlot resPtr r c ⋆ CaMatFullAt st aPtr r c esA ⋆ CaMatFullAt st bPtr r c esB) ⋆
      R) m) :
    ∃ (eR eA eB : BitVec 64) (Pack : PoolState → List CaElemRef → Mem 64 → Prop),
      r < 2 ^ 16 ∧ c < 2 ^ 16 ∧ esA.length = r * c ∧ esB.length = r * c ∧
      (Pack st [] ⋆ R) m ∧
      (∀ st' out F mx, out.length ≤ r * c → (Pack st' out ⋆ F) mx →
        loadVal mx i64 resPtr = some eR ∧
        loadVal mx i64 (resPtr + 8#64) = some (BitVec.ofNat 64 r) ∧
        loadVal mx i64 (resPtr + 16#64) = some (BitVec.ofNat 64 c) ∧
        loadVal mx i64 aPtr = some eA ∧
        loadVal mx i64 (aPtr + 8#64) = some (BitVec.ofNat 64 r) ∧
        loadVal mx i64 (aPtr + 16#64) = some (BitVec.ofNat 64 c) ∧
        loadVal mx i64 bPtr = some eB ∧
        loadVal mx i64 (bPtr + 8#64) = some (BitVec.ofNat 64 r) ∧
        loadVal mx i64 (bPtr + 16#64) = some (BitVec.ofNat 64 c)) ∧
      (∀ st' cs' out, out.length < r * c → ∀ (hiA : out.length < esA.length)
          (hiB : out.length < esB.length) F mx,
        (Pack st' out ⋆ F) mx →
        ∃ StepF : PoolState → Mem 64 → Prop,
          (CaBinPre L st' cs' (eR + BitVec.ofNat 64 (144 * out.length))
            (eA + BitVec.ofNat 64 (144 * out.length))
            (eB + BitVec.ofNat 64 (144 * out.length))
            (esA[out.length]'hiA) (esB[out.length]'hiB)
            (StepF st' ⋆ F)) mx ∧
          (∀ st'' xr m1, st'.Extends st'' →
            (CaFullAt st'' (eR + BitVec.ofNat 64 (144 * out.length)) xr ⋆ StepF st' ⋆ F) m1 →
            (Pack st'' (out ++ [xr]) ⋆ F) m1) ∧
          (∀ st'' m1, st'.Extends st'' →
            (CaFullSlot (eR + BitVec.ofNat 64 (144 * out.length)) ⋆ StepF st' ⋆ F) m1 →
            (CaMatFullSlot resPtr r c ⋆ caMatSubRest resPtr aPtr bPtr r c esA esB st'' ⋆ F) m1)) ∧
      (∀ st' out F mx, out.length = r * c → (Pack st' out ⋆ F) mx →
        (CaMatFullAt st' resPtr r c out ⋆ caMatSubRest resPtr aPtr bPtr r c esA esB st' ⋆ F) mx) :=
          by
  let hdr := fun (p e : BitVec 64) =>
    cell64 p e ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 c)
  by_cases h1 : resPtr = aPtr
  · by_cases h2 : resPtr = bPtr
    · subst h1; subst h2; simp only [↓reduceIte] at hm
      obtain ⟨m1, m2, hu, hd, ⟨hAB, hM⟩, hR⟩ := sep_iff.mp hm; subst hAB
      obtain ⟨eR, hlen, hr, hc, hRaw⟩ := caMatFullAt_to_raw (sep_iff.mpr ⟨m1, m2, hu, hd, hM, hR⟩)
      refine ⟨eR, eR, eR, fun s out => hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
          CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esA.drop out.length),
        hr, hc, hlen, hlen,
        by dsimp only [hdr]; unfold CaMatRaw at hRaw
           simp only [CaFullArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.drop_zero]
           framecalc using hRaw,
        fun s out F mx _ hmx => by
          dsimp only [hdr] at hmx
          exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx)⟩,
        fun s cs' out hi hiA hiB F mx hmx => by
          dsimp only at hmx
          rw [List.drop_eq_getElem_cons (by omega : out.length < esA.length)] at hmx
          simp only [CaFullArrayAt, bv64_mul_144_succ] at hmx
          refine ⟨fun s' => hdr resPtr eR ⋆ CaFullArrayAt s' eR out ⋆
              CaFullArrayAt s' (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                (esA.drop (out.length + 1)), ?_, fun s'' xr m1 hExt hm1 => ?_,
              fun s'' m1 hExt hm1 => ?_⟩
          · dsimp only; unfold CaBinPre; simp only [↓reduceIte]
            obtain ⟨mE, mO, hu, hd, hE, hO⟩ := sep_iff.mp
              (by framecalc using hmx :
                (CaFullAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esA[out.length]'(by omega)) ⋆
                 ((hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                   CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                     (esA.drop (out.length + 1))) ⋆ F)) mx)
            exact sep_iff.mpr ⟨mE, mO, hu, hd, ⟨trivial, hE⟩, ⟨fun h => absurd rfl h,
              fun h => absurd rfl h, hO⟩⟩
          · dsimp only [hdr] at hm1 ⊢
            have hA1 := caMatSub_step_append (m := m1) hExt (by framecalc using hm1)
            have hA2 := sep_mono (P' := CaFullArrayAt s''
                (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (esA.drop (out.length + 1)))
              (fun _ h => CaFullArrayAt.mono hExt h)
              (by framecalc using hA1 : (CaFullArrayAt s
                (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (esA.drop (out.length + 1)) ⋆ _) m1)
            rw [List.length_append, List.length_singleton]; framecalc using hA2
          · dsimp only [hdr] at hm1; unfold caMatSubRest; simp only [↓reduceIte]
            have hS2 := caMatSub_drop_slots (m := m1) (by framecalc using hm1)
            rw [hlen] at hS2
            have hTot := caMatSub_repack_slot (m := m1) hr hc hi (by framecalc using hS2)
            framecalc using hTot,
        fun s out F mx hout hmx => by
          dsimp only [hdr] at hmx; unfold caMatSubRest; simp only [↓reduceIte]
          rw [show esA.drop out.length = [] from List.drop_of_length_le (by omega)] at hmx
          simp only [CaFullArrayAt] at hmx
          have hF := caMatRaw_to_full hout hr hc
            (by unfold CaMatRaw; framecalc using hmx : (CaMatRaw s resPtr eR r c out ⋆ F) mx)
          framecalc using hF⟩
    · subst h1; simp only [↓reduceIte, h2] at hm
      obtain ⟨eR, hlenA, hr, hc, hRawA⟩ := caMatFullAt_to_raw
        (by framecalc using hm :
          (CaMatFullAt st resPtr r c esA ⋆ (CaMatFullAt st bPtr r c esB ⋆ R)) m)
      obtain ⟨eB, hlenB, _, _, hRawB⟩ := caMatFullAt_to_raw
        (by framecalc using hRawA : (CaMatFullAt st bPtr r c esB ⋆
          (CaMatRaw st resPtr eR r c esA ⋆ R)) m)
      refine ⟨eR, eR, eB, fun s out => hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
          CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esA.drop out.length) ⋆
          CaMatRaw s bPtr eB r c esB,
        hr, hc, hlenA, hlenB,
        by dsimp only [hdr]; unfold CaMatRaw at hRawB
           simp only [CaFullArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.drop_zero]
           unfold CaMatRaw; framecalc using hRawB,
        fun s out F mx _ hmx => by
          dsimp only [hdr] at hmx
          have hB : (CaMatRaw s bPtr eB r c esB ⋆
              (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt s eR out ⋆
               CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esA.drop out.length) ⋆
                 F)) mx := by
            framecalc using hmx
          exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            caMatRaw_load_entries _ _ _ _ _ _ hB, caMatRaw_load_r _ _ _ _ _ _ hB,
            caMatRaw_load_c _ _ _ _ _ _ hB⟩,
        fun s cs' out hi hiA hiB F mx hmx => by
          dsimp only at hmx
          rw [List.drop_eq_getElem_cons (by omega : out.length < esA.length)] at hmx
          simp only [CaFullArrayAt, bv64_mul_144_succ] at hmx
          refine ⟨fun s' => hdr resPtr eR ⋆ CaFullArrayAt s' eR out ⋆
              CaFullArrayAt s' (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                (esA.drop (out.length + 1)) ⋆ CaMatRaw s' bPtr eB r c esB, ?_,
              fun s'' xr m1 hExt hm1 => ?_, fun s'' m1 hExt hm1 => ?_⟩
          · dsimp only
            obtain ⟨mE, mO, hu, hd, hE, hO⟩ := sep_iff.mp
              (by framecalc using hmx :
                (CaFullAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esA[out.length]'(by omega)) ⋆
                 ((hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                   CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                     (esA.drop (out.length + 1)) ⋆ CaMatRaw s bPtr eB r c esB) ⋆ F)) mx)
            exact caFullAt_caReads_to_binPre_self (L := L) (st := s) (cs := cs')
              (sep_iff.mpr ⟨mE, mO, hu, hd, hE, hO⟩)
              (fun mR hR => caMatRaw_getElem_reads s bPtr eB r c esB (by omega)
                (R := hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                  CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                    (esA.drop (out.length + 1)) ⋆ F)
                (by framecalc using hR))
          · dsimp only [hdr] at hm1 ⊢
            have hA1 := caMatSub_step_append (m := m1) hExt (by framecalc using hm1)
            have hA2 := sep_mono (P' := CaFullArrayAt s''
                (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (esA.drop (out.length + 1)))
              (fun _ h => CaFullArrayAt.mono hExt h)
              (by framecalc using hA1 : (CaFullArrayAt s
                (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (esA.drop (out.length + 1)) ⋆ _) m1)
            have hB' := sep_mono (P' := CaMatRaw s'' bPtr eB r c esB)
              (fun _ h => CaMatRaw.mono hExt h)
              (by framecalc using hA2 : (CaMatRaw s bPtr eB r c esB ⋆ _) m1)
            rw [List.length_append, List.length_singleton]; framecalc using hB'
          · dsimp only [hdr] at hm1; unfold caMatSubRest; simp only [↓reduceIte, h2]
            have hS2 := caMatSub_drop_slots (m := m1) (by framecalc using hm1)
            have hB' := sep_mono (P' := CaMatRaw s'' bPtr eB r c esB)
              (fun _ h => CaMatRaw.mono hExt h)
              (by framecalc using hS2 : (CaMatRaw s bPtr eB r c esB ⋆ _) m1)
            rw [hlenA] at hB'
            have hTot := caMatSub_repack_slot (m := m1) hr hc hi (by framecalc using hB')
            have hBF := caMatRaw_to_full (m := m1) hlenB hr hc
              (by framecalc using hTot :
                (CaMatRaw s'' bPtr eB r c esB ⋆ (CaMatFullSlot resPtr r c ⋆ F)) m1)
            framecalc using hBF,
        fun s out F mx hout hmx => by
          dsimp only [hdr] at hmx; unfold caMatSubRest; simp only [↓reduceIte, h2]
          rw [show esA.drop out.length = [] from List.drop_of_length_le (by omega)] at hmx
          simp only [CaFullArrayAt] at hmx
          have h1 := caMatSub_repack_full (m := mx) hout hr hc (by framecalc using hmx)
          have h2' := caMatRaw_to_full (m := mx) hlenB hr hc
            (by framecalc using h1 :
              (CaMatRaw s bPtr eB r c esB ⋆ (CaMatFullAt s resPtr r c out ⋆ F)) mx)
          framecalc using h2'⟩
  · by_cases h2 : resPtr = bPtr
    · subst h2; simp only [h1, ↓reduceIte] at hm
      obtain ⟨eR, hlenB, hr, hc, hRawB⟩ := caMatFullAt_to_raw
        (by framecalc using hm :
          (CaMatFullAt st resPtr r c esB ⋆ (CaMatFullAt st aPtr r c esA ⋆ R)) m)
      obtain ⟨eA, hlenA, _, _, hRawA⟩ := caMatFullAt_to_raw
        (by framecalc using hRawB : (CaMatFullAt st aPtr r c esA ⋆
          (CaMatRaw st resPtr eR r c esB ⋆ R)) m)
      refine ⟨eR, eA, eR, fun s out => hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
          CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esB.drop out.length) ⋆
          CaMatRaw s aPtr eA r c esA,
        hr, hc, hlenA, hlenB,
        by dsimp only [hdr]; unfold CaMatRaw at hRawA
           simp only [CaFullArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, List.drop_zero]
           unfold CaMatRaw; framecalc using hRawA,
        fun s out F mx _ hmx => by
          dsimp only [hdr] at hmx
          have hA : (CaMatRaw s aPtr eA r c esA ⋆
              (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
               cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt s eR out ⋆
               CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esB.drop out.length) ⋆
                 F)) mx := by
            framecalc using hmx
          exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx), caMatRaw_load_entries _ _ _ _ _ _ hA,
            caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
            loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
            loadVal_cell64 (by framecalc using hmx)⟩,
        fun s cs' out hi hiA hiB F mx hmx => by
          dsimp only at hmx
          rw [List.drop_eq_getElem_cons (by omega : out.length < esB.length)] at hmx
          simp only [CaFullArrayAt, bv64_mul_144_succ] at hmx
          refine ⟨fun s' => hdr resPtr eR ⋆ CaFullArrayAt s' eR out ⋆
              CaFullArrayAt s' (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                (esB.drop (out.length + 1)) ⋆ CaMatRaw s' aPtr eA r c esA, ?_,
              fun s'' xr m1 hExt hm1 => ?_, fun s'' m1 hExt hm1 => ?_⟩
          · dsimp only
            obtain ⟨mE, mO, hu, hd, hE, hO⟩ := sep_iff.mp
              (by framecalc using hmx :
                (CaFullAt s (eR + BitVec.ofNat 64 (144 * out.length)) (esB[out.length]'(by omega)) ⋆
                 ((hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                   CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                     (esB.drop (out.length + 1)) ⋆ CaMatRaw s aPtr eA r c esA) ⋆ F)) mx)
            exact caFullAt_caReads_to_binPre_self_right (L := L) (st := s) (cs := cs')
              (sep_iff.mpr ⟨mE, mO, hu, hd, hE, hO⟩)
              (fun mR hR => caMatRaw_getElem_reads s aPtr eA r c esA (by omega)
                (R := hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                  CaFullArrayAt s (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                    (esB.drop (out.length + 1)) ⋆ F)
                (by framecalc using hR))
          · dsimp only [hdr] at hm1 ⊢
            have hA1 := caMatSub_step_append (m := m1) hExt (by framecalc using hm1)
            have hA2 := sep_mono (P' := CaFullArrayAt s''
                (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (esB.drop (out.length + 1)))
              (fun _ h => CaFullArrayAt.mono hExt h)
              (by framecalc using hA1 : (CaFullArrayAt s
                (eR + BitVec.ofNat 64 (144 * (out.length + 1))) (esB.drop (out.length + 1)) ⋆ _) m1)
            have hA' := sep_mono (P' := CaMatRaw s'' aPtr eA r c esA)
              (fun _ h => CaMatRaw.mono hExt h)
              (by framecalc using hA2 : (CaMatRaw s aPtr eA r c esA ⋆ _) m1)
            rw [List.length_append, List.length_singleton]; framecalc using hA'
          · dsimp only [hdr] at hm1; unfold caMatSubRest; simp only [h1, ↓reduceIte]
            have hS2 := caMatSub_drop_slots (m := m1) (by framecalc using hm1)
            have hA' := sep_mono (P' := CaMatRaw s'' aPtr eA r c esA)
              (fun _ h => CaMatRaw.mono hExt h)
              (by framecalc using hS2 : (CaMatRaw s aPtr eA r c esA ⋆ _) m1)
            rw [hlenB] at hA'
            have hTot := caMatSub_repack_slot (m := m1) hr hc hi (by framecalc using hA')
            have hAF := caMatRaw_to_full (m := m1) hlenA hr hc
              (by framecalc using hTot :
                (CaMatRaw s'' aPtr eA r c esA ⋆ (CaMatFullSlot resPtr r c ⋆ F)) m1)
            framecalc using hAF,
        fun s out F mx hout hmx => by
          dsimp only [hdr] at hmx; unfold caMatSubRest; simp only [h1, ↓reduceIte]
          rw [show esB.drop out.length = [] from List.drop_of_length_le (by omega)] at hmx
          simp only [CaFullArrayAt] at hmx
          have h1' := caMatSub_repack_full (m := mx) hout hr hc (by framecalc using hmx)
          have h2' := caMatRaw_to_full (m := mx) hlenA hr hc
            (by framecalc using h1' :
              (CaMatRaw s aPtr eA r c esA ⋆ (CaMatFullAt s resPtr r c out ⋆ F)) mx)
          framecalc using h2'⟩
    · by_cases h3 : aPtr = bPtr
      · subst h3; simp only [h1, ↓reduceIte] at hm
        obtain ⟨m1, m2, hu, hd, ⟨hAB, hP⟩, hR⟩ := sep_iff.mp hm; subst hAB
        have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hR⟩
        obtain ⟨eR, hr, hc, hSlR⟩ := caMatFullSlot_to_raw
          (by framecalc using h0 : (CaMatFullSlot resPtr r c ⋆ (CaMatFullAt st aPtr r c esA ⋆ R)) m)
        obtain ⟨eA, hlenA, _, _, hRawA⟩ := caMatFullAt_to_raw
          (by framecalc using hSlR : (CaMatFullAt st aPtr r c esA ⋆ _) m)
        refine ⟨eR, eA, eA, fun s out => hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
            CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * out.length)) (r * c - out.length) ⋆
            CaMatRaw s aPtr eA r c esA,
          hr, hc, hlenA, hlenA,
          by dsimp only [hdr]
             simp only [CaFullArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
             framecalc using hRawA,
          fun s out F mx _ hmx => by
            dsimp only [hdr] at hmx
            have hA : (CaMatRaw s aPtr eA r c esA ⋆
                (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt s eR out ⋆
                 CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * out.length)) (r * c - out.length) ⋆
                   F)) mx := by
              framecalc using hmx
            exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
              loadVal_cell64 (by framecalc using hmx), caMatRaw_load_entries _ _ _ _ _ _ hA,
              caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
              caMatRaw_load_entries _ _ _ _ _ _ hA, caMatRaw_load_r _ _ _ _ _ _ hA,
              caMatRaw_load_c _ _ _ _ _ _ hA⟩,
          fun s cs' out hi hiA hiB F mx hmx => by
            dsimp only at hmx
            rw [show r * c - out.length = 1 + (r * c - (out.length + 1)) by omega,
              caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmx
            simp only [CaFullSlotsAt] at hmx
            refine ⟨fun s' => hdr resPtr eR ⋆ CaFullArrayAt s' eR out ⋆
                CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                  (r * c - (out.length + 1)) ⋆
                CaMatRaw s' aPtr eA r c esA, ?_, fun s'' xr m1 hExt hm1 => ?_,
                fun s'' m1 hExt hm1 => ?_⟩
            · dsimp only
              exact caFullSlot_caReads_to_binPre_disj (L := L) (st := s) (cs := cs')
                (by framecalc using hmx : (CaFullSlot (eR + BitVec.ofNat 64 (144 * out.length)) ⋆
                  ((hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                      (r * c - (out.length + 1)) ⋆ CaMatRaw s aPtr eA r c esA) ⋆ F)) mx)
                (fun mR hR => caMatRaw_getElem_reads s aPtr eA r c esA (by omega)
                  (R := hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                      (r * c - (out.length + 1)) ⋆ F) (by framecalc using hR))
                (fun mR hR => caMatRaw_getElem_reads s aPtr eA r c esA (by omega)
                  (R := hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                      (r * c - (out.length + 1)) ⋆ F) (by framecalc using hR))
            · dsimp only [hdr] at hm1 ⊢
              have hA1 := caMatSub_step_append (m := m1) hExt (by framecalc using hm1)
              have hA' := sep_mono (P' := CaMatRaw s'' aPtr eA r c esA)
                (fun _ h => CaMatRaw.mono hExt h)
                (by framecalc using hA1 : (CaMatRaw s aPtr eA r c esA ⋆ _) m1)
              rw [List.length_append, List.length_singleton]; framecalc using hA'
            · dsimp only [hdr] at hm1; unfold caMatSubRest; simp only [h1, ↓reduceIte]
              have hS1 := sep_mono (P' := CaFullSlotsAt eR out.length)
                (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
                (by framecalc using hm1 : (CaFullArrayAt s eR out ⋆ _) m1)
              have hA' := sep_mono (P' := CaMatRaw s'' aPtr eA r c esA)
                (fun _ h => CaMatRaw.mono hExt h)
                (by framecalc using hS1 : (CaMatRaw s aPtr eA r c esA ⋆ _) m1)
              have hTot := caMatSub_repack_slot (m := m1) hr hc hi (by framecalc using hA')
              have hAF := caMatRaw_to_full (m := m1) hlenA hr hc
                (by framecalc using hTot :
                  (CaMatRaw s'' aPtr eA r c esA ⋆ (CaMatFullSlot resPtr r c ⋆ F)) m1)
              framecalc using hAF,
          fun s out F mx hout hmx => by
            dsimp only [hdr] at hmx; unfold caMatSubRest; simp only [h1, ↓reduceIte]
            rw [hout, Nat.sub_self] at hmx; simp only [CaFullSlotsAt] at hmx
            have h1' := caMatSub_repack_full (m := mx) hout hr hc (by framecalc using hmx)
            have h2' := caMatRaw_to_full (m := mx) hlenA hr hc
              (by framecalc using h1' :
                (CaMatRaw s aPtr eA r c esA ⋆ (CaMatFullAt s resPtr r c out ⋆ F)) mx)
            framecalc using h2'⟩
      · simp only [h1, h2, h3, ↓reduceIte] at hm
        obtain ⟨eR, hr, hc, hSlR⟩ := caMatFullSlot_to_raw
          (by framecalc using hm : (CaMatFullSlot resPtr r c ⋆
            (CaMatFullAt st aPtr r c esA ⋆ CaMatFullAt st bPtr r c esB ⋆ R)) m)
        obtain ⟨eA, hlenA, _, _, hRawA⟩ := caMatFullAt_to_raw
          (by framecalc using hSlR : (CaMatFullAt st aPtr r c esA ⋆ _) m)
        obtain ⟨eB, hlenB, _, _, hRawB⟩ := caMatFullAt_to_raw
          (by framecalc using hRawA : (CaMatFullAt st bPtr r c esB ⋆ _) m)
        refine ⟨eR, eA, eB, fun s out => hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
            CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * out.length)) (r * c - out.length) ⋆
            CaMatRaw s aPtr eA r c esA ⋆ CaMatRaw s bPtr eB r c esB,
          hr, hc, hlenA, hlenB,
          by dsimp only [hdr]
             simp only [CaFullArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
             framecalc using hRawB,
          fun s out F mx _ hmx => by
            dsimp only [hdr] at hmx
            have hA : (CaMatRaw s aPtr eA r c esA ⋆
                (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt s eR out ⋆
                 CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * out.length)) (r * c - out.length) ⋆
                 CaMatRaw s bPtr eB r c esB ⋆ F)) mx := by framecalc using hmx
            have hB : (CaMatRaw s bPtr eB r c esB ⋆
                (cell64 resPtr eR ⋆ cell64 (resPtr + 8#64) (BitVec.ofNat 64 r) ⋆
                 cell64 (resPtr + 16#64) (BitVec.ofNat 64 c) ⋆ CaFullArrayAt s eR out ⋆
                 CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * out.length)) (r * c - out.length) ⋆
                 CaMatRaw s aPtr eA r c esA ⋆ F)) mx := by framecalc using hmx
            exact ⟨loadVal_cell64 (by framecalc using hmx), loadVal_cell64 (by framecalc using hmx),
              loadVal_cell64 (by framecalc using hmx), caMatRaw_load_entries _ _ _ _ _ _ hA,
              caMatRaw_load_r _ _ _ _ _ _ hA, caMatRaw_load_c _ _ _ _ _ _ hA,
              caMatRaw_load_entries _ _ _ _ _ _ hB, caMatRaw_load_r _ _ _ _ _ _ hB,
              caMatRaw_load_c _ _ _ _ _ _ hB⟩,
          fun s cs' out hi hiA hiB F mx hmx => by
            dsimp only at hmx
            rw [show r * c - out.length = 1 + (r * c - (out.length + 1)) by omega,
              caFullSlotsAt_add_eq, show 144 * 1 = 144 by decide, bv64_mul_144_succ] at hmx
            simp only [CaFullSlotsAt] at hmx
            refine ⟨fun s' => hdr resPtr eR ⋆ CaFullArrayAt s' eR out ⋆
                CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                  (r * c - (out.length + 1)) ⋆
                CaMatRaw s' aPtr eA r c esA ⋆ CaMatRaw s' bPtr eB r c esB, ?_,
                fun s'' xr m1 hExt hm1 => ?_, fun s'' m1 hExt hm1 => ?_⟩
            · dsimp only
              exact caFullSlot_caReads_to_binPre_disj (L := L) (st := s) (cs := cs')
                (by framecalc using hmx : (CaFullSlot (eR + BitVec.ofNat 64 (144 * out.length)) ⋆
                  ((hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                      (r * c - (out.length + 1)) ⋆
                    CaMatRaw s aPtr eA r c esA ⋆ CaMatRaw s bPtr eB r c esB) ⋆ F)) mx)
                (fun mR hR => caMatRaw_getElem_reads s aPtr eA r c esA (by omega)
                  (R := hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                      (r * c - (out.length + 1)) ⋆ CaMatRaw s bPtr eB r c esB ⋆ F)
                  (by framecalc using hR))
                (fun mR hR => caMatRaw_getElem_reads s bPtr eB r c esB (by omega)
                  (R := hdr resPtr eR ⋆ CaFullArrayAt s eR out ⋆
                    CaFullSlotsAt (eR + BitVec.ofNat 64 (144 * (out.length + 1)))
                      (r * c - (out.length + 1)) ⋆ CaMatRaw s aPtr eA r c esA ⋆ F)
                  (by framecalc using hR))
            · dsimp only [hdr] at hm1 ⊢
              have hA1 := caMatSub_step_append (m := m1) hExt (by framecalc using hm1)
              have hA' := sep_mono (P' := CaMatRaw s'' aPtr eA r c esA)
                (fun _ h => CaMatRaw.mono hExt h)
                (by framecalc using hA1 : (CaMatRaw s aPtr eA r c esA ⋆ _) m1)
              have hB' := sep_mono (P' := CaMatRaw s'' bPtr eB r c esB)
                (fun _ h => CaMatRaw.mono hExt h)
                (by framecalc using hA' : (CaMatRaw s bPtr eB r c esB ⋆ _) m1)
              rw [List.length_append, List.length_singleton]; framecalc using hB'
            · dsimp only [hdr] at hm1; unfold caMatSubRest; simp only [h1, h2, h3, ↓reduceIte]
              have hS1 := sep_mono (P' := CaFullSlotsAt eR out.length)
                (fun _ h => caFullArrayAt_to_caFullSlotsAt h)
                (by framecalc using hm1 : (CaFullArrayAt s eR out ⋆ _) m1)
              have hA' := sep_mono (P' := CaMatRaw s'' aPtr eA r c esA)
                (fun _ h => CaMatRaw.mono hExt h)
                (by framecalc using hS1 : (CaMatRaw s aPtr eA r c esA ⋆ _) m1)
              have hB' := sep_mono (P' := CaMatRaw s'' bPtr eB r c esB)
                (fun _ h => CaMatRaw.mono hExt h)
                (by framecalc using hA' : (CaMatRaw s bPtr eB r c esB ⋆ _) m1)
              have hTot := caMatSub_repack_slot (m := m1) hr hc hi (by framecalc using hB')
              have hAF := caMatRaw_to_full (m := m1) hlenA hr hc
                (by framecalc using hTot : (CaMatRaw s'' aPtr eA r c esA ⋆
                  (CaMatFullSlot resPtr r c ⋆ CaMatRaw s'' bPtr eB r c esB ⋆ F)) m1)
              have hBF := caMatRaw_to_full (m := m1) hlenB hr hc
                (by framecalc using hAF : (CaMatRaw s'' bPtr eB r c esB ⋆
                  (CaMatFullSlot resPtr r c ⋆ CaMatFullAt s'' aPtr r c esA ⋆ F)) m1)
              framecalc using hBF,
          fun s out F mx hout hmx => by
            dsimp only [hdr] at hmx; unfold caMatSubRest; simp only [h1, h2, h3, ↓reduceIte]
            rw [hout, Nat.sub_self] at hmx; simp only [CaFullSlotsAt] at hmx
            have h1' := caMatSub_repack_full (m := mx) hout hr hc (by framecalc using hmx)
            have h2' := caMatRaw_to_full (m := mx) hlenA hr hc
              (by framecalc using h1' : (CaMatRaw s aPtr eA r c esA ⋆
                (CaMatFullAt s resPtr r c out ⋆ CaMatRaw s bPtr eB r c esB ⋆ F)) mx)
            have h3' := caMatRaw_to_full (m := mx) hlenB hr hc
              (by framecalc using h2' : (CaMatRaw s bPtr eB r c esB ⋆
                (CaMatFullAt s resPtr r c out ⋆ CaMatFullAt s aPtr r c esA ⋆ F)) mx)
            framecalc using h3'⟩

theorem ca_mat_sub_wp (Γ : Env) (hSub : Γ.Has "ca_sub" caSubFullSpec) :
    ∀ xs m Q X, caMatSubFullSpec xs m Q X → Func.wp Γ ca_mat_sub.body xs m Q X := by
  rintro ⟨ctx, resPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, r, c, esA, esB, R, hst, har, hwfA, hwfB, hCompat, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨eR, eA, eB, Pack, hr, hc, hlenA, hlenB, hmPack, hLoads, hStep, hFin⟩ :=
    caMatSub_unpack_raw (L := L)
      (by framecalc using hm : (_ ⋆ (CaCtxFullAt L ctx st ar cs ⋆ R)) m)
  obtain ⟨_, hldRr, hldRc, _, hldAr, hldAc, _, hldBr, hldBc⟩ :=
    hLoads st [] (CaCtxFullAt L ctx st ar cs ⋆ R) m (Nat.zero_le _) hmPack
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrcNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mat_sub, ca_mat_sub_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 r, hldAr, BitVec.ofNat 64 r, hldBr, ?_⟩
  fbranch hbad1 _h1; · exact absurd rfl hbad1
  refine ⟨BitVec.ofNat 64 c, hldAc, BitVec.ofNat 64 c, hldBc, ?_⟩
  fbranch hbad2 _h2; · exact absurd rfl hbad2
  refine ⟨BitVec.ofNat 64 r, hldRr, BitVec.ofNat 64 r, hldAr, ?_⟩
  fbranch hbad3 _h3; · exact absurd rfl hbad3
  refine ⟨BitVec.ofNat 64 c, hldRc, BitVec.ofNat 64 c, hldAc, ?_⟩
  fbranch hbad4 _h4; · exact absurd rfl hbad4
  refine ⟨BitVec.ofNat 64 r, hldAr, BitVec.ofNat 64 c, hldAc, ?_⟩
  rw [bv64_mul_nat hr hc]
  let Inv : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Prop :=
    fun ⟨i, sti, ari, csi, out⟩ =>
      i ≤ r * c ∧ out.length = i ∧ CaStep st sti ar ari cs csi ∧
      (∀ e ∈ out, CaElemWf csi e) ∧
      (∀ k, k < i → ∀ za zb : CComplex,
        caDen cs.toRef (esA.getD k (.rat 0)) = some za →
        caDen cs.toRef (esB.getD k (.rat 0)) = some zb →
        caDen csi.toRef (out.getD k (.rat 0)) = some (CComplex.cSub za zb))
  let MemI : Nat × PoolState × ArenaState × CaCtxState × List CaElemRef → Mem 64 → Prop :=
    fun ⟨_, sti, ari, csi, out⟩ => CaCtxFullAt L ctx sti ari csi ⋆ Pack sti out ⋆ R
  refine wp_while_record
    (α := Nat × PoolState × ArenaState × CaCtxState × List CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => r * c - s.1) Inv MemI emp
    (fun J hJ => by
      wp_unfold
      exact hJ (0, st, ar, cs, []) m
        ⟨Nat.zero_le _, rfl, CaStep.refl cs hst har, (fun _ h => nomatch h), fun _ hk => nomatch hk⟩
        (by dsimp only [MemI]; framecalc using hmPack))
    (fun J ⟨i, sti, ari, csi, out⟩ ml ⟨hiLe, houtLen, hStepI, hwfOut, hDenOut⟩ hml ih => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsiWf : csi.Wf L := (caCtxFullAt_unpack
    (by dsimp only [MemI] at hml; framecalc using hml : (CaCtxFullAt L ctx sti ari csi ⋆ _) ml)).1
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtN : i < r * c := by rw [hiNat, hrcNat] at hiLt; exact hiLt
    dsimp only [MemI] at hml
    obtain ⟨hldR, _, _, hldA, _, _, hldB, _, _⟩ := hLoads sti out
      (CaCtxFullAt L ctx sti ari csi ⋆ R) ml (by omega) (by framecalc using hml)
    refine ⟨eR, hldR, eA, hldA, eB, hldB, ?_⟩
    rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
    obtain ⟨mCtx, mP, hu, hd, hCtx, hP⟩ := sep_iff.mp
      (by framecalc using hml : (CaCtxFullAt L ctx sti ari csi ⋆ (Pack sti out ⋆ R)) ml)
    subst i
    obtain ⟨StepF, hBin, hSucc, hFail⟩ := hStep sti csi out (by omega) (by omega) (by omega) R mP hP
    have hSubPre : (CaCtxFullAt L ctx sti ari csi ⋆
        CaBinPre L sti csi (eR + BitVec.ofNat 64 (144 * out.length))
          (eA + BitVec.ofNat 64 (144 * out.length))
          (eB + BitVec.ofNat 64 (144 * out.length))
          (esA[out.length]'(by omega)) (esB[out.length]'(by omega))
          (StepF sti ⋆ R)) ml := sep_iff.mpr ⟨mCtx, mP, hu, hd, hCtx, hBin⟩
    have hwfAi := caElemWf_mono_ctx hStepI.2.2.2.2.1
      (hwfA _ (List.getElem_mem (l := esA) (n := out.length) (by omega)))
    have hwfBi := caElemWf_mono_ctx hStepI.2.2.2.2.1
      (hwfB _ (List.getElem_mem (l := esB) (n := out.length) (by omega)))
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨L, sti, ari, csi, esA[out.length]'(by omega), esB[out.length]'(by omega), _,
      hStepI.1, hStepI.2.2.1, hwfAi, hwfBi, hSubPre, fun rc1 st1 ar1 cs1 xr m1 hrc1 hStep1 => ?_⟩
    dsimp only; refine ⟨fun h1 hwfXr _ hDenXr _ hm1 => ?_, fun h0 hm1 => ?_⟩
    · subst h1; fbranch hbad _hok; · exact absurd hbad (by decide)
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      obtain ⟨mCtx1, mP1, hu1, hd1, hCtx1, hP1⟩ := sep_iff.mp
        (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆
          (CaFullAt st1 (eR + BitVec.ofNat 64 (144 * out.length)) xr ⋆ StepF sti ⋆ R)) m1)
      have hP1' := hSucc st1 xr mP1 hStep1.2.1 hP1
      have hMem1 : (MemI (out.length + 1, st1, ar1, cs1, out ++ [xr]) ⋆ emp) m1 := by
        dsimp only [MemI]; have ht := sep_iff.mpr ⟨mCtx1, mP1, hu1, hd1, hCtx1, hP1'⟩
        framecalc using ht
      refine ih (out.length + 1, st1, ar1, cs1, out ++ [xr]) m1 (by omega)
        ⟨by omega, by simp, CaStep.trans hStepI hStep1, fun e he => ?_,
         fun k hk za zb hza hzb => ?_⟩ hMem1
      · rcases List.mem_append.mp he with he0 | he1
        · exact caElemWf_mono_ctx hStep1.2.2.2.2.1 (hwfOut e he0)
        · simp at he1; subst he1; exact hwfXr
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        by_cases hki : k < out.length
        · rw [List.getElem_append_left (by omega)]
          have h0 := hDenOut k hki za zb hza hzb
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            at h0
          exact caDen_mono_ctx hcsiWf hStep1.2.2.2.2.1 h0
        · have hkEq : k = out.length := by omega
          subst k; rw [List.getElem_append_right (by omega)]
          simp only [List.getElem_singleton]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : out.length < esA.length),
            Option.getD_some] at hza
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : out.length < esB.length),
            Option.getD_some] at hzb
          have hC0 := hCompat out.length hiLtN
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : out.length < esA.length),
            Option.getD_some] at hC0
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : out.length < esB.length),
            Option.getD_some] at hC0
          exact hDenXr (caFieldCompatible_mono_ctx hStepI.2.2.2.2.1
            (caElemFieldIdx_lt hcsWf
              (hwfA _ (List.getElem_mem (l := esA) (n := out.length) (by omega))))
            (caElemFieldIdx_lt hcsWf
              (hwfB _ (List.getElem_mem (l := esB) (n := out.length) (by omega)))) hC0)
            za zb (caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hza)
            (caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hzb) trivial
    · subst h0; fbranch _hok hbad
      · wp_unfold
        obtain ⟨mCtx1, mP1, hu1, hd1, hCtx1, hP1⟩ := sep_iff.mp
          (by framecalc using hm1 : (CaCtxFullAt L ctx st1 ar1 cs1 ⋆
            (CaFullSlot (eR + BitVec.ofNat 64 (144 * out.length)) ⋆ StepF sti ⋆ R)) m1)
        have hP1' := hFail st1 mP1 hStep1.2.1 hP1
        have ht := sep_iff.mpr ⟨mCtx1, mP1, hu1, hd1, hCtx1, hP1'⟩
        exact (hQ 0#64 st1 ar1 cs1 [] m1 (Or.inl rfl) (CaStep.trans hStepI hStep1)).2 rfl
          (by unfold caMatSubRest at ht; framecalc using ht)
      · exact absurd rfl hbad
  · have hiEq : i = r * c := by rw [hiNat, hrcNat] at hiGe; omega
    subst hiEq; dsimp only [MemI] at hml
    have hF := hFin sti out (CaCtxFullAt L ctx sti ari csi ⋆ R) ml houtLen (by framecalc using hml)
    exact (hQ 1#64 sti ari csi out ml (Or.inr rfl) hStepI).1 rfl houtLen hwfOut hDenOut
      (by unfold caMatSubRest at hF; framecalc using hF)

/-! ## 6. `ca_mat_trace_wp` (Fn 102), `ca_mat_is_fmpq_wp` (Fn 103), `ca_mat_to_fmpq_mat_wp` (Fn 104)
-/

theorem ca_mat_trace_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec)
    (hZero : Γ.Has "ca_zero" caZeroFullSpec)
    (hSet : Γ.Has "ca_set" caSetFullSpec)
    (hAdd : Γ.Has "ca_add" caAddFullSpec) :
    ∀ xs m Q X, caMatTraceFullSpec xs m Q X → Func.wp Γ ca_mat_trace.body xs m Q X := by
  rintro ⟨ctx, resPtr, matPtr, ⟨⟩⟩ m Q X
    ⟨L, st, ar, cs, n, es, R, hst, har, hwfEs, hscEs, hm, hQ⟩
  have hcsWf : cs.Wf L := (caCtxFullAt_unpack
    (by framecalc using hm : (CaCtxFullAt L ctx st ar cs ⋆ _) m)).1
  obtain ⟨ePtr, hlen, hn, _, hmRaw⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st matPtr n n es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ CaFullSlot resPtr ⋆ R)) m)
  have hnNat : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mat_trace, ca_mat_trace_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 n, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
  fbranch hbad _hok; · exact absurd rfl hbad
  refine ⟨BitVec.ofNat 64 n, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmRaw),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmRaw), ?_⟩
  refine wp_ca_arena_alloc (bytes := 144#64) (al := 144) hAlloc har rfl rfl (by decide)
    (by framecalc using hmRaw)
    (fun m1 hm1 => by
      fbranch _h hne
      · wp_unfold
        have hMF := caMatRaw_to_full hlen hn hn
          (by framecalc using hm1 : (CaMatRaw st matPtr ePtr n n es ⋆ _) m1)
        exact (hQ 0#64 st ar cs (.rat 0) m1 (Or.inl rfl) (CaStep.refl cs hst har)).2 rfl
          (by framecalc using hMF)
      · exact absurd rfl hne)
    (fun acc ar1 m1 haccNe har1 hExt1 hm1 => ?_)
  fbranch h0 _hne; · exact absurd h0 haccNe
  have hAccSl := sep_mono (P' := CaFullSlot acc) (fun _ h => caHdrSlot_to_caFullSlot h)
    (by framecalc using hm1 : (region acc 144 ⋆ _) m1)
  refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
  refine ⟨L, st, ar1, cs, _, hst, har1, by framecalc using hAccSl, fun ar2 m2 har2 hExt2 hm2 => ?_⟩
  dsimp only
  let Inv : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Prop :=
    fun ⟨i, sti, ari, csi, accE⟩ =>
      i ≤ n ∧ CaStep st sti ar ari cs csi ∧ CaElemWf csi accE ∧
      caFieldScale csi (caElemFieldIdx accE) = 1 ∧
      ((∀ e ∈ es, ∃ v, caDen cs.toRef e = some v) →
        caDen csi.toRef accE = some (caCSum (fun k =>
          (caDen cs.toRef (es.getD (k * n + k) (.rat 0))).getD (0, 0)) i))
  let MemI : Nat × PoolState × ArenaState × CaCtxState × CaElemRef → Mem 64 → Prop :=
    fun ⟨_, sti, ari, csi, accE⟩ =>
      CaCtxFullAt L ctx sti ari csi ⋆ CaFullAt sti acc accE ⋆
      CaFullSlot resPtr ⋆ CaMatRaw sti matPtr ePtr n n es ⋆ R
  refine wp_while_record (α := Nat × PoolState × ArenaState × CaCtxState × CaElemRef)
    (proj := fun s => (BitVec.ofNat 64 s.1, ())) (μ := fun s => n - s.1) Inv MemI emp
    (fun J hJ => by
      wp_unfold
      exact hJ (0, st, ar2, cs, .rat 0) m2
        ⟨Nat.zero_le _, CaStep.of_arena hst har2 (ArenaState.Extends.trans hExt1 hExt2),
         trivial, caFieldScale_zero hcsWf, fun _ => by simp [caDen, CReal.ofRat_zero, caCSum]⟩
        (by dsimp only [MemI]; framecalc using hm2))
    (fun J ⟨i, sti, ari, csi, accE⟩ ml ⟨hiLe, hStepI, hwfAcc, hscAcc, hDenAcc⟩ hml ih => ?_)
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtN : i < n := by rw [hiNat, hnNat] at hiLt; exact hiLt
    have hidxLt : i * n + i < n * n := by
      calc i * n + i < i * n + n := by omega
        _ = (i + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
    dsimp only [MemI] at hml
    refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hml), ?_⟩
    rw [bv64_mul_add_nat (by omega) hn (by omega),
      show BitVec.ofNat 64 (i * n + i) * 144 =
        BitVec.ofNat 64 (144 * (i * n + i)) from bv64_mul_144_eq _]
    have hAddPre : (CaCtxFullAt L ctx sti ari csi ⋆
        CaBinPre L sti csi acc acc (ePtr + BitVec.ofNat 64 (144 * (i * n + i))) accE
          (es[i * n + i]'(by omega))
          (CaFullSlot resPtr ⋆ CaMatRaw sti matPtr ePtr n n es ⋆ R)) ml := by
      obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
        (by framecalc using hml : (CaCtxFullAt L ctx sti ari csi ⋆
          (CaFullAt sti acc accE ⋆ (CaFullSlot resPtr ⋆ CaMatRaw sti matPtr ePtr n n es ⋆ R))) ml)
      exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
        caFullAt_caReads_to_binPre_self (L := L) (st := sti) (cs := csi) hB
          (fun mR hR => caMatRaw_getElem_reads sti matPtr ePtr n n es (by omega)
            (R := CaFullSlot resPtr ⋆ R) (by framecalc using hR))⟩
    have hwfEi := caElemWf_mono_ctx hStepI.2.2.2.2.1
      (hwfEs _ (List.getElem_mem (l := es) (n := i * n + i) (by omega)))
    have hscEi : caFieldScale csi (caElemFieldIdx (es[i * n + i]'(by omega))) = 1 := by
      rw [caFieldScale_elem_mono hcsWf hStepI.2.2.2.2.1
        (hwfEs _ (List.getElem_mem (l := es) (n := i * n + i) (by omega)))]
      exact hscEs _ (List.getElem_mem (l := es) (n := i * n + i) (by omega))
    refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨L, sti, ari, csi, accE, es[i * n + i]'(by omega), _, hStepI.1, hStepI.2.2.1,
      hwfAcc, hwfEi, hAddPre, fun rcA stA arA csA acc1 mA hrcA hStepA => ?_⟩
    dsimp only; refine ⟨fun h1A hwfA1 hscA1 hDenA1 _ hmA => ?_, fun h0A hmA => ?_⟩
    · subst h1A; fbranch hbadA _hokA; · exact absurd hbadA (by decide)
      wp_unfold; rw [bv64_ofNat_add_one (by omega)]
      have hM := sep_mono (P' := CaMatRaw stA matPtr ePtr n n es)
        (fun _ h => CaMatRaw.mono hStepA.2.1 h)
        (by framecalc using hmA : (CaMatRaw sti matPtr ePtr n n es ⋆ _) mA)
      refine ih (i + 1, stA, arA, csA, acc1) mA (by omega)
        ⟨by omega, CaStep.trans hStepI hStepA, hwfA1, hscA1 hscAcc hscEi, fun hDE => ?_⟩
        (by dsimp only [MemI]; framecalc using hM)
      obtain ⟨ve, hve⟩ := hDE _ (List.getElem_mem (l := es) (n := i * n + i) (by omega))
      rw [hDenA1 (caFieldCompatible_of_scale_one hscAcc hscEi) _ _ (hDenAcc hDE)
        (caDen_mono_ctx hcsWf hStepI.2.2.2.2.1 hve) trivial]
      simp only [caCSum, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i * n + i < es.length), Option.getD_some, hve]
    · subst h0A; fbranch _hokA hbadA
      · wp_unfold
        have hM := sep_mono (P' := CaMatRaw stA matPtr ePtr n n es)
          (fun _ h => CaMatRaw.mono hStepA.2.1 h)
          (by framecalc using hmA : (CaMatRaw sti matPtr ePtr n n es ⋆ _) mA)
        obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_fullSlot hStepA.2.2.1
          (by framecalc using hM : (CaCtxFullAt L ctx stA arA csA ⋆ CaFullSlot acc ⋆ _) mA)
        have hMF := caMatRaw_to_full hlen hn hn
          (by framecalc using hmF : (CaMatRaw stA matPtr ePtr n n es ⋆ _) mA)
        exact (hQ 0#64 stA arF csA (.rat 0) mA (Or.inl rfl)
          (CaStep.trans (CaStep.trans hStepI hStepA) (CaStep.of_arena hStepA.1 harF hExtF))).2 rfl
          (by framecalc using hMF)
      · exact absurd rfl hbadA
  · have hiEq : i = n := by rw [hiNat, hnNat] at hiGe; omega
    subst i; dsimp only [MemI] at hml
    have hUp : (CaCtxFullAt L ctx sti ari csi ⋆
        CaUnaryPre L sti csi resPtr acc accE
          (CaFullAt sti acc accE ⋆ CaMatRaw sti matPtr ePtr n n es ⋆ R)) ml := by
      obtain ⟨mCtx, mB, hu, hd, hCtx, hB⟩ := sep_iff.mp
        (by framecalc using hml : (CaCtxFullAt L ctx sti ari csi ⋆
          (CaFullSlot resPtr ⋆ (CaFullAt sti acc accE ⋆ CaMatRaw sti matPtr ePtr n n es ⋆ R))) ml)
      exact sep_iff.mpr ⟨mCtx, mB, hu, hd, hCtx,
        caFullSlot_caReads_to_unaryPre (L := L) (st := sti) (cs := csi) hB
          (fun mR hR => caFullAt_to_caReads (R := CaMatRaw sti matPtr ePtr n n es ⋆ R)
            (by framecalc using hR))⟩
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨L, sti, ari, csi, accE, _, hStepI.1, hStepI.2.2.1, hwfAcc, hUp,
      fun rcS arS mS hrcS harS hExtS => ?_⟩
    dsimp only; refine ⟨fun h1S hmS => ?_, fun h0S hmS => ?_⟩
    · subst h1S; wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_fullAt harS
        (by framecalc using hmS : (CaCtxFullAt L ctx sti arS csi ⋆ CaFullAt sti acc accE ⋆ _) mS)
      have hMF := caMatRaw_to_full hlen hn hn
        (by framecalc using hmF : (CaMatRaw sti matPtr ePtr n n es ⋆ _) mS)
      exact (hQ 1#64 sti arF csi accE mS (Or.inr rfl)
        (CaStep.trans hStepI
          (CaStep.of_arena hStepI.1 harF (ArenaState.Extends.trans hExtS hExtF)))).1
        rfl hwfAcc hscAcc hDenAcc (by framecalc using hMF)
    · subst h0S; wp_unfold
      obtain ⟨arF, harF, hExtF, hmF⟩ := caCtxFullAt_retire_fullAt harS
        (by framecalc using hmS : (CaCtxFullAt L ctx sti arS csi ⋆ CaFullAt sti acc accE ⋆ _) mS)
      have hMF := caMatRaw_to_full hlen hn hn
        (by framecalc using hmF : (CaMatRaw sti matPtr ePtr n n es ⋆ _) mS)
      exact (hQ 0#64 sti arF csi (.rat 0) mS (Or.inl rfl)
        (CaStep.trans hStepI
          (CaStep.of_arena hStepI.1 harF (ArenaState.Extends.trans hExtS hExtF)))).2
        rfl (by framecalc using hMF)

theorem ca_mat_is_fmpq_wp (Γ : Env) :
    ∀ xs m Q X, caMatIsFmpqFullSpec xs m Q X → Func.wp Γ ca_mat_is_fmpq.body xs m Q X := by
  rintro ⟨matPtr, ⟨⟩⟩ m Q X ⟨st, r, c, es, R, hst, hBnd, hm, hQ⟩
  obtain ⟨ePtr, hlen, hr, hc, hmRaw⟩ := caMatFullAt_to_raw hm
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrcNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, ca_mat_is_fmpq, ca_mat_is_fmpq_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ hmRaw, ?_⟩
  rw [bv64_mul_nat hr hc]
  let Inv : Nat → Prop := fun i => i ≤ r * c ∧ caListAllRat (es.take i) = true
  refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => r * c - i) Inv (fun _ m' => m' = m) emp
    (fun J hJ => by wp_unfold; exact hJ 0 m ⟨Nat.zero_le _, rfl⟩ (by simp [sep_emp]))
    (fun J i ml ⟨hiLe, hAllI⟩ hml ih => ?_)
  have hmlEq : ml = m := by simpa [sep_emp] using hml
  subst ml
  have hiNat : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
  · have hiLtN : i < r * c := by rw [hiNat, hrcNat] at hiLt; exact hiLt
    have hRd := caMatRaw_getElem_reads st matPtr ePtr r c es (by omega : i < es.length) hmRaw
    have hBi := hBnd _ (List.getElem_mem (l := es) (n := i) (by omega))
    refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ hmRaw, ?_⟩
    rw [show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i]
    have hAllFalse : ∀
      (hNotRat : (match es[i]'(by omega) with | .rat _ => true | _ => false) = false),
        caListAllRat es = false := fun hNR => by
      unfold caListAllRat; rw [List.all_eq_false]
      exact ⟨es[i]'(by omega), List.getElem_mem (by omega),
        fun h => absurd (h.symm.trans hNR) (by decide)⟩
    cases hEi : es[i]'(by omega) with
    | rat q =>
      rw [hEi] at hRd; dsimp only [CaReads] at hRd
      refine ⟨0#64, hRd.2.1, ?_⟩
      fbranch hbad _h1; · exact absurd rfl hbad
      refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ hmRaw, ?_⟩
      refine ⟨0#64, hRd.1, ?_⟩
      fbranch hbad2 _h2; · exact absurd rfl hbad2
      rw [bv64_ofNat_add_one (by omega)]
      refine ih (i + 1) m (by omega) ⟨by omega, ?_⟩ (by simp [sep_emp])
      unfold caListAllRat at hAllI ⊢
      rw [List.take_succ_eq_append_getElem (by omega : i < es.length), List.all_append]
      simp only [hAllI, List.all_cons, List.all_nil, hEi, Bool.and_self]
    | nf fi p =>
      rw [hEi] at hRd hBi; dsimp only [CaReads] at hRd
      refine ⟨0#64, hRd.2.1, ?_⟩
      fbranch hbad _h1; · exact absurd rfl hbad
      refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ hmRaw, ?_⟩
      refine ⟨BitVec.ofNat 64 fi, hRd.1, ?_⟩
      fbranch hfiNz hfi0
      · rw [hAllFalse (by rw [hEi])] at hQ; exact hQ
      · exfalso; have := congrArg BitVec.toNat hfi0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBi.2, show (0 : BitVec 64).toNat = 0 from rfl]
          at this
        have := hBi.1; omega
    | mpolyQ fi num den =>
      rw [hEi] at hRd hBi; dsimp only [CaReads] at hRd
      refine ⟨0#64, hRd.2.1, ?_⟩
      fbranch hbad _h1; · exact absurd rfl hbad
      refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ hmRaw, ?_⟩
      refine ⟨BitVec.ofNat 64 fi, hRd.1, ?_⟩
      fbranch hfiNz hfi0
      · rw [hAllFalse (by rw [hEi])] at hQ; exact hQ
      · exfalso; have := congrArg BitVec.toNat hfi0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBi.2, show (0 : BitVec 64).toNat = 0 from rfl]
          at this
        have := hBi.1; omega
    | special tag =>
      rw [hEi] at hRd hBi; dsimp only [CaReads] at hRd
      refine ⟨BitVec.ofNat 64 tag, hRd.2.1, ?_⟩
      fbranch htagNz htag0
      · rw [hAllFalse (by rw [hEi])] at hQ; exact hQ
      · exfalso; have := congrArg BitVec.toNat htag0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBi.2, show (0 : BitVec 64).toNat = 0 from rfl]
          at this
        have := hBi.1; omega
  · have hiEq : i = r * c := by rw [hiNat, hrcNat] at hiGe; omega
    subst hiEq; rw [show es.take (r * c) = es by rw [← hlen, List.take_length]] at hAllI
    rw [hAllI] at hQ; exact hQ

theorem ca_mat_to_fmpq_mat_wp (Γ : Env)
    (hAlloc : Γ.Has "ca_field_arena_alloc" caFieldArenaAllocSpec) :
    ∀ xs m Q X, caMatToFmpqMatFullSpec xs m Q X → Func.wp Γ ca_mat_to_fmpq_mat.body xs m Q X := by
  rintro ⟨ctx, qmPtr, matPtr, ⟨⟩⟩ m Q X ⟨L, st, ar, cs, r, c, es, R, hst, har, hAllRat, hm, hQ⟩
  obtain ⟨ePtr, hlen, hr, hc, hmRaw⟩ := caMatFullAt_to_raw
    (by framecalc using hm : (CaMatFullAt st matPtr r c es ⋆
      (CaCtxFullAt L ctx st ar cs ⋆ region qmPtr 24 ⋆ R)) m)
  have hrcLt : r * c < 2 ^ 32 := nat_mul_lt_pow32 hr hc
  have hrcNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let qs : List Rat := es.map fun x => match x with | .rat q => q | _ => 0
  have hqsLen : qs.length = r * c := by simp [qs, hlen]
  dsimp only [Func.wp, ca_mat_to_fmpq_mat, ca_mat_to_fmpq_mat_body]
  wp_unfold
  refine ⟨BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ hmRaw,
    BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ hmRaw,
    L.polyPtr, caCtxFullAt_load_poly (by framecalc using hmRaw),
    L.arenaPtr, caCtxFullAt_load_arena (by framecalc using hmRaw), ?_⟩
  rw [bv64_mul_nat hr hc]
  let allocCnt := if r * c = 0 then 1 else r * c
  have halCnt : 1 ≤ allocCnt ∧ r * c ≤ allocCnt ∧ allocCnt < 2 ^ 32 := by
    dsimp only [allocCnt]; split <;> omega
  refine wp_join_state1 (α := Unit) (proj := fun _ => BitVec.ofNat 64 allocCnt)
    (fun _ m' => m' = m)
    (fun _ _ m' hm' => by
      subst m'; simp only [Blocks.get]; wp_unfold
      rw [show BitVec.ofNat 64 allocCnt * 16 =
        BitVec.ofNat 64 (16 * allocCnt) from bv64_mul_16_eq _]
      have halB : ((if (BitVec.ofNat 64 (16 * allocCnt)).toNat = 0 then 8
          else (BitVec.ofNat 64 (16 * allocCnt)).toNat) + 7) / 8 * 8 = 16 * allocCnt := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
      refine wp_ca_arena_alloc (bytes := BitVec.ofNat 64 (16 * allocCnt)) (al := 16 * allocCnt)
        hAlloc har rfl rfl halB (by framecalc using hmRaw)
        (fun m1 hm1 => by
          fbranch _h hne
          · wp_unfold
            have hMF := caMatRaw_to_full hlen hr hc
              (by framecalc using hm1 : (CaMatRaw st matPtr ePtr r c es ⋆ _) m1)
            exact (hQ 0#64 ar m1 (Or.inl rfl) har (ArenaState.Extends.refl ar)).2 rfl
              (by framecalc using hMF)
          · exact absurd rfl hne)
        (fun ents ar1 m1 hentsNe har1 hExt1 hm1 => ?_)
      fbranch h0 _hne; · exact absurd h0 hentsNe
      -- Split `region ents (16 * allocCnt)` into `16 * (r * c)` + optional padding `16 * (allocCnt
      -- - r * c)`
      rw [show 16 * allocCnt = 16 * (r * c) + 16 * (allocCnt - r * c) by omega,
        region_split (by omega)] at hm1
      let Inv : Nat → Prop := fun i => i ≤ r * c
      let MemI : Nat → Mem 64 → Prop := fun i =>
        CaCtxFullAt L ctx st ar1 cs ⋆ region qmPtr 24 ⋆ CaMatRaw st matPtr ePtr r c es ⋆
        BigRatArrayAt st ents (qs.take i) ⋆
        region (ents + BitVec.ofNat 64 (16 * i)) (16 * (r * c - i)) ⋆
        region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R
      refine wp_while_record (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
        (μ := fun i => r * c - i) Inv MemI emp
        (fun J hJ => by
          wp_unfold
          refine hJ 0 m1 (Nat.zero_le _) ?_
          dsimp only [MemI]; simp only [List.take_zero, BigRatArrayAt, Nat.mul_zero, Nat.sub_zero,
            BitVec.add_zero]; framecalc using hm1)
        (fun J i ml hiLe hml ih => ?_)
      have hiNat : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [Blocks.get]; wp_unfold; fbranch hiLt hiGe
      · have hiLtN : i < r * c := by rw [hiNat, hrcNat] at hiLt; exact hiLt
        dsimp only [MemI] at hml
        have hEiRat : ∃ q : Rat, es[i]'(by omega) = .rat q := by
          unfold caListAllRat at hAllRat
          have hm' := List.all_eq_true.mp hAllRat _ (List.getElem_mem (l := es) (n := i) (by omega))
          cases hE : es[i]'(by omega) with
          | rat q => exact ⟨q, rfl⟩
          | nf _ _ => simp [hE] at hm'
          | mpolyQ _ _ _ => simp [hE] at hm'
          | special _ => simp [hE] at hm'
        obtain ⟨qi, hqi⟩ := hEiRat
        have hRd := caMatRaw_getElem_reads st matPtr ePtr r c es (by omega : i < es.length)
          (m := ml) (by framecalc using hml)
        rw [hqi] at hRd
        obtain ⟨mSub, hSub, hn, hd, hCells, hDenN, hDenD⟩ := hRd.2.2
        have hldN : loadVal ml i64 (ePtr + BitVec.ofNat 64 (144 * i) + 16#64) = some hn :=
          loadVal_of_memSub hSub (loadVal_cell64 (R := cell64 _ hd) (by framecalc using hCells))
        rw [show 16 * (r * c - i) = 16 + 16 * (r * c - (i + 1)) by omega,
          region_split (by omega), bv64_mul_16_succ] at hml
        obtain ⟨mR16, mO16, hu16, hd16, hR16, hO16⟩ := sep_iff.mp
          (by framecalc using hml : (region (ents + BitVec.ofNat 64 (16 * i)) 16 ⋆ _) ml)
        obtain ⟨wa, wb, hwab⟩ := region16_to_bigRatSlot hR16
        have hFlat1 : (cell64 (ents + BitVec.ofNat 64 (16 * i)) wa ⋆
            (cell64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) wb ⋆
             CaCtxFullAt L ctx st ar1 cs ⋆ region qmPtr 24 ⋆ CaMatRaw st matPtr ePtr r c es ⋆
             BigRatArrayAt st ents (qs.take i) ⋆
             region (ents + BitVec.ofNat 64 (16 * (i + 1))) (16 * (r * c - (i + 1))) ⋆
             region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) ml := by
          have ht := sep_iff.mpr ⟨mR16, mO16, hu16, hd16, hwab, hO16⟩; framecalc using ht
        obtain ⟨hok0, hmA⟩ := store_cell64 (m := ml) hn hFlat1
        refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ (by framecalc using hml), ?_⟩
        rw [show BitVec.ofNat 64 i * 16 = BitVec.ofNat 64 (16 * i) from bv64_mul_16_eq i,
          show BitVec.ofNat 64 i * 144 = BitVec.ofNat 64 (144 * i) from bv64_mul_144_eq i,
          show (16 : BitVec 64) = 16#64 from rfl]
        refine ⟨hn, hldN, hok0, ?_⟩
        let mA := storeMem ml i64 (ents + BitVec.ofNat 64 (16 * i)) hn
        have hmA' : (cell64 (ents + BitVec.ofNat 64 (16 * i)) hn ⋆
            (cell64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) wb ⋆
             CaCtxFullAt L ctx st ar1 cs ⋆ region qmPtr 24 ⋆ CaMatRaw st matPtr ePtr r c es ⋆
             BigRatArrayAt st ents (qs.take i) ⋆
             region (ents + BitVec.ofNat 64 (16 * (i + 1))) (16 * (r * c - (i + 1))) ⋆
             region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) mA :=
               hmA
        have hRdA := caMatRaw_getElem_reads st matPtr ePtr r c es (by omega : i < es.length)
          (m := mA) (by framecalc using hmA')
        rw [hqi] at hRdA
        obtain ⟨mSubA, hSubA, hnA, hdA, hCellsA, _, hDenDA⟩ := hRdA.2.2
        have hldDA : loadVal mA i64 (ePtr + BitVec.ofNat 64 (144 * i) + 24#64) = some hdA := by
          have h1 :=
            loadVal_of_memSub hSubA
              (loadVal_cell64 (R := cell64 _ hnA) (by framecalc using hCellsA))
          rwa [show ePtr + BitVec.ofNat 64 (144 * i) + 16#64 + 8#64 =
            ePtr + BitVec.ofNat 64 (144 * i) + 24#64 by rw [BitVec.add_assoc]; rfl] at h1
        obtain ⟨hok1, hmB⟩ := store_cell64 (m := mA) hdA
          (by framecalc using hmA' : (cell64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) wb ⋆ _) mA)
        refine ⟨ePtr, caMatRaw_load_entries _ _ _ _ _ _ (m := mA) (by framecalc using hmA'), ?_⟩
        rw [show (8 : BitVec 64) = 8#64 from rfl, show (24 : BitVec 64) = 24#64 from rfl]
        refine ⟨hdA, hldDA, hok1, ?_⟩
        rw [bv64_ofNat_add_one (by omega)]
        let mB := storeMem mA i64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) hdA
        have hmB' : (cell64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) hdA ⋆
            (cell64 (ents + BitVec.ofNat 64 (16 * i)) hn ⋆
             CaCtxFullAt L ctx st ar1 cs ⋆ region qmPtr 24 ⋆ CaMatRaw st matPtr ePtr r c es ⋆
             BigRatArrayAt st ents (qs.take i) ⋆
             region (ents + BitVec.ofNat 64 (16 * (i + 1))) (16 * (r * c - (i + 1))) ⋆
             region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) mB := by
          have h : (cell64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) hdA ⋆ _) mB := hmB
          dsimp only [qs, allocCnt]; framecalc using h
        obtain ⟨mBR, mOB, huB, hdB, hBR, hOB⟩ := sep_iff.mp
          (by framecalc using hmB' :
            ((cell64 (ents + BitVec.ofNat 64 (16 * i)) hn ⋆
              cell64 (ents + BitVec.ofNat 64 (16 * i) + 8#64) hdA) ⋆
             (CaCtxFullAt L ctx st ar1 cs ⋆ region qmPtr 24 ⋆ CaMatRaw st matPtr ePtr r c es ⋆
              BigRatArrayAt st ents (qs.take i) ⋆
              region (ents + BitVec.ofNat 64 (16 * (i + 1))) (16 * (r * c - (i + 1))) ⋆
              region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) mB)
        have hAtQ : BigRat.AtRat st (ents + BitVec.ofNat 64 (16 * i)) qi mBR :=
          ⟨hn, hdA, hBR, hDenN, hDenDA⟩
        have hTotB := sep_iff.mpr ⟨mBR, mOB, huB, hdB, hAtQ, hOB⟩
        have hqsi : qs[i]'(by omega) = qi := by
          simp only [qs, List.getElem_map, hqi]
        refine ih (i + 1) mB (by omega) (by omega) ?_
        dsimp only [MemI]
        rw [List.take_succ_eq_append_getElem (by omega : i < qs.length), hqsi,
          bigRatArrayAt_append_eq, List.length_take_of_le (by omega)]
        simp only [BigRatArrayAt]; framecalc using hTotB
      · have hiEq : i = r * c := by rw [hiNat, hrcNat] at hiGe; omega
        subst hiEq; dsimp only [MemI] at hml
        simp only [Nat.sub_self, Nat.mul_zero, region_zero] at hml
        rw [show qs.take (r * c) = qs by rw [← hqsLen, List.take_length]] at hml
        obtain ⟨mQ24, mOQ, huQ, hdQ, hQ24, hOQ⟩ := sep_iff.mp
          (by framecalc using hml : (region qmPtr 24 ⋆ _) ml)
        obtain ⟨wq0, wq1, wq2, hwq⟩ := region24_to_cells64 hQ24
        have hFlatQ : (cell64 qmPtr wq0 ⋆ (cell64 (qmPtr + 8#64) wq1 ⋆ cell64 (qmPtr + 16#64) wq2 ⋆
            CaCtxFullAt L ctx st ar1 cs ⋆ CaMatRaw st matPtr ePtr r c es ⋆
            BigRatArrayAt st ents qs ⋆
            region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) ml := by
          have ht := sep_iff.mpr ⟨mQ24, mOQ, huQ, hdQ, hwq, hOQ⟩; framecalc using ht
        obtain ⟨hokQ0, hmQ1⟩ := store_cell64 (m := ml) ents hFlatQ
        refine ⟨hokQ0, ?_⟩
        let mQ1 := storeMem ml i64 qmPtr ents
        have hmQ1' : (cell64 qmPtr ents ⋆ (cell64 (qmPtr + 8#64) wq1 ⋆ cell64 (qmPtr + 16#64) wq2 ⋆
            CaCtxFullAt L ctx st ar1 cs ⋆ CaMatRaw st matPtr ePtr r c es ⋆
            BigRatArrayAt st ents qs ⋆
            region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) mQ1 :=
              hmQ1
        obtain ⟨hokQ1, hmQ2⟩ := store_cell64 (m := mQ1) (BitVec.ofNat 64 r)
          (by framecalc using hmQ1' : (cell64 (qmPtr + 8#64) wq1 ⋆ _) mQ1)
        rw [show (8 : BitVec 64) = 8#64 from rfl]
        refine
          ⟨BitVec.ofNat 64 r, caMatRaw_load_r _ _ _ _ _ _ (m := mQ1) (by framecalc using hmQ1'),
            hokQ1, ?_⟩
        let mQ2 := storeMem mQ1 i64 (qmPtr + 8#64) (BitVec.ofNat 64 r)
        have hmQ2' : (cell64 (qmPtr + 8#64) (BitVec.ofNat 64 r) ⋆
            (cell64 qmPtr ents ⋆ cell64 (qmPtr + 16#64) wq2 ⋆
             CaCtxFullAt L ctx st ar1 cs ⋆ CaMatRaw st matPtr ePtr r c es ⋆
             BigRatArrayAt st ents qs ⋆
             region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) mQ2 :=
               by
          have h : (cell64 (qmPtr + 8#64) (BitVec.ofNat 64 r) ⋆ _) mQ2 := hmQ2
          framecalc using h
        obtain ⟨hokQ2, hmQ3⟩ := store_cell64 (m := mQ2) (BitVec.ofNat 64 c)
          (by framecalc using hmQ2' : (cell64 (qmPtr + 16#64) wq2 ⋆ _) mQ2)
        rw [show (16 : BitVec 64) = 16#64 from rfl]
        refine
          ⟨BitVec.ofNat 64 c, caMatRaw_load_c _ _ _ _ _ _ (m := mQ2) (by framecalc using hmQ2'),
            hokQ2, ?_⟩
        let mQ3 := storeMem mQ2 i64 (qmPtr + 16#64) (BitVec.ofNat 64 c)
        have hmQ3' : (cell64 (qmPtr + 16#64) (BitVec.ofNat 64 c) ⋆
            (cell64 (qmPtr + 8#64) (BitVec.ofNat 64 r) ⋆ cell64 qmPtr ents ⋆
             CaCtxFullAt L ctx st ar1 cs ⋆ CaMatRaw st matPtr ePtr r c es ⋆
             BigRatArrayAt st ents qs ⋆
             region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c)) ⋆ R)) mQ3 :=
               by
          have h : (cell64 (qmPtr + 16#64) (BitVec.ofNat 64 c) ⋆ _) mQ3 := hmQ3
          framecalc using h
        obtain ⟨ar2, har2, hExt2, hmQ4⟩ := caCtxFullAt_retire_any (m := mQ3)
          (P := region (ents + BitVec.ofNat 64 (16 * (r * c))) (16 * (allocCnt - r * c))) har1
          (by framecalc using hmQ3')
        obtain ⟨mFM, mOF, huF, hdF, hFM, hOF⟩ := sep_iff.mp
          (by framecalc using hmQ4 :
            ((cell64 qmPtr ents ⋆ cell64 (qmPtr + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (qmPtr + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatArrayAt st ents qs) ⋆
             (CaCtxFullAt L ctx st ar2 cs ⋆ CaMatRaw st matPtr ePtr r c es ⋆ R)) mQ3)
        have hFMAt : FmpqMatAt st qmPtr (caMatAsFmpq r c es) mFM :=
          ⟨ents, hqsLen, by dsimp only [caMatAsFmpq]; omega, hFM⟩
        have hTotF := sep_iff.mpr ⟨mFM, mOF, huF, hdF, hFMAt, hOF⟩
        have hMF := caMatRaw_to_full hlen hr hc
          (by framecalc using hTotF : (CaMatRaw st matPtr ePtr r c es ⋆ _) mQ3)
        exact (hQ 1#64 ar2 mQ3 (Or.inr rfl) har2 (ArenaState.Extends.trans hExt1 hExt2)).1 rfl
          (by framecalc using hMF))
    (fun Jc hJc => ?_)
  fbranch hgt0 hle0
  · wp_unfold
    have hnz : r * c ≠ 0 := by
      rw [hrcNat, show (0 : BitVec 64).toNat = 0 from rfl] at hgt0; omega
    have heq : allocCnt = r * c := by
      dsimp only [allocCnt]; rw [ite_eq_right_iff.mpr (fun h => absurd h hnz)]
    rw [← heq]; exact hJc () m rfl
  · wp_unfold
    have hz : r * c = 0 := by
      rw [hrcNat, show (0 : BitVec 64).toNat = 0 from rfl] at hle0; omega
    have heq : allocCnt = 1 := by dsimp only [allocCnt]; simp only [hz, ↓reduceIte]
    rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← heq]; exact hJc () m rfl

#assert_std3 ca_mat_zero_wp
#assert_std3 ca_mat_one_wp
#assert_std3 ca_mat_set_wp
#assert_std3 ca_mat_hilbert_wp
#assert_std3 ca_mat_sub_wp
#assert_std3 ca_mat_trace_wp
#assert_std3 ca_mat_is_fmpq_wp
#assert_std3 ca_mat_to_fmpq_mat_wp

end

end LeanQbe.T.Examples.Flint.Proofs
