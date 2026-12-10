/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.NmodVec
public import LeanQbe.T.Examples.Flint.Spec.Nmod
public import LeanQbe.T.Examples.Flint.Proofs.Nmod
public import LeanQbe.T.Exec.Abi
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
public import LeanQbe.T.FastInterp.AttestBridge
import LeanQbe.T.Examples.GrindCheckers.Common.Wire64
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Closed FLINT `nmod` Module Certificate, `QbeUnit`, `NativeProc`, & `FastInterp`
  (`Flint/Proofs/Module.lean`)

1. Proves `flint_nmod_exec_wp` (`framecalc.check true`, `<= std3`) for the 6-arg driver.
2. Closes whole-module soundness `flintNmodModule_ok : ModuleOk flintNmodEnv flintNmodModule`
   (`30` acyclic C0 functions: `15` `ulong_extras` + `7` `nmod` + `8` `nmod_vec`/driver, `0`
   externs, `0` exits, `<= std3`).
3. Packages:
   * `flintNmodUnit : QbeUnit`
   * `@[interp_realization] flintNmodInterpReal : InterpRealization flintNmodUnit`
   * `flintNmodProc (scrLen : Nat := 4096) : NativeProc` (`NativeAbi.buf2Out`)
   * `flintNmodVerified6` (`FastInterp` `Pack64VM`, fuel-free `<= std3`)
4. Guards every exported theorem with `#assert_std3`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Native
open LeanQbe.T.Exec
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.GrindCheckers.Common
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.UlongExtras
open LeanQbe.T.Examples.Flint.Src.Nmod
open LeanQbe.T.Examples.Flint.Src.NmodVec
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## Private Byte/Word Buffer & Pointer Helpers -/

private theorem toNat_mod8_of_and7 {x : BitVec 64} (h : x &&& 7#64 = 0#64) : x.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_two_pow_sub_one_eq_mod] at h1
  exact h1

private theorem toNat_shr3_fl (x : BitVec 64) : (x >>> (3 : Nat)).toNat = x.toNat / 8 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem mul8_div8_eq {n : Nat} (h : n % 8 = 0) : 8 * (n / 8) = n := by omega

private theorem array64_bytesOf_eq (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytesOf (t := i64) ws) := by
  rw [bytesOf_i64_eq_bytes64, array64_eq_bytes p ws h]

private theorem exists_words64_of_and7 {bs : List UInt8} {len : BitVec 64}
    (hlen : bs.length = len.toNat) (hand : len &&& 7#64 = 0#64) :
    ∃ ws : List (BitVec 64), ws.length = len.toNat / 8 ∧ bytesOf (t := i64) ws = bs := by
  have hm8 : len.toNat % 8 = 0 := toNat_mod8_of_and7 hand
  obtain ⟨ws, hwLen, hwBs⟩ := GrindCheckers.Common.exists_words64 (len.toNat / 8) bs (by omega)
  exact ⟨ws, hwLen, (bytesOf_i64_eq_bytes64 ws).trans hwBs⟩

private theorem array64_split_tail3 (p : BitVec 64) (ws : List (BitVec 64))
    (h3 : 3 ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws =
      (array64 p (ws.take (ws.length - 3)) ⋆
        array64 (p + BitVec.ofNat 64 (8 * (ws.length - 3))) (ws.drop (ws.length - 3))) :=
  array64_split p ws (ws.length - 3) (by omega) hfit

private theorem nmodCtx_to_array64 {p n : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (NmodCtxAt p n ⋆ R) m) :
    ∃ ws : List (BitVec 64), ws.length = 3 ∧ (array64 p ws ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨ninv, norm, _, hm1⟩, hm2⟩ := sep_iff.mp h
  exact ⟨[n, ninv, norm], rfl, sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩⟩

private theorem cell64_eq_cell_i64 (a w : BitVec 64) : cell64 a w = cell (t := i64) a w := by
  unfold cell64 cell; rfl

private theorem bytesOf_len64 (ws : List (BitVec 64)) :
    (bytesOf (t := i64) ws).length = 8 * ws.length := by
  rw [bytesOf_i64_eq_bytes64]
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change (Int.toBytes 8 w.toInt ++ bytes64 t).length = 8 * (t.length + 1)
    rw [List.length_append, Int.toBytes_length, ih]; omega

private theorem ptr_add_sub3_mul8 (p : BitVec 64) (w : BitVec 64) (hw : 3 ≤ w.toNat) :
    p + (w - 3#64) * 8#64 = p + BitVec.ofNat 64 (8 * (w.toNat - 3)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hw),
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (8#64 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mul_comm]

private theorem wordsToNat_getD {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    (wordsToNat ws).getD i 0 = (ws[i]'hi).toNat := by
  unfold wordsToNat
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

private theorem wordsToNat_take_eq {ws : List (BitVec 64)} (k : Nat) :
    (wordsToNat ws).take k = wordsToNat (ws.take k) := by
  unfold wordsToNat; rw [List.map_take]

private theorem wordsToNat_drop_eq {ws : List (BitVec 64)} (k : Nat) :
    (wordsToNat ws).drop k = wordsToNat (ws.drop k) := by
  unfold wordsToNat; rw [List.map_drop]

private theorem wordsToNat_natToWords_of_lt {ns : List Nat} (h : ∀ x ∈ ns, x < 2 ^ 64) :
    wordsToNat (natToWords ns) = ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    unfold natToWords wordsToNat
    simp only [List.map_cons]
    have hx := h x List.mem_cons_self
    have h1 : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    rw [h1]
    exact congrArg (x :: ·) (ih (fun y hy => h y (.tail _ hy)))

private theorem nmodVecAddRef_lt {n : Nat} (hn : n < 2 ^ 64) (hnPos : 0 < n) (xs ys : List Nat) :
    ∀ z ∈ nmodVecAddRef n xs ys, z < 2 ^ 64 := by
  induction xs generalizing ys with
  | nil => simp [nmodVecAddRef]
  | cons x xt ih =>
    cases ys with
    | nil => simp [nmodVecAddRef]
    | cons y yt =>
      intro z hz
      simp only [nmodVecAddRef, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact Nat.lt_trans (Nat.mod_lt _ hnPos) hn
      · exact ih yt z hz'

private theorem nmodVecScalarMulRef_lt {n c : Nat} (hn : n < 2 ^ 64) (hnPos : 0 < n)
    (xs : List Nat) : ∀ z ∈ nmodVecScalarMulRef n c xs, z < 2 ^ 64 := by
  induction xs with
  | nil => simp [nmodVecScalarMulRef]
  | cons x xt ih =>
    intro z hz
    simp only [nmodVecScalarMulRef, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact Nat.lt_trans (Nat.mod_lt _ hnPos) hn
    · exact ih z hz'

/-! ## 1. `flint_nmod_exec_wp` -/

private theorem nmod_exec_valid_pow {inWs auxWs outPre tail' : List (BitVec 64)}
    {n resW : BitVec 64} (hnPos : 0 < n.toNat) (h4in : 4 ≤ inWs.length)
    (houtPreL : 1 ≤ outPre.length) (htailL : tail'.length = 3)
    (hopPow : (inWs[0]'(by omega)) = 0#64) (hnEq : (inWs[1]'(by omega)) = n)
    (haLtN : (inWs[2]'(by omega)).toNat < n.toNat)
    (hres : resW = BitVec.ofNat 64
      (nmodPowRef (inWs[2]'(by omega)).toNat (inWs[3]'(by omega)).toNat n.toNat)) :
    NmodExecValid (wordsToNat inWs) (wordsToNat auxWs)
      (wordsToNat (outPre.set 0 resW ++ tail')) := by
  refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat, htailL]; omega, ?_⟩
  dsimp only
  rw [wordsToNat_getD (i := 0) (by omega), wordsToNat_getD (i := 1) (by omega), hnEq]
  refine ⟨hnPos, Or.inl ⟨?_, by simp [wordsToNat]; omega, ?_⟩⟩
  · have := congrArg BitVec.toNat hopPow; simpa [flintNmodOpPow] using this
  · rw [wordsToNat_getD (i := 2) (by omega), wordsToNat_getD (i := 3) (by omega),
      wordsToNat_getD (i := 0) (by simp; omega)]
    have h0eq : ((outPre.set 0 resW ++ tail')[0]'(by simp; omega)) = resW := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_set_self]
    rw [h0eq]
    refine ⟨haLtN, ?_⟩
    rw [hres]; dsimp only [nmodPowRef]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hnPos) n.isLt)]

private theorem nmod_exec_valid_gcdinv {inWs auxWs rest tail' : List (BitVec 64)}
    {n gW s : BitVec 64} (hnPos : 0 < n.toNat) (h3in : 3 ≤ inWs.length)
    (htailL : tail'.length = 3)
    (hopGcd : (inWs[0]'(by omega)) = 1#64) (hnEq : (inWs[1]'(by omega)) = n)
    (haLtN : (inWs[2]'(by omega)).toNat < n.toNat)
    (hgW : gW = BitVec.ofNat 64 (Nat.gcd (inWs[2]'(by omega)).toNat n.toNat))
    (hsLt : s.toNat < n.toNat)
    (hsBez : (s.toNat * (inWs[2]'(by omega)).toNat) % n.toNat =
      Nat.gcd (inWs[2]'(by omega)).toNat n.toNat % n.toNat) :
    NmodExecValid (wordsToNat inWs) (wordsToNat auxWs)
      (wordsToNat ((gW :: s :: rest) ++ tail')) := by
  refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat, htailL], ?_⟩
  dsimp only
  rw [wordsToNat_getD (i := 0) (by omega), wordsToNat_getD (i := 1) (by omega), hnEq]
  refine ⟨hnPos, Or.inr (Or.inl ⟨?_, by simp [wordsToNat, htailL], ?_⟩)⟩
  · have := congrArg BitVec.toNat hopGcd; simpa [flintNmodOpGcdinv] using this
  · rw [wordsToNat_getD (i := 2) (by omega),
      wordsToNat_getD (i := 0) (by simp), wordsToNat_getD (i := 1) (by simp)]
    have h0eq : ((gW :: s :: rest) ++ tail')[0]'(by simp) = gW := rfl
    have h1eq : ((gW :: s :: rest) ++ tail')[1]'(by simp) = s := rfl
    rw [h0eq, h1eq, hgW]
    have hgLt : Nat.gcd (inWs[2]'(by omega)).toNat n.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.gcd_le_right _ hnPos) n.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgLt]
    exact ⟨haLtN, rfl, hsLt, hsBez⟩

private theorem nmod_exec_valid_vec_dot {inWs auxWs outPre tail' : List (BitVec 64)}
    {n len resW : BitVec 64} (hnPos : 0 < n.toNat) (h3in : 3 ≤ inWs.length)
    (houtPreL : 1 ≤ outPre.length) (htailL : tail'.length = 3)
    (hopDot : (inWs[0]'(by omega)) = 2#64) (hnEq : (inWs[1]'(by omega)) = n)
    (hlenEq : (inWs[2]'(by omega)) = len)
    (hlenInN : len.toNat ≤ inWs.length - 3) (hlenAuxN : len.toNat ≤ auxWs.length)
    (hv1Lt : ∀ w ∈ (inWs.drop 3).take len.toNat, w.toNat < n.toNat)
    (hv2Lt : ∀ w ∈ auxWs.take len.toNat, w.toNat < n.toNat)
    (hres : resW = BitVec.ofNat 64
      (nmodVecDotRef n.toNat (wordsToNat ((inWs.drop 3).take len.toNat))
        (wordsToNat (auxWs.take len.toNat)))) :
    NmodExecValid (wordsToNat inWs) (wordsToNat auxWs)
      (wordsToNat (outPre.set 0 resW ++ tail')) := by
  refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat, htailL]; omega, ?_⟩
  dsimp only
  rw [wordsToNat_getD (i := 0) (by omega), wordsToNat_getD (i := 1) (by omega), hnEq]
  refine ⟨hnPos, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
  · have := congrArg BitVec.toNat hopDot; simpa [flintNmodOpVecDot] using this
  · rw [wordsToNat_getD (i := 2) (by omega), hlenEq,
      wordsToNat_getD (i := 0) (by simp; omega),
      wordsToNat_drop_eq, wordsToNat_take_eq, wordsToNat_take_eq]
    have h0eq : ((outPre.set 0 resW ++ tail')[0]'(by simp; omega)) = resW := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_set_self]
    rw [h0eq]
    refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat]; omega, ?_, ?_, ?_⟩
    · intro x hx; simp only [wordsToNat, List.mem_map] at hx
      rcases hx with ⟨w, hw, rfl⟩; exact hv1Lt w hw
    · intro y hy; simp only [wordsToNat, List.mem_map] at hy
      rcases hy with ⟨w, hw, rfl⟩; exact hv2Lt w hw
    · rw [hres]; dsimp only [nmodVecDotRef]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hnPos) n.isLt)]

private theorem nmod_exec_valid_vec_add {inWs auxWs outPre tail' : List (BitVec 64)}
    {n len : BitVec 64} (hnPos : 0 < n.toNat) (h3in : 3 ≤ inWs.length)
    (houtPrePos : 1 ≤ outPre.length) (htailL : tail'.length = 3)
    (hopAdd : (inWs[0]'(by omega)) = 3#64) (hnEq : (inWs[1]'(by omega)) = n)
    (hlenEq : (inWs[2]'(by omega)) = len)
    (hlenInN : len.toNat ≤ inWs.length - 3) (hlenAuxN : len.toNat ≤ auxWs.length)
    (hlenOutN : len.toNat ≤ outPre.length)
    (hv1Lt : ∀ w ∈ (inWs.drop 3).take len.toNat, w.toNat < n.toNat)
    (hv2Lt : ∀ w ∈ auxWs.take len.toNat, w.toNat < n.toNat) :
    let addRes := natToWords (nmodVecAddRef n.toNat
      (wordsToNat ((inWs.drop 3).take len.toNat)) (wordsToNat (auxWs.take len.toNat)))
    NmodExecValid (wordsToNat inWs) (wordsToNat auxWs)
      (wordsToNat ((addRes ++ outPre.drop len.toNat) ++ tail')) := by
  intro addRes
  have haddLen : addRes.length = len.toNat := by
    dsimp only [addRes, natToWords]; rw [List.length_map]
    have h1 : (wordsToNat ((inWs.drop 3).take len.toNat)).length = len.toNat := by
      simp [wordsToNat, List.length_take]; omega
    have h2 : (wordsToNat (auxWs.take len.toNat)).length = len.toNat := by
      simp [wordsToNat, List.length_take]; omega
    rw [nmodVecAddRef_length n.toNat _ _ (by omega), h1]
  refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat, haddLen, htailL]; omega, ?_⟩
  dsimp only
  rw [wordsToNat_getD (i := 0) (by omega), wordsToNat_getD (i := 1) (by omega), hnEq]
  refine ⟨hnPos, Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))⟩
  · have := congrArg BitVec.toNat hopAdd; simpa [flintNmodOpVecAdd] using this
  · rw [wordsToNat_getD (i := 2) (by omega), hlenEq, wordsToNat_drop_eq, wordsToNat_take_eq,
      wordsToNat_take_eq, wordsToNat_take_eq]
    refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat]; omega,
      by simp [wordsToNat, haddLen, htailL]; omega, ?_, ?_, ?_⟩
    · intro x hx; simp only [wordsToNat, List.mem_map] at hx
      rcases hx with ⟨w, hw, rfl⟩; exact hv1Lt w hw
    · intro y hy; simp only [wordsToNat, List.mem_map] at hy
      rcases hy with ⟨w, hw, rfl⟩; exact hv2Lt w hw
    · have htake : ((addRes ++ outPre.drop len.toNat) ++ tail').take len.toNat = addRes := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      rw [htake]
      exact wordsToNat_natToWords_of_lt (nmodVecAddRef_lt n.isLt hnPos _ _)

private theorem nmod_exec_valid_vec_shoup {inWs auxWs outPre tail' : List (BitVec 64)}
    {n len c : BitVec 64} (hnPos : 0 < n.toNat) (hnLe63N : n.toNat ≤ 2 ^ 63)
    (h4in : 4 ≤ inWs.length) (houtPrePos : 1 ≤ outPre.length) (htailL : tail'.length = 3)
    (hopShoup : (inWs[0]'(by omega)) = 4#64) (hnEq : (inWs[1]'(by omega)) = n)
    (hlenEq : (inWs[2]'(by omega)) = len) (hcEq : (inWs[3]'(by omega)) = c)
    (hcLtN : c.toNat < n.toNat) (hlenInN : len.toNat ≤ inWs.length - 4)
    (hlenOutN : len.toNat ≤ outPre.length) :
    let sRes := natToWords (nmodVecScalarMulRef n.toNat c.toNat
      (wordsToNat ((inWs.drop 4).take len.toNat)))
    NmodExecValid (wordsToNat inWs) (wordsToNat auxWs)
      (wordsToNat ((sRes ++ outPre.drop len.toNat) ++ tail')) := by
  intro sRes
  have hsLen : sRes.length = len.toNat := by
    dsimp only [sRes, natToWords]; rw [List.length_map, nmodVecScalarMulRef_length]
    simp [wordsToNat, List.length_take]; omega
  refine ⟨by simp [wordsToNat]; omega, by simp [wordsToNat, hsLen, htailL]; omega, ?_⟩
  dsimp only
  rw [wordsToNat_getD (i := 0) (by omega), wordsToNat_getD (i := 1) (by omega), hnEq]
  refine ⟨hnPos, Or.inr (Or.inr (Or.inr (Or.inr
    ⟨?_, by simp [wordsToNat]; omega, hnLe63N, ?_⟩)))⟩
  · have := congrArg BitVec.toNat hopShoup; simpa [flintNmodOpVecShoup] using this
  · rw [wordsToNat_getD (i := 2) (by omega), hlenEq, wordsToNat_getD (i := 3) (by omega), hcEq,
      wordsToNat_drop_eq, wordsToNat_take_eq, wordsToNat_take_eq]
    refine ⟨hcLtN, by simp [wordsToNat]; omega, by simp [wordsToNat, hsLen, htailL]; omega, ?_⟩
    have htake : ((sRes ++ outPre.drop len.toNat) ++ tail').take len.toNat = sRes := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    rw [htake]
    exact wordsToNat_natToWords_of_lt (nmodVecScalarMulRef_lt n.isLt hnPos _)

public section

theorem flint_nmod_exec_wp (Γ : Env)
    (hInit : Γ.Has "nmod_init" nmodInitSpec)
    (hPow : Γ.Has "nmod_pow_ui" nmodPowUiSpec)
    (hGcd : Γ.Has "n_gcdinv" nGcdinvSpec)
    (hDot : Γ.Has "_nmod_vec_dot" nmodVecDotSpec)
    (hAdd : Γ.Has "_nmod_vec_add" nmodVecAddSpec)
    (hShoup : Γ.Has "_nmod_vec_scalar_mul_nmod_shoup" nmodVecScalarMulShoupSpec)
    (hLt : Γ.Has "flint_vec_lt" flintVecLtSpec) :
    ∀ xs m Q X, flintNmodExecSpec xs m Q X → Func.wp Γ flint_nmod_exec.body xs m Q X := by
  rintro ⟨inPtr, inLen, auxPtr, auxLen, outPtr, outLen, ⟨⟩⟩ m Q X
    ⟨inBs, auxBs, outBs, R, hinL, hauxL, houtL, hin64, haux64, hout64, hm, hQ⟩
  have hret0 : ∀ (outBs' : List UInt8) (m' : Mem 64), outBs'.length = outBs.length →
      (bytes inPtr inBs ⋆ bytes auxPtr auxBs ⋆ bytes outPtr outBs' ⋆ R) m' → Q (0#64, ()) m' :=
    fun outBs' m' hl hm' => hQ 0#64 outBs' m' hl (Or.inl rfl) (fun h => absurd h (by decide)) hm'
  dsimp only [Func.wp, flint_nmod_exec, flint_nmod_exec_body]
  wp_unfold
  -- Alignment checks (`(in_len & 7) != 0 || (aux_len & 7) != 0 || (out_len & 7) != 0`)
  refine ⟨fun _ => hret0 outBs m rfl hm, fun hinA => ?_⟩
  refine ⟨fun _ => hret0 outBs m rfl hm, fun hauxA => ?_⟩
  refine ⟨fun _ => hret0 outBs m rfl hm, fun houtA => ?_⟩
  obtain ⟨inWs, hinWsL, hinWsB⟩ := exists_words64_of_and7 hinL hinA
  obtain ⟨auxWs, hauxWsL, hauxWsB⟩ := exists_words64_of_and7 hauxL hauxA
  obtain ⟨outWs, houtWsL, houtWsB⟩ := exists_words64_of_and7 houtL houtA
  have hinFit : 8 * inWs.length ≤ 2 ^ 64 := by rw [← bytesOf_len64, hinWsB]; omega
  have hauxFit : 8 * auxWs.length ≤ 2 ^ 64 := by rw [← bytesOf_len64, hauxWsB]; omega
  have houtFit : 8 * outWs.length ≤ 2 ^ 64 := by rw [← bytesOf_len64, houtWsB]; omega
  have hmArr : (array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ array64 outPtr outWs ⋆ R) m := by
    rw [array64_bytesOf_eq inPtr inWs hinFit, array64_bytesOf_eq auxPtr auxWs hauxFit,
      array64_bytesOf_eq outPtr outWs houtFit, hinWsB, hauxWsB, houtWsB]
    exact hm
  have hret0Arr : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64), outWs'.length = outWs.length →
      (array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ array64 outPtr outWs' ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro outWs' m' hlen' hm'
    have hfit' : 8 * outWs'.length ≤ 2 ^ 64 := by omega
    refine hret0 (bytesOf (t := i64) outWs') m'
      (by rw [bytesOf_len64, ← houtWsB, bytesOf_len64, hlen']) ?_
    rw [← array64_bytesOf_eq outPtr outWs' hfit', ← hinWsB, ← array64_bytesOf_eq inPtr inWs hinFit,
      ← hauxWsB, ← array64_bytesOf_eq auxPtr auxWs hauxFit]
    exact hm'
  have hinWTo : (inLen >>> 3).toNat = inWs.length := by rw [toNat_shr3_fl, hinWsL]
  have hauxWTo : (auxLen >>> 3).toNat = auxWs.length := by rw [toNat_shr3_fl, hauxWsL]
  have houtWTo : (outLen >>> 3).toNat = outWs.length := by rw [toNat_shr3_fl, houtWsL]
  -- Length header checks (`in_words < 3 || out_words < 4`)
  refine ⟨fun _ => hret0 outBs m rfl hm, fun hinGe3 => ?_⟩
  refine ⟨fun _ => hret0 outBs m rfl hm, fun houtGe4 => ?_⟩
  have h3in : 3 ≤ inWs.length := by
    have : ¬ (inLen >>> 3).toNat < 3 := by simpa [BitVec.ult] using hinGe3
    omega
  have h4out : 4 ≤ outWs.length := by
    have : ¬ (outLen >>> 3).toNat < 4 := by simpa [BitVec.ult] using houtGe4
    omega
  -- Load `op = in_w[0]`, `n = in_w[1]`
  have hLdOp : loadVal m i64 (inPtr + 0 * 8) = some (inWs[0]'(by omega)) :=
    loadVal_array64 (m := m) (a := inPtr) (xs := inWs) (i := 0)
      (R := array64 auxPtr auxWs ⋆ array64 outPtr outWs ⋆ R) (by omega) (by framecalc using hmArr)
  have hLdN : loadVal m i64 (inPtr + 8#64) = some (inWs[1]'(by omega)) :=
    loadVal_array64 (m := m) (a := inPtr) (xs := inWs) (i := 1)
      (R := array64 auxPtr auxWs ⋆ array64 outPtr outWs ⋆ R) (by omega) (by framecalc using hmArr)
  refine ⟨inWs[0]'(by omega), hLdOp, ?_⟩
  refine ⟨inWs[1]'(by omega), hLdN, ?_⟩
  -- `if (n == 0) return 0;`
  refine ⟨fun _ => hret0 outBs m rfl hm, fun hnNz => ?_⟩
  let n := inWs[1]'(by omega)
  have hnPos : 0 < n.toNat := Nat.pos_of_ne_zero fun h0 => hnNz (BitVec.eq_of_toNat_eq h0)
  -- Split `outWs` into `outPre` (`outWs.length - 3` words) and `outTail` (`3` words for `nmod_t`)
  let outPre := outWs.take (outWs.length - 3)
  let outTail := outWs.drop (outWs.length - 3)
  let modPtr := outPtr + (outLen >>> 3 - 3#64) * 8#64
  have hmodPtrEq : modPtr = outPtr + BitVec.ofNat 64 (8 * (outWs.length - 3)) := by
    dsimp only [modPtr]
    rw [ptr_add_sub3_mul8 outPtr (outLen >>> 3) (by omega), houtWTo]
  have hmSplit : (array64 modPtr outTail ⋆
      (array64 outPtr outPre ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m := by
    have hs := array64_split_tail3 outPtr outWs (by omega) houtFit
    rw [← hmodPtrEq] at hs
    rw [hs] at hmArr
    framecalc using hmArr
  -- Call `nmod_init(mod, n)`
  apply wp_call_of_spec; dsimp only [vals, Arg.val]
  refine hInit _ m _ X ⟨outTail,
    array64 outPtr outPre ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R,
    hnPos, by simp [outTail]; omega, hmSplit, ?_⟩
  intro m1 hm1
  wp_unfold
  -- Helper to rejoin `outPre'` + `NmodCtxAt` back to `bytes outPtr outBs'` and discharge `Q`
  have hrejoin0 : ∀ (outPre' : List (BitVec 64)) (m' : Mem 64),
      outPre'.length = outWs.length - 3 →
      (NmodCtxAt modPtr n ⋆
        (array64 outPtr outPre' ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m' →
      Q (0#64, ()) m' := by
    intro outPre' m' hlen' hm'
    obtain ⟨tail', htailL, hmTail⟩ := nmodCtx_to_array64 hm'
    have hjoin : (array64 outPtr (outPre' ++ tail') ⋆ array64 inPtr inWs ⋆
        array64 auxPtr auxWs ⋆ R) m' := by
      have ha := array64_append outPtr outPre' tail'
      rw [hlen', ← hmodPtrEq] at ha
      have h1 : ((array64 outPtr outPre' ⋆ array64 modPtr tail') ⋆
          (array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m' := by framecalc using hmTail
      rw [← ha] at h1
      framecalc using h1
    exact hret0Arr (outPre' ++ tail') m' (by simp [hlen', htailL]; omega)
      (by framecalc using hjoin)
  have hrejoin1 : ∀ (outPre' : List (BitVec 64)) (m' : Mem 64),
      outPre'.length = outWs.length - 3 →
      (NmodCtxAt modPtr n ⋆
        (array64 outPtr outPre' ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m' →
      (∀ tail' : List (BitVec 64), tail'.length = 3 →
        NmodExecValid (wordsToNat inWs) (wordsToNat auxWs) (wordsToNat (outPre' ++ tail'))) →
      Q (1#64, ()) m' := by
    intro outPre' m' hlen' hm' hval
    obtain ⟨tail', htailL, hmTail⟩ := nmodCtx_to_array64 hm'
    let outWs' := outPre' ++ tail'
    have houtL' : outWs'.length = outWs.length := by simp [outWs', hlen', htailL]; omega
    have hfit' : 8 * outWs'.length ≤ 2 ^ 64 := by omega
    have hjoin : (array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ array64 outPtr outWs' ⋆ R) m' := by
      have ha := array64_append outPtr outPre' tail'
      rw [hlen', ← hmodPtrEq] at ha
      have h1 : ((array64 outPtr outPre' ⋆ array64 modPtr tail') ⋆
          (array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m' := by framecalc using hmTail
      rw [← ha] at h1
      framecalc using h1
    refine hQ 1#64 (bytesOf (t := i64) outWs') m'
      (by rw [bytesOf_len64, ← houtWsB, bytesOf_len64, houtL']) (Or.inr rfl)
      (fun _ => ⟨inWs, auxWs, outWs', hinWsB, hauxWsB, rfl, hval tail' htailL⟩) ?_
    rw [← array64_bytesOf_eq outPtr outWs' hfit', ← hinWsB, ← array64_bytesOf_eq inPtr inWs hinFit,
      ← hauxWsB, ← array64_bytesOf_eq auxPtr auxWs hauxFit]
    exact hjoin
  have houtPreL : outPre.length = outWs.length - 3 := by simp [outPre]
  -- Dispatch on `op` (`0..4`)
  -- Op 0: `FLINT_NMOD_OP_POW`
  refine ⟨fun hopPow => ?_, fun hnePow => ?_⟩
  · refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hinGe4 => ?_⟩
    have h4in : 4 ≤ inWs.length := by
      have : ¬ (inLen >>> 3).toNat < 4 := by simpa [BitVec.ult] using hinGe4
      omega
    have hLdA : loadVal m1 i64 (inPtr + 16#64) = some (inWs[2]'(by omega)) :=
      loadVal_array64 (a := inPtr) (xs := inWs) (i := 2) (by omega) (by framecalc using hm1)
    have hLdE : loadVal m1 i64 (inPtr + 24#64) = some (inWs[3]'(by omega)) :=
      loadVal_array64 (a := inPtr) (xs := inWs) (i := 3) (by omega) (by framecalc using hm1)
    refine ⟨inWs[2]'(by omega), hLdA, ?_⟩
    refine ⟨inWs[3]'(by omega), hLdE, ?_⟩
    refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun haLt => ?_⟩
    have haLtN : (inWs[2]'(by omega)).toNat < n.toNat := by simpa [BitVec.ule] using haLt
    apply wp_call_of_spec; dsimp only [vals, Arg.val]
    refine hPow _ m1 _ X ⟨n, array64 outPtr outPre ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R,
      haLtN, hm1, ?_⟩
    dsimp only; wp_unfold
    let resW := BitVec.ofNat 64
      (nmodPowRef (inWs[2]'(by omega)).toNat (inWs[3]'(by omega)).toNat n.toNat)
    have hprePos : 0 < outPre.length := by simp [outPre]; omega
    have hst := store_array64 (m := m1) (a := outPtr) (xs := outPre) (i := 0) (v := resW)
      (R := NmodCtxAt modPtr n ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)
      hprePos (by framecalc using hm1)
    have hst0 : storeOk m1 i64 (outPtr + 0 * 8) := hst.1
    have hstM : (NmodCtxAt modPtr n ⋆
        (array64 outPtr (outPre.set 0 resW) ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R))
        (storeMem m1 i64 (outPtr + 0 * 8) resW) := by
      have h := hst.2; framecalc using h
    refine ⟨hst0, hrejoin1 (outPre.set 0 resW) _ (by simp [houtPreL]) hstM
      fun tail' htailL => nmod_exec_valid_pow hnPos h4in hprePos htailL hopPow rfl haLtN rfl⟩
  -- Op 1: `FLINT_NMOD_OP_GCDINV`
  · refine ⟨fun hopGcd => ?_, fun hneGcd => ?_⟩
    · refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun houtGe5 => ?_⟩
      have h5out : 5 ≤ outWs.length := by
        have : ¬ (outLen >>> 3).toNat < 5 := by simpa [BitVec.ult] using houtGe5
        omega
      have hLdA : loadVal m1 i64 (inPtr + 16#64) = some (inWs[2]'(by omega)) :=
        loadVal_array64 (a := inPtr) (xs := inWs) (i := 2) (by omega) (by framecalc using hm1)
      refine ⟨inWs[2]'(by omega), hLdA, ?_⟩
      refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun haLt => ?_⟩
      have haLtN : (inWs[2]'(by omega)).toNat < n.toNat := by simpa [BitVec.ule] using haLt
      have hpreGe2 : 2 ≤ outPre.length := by simp [outPre]; omega
      -- Split `outPre` into `[w0, w1] ++ outPre.drop 2` to expose `cell (outPtr + 8) w1`
      obtain ⟨w0, w1, rest, houtEq⟩ : ∃ w0 w1 rest, outPre = w0 :: w1 :: rest := by
        cases h0 : outPre with
        | nil => simp [h0] at hpreGe2
        | cons x0 r0 =>
          cases h1 : r0 with
          | nil => simp [h0, h1] at hpreGe2
          | cons x1 r1 => exact ⟨x0, x1, r1, rfl⟩
      have hmCell : (cell (t := i64) (outPtr + 1 * 8) w1 ⋆
          (cell (t := i64) (outPtr + 0 * 8) w0 ⋆ array64 (outPtr + 16#64) rest ⋆
            NmodCtxAt modPtr n ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m1 := by
        have ha : array64 outPtr outPre =
            (cell (t := i64) (outPtr + 0 * 8) w0 ⋆
              (cell (t := i64) (outPtr + 1 * 8) w1 ⋆ array64 (outPtr + 16#64) rest)) := by
          rw [houtEq]; simp only [array64, cell64_eq_cell_i64, BitVec.add_assoc]
          rw [show outPtr + 0 * 8 = outPtr by simp, show outPtr + 1 * 8 = outPtr + 8 by simp,
            show (8 : BitVec 64) + 8 = 16#64 by decide]
        rw [ha] at hm1
        framecalc using hm1
      apply wp_call_of_spec; dsimp only [vals, Arg.val]
      refine hGcd _ m1 _ X ⟨w1, _, hnPos, haLtN, hmCell, ?_⟩
      intro s m2 hsLt hsBez hm2
      dsimp only; wp_unfold
      let gW := BitVec.ofNat 64 (Nat.gcd (inWs[2]'(by omega)).toNat n.toNat)
      obtain ⟨hok, hm3⟩ := store_cell gW (by decide) (by framecalc using hm2 :
        (cell (t := i64) (outPtr + 0 * 8) w0 ⋆
          (cell (t := i64) (outPtr + 1 * 8) s ⋆ array64 (outPtr + 16#64) rest ⋆
            NmodCtxAt modPtr n ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m2)
      let outPre' := gW :: s :: rest
      have hrepack : (NmodCtxAt modPtr n ⋆
          (array64 outPtr outPre' ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R))
          (storeMem m2 i64 (outPtr + 0 * 8) gW) := by
        have ha : array64 outPtr outPre' =
            (cell (t := i64) (outPtr + 0 * 8) gW ⋆
              (cell (t := i64) (outPtr + 1 * 8) s ⋆ array64 (outPtr + 16#64) rest)) := by
          dsimp only [outPre']; simp only [array64, cell64_eq_cell_i64, BitVec.add_assoc]
          rw [show outPtr + 0 * 8 = outPtr by simp, show outPtr + 1 * 8 = outPtr + 8 by simp,
            show (8 : BitVec 64) + 8 = 16#64 by decide]
        rw [ha]; framecalc using hm3
      refine ⟨hok, hrejoin1 outPre' _ (by
        have : outPre'.length = outPre.length := by simp [outPre', houtEq]
        rw [this, houtPreL]) hrepack
        fun tail' htailL =>
          nmod_exec_valid_gcdinv hnPos h3in htailL hopGcd rfl haLtN rfl hsLt hsBez⟩
    -- Op 2: `FLINT_NMOD_OP_VEC_DOT`
    · refine ⟨fun hopDot => ?_, fun hneDot => ?_⟩
      · have hLdLen : loadVal m1 i64 (inPtr + 16#64) = some (inWs[2]'(by omega)) :=
          loadVal_array64 (a := inPtr) (xs := inWs) (i := 2) (by omega) (by framecalc using hm1)
        refine ⟨inWs[2]'(by omega), hLdLen, ?_⟩
        let len := inWs[2]'(by omega)
        have hinSub3 : (inLen >>> 3 - 3#64).toNat = inWs.length - 3 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 3 ≤ (inLen >>> 3).toNat; omega),
            hinWTo]; rfl
        refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenIn => ?_⟩
        refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenAux => ?_⟩
        have hlenInN : len.toNat ≤ inWs.length - 3 := by
          have : ¬ (inLen >>> 3 - 3#64).toNat < len.toNat := by simpa [BitVec.ult] using hlenIn
          omega
        have hlenAuxN : len.toNat ≤ auxWs.length := by
          have : ¬ (auxLen >>> 3).toNat < len.toNat := by simpa [BitVec.ult] using hlenAux
          omega
        have hinSplit : array64 inPtr inWs =
            (array64 inPtr (inWs.take 3) ⋆ array64 (inPtr + 3 * 8) (inWs.drop 3)) :=
          array64_split inPtr inWs 3 h3in hinFit
        -- `flint_vec_lt(v1, len, n)`
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hLt _ m1 _ X ⟨inWs.drop 3,
          NmodCtxAt modPtr n ⋆ array64 outPtr outPre ⋆ array64 inPtr (inWs.take 3) ⋆
            array64 auxPtr auxWs ⋆ R,
          by simp; omega, by rw [hinSplit] at hm1; framecalc using hm1, ?_⟩
        intro rc1 hrc1 hiff1
        dsimp only; wp_unfold
        refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hrc1Nz => ?_⟩
        have hrc1Eq : rc1 = 1#64 := by
          rcases hrc1 with rfl | rfl
          · exact absurd rfl hrc1Nz
          · rfl
        have hv1Lt := hiff1.mp hrc1Eq
        -- `flint_vec_lt(aux_w, len, n)`
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hLt _ m1 _ X ⟨auxWs,
          NmodCtxAt modPtr n ⋆ array64 outPtr outPre ⋆ array64 inPtr inWs ⋆ R,
          hlenAuxN, by framecalc using hm1, ?_⟩
        intro rc2 hrc2 hiff2
        dsimp only; wp_unfold
        refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hrc2Nz => ?_⟩
        have hrc2Eq : rc2 = 1#64 := by
          rcases hrc2 with rfl | rfl
          · exact absurd rfl hrc2Nz
          · rfl
        have hv2Lt := hiff2.mp hrc2Eq
        -- `_nmod_vec_dot(v1, aux_w, len, mod)`
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hDot _ m1 _ X ⟨inWs.drop 3, auxWs, n,
          array64 outPtr outPre ⋆ array64 inPtr (inWs.take 3) ⋆ R,
          by simp; omega, hlenAuxN, by rw [hinSplit] at hm1; framecalc using hm1, ?_⟩
        dsimp only; wp_unfold
        let resW := BitVec.ofNat 64
          (nmodVecDotRef n.toNat (wordsToNat ((inWs.drop 3).take len.toNat))
            (wordsToNat (auxWs.take len.toNat)))
        have hprePos : 0 < outPre.length := by rw [houtPreL]; omega
        have hst := store_array64 (m := m1) (a := outPtr) (xs := outPre) (i := 0) (v := resW)
          (R := NmodCtxAt modPtr n ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)
          hprePos (by framecalc using hm1)
        have hst0 : storeOk m1 i64 (outPtr + 0 * 8) := hst.1
        have hstM : (NmodCtxAt modPtr n ⋆
            (array64 outPtr (outPre.set 0 resW) ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R))
            (storeMem m1 i64 (outPtr + 0 * 8) resW) := by
          have h := hst.2; framecalc using h
        refine ⟨hst0, hrejoin1 (outPre.set 0 resW) _ (by simp [houtPreL]) hstM
          fun tail' htailL => nmod_exec_valid_vec_dot hnPos h3in hprePos htailL hopDot rfl rfl
            hlenInN hlenAuxN hv1Lt hv2Lt rfl⟩
      -- Op 3: `FLINT_NMOD_OP_VEC_ADD`
      · refine ⟨fun hopAdd => ?_, fun hneAdd => ?_⟩
        · have hLdLen : loadVal m1 i64 (inPtr + 16#64) = some (inWs[2]'(by omega)) :=
            loadVal_array64 (a := inPtr) (xs := inWs) (i := 2) (by omega) (by framecalc using hm1)
          refine ⟨inWs[2]'(by omega), hLdLen, ?_⟩
          let len := inWs[2]'(by omega)
          have hinSub3 : (inLen >>> 3 - 3#64).toNat = inWs.length - 3 := by
            rw [BitVec.toNat_sub_of_le
              (by rw [BitVec.le_def]; change 3 ≤ (inLen >>> 3).toNat; omega), hinWTo]; rfl
          have houtSub3 : (outLen >>> 3 - 3#64).toNat = outWs.length - 3 := by
            rw [BitVec.toNat_sub_of_le
              (by rw [BitVec.le_def]; change 3 ≤ (outLen >>> 3).toNat; omega), houtWTo]; rfl
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenIn => ?_⟩
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenAux => ?_⟩
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenOut => ?_⟩
          have hlenInN : len.toNat ≤ inWs.length - 3 := by
            have : ¬ (inLen >>> 3 - 3#64).toNat < len.toNat := by simpa [BitVec.ult] using hlenIn
            omega
          have hlenAuxN : len.toNat ≤ auxWs.length := by
            have : ¬ (auxLen >>> 3).toNat < len.toNat := by simpa [BitVec.ult] using hlenAux
            omega
          have hlenOutN : len.toNat ≤ outWs.length - 3 := by
            have : ¬ (outLen >>> 3 - 3#64).toNat < len.toNat := by simpa [BitVec.ult] using hlenOut
            omega
          have hinSplit : array64 inPtr inWs =
              (array64 inPtr (inWs.take 3) ⋆ array64 (inPtr + 3 * 8) (inWs.drop 3)) :=
            array64_split inPtr inWs 3 h3in hinFit
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hLt _ m1 _ X ⟨inWs.drop 3,
            NmodCtxAt modPtr n ⋆ array64 outPtr outPre ⋆ array64 inPtr (inWs.take 3) ⋆
              array64 auxPtr auxWs ⋆ R,
            by simp; omega, by rw [hinSplit] at hm1; framecalc using hm1, ?_⟩
          intro rc1 hrc1 hiff1
          dsimp only; wp_unfold
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hrc1Nz => ?_⟩
          have hv1Lt := hiff1.mp (by rcases hrc1 with rfl | rfl; exact absurd rfl hrc1Nz; rfl)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hLt _ m1 _ X ⟨auxWs,
            NmodCtxAt modPtr n ⋆ array64 outPtr outPre ⋆ array64 inPtr inWs ⋆ R,
            hlenAuxN, by framecalc using hm1, ?_⟩
          intro rc2 hrc2 hiff2
          dsimp only; wp_unfold
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hrc2Nz => ?_⟩
          have hv2Lt := hiff2.mp (by rcases hrc2 with rfl | rfl; exact absurd rfl hrc2Nz; rfl)
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hAdd _ m1 _ X ⟨outPre, inWs.drop 3, auxWs, n,
            array64 inPtr (inWs.take 3) ⋆ R,
            by rw [houtPreL]; exact hlenOutN, by simp; omega, hlenAuxN, hv1Lt, hv2Lt,
            by rw [hinSplit] at hm1; framecalc using hm1, ?_⟩
          intro m2
          dsimp only
          intro hm2
          wp_unfold
          let addRes := natToWords (nmodVecAddRef n.toNat
            (wordsToNat ((inWs.drop 3).take len.toNat)) (wordsToNat (auxWs.take len.toNat)))
          let outPre' := addRes ++ outPre.drop len.toNat
          have haddLen : addRes.length = len.toNat := by
            dsimp only [addRes, natToWords]
            rw [List.length_map]
            have h1 : (wordsToNat ((inWs.drop 3).take len.toNat)).length = len.toNat := by
              simp [wordsToNat, List.length_take]; omega
            have h2 : (wordsToNat (auxWs.take len.toNat)).length = len.toNat := by
              simp [wordsToNat, List.length_take]; omega
            have hl := nmodVecAddRef_length n.toNat (wordsToNat ((inWs.drop 3).take len.toNat))
              (wordsToNat (auxWs.take len.toNat)) (by omega)
            rw [hl, h1]
          have hm2' : (NmodCtxAt modPtr n ⋆
              (array64 outPtr outPre' ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m2 := by
            have h1 : ((array64 inPtr (inWs.take 3) ⋆ array64 (inPtr + 3 * 8) (inWs.drop 3)) ⋆
                (NmodCtxAt modPtr n ⋆ array64 outPtr outPre' ⋆ array64 auxPtr auxWs ⋆ R)) m2 := by
              framecalc using hm2
            rw [← hinSplit] at h1
            framecalc using h1
          refine hrejoin1 outPre' m2 (by simp [outPre', haddLen, houtPreL]; omega) hm2'
            fun tail' htailL => nmod_exec_valid_vec_add hnPos h3in (by rw [houtPreL]; omega)
              htailL hopAdd rfl rfl hlenInN hlenAuxN (by rw [houtPreL]; exact hlenOutN) hv1Lt hv2Lt
        -- Op 4: `FLINT_NMOD_OP_VEC_SHOUP`
        · refine ⟨fun hopShoup => ?_, fun _ => hrejoin0 outPre m1 houtPreL hm1⟩
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hinGe4 => ?_⟩
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hnLe63 => ?_⟩
          have h4in : 4 ≤ inWs.length := by
            have : ¬ (inLen >>> 3).toNat < 4 := by simpa [BitVec.ult] using hinGe4
            omega
          have hnLe63N : n.toNat ≤ 2 ^ 63 := by
            have : ¬ (0x8000000000000000#64 : BitVec 64).toNat < n.toNat := by
              simpa [BitVec.ult] using hnLe63
            change ¬ 2 ^ 63 < n.toNat at this; omega
          have hLdLen : loadVal m1 i64 (inPtr + 16#64) = some (inWs[2]'(by omega)) :=
            loadVal_array64 (a := inPtr) (xs := inWs) (i := 2) (by omega) (by framecalc using hm1)
          have hLdC : loadVal m1 i64 (inPtr + 24#64) = some (inWs[3]'(by omega)) :=
            loadVal_array64 (a := inPtr) (xs := inWs) (i := 3) (by omega) (by framecalc using hm1)
          refine ⟨inWs[2]'(by omega), hLdLen, ?_⟩
          refine ⟨inWs[3]'(by omega), hLdC, ?_⟩
          let len := inWs[2]'(by omega)
          let c := inWs[3]'(by omega)
          have hinSub4 : (inLen >>> 3 - 4#64).toNat = inWs.length - 4 := by
            rw [BitVec.toNat_sub_of_le
              (by rw [BitVec.le_def]; change 4 ≤ (inLen >>> 3).toNat; omega), hinWTo]; rfl
          have houtSub3 : (outLen >>> 3 - 3#64).toNat = outWs.length - 3 := by
            rw [BitVec.toNat_sub_of_le
              (by rw [BitVec.le_def]; change 3 ≤ (outLen >>> 3).toNat; omega), houtWTo]; rfl
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hcLt => ?_⟩
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenIn => ?_⟩
          refine ⟨fun _ => hrejoin0 outPre m1 houtPreL hm1, fun hlenOut => ?_⟩
          have hcLtN : c.toNat < n.toNat := by simpa [BitVec.ule] using hcLt
          have hlenInN : len.toNat ≤ inWs.length - 4 := by
            have : ¬ (inLen >>> 3 - 4#64).toNat < len.toNat := by simpa [BitVec.ult] using hlenIn
            omega
          have hlenOutN : len.toNat ≤ outWs.length - 3 := by
            have : ¬ (outLen >>> 3 - 3#64).toNat < len.toNat := by simpa [BitVec.ult] using hlenOut
            omega
          have hinSplit : array64 inPtr inWs =
              (array64 inPtr (inWs.take 4) ⋆ array64 (inPtr + 4 * 8) (inWs.drop 4)) :=
            array64_split inPtr inWs 4 h4in hinFit
          apply wp_call_of_spec; dsimp only [vals, Arg.val]
          refine hShoup _ m1 _ X ⟨outPre, inWs.drop 4, n,
            array64 inPtr (inWs.take 4) ⋆ array64 auxPtr auxWs ⋆ R,
            by rw [houtPreL]; exact hlenOutN, by simp; omega, hnLe63N, hcLtN,
            by rw [hinSplit] at hm1; framecalc using hm1, ?_⟩
          intro m2
          dsimp only
          intro hm2
          wp_unfold
          let sRes := natToWords (nmodVecScalarMulRef n.toNat c.toNat
            (wordsToNat ((inWs.drop 4).take len.toNat)))
          let outPre' := sRes ++ outPre.drop len.toNat
          have hsLen : sRes.length = len.toNat := by
            dsimp only [sRes, natToWords]
            rw [List.length_map, nmodVecScalarMulRef_length]
            simp [wordsToNat, List.length_take]; omega
          have hm2' : (NmodCtxAt modPtr n ⋆
              (array64 outPtr outPre' ⋆ array64 inPtr inWs ⋆ array64 auxPtr auxWs ⋆ R)) m2 := by
            have h1 : ((array64 inPtr (inWs.take 4) ⋆ array64 (inPtr + 4 * 8) (inWs.drop 4)) ⋆
                (NmodCtxAt modPtr n ⋆ array64 outPtr outPre' ⋆ array64 auxPtr auxWs ⋆ R)) m2 := by
              framecalc using hm2
            rw [← hinSplit] at h1
            framecalc using h1
          refine hrejoin1 outPre' m2 (by simp [outPre', hsLen, houtPreL]; omega) hm2'
            fun tail' htailL => nmod_exec_valid_vec_shoup hnPos hnLe63N h4in
              (by rw [houtPreL]; omega) htailL hopShoup rfl rfl rfl hcLtN hlenInN
              (by rw [houtPreL]; exact hlenOutN)

/-! ## 2. Closed `ModuleOk` (`30` Functions, `0` Externs, `0` Exits) & `QbeUnit` -/

private theorem flintNmod_allFns_wf : AllFns Fn.Wf flintNmodModule.fns := by
  simp only [flintNmodModule, flintNmodFns, ulongExtras_fns, nmodCore_fns, nmodVec_fns,
    List.cons_append, List.nil_append, AllFns]
  refine ⟨n_preinvert_limb_guess_wf, n_preinvert_limb_prenorm_wf, flint_udiv_qrnnd_preinv_wf,
    n_mod2_preinv_norm_wf, n_ll_mod_preinv_norm_wf, n_ll_mod_preinv_wf,
    n_mulmod2_preinv_norm_wf, n_mulmod2_preinv_wf,
    n_mulmod_precomp_shoup_preinv_wf, n_mulmod_precomp_shoup_wf, n_mulmod_shoup_wf,
    n_powmod2_ui_preinv_norm_wf, n_powmod2_ui_preinv_wf, n_gcd_wf, n_gcdinv_wf,
    nmod_init_wf, nmod_add_wf, nmod_sub_wf, nmod_neg_wf, nmod_mul_wf, nmod_pow_ui_wf,
    nmod_inv_checked_wf,
    _nmod_vec_add_wf, _nmod_vec_sub_wf, _nmod_vec_neg_wf,
    _nmod_vec_scalar_mul_nmod_wf, _nmod_vec_scalar_mul_nmod_shoup_wf,
    _nmod_vec_dot_wf, flint_vec_lt_wf, flint_nmod_exec_wf, trivial⟩

private theorem flintNmodSpecs_sigs :
    flintNmodSpecs.map (fun e => (e.name, e.as, e.rs)) =
      flintNmodModule.fns.map (fun f => (f.name, f.as, f.rs)) := by
  rfl

/-- Closed whole-module soundness for all `30` FLINT `ulong_extras + nmod + nmod_vec` C0
functions (`<= std3`, `0` externs, `0` exits). -/
theorem flintNmodModule_ok : ModuleOk flintNmodEnv flintNmodModule := by
  refine ModuleOk.ofCanonicalSigs flintNmodModule_checkAcyclic flintNmod_allFns_wf
    flintNmodSpecs_sigs (fun Γ hSat => ?_)
  have hGuess : Γ.Has "n_preinvert_limb_guess" nPreinvertLimbGuessSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_preinvert_limb_guess", [i64], [i64],
      nPreinvertLimbGuessSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hInv : Γ.Has "n_preinvert_limb_prenorm" nPreinvertLimbPrenormSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_preinvert_limb_prenorm", [i64], [i64],
      nPreinvertLimbPrenormSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hUdiv : Γ.Has "flint_udiv_qrnnd_preinv" udivQrnndPreinvSpec :=
    hSat.has_of_noExit_false (e := ⟨"flint_udiv_qrnnd_preinv", [i64, i64, i64, i64], [i64, i64],
      udivQrnndPreinvSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hMod : Γ.Has "n_mod2_preinv_norm" nMod2PreinvNormSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_mod2_preinv_norm", [i64, i64, i64, i64], [i64],
      nMod2PreinvNormSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hLl : Γ.Has "n_ll_mod_preinv_norm" nLlModPreinvNormSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_ll_mod_preinv_norm", [i64, i64, i64, i64, i64], [i64],
      nLlModPreinvNormSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hMul : Γ.Has "n_mulmod2_preinv_norm" nMulmod2PreinvNormSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_mulmod2_preinv_norm", [i64, i64, i64, i64, i64], [i64],
      nMulmod2PreinvNormSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hShPre : Γ.Has "n_mulmod_precomp_shoup_preinv" nMulmodPrecompShoupPreinvSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_mulmod_precomp_shoup_preinv", [i64, i64, i64, i64], [i64],
      nMulmodPrecompShoupPreinvSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hShoup : Γ.Has "n_mulmod_shoup" nMulmodShoupSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_mulmod_shoup", [i64, i64, i64, i64], [i64],
      nMulmodShoupSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hPowN : Γ.Has "n_powmod2_ui_preinv_norm" nPowmod2UiPreinvNormSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_powmod2_ui_preinv_norm", [i64, i64, i64, i64, i64], [i64],
      nPowmod2UiPreinvNormSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hGcdinv : Γ.Has "n_gcdinv" nGcdinvSpec :=
    hSat.has_of_noExit_false (e := ⟨"n_gcdinv", [i64, i64, i64], [i64],
      nGcdinvSpec, false⟩) (by simp [flintNmodSpecs, ulongExtrasSpecs]) rfl
  have hInit : Γ.Has "nmod_init" nmodInitSpec :=
    hSat.has_of_noExit_false (e := ⟨"nmod_init", [i64, i64], [],
      nmodInitSpec, false⟩) (by simp [flintNmodSpecs, nmodCoreSpecs]) rfl
  have hPowUi : Γ.Has "nmod_pow_ui" nmodPowUiSpec :=
    hSat.has_of_noExit_false (e := ⟨"nmod_pow_ui", [i64, i64, i64], [i64],
      nmodPowUiSpec, false⟩) (by simp [flintNmodSpecs, nmodCoreSpecs]) rfl
  have hVAdd : Γ.Has "_nmod_vec_add" nmodVecAddSpec :=
    hSat.has_of_noExit_false (e := ⟨"_nmod_vec_add", [i64, i64, i64, i64, i64], [],
      nmodVecAddSpec, false⟩) (by simp [flintNmodSpecs, nmodVecSpecs]) rfl
  have hVShoup : Γ.Has "_nmod_vec_scalar_mul_nmod_shoup" nmodVecScalarMulShoupSpec :=
    hSat.has_of_noExit_false (e := ⟨"_nmod_vec_scalar_mul_nmod_shoup",
      [i64, i64, i64, i64, i64], [], nmodVecScalarMulShoupSpec, false⟩)
      (by simp [flintNmodSpecs, nmodVecSpecs]) rfl
  have hVDot : Γ.Has "_nmod_vec_dot" nmodVecDotSpec :=
    hSat.has_of_noExit_false (e := ⟨"_nmod_vec_dot", [i64, i64, i64, i64], [i64],
      nmodVecDotSpec, false⟩) (by simp [flintNmodSpecs, nmodVecSpecs]) rfl
  have hVLt : Γ.Has "flint_vec_lt" flintVecLtSpec :=
    hSat.has_of_noExit_false (e := ⟨"flint_vec_lt", [i64, i64, i64], [i64],
      flintVecLtSpec, false⟩) (by simp [flintNmodSpecs, nmodVecSpecs]) rfl
  simp only [TableImpl, flintNmodModule, flintNmodFns, ulongExtras_fns, nmodCore_fns, nmodVec_fns,
    flintNmodSpecs, ulongExtrasSpecs, nmodCoreSpecs, nmodVecSpecs,
    List.cons_append, List.nil_append]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, n_preinvert_limb_guess_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_preinvert_limb_prenorm_wp Γ hGuess⟩,
    ⟨⟨rfl, rfl, rfl⟩, flint_udiv_qrnnd_preinv_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_mod2_preinv_norm_wp Γ hUdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_ll_mod_preinv_norm_wp Γ hUdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_ll_mod_preinv_wp Γ hMod hLl⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_mulmod2_preinv_norm_wp Γ hUdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_mulmod2_preinv_wp Γ hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_mulmod_precomp_shoup_preinv_wp Γ hUdiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_mulmod_precomp_shoup_wp Γ hInv hShPre⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_mulmod_shoup_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_powmod2_ui_preinv_norm_wp Γ hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_powmod2_ui_preinv_wp Γ hPowN⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_gcd_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, n_gcdinv_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_init_wp Γ hInv⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_add_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_sub_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_neg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_mul_wp Γ hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_pow_ui_wp Γ hPowN⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_inv_checked_wp Γ hGcdinv⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_vec_add_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_vec_sub_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_vec_neg_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_vec_scalar_mul_nmod_wp Γ hMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_vec_scalar_mul_nmod_shoup_wp Γ hShPre hShoup⟩,
    ⟨⟨rfl, rfl, rfl⟩, nmod_vec_dot_wp Γ hMod hLl⟩,
    ⟨⟨rfl, rfl, rfl⟩, flint_vec_lt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, flint_nmod_exec_wp Γ hInit hPowUi hGcdinv hVDot hVAdd hVShoup hVLt⟩,
    trivial⟩

end

/-! ## 3. `QbeUnit`, `@[interp_realization]`, `NativeProc`, & `FastInterp` (`Verified6`) -/

@[expose] public section

/-- Verified arch-free `QbeUnit` for FLINT `ulong_extras + nmod + nmod_vec` (`30` fns). -/
def flintNmodUnit : QbeUnit :=
  ⟨flintNmodModule, flintNmodEnv, flintNmodModule_ok⟩

/-- Canonical `NativeAbi` for `flint_nmod_exec` (`buf2Out scrLen`). -/
def flintNmodAbi (scrLen : Nat := 4096) : NativeAbi :=
  NativeAbi.buf2Out scrLen scrLen

/-- Length-only arena domain for `flintNmodProc`. -/
def flintNmodDom (scrLen : Nat := 4096) : NativeDom :=
  nativeArenaDom (flintNmodAbi scrLen) maxNativeArenaBytes

/-- End-to-end `NativePost` for `flint_nmod_exec`: returns `0` or `1`, and `1` certifies
`NmodExecValid` on the decoded input, auxiliary, and output 64-bit word streams. -/
def flintNmodPost : NativePost := fun ins obs =>
  (obs.rc = 0#64 ∨ obs.rc = 1#64) ∧
  (obs.rc = 1#64 →
    ∃ (_ : 1 < ins.size) (_ : 0 < obs.outs.size)
      (inWs auxWs outWs : List (BitVec 64)),
      bytesOf (t := i64) inWs = ins[0] ∧
      bytesOf (t := i64) auxWs = ins[1] ∧
      bytesOf (t := i64) outWs = obs.outs[0] ∧
      NmodExecValid (wordsToNat inWs) (wordsToNat auxWs) (wordsToNat outWs))

/-- Registered verified interpreter realization for `flintNmodUnit`. -/
@[interp_realization]
def flintNmodInterpReal : InterpRealization flintNmodUnit :=
  InterpRealization.ofUnit flintNmodUnit rfl

end

public section

theorem flintNmod_callSpec (scrLen : Nat := 4096) :
    QbeCallSpec flintNmodUnit "flint_nmod_exec" (flintNmodAbi scrLen) (flintNmodDom scrLen)
      flintNmodPost := by
  refine QbeCallSpec.ofBuf2Out (U := flintNmodUnit) (fn := "flint_nmod_exec")
    (scrLen := scrLen) (outLen := scrLen) (Nat.le_refl _)
    (body := flint_nmod_exec.body)
    (by
      change flint_nmod_exec ∈ flintNmodModule.fns
      simp [flintNmodModule, flintNmodFns, nmodVec_fns])
    (fun _ h => h) ?_
  intro ins _ hi p0 p1 ps R m h0 h1 hs hm
  have hSat := Env.Sat.ofTable_self (tbl := flintNmodSpecs) (by decide)
  have hExec : flintNmodEnv.Has "flint_nmod_exec" flintNmodExecSpec :=
    hSat.has_of_noExit_false (e := ⟨"flint_nmod_exec", [i64, i64, i64, i64, i64, i64], [i64],
      flintNmodExecSpec, false⟩) (by simp [flintNmodSpecs, nmodVecSpecs]) rfl
  have hEnvEq : flintNmodUnit.env = flintNmodEnv := rfl
  rw [hEnvEq]
  have hmem : flint_nmod_exec ∈ flintNmodModule.fns := by
    simp [flintNmodModule, flintNmodFns, nmodVec_fns]
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  have hspec := (flintNmodModule_ok.fnsOk pre flint_nmod_exec post hsplit).2.2
  have h0_64 : (ins[0]).length < 2 ^ 64 := Nat.lt_of_le_of_lt h0 (by decide)
  have h1_64 : (ins[1]).length < 2 ^ 64 := Nat.lt_of_le_of_lt h1 (by decide)
  have hs_64 : scrLen < 2 ^ 64 := Nat.lt_of_le_of_lt hs (by decide)
  have hpre : flintNmodExecSpec
      (p0, BitVec.ofNat 64 (ins[0]).length, p1, BitVec.ofNat 64 (ins[1]).length,
        ps, BitVec.ofNat 64 scrLen, ()) m
      (fun vs m' => ∃ (outBs : List UInt8) (R' : Mem 64 → Prop),
        outBs.length = scrLen ∧ (Eq (outBs.At ps) ⋆ R') m' ∧ flintNmodPost ins ⟨vs.1, #[outBs]⟩)
      (fun _ _ _ _ => False) := by
    refine ⟨ins[0], ins[1], List.replicate scrLen 0, R,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h0_64],
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_64],
      by rw [List.length_replicate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs_64],
      h0_64, h1_64, by rw [List.length_replicate]; exact hs_64,
      by simpa [bytes] using hm, ?_⟩
    intro rc outBs' m' houtL' hrc hok hm'
    refine ⟨outBs', bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R,
      by simpa using houtL', by simpa [bytes] using (by framecalc using hm' :
        (bytes ps outBs' ⋆ (bytes p0 ins[0] ⋆ bytes p1 ins[1] ⋆ R)) m'), hrc, fun hr => ?_⟩
    obtain ⟨inWs, auxWs, outWs, h1', h2', h3', hv⟩ := hok hr
    exact ⟨hi, by simp, inWs, auxWs, outWs, h1', h2', h3', hv⟩
  exact hspec _ m _ _ (hExec _ m _ _ hpre)

/-- Arch-free verified `NativeProc` for FLINT `ulong_extras + nmod + nmod_vec`. -/
@[expose] public def flintNmodProc (scrLen : Nat := 4096) : NativeProc :=
  ⟨flintNmodUnit, "flint_nmod_exec", flintNmodAbi scrLen, flintNmodDom scrLen, flintNmodPost,
    flintNmod_callSpec scrLen⟩

/-- Base-0 `FastInterp` `Spec6At` contract derived directly from `flintNmod_callSpec`. -/
theorem flintNmod_spec6At (scrLen : Nat) :
    Spec6At flintNmodEnv flintNmodModule flint_nmod_exec
      (fun bs1 bs2 n =>
        n = scrLen ∧ flintNmodDom scrLen #[bs1, bs2] = true)
      (fun bs1 bs2 n rc m' =>
        ∃ out, m'.loadBytes (po bs1.length bs2.length) n = some out ∧
          flintNmodPost #[bs1, bs2] ⟨rc, #[out]⟩) :=
  Spec6At.ofQbeCallSpecAtFn (U := flintNmodUnit)
    (by simp [flintNmodUnit, flintNmodModule, flintNmodFns, nmodVec_fns]) rfl
    (flintNmod_callSpec scrLen)

/-- Fuel-free verified `FastInterp` (`Pack64VM`) bundle for `flintNmodModule` (`<= std3`). -/
@[expose] public def flintNmodVerified6 (scrLen : Nat) {P : Prog}
    (hc : FastInterp.compile flintNmodModule = .ok P) : Verified6 :=
  (Verified6.ofSpec flintNmodModule_ok rfl
    (by simp [flintNmodModule, flintNmodFns, nmodVec_fns])
    (flintNmod_spec6At scrLen) hc).slotAlloc.fuse

#assert_std3 flintNmodModule_ok
#assert_std3 flintNmod_callSpec
#assert_std3 flintNmodProc
#assert_std3 flintNmod_spec6At

end

end LeanQbe.T.Examples.Flint.Proofs
