/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_mult_acc`

Proves exact BoringSSL asymmetric mulcache accumulation against `Ref.MlKem768.multiplyNTTs`
(`mlkemScalarMultAccSpec`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Proofs.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem bv64_shl1_lt (i : BitVec 64) (hi : i.toNat < 128) :
    i <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) = BitVec.ofNat 64 (2 * i.toNat) := by
  have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : i.toNat * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64)]; omega

private theorem bv64_mul_const (n c : Nat) (hn : n < 256) (hc : c ≤ 8) :
    BitVec.ofNat 64 n * BitVec.ofNat 64 c = BitVec.ofNat 64 (c * n) := by
  have hnc : n * c ≤ 255 * 8 := Nat.mul_le_mul (by omega) hc
  have hcn : c * n ≤ 8 * 255 := Nat.mul_le_mul hc (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c * n < 2 ^ 64),
    Nat.mul_comm]

private theorem flatten_pair_getElem? {α : Type} (l : List (List α))
    (hlen : ∀ xs ∈ l, xs.length = 2) :
    ∀ k, l.flatten[k]? = (l[k / 2]?).bind (fun xs => xs[k % 2]?) := by
  induction l with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    have hxL : x.length = 2 := hlen x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ xs, y.length = 2 := fun y hy => hlen y (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons]
    by_cases hk : k < 2
    · rw [List.getElem?_append_left (by omega), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]; rfl
    · rw [List.getElem?_append_right (by omega), hxL, ih hrest (k - 2)]
      have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
      have hmod : k % 2 = (k - 2) % 2 := by omega
      rw [hdiv, hmod]; rfl

private theorem multiplyNTTs_even (a b : Poly) (k : Nat) (hk : k < 128) :
    (multiplyNTTs a b).getD (2 * k) 0 =
      (a.getD (2 * k) 0 * b.getD (2 * k) 0 +
        a.getD (2 * k + 1) 0 * b.getD (2 * k + 1) 0 * modRoot k) % mlkemQ := by
  unfold multiplyNTTs baseCaseMultiply
  rw [List.getD_eq_getElem?_getD, flatten_pair_getElem? _ (fun xs hxs => by
    simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl)]
  rw [show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega]
  simp [hk]

private theorem multiplyNTTs_odd (a b : Poly) (k : Nat) (hk : k < 128) :
    (multiplyNTTs a b).getD (2 * k + 1) 0 =
      (a.getD (2 * k) 0 * b.getD (2 * k + 1) 0 +
        a.getD (2 * k + 1) 0 * b.getD (2 * k) 0) % mlkemQ := by
  unfold multiplyNTTs baseCaseMultiply
  rw [List.getD_eq_getElem?_getD, flatten_pair_getElem? _ (fun xs hxs => by
    simp only [List.mem_map] at hxs; rcases hxs with ⟨_, _, rfl⟩; rfl)]
  rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
  simp [hk]

/-- WP soundness proof for `mlkem_scalar_mult_acc` against `mlkemScalarMultAccSpec`. -/
public theorem mlkem_scalar_mult_acc_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, mlkemScalarMultAccSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_mult_acc_body xs m Q X := by
  rintro ⟨accPtr, lhsPtr, rhsPtr, rcPtr, ⟨⟩⟩ m Q X
    ⟨acc0, lhs, rhs, bound, R, ⟨haccL, haccB⟩, hboundFit, ⟨hlhsL, hlhsB⟩, ⟨hrhsL, hrhsB⟩,
      hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_mult_acc_body
  dsimp only
  have hq : mlkemQ = 3329 := rfl
  let target := polyAdd acc0 (multiplyNTTs lhs rhs)
  have htargetL : target.length = mlkemN := by simp [target, polyAdd]
  let Inv : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) ml =>
    ∃ cur : Poly, i.toNat ≤ 128 ∧ cur.length = mlkemN ∧
      (array (t := i32) accPtr (polyToBv32 cur) ⋆ ScalarMem lhsPtr lhs ⋆
        ScalarMem rhsPtr rhs ⋆ array (t := i16) rcPtr (scalarMulcache rhs) ⋆ R) ml ∧
      (∀ idx < mlkemN,
        if idx < 2 * i.toNat then
          cur.getD idx 0 < bound + 2 * mlkemQ * mlkemQ ∧
          cur.getD idx 0 % mlkemQ = target.getD idx 0 % mlkemQ
        else cur.getD idx 0 = acc0.getD idx 0)
  refine wpRoInd_loop_inv Inv (fun (i, ()) _ => 128 - i.toNat) (fun J hJ => ?_)
    (fun J (i, ()) ml hI ih => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJ (0#64, ()) m ⟨acc0, Nat.zero_le _, haccL, hm0, fun idx _ => by simp⟩
  · rcases hI with ⟨cur, hile, hcurL, hml, hprop⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hlt : i < 128#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hlt
      have hiLt128 : i.toNat < 128 := hiLt
      have hcmp : BitVec.ult i (128 : BitVec 64) = true := by simp [BitVec.ult, hiLt128]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      let i0 := 2 * i.toNat
      let i1 := 2 * i.toNat + 1
      have hi0Lt : i0 < mlkemN := by dsimp only [i0, mlkemN]; omega
      have hi1Lt : i1 < mlkemN := by dsimp only [i1, mlkemN]; omega
      have hsh1 := bv64_shl1_lt i hiLt128
      have hi1Bv : BitVec.ofNat 64 i0 + (1 : BitVec 64) = BitVec.ofNat 64 i1 := by
        have h1n : (1 : BitVec 64).toNat = 1 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1n]
        dsimp only [i0, i1]
        rw [Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * i.toNat + 1 < 2 ^ 64)]
      have hm2_0 : BitVec.ofNat 64 i0 * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i0) :=
        bv64_mul_const i0 2 hi0Lt (by decide)
      have hm2_1 : BitVec.ofNat 64 i1 * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i1) :=
        bv64_mul_const i1 2 hi1Lt (by decide)
      have hm4_0 : BitVec.ofNat 64 i0 * (4 : BitVec 64) = BitVec.ofNat 64 (4 * i0) :=
        bv64_mul_const i0 4 hi0Lt (by decide)
      have hm4_1 : BitVec.ofNat 64 i1 * (4 : BitVec 64) = BitVec.ofNat 64 (4 * i1) :=
        bv64_mul_const i1 4 hi1Lt (by decide)
      have hmi2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
        have h := bv64_mul_const i.toNat 2 (by omega) (by decide)
        simpa [BitVec.ofNat_toNat] using h
      have hcur0 : cur.getD i0 0 = acc0.getD i0 0 := by
        have h := hprop i0 hi0Lt; simp only [show ¬ (i0 < 2 * i.toNat) by omega, ↓reduceIte] at h
        exact h
      have hcur1 : cur.getD i1 0 = acc0.getD i1 0 := by
        have h := hprop i1 hi1Lt; simp only [show ¬ (i1 < 2 * i.toNat) by omega, ↓reduceIte] at h
        exact h
      have hldL0 := load_scalar_at ro i0 (by rw [hlhsL]; exact hi0Lt) (by fperm hml)
      have hldL1 := load_scalar_at ro i1 (by rw [hlhsL]; exact hi1Lt) (by fperm hml)
      have hldR0 := load_scalar_at ro i0 (by rw [hrhsL]; exact hi0Lt) (by fperm hml)
      have hldR1 := load_scalar_at ro i1 (by rw [hrhsL]; exact hi1Lt) (by fperm hml)
      have hrcL : (scalarMulcache rhs).length = 128 := by simp [scalarMulcache]
      have hcurBvL : (polyToBv32 cur).length = mlkemN := by rw [polyToBv32, List.length_map, hcurL]
      have hldRc := load_array16_at ro i.toNat (by rw [hrcL]; exact hiLt128) (by fperm hml)
      have hrcGet : (scalarMulcache rhs)[i.toNat]'(by rw [hrcL]; exact hiLt128) =
          BitVec.ofNat 16 ((rhs.getD i1 0 * modRoot i.toNat) % mlkemQ) := by
        simp [scalarMulcache, i1]
      rw [hrcGet] at hldRc
      have hldA0 := load_array32_at ro i0 (by rw [hcurBvL]; exact hi0Lt) (by fperm hml)
      have hga0 : (polyToBv32 cur)[i0]'(by rw [hcurBvL]; exact hi0Lt) =
          BitVec.ofNat 32 (acc0.getD i0 0) := by
        rw [← hcur0]; simp only [polyToBv32, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hcurL]; exact hi0Lt), Option.getD_some]
      rw [hga0] at hldA0
      let lr := lhs.getD i0 0; let li := lhs.getD i1 0
      let rr := rhs.getD i0 0; let ri := rhs.getD i1 0
      let rc := (ri * modRoot i.toNat) % mlkemQ
      have hlrB : lr < mlkemQ := hlhsB i0 hi0Lt
      have hliB : li < mlkemQ := hlhsB i1 hi1Lt
      have hrrB : rr < mlkemQ := hrhsB i0 hi0Lt
      have hriB : ri < mlkemQ := hrhsB i1 hi1Lt
      have hrcB : rc < mlkemQ := Nat.mod_lt _ (by decide)
      have ha0B : acc0.getD i0 0 < bound := haccB i0 hi0Lt
      have ha1B : acc0.getD i1 0 < bound := haccB i1 hi1Lt
      have hlr_rr : lr * rr < mlkemQ * mlkemQ := by
        have h1 : lr * rr ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega); rw [hq]; omega
      have hli_rc : li * rc < mlkemQ * mlkemQ := by
        have h1 : li * rc ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega); rw [hq]; omega
      have hlr_ri : lr * ri < mlkemQ * mlkemQ := by
        have h1 : lr * ri ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega); rw [hq]; omega
      have hli_rr : li * rr < mlkemQ * mlkemQ := by
        have h1 : li * rr ≤ 3328 * 3328 := Nat.mul_le_mul (by omega) (by omega); rw [hq]; omega
      let new0 := acc0.getD i0 0 + lr * rr + li * rc
      let new1 := acc0.getD i1 0 + lr * ri + li * rr
      have hnew0Lt : new0 < bound + 2 * mlkemQ * mlkemQ := by
        dsimp only [new0]; rw [hq] at hlr_rr hli_rc ⊢; omega
      have hnew1Lt : new1 < bound + 2 * mlkemQ * mlkemQ := by
        dsimp only [new1]; rw [hq] at hlr_ri hli_rr ⊢; omega
      have hbv0 : BitVec.ofNat 32 (acc0.getD i0 0) +
          BitVec.setWidth 32 (BitVec.ofNat 16 lr) * BitVec.setWidth 32 (BitVec.ofNat 16 rr) +
          BitVec.setWidth 32 (BitVec.ofNat 16 li) * BitVec.setWidth 32 (BitVec.ofNat 16 rc) =
          BitVec.ofNat 32 new0 := by
        rw [hq] at hboundFit hlr_rr hli_rc hnew0Lt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : acc0.getD i0 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lr < 2 ^ 16), Nat.mod_eq_of_lt (by omega : lr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rr < 2 ^ 16), Nat.mod_eq_of_lt (by omega : rr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : li < 2 ^ 16), Nat.mod_eq_of_lt (by omega : li < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rc < 2 ^ 16), Nat.mod_eq_of_lt (by omega : rc < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lr * rr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : li * rc < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : acc0.getD i0 0 + lr * rr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : new0 < 2 ^ 32)]
        exact Nat.mod_eq_of_lt (by omega)
      have hbv1 : BitVec.ofNat 32 (acc0.getD i1 0) +
          BitVec.setWidth 32 (BitVec.ofNat 16 lr) * BitVec.setWidth 32 (BitVec.ofNat 16 ri) +
          BitVec.setWidth 32 (BitVec.ofNat 16 li) * BitVec.setWidth 32 (BitVec.ofNat 16 rr) =
          BitVec.ofNat 32 new1 := by
        rw [hq] at hboundFit hlr_ri hli_rr hnew1Lt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : acc0.getD i1 0 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lr < 2 ^ 16), Nat.mod_eq_of_lt (by omega : lr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : ri < 2 ^ 16), Nat.mod_eq_of_lt (by omega : ri < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : li < 2 ^ 16), Nat.mod_eq_of_lt (by omega : li < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rr < 2 ^ 16), Nat.mod_eq_of_lt (by omega : rr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : lr * ri < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : li * rr < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : acc0.getD i1 0 + lr * ri < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : new1 < 2 ^ 32)]
        exact Nat.mod_eq_of_lt (by omega)
      let RestAcc : Mem 64 → Prop :=
        ScalarMem lhsPtr lhs ⋆ ScalarMem rhsPtr rhs ⋆ array (t :=
          i16) rcPtr (scalarMulcache rhs) ⋆ R
      obtain ⟨hs0, hm1⟩ := store_array32_at (xs := polyToBv32 cur) i0 (BitVec.ofNat 32 new0)
        (by rw [hcurBvL]; exact hi0Lt) (R := RestAcc) (by dsimp only [RestAcc]; fperm hml)
      have hset0 : (polyToBv32 cur).set i0 (BitVec.ofNat 32 new0) = polyToBv32 (cur.set i0 new0) :=
        by
        simp [polyToBv32, List.map_set]
      rw [hset0] at hm1
      have hcur1BvL : (polyToBv32 (cur.set i0 new0)).length = mlkemN := by
        rw [polyToBv32, List.length_map, List.length_set, hcurL]
      have hldA1' := load_array32_at ro i1 (by rw [hcur1BvL]; exact hi1Lt) hm1
      have hga1' : (polyToBv32 (cur.set i0 new0))[i1]'(by rw [hcur1BvL]; exact hi1Lt) =
          BitVec.ofNat 32 (acc0.getD i1 0) := by
        rw [← hcur1]; simp only [polyToBv32, List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem_set_ne (by omega : i0 ≠ i1),
          List.getElem?_eq_getElem (by rw [hcurL]; exact hi1Lt), Option.getD_some]
      rw [hga1'] at hldA1'
      have hldR0' := load_scalar_at ro i0 (by rw [hrhsL]; exact hi0Lt)
        (by dsimp only [RestAcc] at hm1; fperm hm1)
      have hldR1' := load_scalar_at ro i1 (by rw [hrhsL]; exact hi1Lt)
        (by dsimp only [RestAcc] at hm1; fperm hm1)
      obtain ⟨hs1, hm2⟩ := store_array32_at (xs := polyToBv32 (cur.set i0 new0)) i1
        (BitVec.ofNat 32 new1) (by rw [hcur1BvL]; exact hi1Lt) hm1
      have hset1 : (polyToBv32 (cur.set i0 new0)).set i1 (BitVec.ofNat 32 new1) =
          polyToBv32 ((cur.set i0 new0).set i1 new1) := by simp [polyToBv32, List.map_set]
      rw [hset1] at hm2
      -- Step all loads & both stores cleanly
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      rw [hsh1, hi1Bv]
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_0]; exact hldL0) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_1]; exact hldL1) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm4_0]; exact hldA0) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_0]; exact hldR0) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hmi2]; exact hldRc) ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm4_0]; exact hs0) ?_
      dsimp only [Arg.val]; rw [hm4_0, hbv0]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm4_1]; exact hldA1') ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_1]; exact hldR1') ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hm2_0]; exact hldR0') ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm4_1]; exact hs1) ?_
      dsimp only [Arg.val]; rw [hm4_1, hbv1]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hi1_eq]
      refine ih (i + 1#64, ()) _ hdec ⟨(cur.set i0 new0).set i1 new1, hi1Le, by simp [hcurL],
        by dsimp only [RestAcc] at hm2; fperm hm2, fun idx hidx => ?_⟩
      rw [hi1Eq]
      by_cases h1 : idx = i1
      · subst h1
        have hget1 : ((cur.set i0 new0).set i1 new1).getD i1 0 = new1 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_set_self (by rw [List.length_set, hcurL]; exact hi1Lt)]; rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : i1 < 2 * (i.toNat + 1))), hget1]
        refine ⟨hnew1Lt, ?_⟩
        have htgt : target.getD i1 0 =
          (acc0.getD i1 0 + (multiplyNTTs lhs rhs).getD i1 0) % mlkemQ := by
          simp [target, polyAdd, hi1Lt]
        rw [htgt, Nat.mod_mod, multiplyNTTs_odd lhs rhs i.toNat hiLt128]
        dsimp only [new1, lr, li, rr, ri, i0, i1]
        rw [Nat.add_assoc, Nat.add_mod (acc0.getD (2 * i.toNat + 1) 0),
          Nat.add_mod (acc0.getD (2 * i.toNat + 1) 0) ((_ + _) % mlkemQ), Nat.mod_mod]
      · by_cases h0 : idx = i0
        · subst h0
          have hget0 : ((cur.set i0 new0).set i1 new1).getD i0 0 = new0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : i1 ≠ i0),
              List.getElem?_set_self (by rw [hcurL]; exact hi0Lt)]; rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : i0 < 2 * (i.toNat + 1))), hget0]
          refine ⟨hnew0Lt, ?_⟩
          have htgt : target.getD i0 0 =
              (acc0.getD i0 0 + (multiplyNTTs lhs rhs).getD i0 0) % mlkemQ := by
            simp [target, polyAdd, hi0Lt]
          rw [htgt, Nat.mod_mod, multiplyNTTs_even lhs rhs i.toNat hiLt128]
          have hbc := congrArg Prod.fst (baseCaseMultiply_mulcache_eq lr li rr ri (modRoot i.toNat))
          dsimp only [baseCaseMultiply] at hbc
          dsimp only [new0, lr, li, rr, ri, rc, i0, i1] at hbc ⊢
          rw [Nat.add_assoc, Nat.add_mod (acc0.getD (2 * i.toNat) 0), hbc,
            Nat.add_mod (acc0.getD (2 * i.toNat) 0) ((_ + _) % mlkemQ), Nat.mod_mod]
        · have hsame : ((cur.set i0 new0).set i1 new1).getD idx 0 = cur.getD idx 0 := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h0)]
          rw [hsame]
          have hltIff : idx < 2 * (i.toNat + 1) ↔ idx < 2 * i.toNat := by omega
          have hp := hprop idx hidx
          by_cases hlt' : idx < 2 * i.toNat
          · simp only [hlt', ↓reduceIte] at hp; simp only [hltIff.mpr hlt', ↓reduceIte]; exact hp
          · simp only [hlt', ↓reduceIte] at hp
            simp only [show ¬ (idx < 2 * (i.toNat + 1)) by omega, ↓reduceIte]; exact hp
    · have hiEq : i.toNat = 128 := bv_eq_of_le_not_lt hile hlt
      have hcmp : BitVec.ult i (128 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      refine hQ cur ml ⟨hcurL, fun idx hidx => ?_⟩ ⟨hcurL, htargetL, fun idx hidx => ?_⟩ hml
      · have h := hprop idx hidx
        have hlt256 : idx < 2 * 128 := by dsimp only [mlkemN] at hidx; omega
        rw [hiEq, ite_eq_left_of_eq_true _ _ (eq_true hlt256)] at h; exact h.1
      · have h := hprop idx hidx
        have hlt256 : idx < 2 * 128 := by dsimp only [mlkemN] at hidx; omega
        rw [hiEq, ite_eq_left_of_eq_true _ _ (eq_true hlt256)] at h; exact h.2

#assert_std3 mlkem_scalar_mult_acc_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
