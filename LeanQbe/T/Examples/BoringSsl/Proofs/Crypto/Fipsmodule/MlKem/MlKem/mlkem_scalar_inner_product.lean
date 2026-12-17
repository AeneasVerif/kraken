/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem.StackHelpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `mlkem_scalar_inner_product`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.MlKem768
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.MlKem.MlKem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Keccak.Keccak
open scoped LeanQbe.T.FC

private theorem acc0_ptr4 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (4 : BitVec 64) = p := by
  have h : BitVec.signExtend 64 (0 : BitVec 32) * (4 : BitVec 64) = 0#64 := by decide
  rw [h, BitVec.add_zero]

private theorem polyAdd_modEq_left {a1 a2 b : Poly} (h : polyModEq a1 a2) :
    polyAdd a1 b = polyAdd a2 b := by
  unfold polyAdd; apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    rw [Nat.add_mod, h.2.2 i hi, ← Nat.add_mod]

private def innerProdPrefix (lhs rhs : PolyVec) (k : Nat) : Poly :=
  (List.range k).foldl
    (fun acc i => polyAdd acc (multiplyNTTs (lhs.getD i polyZero) (rhs.getD i polyZero)))
    polyZero

private theorem innerProdPrefix_len (lhs rhs : PolyVec) :
    ∀ k, (innerProdPrefix lhs rhs k).length = mlkemN
  | 0 => by simp [innerProdPrefix, polyZero]
  | k + 1 => by
    unfold innerProdPrefix
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [polyAdd]

private theorem innerProdPrefix_step (lhs rhs : PolyVec) (k : Nat) :
    innerProdPrefix lhs rhs (k + 1) =
      polyAdd (innerProdPrefix lhs rhs k)
        (multiplyNTTs (lhs.getD k polyZero) (rhs.getD k polyZero)) := by
  unfold innerProdPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def zeroPrefix (init : Poly) (k : Nat) : Poly :=
  (List.range mlkemN).map fun i => if i < k then 0 else init.getD i 0

private theorem zeroPrefix_zero (init : Poly) (hl : init.length = mlkemN) :
    zeroPrefix init 0 = init := by
  unfold zeroPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem zeroPrefix_full (init : Poly) : zeroPrefix init mlkemN = polyZero := by
  unfold zeroPrefix polyZero; apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.length_map, List.length_range] at h1
    simp [h1]

private theorem zeroPrefix_step (init : Poly) (k : Nat) (hk : k < mlkemN) :
    (zeroPrefix init k).set k 0 = zeroPrefix init (k + 1) := by
  unfold zeroPrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < mlkemN := by simp at h1; exact h1
    by_cases heq : i = k
    · subst heq; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm heq)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

/-- WP soundness proof for `mlkem_scalar_inner_product` against
`mlkemScalarInnerProductSpec`. -/
public theorem mlkem_scalar_inner_product_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMult : Γ.Has "mlkem_scalar_mult_acc" mlkemScalarMultAccSpec)
    (hFrom : Γ.Has "mlkem_scalar_from_acc" mlkemScalarFromAccSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, mlkemScalarInnerProductSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_scalar_inner_product_body xs m Q X := by
  rintro ⟨outPtr, lhsPtr, rhsPtr, rcPtr, ⟨⟩⟩ m Q X ⟨lhs, rhs, R, hlhsCan, hrhsCan, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_scalar_inner_product_body
  dsimp only
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun accPtr bs _ hbsL
    hbsDisj m_all hm_all done hDone => ?_
  have hm_reg0 : (region accPtr 1024 ⋆ Eq m) m_all := by
    have h1 : (bytes accPtr bs ⋆ Eq m) m_all := by fperm hm_all
    have h2 := sep_mono (fun _ h => bytes_to_region h) h1
    rwa [hbsL] at h2
  -- Step 1: Stack zero-init loop (1024 B) using a dummy ro=∅-free version via wpRoInd_loop_inv
  have hzeroLoop : ∀ {Q' : Post []} {X' : XPost} (k : Expr Val Cont []),
      (∀ m0, (region accPtr 1024 ⋆ Eq m) m0 → wpRoInd ro Γ Ψ Q' X' k m0) →
      wpRoInd ro Γ Ψ Q' X'
        (.group (sig := [[i64]])
          (fun Js => .cons (fun p =>
            .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                    args := (.var p.1, .imm (BitVec.ofNat 64 1024), ()) } fun c =>
            .jnz (.var c.1)
              (.let_ { sig := [i64, i64], code := .add i64,
                       args := (.var accPtr, .var p.1, ()) } fun a =>
                .store (t := i8) (.imm 0#8) (.var a.1)
                  (.let_ { sig := [i64, i64], code := .add i64,
                           args := (.var p.1, .imm 1#64, ()) } fun n =>
                    .jump Js.1 (.var n.1, ())))
              k) .nil)
          (fun Js => .jump Js.1 (.imm 0#64, ()))) m_all := by
    intro Q' X' k hk
    let InvZ : Tup Val [i64] → Mem 64 → Prop := fun (zi, ()) ml =>
      zi.toNat ≤ 1024 ∧ (region accPtr 1024 ⋆ Eq m) ml
    refine wpRoInd_loop_inv InvZ (fun (zi, ()) _ => 1024 - zi.toNat) (fun Jz hJz => ?_)
      (fun Jz (zi, ()) ml hIz ihz => ?_)
    · dsimp only [wpRoInd, vals, Arg.val]; exact hJz (0#64, ()) m_all ⟨Nat.zero_le _, hm_reg0⟩
    · rcases hIz with ⟨hzle, hml⟩
      dsimp only [Blocks.get]
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        exact hp) ?_
      by_cases hlt : zi < 1024#64
      · have hziLt : zi.toNat < 1024 := hlt
        have hcmp : BitVec.ult zi 1024#64 = true := by simp [BitVec.ult, hziLt]
        refine mlkem_wp_jnz (fun _ => ?_)
          (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
        have hsp1 : region accPtr 1024 =
            (region accPtr zi.toNat ⋆ region (accPtr + zi) (1024 - zi.toNat)) := by
          calc region accPtr 1024 = region accPtr (zi.toNat + (1024 - zi.toNat)) :=
                congrArg (region accPtr) (by omega)
            _ = _ := by rw [region_split (by omega), show BitVec.ofNat 64 zi.toNat = zi by simp]
        have hsp2 : region (accPtr + zi) (1024 - zi.toNat) =
            (region (accPtr + zi) 1 ⋆ region (accPtr + zi + 1#64) (1024 - zi.toNat - 1)) := by
          calc region (accPtr + zi) (1024 - zi.toNat)
              = region (accPtr + zi) (1 + (1024 - zi.toNat - 1)) :=
                congrArg (region (accPtr + zi)) (by omega)
            _ = _ := by rw [region_split (by omega)]
        rw [hsp1, hsp2] at hml
        obtain ⟨b0, hmC⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
          region_to_cell_bits (a := accPtr + zi) (b := 1) h) (by fperm hml))
        obtain ⟨hst, hm'⟩ := store_cell (t := i8) 0#8 (by decide) hmC
        have hmRec : (region accPtr 1024 ⋆ Eq m) (storeMem ml i8 (accPtr + zi) 0#8) := by
          have h1 := sep_mono (fun _ h => cell_to_region (b := 1) h) hm'
          rw [hsp1, hsp2]; fperm h1
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
        refine mlkem_wp_store hst ?_
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, i64]; exact hp) ?_
        dsimp only [wpRoInd, vals, Arg.val]
        have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
          have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_add, h1n, Nat.mod_eq_of_lt (by omega)]
        exact ihz (zi + 1#64, ()) _ (by dsimp only; rw [hzi1]; omega) ⟨by rw [hzi1]; omega, hmRec⟩
      · have hziEq : zi.toNat = 1024 := bv_eq_of_le_not_lt hzle hlt
        have hcmp : BitVec.ult zi 1024#64 = false := by simp [BitVec.ult]; omega
        refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
          (fun _ => hk ml hml)
  refine hzeroLoop _ fun m0 hm0_reg => ?_
  let Frame0 : Mem 64 → Prop :=
    region outPtr bsslMlKemScalarBytes ⋆ VecMem lhsPtr lhs ⋆ VecMem rhsPtr rhs ⋆
    MulcacheMem rcPtr (vecMulcache rhs) ⋆ R
  have hm0_sep : (region accPtr 1024 ⋆ Frame0) m0 := by
    rw [sep_iff] at hm0_reg ⊢
    obtain ⟨mc, mm, rfl, hdj, hrc, rfl⟩ := hm0_reg
    exact ⟨mc, m, rfl, hdj, hrc, hm0⟩
  obtain ⟨accInitWs, hm_a32'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array32 256 accPtr (by decide) _ h) hm0_sep)
  obtain ⟨haccInitL, hm_a32⟩ := sep_pure_l.mp hm_a32'
  let accInit : Poly := accInitWs.map BitVec.toNat
  have haccInitL' : accInit.length = mlkemN := by simp [accInit, haccInitL, mlkemN]
  have haccInitEq : polyToBv32 accInit = accInitWs := by
    dsimp only [polyToBv32, accInit]; rw [List.map_map]
    have hid : (BitVec.ofNat 32 ∘ BitVec.toNat) = id := funext fun v => by simp
    rw [hid, List.map_id]
  rw [← haccInitEq] at hm_a32
  -- Loop 1: zero acc[k] = 0u
  let InvK : Tup Val [i64] → Mem 64 → Prop := fun (k, ()) ml =>
    k.toNat ≤ 256 ∧ (array (t := i32) accPtr (polyToBv32 (zeroPrefix accInit k.toNat)) ⋆ Frame0) ml
  refine wpRoInd_loop_inv InvK (fun (k, ()) _ => 256 - k.toNat) (fun Jk hJk => ?_)
    (fun Jk (k, ()) ml hIk ihk => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJk (0#64, ()) m0 ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, zeroPrefix_zero accInit haccInitL']
      exact hm_a32⟩
  · rcases hIk with ⟨hkle, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hlt : k < 256#64
    · obtain ⟨hkLt, hk1Eq, hk1Le, hdec⟩ := bv_step_lt hlt
      have hkLt256 : k.toNat < 256 := hkLt
      have hcmp : BitVec.ult k (256 : BitVec 64) = true := by simp [BitVec.ult, hkLt256]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcmp] at hf; cases hf)
      have hm4 : k * (4 : BitVec 64) = BitVec.ofNat 64 (4 * k.toNat) := by
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h4n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.toNat * 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 4 * k.toNat < 2 ^ 64), Nat.mul_comm]
      have hcurBvL : (polyToBv32 (zeroPrefix accInit k.toNat)).length = 256 := by
        simp [polyToBv32, zeroPrefix, mlkemN]
      obtain ⟨hst, hml'⟩ := store_array32_at (xs := polyToBv32 (zeroPrefix accInit k.toNat))
        k.toNat 0#32 (by rw [hcurBvL]; exact hkLt256) hml
      have hsetEq : (polyToBv32 (zeroPrefix accInit k.toNat)).set k.toNat 0#32 =
          polyToBv32 (zeroPrefix accInit (k.toNat + 1)) := by
        rw [← zeroPrefix_step accInit k.toNat hkLt256]; simp [polyToBv32, List.map_set]
      rw [hsetEq] at hml'
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hm4]; exact hst) ?_
      dsimp only [Arg.val]; rw [hm4]
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      dsimp only [wpRoInd, vals, Arg.val]
      have hk1_eq : k + BitVec.signExtend 64 (1 : BitVec 32) = k + 1#64 := by
        rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
      rw [hk1_eq]
      exact ihk (k + 1#64, ()) _ hdec ⟨hk1Le, by rw [hk1Eq]; exact hml'⟩
    · have hkEq : k.toNat = 256 := bv_eq_of_le_not_lt hkle hlt
      have hcmp : BitVec.ult k (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcmp] at ht; cases ht)
        (fun _ => ?_)
      rw [hkEq, show (256 : Nat) = mlkemN from rfl, zeroPrefix_full] at hml
      -- Loop 2: for i = 0..3: mlkem_scalar_mult_acc(&acc[0], &lhs->v[i], &rhs->v[i], &rc->c[i][0])
      let InvI : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) mi =>
        i.toNat ≤ 3 ∧ ∃ acc : Poly,
          polyBound (1 + i.toNat * (2 * mlkemQ * mlkemQ)) acc ∧
          polyModEq acc (innerProdPrefix lhs rhs i.toNat) ∧
          (array (t := i32) accPtr (polyToBv32 acc) ⋆ Frame0) mi
      refine wpRoInd_loop_inv InvI (fun (i, ()) _ => 3 - i.toNat) (fun Ji hJi => ?_)
        (fun Ji (i, ()) mi hIi ihi => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJi (0#64, ()) ml ⟨Nat.zero_le _, polyZero,
          ⟨by simp [polyZero], fun idx hidx => by
            rw [polyZero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hidx]⟩,
          polyModEq_refl polyZero (by simp [polyZero]), hml⟩
      · rcases hIi with ⟨hile, acc, haccB, haccMod, hmi⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases hilt : i < 3#64
        · obtain ⟨hiLt, hi1Eq, hi1Le, hdec⟩ := bv_step_lt hilt
          have hiLt3 : i.toNat < 3 := hiLt
          have hci : BitVec.ult i (3 : BitVec 64) = true := by simp [BitVec.ult, hiLt3]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
          have h512 : i * (512 : BitVec 64) = BitVec.ofNat 64 (512 * i.toNat) := by
            have h5 : (512 : BitVec 64).toNat = 512 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i.toNat * 512 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 512 * i.toNat < 2 ^ 64), Nat.mul_comm]
          have h256 : i * (256 : BitVec 64) = BitVec.ofNat 64 (256 * i.toNat) := by
            have h2 : (256 : BitVec 64).toNat = 256 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h2, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i.toNat * 256 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 256 * i.toNat < 2 ^ 64), Nat.mul_comm]
          have hrc0 : rcPtr + i * (256 : BitVec 64) +
              BitVec.signExtend 64 (0 : BitVec 32) * (2 : BitVec 64) =
              rcPtr + BitVec.ofNat 64 (256 * i.toNat) := by
            have h0 : BitVec.signExtend 64 (0 : BitVec 32) * (2 : BitVec 64) = 0#64 := by decide
            rw [h0, BitVec.add_zero, h256]
          -- Focus i-th components of lhs, rhs, rc
          have hfocus : ∃ (RestI : Mem 64 → Prop),
              (array (t := i32) accPtr (polyToBv32 acc) ⋆
                ScalarMem (lhsPtr + BitVec.ofNat 64 (512 * i.toNat)) (lhs.getD i.toNat polyZero) ⋆
                ScalarMem (rhsPtr + BitVec.ofNat 64 (512 * i.toNat)) (rhs.getD i.toNat polyZero) ⋆
                array (t := i16) (rcPtr + BitVec.ofNat 64 (256 * i.toNat))
                  (scalarMulcache (rhs.getD i.toNat polyZero)) ⋆ RestI) mi ∧
              (∀ acc' m',
                (array (t := i32) accPtr (polyToBv32 acc') ⋆
                  ScalarMem (lhsPtr + BitVec.ofNat 64 (512 * i.toNat)) (lhs.getD i.toNat polyZero) ⋆
                  ScalarMem (rhsPtr + BitVec.ofNat 64 (512 * i.toNat)) (rhs.getD i.toNat polyZero) ⋆
                  array (t := i16) (rcPtr + BitVec.ofNat 64 (256 * i.toNat))
                    (scalarMulcache (rhs.getD i.toNat polyZero)) ⋆ RestI) m' →
                (array (t := i32) accPtr (polyToBv32 acc') ⋆ Frame0) m') := by
            have hrcElems : (vecMulcache rhs).getD 0 [] = scalarMulcache (rhs.getD 0 polyZero) ∧
                (vecMulcache rhs).getD 1 [] = scalarMulcache (rhs.getD 1 polyZero) ∧
                (vecMulcache rhs).getD 2 [] = scalarMulcache (rhs.getD 2 polyZero) := by
              simp [vecMulcache, mlkemK, show List.range 3 = [0, 1, 2] from rfl]
            have hcases : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
            rcases hcases with h | h | h
            · refine ⟨region outPtr bsslMlKemScalarBytes ⋆
                  ScalarMem (lhsPtr + 512#64) (lhs.getD 1 polyZero) ⋆
                  ScalarMem (lhsPtr + 1024#64) (lhs.getD 2 polyZero) ⋆
                  ScalarMem (rhsPtr + 512#64) (rhs.getD 1 polyZero) ⋆
                  ScalarMem (rhsPtr + 1024#64) (rhs.getD 2 polyZero) ⋆
                  array (t := i16) (rcPtr + 256#64) ((vecMulcache rhs).getD 1 []) ⋆
                  array (t := i16) (rcPtr + 512#64) ((vecMulcache rhs).getD 2 []) ⋆ R, ?_, ?_⟩
              · dsimp only [Frame0, VecMem, MulcacheMem] at hmi
                simp only [h, Nat.mul_zero, BitVec.add_zero, hrcElems.1] at hmi ⊢; fperm hmi
              · intro acc' m' hm'
                dsimp only [Frame0, VecMem, MulcacheMem]
                simp only [h, Nat.mul_zero, BitVec.add_zero, hrcElems.1] at hm' ⊢; fperm hm'
            · refine ⟨region outPtr bsslMlKemScalarBytes ⋆
                  ScalarMem lhsPtr (lhs.getD 0 polyZero) ⋆
                  ScalarMem (lhsPtr + 1024#64) (lhs.getD 2 polyZero) ⋆
                  ScalarMem rhsPtr (rhs.getD 0 polyZero) ⋆
                  ScalarMem (rhsPtr + 1024#64) (rhs.getD 2 polyZero) ⋆
                  array (t := i16) rcPtr ((vecMulcache rhs).getD 0 []) ⋆
                  array (t := i16) (rcPtr + 512#64) ((vecMulcache rhs).getD 2 []) ⋆ R, ?_, ?_⟩
              · dsimp only [Frame0, VecMem, MulcacheMem] at hmi
                simp only [h, hrcElems.2.1] at hmi ⊢; fperm hmi
              · intro acc' m' hm'
                dsimp only [Frame0, VecMem, MulcacheMem]
                simp only [h, hrcElems.2.1] at hm' ⊢; fperm hm'
            · refine ⟨region outPtr bsslMlKemScalarBytes ⋆
                  ScalarMem lhsPtr (lhs.getD 0 polyZero) ⋆
                  ScalarMem (lhsPtr + 512#64) (lhs.getD 1 polyZero) ⋆
                  ScalarMem rhsPtr (rhs.getD 0 polyZero) ⋆
                  ScalarMem (rhsPtr + 512#64) (rhs.getD 1 polyZero) ⋆
                  array (t := i16) rcPtr ((vecMulcache rhs).getD 0 []) ⋆
                  array (t := i16) (rcPtr + 256#64) ((vecMulcache rhs).getD 1 []) ⋆ R, ?_, ?_⟩
              · dsimp only [Frame0, VecMem, MulcacheMem] at hmi
                simp only [h, hrcElems.2.2] at hmi ⊢; fperm hmi
              · intro acc' m' hm'
                dsimp only [Frame0, VecMem, MulcacheMem]
                simp only [h, hrcElems.2.2] at hm' ⊢; fperm hm'
          obtain ⟨RestI, hmF, hUnfocus⟩ := hfocus
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          have hbfit : 1 + i.toNat * (2 * mlkemQ * mlkemQ) + 2 * mlkemQ * mlkemQ < 2 ^ 32 := by
            have hq : mlkemQ = 3329 := rfl; rw [hq]; omega
          refine wpRoInd_call_m hMult ⟨acc, lhs.getD i.toNat polyZero, rhs.getD i.toNat polyZero,
            1 + i.toNat * (2 * mlkemQ * mlkemQ), RestI, haccB, hbfit,
            hlhsCan.2 i.toNat hiLt3, hrhsCan.2 i.toNat hiLt3,
            by dsimp only [Arg.val]; rw [acc0_ptr4, h512, hrc0]; exact hmF,
            fun acc' mi' haccB' haccMod' hmi' => ?_⟩
          dsimp only [Arg.val] at hmi'; rw [acc0_ptr4, h512, hrc0] at hmi'
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          have hboundEq : 1 + i.toNat * (2 * mlkemQ * mlkemQ) + 2 * mlkemQ * mlkemQ =
              1 + (i.toNat + 1) * (2 * mlkemQ * mlkemQ) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [hboundEq] at haccB'
          rw [polyAdd_modEq_left haccMod, ← innerProdPrefix_step] at haccMod'
          exact ihi (i + 1#64, ()) mi' hdec ⟨hi1Le, acc', by rw [hi1Eq]; exact haccB',
            by rw [hi1Eq]; exact haccMod', hUnfocus acc' mi' hmi'⟩
        · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile hilt
          have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
            (fun _ => ?_)
          rw [hiEq] at haccB haccMod
          -- Step 3: mlkem_scalar_from_acc(out, &acc[0])
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hFrom ⟨acc,
            VecMem lhsPtr lhs ⋆ VecMem rhsPtr rhs ⋆ MulcacheMem rcPtr (vecMulcache rhs) ⋆ R,
            polyBound_mono (by decide) haccB,
            by dsimp only [Arg.val]; rw [acc0_ptr4]; dsimp only [Frame0] at hmi; fperm hmi,
            fun m1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1; rw [acc0_ptr4] at hm1
          have hmapEq : acc.map (· % mlkemQ) = vecInnerProdNTT lhs rhs := by
            have htar : innerProdPrefix lhs rhs 3 = vecInnerProdNTT lhs rhs := rfl
            rw [htar] at haccMod
            apply List.ext_getElem
            · rw [List.length_map, haccMod.1, haccMod.2.1]
            · intro idx h1 _
              rw [List.length_map, haccMod.1] at h1
              rw [List.getElem_map]
              have hgetA : acc.getD idx 0 = acc[idx]'(by rw [haccMod.1]; exact h1) := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by rw [haccMod.1]; exact h1)]
              have hgetT : (vecInnerProdNTT lhs rhs).getD idx 0 =
                  (vecInnerProdNTT lhs rhs)[idx]'(by rw [haccMod.2.1]; exact h1) := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by rw [haccMod.2.1]; exact h1)]
              have hmod := haccMod.2.2 idx h1
              have hltQ : (vecInnerProdNTT lhs rhs).getD idx 0 < mlkemQ := by
                unfold vecInnerProdNTT
                rw [show mlkemK = 3 from rfl, show List.range 3 = [0, 1, 2] from rfl]
                dsimp only [List.foldl]; exact (polyAdd_canonical _ _).2 idx h1
              rw [← hgetA, hmod, Nat.mod_eq_of_lt hltQ, hgetT]
          rw [hmapEq] at hm1
          -- Step 4: bssl_memzero_u8(&acc[0], 1024) + reclaim
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          have haccBvL : (polyToBv32 acc).length = 256 := by
            rw [polyToBv32, List.length_map, haccB.1]; rfl
          let PostOut : Mem 64 → Prop :=
            ScalarMem outPtr (vecInnerProdNTT lhs rhs) ⋆ VecMem lhsPtr lhs ⋆ VecMem rhsPtr rhs ⋆
            MulcacheMem rcPtr (vecMulcache rhs) ⋆ R
          have hm1_reg : (region accPtr 1024 ⋆ PostOut) m1 :=
            sep_mono (fun _ (h : array (t := i32) accPtr (polyToBv32 acc) _) => by
              have hr := array32_to_region (by rw [haccBvL]; decide) h; rwa [haccBvL] at hr)
              (by dsimp only [PostOut]; fperm hm1)
          refine wpRoInd_call_m hZero ⟨PostOut,
            by dsimp only [Arg.val]; rw [acc0_ptr4]; exact hm1_reg, fun m2 hm2 => ?_⟩
          dsimp only [Arg.val] at hm2; rw [acc0_ptr4] at hm2
          have hm2_rec : (region accPtr 1024 ⋆ PostOut) m2 :=
            sep_mono (fun _
                (h : Eq ((List.replicate (1024 : BitVec 64).toNat (0 : UInt8)).At accPtr) _) =>
              show region accPtr 1024 _ from ⟨List.replicate 1024 0, List.length_replicate,
                h.symm⟩) hm2
          rw [sep_iff] at hm2_rec
          obtain ⟨m_acc, m_out, rfl, hdj, hregA, houtM⟩ := hm2_rec
          have hrec_sw : (region accPtr 1024 ⋆ Eq m_out) (m_acc.union m_out) :=
            sep_iff.mpr ⟨m_acc, m_out, rfl, hdj, hregA, rfl⟩
          dsimp only [wpRoInd, vals, Arg.val]
          exact hDone () (m_acc.union m_out) ⟨m_out, by fperm hrec_sw, hQ m_out houtM⟩

#assert_std3 mlkem_scalar_inner_product_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
