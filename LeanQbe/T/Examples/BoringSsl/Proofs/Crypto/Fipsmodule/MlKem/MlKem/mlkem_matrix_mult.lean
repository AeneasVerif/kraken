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
# FrameCalc V2.9 Functional Proof for `mlkem_matrix_mult`

Proves exact equivalence of `mlkem_matrix_mult` for both `transpose = 0` (`matVecMulNTT`) and
`transpose ≠ 0` (`matTransVecMulNTT`), including 1024-byte stack accumulator scrubbing, against
`mlkemMatrixMultSpec`.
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

private def matRow (mat : PolyMat) (transp : BitVec 8) (i : Nat) : PolyVec :=
  if transp = 0#8 then mat.getD i []
  else (List.range mlkemK).map fun j => (mat.getD j []).getD i polyZero

private def matRowProdPrefix (mat : PolyMat) (a : PolyVec) (transp : BitVec 8) (i k : Nat) : Poly :=
  (List.range k).foldl
    (fun acc j =>
      let mEntry := if transp = 0#8 then (mat.getD i []).getD j polyZero
                    else (mat.getD j []).getD i polyZero
      polyAdd acc (multiplyNTTs mEntry (a.getD j polyZero)))
    polyZero

private theorem matRowProdPrefix_step (mat : PolyMat) (a : PolyVec) (transp : BitVec 8) (i k :
  Nat) :
    matRowProdPrefix mat a transp i (k + 1) =
      polyAdd (matRowProdPrefix mat a transp i k)
        (multiplyNTTs
          (if transp =
            0#8 then (mat.getD i []).getD k polyZero else (mat.getD k []).getD i polyZero)
          (a.getD k polyZero)) := by
  unfold matRowProdPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem matRowProdPrefix_full (mat : PolyMat) (a : PolyVec) (transp : BitVec 8) (i : Nat)
    (hi : i < 3) :
    matRowProdPrefix mat a transp i 3 =
      (if transp = 0#8 then matVecMulNTT mat a else matTransVecMulNTT mat a).getD i polyZero := by
  unfold matRowProdPrefix matVecMulNTT matTransVecMulNTT vecInnerProdNTT
  by_cases ht : transp = 0#8
  · simp only [ht, ↓reduceIte, mlkemK, show List.range 3 = [0, 1, 2] from rfl,
      List.map_cons, List.map_nil]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl
  · simp only [ht, ↓reduceIte, mlkemK, show List.range 3 = [0, 1, 2] from rfl,
      List.map_cons, List.map_nil]
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> rfl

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

private theorem mat_split_entry (matPtr : BitVec 64) (mat : PolyMat) (r c : Nat)
    (hr : r < 3) (hc : c < 3) :
    ∃ RestM : Mem 64 → Prop, MatMem matPtr mat =
      (ScalarMem (matPtr + BitVec.ofNat 64 (1536 * r) + BitVec.ofNat 64 (512 * c))
        ((mat.getD r []).getD c polyZero) ⋆ RestM) := by
  dsimp only [MatMem, VecMem]
  have hrc : (r = 0 ∨ r = 1 ∨ r = 2) ∧ (c = 0 ∨ c = 1 ∨ c = 2) := ⟨by omega, by omega⟩
  rcases hrc with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
    exact ⟨_, funext fun m => propext ⟨fun h => by
      try simp only [Nat.mul_zero, show 1536 * 1 = 1536 from rfl, show 1536 * 2 = 3072 from rfl,
        show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl, BitVec.add_zero] at h ⊢
      fperm h,
      fun h => by
      try simp only [Nat.mul_zero, show 1536 * 1 = 1536 from rfl, show 1536 * 2 = 3072 from rfl,
        show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl, BitVec.add_zero] at h ⊢
      fperm h⟩⟩

private theorem wpRoInd_zero_acc1024 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q' : Post rs} {X' : XPost} {k : Expr Val Cont rs}
    {accPtr : BitVec 64} {R : Mem 64 → Prop} {m_all : Mem 64}
    (hm_reg0 : (region accPtr 1024 ⋆ R) m_all)
    (hk : ∀ m0, (region accPtr 1024 ⋆ R) m0 → wpRoInd ro Γ Ψ Q' X' k m0) :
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
  let InvZ : Tup Val [i64] → Mem 64 → Prop := fun (zi, ()) ml =>
    zi.toNat ≤ 1024 ∧ (region accPtr 1024 ⋆ R) ml
  refine wpRoInd_loop_inv InvZ (fun (zi, ()) _ => 1024 - zi.toNat) (fun Jz hJz => ?_)
    (fun Jz (zi, ()) ml hIz ihz => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]; exact hJz (0#64, ()) m_all ⟨Nat.zero_le _, hm_reg0⟩
  · rcases hIz with ⟨hzle, hml⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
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
      have hmRec : (region accPtr 1024 ⋆ R) (storeMem ml i8 (accPtr + zi) 0#8) := by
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

private theorem wpRoInd_zero_acc_poly {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q' : Post rs} {X' : XPost} {k : Expr Val Cont rs}
    {accPtr : BitVec 64} {OutStatic : Mem 64 → Prop} {mi : Mem 64}
    (hmi : (region accPtr 1024 ⋆ OutStatic) mi)
    (hk : ∀ mk, (array (t := i32) accPtr (polyToBv32 polyZero) ⋆ OutStatic) mk →
      wpRoInd ro Γ Ψ Q' X' k mk) :
    wpRoInd ro Γ Ψ Q' X'
      (.group (sig := [[i64]])
        (fun Js => .cons (fun p =>
          .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool (by decide),
                  args := (.var p.1, .imm (256 : BitVec 64), ()) } fun c =>
          .jnz (.var c.1)
            (.let_ { sig := [i64, i64], code := .mul i64,
                     args := (.var p.1, .imm (4 : BitVec 64), ()) } fun off =>
              .let_ { sig := [i64, i64], code := .add i64,
                      args := (.var accPtr, .var off.1, ()) } fun a =>
                .store (t := i32) (.imm 0#32) (.var a.1)
                  (.let_ { sig := [i32], code := .sext 32 64,
                           args := (.imm (1 : BitVec 32), ()) } fun one =>
                    .let_ { sig := [i64, i64], code := .add i64,
                            args := (.var p.1, .var one.1, ()) } fun n =>
                      .jump Js.1 (.var n.1, ())))
            k) .nil)
        (fun Js => .jump Js.1 (.imm (0 : BitVec 64), ()))) mi := by
  obtain ⟨accInitWs, hmi_a32'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array32 256 accPtr (by decide) _ h) hmi)
  obtain ⟨haccInitL, hmi_a32⟩ := sep_pure_l.mp hmi_a32'
  let accInit : Poly := accInitWs.map BitVec.toNat
  have haccInitL' : accInit.length = mlkemN := by simp [accInit, haccInitL, mlkemN]
  have haccInitEq : polyToBv32 accInit = accInitWs := by
    dsimp only [polyToBv32, accInit]; rw [List.map_map]
    have hid : (BitVec.ofNat 32 ∘ BitVec.toNat) = id := funext fun v => by simp
    rw [hid, List.map_id]
  rw [← haccInitEq] at hmi_a32
  let InvK : Tup Val [i64] → Mem 64 → Prop := fun (k, ()) mk =>
    k.toNat ≤ 256 ∧
    (array (t := i32) accPtr (polyToBv32 (zeroPrefix accInit k.toNat)) ⋆ OutStatic) mk
  refine wpRoInd_loop_inv InvK (fun (k, ()) _ => 256 - k.toNat) (fun Jk hJk => ?_)
    (fun Jk (k, ()) mk hIk ihk => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJk (0#64, ()) mi ⟨Nat.zero_le _, by
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl, zeroPrefix_zero accInit haccInitL']
      exact hmi_a32⟩
  · rcases hIk with ⟨hkle, hmk⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
      exact hp) ?_
    by_cases hklt : k < 256#64
    · obtain ⟨hkLt, hk1Eq, hk1Le, hdecK⟩ := bv_step_lt hklt
      have hkLt256 : k.toNat < 256 := hkLt
      have hck : BitVec.ult k (256 : BitVec 64) = true := by simp [BitVec.ult, hkLt256]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hck] at hf; cases hf)
      have hm4 : k * (4 : BitVec 64) = BitVec.ofNat 64 (4 * k.toNat) := by
        have h4n : (4 : BitVec 64).toNat = 4 := rfl
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, h4n, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : k.toNat * 4 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 4 * k.toNat < 2 ^ 64), Nat.mul_comm]
      have hcurBvL : (polyToBv32 (zeroPrefix accInit k.toNat)).length = 256 := by
        simp [polyToBv32, zeroPrefix, mlkemN]
      obtain ⟨hst, hmk'⟩ := store_array32_at (xs := polyToBv32 (zeroPrefix accInit k.toNat))
        k.toNat 0#32 (by rw [hcurBvL]; exact hkLt256) hmk
      have hsetEq : (polyToBv32 (zeroPrefix accInit k.toNat)).set k.toNat 0#32 =
          polyToBv32 (zeroPrefix accInit (k.toNat + 1)) := by
        rw [← zeroPrefix_step accInit k.toNat hkLt256]; simp [polyToBv32, List.map_set]
      rw [hsetEq] at hmk'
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
      exact ihk (k + 1#64, ()) _ hdecK ⟨hk1Le, by rw [hk1Eq]; exact hmk'⟩
    · have hkEq : k.toNat = 256 := bv_eq_of_le_not_lt hkle hklt
      have hck : BitVec.ult k (256 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hck] at ht; cases ht)
        (fun _ => ?_)
      rw [hkEq, show (256 : Nat) = mlkemN from rfl, zeroPrefix_full] at hmk
      exact hk mk hmk

/-- WP soundness proof for `mlkem_matrix_mult` against `mlkemMatrixMultSpec`. -/
public theorem mlkem_matrix_mult_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMult : Γ.Has "mlkem_scalar_mult_acc" mlkemScalarMultAccSpec)
    (hFrom : Γ.Has "mlkem_scalar_from_acc" mlkemScalarFromAccSpec)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X, mlkemMatrixMultSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_matrix_mult_body xs m Q X := by
  rintro ⟨outPtr, matPtr, aPtr, acPtr, transp, ⟨⟩⟩ m Q X ⟨mat, a, R, hmatCan, haCan, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_matrix_mult_body
  dsimp only
  let resVec := if transp = 0#8 then matVecMulNTT mat a else matTransVecMulNTT mat a
  refine FC.Head.head_wpRoInd_stackalloc_direct (by simp [StackAllocOk]) fun accPtr bs _ hbsL
    hbsDisj m_all hm_all done hDone => ?_
  have hm_reg0 : (region accPtr 1024 ⋆ Eq m) m_all := by
    have h1 : (bytes accPtr bs ⋆ Eq m) m_all := by fperm hm_all
    have h2 := sep_mono (fun _ h => bytes_to_region h) h1
    rwa [hbsL] at h2
  -- Discharge stack zero-init loop (1024 B)
  refine wpRoInd_zero_acc1024 hm_reg0 fun m0 hm0_reg => ?_
  let StaticFrame : Mem 64 → Prop :=
    MatMem matPtr mat ⋆ VecMem aPtr a ⋆ MulcacheMem acPtr (vecMulcache a) ⋆ R
  let outSlot (r done : Nat) : Mem 64 → Prop :=
    if r < done then ScalarMem (outPtr + BitVec.ofNat 64 (512 * r)) (resVec.getD r polyZero)
    else region (outPtr + BitVec.ofNat 64 (512 * r)) bsslMlKemScalarBytes
  have hm0_split : (region accPtr 1024 ⋆ outSlot 0 0 ⋆ outSlot 1 0 ⋆ outSlot 2 0 ⋆
    StaticFrame) m0 := by
    rw [region_vec_split outPtr] at hm0
    rw [sep_iff] at hm0_reg
    obtain ⟨mc, mm, rfl, hdj, hrc, rfl⟩ := hm0_reg
    have h1 : (region accPtr 1024 ⋆
        ((region outPtr bsslMlKemScalarBytes ⋆ region (outPtr + 512#64) bsslMlKemScalarBytes ⋆
          region (outPtr + 1024#64) bsslMlKemScalarBytes) ⋆ StaticFrame)) (mc.union m) :=
      sep_iff.mpr ⟨mc, m, rfl, hdj, hrc, by dsimp only [StaticFrame]; fperm hm0⟩
    dsimp only [outSlot]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.mul_zero, BitVec.add_zero]
    fperm h1
  -- Outer loop i = 0..3
  let InvI : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) mi =>
    i.toNat ≤ 3 ∧
    (region accPtr 1024 ⋆ outSlot 0 i.toNat ⋆ outSlot 1 i.toNat ⋆ outSlot 2 i.toNat ⋆
      StaticFrame) mi
  refine wpRoInd_loop_inv InvI (fun (i, ()) _ => 3 - i.toNat) (fun Ji hJi => ?_)
    (fun Ji (i, ()) mi hIi ihi => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJi (0#64, ()) m0 ⟨Nat.zero_le _, hm0_split⟩
  · rcases hIi with ⟨hile, hmi⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hilt : i < 3#64
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdecI⟩ := bv_step_lt hilt
      have hiLt3 : i.toNat < 3 := hiLt
      have hci : BitVec.ult i (3 : BitVec 64) = true := by simp [BitVec.ult, hiLt3]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
      -- Inner loop 1: k = 0..256 zeroing acc[k]
      let OutStatic : Mem 64 → Prop :=
        outSlot 0 i.toNat ⋆ outSlot 1 i.toNat ⋆ outSlot 2 i.toNat ⋆ StaticFrame
      refine wpRoInd_zero_acc_poly
        (by dsimp only [OutStatic]; fperm hmi : (region accPtr 1024 ⋆ OutStatic) mi)
        fun mk hmk => ?_
      -- Inner loop 2: j = 0..3 accumulating mij * a[j]
      let InvJ : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) mj =>
        j.toNat ≤ 3 ∧ ∃ acc : Poly,
          polyBound (1 + j.toNat * (2 * mlkemQ * mlkemQ)) acc ∧
          polyModEq acc (matRowProdPrefix mat a transp i.toNat j.toNat) ∧
          (array (t := i32) accPtr (polyToBv32 acc) ⋆ OutStatic) mj
      refine wpRoInd_loop_inv InvJ (fun (j, ()) _ => 3 - j.toNat) (fun Jj hJj => ?_)
        (fun Jj (j, ()) mj hIj ihj => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJj (0#64, ()) mk ⟨Nat.zero_le _, polyZero,
          ⟨by simp [polyZero], fun idx hidx => by
            rw [polyZero, List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hidx]⟩,
          polyModEq_refl polyZero (by simp [polyZero]), hmk⟩
      · rcases hIj with ⟨hjle, acc, haccB, haccMod, hmj⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_
        by_cases hjlt : j < 3#64
        · obtain ⟨hjLt, hj1Eq, hj1Le, hdecJ⟩ := bv_step_lt hjlt
          have hjLt3 : j.toNat < 3 := hjLt
          have hcj : BitVec.ult j (3 : BitVec 64) = true := by simp [BitVec.ult, hjLt3]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hcj] at hf; cases hf)
          -- Join group for ternary `mij = (transpose != 0u) ? &m->v[j][i] : &m->v[i][j]`
          let rowIdx := if transp = 0#8 then i.toNat else j.toNat
          let colIdx := if transp = 0#8 then j.toNat else i.toNat
          have hrowLt : rowIdx < 3 := by dsimp only [rowIdx]; split <;> omega
          have hcolLt : colIdx < 3 := by dsimp only [colIdx]; split <;> omega
          let mijPtr := matPtr + BitVec.ofNat 64 (1536 * rowIdx) + BitVec.ofNat 64 (512 * colIdx)
          let InvT : Tup Val [i64] → Mem 64 → Prop := fun (p, ()) mt => mt = mj ∧ p = mijPtr
          refine wpRoInd_group1 (ts := [i64]) InvT (fun Jt hJt => ?_)
            (fun _ xs mt hIt => ?_)
          · repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2,
                liftCmp, CmpOp.evalBits, i8, i32, i64]
              exact hp) ?_)
            have hmul1536 : ∀ (x : BitVec 64), x.toNat < 3 →
                x * (1536 : BitVec 64) = BitVec.ofNat 64 (1536 * x.toNat) := fun x hx => by
              have h15 : (1536 : BitVec 64).toNat = 1536 := rfl
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, h15, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : x.toNat * 1536 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 1536 * x.toNat < 2 ^ 64), Nat.mul_comm]
            have hmul512 : ∀ (x : BitVec 64), x.toNat < 3 →
                x * (512 : BitVec 64) = BitVec.ofNat 64 (512 * x.toNat) := fun x hx => by
              have h5 : (512 : BitVec 64).toNat = 512 := rfl
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : x.toNat * 512 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 512 * x.toNat < 2 ^ 64), Nat.mul_comm]
            refine mlkem_wp_jnz (fun ht => ?_) (fun hf => ?_)
            · dsimp only [Arg.val] at ht
              have hne0 : transp ≠ 0#8 := fun h0 => by subst h0; cases ht
              repeat (refine mlkem_wp_let_of (fun P hp => by
                dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
                exact hp) ?_)
              dsimp only [wpRoInd, vals, Arg.val]
              refine hJt (_, ()) mj ⟨rfl, ?_⟩
              rw [hmul1536 j hjLt3, hmul512 i hiLt3]
              simp [mijPtr, rowIdx, colIdx, hne0]
            · dsimp only [Arg.val] at hf
              have heq0 : transp = 0#8 := by
                have h1 : BitVec.setWidth 32 transp = 0#32 :=
                  Classical.byContradiction (of_decide_eq_false hf)
                apply BitVec.eq_of_toNat_eq
                have h2 := congrArg BitVec.toNat h1
                rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := transp.isLt; omega)] at h2
                exact h2
              repeat (refine mlkem_wp_let_of (fun P hp => by
                dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
                exact hp) ?_)
              dsimp only [wpRoInd, vals, Arg.val]
              refine hJt (_, ()) mj ⟨rfl, ?_⟩
              rw [hmul1536 i hiLt3, hmul512 j hjLt3]
              simp [mijPtr, rowIdx, colIdx, heq0]
          · rcases xs with ⟨pMij, ⟨⟩⟩; rcases hIt with ⟨rfl, rfl⟩
            -- Split MatMem at (rowIdx, colIdx), VecMem a at j, MulcacheMem ac at j
            obtain ⟨RestM, hMatEq⟩ := mat_split_entry matPtr mat rowIdx colIdx hrowLt hcolLt
            have hrcElems : (vecMulcache a).getD 0 [] = scalarMulcache (a.getD 0 polyZero) ∧
                (vecMulcache a).getD 1 [] = scalarMulcache (a.getD 1 polyZero) ∧
                (vecMulcache a).getD 2 [] = scalarMulcache (a.getD 2 polyZero) := by
              simp [vecMulcache, mlkemK, show List.range 3 = [0, 1, 2] from rfl]
            have hVecAcEq : ∃ (RestA RestC : Mem 64 → Prop),
                VecMem aPtr a =
                  (ScalarMem (aPtr + BitVec.ofNat 64 (512 * j.toNat)) (a.getD j.toNat polyZero) ⋆
                    RestA) ∧
                MulcacheMem acPtr (vecMulcache a) =
                  (array (t := i16) (acPtr + BitVec.ofNat 64 (256 * j.toNat))
                    (scalarMulcache (a.getD j.toNat polyZero)) ⋆ RestC) := by
              have hcases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 := by omega
              rcases hcases with h | h | h <;> (
                dsimp only [VecMem, MulcacheMem]
                refine ⟨_, _,
                  funext fun mx => propext ⟨fun hx => by
                    simp only [h] at hx ⊢
                    try simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl,
                      show 512 * 2 = 1024 from rfl, BitVec.add_zero] at hx ⊢
                    fperm hx,
                    fun hx => by
                    simp only [h] at hx ⊢
                    try simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl,
                      show 512 * 2 = 1024 from rfl, BitVec.add_zero] at hx ⊢
                    fperm hx⟩,
                  funext fun mx => propext ⟨fun hx => by
                    simp only [h, hrcElems.1, hrcElems.2.1, hrcElems.2.2] at hx ⊢
                    try simp only [Nat.mul_zero, show 256 * 1 = 256 from rfl,
                      show 256 * 2 = 512 from rfl, BitVec.add_zero] at hx ⊢
                    fperm hx,
                    fun hx => by
                    simp only [h, hrcElems.1, hrcElems.2.1, hrcElems.2.2] at hx ⊢
                    try simp only [Nat.mul_zero, show 256 * 1 = 256 from rfl,
                      show 256 * 2 = 512 from rfl, BitVec.add_zero] at hx ⊢
                    fperm hx⟩⟩)
            obtain ⟨RestA, RestC, hVecEq, hAcEq⟩ := hVecAcEq
            have h512j : j * (512 : BitVec 64) = BitVec.ofNat 64 (512 * j.toNat) := by
              have h5 : (512 : BitVec 64).toNat = 512 := rfl
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : j.toNat * 512 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : 512 * j.toNat < 2 ^ 64), Nat.mul_comm]
            have hac0 : acPtr + j * (256 : BitVec 64) +
                BitVec.signExtend 64 (0 : BitVec 32) * (2 : BitVec 64) =
                acPtr + BitVec.ofNat 64 (256 * j.toNat) := by
              have h0 : BitVec.signExtend 64 (0 : BitVec 32) * (2 : BitVec 64) = 0#64 := by decide
              have h2 : (256 : BitVec 64).toNat = 256 := rfl
              have h256j : j * (256 : BitVec 64) = BitVec.ofNat 64 (256 * j.toNat) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_mul, h2, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : j.toNat * 256 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : 256 * j.toNat < 2 ^ 64), Nat.mul_comm]
              rw [h0, BitVec.add_zero, h256j]
            let RestStep : Mem 64 → Prop :=
              RestM ⋆ RestA ⋆ RestC ⋆ outSlot 0 i.toNat ⋆ outSlot 1 i.toNat ⋆ outSlot 2 i.toNat ⋆ R
            have hmStep : (array (t := i32) accPtr (polyToBv32 acc) ⋆
                ScalarMem mijPtr ((mat.getD rowIdx []).getD colIdx polyZero) ⋆
                ScalarMem (aPtr + BitVec.ofNat 64 (512 * j.toNat)) (a.getD j.toNat polyZero) ⋆
                array (t := i16) (acPtr + BitVec.ofNat 64 (256 * j.toNat))
                  (scalarMulcache (a.getD j.toNat polyZero)) ⋆ RestStep) mt := by
              dsimp only [OutStatic, StaticFrame] at hmj
              rw [hMatEq, hVecEq, hAcEq] at hmj
              dsimp only [RestStep, mijPtr]; fperm hmj
            repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
              exact hp) ?_)
            have hbfit : 1 + j.toNat * (2 * mlkemQ * mlkemQ) + 2 * mlkemQ * mlkemQ < 2 ^ 32 := by
              have hq : mlkemQ = 3329 := rfl; rw [hq]; omega
            have hmatEntryCan : polyCanonical ((mat.getD rowIdx []).getD colIdx polyZero) :=
              (hmatCan.2 rowIdx hrowLt).2 colIdx hcolLt
            refine wpRoInd_call_m hMult ⟨acc, (mat.getD rowIdx []).getD colIdx polyZero,
              a.getD j.toNat polyZero, 1 + j.toNat * (2 * mlkemQ * mlkemQ), RestStep,
              haccB, hbfit, hmatEntryCan, haCan.2 j.toNat hjLt3,
              by dsimp only [Arg.val]; rw [acc0_ptr4, h512j, hac0]; exact hmStep,
              fun acc' mj' haccB' haccMod' hmj' => ?_⟩
            dsimp only [Arg.val] at hmj'; rw [acc0_ptr4, h512j, hac0] at hmj'
            have hmjBack : (array (t := i32) accPtr (polyToBv32 acc') ⋆ OutStatic) mj' := by
              dsimp only [OutStatic, StaticFrame]
              rw [hMatEq, hVecEq, hAcEq]
              dsimp only [RestStep, mijPtr] at hmj'; fperm hmj'
            repeat (refine mlkem_wp_let_of (fun P hp => by
              dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
              exact hp) ?_)
            dsimp only [wpRoInd, vals, Arg.val]
            have hj1_eq : j + BitVec.signExtend 64 (1 : BitVec 32) = j + 1#64 := by
              rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
            rw [hj1_eq]
            have hboundEq : 1 + j.toNat * (2 * mlkemQ * mlkemQ) + 2 * mlkemQ * mlkemQ =
                1 + (j.toNat + 1) * (2 * mlkemQ * mlkemQ) := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            rw [hboundEq] at haccB'
            have hmEntryEq : (mat.getD rowIdx []).getD colIdx polyZero =
                (if transp = 0#8 then (mat.getD i.toNat []).getD j.toNat polyZero
                 else (mat.getD j.toNat []).getD i.toNat polyZero) := by
              dsimp only [rowIdx, colIdx]; split <;> rfl
            rw [hmEntryEq, polyAdd_modEq_left haccMod, ← matRowProdPrefix_step] at haccMod'
            exact ihj (j + 1#64, ()) mj' hdecJ ⟨hj1Le, acc', by rw [hj1Eq]; exact haccB',
              by rw [hj1Eq]; exact haccMod', hmjBack⟩
        · have hjEq : j.toNat = 3 := bv_eq_of_le_not_lt hjle hjlt
          have hcj : BitVec.ult j (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcj] at ht; cases ht)
            (fun _ => ?_)
          rw [hjEq] at haccB haccMod
          -- Step: mlkem_scalar_from_acc(&out->v[i], &acc[0])
          have h512i : i * (512 : BitVec 64) = BitVec.ofNat 64 (512 * i.toNat) := by
            have h5 : (512 : BitVec 64).toNat = 512 := rfl
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, h5, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : i.toNat * 512 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 512 * i.toNat < 2 ^ 64), Nat.mul_comm]
          have hOutSplit : ∃ (OtherOut : Mem 64 → Prop),
              (region (outPtr + BitVec.ofNat 64 (512 * i.toNat)) bsslMlKemScalarBytes ⋆
                array (t := i32) accPtr (polyToBv32 acc) ⋆ OtherOut) mj ∧
              (∀ m', (ScalarMem (outPtr +
                BitVec.ofNat 64 (512 * i.toNat)) (resVec.getD i.toNat polyZero) ⋆
                array (t := i32) accPtr (polyToBv32 acc) ⋆ OtherOut) m' →
                (region accPtr 1024 ⋆ outSlot 0 (i.toNat + 1) ⋆ outSlot 1 (i.toNat + 1) ⋆
                  outSlot 2 (i.toNat + 1) ⋆ StaticFrame) m') := by
            have haccBvL : (polyToBv32 acc).length = 256 := by
              rw [polyToBv32, List.length_map, haccB.1]; rfl
            have hcases : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
            rcases hcases with h | h | h
            · refine ⟨outSlot 1 0 ⋆ outSlot 2 0 ⋆ StaticFrame, ?_, fun m' hm' => ?_⟩
              · dsimp only [OutStatic, outSlot] at hmj
                simp only [h, Nat.mul_zero, BitVec.add_zero, Nat.lt_irrefl, ↓reduceIte] at hmj ⊢
                fperm hmj
              · have hregA : (region accPtr 1024 ⋆
                    (ScalarMem (outPtr + BitVec.ofNat 64 (512 * i.toNat))
                      (resVec.getD i.toNat polyZero) ⋆
                      (outSlot 1 0 ⋆ outSlot 2 0 ⋆ StaticFrame))) m' :=
                  sep_mono (fun _ (hx : array (t := i32) accPtr (polyToBv32 acc) _) => by
                    have hr := array32_to_region (by rw [haccBvL]; decide) hx
                    rwa [haccBvL] at hr) (by fperm hm')
                dsimp only [outSlot] at hregA ⊢
                simp only [h, Nat.mul_zero, BitVec.add_zero, show 0 < 0 + 1 from by decide,
                  show ¬ (1 < 0 + 1) from by decide, show ¬ (2 < 0 + 1) from by decide,
                  Nat.not_lt_zero, ↓reduceIte] at hregA ⊢
                fperm hregA
            · refine ⟨outSlot 0 1 ⋆ outSlot 2 1 ⋆ StaticFrame, ?_, fun m' hm' => ?_⟩
              · dsimp only [OutStatic, outSlot] at hmj
                simp only [h, show ¬ (1 < 1) from by decide, ↓reduceIte] at hmj ⊢; fperm hmj
              · have hregA : (region accPtr 1024 ⋆
                    (ScalarMem (outPtr + BitVec.ofNat 64 (512 * i.toNat))
                      (resVec.getD i.toNat polyZero) ⋆
                      (outSlot 0 1 ⋆ outSlot 2 1 ⋆ StaticFrame))) m' :=
                  sep_mono (fun _ (hx : array (t := i32) accPtr (polyToBv32 acc) _) => by
                    have hr := array32_to_region (by rw [haccBvL]; decide) hx
                    rwa [haccBvL] at hr) (by fperm hm')
                dsimp only [outSlot] at hregA ⊢
                simp only [h, show 0 < 1 from by decide, show 0 < 1 + 1 from by decide,
                  show 1 < 1 + 1 from by decide, show ¬ (2 < 1) from by decide,
                  show ¬ (2 < 1 + 1) from by decide, ↓reduceIte] at hregA ⊢
                fperm hregA
            · refine ⟨outSlot 0 2 ⋆ outSlot 1 2 ⋆ StaticFrame, ?_, fun m' hm' => ?_⟩
              · dsimp only [OutStatic, outSlot] at hmj
                simp only [h, show ¬ (2 < 2) from by decide, ↓reduceIte] at hmj ⊢; fperm hmj
              · have hregA : (region accPtr 1024 ⋆
                    (ScalarMem (outPtr + BitVec.ofNat 64 (512 * i.toNat))
                      (resVec.getD i.toNat polyZero) ⋆
                      (outSlot 0 2 ⋆ outSlot 1 2 ⋆ StaticFrame))) m' :=
                  sep_mono (fun _ (hx : array (t := i32) accPtr (polyToBv32 acc) _) => by
                    have hr := array32_to_region (by rw [haccBvL]; decide) hx
                    rwa [haccBvL] at hr) (by fperm hm')
                dsimp only [outSlot] at hregA ⊢
                simp only [h, show 0 < 2 from by decide, show 1 < 2 from by decide,
                  show 0 < 2 + 1 from by decide, show 1 < 2 + 1 from by decide,
                  show 2 < 2 + 1 from by decide, ↓reduceIte] at hregA ⊢
                fperm hregA
          obtain ⟨OtherOut, hmFout, hUnOut⟩ := hOutSplit
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hFrom ⟨acc, OtherOut, polyBound_mono (by decide) haccB,
            by dsimp only [Arg.val]; rw [h512i, acc0_ptr4]; exact hmFout, fun m1 hm1 => ?_⟩
          dsimp only [Arg.val] at hm1; rw [h512i, acc0_ptr4] at hm1
          have hmapEq : acc.map (· % mlkemQ) = resVec.getD i.toNat polyZero := by
            have htar := matRowProdPrefix_full mat a transp i.toNat hiLt3
            rw [htar] at haccMod
            apply List.ext_getElem
            · rw [List.length_map, haccMod.1, haccMod.2.1]
            · intro idx h1 _
              rw [List.length_map, haccMod.1] at h1
              rw [List.getElem_map]
              have hgetA : acc.getD idx 0 = acc[idx]'(by rw [haccMod.1]; exact h1) := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by rw [haccMod.1]; exact h1)]
              have hgetT : (resVec.getD i.toNat polyZero).getD idx 0 =
                  (resVec.getD i.toNat polyZero)[idx]'(by rw [haccMod.2.1]; exact h1) := by
                dsimp only [resVec]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
                  (by rw [haccMod.2.1]; exact h1)]; rfl
              have hmod := haccMod.2.2 idx h1
              have hltQ : (resVec.getD i.toNat polyZero).getD idx 0 < mlkemQ := by
                rw [← htar]; unfold matRowProdPrefix
                rw [show List.range 3 = [0, 1, 2] from rfl]; dsimp only [List.foldl]
                exact (polyAdd_canonical _ _).2 idx h1
              rw [← hgetA, hmod, Nat.mod_eq_of_lt hltQ, hgetT]
          rw [hmapEq] at hm1
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          exact ihi (i + 1#64, ()) m1 hdecI ⟨hi1Le, by rw [hi1Eq]; exact hUnOut m1 hm1⟩
    · have hiEq : i.toNat = 3 := bv_eq_of_le_not_lt hile hilt
      have hci : BitVec.ult i (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      rw [hiEq] at hmi
      have hmiVec : (region accPtr 1024 ⋆ (VecMem outPtr resVec ⋆ StaticFrame)) mi := by
        dsimp only [outSlot, VecMem] at hmi ⊢
        simp only [Nat.mul_zero, show 512 * 1 = 512 from rfl, show 512 * 2 = 1024 from rfl,
          BitVec.add_zero, show 0 < 3 from by decide, show 1 < 3 from by decide,
          show 2 < 3 from by decide, ↓reduceIte] at hmi
        fperm hmi
      -- Step: bssl_memzero_u8(&acc[0], 1024) + reclaim
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
        exact hp) ?_)
      refine wpRoInd_call_m hZero ⟨VecMem outPtr resVec ⋆ StaticFrame,
        by dsimp only [Arg.val]; rw [acc0_ptr4]; exact hmiVec, fun m2 hm2 => ?_⟩
      dsimp only [Arg.val] at hm2; rw [acc0_ptr4] at hm2
      have hm2_rec : (region accPtr 1024 ⋆ (VecMem outPtr resVec ⋆ StaticFrame)) m2 :=
        sep_mono (fun _
            (h : Eq ((List.replicate (1024 : BitVec 64).toNat (0 : UInt8)).At accPtr) _) =>
          show region accPtr 1024 _ from ⟨List.replicate 1024 0, List.length_replicate, h.symm⟩) hm2
      rw [sep_iff] at hm2_rec
      obtain ⟨m_acc, m_out, rfl, hdj, hregA, houtM⟩ := hm2_rec
      have hrec_sw : (region accPtr 1024 ⋆ Eq m_out) (m_acc.union m_out) :=
        sep_iff.mpr ⟨m_acc, m_out, rfl, hdj, hregA, rfl⟩
      dsimp only [wpRoInd, vals, Arg.val]
      exact hDone () (m_acc.union m_out) ⟨m_out, by fperm hrec_sw,
        hQ m_out (by dsimp only [StaticFrame] at houtM; fperm houtM)⟩

#assert_std3 mlkem_matrix_mult_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
