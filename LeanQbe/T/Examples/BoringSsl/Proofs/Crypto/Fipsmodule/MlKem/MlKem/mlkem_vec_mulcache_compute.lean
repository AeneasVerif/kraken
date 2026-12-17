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
# FrameCalc V2.9 Functional Proof for `mlkem_vec_mulcache_compute`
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

private theorem region768_split_mulcache (p : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p bsslMlKemMulcacheBytes ⋆ R) m) :
    ∃ (c0 c1 c2 : List (BitVec 16)), c0.length = 128 ∧ c1.length = 128 ∧ c2.length = 128 ∧
      (array (t := i16) p c0 ⋆ array (t := i16) (p + 256#64) c1 ⋆
        array (t := i16) (p + 512#64) c2 ⋆ R) m := by
  have hsp : region p bsslMlKemMulcacheBytes =
      (region p 256 ⋆ region (p + 256#64) 256 ⋆ region (p + 512#64) 256) := by
    dsimp only [bsslMlKemMulcacheBytes]
    rw [show (768 : Nat) = 256 + (256 + 256) from rfl,
      region_split (by decide), region_split (by decide)]
    simp only [BitVec.add_assoc, show (256#64 : BitVec 64) + 256#64 = 512#64 from rfl, sep_assoc]
  rw [hsp] at hm
  obtain ⟨c0, hm1'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array16 128 p (by decide) _ h) (by fperm hm))
  obtain ⟨hl0, hm1⟩ := sep_pure_l.mp hm1'
  obtain ⟨c1, hm2'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array16 128 (p + 256#64) (by decide) _ h) (by fperm hm1))
  obtain ⟨hl1, hm2⟩ := sep_pure_l.mp hm2'
  obtain ⟨c2, hm3'⟩ := sep_ex_l.mp (sep_mono (fun _ h =>
    region_to_array16 128 (p + 512#64) (by decide) _ h) (by fperm hm2))
  obtain ⟨hl2, hm3⟩ := sep_pure_l.mp hm3'
  exact ⟨c0, c1, c2, hl0, hl1, hl2, by fperm hm3⟩

private def mcRowPrefix (init : List (BitVec 16)) (f : Poly) (k : Nat) : List (BitVec 16) :=
  (List.range 128).map fun i =>
    if i < k then BitVec.ofNat 16 ((f.getD (2 * i + 1) 0 * modRoot i) % mlkemQ)
    else init.getD i 0#16

private theorem mcRowPrefix_zero (init : List (BitVec 16)) (f : Poly) (hl : init.length = 128) :
    mcRowPrefix init f 0 = init := by
  unfold mcRowPrefix; apply List.ext_getElem
  · simp [hl]
  · intro i _ h2
    simp only [List.getElem_map, List.getElem_range, Nat.not_lt_zero, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private theorem mcRowPrefix_full (init : List (BitVec 16)) (f : Poly) :
    mcRowPrefix init f 128 = scalarMulcache f := by
  unfold mcRowPrefix scalarMulcache; apply List.ext_getElem
  · simp
  · intro i h1 _; simp only [List.length_map, List.length_range] at h1; simp [h1]

private theorem mcRowPrefix_step (init : List (BitVec 16)) (f : Poly) (k : Nat) (hk : k < 128) :
    (mcRowPrefix init f k).set k
      (BitVec.ofNat 16 ((f.getD (2 * k + 1) 0 * modRoot k) % mlkemQ)) =
      mcRowPrefix init f (k + 1) := by
  unfold mcRowPrefix; apply List.ext_getElem
  · simp
  · intro i h1 _
    have hi : i < 128 := by simp at h1; exact h1
    by_cases heq : i = k
    · subst heq; rw [List.getElem_set_self]; simp [show i < i + 1 by omega]
    · rw [List.getElem_set_ne (Ne.symm heq)]; simp only [List.getElem_map, List.getElem_range]
      by_cases hlt : i < k
      · simp [hlt, show i < k + 1 by omega]
      · simp [hlt, show ¬ (i < k + 1) by omega]

/-- WP soundness proof for `mlkem_vec_mulcache_compute` against `mlkemVecMulcacheComputeSpec`. -/
public theorem mlkem_vec_mulcache_compute_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRed : Γ.Has "mlkem_reduce" mlkemReduceSpec) :
    ∀ xs m Q X, mlkemVecMulcacheComputeSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_vec_mulcache_compute_body xs m Q X := by
  rintro ⟨outPtr, bPtr, ⟨⟩⟩ m Q X ⟨b, R, ⟨hbL, hbB⟩, hro, hd0, hm0, hQ⟩
  obtain ⟨c0, c1, c2, hl0, hl1, hl2, hm0'⟩ := region768_split_mulcache outPtr
    (R := VecMem bPtr b ⋆ R) (by fperm hm0)
  unfold Func.wpRoInd mlkem_vec_mulcache_compute_body
  dsimp only
  let rowAt (r : Nat) : List (BitVec 16) :=
    match r with | 0 => c0 | 1 => c1 | _ => c2
  let rowMc (r : Nat) (done : Nat) : List (BitVec 16) :=
    if r < done then scalarMulcache (b.getD r polyZero) else rowAt r
  let InvR : Tup Val [i64] → Mem 64 → Prop := fun (r, ()) mr =>
    r.toNat ≤ 3 ∧ mr.inter ro.mem = ∅ ∧
    (array (t := i16) outPtr (rowMc 0 r.toNat) ⋆
      array (t := i16) (outPtr + 256#64) (rowMc 1 r.toNat) ⋆
      array (t := i16) (outPtr + 512#64) (rowMc 2 r.toNat) ⋆ VecMem bPtr b ⋆ R) mr
  refine wpRoInd_loop_inv InvR (fun (r, ()) _ => 3 - r.toNat) (fun Jr hJr => ?_)
    (fun Jr (r, ()) mr hIr ihR => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJr (0#64, ()) m ⟨Nat.zero_le _, hd0, by
      dsimp only [rowMc, rowAt]; fperm hm0'⟩
  · rcases hIr with ⟨hrle, hdr, hmr⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let ?_
    dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
    by_cases hrlt : r < 3#64
    · obtain ⟨hrLt, hr1Eq, hr1Le, hdecR⟩ := bv_step_lt hrlt
      have hrLt3 : r.toNat < 3 := hrLt
      have hcr : BitVec.ult r (3 : BitVec 64) = true := by simp [BitVec.ult, hrLt3]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hcr] at hf; cases hf)
      have hbCan := hbB r.toNat hrLt3
      let br := b.getD r.toNat polyZero
      let outRowPtr := outPtr + BitVec.ofNat 64 (256 * r.toNat)
      let bRowPtr := bPtr + BitVec.ofNat 64 (512 * r.toNat)
      have hRowOff : r * (256 : BitVec 64) = BitVec.ofNat 64 (256 * r.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_comm, Nat.mod_eq_of_lt (by omega : r.toNat * 256 < 2 ^ 64)]
      have hBOff : r * (512 : BitVec 64) = BitVec.ofNat 64 (512 * r.toNat) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mul_comm, Nat.mod_eq_of_lt (by omega : r.toNat * 512 < 2 ^ 64)]
      -- Focus the r-th output row and r-th input scalar into RestR
      have hfocus : ∃ (RestR : Mem 64 → Prop),
          (array (t := i16) outRowPtr (rowAt r.toNat) ⋆ ScalarMem bRowPtr br ⋆ RestR) mr ∧
          (∀ m', (array (t :=
            i16) outRowPtr (scalarMulcache br) ⋆ ScalarMem bRowPtr br ⋆ RestR) m' →
            (array (t := i16) outPtr (rowMc 0 (r.toNat + 1)) ⋆
              array (t := i16) (outPtr + 256#64) (rowMc 1 (r.toNat + 1)) ⋆
              array (t := i16) (outPtr + 512#64) (rowMc 2 (r.toNat + 1)) ⋆ VecMem bPtr b ⋆ R) m') :=
                by
        have hcases : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 := by omega
        rcases hcases with h | h | h
        · refine ⟨array (t := i16) (outPtr + 256#64) (rowMc 1 0) ⋆
              array (t := i16) (outPtr + 512#64) (rowMc 2 0) ⋆
              ScalarMem (bPtr + 512#64) (b.getD 1 polyZero) ⋆
              ScalarMem (bPtr + 1024#64) (b.getD 2 polyZero) ⋆ R, ?_, ?_⟩
          · dsimp only [outRowPtr, bRowPtr, br, rowMc, VecMem] at hmr ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero] at hmr ⊢
            fperm hmr
          · intro m' hm'
            dsimp only [outRowPtr, bRowPtr, br, rowMc, VecMem] at hm' ⊢
            simp only [h, Nat.mul_zero, BitVec.add_zero] at hm' ⊢
            fperm hm'
        · refine ⟨array (t := i16) outPtr (rowMc 0 1) ⋆
              array (t := i16) (outPtr + 512#64) (rowMc 2 1) ⋆
              ScalarMem bPtr (b.getD 0 polyZero) ⋆
              ScalarMem (bPtr + 1024#64) (b.getD 2 polyZero) ⋆ R, ?_, ?_⟩
          · dsimp only [outRowPtr, bRowPtr, br, rowMc, VecMem] at hmr ⊢
            simp only [h] at hmr ⊢; fperm hmr
          · intro m' hm'
            dsimp only [outRowPtr, bRowPtr, br, rowMc, VecMem] at hm' ⊢
            simp only [h] at hm' ⊢; fperm hm'
        · refine ⟨array (t := i16) outPtr (rowMc 0 2) ⋆
              array (t := i16) (outPtr + 256#64) (rowMc 1 2) ⋆
              ScalarMem bPtr (b.getD 0 polyZero) ⋆
              ScalarMem (bPtr + 512#64) (b.getD 1 polyZero) ⋆ R, ?_, ?_⟩
          · dsimp only [outRowPtr, bRowPtr, br, rowMc, VecMem] at hmr ⊢
            simp only [h] at hmr ⊢; fperm hmr
          · intro m' hm'
            dsimp only [outRowPtr, bRowPtr, br, rowMc, VecMem] at hm' ⊢
            simp only [h] at hm' ⊢; fperm hm'
      obtain ⟨RestR, hmFocus, hUnfocus⟩ := hfocus
      have hinitL : (rowAt r.toNat).length = 128 := by
        dsimp only [rowAt]; have : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 := by omega
        rcases this with h | h | h <;> simp [h, hl0, hl1, hl2]
      -- Inner loop over i = 0..128
      let InvI : Tup Val [i64] → Mem 64 → Prop := fun (i, ()) mi =>
        i.toNat ≤ 128 ∧ mi.inter ro.mem = ∅ ∧
        (array (t := i16) outRowPtr (mcRowPrefix (rowAt r.toNat) br i.toNat) ⋆
          ScalarMem bRowPtr br ⋆ RestR) mi
      refine wpRoInd_loop_inv InvI (fun (i, ()) _ => 128 - i.toNat) (fun Ji hJi => ?_)
        (fun Ji (i, ()) mi hIi ihI => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        exact hJi (0#64, ()) mr ⟨Nat.zero_le _, hdr, by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl, mcRowPrefix_zero _ _ hinitL]
          exact hmFocus⟩
      · rcases hIi with ⟨hile, hdi, hmi⟩
        dsimp only [Blocks.get]
        refine mlkem_wp_let ?_
        dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]
        by_cases hilt : i < 128#64
        · obtain ⟨hiLt, hi1Eq, hi1Le, hdecI⟩ := bv_step_lt hilt
          have hiLt128 : i.toNat < 128 := hiLt
          have hci : BitVec.ult i (128 : BitVec 64) = true := by simp [BitVec.ult, hiLt128]
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
          obtain ⟨pMod, hModA, hModLd⟩ := mlkem_ro_load_mod_root ro hro hdi i.toNat hiLt128
          have hsh1 : i <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) =
              BitVec.ofNat 64 (2 * i.toNat) := by
            have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
            rw [h1]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
              Nat.mod_eq_of_lt (by omega : i.toNat * 2 ^ 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64)]; omega
          have hidx2 : (BitVec.ofNat 64 (2 * i.toNat) + (1 : BitVec 64)) * (2 : BitVec 64) =
              BitVec.ofNat 64 (2 * (2 * i.toNat + 1)) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * i.toNat + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * (2 * i.toNat + 1) < 2 ^ 64), Nat.mul_comm]
          have hmi2 : i * (2 : BitVec 64) = BitVec.ofNat 64 (2 * i.toNat) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64), Nat.mul_comm]
          have hmiShl1 : i <<< ((1 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (2 * i.toNat) := by
            have h1 : (1 : BitVec 64).toNat % 64 = 1 := by decide
            rw [h1]; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
              Nat.mod_eq_of_lt (by omega : i.toNat * 2 ^ 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : 2 * i.toNat < 2 ^ 64)]; omega
          have hn : mlkemN = 256 := rfl
          have hldB := load_scalar_at ro (2 * i.toNat + 1) (by rw [hbCan.1]; omega) (by fperm hmi)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by
            dsimp only [Arg.val]; rw [hBOff, hsh1, hidx2]; exact hldB) ?_
          refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i16, i32]; exact hp) ?_
          refine mlkem_wp_roAddr hModA ?_
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hmiShl1]; exact hModLd) ?_
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hRed ?_
          dsimp only [mlkemReduceSpec, vals, Arg.val]
          have hbrB : br.getD (2 * i.toNat + 1) 0 < mlkemQ := hbCan.2 _ (by omega)
          have hmrB : modRoot i.toNat < mlkemQ := modRoot_lt _ hiLt128
          have hq : mlkemQ = 3329 := rfl
          have hprodToNat : (BitVec.setWidth 32 (BitVec.ofNat 16 (br.getD (2 * i.toNat + 1) 0)) *
              BitVec.setWidth 32 (BitVec.ofNat 16 (modRoot i.toNat))).toNat =
              br.getD (2 * i.toNat + 1) 0 * modRoot i.toNat := by
            rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
              BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : br.getD (2 * i.toNat + 1) 0 < 2 ^ 16),
              Nat.mod_eq_of_lt (by omega : br.getD (2 * i.toNat + 1) 0 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : modRoot i.toNat < 2 ^ 16),
              Nat.mod_eq_of_lt (by omega : modRoot i.toNat < 2 ^ 32),
              Nat.mod_eq_of_lt (by
                have h1 : br.getD (2 * i.toNat + 1) 0 * modRoot i.toNat ≤ 3328 * 3328 :=
                  Nat.mul_le_mul (by omega) (by omega)
                omega : br.getD (2 * i.toNat + 1) 0 * modRoot i.toNat < 2 ^ 32)]
          rw [hprodToNat]
          have hmcL : (mcRowPrefix (rowAt r.toNat) br i.toNat).length = 128 := by
            simp [mcRowPrefix]
          obtain ⟨hst, hmi'⟩ := store_array16_at (xs := mcRowPrefix (rowAt r.toNat) br i.toNat)
            i.toNat (BitVec.ofNat 16 ((br.getD (2 * i.toNat + 1) 0 * modRoot i.toNat) % mlkemQ))
            (by rw [hmcL]; exact hiLt128)
            (R := ScalarMem bRowPtr br ⋆ RestR) (by fperm hmi)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hRowOff, hmi2]; exact hst) ?_
          dsimp only [Arg.val]; rw [hRowOff, hmi2]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq]
          rw [mcRowPrefix_step _ _ i.toNat hiLt128] at hmi'
          exact ihI (i + 1#64, ()) _ hdecI ⟨hi1Le, storeMem_inter_eq_empty_of_disjoint hdi hst,
            by rw [hi1Eq]; fperm hmi'⟩
        · have hiEq : i.toNat = 128 := bv_eq_of_le_not_lt hile hilt
          have hci : BitVec.ult i (128 : BitVec 64) = false := by simp [BitVec.ult]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
            (fun _ => ?_)
          repeat (refine mlkem_wp_let ?_; dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val,
            lift1, lift2, i32, i64])
          dsimp only [wpRoInd, vals, Arg.val]
          have hr1_eq : r + BitVec.signExtend 64 (1 : BitVec 32) = r + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hr1_eq]
          rw [hiEq, mcRowPrefix_full] at hmi
          exact ihR (r + 1#64, ()) _ hdecR ⟨hr1Le, hdi, by rw [hr1Eq]; exact hUnfocus mi hmi⟩
    · have hrEq : r.toNat = 3 := bv_eq_of_le_not_lt hrle hrlt
      have hcr : BitVec.ult r (3 : BitVec 64) = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcr] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      refine hQ mr ?_ hdr
      rw [hrEq] at hmr
      simp only [MulcacheMem, vecMulcache, mlkemK, rowMc, show List.range 3 = [0, 1, 2] from rfl,
        List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some,
        show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide, ↓reduceIte] at hmr ⊢
      fperm hmr

#assert_std3 mlkem_vec_mulcache_compute_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
