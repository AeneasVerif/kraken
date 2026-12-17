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
# FrameCalc V2.9 Functional Proof for `mlkem_inv_ntt_layer`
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

private theorem inv_ntt_sub_mod (e o r : Nat) (ho : o ≤ 128 * mlkemQ) :
    (r * (128 * mlkemQ + e - o)) % mlkemQ =
      (r * ((e + mlkemQ - o % mlkemQ) % mlkemQ)) % mlkemQ := by
  have hq : mlkemQ = 3329 := rfl
  rw [hq] at ho ⊢
  have hdiv : o = (o / 3329) * 3329 + o % 3329 := by
    have := Nat.div_add_mod o 3329; omega
  have hqLe : o / 3329 ≤ 128 := by omega
  have hmodLt : o % 3329 < 3329 := Nat.mod_lt _ (by omega)
  have h1 : (128 * 3329 + e - o) % 3329 = (e + 3329 - o % 3329) % 3329 := by
    by_cases h128 : o / 3329 = 128
    · have hoEq : o = 128 * 3329 := by omega
      have hm0 : o % 3329 = 0 := by rw [hoEq, Nat.mul_mod_left]
      rw [hm0, hoEq]
      simp only [Nat.add_sub_cancel_left, Nat.sub_zero, Nat.add_mod_right]
    · have hlt128 : o / 3329 < 128 := by omega
      have hdecomp : 128 * 3329 + e - o =
          (127 - o / 3329) * 3329 + (e + 3329 - o % 3329) := by omega
      rw [hdecomp, Nat.mul_comm (127 - o / 3329), Nat.mul_add_mod]
  rw [Nat.mul_mod r (128 * 3329 + e - o), h1, ← Nat.mod_mod (e + 3329 - o % 3329) 3329,
    ← Nat.mul_mod, Nat.mod_mod]

private def invNttIdxDone (off i j idx : Nat) : Prop :=
  let bs := 2 * off
  let blk := idx / bs
  let pos := idx % bs
  blk < i ∨ (blk = i ∧ ((pos < off ∧ bs * i + pos < j) ∨ (off ≤ pos ∧ bs * i + (pos - off) < j)))

private instance (off i j idx : Nat) : Decidable (invNttIdxDone off i j idx) := by
  unfold invNttIdxDone; infer_instance

private theorem bv64_shl1_imm_lt (x : BitVec 64) (hx : x.toNat < 512) :
    x <<< ((1 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (2 * x.toNat) := by
  have h1 : (1 : BitVec 64).toNat % 64 = 1 := by decide
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * x.toNat < 2 ^ 64)]; omega

private theorem bv64_mul2_lt (x : BitVec 64) (hx : x.toNat < 512) :
    x * (2 : BitVec 64) = BitVec.ofNat 64 (2 * x.toNat) := by
  have h2n : (2 : BitVec 64).toNat = 2 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, h2n, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x.toNat * 2 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * x.toNat < 2 ^ 64), Nat.mul_comm]

private theorem bv64_mul4_lt (x : BitVec 64) (hx : x.toNat < 512) :
    x * (4 : BitVec 64) = BitVec.ofNat 64 (4 * x.toNat) := by
  have h4n : (4 : BitVec 64).toNat = 4 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, h4n, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : x.toNat * 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * x.toNat < 2 ^ 64), Nat.mul_comm]

private theorem bv64_shl1_eq_2mul (x : BitVec 64) (hx : x.toNat < 256) :
    x <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) = BitVec.ofNat 64 (2 * x.toNat) := by
  have h1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
  rw [h1]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * x.toNat < 2 ^ 64)]; omega

private theorem div_mod_block_eq {off i k x : Nat} (hoff : 0 < off)
    (hk : k = i * (2 * off)) (hlo : k ≤ x) (hhi : x < k + 2 * off) :
    x / (2 * off) = i ∧ x % (2 * off) = x - k := by
  have hdec : x = 2 * off * i + (x - k) := by rw [Nat.mul_comm (2 * off), ← hk]; omega
  constructor
  · calc x / (2 * off) = (2 * off * i + (x - k)) / (2 * off) := by rw [← hdec]
      _ = i := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · calc x % (2 * off) = (2 * off * i + (x - k)) % (2 * off) := by rw [← hdec]
      _ = x - k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- WP soundness proof for `mlkem_inv_ntt_layer` against `mlkemInvNttLayerSpec`. -/
public theorem mlkem_inv_ntt_layer_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hPart : Γ.Has "mlkem_reduce_partial" mlkemReducePartialSpec) :
    ∀ xs m Q X, mlkemInvNttLayerSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ mlkem_inv_ntt_layer_body xs m Q X := by
  rintro ⟨cPtr, step, offset, ⟨⟩⟩ m Q X
    ⟨f, bound, R, hoffPos, hstepLe, hprod, hqLeB, hbLe64, ⟨hfL, hfB⟩, hro, hd0, hm0, hQ⟩
  unfold Func.wpRoInd mlkem_inv_ntt_layer_body
  dsimp only
  have hq : mlkemQ = 3329 := rfl
  have hn : mlkemN = 256 := rfl
  have hoffLe : offset.toNat ≤ 128 := by
    have hsp : 0 < step.toNat :=
      Classical.byContradiction fun h0 => by
        have hz : step.toNat = 0 := by omega
        rw [hz, Nat.zero_mul] at hprod; omega
    have h1 : 1 * (2 * offset.toNat) ≤ step.toNat * (2 * offset.toNat) :=
      Nat.mul_le_mul_right _ hsp
    omega
  let target := invNttLayer f step.toNat offset.toNat
  have htargetL : target.length = mlkemN := by simp [target, invNttLayer]
  let InvO : Tup Val [i64, i64] → Mem 64 → Prop := fun (k, i, ()) ml =>
    ∃ cur : Poly, i.toNat ≤ step.toNat ∧ k.toNat = i.toNat * (2 * offset.toNat) ∧
      cur.length = mlkemN ∧ (array (t := i32) cPtr (polyToBv32 cur) ⋆ R) ml ∧
      ml.inter ro.mem = ∅ ∧
      (∀ idx < mlkemN,
        if idx / (2 * offset.toNat) < i.toNat then
          cur.getD idx 0 < 2 * bound ∧ cur.getD idx 0 % mlkemQ = target.getD idx 0 % mlkemQ
        else cur.getD idx 0 = f.getD idx 0)
  refine wpRoInd_loop_inv InvO (fun (_, i, ()) _ => step.toNat - i.toNat) (fun Jo hJo => ?_)
    (fun Jo (k, i, ()) ml hIo ihO => ?_)
  · dsimp only [wpRoInd, vals, Arg.val]
    exact hJo (0#64, 0#64, ()) m ⟨f, Nat.zero_le _, by simp, hfL, hm0, hd0, fun idx _ => by simp⟩
  · rcases hIo with ⟨cur0, hile, hkEq, hcur0L, hml, hdl, hprop0⟩
    dsimp only [Blocks.get]
    refine mlkem_wp_let_of (fun P hp => by
      dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, i64]; exact hp) ?_
    by_cases hilt : i < step
    · obtain ⟨hiLt, hi1Eq, hi1Le, hdecI⟩ := bv_step_lt hilt
      have hci : BitVec.ult i step = true := by simp [BitVec.ult, hiLt]
      refine mlkem_wp_jnz (fun _ => ?_)
        (fun hf => by dsimp only [Arg.val] at hf; rw [hci] at hf; cases hf)
      have hrootIdxLt : step.toNat + i.toNat < 128 := by omega
      have hsiToNat : (step + i).toNat = step.toNat + i.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : step.toNat + i.toNat < 2 ^ 64)]
      obtain ⟨pRoot, hRootA, hRootLd⟩ :=
        mlkem_ro_load_inv_ntt_root ro hro hdl (step.toNat + i.toNat) hrootIdxLt
      have hsiShl1 : (step + i) <<< ((1 : BitVec 64).toNat % 64) =
          BitVec.ofNat 64 (2 * (step.toNat + i.toNat)) := by
        rw [bv64_shl1_imm_lt (step + i) (by omega), hsiToNat]
      refine mlkem_wp_roAddr hRootA ?_
      repeat (refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i16, i32, i64]
        exact hp) ?_)
      refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hsiShl1]; exact hRootLd) ?_
      refine mlkem_wp_let_of (fun P hp => by
        dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i16, i32]; exact hp) ?_
      let rootNat := invNttRoot (step.toNat + i.toNat)
      have hrootLt : rootNat < mlkemQ := invNttRoot_lt _ hrootIdxLt
      have hroot32 : (BitVec.setWidth 32 (BitVec.ofNat 16 rootNat)).toNat = rootNat := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : rootNat < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : rootNat < 2 ^ 32)]
      have hkOffLe : k.toNat + offset.toNat ≤ 256 := by
        have h1 : (i.toNat + 1) * (2 * offset.toNat) ≤ step.toNat * (2 * offset.toNat) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hkoToNat : (k + offset).toNat = k.toNat + offset.toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : k.toNat + offset.toNat < 2 ^ 64)]
      let InvJ : Tup Val [i64] → Mem 64 → Prop := fun (j, ()) mj =>
        ∃ cur : Poly, k.toNat ≤ j.toNat ∧ j.toNat ≤ k.toNat + offset.toNat ∧
          cur.length = mlkemN ∧ (array (t := i32) cPtr (polyToBv32 cur) ⋆ R) mj ∧
          mj.inter ro.mem = ∅ ∧
          (∀ idx < mlkemN,
            if invNttIdxDone offset.toNat i.toNat j.toNat idx then
              cur.getD idx 0 < 2 * bound ∧ cur.getD idx 0 % mlkemQ = target.getD idx 0 % mlkemQ
            else cur.getD idx 0 = f.getD idx 0)
      refine wpRoInd_loop_inv InvJ (fun (j, ()) _ => k.toNat + offset.toNat - j.toNat)
        (fun Ji hJi => ?_) (fun Ji (j, ()) mj hIj ihJ => ?_)
      · dsimp only [wpRoInd, vals, Arg.val]
        refine hJi (k, ()) ml ⟨cur0, Nat.le_refl _, by omega, hcur0L, hml, hdl, fun idx hidx => ?_⟩
        have hiff : invNttIdxDone offset.toNat i.toNat k.toNat idx ↔
            idx / (2 * offset.toNat) < i.toNat := by
          unfold invNttIdxDone; dsimp only
          have hke : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
          rw [hke]; constructor
          · rintro (h | ⟨_, h1 | h2⟩)
            · exact h
            · omega
            · omega
          · exact Or.inl
        by_cases h : idx / (2 * offset.toNat) < i.toNat
        · have h1 := hprop0 idx hidx; simp only [h, ↓reduceIte] at h1
          simp only [hiff.mpr h, ↓reduceIte]; exact h1
        · have h1 := hprop0 idx hidx; simp only [h, ↓reduceIte] at h1
          simp only [show ¬ invNttIdxDone offset.toNat i.toNat k.toNat idx from
            fun hx => h (hiff.mp hx), ↓reduceIte]; exact h1
      · rcases hIj with ⟨cur, hkjLe, hjLe, hcurL, hmj, hdj, hpropJ⟩
        dsimp only [Blocks.get]
        repeat (refine mlkem_wp_let_of (fun P hp => by
          dsimp only [Op.wp, op2, OpCode.wp, vals, Arg.val, lift2, liftCmp, CmpOp.evalBits, i64]
          exact hp) ?_)
        by_cases hjlt : j < k + offset
        · obtain ⟨hjLtBv, hj1Eq, hj1Le, hdecJ⟩ := bv_step_lt hjlt
          have hjLt : j.toNat < k.toNat + offset.toNat := by rwa [hkoToNat] at hjLtBv
          have hcj : BitVec.ult j (k + offset) = true := by simp [BitVec.ult]; exact hjLtBv
          refine mlkem_wp_jnz (fun _ => ?_)
            (fun hf => by dsimp only [Arg.val] at hf; rw [hcj] at hf; cases hf)
          have hjoLt : j.toNat + offset.toNat < mlkemN := by
            have h1 : (i.toNat + 1) * (2 * offset.toNat) ≤ 256 := by
              have := Nat.mul_le_mul_right (2 * offset.toNat) (show i.toNat +
                1 ≤ step.toNat by omega)
              omega
            rw [Nat.add_mul, Nat.one_mul] at h1
            omega
          have hjLtN : j.toNat < mlkemN := by omega
          have hjoToNat : (j + offset).toNat = j.toNat + offset.toNat := by
            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : j.toNat + offset.toNat < 2 ^ 64)]
          have hdmJ :=
            div_mod_block_eq hoffPos hkEq hkjLe (by omega : j.toNat < k.toNat + 2 * offset.toNat)
          have hdmJO := div_mod_block_eq hoffPos hkEq (by omega : k.toNat ≤ j.toNat + offset.toNat)
            (by omega : j.toNat + offset.toNat < k.toNat + 2 * offset.toNat)
          have hnotJ : ¬ invNttIdxDone offset.toNat i.toNat j.toNat j.toNat := by
            unfold invNttIdxDone; dsimp only; rw [hdmJ.1, hdmJ.2]
            have : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
            omega
          have hnotJO : ¬ invNttIdxDone offset.toNat i.toNat j.toNat (j.toNat + offset.toNat) := by
            unfold invNttIdxDone; dsimp only; rw [hdmJO.1, hdmJO.2]
            have : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
            omega
          have hcurJ : cur.getD j.toNat 0 = f.getD j.toNat 0 := by
            have h := hpropJ j.toNat hjLtN; simp only [hnotJ, ↓reduceIte] at h; exact h
          have hcurJO : cur.getD (j.toNat + offset.toNat) 0 = f.getD (j.toNat + offset.toNat) 0 :=
            by
            have h := hpropJ (j.toNat + offset.toNat) hjoLt; simp only [hnotJO, ↓reduceIte] at h
            exact h
          have hevLt : f.getD j.toNat 0 < bound := hfB j.toNat hjLtN
          have hodLt : f.getD (j.toNat + offset.toNat) 0 < bound := hfB _ hjoLt
          have hldE := load_array32_at ro j.toNat (by simp [polyToBv32, hcurL]; exact hjLtN) hmj
          have hldO := load_array32_at ro (j.toNat + offset.toNat)
            (by simp [polyToBv32, hcurL]; exact hjoLt) hmj
          have hgeE : (polyToBv32 cur)[j.toNat]'(by simp [polyToBv32, hcurL]; exact hjLtN) =
              BitVec.ofNat 32 (f.getD j.toNat 0) := by
            rw [← hcurJ]; simp only [polyToBv32, List.getElem_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hcurL]; exact hjLtN), Option.getD_some]
          have hgeO : (polyToBv32 cur)[j.toNat + offset.toNat]'(by
              simp [polyToBv32, hcurL]; exact hjoLt) =
              BitVec.ofNat 32 (f.getD (j.toNat + offset.toNat) 0) := by
            rw [← hcurJO]; simp only [polyToBv32, List.getElem_map, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by rw [hcurL]; exact hjoLt), Option.getD_some]
          rw [hgeE] at hldE; rw [hgeO] at hldO
          have hjm4 := bv64_mul4_lt j (by omega)
          have hjom4 : (j + offset) * (4 : BitVec 64) =
              BitVec.ofNat 64 (4 * (j.toNat + offset.toNat)) := by
            rw [bv64_mul4_lt (j + offset) (by omega), hjoToNat]
          let newE := f.getD (j.toNat + offset.toNat) 0 + f.getD j.toNat 0
          let diffArg := 128 * mlkemQ + f.getD j.toNat 0 - f.getD (j.toNat + offset.toNat) 0
          let newO := reduceBarrettPartial (rootNat * diffArg)
          have hbvE : BitVec.ofNat 32 (f.getD (j.toNat + offset.toNat) 0) +
              BitVec.ofNat 32 (f.getD j.toNat 0) = BitVec.ofNat 32 newE := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : f.getD (j.toNat + offset.toNat) 0 < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : f.getD j.toNat 0 < 2 ^ 32),
              Nat.mod_eq_of_lt (by dsimp only [newE]; omega : newE < 2 ^ 32)]
          have hprodLe : rootNat * diffArg < 2 ^ 32 ∧ rootNat * diffArg ≤ 3328 * (192 * 3329) := by
            have hdLe : diffArg ≤ 192 * 3329 := by dsimp only [diffArg]; omega
            have h1 : rootNat * diffArg ≤ 3328 * (192 * 3329) := Nat.mul_le_mul (by omega) hdLe
            omega
          have hprod32 : (BitVec.setWidth 32 (BitVec.ofNat 16 rootNat) *
              ((426112 : BitVec 32) + BitVec.ofNat 32 (f.getD j.toNat 0) -
                BitVec.ofNat 32 (f.getD (j.toNat + offset.toNat) 0))).toNat =
              rootNat * diffArg := by
            have hdiff32 : ((426112 : BitVec 32) + BitVec.ofNat 32 (f.getD j.toNat 0) -
                BitVec.ofNat 32 (f.getD (j.toNat + offset.toNat) 0)).toNat = diffArg := by
              have h426 : (426112 : BitVec 32).toNat = 426112 := rfl
              rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h426]
              rw [Nat.mod_eq_of_lt (by omega : f.getD j.toNat 0 < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : f.getD (j.toNat + offset.toNat) 0 < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : 426112 + f.getD j.toNat 0 < 2 ^ 32)]
              have h1 : 2 ^ 32 - f.getD (j.toNat + offset.toNat) 0 +
                  (426112 + f.getD j.toNat 0) = 2 ^ 32 + diffArg := by
                dsimp only [diffArg]; omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by dsimp only [diffArg]; omega)]
            rw [BitVec.toNat_mul, hroot32, hdiff32, Nat.mod_eq_of_lt hprodLe.1]
          have hnewOLt : newO < 2 * mlkemQ :=
            reduceBarrettPartial_lt _ (by omega)
          have hnewOMod : newO % mlkemQ = (rootNat * diffArg) % mlkemQ :=
            reduceBarrettPartial_mod _ (by omega)
          obtain ⟨hsE, hm1⟩ := store_array32_at j.toNat (BitVec.ofNat 32 newE)
            (by simp [polyToBv32, hcurL]; exact hjLtN) hmj
          have hsetE : (polyToBv32 cur).set j.toNat (BitVec.ofNat 32 newE) =
              polyToBv32 (cur.set j.toNat newE) := by simp [polyToBv32, List.map_set]
          rw [hsetE] at hm1
          obtain ⟨hsO, hm2⟩ := store_array32_at (j.toNat + offset.toNat) (BitVec.ofNat 32 newO)
            (by simp [polyToBv32, hcurL]; exact hjoLt) hm1
          have hsetO : (polyToBv32 (cur.set j.toNat newE)).set (j.toNat + offset.toNat)
              (BitVec.ofNat 32 newO) =
              polyToBv32 ((cur.set j.toNat newE).set (j.toNat + offset.toNat) newO) := by
            simp [polyToBv32, List.map_set]
          rw [hsetO] at hm2
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hjm4]; exact hldE) ?_
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_load (by dsimp only [Arg.val]; rw [hjom4]; exact hldO) ?_
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hjm4]; exact hsE) ?_
          dsimp only [Arg.val]; rw [hjm4, hbvE]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          refine wpRoInd_call_m hPart ?_
          dsimp only [mlkemReducePartialSpec, vals, Arg.val]; rw [hprod32]
          refine mlkem_wp_store (by dsimp only [Arg.val]; rw [hjom4]; exact hsO) ?_
          dsimp only [Arg.val]; rw [hjom4]
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hj1_eq : j + BitVec.signExtend 64 (1 : BitVec 32) = j + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hj1_eq]
          refine ihJ (j + 1#64, ()) _ (by dsimp only; omega)
            ⟨(cur.set j.toNat newE).set (j.toNat + offset.toNat) newO, by omega, by omega,
              by simp [hcurL], hm2,
              storeMem_inter_eq_empty_of_disjoint (storeMem_inter_eq_empty_of_disjoint hdj hsE) hsO,
              fun idx hidx => ?_⟩
          rw [hj1Eq]
          by_cases h1 : idx = j.toNat + offset.toNat
          · subst h1
            have hdone : invNttIdxDone offset.toNat i.toNat (j.toNat + 1)
                (j.toNat + offset.toNat) := by
              unfold invNttIdxDone; dsimp only; right; rw [hdmJO.1, hdmJO.2]
              have : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
              exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
            have hgetO : ((cur.set j.toNat newE).set (j.toNat + offset.toNat) newO).getD
                (j.toNat + offset.toNat) 0 = newO := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_set_self (by rw [List.length_set, hcurL]; exact hjoLt)]; rfl
            rw [ite_eq_left_of_eq_true _ _ (eq_true hdone), hgetO]
            refine ⟨by omega, ?_⟩
            have htgt : target.getD (j.toNat + offset.toNat) 0 =
                (rootNat * ((f.getD j.toNat 0 + mlkemQ -
                  f.getD (j.toNat + offset.toNat) 0 % mlkemQ) % mlkemQ)) % mlkemQ := by
              simp only [target, invNttLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hjoLt, Option.map_some, Option.getD_some, hdmJO.1, hdmJO.2,
                show ¬ (j.toNat + offset.toNat - k.toNat < offset.toNat) by omega, ↓reduceIte,
                Nat.add_sub_cancel, rootNat]
            rw [htgt, Nat.mod_mod, hnewOMod]
            exact inv_ntt_sub_mod _ _ _ (by omega)
          · by_cases h0 : idx = j.toNat
            · subst h0
              have hdone : invNttIdxDone offset.toNat i.toNat (j.toNat + 1) j.toNat := by
                unfold invNttIdxDone; dsimp only; right; rw [hdmJ.1, hdmJ.2]
                have : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
                exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
              have hgetE : ((cur.set j.toNat newE).set (j.toNat + offset.toNat) newO).getD
                  j.toNat 0 = newE := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_set_ne (by omega : j.toNat + offset.toNat ≠ j.toNat),
                  List.getElem?_set_self (by rw [hcurL]; exact hjLtN)]; rfl
              rw [ite_eq_left_of_eq_true _ _ (eq_true hdone), hgetE]
              refine ⟨by dsimp only [newE]; omega, ?_⟩
              have htgt : target.getD j.toNat 0 =
                  (f.getD j.toNat 0 + f.getD (j.toNat + offset.toNat) 0) % mlkemQ := by
                simp only [target, invNttLayer, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_range hjLtN, Option.map_some, Option.getD_some, hdmJ.2,
                  show j.toNat - k.toNat < offset.toNat by omega, ↓reduceIte]
              rw [htgt, Nat.mod_mod]; dsimp only [newE]; rw [Nat.add_comm]
            · have hsame : ((cur.set j.toNat newE).set (j.toNat + offset.toNat) newO).getD idx 0 =
                  cur.getD idx 0 := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm h0)]
              have hiff : invNttIdxDone offset.toNat i.toNat (j.toNat + 1) idx ↔
                  invNttIdxDone offset.toNat i.toNat j.toNat idx := by
                unfold invNttIdxDone; dsimp only
                have hke : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
                have hd := Nat.div_add_mod idx (2 * offset.toNat)
                constructor
                · rintro (h | ⟨hb, ⟨hp, hlt⟩ | ⟨hp, hlt⟩⟩)
                  · exact Or.inl h
                  · refine Or.inr ⟨hb, Or.inl ⟨hp, ?_⟩⟩
                    have hne : 2 * offset.toNat * i.toNat + idx % (2 * offset.toNat) ≠ j.toNat := by
                      rw [← hb]; omega
                    omega
                  · refine Or.inr ⟨hb, Or.inr ⟨hp, ?_⟩⟩
                    have hne : 2 * offset.toNat * i.toNat + (idx % (2 * offset.toNat) -
                      offset.toNat) ≠
                        j.toNat := by
                      intro heq; apply h1; rw [← hb] at heq; omega
                    omega
                · rintro (h | ⟨hb, ⟨hp, hlt⟩ | ⟨hp, hlt⟩⟩)
                  · exact Or.inl h
                  · exact Or.inr ⟨hb, Or.inl ⟨hp, by omega⟩⟩
                  · exact Or.inr ⟨hb, Or.inr ⟨hp, by omega⟩⟩
              rw [hsame]
              have hp := hpropJ idx hidx
              by_cases hd' : invNttIdxDone offset.toNat i.toNat j.toNat idx
              · simp only [hd', ↓reduceIte] at hp; simp only [hiff.mpr hd', ↓reduceIte]; exact hp
              · simp only [hd', ↓reduceIte] at hp
                simp only [show ¬ invNttIdxDone offset.toNat i.toNat (j.toNat + 1) idx from
                  fun hx => hd' (hiff.mp hx), ↓reduceIte]; exact hp
        · have hjEq : j.toNat = k.toNat + offset.toNat := by
            have := bv_eq_of_le_not_lt (by omega : j.toNat ≤ (k + offset).toNat) hjlt
            rwa [hkoToNat] at this
          have hcj : BitVec.ult j (k + offset) = false := by simp [BitVec.ult, hkoToNat]; omega
          refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hcj] at ht; cases ht)
            (fun _ => ?_)
          repeat (refine mlkem_wp_let_of (fun P hp => by
            dsimp only [Op.wp, op1, op2, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64]
            exact hp) ?_)
          dsimp only [wpRoInd, vals, Arg.val]
          have hi1_eq : i + BitVec.signExtend 64 (1 : BitVec 32) = i + 1#64 := by
            rw [show (1 : BitVec 32) = 1#32 from rfl, bv64_signExtend_one]
          rw [hi1_eq, bv64_shl1_eq_2mul offset (by omega)]
          have hk1Eq : (k + BitVec.ofNat 64 (2 * offset.toNat)).toNat =
              (i + 1#64).toNat * (2 * offset.toNat) := by
            have hle256 : (i.toNat + 1) * (2 * offset.toNat) ≤ 256 := by
              have := Nat.mul_le_mul_right (2 * offset.toNat) (show i.toNat +
                1 ≤ step.toNat by omega)
              omega
            rw [Nat.add_mul, Nat.one_mul] at hle256
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, hi1Eq, hkEq,
              Nat.mod_eq_of_lt (by omega : 2 * offset.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega :
                i.toNat * (2 * offset.toNat) + 2 * offset.toNat < 2 ^ 64),
              Nat.add_mul, Nat.one_mul]
          refine ihO (_, i + 1#64, ()) _ hdecI ⟨cur, hi1Le, hk1Eq, hcurL, hmj, hdj, fun idx hidx =>
            ?_⟩
          rw [hi1Eq]
          have hiff : idx / (2 * offset.toNat) < i.toNat + 1 ↔
              invNttIdxDone offset.toNat i.toNat j.toNat idx := by
            unfold invNttIdxDone; dsimp only
            have hke : 2 * offset.toNat * i.toNat = k.toNat := by rw [hkEq, Nat.mul_comm]
            have hmodLt : idx % (2 * offset.toNat) < 2 * offset.toNat := Nat.mod_lt _ (by omega)
            rw [hjEq, hke]; constructor
            · intro hlt
              by_cases hlt' : idx / (2 * offset.toNat) < i.toNat
              · exact Or.inl hlt'
              · right; refine ⟨by omega, ?_⟩
                by_cases hp : idx % (2 * offset.toNat) < offset.toNat
                · exact Or.inl ⟨hp, by omega⟩
                · exact Or.inr ⟨by omega, by omega⟩
            · rintro (h | ⟨hb, _⟩) <;> omega
          have hp := hpropJ idx hidx
          by_cases hd' : invNttIdxDone offset.toNat i.toNat j.toNat idx
          · simp only [hd', ↓reduceIte] at hp; simp only [hiff.mpr hd', ↓reduceIte]; exact hp
          · simp only [hd', ↓reduceIte] at hp
            simp only [show ¬ (idx / (2 * offset.toNat) < i.toNat + 1) from
              fun hx => hd' (hiff.mp hx), ↓reduceIte]; exact hp
    · have hiEq : i.toNat = step.toNat := bv_eq_of_le_not_lt hile hilt
      have hci : BitVec.ult i step = false := by simp [BitVec.ult]; omega
      refine mlkem_wp_jnz (fun ht => by dsimp only [Arg.val] at ht; rw [hci] at ht; cases ht)
        (fun _ => ?_)
      dsimp only [wpRoInd]
      have hall : ∀ idx < mlkemN, idx / (2 * offset.toNat) < i.toNat := fun idx hidx => by
        rw [hiEq]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      refine hQ cur0 ml ⟨hcur0L, fun idx hidx => ?_⟩ ⟨hcur0L, htargetL, fun idx hidx => ?_⟩ hml hdl
      · have h := hprop0 idx hidx
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hall idx hidx))] at h; exact h.1
      · have h := hprop0 idx hidx
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hall idx hidx))] at h; exact h.2

#assert_std3 mlkem_inv_ntt_layer_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.MlKem.MlKem
