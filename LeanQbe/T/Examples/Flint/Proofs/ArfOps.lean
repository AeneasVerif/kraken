/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfCore
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.Mag
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Std.BigNum.Proofs.BigRatProofs
public import LeanQbe.T.Examples.Flint.Proofs.ArfOpsBase
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
/-! # FrameCalc WP Proofs for FLINT / Arb `arf` Ops (`28`–`32`) & `flintArfMod_ok` (`ArfOps.lean`)
`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for functions `28`–`32` of `Flint/Src/Arf.lean` and closed `106`-fn `flintArfMod_ok`. -/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.Flint.Proofs
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigRat LeanQbe.T.Std.BigNum.Proofs LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag LeanQbe.T.Examples.Flint.Src.Arf LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext
open ArfOpsBase hiding wp_ld
public section
private c0_subexpr_slice! divMidSlice from arf_div_err_body at [] cut [kDiv at [to_group, entry,
  to_jnz, jnzF, to_jnz, jnzF, after_call "arf_is_zero", to_jnz, jnzF, to_group, body 0, to_jnz,
  jnzF, to_jnz, jnzF, to_jnz, jnzF, body 0, to_group, entry, to_jnz, jnzF, to_jnz, jnzF, to_jnz,
  jnzF, after_call "bi_is_neg", after_call "bi_is_neg", to_group, body 0, to_group, body 0,
  to_group, entry, to_jnz, jnzF, to_jnz, jnzF, after_call "arf_bi_bitlen",
  after_call "arf_bi_bitlen", to_group, body 0]]

theorem arf_div_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec) (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec) (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsZero : Γ.Has "arf_is_zero" arfIsZeroSpec) (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNeg : Γ.Has "bi_neg" biNegSpec) (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec) (hDivMod : Γ.Has "bi_divmod" biDivModSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiAdd : Γ.Has "bi_add" biAddSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfDivErrSpec xs m Q X → Func.wp Γ arf_div_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, by_, vx, vy, R, hwf, hscrPos, hscrFit, hbx, hby,
      ⟨hmLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_div_err]
  fsplit_wp divMidSlice_eq; refine wp_let_tail fun kDiv hkDiv => ?_; unfold divMidSlice
  let M := arfDivWorkLimbs bx by_ prec.toNat
  have hMlim : M ≤ biOpLimbLimit / 2 := hmLim
  have hMlimFull : M ≤ biOpLimbLimit := Nat.le_trans hMlim (Nat.div_le_self _ 2)
  have hMltMax : M < biMaxLimbs := Nat.lt_of_le_of_lt hMlim (d_true rfl)
  have hfreeM : 10 * M + 16 ≤ st.freeLimbs := hfree
  have hscrM : 6 * M + 4 ≤ st.scratch.length := hscr
  have hMge : bx + by_ + 4 ≤ M := by
    unfold M arfDivWorkLimbs; rw [Nat.add_right_comm (bx + by_)]; exact Nat.le_add_right _ _
  have hbxM := Nat.le_trans (Nat.le_trans (Nat.le_add_right bx by_) (Nat.le_add_right _ 4)) hMge
  have hbyM := Nat.le_trans (Nat.le_trans (Nat.le_add_left by_ bx) (Nat.le_add_right _ 4)) hMge
  have hM4 : 4 ≤ M := Nat.le_trans (Nat.le_add_left 4 _) hMge
  have hlen0 : st.len ≤ st.len + arfDivCost bx by_ prec.toNat := Nat.le_add_right _ _
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  obtain ⟨ym, ye, ysp, hwfY, hmXYu⟩ := arfAt_unpack (fperm% hmXu : (ArfAt st y vy ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hmXYu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (fperm% hmXYu)
  have hldy0 : loadVal m i64 y = some ym := loadVal_cell64 (fperm% hmXYu)
  have hldy2 : loadVal m i64 (y + 16#64) = some ysp := loadVal_cell64 (fperm% hmXYu)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_
  have hNanRet := wp_arf_const_mag_inf (Q := Q) (X := X) hNan hMagInf hwf (fperm% hm) fun _ hm' =>
    (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
      (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm')
  -- 1. Special cases: NaN, y = 0, inf/inf, x/inf, inf/y, 0/y
  refine wp_join0_same (vx = .nan ∨ vy = .nan)
    (fun _ _ => by dsimp only [Blocks.get_here]; exact hNanRet) ?_
  intro Jnan hJnan; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxN _h
  · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyN _h
  · fsteps_straight; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, ArbCtxAt ctx st scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ ArfAt st x vx ⋆ R,
    hwf, fperm% hm, ?_⟩; dsimp only; fbranch hyZ hyNZ; · exact hNanRet
  have hvyNe0 : vy ≠ .finite 0 := fun h0 => by
    rw [h0] at hyNZ; simp only [↓reduceIte] at hyNZ; exact absurd hyNZ (d_true rfl)
  refine wp_join0_same (xsp = 0#64 ∨ ysp = 0#64) ?_ ?_; rotate_left
  · intro Jfin hJfin; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
    · fsteps_straight; refine wp_ld hldy2 ?_; fbranch _h hyF; · exact hNanRet
      fsteps_straight; exact hJfin (Or.inr hyF)
    · fsteps_straight; exact hJfin (Or.inl hxF)
  intro _ _; dsimp only [Blocks.get_here]; fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyNF hyF
  · clear hmU hmXu hmXYu
    exact wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        hlen0).1 rfl (fun _ _ _ hqy _ => by subst hqy; exact absurd hwfY.1 hyNF) (fperm% hm')
  fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
  · clear hm hmXu hmXYu
    refine wp_arf_sgn_k hSgn hwf (fperm% hmU) (wp_arf_sgn_k hSgn hwf (fperm% hmU) ?_)
    refine wp_join0 (fun m1 => ∃ vr : ArfVal, (ArbCtxAt ctx st scrPtr scrCap ⋆ ArfAt st res vr ⋆
        MagSlot err ⋆ ArfAt st x vx ⋆ ArfAt st y vy ⋆ R) m1) ?_ ?_
    · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]
      exact wp_mag_inf_k hMagInf (fperm% hm1) fun _ hm2 =>
        (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
          (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (fperm% hm2)
    intro Ji hJi; fbranch _h1 _h2
    · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
        dsimp only; fsteps_straight
        exact hJi m1 ⟨.posInf, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
    · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, fperm% hmU, fun m1 hm1 => by
        dsimp only; fsteps_straight
        exact hJi m1 ⟨.negInf, fperm% (arbCtx_pack (m := m1) hcap58 (fperm% hm1))⟩⟩
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩ := hwfY
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal zx xe.toInt)) :=
    ⟨hxsp, zx, hdx, hzx0', hxlo, hxhi, rfl⟩
  have hwfY : ArfWord.Wf st ym ye ysp (.finite (dyadicVal zy ye.toInt)) :=
    ⟨hysp, zy, hdy, hzy0', hylo, hyhi, rfl⟩
  have hzyNe : zy ≠ 0 := by intro h0; apply hvyNe0; rw [h0, dyadicVal_zero_mant]
  fsteps_straight; refine wp_ld hldx0 ?_; fbranch hx0 hxNz
  · clear hmU hmXu hmXYu; have hzx0 : zx = 0 := (BigInt.Denotes.eq_one_iff hdx).mp hx0
    refine wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        hlen0).1 rfl (fun _ _ hqx hqy _ => ?_) (fperm% hm')
    cases hqx; cases hqy; dsimp only; rw [hzx0, dyadicVal_zero_mant, Rat.div_def, Rat.zero_mul]
    exact arfRatErrCovers_refl 0
  have hzxNe : zx ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hdx).mpr h0)
  have hbxLe : biLimbs zx ≤ bx := arfLimbsLe_extract hbx hldx0 hdx
  have hbyLe : biLimbs zy ≤ by_ := arfLimbsLe_extract hby hldy0 hdy
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  let yCells := cell64 y ym ⋆ cell64 (y + 8#64) ye ⋆ cell64 (y + 16#64) ysp
  -- 2. Clamp `prec'`, allocate 3 scratch slots (`rem`, `ediv`, `ernd`)
  fjoin_vars (inv := fun prec' m1 => m = m1 ∧ prec'.toNat = max 1 prec.toNat); rotate_left
  · fbranch hp0 hpNz
    · fsteps_straight; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide⟩
    · fsteps_straight; exact hJ prec m ⟨rfl, (Nat.max_eq_right (bv64_ne_zero_toNat_pos hpNz)).symm⟩
  rintro ⟨rfl, hprecEq⟩; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXYu)) ?_; fsteps_straight
  refine arf_div_alloc3_wp hAlloc hcap58 hscrPos hscrFit
    (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ yCells ⋆ R)
    (by dsimp only [xCells, yCells]; fperm hmXYu)
    (fun sCur cCur m3 hmF => by
      obtain ⟨h1, h2, hctx⟩ := arf_div_restore_repack (m := m3)
        (P := ArfSlot res ⋆ MagSlot err ⋆ R) hcap58 (PoolState.Extends.refl st) hwfX hwfY
        (by dsimp only [xCells, yCells] at hmF; fperm hmF)
      exact wp_store2_ret_and ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf
        (PoolState.Extends.refl st) hlen0).2 rfl (fperm% hctx)⟩)
    fun wRem m3 h40Le hp1Ne0 hmSlots0 => ?_
  let remP := scrPtr; let edivP := scrPtr + 8#64; let erndP := scrPtr + 24#64
  have ⟨hx3_0, hx3_1, _⟩ := loadVal_cell3 (fperm% hmSlots0 : (xCells ⋆ _) m3)
  have ⟨hy3_0, hy3_1, _⟩ := loadVal_cell3 (fperm% hmSlots0 : (yCells ⋆ _) m3)
  obtain ⟨DT, hDT⟩ : ∃ DT : Mem 64 → Prop, DT = (cell64 ctx poolPtr ⋆
    cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
    region (scrPtr + 40#64) (scrCap - 40) ⋆ xCells ⋆ yCells ⋆ R) := ⟨_, rfl⟩
  have hmSlots : (BiPool.At poolPtr st ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m3 := by
    rw [hDT]; dsimp only [remP, edivP, erndP]; fperm hmSlots0
  clear hm hmU hmXu hmXYu hmSlots0
  refine wp_ld hx3_0 ?_; fsteps_straight; refine wp_ld hx3_1 ?_
  refine wp_ld hy3_0 ?_; fsteps_straight; refine wp_ld hy3_1 ?_
  refine wp_bi_is_neg_k hIsNeg hwf hdx (fperm% hmSlots)
    (wp_bi_is_neg_k hIsNeg hwf hdy (fperm% hmSlots) ?_)
  rw [wp_let_xor_eq]; dsimp only [lift2, Arg.val]
  -- 3. `ax = |zx|`, `ay = |zy|`
  fjoin_vars (inv := fun ax m4 => ∃ st1 : PoolState, st1.Wf ∧ st.Extends st1 ∧
    st1.len ≤ st.len + bx + 1 ∧ BigInt.Denotes st1 ax (zx.natAbs : Int) ∧
    (BiPool.At poolPtr st1 ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m4); rotate_left
  · fbranch hxneg hxnn
    · have hzxN : zx < 0 := Decidable.byContradiction fun h => by simp [h] at hxneg
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zx, _, hwf, hdx, Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hbxLe hbxM) 1)
          (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left M (d_true rfl)) (d_true rfl))
            hfreeM),
        fperm% hmSlots, fun ax st1 m4 hwf1 hExt1 hlen1 _ hdenAx hm4 => ?_⟩
      dsimp only; fsteps_straight
      exact hJ ax m4 ⟨st1, hwf1, hExt1,
        Nat.le_trans hlen1 (Nat.add_le_add_right (Nat.add_le_add_left hbxLe st.len) 1),
        by rw [int_natAbs_of_neg hzxN]; exact hdenAx, fperm% hm4⟩
    · have hzxNn : 0 ≤ zx := Int.not_lt.mp fun h => by simp [h] at hxnn
      fsteps_straight; exact hJ xm m3 ⟨st, hwf, PoolState.Extends.refl st,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _),
        by rw [Int.natAbs_of_nonneg hzxNn]; exact hdx, hmSlots⟩
  rintro ⟨st1, hwf1, hExt1, hlen1, hdenAx, hm4⟩
  fjoin_vars (inv := fun ay m5 => ∃ st2 : PoolState, st2.Wf ∧ st1.Extends st2 ∧
    st2.len ≤ st1.len + by_ + 1 ∧ BigInt.Denotes st2 ay (zy.natAbs : Int) ∧
    (BiPool.At poolPtr st2 ⋆ cell64 remP wRem ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m5); rotate_left
  · fbranch hyneg hynn
    · have hzyN : zy < 0 := Decidable.byContradiction fun h => by simp [h] at hyneg
      refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zy, _, hwf1, BigInt.Denotes.mono hExt1 hdy,
        Nat.le_trans (Nat.add_le_add_right hbyLe 1) (pool_free_mono hExt1 (Nat.le_trans
          ((by rw [show (2 : Nat) = 1 + 1 from rfl]; ac_rfl :
            by_ + 1 + (bx + 1) = bx + by_ + 2) ▸ Nat.le_trans (Nat.le_trans
            (Nat.add_le_add_left (d_true rfl) _) hMge) (Nat.le_trans
            (Nat.le_mul_of_pos_left M (d_true rfl)) (Nat.le_add_right _ 16))) hfreeM)
          (by rw [← Nat.add_assoc]; exact hlen1)),
        fperm% hm4, fun ay st2 m5 hwf2 hExt2 hlen2 _ hdenAy hm5 => ?_⟩
      dsimp only; fsteps_straight
      exact hJ ay m5 ⟨st2, hwf2, hExt2,
        Nat.le_trans hlen2 (Nat.add_le_add_right (Nat.add_le_add_left hbyLe st1.len) 1),
        by rw [int_natAbs_of_neg hzyN]; exact hdenAy, fperm% hm5⟩
    · have hzyNn : 0 ≤ zy := Int.not_lt.mp fun h => by simp [h] at hynn
      fsteps_straight; exact hJ ym m4 ⟨st1, hwf1, PoolState.Extends.refl st1,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _),
        by rw [Int.natAbs_of_nonneg hzyNn]; exact BigInt.Denotes.mono hExt1 hdy, hm4⟩
  rintro ⟨st2, hwf2, hExt2, hlen2, hdenAy, hm5⟩
  refine wp_join0_same False (fun _ hf => hf.elim) fun _ _ => ?_
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenAx)
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenAy)
  refine wp_bi_bitlen_k hBitlen hwf2 (BigInt.Denotes.mono hExt2 hdenAx) (fperm% hm5)
    (wp_bi_bitlen_k hBitlen hwf2 hdenAy (fperm% hm5) ?_)
  rw [wp_let_add_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_sub_eq]; dsimp only [lift2, Arg.val]
  have hblxLt := Nat.le_trans (natBitLen_le_64_mul_biLimbs zx) (Nat.mul_le_mul_left 64 hbxLe)
  have hblyLt := Nat.le_trans (natBitLen_le_64_mul_biLimbs zy) (Nat.mul_le_mul_left 64 hbyLe)
  have hpDivEq : prec'.toNat / 64 = prec.toNat / 64 := by
    rw [hprecEq]; by_cases hp : prec.toNat = 0; · rw [hp]; rfl
    · rw [Nat.max_eq_right (Nat.pos_of_ne_zero hp)]
  have hM' : M = arfDivWorkLimbs bx by_ prec'.toNat := by unfold M arfDivWorkLimbs; rw [hpDivEq]
  let shBv : BitVec 64 := (prec' + 2) + BitVec.ofNat 64 (natBitLen (zy.natAbs : Int).natAbs) -
    BitVec.ofNat 64 (natBitLen (zx.natAbs : Int).natAbs)
  have hshsI : shBv.toInt =
      (prec'.toNat + 2 : Int) + (natBitLen zy.natAbs : Int) - (natBitLen zx.natAbs : Int) :=
    arf_div_shs_toInt (prec' := prec') (bx := bx) (by_ := by_) hblxLt hblyLt
      (by have h := hMlim; rw [hM'] at h; exact h)
  have hre0I : (xe - ye).toInt = xe.toInt - ye.toInt := bv64_toInt_sub_small
    (Int.le_trans (d_true rfl) (Int.sub_le_sub hxlo hyhi))
    (Int.lt_of_le_of_lt (Int.sub_le_sub hxhi hylo) (d_true rfl))
  have habsDiv := dyadicVal_div_abs (zx := zx) (xe := xe.toInt) (ye := ye.toInt) hzyNe
  -- 4. Shift `ax` or `ay` by `sh_s = prec' + 2 + bl(y) - bl(x)`
  refine arf_div_shift_wp hShl hwf2 hExt1 hExt2 hlen1 hlen2 hdenAx hdenAy hM' hMlim hMge
    hfreeM hscrM hbxLe hbyLe hzxNe hzyNe hxlo hxhi hylo hyhi rfl hre0I hshsI habsDiv
    (fperm% hm5 : (BiPool.At poolPtr st2 ⋆ (cell64 remP wRem ⋆ MagSlot edivP ⋆
      MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ DT)) m5)
    fun num den re m6 h6 => ?_
  rcases h6 with ⟨st3, znum, zden, hwf3, hExt3, hlen3, hdenNum, hdenDen, hnumPos, hdenPos,
    hlimNum, hlimDen, hreLo, hreHi, hdivAbsEq, hm6⟩
  have hlen3S : st3.len ≤ st.len + (2 * M + 1) := by
    have h := Nat.le_trans hlen3
      (Nat.add_le_add_right (Nat.add_le_add_right (arf_div_len12 hlen1 hlen2 hMge) M) 1)
    rwa [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc M, ← Nat.two_mul] at h
  clear hM' hblxLt hblyLt hpDivEq hshsI hre0I habsDiv hbxLe hbyLe hxlo hxhi hylo hyhi
    hxF hyF hxsp hysp hdx hdy hzx0' hzy0' hldx0 hldx2 hldy0 hldy2 hJnan hvyNe0
    hdenAx hdenAy hm5 hprecEq hscrPos hscrFit hbx hby hmLim hfree hscr hlen1 hlen2
    hx3_0 hx3_1 hy3_0 hy3_1
  rw [← hkDiv]
  refine wp_join0_same False (fun _ hf => hf.elim) fun _ _ => ?_
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenNum)
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenDen)
  obtain ⟨hokRem, hm6r⟩ := store_cell64 1#64 (fperm% hm6 : (cell64 remP wRem ⋆ _) m6)
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨hokRem, ?_⟩
  -- 5. `bi_divmod`, round quotient to nearest, apply sign, final `arf_set_round_fmpz_err`
  have hfree3 : 8 * M + 15 ≤ st3.freeLimbs := pool_free_mono
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3))
    (nat_lin_add 8 2 15 1 M ▸ hfreeM) hlen3S
  have hscr3 : 6 * M + 4 ≤ st3.scratch.length := by
    rw [hExt3.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; exact hscrM
  refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, znum, zden, 1#64, _, hwf3, hdenNum, hdenDen,
    Nat.le_trans hlimNum hMlimFull, Nat.le_trans hlimDen hMlimFull,
    Nat.le_trans (Nat.le_trans
      (Nat.add_le_add_right (Nat.two_mul M ▸ Nat.add_le_add hlimNum hlimDen) 2)
      (nat_lin_le (d_true rfl) (d_true rfl))) hfree3,
    Nat.le_trans (nat_div_6m4 hlimNum hlimDen) hscr3,
    by unfold optCell64; simp only [hp1Ne0, ↓reduceIte]; fperm hm6r,
    fun h0 => absurd h0 (Int.ne_of_gt hdenPos),
    fun _ qh rh st4 m7 hwf4 hExt4 hlen4 hqNz hdenQ hremD hm7 => ?_⟩
  dsimp only; simp only [optCell64, hp1Ne0, ↓reduceIte] at hlen4 hm7
  obtain ⟨hrNz, hdenR⟩ := hremD hp1Ne0; fbranch h0 _h; · exact absurd h0 hqNz
  refine wp_ld (loadVal_cell64 (fperm% hm7)) ?_
  have hqLim : biLimbs (znum.ediv zden) ≤ M :=
    Nat.le_trans (biLimbs_ediv_le _ _ (Int.ne_of_gt hdenPos)) hlimNum
  have hrLim : biLimbs (znum.emod zden) ≤ M :=
    Nat.le_trans (biLimbs_emod_le _ _ (Int.ne_of_gt hdenPos)) hlimDen
  have hlen4M : st4.len ≤ st3.len + (2 * M + 2) := Nat.le_trans hlen4 (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.two_mul M ▸ Nat.add_le_add hlimNum hlimDen) 2) _)
  have hfree4 : 6 * M + 13 ≤ st4.freeLimbs :=
    pool_free_mono hExt4 (nat_lin_add 6 2 13 2 M ▸ hfree3) hlen4M
  have hscr4 : 6 * M + 4 ≤ st4.scratch.length := by rw [hExt4.2.2.2.1]; exact hscr3
  fjoin_vars (inv := fun qF m8 => ∃ (st5 : PoolState) (zqF : Int) (vediv : Option Rat),
    st5.Wf ∧ st4.Extends st5 ∧ st5.len ≤ st4.len + 2 * M + 5 ∧
    BigInt.Denotes st5 qF zqF ∧ biLimbs zqF ≤ M + 1 ∧
    ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs
      (.finite (dyadicVal zqF re.toInt)) vediv ∧
    (BiPool.At poolPtr st5 ⋆ cell64 remP rh ⋆ MagAt edivP vediv ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m8); rotate_left
  · fbranch hr0 hrNz'
    · have hremEq0 : znum.emod zden = 0 := (BigInt.Denotes.eq_one_iff hdenR).mp hr0
      refine wp_mag_zero_k hMagZero (fperm% hm7) fun m7z hm7z => ?_; fsteps_straight
      refine hJ qh m7z ⟨st4, znum.ediv zden, some 0, hwf4, PoolState.Extends.refl st4,
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ 5), hdenQ,
        Nat.le_succ_of_le hqLim, ?_, fperm% hm7z⟩
      rw [← hdivAbsEq, arf_div_exact_rem0 hdenPos hremEq0]; exact arfRatErrCovers_refl _
    have hremNe0 : znum.emod zden ≠ 0 := fun h0 => hrNz' ((BigInt.Denotes.eq_one_iff hdenR).mpr h0)
    have hrShl : arfShlLimbs (biLimbs (znum.emod zden)) (1 : BitVec 64).toNat =
        biLimbs (znum.emod zden) + 1 := by
      unfold arfShlLimbs
      simp only [show (1 : BitVec 64).toNat = 1 from rfl, Nat.reduceDiv, Nat.reduceMod,
        ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, Nat.add_zero]
    have hM1Max : M + 1 < biMaxLimbs :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hMlim 1) (d_true rfl)
    refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, znum.emod zden, _, hwf4, hdenR, fun _ _ _ _ =>
        ⟨hrShl ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hrLim 1) hM1Max,
          hrShl ▸ Nat.le_trans (Nat.add_le_add_right hrLim 2)
            (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left M (d_true rfl)) (d_true rfl))
              hfree4)⟩,
      fperm% hm7, fun r2 st4a m7a hwf4a hExt4a hlen4a hnonOom _ hr2Spec hm7a => ?_⟩
    dsimp only
    have hr2Nz : r2 ≠ 0#64 := hnonOom hremNe0 (d_true rfl)
      (hrShl ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_right hrLim 1) hM1Max)
      (hrShl ▸ Nat.le_trans (Nat.add_le_add hrLim (Nat.add_le_add_right hrLim 1))
        (by rw [← Nat.add_assoc, ← Nat.two_mul]
            exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right M (d_true rfl)) (d_true rfl))
              hscr4))
    have hr2NeOom : r2 ≠ biOom := hr2Nz; simp only [hr2NeOom, ↓reduceIte, hrShl] at hlen4a
    have hlen4aM : st4a.len ≤ st4.len + (M + 2) :=
      Nat.le_trans hlen4a (Nat.add_le_add_left (Nat.add_le_add_right hrLim 2) _)
    fbranch h0 _h; · exact absurd h0 hr2Nz
    have hdenR2 := hr2Spec.resolve_left hr2Nz
    fjoin_vars (inv := fun q' m7b => ∃ st5 : PoolState, st5.Wf ∧ st4a.Extends st5 ∧
      st5.len ≤ st4a.len + M + 2 ∧ BigInt.Denotes st5 q'
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ∧
      (BiPool.At poolPtr st5 ⋆ cell64 remP rh ⋆ MagSlot edivP ⋆ MagSlot erndP ⋆
        ArfSlot res ⋆ MagSlot err ⋆ DT) m7b); rotate_left
    · refine wp_call_spec hBiCmp ⟨st4a, _, zden, _, hwf4a, hdenR2,
        BigInt.Denotes.mono (PoolState.Extends.trans hExt4 hExt4a) hdenDen, fperm% hm7a, ?_⟩
      dsimp only; fbranch hge hlt
      · rw [show (1 : BitVec 64).toNat = 1 from rfl] at hge
        have h2rGe : zden ≤ 2 * znum.emod zden := Decidable.byContradiction fun h => by
          have h1 : znum.emod zden * ((2 ^ 1 : Nat) : Int) < zden := by
            rw [show ((2 ^ 1 : Nat) : Int) = 2 from rfl, Int.mul_comm]; exact Int.not_le.mp h
          have h2 := (bv_slt_true_iff _ _).mp ((cmpInt64_lt_zero_iff_kit _ _).mpr h1)
          rw [bv64_zero_toInt] at h2; exact Int.not_lt.mpr hge h2
        have hqMax : max (biLimbs (znum.ediv zden)) (biLimbs 1) ≤ M :=
          Nat.max_le.mpr ⟨hqLim, by rw [biLimbs_one]; exact Nat.le_trans (d_true rfl) hM4⟩
        refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨st4a, znum.ediv zden, 1, _, hwf4a, BigInt.Denotes.mono hExt4a hdenQ,
          BigInt.Denotes.one st4a, Nat.le_trans hqLim hMlimFull,
          by rw [biLimbs_one]; exact d_true rfl,
          Nat.le_trans (Nat.add_le_add_right hqMax 2) (pool_free_mono hExt4a (Nat.le_trans
            ((by rw [Nat.two_mul, show (4 : Nat) = 2 + 2 from rfl]; ac_rfl :
              M + 2 + (M + 2) = 2 * M + 4) ▸ nat_lin_le (d_true rfl) (d_true rfl)) hfree4) hlen4aM),
          by rw [hExt4a.2.2.2.1, biLimbs_one]
             have hmax : max (biLimbs (znum.ediv zden)) 1 ≤ M := by rw [← biLimbs_one]; exact hqMax
             have h2 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hqLim 1) hmax) 1
             exact Nat.le_trans ((by rw [Nat.two_mul]; ac_rfl : M + 1 + M + 1 = 2 * M + 2) ▸ h2)
               (Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl)) hscr4),
          fperm% hm7a, fun q' st5 m7b hwf5 hExt5 hlen5 hq'Nz hdenQ' hm7b => ?_⟩
        dsimp only; fbranch h0 _h; · exact absurd h0 hq'Nz
        fsteps_straight; exact hJ q' m7b ⟨st5, hwf5, hExt5,
          Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_left hqMax st4a.len) 2),
          by simp [h2rGe]; exact hdenQ', fperm% hm7b⟩
      · have h2rLt : ¬ zden ≤ 2 * znum.emod zden := by
          have h1 := cmpInt64_toInt_lt_zero hlt
          rw [show (1 : BitVec 64).toNat = 1 from rfl, show ((2 ^ 1 : Nat) : Int) = 2 from rfl,
            Int.mul_comm] at h1; exact Int.not_le.mpr h1
        fsteps_straight; exact hJ qh m7a ⟨st4a, hwf4a, PoolState.Extends.refl st4a,
          Nat.le_trans (Nat.le_add_right _ M) (Nat.le_add_right _ 2),
          by simp [h2rLt]; exact BigInt.Denotes.mono hExt4a hdenQ, fperm% hm7a⟩
    rintro ⟨st5, hwf5, hExt5, hlen5, hdenQ', hm7b⟩
    have hre1I : (re - BitVec.signExtend 64 (1 : BitVec 32)).toInt = re.toInt - 1 := by
      rw [bv64_toInt_sub_small
        (by rw [bv64_sext32_1_toInt]
            exact Int.le_trans (d_true rfl) (Int.sub_le_sub_right hreLo 1))
        (by rw [bv64_sext32_1_toInt]; exact Int.lt_of_le_of_lt (Int.sub_le_self _ (d_true rfl))
              (Int.lt_of_le_of_lt hreHi (d_true rfl))), bv64_sext32_1_toInt]
    dsimp only [op2]; rw [wp_let_sext_eq, wp_let_sub_eq]; dsimp only [lift2, Arg.val]
    refine wp_mag_ui2exp_k hMagUi2Exp (fperm% hm7b) fun veD m7c hleD hm7c => ?_; fsteps_straight
    have hq'Lim : biLimbs
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ≤ M + 1 := by
      by_cases h : zden ≤ 2 * znum.emod zden <;> simp only [h, ↓reduceIte]
      · exact Nat.le_trans (biLimbs_add_le _ _) (Nat.add_le_add_right
          (Nat.max_le.mpr ⟨hqLim, by rw [biLimbs_one]; exact Nat.le_trans (d_true rfl) hM4⟩) 1)
      · exact Nat.le_succ_of_le hqLim
    refine hJ q' m7c ⟨st5, _, veD, hwf5, PoolState.Extends.trans hExt4a hExt5, ?_,
      hdenQ', hq'Lim, ?_, fperm% hm7c⟩
    · have h := Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_right hlen4aM M) 2)
      have heq : st4.len + (M + 2) + M + 2 = st4.len + 2 * M + 4 := by
        rw [Nat.two_mul, show (4 : Nat) = 2 + 2 from rfl]; ac_rfl
      exact Nat.le_trans (heq ▸ h) (Nat.le_succ _)
    · rw [← hdivAbsEq]
      refine arf_div_round_half hdenPos (Int.mul_ediv_add_emod znum zden).symm
        (Int.emod_nonneg _ (Int.ne_of_gt hdenPos))
        (by have := Int.emod_lt znum (Int.ne_of_gt hdenPos)
            simpa [Int.natAbs_of_nonneg (Int.le_of_lt hdenPos)] using this)
        _ rfl re.toInt (by rw [hre1I] at hleD; exact hleD)
  rintro ⟨st5, zqF, vediv, hwf5, hExt5, hlen5, hdenQF, hlimQF, hcovAbs, hm8⟩
  have hlen5S : st5.len ≤ st.len + (6 * M + 8) := by
    have h34 : st4.len ≤ st.len + (4 * M + 3) := by
      have h := Nat.le_trans hlen4M (Nat.add_le_add_right hlen3S _)
      rwa [Nat.add_assoc, nat_lin_add 2 2 1 2 M] at h
    have h := Nat.le_trans hlen5 (Nat.add_le_add_right (Nat.add_le_add_right h34 (2 * M)) 5)
    rwa [Nat.add_assoc st.len (4 * M + 3), Nat.add_assoc st.len,
      Nat.add_assoc (4 * M + 3), nat_lin_add 4 2 3 5 M] at h
  have hrnegIff : (((if zx < 0 then 1#64 else 0#64) ^^^ (if zy < 0 then 1#64 else 0#64)) ≠
      0#64) ↔ ((zx < 0) ≠ (zy < 0)) := by
    by_cases hx : zx < 0 <;> by_cases hy : zy < 0 <;> simp [hx, hy]
  fjoin_vars (inv := fun qS m9 => ∃ (st6 : PoolState) (zqS : Int),
    st6.Wf ∧ st5.Extends st6 ∧ st6.len ≤ st5.len + M + 2 ∧
    BigInt.Denotes st6 qS zqS ∧ biLimbs zqS ≤ M + 1 ∧
    ArfRatErrCovers (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt)
      (.finite (dyadicVal zqS re.toInt)) vediv ∧
    (BiPool.At poolPtr st6 ⋆ cell64 remP rh ⋆ MagAt edivP vediv ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ DT) m9); rotate_left
  · obtain ⟨hdivNeg, hdivPos⟩ :=
      dyadicVal_div_sign_eq (xe := xe.toInt) (ye := ye.toInt) hzxNe hzyNe
    fbranch hrnegNz hrneg0
    · refine wp_call_spec hBiNeg ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, zqF, _, hwf5, hdenQF, Nat.le_trans (Nat.add_le_add_right hlimQF 1)
          (pool_free_mono (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
            (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4 hExt5))))
            (Nat.le_trans ((by rw [show (7 : Nat) = 1 + 6 from rfl, Nat.add_mul, Nat.one_mul,
              show (10 : Nat) = 1 + 1 + 8 from rfl]; ac_rfl :
              M + 1 + 1 + (6 * M + 8) = 7 * M + 10) ▸ nat_lin_le (d_true rfl) (d_true rfl)) hfreeM)
            hlen5S),
        fperm% hm8, fun qs st6 m9 hwf6 hExt6 hlen6 _ hdenNeg hm9 => ?_⟩
      dsimp only; fsteps_straight
      exact hJ qs m9 ⟨st6, -zqF, hwf6, hExt6,
        Nat.le_trans hlen6 (Nat.add_assoc st5.len M 2 ▸ Nat.add_le_add_left
          (Nat.add_le_add_right hlimQF 1) _), hdenNeg, by rw [biLimbs_neg]; exact hlimQF,
        by rw [hdivNeg (hrnegIff.mp hrnegNz), dyadicVal_neg]; exact arfRatErrCovers_neg hcovAbs,
        fperm% hm9⟩
    · have hsame : (zx < 0) ↔ (zy < 0) := by
        by_cases hx : zx < 0 <;> by_cases hy : zy < 0 <;> simp [hx, hy] at hrneg0 ⊢
      fsteps_straight; exact hJ qF m8 ⟨st5, zqF, hwf5, PoolState.Extends.refl st5,
        Nat.le_trans (Nat.le_add_right _ M) (Nat.le_add_right _ 2),
        hdenQF, hlimQF, by rwa [← hdivPos hsame] at hcovAbs, hm8⟩
  rintro ⟨st6, zqS, hwf6, hExt6, hlen6, hdenQS, hlimQS, hcovSign, hm9⟩
  fbranch h0 _h; · exact absurd h0 (BigInt.Denotes.ne_zero hdenQS)
  have hlen6S : st6.len ≤ st.len + 7 * M + 12 := by
    have h := Nat.le_trans hlen6 (Nat.add_le_add_right (Nat.add_le_add_right hlen5S M) 2)
    have heq : st.len + (6 * M + 8) + M + 2 = st.len + 7 * M + 10 := by
      rw [show (7 : Nat) = 6 + 1 from rfl, Nat.add_mul, Nat.one_mul,
        show (10 : Nat) = 8 + 2 from rfl]; ac_rfl
    exact Nat.le_trans (heq ▸ h) (Nat.add_le_add_left (d_true rfl : 10 ≤ 12) _)
  exact arf_div_finish_wp hRound hMagAdd h40Le hcap58 hwf6
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
      (PoolState.Extends.trans hExt3 (PoolState.Extends.trans hExt4
        (PoolState.Extends.trans hExt5 hExt6)))))
    hdenQS rfl hlimQS hlen6S hfreeM hwfX hwfY hcovSign
    (by rw [hDT] at hm9; dsimp only [remP, edivP, erndP, xCells, yCells] at hm9; fperm hm9) hQ

theorem arf_set_fmpq_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec) (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec) (hDiv : Γ.Has "arf_div_err" arfDivErrSpec) :
    ∀ xs m Q X, arfSetFmpqErrSpec xs m Q X → Func.wp Γ arf_set_fmpq_err.body xs m Q X := by
  rintro ⟨ctx, res, err, qPtr, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, q, R, hwf, hscrPos, hscrFit, hbud, hm, hQ⟩
  let _ := And.intro hNan hMagInf; dsimp only [Func.wp, arf_set_fmpq_err, arf_set_fmpq_err_body]
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdv, hqCells, hdn, hdd⟩, hrest⟩ :=
    sep_iff.mp (fperm% hmU : (BigRat.AtRat st qPtr q ⋆ _) m)
  let qPair := cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv
  have hflat : (qPair ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
      region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ R) m := by
    have h0 : (qPair ⋆ _) m := sep_iff.mpr ⟨m1, m2, hu, hd, hqCells, hrest⟩; fperm h0
  have hrepackQ : ∀ {stF : PoolState} {P : Mem 64 → Prop} {mF : Mem 64}, st.Extends stF →
      (qPair ⋆ P) mF → (BigRat.AtRat stF qPtr q ⋆ P) mF := fun hExtF hmF => by
    obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hmF
    exact sep_iff.mpr ⟨ma, mb, hua, hda,
      ⟨hn, hdv, hma, BigInt.Denotes.mono hExtF hdn, BigInt.Denotes.mono hExtF hdd⟩, hmb⟩
  have hdenNe : hdv ≠ 1#64 := fun h1 =>
    Nat.ne_of_gt q.den_pos (Int.ofNat.inj ((BigInt.Denotes.eq_one_iff hdd).mp h1))
  fsteps_straight; refine wp_ld (loadVal_cell64 (by dsimp only [qPair] at hflat; fperm hflat)) ?_
  fbranch hd0 _h; · exact absurd hd0 hdenNe
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflat)) ?_; fsteps_straight
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ qPair ⋆ R)
    (fperm% hflat)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (d_true rfl) (d_true rfl)
    (d_true rfl) ht0 fun aP ok1 mA h1T h1F ht1 =>
    allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (d_true rfl) (d_true rfl)
      (d_true rfl) ht1 fun bP ok2 mB h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) (fun _ _ => by
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨hok1, hok2, hctx⟩ := arbCtx_restore_hdr (m := mB) hcap58 (fperm% hmF)
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st) (Nat.le_add_right _ _)).2 rfl (fperm% (hrepackQ (mF := storeMem
        (storeMem mB i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap))
        (PoolState.Extends.refl st) (by dsimp only [qPair]; fperm hctx)))⟩) fun Jf hJf => ?_
  fbranch ha0 haNz
  · fsteps_straight; exact hJf (by cases ok2; rfl; exact absurd ha0 (h1T (h2T rfl).1).2.2)
  fbranch hb0 hbNz
  · fsteps_straight; exact hJf (by cases ok2; rfl; exact absurd hb0 (h2T rfl).2.2)
  have hok2T : ok2 = true := alloc2_ok_true haNz hbNz h1F h2F
  obtain ⟨hok1T, hbEq, _⟩ := h2T hok2T; obtain ⟨_, haEq, _⟩ := h1T hok1T
  obtain ⟨u2, h48Le, hu2Eq, hmB⟩ := ht2; have hu2 : u2 = 48 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at haEq
  simp only [Nat.zero_add] at hbEq; subst hu2; rcases haEq.symm with rfl; subst hbEq
  have hmSlotAB : (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ cell64 ctx poolPtr ⋆
      cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆
      region (scrPtr + 48#64) (scrCap - 48) ⋆ BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆
      qPair ⋆ R) mB := by
    rw [region_split (a := scrPtr) (n1 := 24) (n2 := 24) (d_true rfl)] at hmB
    have h1 := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
      (fperm% hmB : (region scrPtr 24 ⋆ _) mB)
    have h2 := sep_mono (P' := ArfSlot (scrPtr + 24#64)) (fun _ h => region24_to_arfSlot h)
      (fperm% h1 : (region (scrPtr + 24#64) 24 ⋆ _) mB)
    dsimp only [qPair]; fperm h2
  refine wp_join0_same False (fun _ hf => hf.elim) fun _ _ => ?_
  fsteps_straight
  refine wp_ld (loadVal_cell64 (by dsimp only [qPair] at hmSlotAB; fperm hmSlotAB)) ?_
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hwf, hdn, fperm% hmSlotAB, fun mC hlimA hmC => ?_⟩; dsimp only
  obtain ⟨am0, ae0, asp0, hwa0, hmCu⟩ := arfAt_unpack (fperm% hmC : (ArfAt st scrPtr _ ⋆ _) mC)
  have hlda0 : loadVal mC i64 scrPtr = some am0 := loadVal_cell64 (fperm% hmCu)
  fguard; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmCu)) ?_
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (q.den : Int), _, hwf, hdd, fperm% hmCu, fun mD hlimB hmD => ?_⟩; dsimp only; fguard
  have hlimA' := arfLimbsLe_mono_ext (PoolState.Extends.refl st) hlda0
    (loadVal_cell64 (fperm% hmD)) ⟨ae0, asp0, hwa0⟩ hlimA
  have hmDp := arfAt_pack (m := mD) hwa0 (fperm% hmD)
  obtain ⟨hscrPos2, hscrFit2, hcapSub2⟩ := bv64_add_k_fit h48Le hcap58 hscrPos hscrFit
  have hctxD := arbCtx_pack (m := mD) (cap := scrCap - 48) hcapSub2 (fperm% hmDp :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 48#64) (scrCap - 48) ⋆ _) mD)
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨st, scrPtr + 48#64, scrCap - 48, biLimbs q.num, biLimbs (q.den : Int),
    .finite (q.num : Rat), .finite ((q.den : Int) : Rat), qPair ⋆ R,
    hwf, hscrPos2, hscrFit2, hlimA', hlimB, hbud, by dsimp only [qPair]; fperm hctxD,
    fun rc stF vr er mE _ hwfF hExtF hlenF => ?_⟩
  have hrestore : ∀ {P : Mem 64 → Prop} {mX : Mem 64},
      (ArbCtxAt ctx stF (scrPtr + 48#64) (scrCap - 48) ⋆ ArfAt stF scrPtr (.finite (q.num : Rat)) ⋆
        ArfAt stF (scrPtr + 24#64) (.finite ((q.den : Int) : Rat)) ⋆ qPair ⋆ P) mX →
      storeOk mX i64 (ctx + 8#64) ∧
      storeOk (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      (ArbCtxAt ctx stF scrPtr scrCap ⋆ BigRat.AtRat stF qPtr q ⋆ P)
        (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)) := fun {P} {mX} hmX => by
    obtain ⟨pp, _, hmXu⟩ := arbCtx_unpack (fperm% hmX :
      (ArbCtxAt ctx stF (scrPtr + 48#64) (scrCap - 48) ⋆ _) mX)
    have h1 := arfAt_to_region24_sep (fperm% hmXu : (ArfAt stF scrPtr _ ⋆ _) mX)
    have h2 := arfAt_to_region24_sep (fperm% h1 : (ArfAt stF (scrPtr + 24#64) _ ⋆ _) mX)
    have h3 := region_merge_step (a := 24) (b := 24) (d_true rfl)
      (fperm% h2 : (region scrPtr 24 ⋆ region (scrPtr + 24#64) 24 ⋆ _) mX)
    have h4 := region_merge_k (k := 48) h48Le hcap58
      (fperm% h3 : (region scrPtr 48 ⋆ region (scrPtr + 48#64) (scrCap - 48) ⋆ _) mX)
    obtain ⟨hok1, hok2, hctxF⟩ := arbCtx_restore_hdr (m := mX) hcap58 (fperm% h4)
    exact ⟨hok1, hok2, fperm% (hrepackQ (mF := storeMem (storeMem mX i64 (ctx + 8#64) scrPtr)
      i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap)) hExtF (by dsimp only [qPair]; fperm hctxF))⟩
  constructor
  · intro h1 hcov hmE; subst h1; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrestore (mX := mE) (P := ArfAt stF res vr ⋆ MagAt err er ⋆ R)
      (fperm% hmE)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 1#64 stF vr er _ (Or.inr rfl) hwfF hExtF hlenF).1 rfl (by
        have hdNe : ((q.den : Int) : Rat) ≠ 0 := by
          rw [Rat.intCast_natCast]; exact Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
        have h1 := hcov (q.num : Rat) ((q.den : Int) : Rat) rfl rfl hdNe
        dsimp only at h1; rwa [Rat.intCast_natCast, rat_num_div_den] at h1) (fperm% hmFin)⟩
  · intro h0 hmE; subst h0; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrestore (mX := mE) (P := ArfSlot res ⋆ MagSlot err ⋆ R)
      (fperm% hmE)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 0#64 stF vr er _ (Or.inl rfl) hwfF hExtF hlenF).2 rfl (fperm% hmFin)⟩
private theorem arf_sqrt_finish_wp {Γ Q X ctx poolPtr scrPtr res err x xm xe xsp sH u}
    {reBv prec' : BitVec 64} {scrCap bx precN M} {zu : Nat} {k} {st st1 st2 stB : PoolState}
    {z : Int} {R mB}
    (hBiMul : Γ.Has "bi_mul" biMulSpec) (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (h32Le : 32 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwfB : stB.Wf) (hExt1 : st.Extends st1) (hExt2 : st1.Extends st2) (hExtB : st2.Extends stB)
    (hdenU : BigInt.Denotes st1 u (zu : Int)) (hdenR : BigInt.Denotes stB sH (Nat.sqrt zu : Int))
    (hMdef : M = arfSqrtWorkLimbs bx precN) (hMlim : M ≤ biOpLimbLimit / 2)
    (hfreeM : (32 * M + 2) * (3 * M + 5) + 6 * M + 8 ≤ st.freeLimbs)
    (hscrM : 6 * M + 4 ≤ st.scratch.length) (hrLim : biLimbs (Nat.sqrt zu : Int) ≤ M)
    (hkLe : k ≤ 32 * M) (hlen2B : st2.len ≤ st.len + 2 * M + 2)
    (hlenB : stB.len ≤ st2.len + (k + 1) * (3 * M + 5))
    (hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal z xe.toInt)))
    (hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt))
    (hmB : (BiPool.At poolPtr stB ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
      MagSlot err ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ region (scrPtr + 32#64) (scrCap - 32) ⋆
      cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) mB)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (vr : ArfVal) (er : Option Rat) (m' : Mem 64),
      rc = 0#64 ∨ rc = 1#64 → st'.Wf → st.Extends st' → st'.len ≤ st.len + arfSqrtCost bx precN →
      (rc = 1#64 → (∀ q, ArfVal.finite (dyadicVal z xe.toInt) = ArfVal.finite q → 0 ≤ q →
          ArfRealErrCovers (cSqrt (CReal.ofRat q)) vr er) →
        (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfAt st' x (.finite (dyadicVal z xe.toInt)) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 → (ArbCtxAt ctx st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfAt st' x (.finite (dyadicVal z xe.toInt)) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var poolPtr, Arg.var sH, Arg.var sH, ()) fun p_2 =>
      .let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p_2.1) (Arg.imm 0)) fun p_3 =>
        .jnz (Arg.var p_3.1) (ctxStoreRetExpr ctx scrPtr scrCap (Arg.imm 0))
          (.group (sig := [[]]) (fun _ => .cons (fun _ =>
            roundAddErrExpr ctx poolPtr scrPtr res err (scrPtr + 16#64) scrPtr
              sH reBv prec' scrCap) .nil) fun Js =>
            Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_cmp"
              (Arg.var poolPtr, Arg.var p_2.1, Arg.var u, ()) fun p =>
              .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p_4 =>
                .let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var p.1) (Arg.var p_4.1))
                  fun p => .jnz (Arg.var p.1)
                    (Expr.call (as := [i64]) (bs := []) "mag_zero"
                      (Arg.var scrPtr, ()) fun _ => .jump Js.1 ())
                    (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_set_ui_2exp_si"
                      (Arg.var scrPtr, Arg.imm 1, Arg.var reBv, ()) fun _ =>
                      .jump Js.1 ()))) mB := by
  let r := Nat.sqrt zu; have hrLim' : biLimbs (r : Int) ≤ M := hrLim
  obtain ⟨ST, hST⟩ : ∃ ST : Mem 64 → Prop, ST =
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
        region (scrPtr + 32#64) (scrCap - 32) ⋆
        cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp ⋆ R) := ⟨_, rfl⟩
  have hmB' : (BiPool.At poolPtr stB ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
      MagSlot err ⋆ ST) mB := by rw [hST]; fperm hmB
  have hMlimFull : M ≤ biOpLimbLimit := Nat.le_trans hMlim (Nat.div_le_self _ 2)
  have hmulLe : (k + 1) * (3 * M + 5) ≤ (32 * M + 2) * (3 * M + 5) :=
    Nat.mul_le_mul_right (3 * M + 5) (Nat.le_trans (Nat.add_le_add_right hkLe 1) (Nat.le_succ _))
  have hlenBS : stB.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) := by
    have h1 := Nat.le_trans hlenB (Nat.add_le_add hlen2B hmulLe)
    rwa [(by ac_rfl : st.len + 2 * M + 2 + (32 * M + 2) * (3 * M + 5) =
      st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2))] at h1
  have hfreeB : 4 * M + 6 ≤ stB.freeLimbs := pool_free_mono
    (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExtB))
    ((by rw [Nat.add_assoc ((32 * M + 2) * (3 * M + 5)), Nat.add_left_comm (4 * M + 6),
        nat_lin_add 4 2 6 2 M, ← Nat.add_assoc] :
      4 * M + 6 + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) =
        (32 * M + 2) * (3 * M + 5) + 6 * M + 8) ▸ hfreeM) hlenBS
  have h2r : biLimbs (r : Int) + biLimbs (r : Int) ≤ 2 * M :=
    Nat.two_mul M ▸ Nat.add_le_add hrLim' hrLim'
  refine wp_call_spec hBiMul ?_; dsimp only [vals, Arg.val]
  refine ⟨stB, (r : Int), (r : Int), _, hwfB, hdenR, hdenR,
    Nat.le_trans hrLim' hMlimFull, Nat.le_trans hrLim' hMlimFull,
    Nat.le_trans (Nat.add_le_add_right h2r 1)
      (Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl)) hfreeB),
    by rw [hExtB.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]
       exact Nat.le_trans (Nat.mul_le_mul_left 2 h2r) (by
         rw [← Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_right M (d_true rfl))
           (Nat.le_trans (Nat.le_add_right _ 4) hscrM)),
    fperm% hmB', fun sq stC mC hwfC hExtC hlenC hsqNz hdenSq hmC => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 hsqNz
  have hdenU' : BigInt.Denotes stC u (zu : Int) :=
    BigInt.Denotes.mono (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExtB hExtC)) hdenU
  refine wp_join0 (fun mD => ∃ vesq : Option Rat,
      (if r * r = zu then vesq = some 0 else magLe (some (dyadicVal 1 reBv.toInt)) vesq) ∧
      (BiPool.At poolPtr stC ⋆ MagAt scrPtr vesq ⋆ MagSlot (scrPtr + 16#64) ⋆
        ArfSlot res ⋆ MagSlot err ⋆ ST) mD) ?_ ?_; rotate_left
  · intro J hJ; refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stC, (r : Int) * (r : Int), (zu : Int), _, hwfC, hdenSq, hdenU', fperm% hmC, ?_⟩
    dsimp only; fbranch hsqEq hsqNe
    · have heqN : r * r = zu := by
        have h := (cmpInt64_eq_zero_iff_kit _ _).mp hsqEq; rw [← Int.natCast_mul] at h
        exact Int.ofNat.inj h
      exact wp_mag_zero_k hMagZero (fperm% hmC) fun mD hmD =>
        hJ mD ⟨some 0, by simp [heqN], fperm% hmD⟩
    · have hneN : r * r ≠ zu := fun h =>
        hsqNe ((cmpInt64_eq_zero_iff_kit _ _).mpr (by rw [← Int.natCast_mul, h]))
      exact wp_mag_ui2exp_k hMagUi2Exp (fperm% hmC) fun v mD hle hmD =>
        hJ mD ⟨v, by simp [hneN]; exact hle, fperm% hmD⟩
  intro _ mD ⟨vesq, hesqSpec, hmD⟩; dsimp only [Blocks.get_here] at hmD ⊢
  have hlenCM : stC.len ≤ stB.len + (2 * M + 1) := by
    rw [Nat.add_assoc stB.len (biLimbs (r : Int)), Nat.add_assoc stB.len] at hlenC
    exact Nat.le_trans hlenC (Nat.add_le_add_left (Nat.add_le_add_right h2r 1) stB.len)
  have h2r2 : 2 * (biLimbs (r : Int) + 1) ≤ 2 * M + 2 := by
    have h := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hrLim' 1); rwa [Nat.mul_add] at h
  dsimp only [roundAddErrExpr]; refine wp_call_spec hRound ?_; dsimp only [vals, Arg.val]
  refine ⟨stC, (r : Int), _, hwfC, BigInt.Denotes.mono hExtC hdenR, Nat.le_trans h2r2
      (pool_free_mono hExtC
        (nat_lin_add 2 2 2 1 M ▸ Nat.le_trans (Nat.add_le_add_left (d_true rfl) _) hfreeB) hlenCM),
    fperm% hmD, fun ok stD vr vernd mE _ hwfD hExtD hlenD => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2
    (PoolState.Extends.trans hExtB (PoolState.Extends.trans hExtC hExtD)))
  have hlenAll : stD.len ≤ st.len + arfSqrtCost bx precN := by
    unfold arfSqrtCost; dsimp only; rw [← hMdef]
    have h1 := Nat.le_trans hlenD (Nat.add_le_add (Nat.le_trans hlenCM
      (Nat.add_le_add_right hlenBS _)) h2r2)
    have h2 : 2 * M + 2 + (2 * M + 1) + (2 * M + 2) = 6 * M + 5 := by
      rw [nat_lin_add 2 2 2 1 M, nat_lin_add 4 2 3 2 M]
    rw [Nat.add_assoc st.len ((32 * M + 2) * (3 * M + 5) + 2 * M + 2), Nat.add_assoc st.len,
      Nat.add_assoc ((32 * M + 2) * (3 * M + 5)) (2 * M) 2,
      Nat.add_assoc ((32 * M + 2) * (3 * M + 5)), Nat.add_assoc ((32 * M + 2) * (3 * M + 5)),
      h2, ← Nat.add_assoc ((32 * M + 2) * (3 * M + 5))] at h1
    exact Nat.le_trans h1 (Nat.add_le_add_left (Nat.add_le_add_left (d_true rfl) _) _)
  constructor
  · intro h1 hcovRnd _ hmE; subst h1; dsimp only
    refine wp_join0 (fun mF => ∃ veSum : Option Rat, magLe (magAddOpt vernd vesq) veSum ∧
      (BiPool.At poolPtr stD ⋆ MagAt scrPtr vesq ⋆ MagAt (scrPtr + 16#64) vernd ⋆
        ArfAt stD res vr ⋆ MagAt err veSum ⋆ ST) mF) ?_ ?_; rotate_left
    · intro _ hJ; fguard
      refine wp_mag_add_at hMagAdd (fperm% hmE :
          (MagSlot err ⋆ MagAt (scrPtr + 16#64) vernd ⋆ MagAt scrPtr vesq ⋆ _) mE)
        fun veSum mF hleSum hmF => by fsteps_straight; exact hJ mF ⟨veSum, hleSum, fperm% hmF⟩
    intro _ mF ⟨veSum, hleSum, hmF⟩; dsimp only [Blocks.get_here] at hmF ⊢; have h2 := hmF
    fsep_apply [magAt_to_slot (p := scrPtr), magAt_to_slot (p := scrPtr + 16#64)] at h2
    rw [hST] at h2
    obtain ⟨hok1, hok2, hxP⟩ :=
      arf_sqrt_restore_repack (m := mF) h32Le hcap58 hExtAll hwfX (fperm% h2)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 1#64 stD vr veSum _ (Or.inr rfl) hwfD hExtAll hlenAll).1 rfl (fun q' hq _ => by
        cases hq; rw [hqEqZu]
        exact arf_sqrt_real_covers (Nat.sqrt_le zu) (Nat.lt_succ_sqrt zu) hcovRnd hesqSpec hleSum)
      (fperm% hxP)⟩
  · intro h0 hmE; subst h0; dsimp only
    refine wp_join0 (fun mF => mF = mE) ?_ ?_; rotate_left
    · intro _ hJ; fguard; fsteps_straight; exact hJ mE rfl
    intro _ mF rfl; dsimp only [Blocks.get_here]
    have h1 := hmE; fsep_apply [magAt_to_slot (p := scrPtr)] at h1; rw [hST] at h1
    obtain ⟨hok1, hok2, hxP⟩ :=
      arf_sqrt_restore_repack (m := mF) h32Le hcap58 hExtAll hwfX (fperm% h1)
    exact wp_store2_ret_and ⟨hok1, hok2,
      (hQ 0#64 stD vr vernd _ (Or.inl rfl) hwfD hExtAll hlenAll).2 rfl (fperm% hxP)⟩

private c0_subexpr_slice! sqrtMidSlice from arf_sqrt_err_body at [] cut [kLoop at [to_group,
  entry, to_jnz, jnzF, after_call "arf_sgn", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, body 0,
  to_group, entry, to_jnz, jnzF, to_jnz, jnzF, after_call "arf_bi_bitlen", to_group, body 0,
  to_group, body 0, after_call "arf_bi_shl", to_jnz, jnzF, after_call "arf_bi_bitlen",
  after_call "arf_bi_shl", to_jnz, jnzF]]

theorem arf_sqrt_err_wp (Γ : Env) (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec) (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec) (hSgn : Γ.Has "arf_sgn" arfSgnSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec) (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShl : Γ.Has "arf_bi_shl" arfBiShlSpec) (hDivMod : Γ.Has "bi_divmod" biDivModSpec)
    (hBiAdd : Γ.Has "bi_add" biAddSpec) (hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec) (hBiMul : Γ.Has "bi_mul" biMulSpec)
    (hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec) :
    ∀ xs m Q X, arfSqrtErrSpec xs m Q X → Func.wp Γ arf_sqrt_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, prec, ⟨⟩⟩ m Q X
    ⟨st, scrPtr, scrCap, bx, vx, R, hwf, hscrPos, hscrFit, hbx, ⟨hmLim, hfree, hscr⟩, hm, hQ⟩
  dsimp only [Func.wp, arf_sqrt_err]
  fsplit_wp sqrtMidSlice_eq; refine wp_let_tail fun kLoop hkLoop => ?_; unfold sqrtMidSlice
  let M := arfSqrtWorkLimbs bx prec.toNat
  have hMlim : M ≤ biOpLimbLimit / 2 := hmLim
  have hMlimFull : M ≤ biOpLimbLimit := Nat.le_trans hMlim (Nat.div_le_self _ 2)
  have hMltMax : M < biMaxLimbs := Nat.lt_of_le_of_lt hMlim (d_true rfl)
  have hfreeM : (32 * M + 2) * (3 * M + 5) + 6 * M + 8 ≤ st.freeLimbs := hfree
  have hscrM : 6 * M + 4 ≤ st.scratch.length := hscr
  have hMge : bx + 5 ≤ M := by
    unfold M arfSqrtWorkLimbs; rw [Nat.add_right_comm bx]; exact Nat.le_add_right _ _
  have hM5 : 5 ≤ M := Nat.le_trans (Nat.le_add_left 5 bx) hMge
  have hlen0 : st.len ≤ st.len + arfSqrtCost bx prec.toNat := Nat.le_add_right _ _
  obtain ⟨poolPtr, hcap58, hmU⟩ := arbCtx_unpack (fperm% hm : (ArbCtxAt ctx st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hmXu⟩ := arfAt_unpack (fperm% hmU : (ArfAt st x vx ⋆ _) m)
  have hldx0 : loadVal m i64 x = some xm := loadVal_cell64 (fperm% hmXu)
  have hldx2 : loadVal m i64 (x + 16#64) = some xsp := loadVal_cell64 (fperm% hmXu)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXu)) ?_
  -- 1. Special cases: NaN, x < 0, +inf, 0
  refine wp_join0_same (vx = .nan ∨ arfSgnVal vx < 0) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hmU hmXu
    exact wp_arf_const_mag_inf hNan hMagInf hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
        (fun _ _ _ => trivial) (fperm% hm')
  intro Jnan hJnan; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxN hxNN
  · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, fperm% hmU, ?_⟩; dsimp only
  have hsxI : (BitVec.ofInt 64 (arfSgnVal vx)).toInt = arfSgnVal vx := by
    cases vx with
    | finite q =>
      dsimp only [arfSgnVal]; by_cases h1 : q < 0; · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < q <;> simp only [h2, ↓reduceIte] <;> decide
    | posInf | negInf | nan => decide
  fbranch hsLt hsGe; · rw [hsxI] at hsLt; fsteps_straight; exact hJnan (Or.inr hsLt)
  rw [hsxI] at hsGe; fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxPI hxNPI
  · cases vx with
    | posInf =>
      clear hmU hmXu
      exact wp_arf_const_mag_inf hPosInf hMagInf hwf (fperm% hm) fun _ hm' =>
        (hQ 1#64 st .posInf none _ (Or.inr rfl) hwf (PoolState.Extends.refl st) hlen0).1 rfl
          (fun _ h => nomatch h) (fperm% hm')
    | _ => exact absurd (hxPI.symm.trans hwfX.1) (d_true rfl)
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with
    | finite q => exact ⟨q, rfl⟩ | posInf => exact absurd hwfX.1 hxNPI
    | negInf => simp [arfSgnVal] at hsGe | nan => exact absurd hwfX.1 hxNN
  obtain ⟨hxsp, z, hden, hz0', helo, hehi, rfl⟩ := hwfX
  have hwfX : ArfWord.Wf st xm xe xsp (.finite (dyadicVal z xe.toInt)) :=
    ⟨hxsp, z, hden, hz0', helo, hehi, rfl⟩
  fsteps_straight; refine wp_ld hldx0 ?_; fbranch hx0 hxNz
  · clear hmU hmXu; have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    refine wp_arf_zero_mag_zero hZero hMagZero hwf (fperm% hm) fun _ hm' =>
      (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)
        hlen0).1 rfl (fun q' hq _ => ?_) (fperm% hm')
    cases hq; rw [hz0, dyadicVal_zero_mant, cSqrt_zero_eq]
    exact ⟨Rat.le_refl,
      by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]; exact CReal.le_refl _,
      by rw [Rat.add_zero]; exact CReal.le_refl _⟩
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hzPos : 0 < z := int_pos_of_ne_not_lt hzNe fun h => by
    have := (dyadicVal_lt_zero_iff z xe.toInt).mpr h; simp [arfSgnVal, this] at hsGe
  have hbxLe : biLimbs z ≤ bx := arfLimbsLe_extract hbx hldx0 hden
  let xCells := cell64 x xm ⋆ cell64 (x + 8#64) xe ⋆ cell64 (x + 16#64) xsp
  -- 2. Clamp `prec'`, allocate 2 scratch `mag` slots (`esq`, `ernd`)
  fjoin_vars (inv := fun prec' m1 => m = m1 ∧ prec'.toNat = max 1 prec.toNat); rotate_left
  · fbranch hp0 hpNz
    · fsteps_straight; exact hJ 1#64 m ⟨rfl, by rw [bv64_eq_zero_toNat hp0]; decide⟩
    · fsteps_straight; exact hJ prec m ⟨rfl, (Nat.max_eq_right (bv64_ne_zero_toNat_pos hpNz)).symm⟩
  rintro ⟨rfl, hprecEq⟩; fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXu)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXu)) ?_; fsteps_straight
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ xCells ⋆ R)
    (by dsimp only [xCells]; fperm hmXu)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (d_true rfl) (d_true rfl)
    (d_true rfl) ht0 fun p1 ok1 m1 h1T h1F ht1 =>
    allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (d_true rfl) (d_true rfl)
      (d_true rfl) ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) (fun _ _ => by
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨h1, h2, hctx⟩ := arbCtx_restore_hdr (m := m2) hcap58 (fperm% hmF)
    exact wp_store2_ret_and ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf
      (PoolState.Extends.refl st) hlen0).2 rfl (fperm% (arfAt_pack (m := storeMem (storeMem m2
        i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) (BitVec.ofNat 64 scrCap))
        (ArfWord.Wf.mono (PoolState.Extends.refl st) hwfX)
        (by dsimp only [xCells] at hctx; fperm hctx)))⟩) fun _ hJaf => ?_
  fbranch hp10 hp1Nz
  · fsteps_straight; exact hJaf (by cases ok2; rfl; exact absurd hp10 (h1T (h2T rfl).1).2.2)
  fbranch hp20 hp2Nz
  · fsteps_straight; exact hJaf (by cases ok2; rfl; exact absurd hp20 (h2T rfl).2.2)
  have hok2T : ok2 = true := alloc2_ok_true hp1Nz hp2Nz h1F h2F
  obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T; obtain ⟨_, hp1Eq, _⟩ := h1T hok1T
  obtain ⟨u2, h32Le, hu2Eq, hm2⟩ := ht2; have hu2 : u2 = 32 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add] at hp2Eq; subst hu2; rcases hp1Eq.symm with rfl; subst hp2Eq
  let esqP := scrPtr; let erndP := scrPtr + 16#64
  have ⟨hx2_0, hx2_1, _⟩ := loadVal_cell3 (fperm% hm2 : (xCells ⋆ _) m2)
  obtain ⟨ST, hST⟩ : ∃ ST : Mem 64 → Prop, ST = (cell64 ctx poolPtr ⋆
    cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
    region (scrPtr + 32#64) (scrCap - 32) ⋆ xCells ⋆ R) := ⟨_, rfl⟩
  have hmSlots : (BiPool.At poolPtr st ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆
      ArfSlot res ⋆ MagSlot err ⋆ ST) m2 := by
    rw [region_split (a := scrPtr) (n1 := 16) (n2 := 16) (d_true rfl)] at hm2
    have h1 := sep_mono (P' := MagSlot esqP) (fun _ h => region16_to_magSlot h)
      (fperm% hm2 : (region esqP 16 ⋆ _) m2)
    have h2 := sep_mono (P' := MagSlot erndP) (fun _ h => region16_to_magSlot h)
      (fperm% h1 : (region erndP 16 ⋆ _) m2)
    rw [hST]; dsimp only [esqP, erndP]; fperm h2
  clear hm hmU hmXu hm2
  refine wp_ld hx2_0 ?_; fsteps_straight; refine wp_ld hx2_1 ?_; clear hx2_0 hx2_1
  -- 3. Scale `u = z * 2^sh` with `xe - sh` even, `re = (xe - sh) / 2`, `s0 = 2^((bl(u)+1)/2)`
  refine wp_bi_bitlen_k hBitlen hwf hden (fperm% hmSlots) ?_
  rw [wp_let_add_eq, wp_let_mul_eq]; dsimp only [lift2, Arg.val]
  obtain ⟨hpDivEq, hneedI, hbxI, hneedLtI⟩ := arf_sqrt_need_bounds hprecEq hMlim hbxLe
  fjoin_vars (inv := fun sh0 ml =>
    m2 = ml ∧ 0 ≤ sh0.toInt ∧ sh0.toInt ≤ 2 * (prec'.toNat + 2 : Int)); rotate_left
  · fbranch hgt hle
    · rw [hneedI, hbxI] at hgt
      have hsubI : ((2 : BitVec 64) * (prec' + 2) - BitVec.ofNat 64 (natBitLen z.natAbs)).toInt =
          2 * (prec'.toNat + 2 : Int) - (natBitLen z.natAbs : Int) := by
        rw [bv64_toInt_sub_small
          (by rw [hneedI, hbxI]
              exact Int.le_trans (d_true rfl) (Int.le_of_lt (Int.sub_pos.mpr hgt)))
          (by rw [hneedI, hbxI]
              exact Int.lt_of_le_of_lt (Int.sub_le_self _ (Int.natCast_nonneg _))
                (Int.lt_trans hneedLtI (d_true rfl))), hneedI, hbxI]
      fsteps_straight; exact hJ _ m2 ⟨rfl, hsubI ▸ Int.le_of_lt (Int.sub_pos.mpr hgt),
        hsubI ▸ Int.sub_le_self _ (Int.natCast_nonneg _)⟩
    · fsteps_straight; exact hJ 0#64 m2 ⟨rfl, by rw [bv64_zero_toInt]; exact Int.le_refl 0,
        by rw [bv64_zero_toInt]
           exact Int.mul_nonneg (d_true rfl) (Int.add_nonneg (Int.natCast_nonneg _) (d_true rfl))⟩
  rintro ⟨rfl, hsh0Ge, hsh0Le⟩
  have hsh0Lt32 : sh0.toInt < 2 ^ 32 := Int.lt_of_le_of_lt hsh0Le hneedLtI
  fjoin_vars (inv := fun sh ml => m2 = ml ∧ 0 ≤ sh.toInt ∧
    sh.toInt ≤ 2 * (prec'.toNat + 2 : Int) + 1 ∧ (xe - sh) &&& 1#64 = 0#64); rotate_left
  · fbranch hodd hev
    · have h1I : (1#64 : BitVec 64).toInt = 1 := d_true rfl
      have hsh1I : (sh0 + 1#64).toInt = sh0.toInt + 1 := by
        rw [bv64_toInt_add_small
          (Int.le_trans (d_true rfl) (Int.add_nonneg hsh0Ge (h1I ▸ d_true rfl)))
          (Int.lt_trans (Int.add_lt_add_of_lt_of_le hsh0Lt32 (h1I ▸ Int.le_refl 1)) (d_true rfl)),
          h1I]
      fsteps_straight; exact hJ _ m2 ⟨rfl, hsh1I ▸ Int.add_nonneg hsh0Ge (d_true rfl),
        hsh1I ▸ Int.add_le_add_right hsh0Le 1, bv64_sub_add1_even hodd⟩
    · fsteps_straight; exact hJ sh0 m2 ⟨rfl, hsh0Ge,
        Int.le_trans hsh0Le (Int.le_add_of_nonneg_right (d_true rfl)), hev⟩
  rintro ⟨rfl, hshGe, hshLe, heven⟩
  have hshToI : (sh.toNat : Int) = sh.toInt := bv64_toNat_of_toInt_nn hshGe
  have hshLeN : sh.toNat ≤ 2 * (prec'.toNat + 2) + 1 := Int.ofNat_le.mp (by
    rw [hshToI, Int.natCast_add, Int.natCast_mul, Int.natCast_add]; exact hshLe)
  have hshLt33 : sh.toInt < 2 ^ 33 :=
    Int.lt_of_le_of_lt hshLe (Int.lt_trans (Int.add_lt_add_right hneedLtI 1) (d_true rfl))
  have hxeSubI : (xe - sh).toInt = xe.toInt - sh.toInt := bv64_toInt_sub_small
    (Int.le_trans (d_true rfl) (Int.sub_le_sub helo (Int.le_of_lt hshLt33)))
    (Int.lt_of_le_of_lt (Int.sub_le_self _ hshGe) (Int.lt_of_le_of_lt hehi (d_true rfl)))
  have hre2 : 2 * ((xe - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))).toInt =
      xe.toInt - (sh.toNat : Int) := by
    rw [bv64_sext32_2, hshToI, ← hxeSubI]; exact bv64_sdiv2_even (a := xe - sh)
      ⟨hxeSubI ▸ Int.le_trans (d_true rfl) (Int.sub_le_sub helo (Int.le_of_lt hshLt33)),
       hxeSubI ▸ Int.le_trans (Int.sub_le_self _ hshGe) (Int.le_trans hehi (d_true rfl))⟩ heven
  let reBv := (xe - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))
  rw [wp_let_sub_eq, wp_let_sext_eq]; dsimp only [lift2, Arg.val]
  rw [wp_let_sdiv_eq]; refine ⟨bv64_sdivDefined_two (xe - sh), ?_⟩; dsimp only [Arg.val]
  obtain ⟨hnoutU, hukBounds⟩ := arf_sqrt_u_k_bounds rfl hM5 hMlim hpDivEq hbxLe hshLeN
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z, _, hwf, hden, fun _ _ _ _ =>
      ⟨Nat.lt_of_le_of_lt (Nat.le_trans hnoutU (Nat.sub_le M 2)) hMltMax,
        Nat.le_trans (Nat.add_le_add_right hnoutU 1)
          (Nat.le_trans (Nat.add_le_add_right (Nat.sub_le M 2) 1)
            (Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_mul_of_pos_left M (d_true rfl))
              (Nat.le_add_left _ _)) (d_true rfl)) hfreeM))⟩,
    fperm% hmSlots, fun u st1 m3 hwf1 hExt1 hlen1 _ _ huSpec hm3 => ?_⟩
  dsimp only; fbranch hu0 huNz'
  · obtain ⟨hok1, hok2, hxP⟩ := arf_sqrt_restore_repack (m := m3)
      (P := ArfSlot res ⋆ MagSlot err ⋆ R) h32Le hcap58 hExt1 hwfX
      (by rw [hST] at hm3; dsimp only [esqP, erndP, xCells] at hm3; fperm hm3)
    have huEqOom : u = biOom := hu0; simp only [huEqOom, ↓reduceIte, Nat.add_zero] at hlen1
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st1 .nan none _ (Or.inl rfl) hwf1 hExt1
      (Nat.le_trans hlen1 hlen0)).2 rfl (fperm% hxP)⟩
  have huNeOom : u ≠ biOom := huNz'; simp only [huNeOom, ↓reduceIte] at hlen1
  have hdenU := huSpec.resolve_left huNz'; let zu : Nat := z.natAbs * 2 ^ sh.toNat
  have hzuEq : (zu : Int) = z * ((2 ^ sh.toNat : Nat) : Int) := by
    dsimp only [zu]; rw [Int.natCast_mul, Int.natAbs_of_nonneg (Int.le_of_lt hzPos)]
  have hzuPos : 1 ≤ zu := Nat.mul_pos (Int.natAbs_pos.mpr hzNe) (Nat.two_pow_pos _)
  have hlimU2 : biLimbs (zu : Int) ≤ M - 2 := by
    rw [hzuEq]; exact Nat.le_trans (biLimbs_mul_two_pow_le z sh.toNat) hnoutU
  have hlimU : biLimbs (zu : Int) ≤ M := Nat.le_trans hlimU2 (Nat.sub_le M 2)
  have hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt) := by
    rw [hzuEq, hre2]; exact (dyadicVal_shift_int z sh.toNat xe.toInt).symm
  refine wp_bi_bitlen_k hBitlen hwf1 hdenU (fperm% hm3) ?_
  rw [wp_let_add_eq, wp_let_lshr_eq]; dsimp only [lift2, Arg.val]
  obtain ⟨hbuLt64, hkLe32M, hnoutS⟩ := hukBounds zu hlimU2
  have hkN : ((BitVec.ofNat 64 (natBitLen (z * ((2 ^ sh.toNat : Nat) : Int)).natAbs) +
      (1 : BitVec 64)) >>> ((1 : BitVec 64).toNat % 64)).toNat = (natBitLen zu + 1) / 2 := by
    have habs : (z * ((2 ^ sh.toNat : Nat) : Int)).natAbs = zu := by rw [← hzuEq]; rfl
    rw [habs, show ((1 : BitVec 64).toNat % 64) = 1 from rfl, bv64_shr_toNat_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans hbuLt64 (d_true rfl)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hbuLt64 1) (d_true rfl))]
  let k := (natBitLen zu + 1) / 2
  have hlen1M : st1.len ≤ st.len + (M + 1) := Nat.le_trans hlen1
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_trans hnoutU (Nat.sub_le M 2)) 1) _)
  refine wp_call_spec hShl ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, 1, _, hwf1, BigInt.Denotes.one st1, fun _ _ _ _ =>
      ⟨hkN.symm ▸ Nat.lt_of_le_of_lt hnoutS hMltMax, hkN.symm ▸ Nat.le_trans
        (Nat.add_le_add_right hnoutS 1) (pool_free_mono hExt1 (Nat.le_trans
          ((by rw [Nat.two_mul]; ac_rfl : M + 1 + (M + 1) = 2 * M + 2) ▸
            Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl))
              (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)) hfreeM) hlen1M)⟩,
    fperm% hm3, fun s0H st2 m4 hwf2 hExt2 hlen2 _ _ hs0Spec hm4 => ?_⟩
  dsimp only; fbranch hs00 hs0Nz
  · obtain ⟨hok1, hok2, hxP⟩ := arf_sqrt_restore_repack (m := m4)
      (P := ArfSlot res ⋆ MagSlot err ⋆ R) h32Le hcap58
      (PoolState.Extends.trans hExt1 hExt2) hwfX
      (by rw [hST] at hm4; dsimp only [esqP, erndP, xCells] at hm4; fperm hm4)
    have hs0EqOom : s0H = biOom := hs00; simp only [hs0EqOom, ↓reduceIte, Nat.add_zero] at hlen2
    exact wp_store2_ret_and ⟨hok1, hok2, (hQ 0#64 st2 .nan none _ (Or.inl rfl) hwf2
      (PoolState.Extends.trans hExt1 hExt2) (by
        change st2.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 6 * M + 8)
        exact Nat.le_trans hlen2 (Nat.le_trans hlen1M (Nat.add_le_add_left
          (Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left M (d_true rfl)) (d_true rfl))
            (by rw [Nat.add_assoc]; exact Nat.le_add_left _ _)) _)))).2 rfl (fperm% hxP)⟩
  have hs0NeOom : s0H ≠ biOom := hs0Nz; simp only [hs0NeOom, ↓reduceIte] at hlen2
  have hdenS0 := hs0Spec.resolve_left hs0Nz; rw [hkN, Int.one_mul] at hdenS0
  have hlen2B : st2.len ≤ st.len + 2 * M + 2 := by
    rw [hkN] at hlen2
    have h1 := Nat.le_trans hlen2 (Nat.add_le_add hlen1M (Nat.add_le_add_right hnoutS 1))
    have heq : st.len + (M + 1) + (M + 1) = st.len + 2 * M + 2 := by rw [Nat.two_mul]; ac_rfl
    rwa [heq] at h1
  obtain ⟨hs0Pos, hrLeS0, hblDiff0⟩ := newton_sqrt_init_bounds hzuPos; let r := Nat.sqrt zu
  -- 4. Newton iteration loop -> `s = Nat.sqrt zu`, then residual check + final round
  rw [← hkLoop]
  let LpSt := PoolState × BitVec 64 × Nat; let BrkSt := PoolState × BitVec 64
  let lpInv : LpSt → Mem 64 → Prop := fun a ml =>
    a.1.Wf ∧ st2.Extends a.1 ∧ BigInt.Denotes a.1 a.2.1 (a.2.2 : Int) ∧ 1 ≤ a.2.2 ∧ r ≤ a.2.2 ∧
    a.2.2 ≤ 2 ^ k ∧
    a.1.len + (natBitLen (a.2.2 - r) + 1) * (3 * M + 5) ≤ st2.len + (k + 1) * (3 * M + 5) ∧
    (BiPool.At poolPtr a.1 ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ ST) ml
  let brkInv : BrkSt → Mem 64 → Prop := fun b ml =>
    b.1.Wf ∧ st2.Extends b.1 ∧ BigInt.Denotes b.1 b.2 (r : Int) ∧
    b.1.len ≤ st2.len + (k + 1) * (3 * M + 5) ∧
    (BiPool.At poolPtr b.1 ⋆ MagSlot esqP ⋆ MagSlot erndP ⋆ ArfSlot res ⋆ MagSlot err ⋆ ST) ml
  refine wp_while_break_state (projBrk := fun b : BrkSt => (b.2, ())) (BrkPost := brkInv)
    (projLp := fun a : LpSt => (a.2.1, ())) (μ := fun a : LpSt => natBitLen (a.2.2 - r))
    (Inv := lpInv) ?_ ?_ ?_
  · rintro _ ⟨stB, sH⟩ mB ⟨hwfB, hExtB, hdenR, hlenB, hmB⟩; dsimp only [Blocks.get_here]
    have hrLim : biLimbs (r : Int) ≤ M :=
      Nat.le_trans (biLimbs_le_of_natAbs_le (b := ((2 ^ k : Nat) : Int)) (by simpa using hrLeS0))
        (by simpa [k] using Nat.le_trans (biLimbs_mul_two_pow_le 1 k) hnoutS)
    exact arf_sqrt_finish_wp hBiMul hBiCmp hMagZero hMagUi2Exp hRound hMagAdd
      h32Le hcap58 hwfB hExt1 hExt2 hExtB (by rwa [hzuEq]) hdenR rfl hMlim hfreeM hscrM
      hrLim hkLe32M hlen2B hlenB hwfX hqEqZu
      (by rw [hST] at hmB; dsimp only [esqP, erndP, xCells] at hmB; fperm hmB) hQ
  · rintro _ _ ⟨stL, sH, zs⟩ ml hBrk hBack ⟨hwfL, hExtL, hdenS, hzsPos, hrLeZs, hzsLe, hlenL, hml⟩
    dsimp only [Blocks.get_here]
    rw [wp_jnz]; simp only [Arg.val]; refine ⟨fun _ => ?_, fun hf => by cases hf⟩
    have hsLim : biLimbs (zs : Int) ≤ M :=
      Nat.le_trans (biLimbs_le_of_natAbs_le (b := ((2 ^ k : Nat) : Int)) (by simpa using hzsLe))
        (by simpa [k] using Nat.le_trans (biLimbs_mul_two_pow_le 1 k) hnoutS)
    have hstepMul : 3 * M + 5 ≤ (natBitLen (zs - r) + 1) * (3 * M + 5) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hlenLS : stL.len + (3 * M + 5) ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) := by
      have h2 := Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hstepMul stL.len) hlenL)
        (Nat.add_le_add hlen2B (Nat.mul_le_mul_right (3 * M + 5)
          (Nat.le_trans (Nat.add_le_add_right hkLe32M 1) (Nat.le_succ _))))
      have heq : st.len + 2 * M + 2 + (32 * M + 2) * (3 * M + 5) =
          st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2) := by ac_rfl
      rwa [heq] at h2
    have hfreeL : 3 * M + 5 ≤ stL.freeLimbs := by
      unfold PoolState.freeLimbs at hfreeM ⊢; rw [hExtL.2.2.1, hExt2.2.2.1, hExt1.2.2.1]
      have hstep : 3 * M + 5 ≤ (32 * M + 2) * (3 * M + 5) + 2 * M + 2 :=
        Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left (3 * M + 5) (Nat.succ_pos (32 * M + 1)))
          (Nat.le_add_right _ _)) (Nat.le_add_right _ 2)
      have h1 : stL.len ≤ st.len + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2 - (3 * M + 5)) := by
        rw [← Nat.add_sub_assoc hstep]; exact Nat.le_sub_of_add_le hlenLS
      have h2 : (3 * M + 5) + ((32 * M + 2) * (3 * M + 5) + 2 * M + 2 - (3 * M + 5)) ≤
          (32 * M + 2) * (3 * M + 5) + 6 * M + 8 := by
        rw [Nat.add_sub_of_le hstep]
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right M (d_true rfl)) _)
          (d_true rfl)
      exact nat_le_sub_step (Nat.le_trans h2 hfreeM) h1
    have hscrL : 6 * M + 4 ≤ stL.scratch.length := by
      rw [hExtL.2.2.2.1, hExt2.2.2.2.1, hExt1.2.2.2.1]; exact hscrM
    have hdenUL : BigInt.Denotes stL u (zu : Int) := by
      rw [hzuEq]; exact BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExtL) hdenU
    have h0eq : (0 : BitVec 64) = 0#64 := rfl
    refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stL, (zu : Int), (zs : Int), 0#64, _, hwfL, hdenUL, hdenS,
      Nat.le_trans hlimU hMlimFull, Nat.le_trans hsLim hMlimFull,
      Nat.le_trans (by
          have h1 := Nat.add_le_add_right (Nat.add_le_add hlimU hsLim) 2; rw [← Nat.two_mul] at h1
          exact Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right M (d_true rfl))
            (d_true rfl : 2 ≤ 5))) hfreeL,
      Nat.le_trans (nat_div_6m4 hlimU hsLim) hscrL,
      by unfold optCell64; simp only [h0eq, ↓reduceIte]; fperm hml,
      fun h0 => False.elim (Nat.ne_of_gt hzsPos (Int.ofNat.inj h0)),
      fun _ qH _ stL1 mL1 hwfL1 hExtL1 hlenL1 hqNz hdenQ _ hmL1 => ?_⟩
    dsimp only; simp only [optCell64, h0eq, ↓reduceIte] at hlenL1 hmL1
    fbranch h0 _h; · exact absurd h0 hqNz
    have hqLim : biLimbs ((zu / zs : Nat) : Int) ≤ M :=
      Nat.le_trans (biLimbs_ediv_le (zu : Int) (zs : Int)
        (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hzsPos))) hlimU
    have hlenL1M : stL1.len ≤ stL.len + (M + 1) := Nat.le_trans hlenL1
      (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_right (Nat.add_le_add_left hlimU _) 1)
    have hmaxSQ : max (biLimbs (zs : Int)) (biLimbs ((zu / zs : Nat) : Int)) ≤ M :=
      Nat.max_le.mpr ⟨hsLim, hqLim⟩
    refine wp_call_spec hBiAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨stL1, (zs : Int), ((zu / zs : Nat) : Int), _, hwfL1,
      BigInt.Denotes.mono hExtL1 hdenS, hdenQ,
      Nat.le_trans hsLim hMlimFull, Nat.le_trans hqLim hMlimFull,
      Nat.le_trans (Nat.add_le_add_right hmaxSQ 2) (pool_free_mono hExtL1 (Nat.le_trans
        ((by rw [Nat.two_mul, show (3 : Nat) = 2 + 1 from rfl]; ac_rfl :
          M + 2 + (M + 1) = 2 * M + 3) ▸ nat_lin_le (d_true rfl) (d_true rfl)) hfreeL) hlenL1M),
      by rw [hExtL1.2.2.2.1]
         have h1 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hsLim hqLim) hmaxSQ) 1
         exact Nat.le_trans ((by rw [← Nat.two_mul, ← Nat.succ_mul] : M + M + M + 1 = 3 * M + 1) ▸
           h1) (Nat.le_trans (nat_lin_le (d_true rfl) (d_true rfl)) hscrL),
      fperm% hmL1, fun sumH stL2 mL2 hwfL2 hExtL2 hlenL2 hsumNz hdenSum hmL2 => ?_⟩
    dsimp only; fbranch h0 _h; · exact absurd h0 hsumNz
    have hsumLim : biLimbs ((zs : Int) + ((zu / zs : Nat) : Int)) ≤ M + 1 :=
      Nat.le_trans (biLimbs_add_le _ _) (Nat.add_le_add_right hmaxSQ 1)
    have hlenL2M : stL2.len ≤ stL.len + (2 * M + 3) :=
      (by rw [Nat.two_mul, show (3 : Nat) = 1 + 2 from rfl]; ac_rfl :
        stL.len + (M + 1) + M + 2 = stL.len + (2 * M + 3)) ▸
      Nat.le_trans hlenL2 (Nat.add_le_add_right (Nat.add_le_add hlenL1M hmaxSQ) 2)
    refine wp_call_spec hShr ?_; dsimp only [vals, Arg.val]
    refine ⟨stL2, (zs : Int) + ((zu / zs : Nat) : Int), _, hwfL2, hdenSum,
      fun _ _ _ => Nat.le_trans (Nat.add_le_add_right hsumLim 1) (pool_free_mono
        (PoolState.Extends.trans hExtL1 hExtL2) (nat_m1_2m3 M ▸ hfreeL) hlenL2M),
      fperm% hmL2, fun nxtH _ stL3 mL3 hwfL3 hExtL3 hlenL3 hnonOomN hnxtSpec hmL3 => ?_⟩
    dsimp only
    have hsumPos : (0 : Int) < (zs : Int) + ((zu / zs : Nat) : Int) :=
      Int.add_pos_of_pos_of_nonneg (Int.ofNat_lt.mpr hzsPos) (Int.natCast_nonneg _)
    have hnxtNz : nxtH ≠ 0#64 := hnonOomN (Int.ne_of_gt hsumPos) (d_true rfl)
      (by rw [hExtL2.2.2.2.1, hExtL1.2.2.2.1]
          have h1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsumLim) 1
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc] at h1
          exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right M (d_true rfl))
            (d_true rfl)) hscrL))
    fbranch h0 _h; · exact absurd h0 hnxtNz
    obtain ⟨znxt, hdenNxt, _, _, _, htdEq, _, _⟩ := hnxtSpec.resolve_left hnxtNz
    have hznxtEq : znxt = (((zs + zu / zs) / 2 : Nat) : Int) := by
      have h1 := htdEq rfl
      rwa [show ((2 ^ (1 : BitVec 64).toNat : Nat) : Int) = 2 by decide,
        Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hsumPos), ← Int.natCast_add] at h1
    rw [hznxtEq] at hdenNxt
    have hstepLen : stL3.len ≤ stL.len + (3 * M + 5) := by
      have hnxtNeOom : nxtH ≠ biOom := hnxtNz; simp only [hnxtNeOom, ↓reduceIte] at hlenL3
      have h1 := Nat.le_trans hlenL3 (Nat.add_le_add hlenL2M (Nat.add_le_add_right hsumLim 1))
      rwa [Nat.add_assoc stL.len, Nat.add_comm (2 * M + 3), nat_m1_2m3] at h1
    have hExtStep := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExtL1
      (PoolState.Extends.trans hExtL2 hExtL3))
    have hExtS := PoolState.Extends.trans hExtL1 (PoolState.Extends.trans hExtL2 hExtL3)
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stL3, (((zs + zu / zs) / 2 : Nat) : Int), (zs : Int), _, hwfL3, hdenNxt,
      BigInt.Denotes.mono hExtS hdenS, fperm% hmL3, ?_⟩; dsimp only
    obtain ⟨hrLeNxt, hltStep, hgeStep⟩ := newton_sqrt_step hzuPos hzsPos
    fbranch hge hlt
    · have hgeN : zs ≤ (zs + zu / zs) / 2 := Decidable.byContradiction fun h => by
        have h1 := (bv_slt_true_iff _ _).mp
          ((cmpInt64_lt_zero_iff_kit (((zs + zu / zs) / 2 : Nat) : Int) (zs : Int)).mpr
            (Int.ofNat_lt.mpr (Nat.not_le.mp h)))
        rw [bv64_zero_toInt] at h1; exact Int.not_lt.mpr hge h1
      fsteps_straight; refine hBrk ⟨stL3, sH⟩ mL3 ⟨hwfL3, hExtStep, by
        dsimp only [r]; rw [← hgeStep hgeN hrLeZs]; exact BigInt.Denotes.mono hExtS hdenS,
        Nat.le_trans hstepLen (Nat.le_trans (Nat.add_le_add_left hstepMul stL.len) hlenL),
        fperm% hmL3⟩
    · have hltN : (zs + zu / zs) / 2 < zs := Int.ofNat_lt.mp (cmpInt64_toInt_lt_zero hlt)
      obtain ⟨_, _, hblDec⟩ := hltStep hltN
      have hrPos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by
        have h := Nat.lt_succ_sqrt zu; rw [show zu.sqrt = 0 from h0] at h
        exact Nat.not_le.mpr h hzuPos
      fsteps_straight; refine hBack ⟨stL3, nxtH, (zs + zu / zs) / 2⟩ mL3 hblDec
        ⟨hwfL3, hExtStep, hdenNxt, Nat.le_trans hrPos hrLeNxt, hrLeNxt,
          Nat.le_trans (Nat.le_of_lt hltN) hzsLe, nat_newton_budget_dec hblDec hstepLen hlenL,
         fperm% hmL3⟩
  · intro _ _ _ hL; fsteps_straight
    exact hL ⟨st2, s0H, 2 ^ k⟩ m4 ⟨hwf2, PoolState.Extends.refl st2, hdenS0, hs0Pos,
      hrLeS0, Nat.le_refl _, by
        dsimp only [r, k]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right (3 * M + 5)
          (Nat.add_le_add_right hblDiff0 1)) st2.len,
      fperm% hm4⟩

/-! ## 6. Closed Whole-Module Soundness (`flintArfMod_ok`, `106` Fns, `#assert_std3`) -/

private theorem flintMag_allFns_wf_arf : AllFns Fn.Wf flintMag_fns :=
  ⟨mag_zero_wf, mag_one_wf, mag_inf_wf, mag_is_zero_wf, mag_is_inf_wf, mag_is_finite_wf,
    mag_set_wf, mag_norm_u64_up_wf, mag_norm_u64_down_wf, mag_set_ui_wf, mag_set_ui_2exp_si_wf,
    mag_set_ui_lower_wf, mag_cmp_wf, mag_max_wf, mag_min_wf, mag_mul_2exp_si_wf, mag_add_raw_wf,
    mag_add_wf, mag_add_ui_2exp_si_wf, mag_sub_lower_raw_wf, mag_sub_lower_wf, mag_mul_raw_wf,
    mag_mul_wf, mag_div_raw_wf, mag_div_wf, mag_isqrt_ceil_wf, mag_sqrt_wf, mag_pow_ui_raw_wf,
    mag_pow_ui_wf, mag_geom_series_wf, trivial⟩
private theorem flintArf_local_wf : AllFns Fn.Wf flintArf_fns :=
  ⟨arb_ctx_alloc_wf, arf_bi_bitlen_wf, arf_bi_top64_wf, arf_bi_shl_wf, arf_bi_shr_rnd_wf,
    arf_zero_wf, arf_one_wf, arf_pos_inf_wf, arf_neg_inf_wf, arf_nan_wf, arf_is_zero_wf,
    arf_is_finite_wf, arf_is_nan_wf, arf_sgn_wf, arf_set_wf, arf_neg_wf, arf_abs_wf,
    arf_set_si_wf, arf_set_fmpz_wf, arf_set_fmpz_2exp_wf, arf_set_round_fmpz_err_wf, arf_cmp_wf,
    arf_get_mag_wf, arf_get_mag_lower_wf, arf_cmp_abs_mag_wf, arf_get_si_floor_wf,
    arf_add_err_wf, arf_sub_err_wf, arf_mul_err_wf, arf_div_err_wf, arf_set_fmpq_err_wf,
    arf_sqrt_err_wf, trivial⟩
private theorem flintArfMod_allFns_wf : AllFns Fn.Wf flintArfMod.fns :=
  AllFns.append (AllFns.append bigNumMod_allFns_wf flintMag_allFns_wf_arf) flintArf_local_wf
private theorem flintArfMod_checkAcyclicTrie : flintArfMod.checkAcyclicTrie = true := by
  t_kernel_rfl
private theorem flintArfSpecs_names :
    (bigNumSpecs ++ flintMagSpecs ++ flintArfSpecs).map SpecEntry.name =
      flintArfMod.fns.map Fn.name := rfl
private theorem has_mag_at {Γ : Env} (hSat : Γ.Sat flintMagSpecs) (i : Nat) {n : String}
    {as bs : List Ty} {S : Spec as bs} (hg : flintMagSpecs[i]? = some ⟨n, as, bs, S, true⟩)
    (hx : Spec.XFree S) : Γ.Has n S :=
  hSat.has (e := ⟨n, as, bs, S, true⟩) (List.mem_of_getElem? hg) hx
private theorem has_arf_at {Γ : Env} (hSat : Γ.Sat flintArfSpecs) (i : Nat) {n : String}
    {as bs : List Ty} {S : Spec as bs} (hg : flintArfSpecs[i]? = some ⟨n, as, bs, S, false⟩) :
    Γ.Has n S :=
  hSat.has_of_noExit_false (e := ⟨n, as, bs, S, false⟩) (List.mem_of_getElem? hg) rfl
private theorem flintMagSegCert : SegCert [] flintMag_fns flintMagSpecs := by
  intro Γ _ hSat
  have hZero : Γ.Has "mag_zero" magZeroSpec := has_mag_at hSat 0 rfl (by xfree)
  have hOne : Γ.Has "mag_one" magOneSpec := has_mag_at hSat 1 rfl (by xfree)
  have hInf : Γ.Has "mag_inf" magInfSpec := has_mag_at hSat 2 rfl (by xfree)
  have hNormUp : Γ.Has "mag_norm_u64_up" magNormU64UpSpec := has_mag_at hSat 7 rfl (by xfree)
  have hNormDown : Γ.Has "mag_norm_u64_down" magNormU64DownSpec := has_mag_at hSat 8 rfl (by xfree)
  have hAddRaw : Γ.Has "mag_add_raw" magAddRawSpec := has_mag_at hSat 16 rfl (by xfree)
  have hSubRaw : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec := has_mag_at hSat 19 rfl (by xfree)
  have hMulRaw : Γ.Has "mag_mul_raw" magMulRawSpec := has_mag_at hSat 21 rfl (by xfree)
  have hDivRaw : Γ.Has "mag_div_raw" magDivRawSpec := has_mag_at hSat 23 rfl (by xfree)
  have hPowRaw : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec := has_mag_at hSat 27 rfl (by xfree)
  exact ⟨.of (mag_zero_wp Γ), .of (mag_one_wp Γ), .of (mag_inf_wp Γ), .of (mag_is_zero_wp Γ),
    .of (mag_is_inf_wp Γ), .of (mag_is_finite_wp Γ), .of (mag_set_wp Γ),
    .of (mag_norm_u64_up_wp Γ hZero hInf), .of (mag_norm_u64_down_wp Γ hZero),
    .of (mag_set_ui_wp Γ hNormUp), .of (mag_set_ui_2exp_si_wp Γ hZero hInf hNormUp),
    .of (mag_set_ui_lower_wp Γ hNormDown), .of (mag_cmp_wp Γ),
    .of (mag_max_wp Γ (has_mag_at hSat 12 rfl (by xfree)) (has_mag_at hSat 6 rfl (by xfree))),
    .of (mag_min_wp Γ (has_mag_at hSat 12 rfl (by xfree)) (has_mag_at hSat 6 rfl (by xfree))),
    .of (mag_mul_2exp_si_wp Γ hZero hInf),
    .of (mag_add_raw_wp Γ hInf hNormUp), .of (mag_add_wp Γ hAddRaw),
    .of (mag_add_ui_2exp_si_wp Γ (has_mag_at hSat 10 rfl (by xfree)) hAddRaw),
    .of (mag_sub_lower_raw_wp Γ hZero hInf hNormDown), .of (mag_sub_lower_wp Γ hSubRaw),
    .of (mag_mul_raw_wp Γ hZero hInf hNormUp), .of (mag_mul_wp Γ hMulRaw),
    .of (mag_div_raw_wp Γ hZero hInf hNormUp), .of (mag_div_wp Γ hDivRaw),
    .of (mag_isqrt_ceil_wp Γ),
    .of (mag_sqrt_wp Γ hZero hInf (has_mag_at hSat 25 rfl (by xfree)) hNormUp),
    .of (mag_pow_ui_raw_wp Γ hZero hOne hInf hMulRaw), .of (mag_pow_ui_wp Γ hPowRaw),
    .of (mag_geom_series_wp Γ hZero hOne hInf hSubRaw hPowRaw hDivRaw), trivial⟩

/-- Closed whole-module FrameCalc soundness for all `106` functions in `flintArfMod`
(`44` `Std.BigNum` + `30` `Mag` + `32` `Arf`, `<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintArfMod_ok : ModuleOk flintArfEnv flintArfMod := by
  refine ModuleOk.ofCanonicalTrie flintArfMod_checkAcyclicTrie flintArfMod_allFns_wf
    flintArfSpecs_names (fun Γ hSat => ?_)
  have hBnSat : Γ.Sat bigNumSpecs := (hSat.left).left
  have hMagSat : Γ.Sat flintMagSpecs := (hSat.left).right
  have hArfSat : Γ.Sat flintArfSpecs := hSat.right; have hBiSat := sat_biSpecs_of_bigNumSpecs hBnSat
  have hIsNeg := has_bi_is_neg hBiSat; have hLimbLen := has_bi_limb_len hBiSat
  have hUnpack := has_bi_unpack_mag hBiSat; have hPack := has_bi_pack_limbs hBiSat
  have hFromI64 := has_bi_from_i64 hBiSat; have hBiCmp := has_bi_cmp hBiSat
  have hBiNeg := has_bi_neg hBiSat; have hBiAdd := has_bi_add hBiSat
  have hBiMul := has_bi_mul hBiSat; have hDivMod := has_bi_divmod hBiSat
  have hMagZero : Γ.Has "mag_zero" magZeroSpec := has_mag_at hMagSat 0 rfl (by xfree)
  have hMagInf : Γ.Has "mag_inf" magInfSpec := has_mag_at hMagSat 2 rfl (by xfree)
  have hMagAdd : Γ.Has "mag_add" magAddSpec := has_mag_at hMagSat 17 rfl (by xfree)
  have hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec := has_arf_at hArfSat 0 rfl
  have hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec := has_arf_at hArfSat 1 rfl
  have hTop64 : Γ.Has "arf_bi_top64" arfBiTop64Spec := has_arf_at hArfSat 2 rfl
  have hShl : Γ.Has "arf_bi_shl" arfBiShlSpec := has_arf_at hArfSat 3 rfl
  have hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec := has_arf_at hArfSat 4 rfl
  have hZero : Γ.Has "arf_zero" arfZeroSpec := has_arf_at hArfSat 5 rfl
  have hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec := has_arf_at hArfSat 7 rfl
  have hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec := has_arf_at hArfSat 8 rfl
  have hNan : Γ.Has "arf_nan" arfNanSpec := has_arf_at hArfSat 9 rfl
  have hSgn : Γ.Has "arf_sgn" arfSgnSpec := has_arf_at hArfSat 13 rfl
  have hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec := has_arf_at hArfSat 20 rfl
  have hArfImpl : TableImpl Γ flintArf_fns flintArfSpecs :=
    ⟨.of (arb_ctx_alloc_wp Γ), .of (arf_bi_bitlen_wp Γ), .of (arf_bi_top64_wp Γ),
      .of (arf_bi_shl_wp Γ hLimbLen hUnpack hPack),
      .of (arf_bi_shr_rnd_wp Γ hLimbLen hUnpack hPack),
      .of (arf_zero_wp Γ), .of (arf_one_wp Γ), .of (arf_pos_inf_wp Γ), .of (arf_neg_inf_wp Γ),
      .of (arf_nan_wp Γ), .of (arf_is_zero_wp Γ), .of (arf_is_finite_wp Γ), .of (arf_is_nan_wp Γ),
      .of (arf_sgn_wp Γ hIsNeg), .of (arf_set_wp Γ),
      .of (arf_neg_wp Γ hNegInf hPosInf hNan hZero hBiNeg),
      .of (arf_abs_wp Γ hPosInf hNan hZero hIsNeg hBiNeg),
      .of (arf_set_si_wp Γ hZero hFromI64), .of (arf_set_fmpz_wp Γ hZero),
      .of (arf_set_fmpz_2exp_wp Γ hZero hIsNeg hNegInf hPosInf),
      .of (arf_set_round_fmpz_err_wp Γ hZero hNegInf hPosInf hMagZero hMagInf
        (has_mag_at hMagSat 10 rfl (by xfree)) hIsNeg hBitlen hShr),
      .of (arf_cmp_wp Γ hSgn hBitlen hShl hBiCmp),
      .of (arf_get_mag_wp Γ hMagInf hMagZero hBitlen hTop64),
      .of (arf_get_mag_lower_wp Γ hMagZero hMagInf hBitlen hTop64),
      .of (arf_cmp_abs_mag_wp Γ hBitlen hTop64), .of (arf_get_si_floor_wp Γ hIsNeg hBitlen hShr),
      .of (arf_add_err_wp Γ hAlloc hNan (has_arf_at hArfSat 14 rfl) hMagInf hMagAdd hRound hBitlen
        (has_arf_at hArfSat 22 rfl) hShl hBiAdd),
      .of (arf_sub_err_wp Γ hAlloc (has_arf_at hArfSat 15 rfl) (has_arf_at hArfSat 26 rfl)),
      .of (arf_mul_err_wp Γ hNan hPosInf hNegInf hZero hMagInf hMagZero hSgn hBiMul hRound),
      .of (arf_div_err_wp Γ hAlloc hNan hPosInf hNegInf hZero (has_arf_at hArfSat 10 rfl) hSgn
        hMagInf hMagZero (has_mag_at hMagSat 10 rfl (by xfree)) hMagAdd hIsNeg hBiNeg hBitlen hShl
        hDivMod hBiCmp hBiAdd hRound),
      .of (arf_set_fmpq_err_wp Γ hAlloc hNan hMagInf (has_arf_at hArfSat 18 rfl)
        (has_arf_at hArfSat 29 rfl)),
      .of (arf_sqrt_err_wp Γ hAlloc hNan hPosInf hZero hSgn hMagInf hMagZero
        (has_mag_at hMagSat 10 rfl (by xfree)) hMagAdd hBitlen hShl hDivMod hBiAdd hShr hBiCmp
        hBiMul hRound), trivial⟩
  change TableImpl Γ ((bigNumMod.fns ++ flintMag_fns) ++ flintArf_fns)
    ((bigNumSpecs ++ flintMagSpecs) ++ flintArfSpecs)
  exact TableImpl.append (TableImpl.append (bigNumSegCert Γ (Env.Sat.nil Γ) hBnSat) rfl
    (flintMagSegCert Γ (Env.Sat.nil Γ) hMagSat)) rfl hArfImpl
#assert_std3 flintArfMod_ok
end
end LeanQbe.T.Examples.Flint.Proofs
