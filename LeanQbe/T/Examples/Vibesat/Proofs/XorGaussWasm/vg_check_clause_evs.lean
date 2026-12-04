/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_clause_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.ClauseEvsLoops
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `vg_check_clause_evs`
(`Vibesat.Proofs.XorGaussWasm.vg_check_clause_evs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

private def vgCevPopAndMaskExpr (hp memBase recAddr gotMaskAddr nCev64
    cref64 i64v : Val i64) (h : FullHdr)
    (sz32 k32 rhs32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var k32, ())⟩ fun p_48 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.uge i32 Ty.bool, (Arg.var mask32, Arg.var p_48.fst, ())⟩ fun p_49 =>
  Expr.jnz (Arg.var p_49.fst) (Expr.ret (Arg.imm false, ()))
    (Expr.call (as := [i32]) (bs := [i32]) "vg_popcnt32" (Arg.var mask32, ()) fun p_50 =>
    Expr.let_ ⟨OpCode.and i32, (Arg.var p_50.fst, Arg.imm 1, ())⟩ fun p_51 =>
    Expr.let_ ⟨OpCode.xor i32, (Arg.var rhs32, Arg.imm 1, ())⟩ fun p_52 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p_51.fst, Arg.var p_52.fst, ())⟩
      fun p_53 =>
    Expr.jnz (Arg.var p_53.fst) (Expr.ret (Arg.imm false, ()))
      (vgCevCheckMaskAndScanExpr hp memBase recAddr gotMaskAddr nCev64
        cref64 i64v h sz32 k32 bidx32 mask32 targetCref32 outerJ))

private theorem cev_check_pop_and_mask_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase recAddr gotMaskAddr cref64 i64v : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {sz32 k32 rhs32 bidx32 mask32 targetCref32 : BitVec 32}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hEqGe : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → wmem_c[k]? = wmem[k]?)
    (hGotAddr : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff + 4 * nBase ≤ wmem.length) (hw64 : wmem.length < 2 ^ 32)
    (hbLt : bidx32.toNat < nBase)
    (hkLe5 : baseRecK wmem baseOff bidx32.toNat ≤ 5)
    (hRecAddr : recAddr.toNat = baseOff + 32 * bidx32.toNat)
    (hkEq : k32.toNat = baseRecK wmem baseOff bidx32.toNat)
    (hRhsEq : rhs32.toNat = (baseRecRhs wmem baseOff bidx32.toNat).toNat)
    (hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3)
    (hFrame : baseRecKind wmem_c baseOff bidx32.toNat = baseRecKind wmem baseOff bidx32.toNat ∧
      baseRecK wmem_c baseOff bidx32.toNat = baseRecK wmem baseOff bidx32.toNat ∧
      baseRecRhs wmem_c baseOff bidx32.toNat = baseRecRhs wmem baseOff bidx32.toNat ∧
      baseRecVars wmem_c baseOff bidx32.toNat = baseRecVars wmem baseOff bidx32.toNat)
    (hBaseWf : ∀ b < nBase, BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b)
    (hSound : GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hCrefInRefs : cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false)
    (hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat)
    (hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m')
    (hOuter : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      GotMaskSound w' baseOff gmOff nBase F_cur →
      CevMemInv hp h ext vs memBase R w' m' →
      ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
        nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) m') :
    wp Γ Q X (vgCevPopAndMaskExpr hp memBase recAddr gotMaskAddr (BitVec.ofNat 64 nCev)
      cref64 i64v h sz32 k32 rhs32 bidx32 mask32 targetCref32 outerJ) ml := by
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  dsimp only [vgCevPopAndMaskExpr]
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        have hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat := by
          have hn : ¬ (1#32 <<< k32) ≤ mask32 := by grind
          have hkLt32 : k32.toNat < 32 := by omega
          have hpow : 2 ^ k32.toNat < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hkLt32
          have hshlN : (1#32 <<< k32).toNat = 2 ^ k32.toNat := by
            rw [show (1#32 <<< k32).toNat = (1#32 <<< k32.toNat).toNat from rfl,
              BitVec.toNat_shiftLeft, show (1#32 : BitVec 32).toNat = 1 from rfl,
              Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
          have hlt : mask32.toNat < (1#32 <<< k32).toNat :=
            Nat.lt_of_not_ge fun hge =>
              hn (show (1#32 <<< k32).toNat ≤ mask32.toNat from hge)
          rw [hshlN, hkEq] at hlt; exact hlt
        refine cev_vg_popcnt32 hPop ?_
        dsimp only
        generalize hPopDef : swarPopcnt32 mask32 = pop32
        sym =>
          fsteps_nogrp
          · ftactic => exact hFail0
          · ftactic =>
              have hPopOk :
                  (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
                  (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1 := by
                have hbv : (pop32 &&& 1#32) = (rhs32 ^^^ 1#32) := by
                  have hne : ¬ ((pop32 &&& 1#32) ≠ (rhs32 ^^^ 1#32)) := by grind
                  exact Classical.not_not.mp hne
                have hbm : BitVec.ofNat 32 mask32.toNat = mask32 := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask32.isLt]
                have hv := congrArg BitVec.toNat hbv
                rw [← hPopDef] at hv
                rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl,
                  hRhsEq] at hv
                rw [hbm, hFrame.2.2.1]; exact hv
              exact cev_check_mask_and_scan_wp hRd32 hNext hx hwclen hEqLt hEqGe
                hGotAddr hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hknd3_w
                hMaskLt hPopOk hFrame hBaseWf hSound hCrefInRefs hNotGarb hSzEq
                hCrefSzBound hm_c hFail hOuter

private def vgCevCheckBaseRecExpr (hp memBase baseOff64 gotMaskAddr nBase64
    cref64 i64v nCev64 : Val i64) (h : FullHdr)
    (sz32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var bidx32, ())⟩ fun p_41 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool, (Arg.var p_41.fst, Arg.var nBase64, ())⟩ fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ()))
    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var bidx32, ())⟩ fun p =>
    Expr.let_ ⟨OpCode.mul i64, (Arg.var p.fst, Arg.imm 32, ())⟩ fun p =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var baseOff64, Arg.var p.fst, ())⟩ fun p_rec =>
    Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
      (Arg.var memBase, Arg.var p_rec.fst, ()) fun p_42 =>
    Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p_42.fst, Arg.imm 3, ())⟩ fun p_43 =>
    Expr.jnz (Arg.var p_43.fst) (Expr.ret (Arg.imm false, ()))
      (Expr.let_ ⟨OpCode.add i64, (Arg.var p_rec.fst, Arg.imm 1, ())⟩ fun p_44 =>
      Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
        (Arg.var memBase, Arg.var p_44.fst, ()) fun p_45 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p_rec.fst, Arg.imm 2, ())⟩ fun p_46 =>
      Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
        (Arg.var memBase, Arg.var p_46.fst, ()) fun p_47 =>
      vgCevPopAndMaskExpr hp memBase p_rec.fst gotMaskAddr nCev64
        cref64 i64v h sz32 p_45.fst p_47.fst bidx32 mask32 targetCref32 outerJ))

private theorem cev_check_base_rec_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase baseOff64 gotMaskAddr cref64 i64v : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64} {sz32 bidx32 mask32 targetCref32 : BitVec 32}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hEqGe : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → wmem_c[k]? = wmem[k]?)
    (hBaseOff : baseOff64.toNat = baseOff)
    (hGotAddr : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff + 4 * nBase ≤ wmem.length) (hw64 : wmem.length < 2 ^ 32)
    (hnBase32 : nBase < 2 ^ 32)
    (hBaseWf : ∀ b < nBase, BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b)
    (hSound : GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hCrefInRefs : cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false)
    (hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat)
    (hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m')
    (hOuter : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      GotMaskSound w' baseOff gmOff nBase F_cur →
      CevMemInv hp h ext vs memBase R w' m' →
      ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
        nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) m') :
    wp Γ Q X (vgCevCheckBaseRecExpr hp memBase baseOff64 gotMaskAddr (BitVec.ofNat 64 nBase)
      cref64 i64v (BitVec.ofNat 64 nCev) h sz32 bidx32 mask32 targetCref32 outerJ) ml := by
  have hwf64 : wmem_c.length < 2 ^ 64 := by omega
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  dsimp only [vgCevCheckBaseRecExpr]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
  rw [wp_jnz]
  refine ⟨by omega, fun _ => ?_, fun hUgeB => ?_⟩
  · rw [wp_ret]; exact hFail0
  · have hbLt : bidx32.toNat < nBase := by
      have hnb : (BitVec.ofNat 64 nBase).toNat = nBase := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hn : ¬ nBase ≤ (BitVec.setWidth 64 bidx32).toNat := by
        simpa [vals, Arg.val, liftCmp, CmpOp.evalBits, lift2, BitVec.ule, hnb] using hUgeB
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans bidx32.isLt (by decide))] at hn
      omega
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    refine ⟨by omega, ?_⟩
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    let recAddr := baseOff64 + BitVec.setWidth 64 bidx32 * 32#64
    have hRecAddr : recAddr.toNat = baseOff + 32 * bidx32.toNat := by
      have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
      have hb32 : bidx32.toNat < 2 ^ 32 := BitVec.isLt _
      dsimp only [recAddr]
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, hBaseOff, h32,
        Nat.mod_eq_of_lt (by omega : bidx32.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bidx32.toNat * 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    have hRecBnd : baseOff + 32 * bidx32.toNat + 32 ≤ gmOff := by
      have := Nat.mul_le_mul_left 32 (by omega : bidx32.toNat + 1 ≤ nBase); omega
    have hRecOff0 : recAddr.toNat + 1 ≤ wmem_c.length := by omega
    refine cev_vg_rd8 hRd8 hRecOff0 hwf64 hm_c ?_
    dsimp only
    rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
    rw [wp_jnz]
    refine ⟨fun _ => ?_, fun hNe3 => ?_⟩
    · rw [wp_ret]; exact hFail0
    · have hkndEq3 : (BitVec.ofNat 32 (rdU8 wmem_c recAddr.toNat).toNat) = 3#32 := by
        have hne : ¬ (BitVec.ofNat 32 (rdU8 wmem_c recAddr.toNat).toNat ≠ 3#32) := by
          simpa [vals, Arg.val, liftCmp, CmpOp.evalBits, lift2] using hNe3
        exact Classical.not_not.mp hne
      have hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3 := by
        dsimp only [baseRecKind]
        rw [← rdU8_eq_of_lt hEqLt (off := baseOff + 32 * bidx32.toNat) (by omega), ← hRecAddr]
        have hv := congrArg BitVec.toNat hkndEq3
        have hlt8 := (rdU8 wmem_c recAddr.toNat).toNat_lt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hv; exact hv
      have hwfB := hBaseWf bidx32.toNat hbLt
      have hkLe5 : baseRecK wmem baseOff bidx32.toNat ≤ 5 := by
        dsimp only [BaseRecWf] at hwfB; rw [hknd3_w] at hwfB
        simp only [show (3 = 1) = False by decide, ↓reduceIte] at hwfB
        rcases hwfB.2.1 with ⟨h2, _⟩ | ⟨_, _, h5⟩ <;> omega
      have hFrame := baseRec_frame_eq hEqLt hRecBnd hkLe5
      have hRecOff1 : (recAddr + 1#64).toNat + 1 ≤ wmem_c.length := by
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]; omega
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      refine cev_vg_rd8 hRd8 hRecOff1 hwf64 hm_c ?_
      dsimp only
      rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
      have hRecOff2 : (recAddr + 2#64).toNat + 1 ≤ wmem_c.length := by
        have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
        rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]; omega
      refine cev_vg_rd8 hRd8 hRecOff2 hwf64 hm_c ?_
      dsimp only
      let k32 := BitVec.ofNat 32 (rdU8 wmem_c (recAddr + 1#64).toNat).toNat
      let rhs32 := BitVec.ofNat 32 (rdU8 wmem_c (recAddr + 2#64).toNat).toNat
      have hkEq : k32.toNat = baseRecK wmem baseOff bidx32.toNat := by
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        have hrec1 : (recAddr + 1#64).toNat = baseOff + 32 * bidx32.toNat + 1 := by
          rw [BitVec.toNat_add, h1, hRecAddr, Nat.mod_eq_of_lt (by omega)]
        have hlt8 := (rdU8 wmem_c (recAddr + 1#64).toNat).toNat_lt
        dsimp only [k32, baseRecK]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hrec1,
          rdU8_eq_of_lt hEqLt (by omega)]
      have hRhsEq : rhs32.toNat = (baseRecRhs wmem baseOff bidx32.toNat).toNat := by
        have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
        have hrec2 : (recAddr + 2#64).toNat = baseOff + 32 * bidx32.toNat + 2 := by
          rw [BitVec.toNat_add, h2, hRecAddr, Nat.mod_eq_of_lt (by omega)]
        have hlt8 := (rdU8 wmem_c (recAddr + 2#64).toNat).toNat_lt
        have hlt32 : (rdU8 wmem_c (recAddr + 2#64).toNat).toNat < 2 ^ 32 :=
          Nat.lt_trans hlt8 (by decide)
        dsimp only [rhs32, baseRecRhs]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, hrec2,
          rdU8_eq_of_lt hEqLt (by omega), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (rdU8 wmem (baseOff + 32 * bidx32.toNat + 2)).toNat_lt]
      exact cev_check_pop_and_mask_wp hRd32 hPop hNext hx hwclen hEqLt hEqGe hGotAddr
        hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hRhsEq hknd3_w hFrame hBaseWf
        hSound hCrefInRefs hNotGarb hSzEq hCrefSzBound hm_c hFail hOuter

private def vgCevVerifyRecExpr (hp memBase baseOff64 gotMaskAddr nBase64
    cevAddr64 cref64 i64v nCev64 addr0 : Val i64) (h : FullHdr)
    (targetCref32 : Val i32) (outerJ : Cont [i64, i64, i32]) :
    Expr Val Cont [Ty.bool] :=
  Expr.load i32 (Arg.var addr0) fun ld_4 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var cref64, Arg.imm 2, ())⟩ fun p_26 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_26.fst, Arg.imm 4, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var h.arena, Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.load i32 (Arg.var p_28.fst) fun ld_5 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.imm 524288, Arg.imm 4194304, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_4, Arg.var p_29.fst, ())⟩ fun p_30 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p_30.fst, Arg.imm 0, ())⟩ fun p_31 =>
  Expr.jnz (Arg.var p_31.fst) (Expr.ret (Arg.imm false, ()))
    (Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool, (Arg.var ld_5, Arg.imm 2, ())⟩ fun p_32 =>
    Expr.jnz (Arg.var p_32.fst) (Expr.ret (Arg.imm false, ()))
      (Expr.let_ ⟨OpCode.add i64, (Arg.var cref64, Arg.imm 3, ())⟩ fun p_33 =>
      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p_34 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p_33.fst, Arg.var p_34.fst, ())⟩ fun p_35 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64 Ty.bool, (Arg.var p_35.fst, Arg.var h.arena_len, ())⟩
        fun p_36 =>
      Expr.jnz (Arg.var p_36.fst) (Expr.ret (Arg.imm false, ()))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var cevAddr64, Arg.imm 4, ())⟩ fun p_37 =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
          (Arg.var memBase, Arg.var p_37.fst, ()) fun p_38 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var cevAddr64, Arg.imm 8, ())⟩ fun p_39 =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd16"
          (Arg.var memBase, Arg.var p_39.fst, ()) fun p_40 =>
        vgCevCheckBaseRecExpr hp memBase baseOff64 gotMaskAddr nBase64
          cref64 i64v nCev64 h ld_5 p_38.fst p_40.fst targetCref32 outerJ)))

private theorem cev_verify_rec_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase baseOff64 gotMaskAddr cevAddr64 cref64 i64v addr0 : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64} {targetCref32 : BitVec 32}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hAddr0 : addr0 = h.arena + cref64 * 4#64)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hEqGe : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → wmem_c[k]? = wmem[k]?)
    (hBaseOff : baseOff64.toNat = baseOff)
    (hGotAddr : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hCevAddr : cevAddr64.toNat + 12 ≤ gmOff)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff + 4 * nBase ≤ wmem.length) (hw64 : wmem.length < 2 ^ 32)
    (hnBase32 : nBase < 2 ^ 32)
    (hBaseWf : ∀ b < nBase, BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b)
    (hSound : GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hCrefInRefs : cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hCrefBnd : cref64.toNat + 3 ≤ h.arena_len.toNat)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m')
    (hOuter : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      GotMaskSound w' baseOff gmOff nBase F_cur →
      CevMemInv hp h ext vs memBase R w' m' →
      ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
        nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) m') :
    wp Γ Q X (vgCevVerifyRecExpr hp memBase baseOff64 gotMaskAddr (BitVec.ofNat 64 nBase)
      cevAddr64 cref64 i64v (BitVec.ofNat 64 nCev) addr0 h targetCref32 outerJ) ml := by
  subst hAddr0
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 := by
    have := hx.bounds.dense.arena_len_le
    have := hx.bounds.dense.arena_cap_lt
    unfold dimacsBound at this; omega
  have hArenaLen : vs.arena.length = h.arena_cap.toNat := hx.lens .arena (by decide)
  have hArenaArr : h.arena_len.toNat ≤ vs.arena.length := by
    rw [hArenaLen]; exact hx.bounds.dense.arena_len_le
  have hwf64 : wmem_c.length < 2 ^ 64 := by omega
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  have hm_unfold := hm_c
  unfold CevMemInv CevCarvedMem at hm_unfold
  have hCref4Div : (cref64 * 4#64).toNat / 4 < vs.arena.length ∧
      (cref64 * 4#64).toNat / 4 = cref64.toNat := by
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    rw [BitVec.toNat_mul, h4, Nat.mod_eq_of_lt (by omega : cref64.toNat * 4 < 2 ^ 64)]; omega
  have hCref2Div : ((cref64 + 2#64) * 4#64).toNat / 4 < vs.arena.length ∧
      ((cref64 + 2#64) * 4#64).toNat / 4 = cref64.toNat + 2 := by
    have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    rw [BitVec.toNat_mul, BitVec.toNat_add, h2, h4,
      Nat.mod_eq_of_lt (by omega : cref64.toNat + 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (cref64.toNat + 2) * 4 < 2 ^ 64)]; omega
  have hCref4Lt : (cref64 * 4#64).toNat / 4 < vs.arena.length := hCref4Div.1
  have hCref2Lt : ((cref64 + 2#64) * 4#64).toNat / 4 < vs.arena.length := hCref2Div.1
  dsimp only [vgCevVerifyRecExpr]
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic =>
        have hRaw0 : cref64.toNat % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 = cref64.toNat := by
          rw [show (4 % 2 ^ 64 : Nat) = 4 from rfl,
            Nat.mod_eq_of_lt (by omega : cref64.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : cref64.toNat * 4 < 2 ^ 64)]; omega
        have hRaw2 : (cref64.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            cref64.toNat + 2 := by
          rw [show (4 % 2 ^ 64 : Nat) = 4 from rfl,
            Nat.mod_eq_of_lt (by omega : cref64.toNat + 2 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (cref64.toNat + 2) * 4 < 2 ^ 64)]; omega
        simp only [hRaw0, hRaw2] at *
        have hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false := by
          have hAnd0 : vs.arena[cref64.toNat] &&& (524288#32 ||| 4194304#32) = 0#32 := by
            have hne : ¬ (vs.arena[cref64.toNat] &&& (524288#32 ||| 4194304#32) ≠ 0#32) := by
              grind
            exact Classical.not_not.mp hne
          have h524 := bv32_and_524288_eq_zero hAnd0
          simp only [arenaClauseGarb, arenaHdr,
            List.getElem?_eq_getElem (by omega : cref64.toNat < vs.arena.length),
            Option.getD_some]
          rw [show (0x00080000#32 : BitVec 32) = 524288#32 from rfl, h524]; decide
        let sz32 := vs.arena[cref64.toNat + 2]
        have hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat := by
          simp only [arenaClauseSize,
            List.getElem?_eq_getElem (by omega : cref64.toNat + 2 < vs.arena.length),
            Option.getD_some, sz32]
        have hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat := by
          have hn :
              ¬ h.arena_len.toNat < (cref64 + 3#64 + BitVec.setWidth 64 sz32).toNat := by grind
          have hsz : sz32.toNat < 2 ^ 32 := BitVec.isLt _
          have hadd : (cref64 + 3#64 + BitVec.setWidth 64 sz32).toNat =
              cref64.toNat + 3 + sz32.toNat := by
            have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, h3,
              Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : sz32.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
          omega
        have hCev4 : (cevAddr64 + 4#64).toNat + 4 ≤ wmem_c.length := by
          have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
          rw [BitVec.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]; omega
        refine cev_vg_rd32 hRd32 hCev4 hwf64 hm_c ?_
        have hCev8 : (cevAddr64 + 8#64).toNat + 2 ≤ wmem_c.length := by
          have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
          rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]; omega
        dsimp only
        rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
        refine cev_vg_rd16 hRd16 hCev8 hwf64 hm_c ?_
        dsimp only
        have hArrEq : vs.arena[((cref64 + 2#64) * 4#64).toNat / 4] =
            vs.arena[cref64.toNat + 2] := by
          simp only [hCref2Div.2]
        have hSzEq' : vs.arena[((cref64 + 2#64) * 4#64).toNat / 4].toNat =
            arenaClauseSize vs.arena cref64.toNat := by
          rw [hArrEq]; exact hSzEq
        have hCrefSzBound' : cref64.toNat + 3 +
            vs.arena[((cref64 + 2#64) * 4#64).toNat / 4].toNat ≤ h.arena_len.toNat := by
          rw [hArrEq]; exact hCrefSzBound
        exact cev_check_base_rec_wp hRd32 hRd8 hPop hNext hx hwclen hEqLt hEqGe
          hBaseOff hGotAddr hGmBound hGmCap hw64 hnBase32 hBaseWf hSound hCrefInRefs
          hNotGarb hSzEq' hCrefSzBound' hm_c hFail hOuter

/-- WP soundness proof for `vg_check_clause_evs` against `vgCheckClauseEvsSpec`. -/
public theorem vg_check_clause_evs_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, vgCheckClauseEvsSpec a m Q X →
      Func.wp Γ Part1.vg_check_clause_evs_body a m Q X := by
  rintro ⟨hp, memBase, outOff, gotMaskAddr, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, wmem, memCap, gmOff, R,
      hx, hwlen, hCap32, hGotAddr, hCevEnd, hGmCap, hBaseWf, hSound0, hm0, hPost⟩
  let nBase := vxgNBase wmem outOff.toNat
  let nCev := vxgNCev wmem outOff.toNat
  let baseOff := vxgBaseOff outOff.toNat
  let cevOff := vxgCevOff outOff.toNat nBase
  have hBaseDef : baseOff = outOff.toNat + 32 := rfl
  have hCevDef : cevOff = outOff.toNat + 32 + 32 * nBase := rfl
  have hGmBound : baseOff + 32 * nBase ≤ gmOff := by
    dsimp only [baseOff, nBase, vxgBaseOff]
    dsimp only [vxgCevOff] at hCevEnd
    omega
  have hw64 : wmem.length < 2 ^ 64 := by omega
  have hw32 : wmem.length < 2 ^ 32 := by omega
  have hBaseCap : outOff.toNat + 32 ≤ gmOff := by omega
  have hGmCapW : gmOff + 4 * nBase ≤ wmem.length := by omega
  have hnBase32 : nBase < 2 ^ 32 := (rdU32At wmem (outOff.toNat + 8)).isLt
  have hnCev32 : nCev < 2 ^ 32 := (rdU32At wmem (outOff.toNat + 12)).isLt
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 := by
    have := hx.bounds.dense.arena_len_le
    have := hx.bounds.dense.arena_cap_lt
    unfold dimacsBound at this; omega
  rw [cevCarvedMem_eq] at hm0
  have hm_init : CevMemInv hp h ext vs memBase R wmem m := by
    unfold wasmMemBytes at hm0; exact hm0
  have hOut8 : (outOff + 8#64).toNat + 4 ≤ wmem.length := by
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]; omega
  have hOut12 : (outOff + 12#64).toNat + 4 ≤ wmem.length := by
    have h12 : (12#64 : BitVec 64).toNat = 12 := rfl
    rw [BitVec.toNat_add, h12, Nat.mod_eq_of_lt (by omega)]; omega
  have hOut8Eq : (outOff + 8#64).toNat = outOff.toNat + 8 := by
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]
  have hOut12Eq : (outOff + 12#64).toNat = outOff.toNat + 12 := by
    have h12 : (12#64 : BitVec 64).toNat = 12 := rfl
    rw [BitVec.toNat_add, h12, Nat.mod_eq_of_lt (by omega)]
  unfold Func.wp Part1.vg_check_clause_evs_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine cev_vg_rd32 hRd32 hOut8 hw64 hm_init ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine cev_vg_rd32 hRd32 hOut12 hw64 hm_init ?_
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hPost true wmem m rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ => hSound0) (cevMemInv_restore hm_init)
            · ftactic =>
                have hnBaseEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 8#64).toNat) =
                    BitVec.ofNat 64 nBase := by
                  rw [hOut8Eq]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : (rdU32At wmem (outOff.toNat + 8)).toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : nBase < 2 ^ 64)]
                  rfl
                have hnCevEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 12#64).toNat) =
                    BitVec.ofNat 64 nCev := by
                  rw [hOut12Eq]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt
                      (by omega : (rdU32At wmem (outOff.toNat + 12)).toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : nCev < 2 ^ 64)]
                  rfl
                have hBaseOff64 : (outOff + 32#64).toNat = baseOff := by
                  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
                  rw [BitVec.toNat_add, h32, Nat.mod_eq_of_lt (by omega)]
                  exact hBaseDef.symm
                have hCevOff64 : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64).toNat =
                    cevOff := by
                  have h32 : (32#64 : BitVec 64).toNat = 32 := rfl
                  rw [BitVec.toNat_add, hBaseOff64, BitVec.toNat_mul, BitVec.toNat_ofNat, h32,
                    Nat.mod_eq_of_lt (by omega : nBase < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : nBase * 32 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega)]
                  omega
                let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop :=
                  fun (cref64, ev_i, _prevCref, ()) ml =>
                  ∃ wmem_c : List UInt8,
                    wmem_c.length = wmem.length ∧
                    (∀ k < gmOff, wmem_c[k]? = wmem[k]?) ∧
                    (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length →
                      wmem_c[k]? = wmem[k]?) ∧
                    GotMaskSound wmem_c baseOff gmOff nBase F_cur ∧
                    ev_i.toNat ≤ nCev ∧
                    cref64.toNat ≤ h.arena_len.toNat ∧
                    (cref64.toNat + 3 ≤ h.arena_len.toNat →
                      cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
                    CevMemInv hp h ext vs memBase R wmem_c ml
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rw [hnBaseEq, hnCevEq]
                    refine wp_loop_inv (ts := [i64, i64, i32]) Inv
                      (fun (cref64, ev_i, _, ()) _ =>
                        (h.arena_len.toNat - cref64.toNat) + (nCev - ev_i.toNat)) ?_ ?_
                    · intro _ hJ
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine ⟨wmem, rfl, (fun _ _ => rfl), (fun _ _ _ => rfl), hSound0,
                            Nat.zero_le _, Nat.zero_le _, (fun h3 => ?_), hm_init⟩
                          exact cev_arenaRefs_zero hx.inv.witness.arena h3
                    · rintro J ⟨cref64, ev_i, prevCref, ⟨⟩⟩ ml
                        ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe, hCrefLe, hCrefRefs, hm_c⟩
                        hJRec
                      rw [Blocks.get_here]; dsimp only
                      have hFailAll : ∀ w' m', w'.length = wmem.length →
                          (∀ k < gmOff, w'[k]? = wmem[k]?) →
                          (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length →
                            w'[k]? = wmem[k]?) →
                          CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m' :=
                        fun w' m' h1 h2 h3 hm' =>
                          hPost false w' m' h1 h2 (fun i hi1 hi2 => h3 i hi1 (by omega))
                            (fun hf => Bool.noConfusion hf) (cevMemInv_restore hm')
                      have hFail0 : Q (false, ()) ml := hFailAll wmem_c ml hwclen hEqLt hEqGe hm_c
                      refine wp_join_group (ts := []) (fun _ m_j1 => m_j1 = ml) ?_ ?_
                      · rintro _ ⟨⟩ m_j1 hm_j1
                        subst m_j1
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hnb64 : (BitVec.ofNat 64 nCev).toNat = nCev := by
                              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                            by_cases hdone : (ev_i == BitVec.ofNat 64 nCev)
                            · rw [hdone]
                              exact hPost true wmem_c ml hwclen hEqLt
                                (fun i hi1 hi2 => hEqGe i hi1 (by omega))
                                (fun _ => hSound) (cevMemInv_restore hm_c)
                            · rw [Bool.eq_false_iff.mpr hdone]
                              exact hFail0
                      · intro _ hJs1
                        have hJs10 : _ := hJs1 () ml rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hevLt : ev_i.toNat < nCev := by
                                have hnb64 : (BitVec.ofNat 64 nCev).toNat = nCev := by
                                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                have h1 : ev_i.toNat < (BitVec.ofNat 64 nCev).toNat := by
                                  assumption
                                omega
                              have hCrefBnd : cref64.toNat + 3 ≤ h.arena_len.toNat := by
                                have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
                                have hle : (cref64 + 3#64).toNat ≤ h.arena_len.toNat := by
                                  assumption
                                rw [BitVec.toNat_add, h3, Nat.mod_eq_of_lt (by omega)] at hle
                                exact hle
                              have hCrefInRefs := hCrefRefs hCrefBnd
                              have hCevAddr :
                                  (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                    ev_i * 12#64).toNat + 12 ≤ gmOff := by
                                have h12 : (12#64 : BitVec 64).toNat = 12 := rfl
                                have hCevLeGm : cevOff + ev_i.toNat * 12 + 12 ≤ gmOff := by
                                  have hcend := hCevEnd
                                  rw [hCevDef]
                                  unfold vxgCevOff at hcend
                                  change outOff.toNat + 32 + 32 * nBase + 12 * nCev ≤ gmOff
                                    at hcend
                                  omega
                                have hEv12 : (ev_i * 12#64).toNat = ev_i.toNat * 12 := by
                                  rw [BitVec.toNat_mul, h12,
                                    Nat.mod_eq_of_lt (by omega : ev_i.toNat * 12 < 2 ^ 64)]
                                rw [BitVec.toNat_add, hCevOff64, hEv12,
                                  Nat.mod_eq_of_lt (by omega : cevOff + ev_i.toNat * 12 < 2 ^ 64)]
                                exact hCevLeGm
                              have hCevRd :
                                  (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                    ev_i * 12#64).toNat + 4 ≤ wmem_c.length := by omega
                              have hwf64 : wmem_c.length < 2 ^ 64 := by omega
                              refine cev_vg_rd32 hRd32 hCevRd hwf64 hm_c ?_
                              generalize hEvCrefEq : rdU32At wmem_c
                                (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                  ev_i * 12#64).toNat = evCref32
                              refine wp_join_group (ts := []) (fun _ m_j2 => m_j2 = ml) ?_ ?_
                              · rintro _ ⟨⟩ m_j2 rfl
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hNxt :=
                                        cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                                      have hCrefTrunc :
                                          (BitVec.setWidth 32 cref64).toNat = cref64.toNat := by
                                        rw [BitVec.toNat_setWidth,
                                          Nat.mod_eq_of_lt (by omega : cref64.toNat < 2 ^ 32)]
                                      refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
                                      rw [hCrefTrunc]
                                      let nxt :=
                                        arenaNextOff vs.arena h.arena_len.toNat cref64.toNat
                                      have hNxtGt :
                                          ¬ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt) ≤
                                            cref64) := by
                                        intro hle
                                        have hnle :
                                            (BitVec.setWidth 64 (BitVec.ofNat 32 nxt)).toNat ≤
                                              cref64.toNat := hle
                                        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by omega : nxt < 2 ^ 32),
                                          Nat.mod_eq_of_lt (by omega : nxt < 2 ^ 64)] at hnle
                                        omega
                                      rw [wp_let]
                                      dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                                      refine ⟨by omega, ?_⟩
                                      rw [wp_let]
                                      dsimp only [Op.wp, OpCode.wp, Arg.val, vals, lift2]
                                      rw [wp_jnz]
                                      refine ⟨fun hTrue => ?_, fun _ => ?_⟩
                                      · rw [wp_ret]; exact hFail0
                                      · rw [wp_jump]; dsimp only [vals, Arg.val]
                                        have hNxt64 :
                                            (BitVec.setWidth 64 (BitVec.ofNat 32 nxt)).toNat =
                                              nxt := by
                                          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                            Nat.mod_eq_of_lt (by omega : nxt < 2 ^ 32),
                                            Nat.mod_eq_of_lt (by omega : nxt < 2 ^ 64)]
                                        apply hJRec
                                        · dsimp only; rw [hNxt64]; omega
                                        · refine ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe,
                                            by rw [hNxt64]; exact hNxt.2.1,
                                            (fun h3 => by
                                              rw [hNxt64] at h3 ⊢; exact hNxt.2.2 h3), hm_c⟩
                                  · ftactic => exact hFail0
                                  · ftactic =>
                                      have hOuter : ∀ w' m', w'.length = wmem.length →
                                          (∀ k < gmOff, w'[k]? = wmem[k]?) →
                                          (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length →
                                            w'[k]? = wmem[k]?) →
                                          GotMaskSound w' baseOff gmOff nBase F_cur →
                                          CevMemInv hp h ext vs memBase R w' m' →
                                          ∀ nxt : Nat,
                                            nxt =
                                              arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
                                            nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
                                            J (BitVec.setWidth 64 (BitVec.ofNat 32 nxt),
                                              ev_i + 1#64, evCref32, ()) m' := by
                                        intro w' m' hw' heq1 heq2 hs' hm' nxt hnxtEq hle hlt
                                        have hNxt :=
                                          cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                                        have hNxt64 :
                                            (BitVec.setWidth 64 (BitVec.ofNat 32 nxt)).toNat =
                                              nxt := by
                                          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                                            Nat.mod_eq_of_lt (by omega : nxt < 2 ^ 32),
                                            Nat.mod_eq_of_lt (by omega : nxt < 2 ^ 64)]
                                        have hev1 : (ev_i + 1#64).toNat = ev_i.toNat + 1 := by
                                          rw [BitVec.toNat_add,
                                            show (1#64 : BitVec 64).toNat = 1 from rfl,
                                            Nat.mod_eq_of_lt (by omega)]
                                        apply hJRec
                                        · dsimp only; rw [hNxt64, hev1]; omega
                                        · refine ⟨w', hw', heq1, heq2, hs',
                                            by rw [hev1]; omega,
                                            by rw [hNxt64]; exact hle,
                                            (fun h3 => by
                                              rw [hNxt64, hnxtEq] at h3 ⊢
                                              exact hNxt.2.2 h3), hm'⟩
                                      exact cev_verify_rec_wp hRd32 hRd16 hRd8 hPop hNext hx rfl
                                        hwclen hEqLt hEqGe hBaseOff64 hGotAddr hCevAddr hGmBound
                                        hGmCapW hw32 hnBase32 hBaseWf hSound hCrefInRefs hCrefBnd
                                        hm_c hFailAll hOuter
                              · intro _ hJs2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hFail0
                                  · ftactic => rfl
                                  · ftactic => rfl
                          · ftactic => exact hJs10
                          · ftactic => exact hJs10

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
