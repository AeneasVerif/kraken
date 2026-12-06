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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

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

private theorem bv64_add_c (a b : BitVec 64) (n : Nat)
    (hbn : b.toNat = n := by decide) (h : a.toNat + n < 2 ^ 64 := by omega) :
    (a + b).toNat = a.toNat + n := by subst hbn; bv_omega

private theorem bv64_recAddr (bOff : BitVec 64) (idx : BitVec 32)
    (h : bOff.toNat + 32 * idx.toNat < 2 ^ 64) :
    (bOff + BitVec.setWidth 64 idx * 32).toNat = bOff.toNat + 32 * idx.toNat := by bv_omega

private theorem bv64_sw_ofNat (x : BitVec 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; bv_omega

private theorem bv64_sw32_nat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by bv_omega

private theorem bv32_ofNat_u8 (u : UInt8) :
    (BitVec.ofNat 32 u.toNat).toNat = u.toNat := by
  have := u.toNat_lt; bv_omega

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
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        have hbLt : bidx32.toNat < nBase := by bv_omega
        have hRecAddr : (baseOff64 + BitVec.setWidth 64 bidx32 * 32).toNat =
            baseOff + 32 * bidx32.toNat := by
          rw [bv64_recAddr baseOff64 bidx32 (by omega), hBaseOff]
        have hRecBnd : baseOff + 32 * bidx32.toNat + 32 ≤ gmOff := by
          have := Nat.mul_le_mul_left 32 (by omega : bidx32.toNat + 1 ≤ nBase); omega
        refine cev_vg_rd8 hRd8 (by dsimp only; rw [hRecAddr]; omega) hwf64 hm_c ?_
        sym =>
          fsteps_nogrp
          · ftactic => exact hFail0
          · ftactic =>
              have hkndEq3 : BitVec.ofNat 32
                  (rdU8 wmem_c (baseOff64 + BitVec.setWidth 64 bidx32 * 32).toNat).toNat =
                  3#32 := by grind
              have hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3 := by
                dsimp only [baseRecKind]
                rw [← rdU8_eq_of_lt hEqLt (off := baseOff + 32 * bidx32.toNat) (by omega),
                  ← hRecAddr]
                have := congrArg BitVec.toNat hkndEq3
                rwa [bv32_ofNat_u8] at this
              have hwfB := hBaseWf bidx32.toNat hbLt
              have hkLe5 : baseRecK wmem baseOff bidx32.toNat ≤ 5 := by
                dsimp only [BaseRecWf] at hwfB; rw [hknd3_w] at hwfB
                simp only [show (3 = 1) = False by decide, ↓reduceIte] at hwfB
                rcases hwfB.2.1 with ⟨h2, _⟩ | ⟨_, _, h5⟩ <;> omega
              have hFrame := baseRec_frame_eq hEqLt hRecBnd hkLe5
              have hRec1 : (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 1).toNat =
                  baseOff + 32 * bidx32.toNat + 1 := by
                rw [bv64_add_c _ 1 1 (h := by omega), hRecAddr]
              refine cev_vg_rd8 hRd8 (by dsimp only; rw [hRec1]; omega) hwf64 hm_c ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hRec2 : (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 2).toNat =
                      baseOff + 32 * bidx32.toNat + 2 := by
                    rw [bv64_add_c _ 2 2 (h := by omega), hRecAddr]
                  refine cev_vg_rd8 hRd8 (by dsimp only; rw [hRec2]; omega) hwf64 hm_c ?_
                  dsimp only
                  have hkEq : (BitVec.ofNat 32 (rdU8 wmem_c
                      (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 1).toNat).toNat).toNat
                      = baseRecK wmem baseOff bidx32.toNat := by
                    dsimp only [baseRecK]
                    rw [bv32_ofNat_u8, hRec1, rdU8_eq_of_lt hEqLt (by omega)]
                  have hRhsEq : (BitVec.ofNat 32 (rdU8 wmem_c
                      (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 2).toNat).toNat).toNat
                      = (baseRecRhs wmem baseOff bidx32.toNat).toNat := by
                    dsimp only [baseRecRhs]
                    have := (rdU8 wmem (baseOff + 32 * bidx32.toNat + 2)).toNat_lt
                    rw [bv32_ofNat_u8, hRec2, rdU8_eq_of_lt hEqLt (by omega)]; bv_omega
                  exact cev_check_pop_and_mask_wp hRd32 hPop hNext hx hwclen hEqLt hEqGe
                    hGotAddr hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hRhsEq hknd3_w hFrame
                    hBaseWf hSound hCrefInRefs hNotGarb hSzEq hCrefSzBound hm_c hFail hOuter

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
    have : (cref64 * 4#64).toNat = cref64.toNat * 4 := by bv_omega
    rw [this]; omega
  have hCref2Div : ((cref64 + 2#64) * 4#64).toNat / 4 < vs.arena.length ∧
      ((cref64 + 2#64) * 4#64).toNat / 4 = cref64.toNat + 2 := by
    have : ((cref64 + 2#64) * 4#64).toNat = (cref64.toNat + 2) * 4 := by bv_omega
    rw [this]; omega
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
          have : (4 % 2 ^ 64 : Nat) = 4 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hRaw2 : (cref64.toNat + 2) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
            cref64.toNat + 2 := by
          have : (4 % 2 ^ 64 : Nat) = 4 := rfl
          rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hRaw0, hRaw2] at *
        have hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false := by
          have hAnd0 : vs.arena[cref64.toNat] &&& (524288#32 ||| 4194304#32) = 0#32 := by
            grind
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
          have hadd : (cref64 + 3#64 + BitVec.setWidth 64 sz32).toNat =
              cref64.toNat + 3 + sz32.toNat := by bv_omega
          omega
        refine cev_vg_rd32 hRd32
          (by rw [bv64_add_c cevAddr64 4 4 (h := by omega)]; omega) hwf64 hm_c ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine cev_vg_rd16 hRd16
              (by dsimp only; rw [bv64_add_c cevAddr64 8 8 (h := by omega)]; omega) hwf64 hm_c ?_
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
  have hOut8Eq : (outOff + 8#64).toNat = outOff.toNat + 8 :=
    bv64_add_c outOff 8#64 8 (h := by omega)
  have hOut12Eq : (outOff + 12#64).toNat = outOff.toNat + 12 :=
    bv64_add_c outOff 12#64 12 (h := by omega)
  have hOut8 : (outOff + 8#64).toNat + 4 ≤ wmem.length := by omega
  have hOut12 : (outOff + 12#64).toNat + 4 ≤ wmem.length := by omega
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
                  rw [hOut8Eq]; exact bv64_sw_ofNat _
                have hnCevEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 12#64).toNat) =
                    BitVec.ofNat 64 nCev := by
                  rw [hOut12Eq]; exact bv64_sw_ofNat _
                have hBaseOff64 : (outOff + 32#64).toNat = baseOff := by
                  rw [bv64_add_c outOff 32#64 32 (h := by omega)]; exact hBaseDef.symm
                have hCevOff64 : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64).toNat =
                    cevOff := by
                  have := hBaseDef
                  have := hCevDef
                  bv_omega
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
                      peel_blocks
                      have hFailAll : ∀ w' m', w'.length = wmem.length →
                          (∀ k < gmOff, w'[k]? = wmem[k]?) →
                          (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length →
                            w'[k]? = wmem[k]?) →
                          CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m' :=
                        fun w' m' h1 h2 h3 hm' =>
                          hPost false w' m' h1 h2 (fun i hi1 hi2 => h3 i hi1 (by omega))
                            (fun hf => Bool.noConfusion hf) (cevMemInv_restore hm')
                      have hFail0 : Q (false, ()) ml := hFailAll wmem_c ml hwclen hEqLt hEqGe hm_c
                      refine FC.Ext.wp_join0 (fun m_j1 => m_j1 = ml) ?_ ?_
                      · rintro _ m_j1 hm_j1
                        subst m_j1
                        peel_blocks
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hnb64 : (BitVec.ofNat 64 nCev).toNat = nCev := by bv_omega
                            by_cases hdone : (ev_i == BitVec.ofNat 64 nCev)
                            · rw [hdone]
                              exact hPost true wmem_c ml hwclen hEqLt
                                (fun i hi1 hi2 => hEqGe i hi1 (by omega))
                                (fun _ => hSound) (cevMemInv_restore hm_c)
                            · rw [Bool.eq_false_iff.mpr hdone]
                              exact hFail0
                      · intro _ hJs1
                        have hJs10 : _ := hJs1 ml rfl
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hevLt : ev_i.toNat < nCev := by
                                have h1 : ev_i.toNat < (BitVec.ofNat 64 nCev).toNat := by
                                  assumption
                                bv_omega
                              have hCrefBnd : cref64.toNat + 3 ≤ h.arena_len.toNat := by
                                have hle : (cref64 + 3#64).toNat ≤ h.arena_len.toNat := by
                                  assumption
                                have := bv64_add_c cref64 3#64 3 (h := by omega)
                                omega
                              have hCrefInRefs := hCrefRefs hCrefBnd
                              have hCevAddr :
                                  (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                    ev_i * 12#64).toNat + 12 ≤ gmOff := by
                                have hcend := hCevEnd
                                unfold vxgCevOff at hcend
                                have : cevOff = outOff.toNat + 32 + 32 * nBase := hCevDef
                                bv_omega
                              have hCevRd :
                                  (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                    ev_i * 12#64).toNat + 4 ≤ wmem_c.length := by omega
                              have hwf64 : wmem_c.length < 2 ^ 64 := by omega
                              refine cev_vg_rd32 hRd32 hCevRd hwf64 hm_c ?_
                              generalize hEvCrefEq : rdU32At wmem_c
                                (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                  ev_i * 12#64).toNat = evCref32
                              refine FC.Ext.wp_join0 (fun m_j2 => m_j2 = ml) ?_ ?_
                              · rintro _ m_j2 hm_j2
                                subst m_j2
                                peel_blocks
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hNxt :=
                                        cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                                      have hCrefTrunc :
                                          (BitVec.setWidth 32 cref64).toNat = cref64.toNat := by
                                        bv_omega
                                      refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
                                      rw [hCrefTrunc]
                                      have hNxt64 := bv64_sw32_nat
                                        (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat)
                                        (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => rw [hNxt64]; omega
                                        · ftactic =>
                                            refine ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe,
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
                                        have hNxt64 := bv64_sw32_nat nxt (by omega)
                                        have hev1 := bv64_add_c ev_i 1#64 1 (h := by omega)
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
