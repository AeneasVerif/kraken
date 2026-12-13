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
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `vg_check_clause_evs`
(`Vibesat.Proofs.XorGaussWasm.vg_check_clause_evs`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

private c0_subexpr! vgCevVerifyRecSub from Part1.vg_check_clause_evs_body at [
  letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
  letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
  letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2]

private c0_subexpr! vgCevCheckBaseSub from vgCevVerifyRecSub at [
  loadSkip 1, letSkip 3, loadSkip 1, letSkip 3, jnzF, letSkip 1, jnzF, letSkip 4, jnzF,
  letSkip 1, callSkip 1, letSkip 1, callSkip 1]

private c0_subexpr! vgCevPopMaskSub from vgCevCheckBaseSub at [
  letSkip 2, jnzF, letSkip 3, callSkip 1, letSkip 1, jnzF, letSkip 1, callSkip 1,
  letSkip 1, callSkip 1]

private noncomputable def vgCevPopAndMaskExpr (hp memBase recAddr gotMaskAddr nCev64
    cref64 i64v : Val i64) (h : FullHdr)
    (sz32 k32 rhs32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevPopMaskSub hp memBase gotMaskAddr nCev64
    h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v
    targetCref32 sz32 bidx32 mask32 recAddr k32 rhs32

private noncomputable def vgCevCheckMaskK := vgCevCheckMaskSub
private noncomputable def vgCevPopMaskK := vgCevPopMaskSub

private c0_subexpr_slice! vgCevPopMaskSlice from vgCevPopMaskSub at []
  cut [kMask at [letSkip 2, jnzF, callSkip 1, letSkip 3, jnzF]]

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
  unfold vgCevPopAndMaskExpr
  refine wp_slice_opaque
    (k0 := vgCevCheckMaskK hp memBase gotMaskAddr (BitVec.ofNat 64 nCev)
      h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v targetCref32 sz32 bidx32 mask32
      recAddr k32)
    (vgCevPopMaskSlice_eq hp memBase gotMaskAddr (BitVec.ofNat 64 nCev)
      h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v targetCref32 sz32 bidx32 mask32
      recAddr k32 rhs32)
    fun kMask hkMask => ?_
  unfold vgCevPopMaskSlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        have hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat := by
          have hk5 : k32.toNat ≤ 5 := by omega
          have h2k : 2 ^ k32.toNat < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
          rw [← hkEq]; wnf_omega
        refine wasm_vg_popcnt32 hPop ?_
        sym =>
          fstep; fstep; fstep; fstep
          · fstep; ftactic => exact hFail0
          · ftactic =>
              have hPopOk :
                  (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
                  (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1 := by
                have hbv : (swarPopcnt32 mask32 &&& 1) = (rhs32 ^^^ 1) := ‹_›
                have hbm : BitVec.ofNat 32 mask32.toNat = mask32 := by simp
                have hv := congrArg BitVec.toNat hbv
                rw [BitVec.toNat_xor, show (1 : BitVec 32).toNat = 1 from rfl, hRhsEq] at hv
                rw [hbm, hFrame.2.2.1]; simpa using hv
              rw [hkMask.eq]
              unfold vgCevCheckMaskK
              exact cev_check_mask_and_scan_wp hRd32 hNext hx hwclen hEqLt hEqGe
                hGotAddr hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hknd3_w
                hMaskLt hPopOk hFrame hBaseWf hSound hCrefInRefs hNotGarb hSzEq
                hCrefSzBound hm_c hFail hOuter

private noncomputable def vgCevCheckBaseRecExpr (hp memBase baseOff64 gotMaskAddr nBase64
    cref64 i64v nCev64 : Val i64) (h : FullHdr)
    (sz32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevCheckBaseSub hp memBase gotMaskAddr nBase64 nCev64 baseOff64
    h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v
    targetCref32 sz32 bidx32 mask32

private noncomputable def vgCevCheckBaseK := vgCevCheckBaseSub

private c0_subexpr_slice! vgCevCheckBaseSlice from vgCevCheckBaseSub at []
  cut [kPop at [letSkip 2, jnzF, letSkip 3, callSkip 1, letSkip 1, jnzF,
         letSkip 1, callSkip 1, letSkip 1, callSkip 1]]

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
  unfold vgCevCheckBaseRecExpr
  refine wp_slice_opaque
    (k0 := vgCevPopMaskK hp memBase gotMaskAddr (BitVec.ofNat 64 nCev)
      h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v targetCref32 sz32 bidx32 mask32)
    (vgCevCheckBaseSlice_eq hp memBase gotMaskAddr (BitVec.ofNat 64 nBase)
      (BitVec.ofNat 64 nCev) baseOff64 h.cur_vars h.values h.arena (outerJ, ())
      cref64 i64v targetCref32 sz32 bidx32 mask32)
    fun kPop hkPop => ?_
  unfold vgCevCheckBaseSlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        have hbLt : bidx32.toNat < nBase := by wnf_omega
        have hmul32 : (BitVec.setWidth 64 bidx32 * 32).toNat = 32 * bidx32.toNat := by wnf_omega
        have hRecAddr : (baseOff64 + BitVec.setWidth 64 bidx32 * 32).toNat =
            baseOff + 32 * bidx32.toNat := by
          rw [bv64_add_nat baseOff64 _ (by rw [hBaseOff, hmul32]; omega), hBaseOff, hmul32]
        have hRecBnd : baseOff + 32 * bidx32.toNat + 32 ≤ gmOff := by
          have := Nat.mul_le_mul_left 32 (by omega : bidx32.toNat + 1 ≤ nBase); omega
        refine wasm_vg_rd8 hRd8 (P := CevCarvedMem hp h ext vs)
          (by rw [hRecAddr]; omega) hwf64 hm_c ?_
        sym =>
          fsteps_nogrp
          · ftactic => exact hFail0
          · ftactic =>
              have hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3 := by
                dsimp only [baseRecKind]
                rw [← rdU8_eq_of_lt hEqLt (off := baseOff + 32 * bidx32.toNat) (by omega)]
                have h3 : BitVec.ofNat 32
                    (rdU8 wmem_c (baseOff64.toNat + bidx32.toNat * 32)).toNat = 3 := ‹_›
                rw [show baseOff64.toNat + bidx32.toNat * 32 = baseOff + 32 * bidx32.toNat from
                  by omega] at h3
                have := congrArg BitVec.toNat h3
                rwa [bv32_ofNat_u8_toNat] at this
              have hwfB := hBaseWf bidx32.toNat hbLt
              have hkLe5 : baseRecK wmem baseOff bidx32.toNat ≤ 5 := by
                dsimp only [BaseRecWf] at hwfB; rw [hknd3_w] at hwfB
                simp only [show (3 = 1) = False by decide, ↓reduceIte] at hwfB
                rcases hwfB.2.1 with ⟨h2, _⟩ | ⟨_, _, h5⟩ <;> omega
              have hFrame := baseRec_frame_eq hEqLt hRecBnd hkLe5
              have hRec1 : (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 1).toNat =
                  baseOff + 32 * bidx32.toNat + 1 := by
                rw [bv64_add_c _ 1 1 (h := by omega), hRecAddr]
              refine wasm_vg_rd8 hRd8 (P := CevCarvedMem hp h ext vs)
                (by rw [hRec1]; omega) hwf64 hm_c ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  have hRec2 : (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 2).toNat =
                      baseOff + 32 * bidx32.toNat + 2 := by
                    rw [bv64_add_c _ 2 2 (h := by omega), hRecAddr]
                  refine wasm_vg_rd8 hRd8 (P := CevCarvedMem hp h ext vs)
                    (by rw [hRec2]; omega) hwf64 hm_c ?_
                  have hkEq : (BitVec.ofNat 32 (rdU8 wmem_c
                      (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 1).toNat).toNat).toNat
                      = baseRecK wmem baseOff bidx32.toNat := by
                    dsimp only [baseRecK]
                    rw [bv32_ofNat_u8_toNat, hRec1, rdU8_eq_of_lt hEqLt (by omega)]
                  have hRhsEq : (BitVec.ofNat 32 (rdU8 wmem_c
                      (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 2).toNat).toNat).toNat
                      = (baseRecRhs wmem baseOff bidx32.toNat).toNat := by
                    dsimp only [baseRecRhs]
                    rw [bv32_ofNat_u8_toNat, hRec2, rdU8_eq_of_lt hEqLt (by omega)]; wnf_omega
                  rw [hkPop.eq]
                  unfold vgCevPopMaskK
                  exact cev_check_pop_and_mask_wp hRd32 hPop hNext hx hwclen hEqLt hEqGe
                    hGotAddr hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hRhsEq hknd3_w hFrame
                    hBaseWf hSound hCrefInRefs hNotGarb hSzEq hCrefSzBound hm_c hFail hOuter

private noncomputable def vgCevVerifyRecExpr (hp memBase baseOff64 gotMaskAddr nBase64
    cevAddr64 cref64 i64v nCev64 addr0 : Val i64) (h : FullHdr)
    (targetCref32 : Val i32) (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevVerifyRecSub hp memBase gotMaskAddr nBase64 nCev64 baseOff64
    h.cur_vars h.values h.arena h.arena_len (outerJ, ()) cref64 i64v
    cevAddr64 targetCref32 addr0

private noncomputable def vgCevVerifyRecK := vgCevVerifyRecSub

private c0_subexpr_slice! vgCevVerifyRecSlice from vgCevVerifyRecSub at []
  cut [kBase at [loadSkip 1, letSkip 3, loadSkip 1, letSkip 3, jnzF, letSkip 1, jnzF,
         letSkip 4, jnzF, letSkip 1, callSkip 1, letSkip 1, callSkip 1]]

private c0_subexpr_slice! vgCevEntrySlice from Part1.vg_check_clause_evs_body at []
  cut [kVerify at [letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
         letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
         letSkip 1, loadSkip 1, body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
         letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2]]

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
  have hCrLt : cref64.toNat < vs.arena.length := by omega
  have hCr2Lt : cref64.toNat + 2 < vs.arena.length := by omega
  have hCr2Bv : (cref64 + 2#64).toNat < vs.arena.length := by
    rw [bv64_add_c cref64 2#64 2 (h := by omega)]; exact hCr2Lt
  unfold vgCevVerifyRecExpr
  refine wp_slice_opaque
    (k0 := vgCevCheckBaseK hp memBase gotMaskAddr (BitVec.ofNat 64 nBase)
      (BitVec.ofNat 64 nCev) baseOff64 h.cur_vars h.values h.arena (outerJ, ())
      cref64 i64v targetCref32)
    (vgCevVerifyRecSlice_eq hp memBase gotMaskAddr (BitVec.ofNat 64 nBase)
      (BitVec.ofNat 64 nCev) baseOff64 h.cur_vars h.values h.arena h.arena_len (outerJ, ())
      cref64 i64v cevAddr64 targetCref32 (h.arena + cref64 * 4#64))
    fun kBase hkBase => ?_
  unfold vgCevVerifyRecSlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic => exact hFail0
    · ftactic =>
        dsimp +zetaDelta only at *
        have hCr2Eq : vs.arena[(cref64 + 2).toNat]'(by wnf_omega) =
            vs.arena[cref64.toNat + 2]'hCr2Lt := by
          congr 1; wnf_omega
        have hAnd0 : (vs.arena[cref64.toNat]'hCrLt) &&& (524288#32 ||| 4194304#32) = 0#32 := by
          simpa using ‹(vs.arena[cref64.toNat]'_) &&& _ = 0›
        have hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false := by
          have h524 := bv32_and_524288_eq_zero hAnd0
          simp only [arenaClauseGarb, arenaHdr, List.getElem?_eq_getElem hCrLt, Option.getD_some]
          rw [show (0x00080000#32 : BitVec 32) = 524288#32 from rfl, h524]; decide
        let sz32 := vs.arena[cref64.toNat + 2]'hCr2Lt
        have hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat := by
          simp only [arenaClauseSize, List.getElem?_eq_getElem hCr2Lt, Option.getD_some, sz32]
        have hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat := by
          try rw [hCr2Eq] at *
          dsimp only [sz32] at *; wnf_omega
        refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs)
          (by rw [bv64_add_c cevAddr64 4 4 (h := by omega)]; omega) hwf64 hm_c ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wasm_vg_rd16 hRd16 (P := CevCarvedMem hp h ext vs)
              (by rw [bv64_add_c cevAddr64 8 8 (h := by omega)]; omega) hwf64 hm_c ?_
            try rw [hCr2Eq]
            rw [hkBase.eq]
            unfold vgCevCheckBaseK
            exact cev_check_base_rec_wp hRd32 hRd8 hPop hNext hx hwclen hEqLt hEqGe
              hBaseOff hGotAddr hGmBound hGmCap hw64 hnBase32 hBaseWf hSound hCrefInRefs
              hNotGarb hSzEq hCrefSzBound hm_c hFail hOuter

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
  clear hm0
  have hOut8Eq : (outOff + 8#64).toNat = outOff.toNat + 8 :=
    bv64_add_c outOff 8#64 8 (h := by omega)
  have hOut12Eq : (outOff + 12#64).toNat = outOff.toNat + 12 :=
    bv64_add_c outOff 12#64 12 (h := by omega)
  have hOut8 : (outOff + 8#64).toNat + 4 ≤ wmem.length := by omega
  have hOut12 : (outOff + 12#64).toNat + 4 ≤ wmem.length := by omega
  refine FC.Ext.func_wp_eq (vgCevEntrySlice_eq hp memBase outOff gotMaskAddr) ?_
  refine wp_slice_opaque (k0 := vgCevVerifyRecK hp memBase gotMaskAddr) rfl
    fun kVerify hkVerify => ?_
  unfold vgCevEntrySlice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs) hOut8 hw64 hm_init ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs) hOut12 hw64 hm_init ?_
          have hm_hdr : ((Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
              array (t := i32) h.arena vs.arena ⋆ CevRestMem hp h ext vs) ⋆
              bytes memBase wmem ⋆ R) m := by
            rw [← cevCarvedMem_hdr_eq]; exact hm_init
          clear hm_init
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hm_init : CevMemInv hp h ext vs memBase R wmem m := by
                  dsimp only [CevMemInv]; rw [cevCarvedMem_hdr_eq]; exact hm_hdr
                exact hPost true wmem m rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
                  (fun _ => hSound0) (cevMemInv_restore hm_init)
            · ftactic =>
                have hm_init : CevMemInv hp h ext vs memBase R wmem m := by
                  dsimp only [CevMemInv]; rw [cevCarvedMem_hdr_eq]; exact hm_hdr
                clear hm_hdr
                have hnBaseEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 8#64).toNat) =
                    BitVec.ofNat 64 nBase := by
                  rw [hOut8Eq]; dsimp only [nBase, vxgNBase]; wnf_omega
                have hnCevEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 12#64).toNat) =
                    BitVec.ofNat 64 nCev := by
                  rw [hOut12Eq]; dsimp only [nCev, vxgNCev]; wnf_omega
                have hBaseOff64 : (outOff + 32#64).toNat = baseOff := by
                  rw [bv64_add_c outOff 32#64 32 (h := by omega)]; exact hBaseDef.symm
                let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop :=
                  fun (cref64, ev_i, _prevCref, ()) ml =>
                  ∃ wmem_c : List UInt8,
                    wmem_c.length = wmem.length ∧
                    (∀ k < gmOff, wmem_c[k]? = wmem[k]?) ∧
                    (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → wmem_c[k]? = wmem[k]?) ∧
                    GotMaskSound wmem_c baseOff gmOff nBase F_cur ∧
                    ev_i.toNat ≤ nCev ∧
                    cref64.toNat ≤ h.arena_len.toNat ∧
                    (cref64.toNat + 3 ≤ h.arena_len.toNat →
                      cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
                    CevMemInv hp h ext vs memBase R wmem_c ml
                dsimp (config := { zeta := false }) only [Prod.fst, Prod.snd]
                rw [hnBaseEq, hnCevEq]
                refine wp_loop_inv (ts := [i64, i64, i32]) Inv
                  (fun (cref64, ev_i, _, ()) _ =>
                    (h.arena_len.toNat - cref64.toNat) + (nCev - ev_i.toNat)) ?_ ?_
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨wmem, rfl, (fun _ _ => rfl), (fun _ _ _ => rfl), hSound0,
                        Nat.zero_le _, Nat.zero_le _,
                        (fun h3 => cev_arenaRefs_zero hx.inv.witness.arena h3), hm_init⟩
                · rintro J ⟨cref64, ev_i, prevCref, ⟨⟩⟩ ml
                    ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe, hCrefLe, hCrefRefs, hm_c⟩ hJRec
                  peel_blocks
                  have hFailAll : ∀ w' m', w'.length = wmem.length →
                      (∀ k < gmOff, w'[k]? = wmem[k]?) →
                      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
                      CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m' :=
                    fun w' m' h1 h2 h3 hm' =>
                      hPost false w' m' h1 h2 (fun i hi1 hi2 => h3 i hi1 (by omega))
                        (fun hf => Bool.noConfusion hf) (cevMemInv_restore hm')
                  have hFail0 : Q (false, ()) ml := hFailAll wmem_c ml hwclen hEqLt hEqGe hm_c
                  refine wp_join0 (fun m_j1 => m_j1 = ml) ?_ ?_
                  · intro _ m_j1 hm_j1
                    subst m_j1
                    peel_blocks
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        by_cases hdone : ev_i = BitVec.ofNat 64 nCev
                        · rw [beq_iff_eq.mpr hdone]
                          exact hPost true wmem_c ml hwclen hEqLt
                            (fun i hi1 hi2 => hEqGe i hi1 (by omega))
                            (fun _ => hSound) (cevMemInv_restore hm_c)
                        · rw [beq_false_of_ne hdone]; exact hFail0
                  · intro Js1 hJs1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hevLt : ev_i.toNat < nCev := by wnf_omega
                          have hCrefBnd : cref64.toNat + 3 ≤ h.arena_len.toNat := by wnf_omega
                          have hCrefInRefs := hCrefRefs hCrefBnd
                          have hCevAddr : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                              ev_i * 12#64).toNat + 12 ≤ gmOff := by
                            have hcend := hCevEnd
                            unfold vxgCevOff at hcend
                            have : cevOff = outOff.toNat + 32 + 32 * nBase := hCevDef
                            wnf_omega
                          have hCevRd : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                              ev_i * 12#64).toNat + 4 ≤ wmem_c.length := by omega
                          have hwf64 : wmem_c.length < 2 ^ 64 := by omega
                          refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs)
                            hCevRd hwf64 hm_c ?_
                          generalize rdU32At wmem_c
                            (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                              ev_i * 12#64).toNat = evCref32
                          refine wp_join0 (fun m_j2 => m_j2 = ml) ?_ ?_
                          · intro _ m_j2 hm_j2
                            subst m_j2
                            peel_blocks
                            have hOuter : ∀ w' m', w'.length = wmem.length →
                                (∀ k < gmOff, w'[k]? = wmem[k]?) →
                                (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
                                GotMaskSound w' baseOff gmOff nBase F_cur →
                                CevMemInv hp h ext vs memBase R w' m' →
                                ∀ nxt : Nat,
                                  nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
                                  nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
                                  J (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), ev_i + 1#64,
                                    evCref32, ()) m' := by
                              intro w' m' hw' heq1 heq2 hs' hm' nxt hnxtEq hle hlt
                              have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                              have hNxt64 := bv64_sw32_nat nxt (by omega)
                              have hev1 := bv64_add_c ev_i 1#64 1 (h := by omega)
                              apply hJRec
                              · dsimp only; rw [hNxt64, hev1]; omega
                              · refine ⟨w', hw', heq1, heq2, hs', by rw [hev1]; omega,
                                  by rw [hNxt64]; exact hle,
                                  (fun h3 => by rw [hNxt64, hnxtEq] at h3 ⊢; exact hNxt.2.2 h3),
                                  hm'⟩
                            sym =>
                              fstep; fstep; fstep
                              · fstep
                                ftactic =>
                                  have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                                  have hCrefTrunc :
                                      (BitVec.setWidth 32 cref64).toNat = cref64.toNat := by
                                    wnf_omega
                                  dsimp (config := { zeta := false }) only [Prod.fst, Prod.snd]
                                  refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
                                  rw [hCrefTrunc]
                                  have hNxt64 := bv64_sw32_nat
                                    (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat)
                                    (by omega)
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply hJRec
                                      · dsimp only; rw [hNxt64]; omega
                                      · exact ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe,
                                          by rw [hNxt64]; exact hNxt.2.1,
                                          fun h3 => by rw [hNxt64] at h3 ⊢; exact hNxt.2.2 h3, hm_c⟩
                              · fstep; fstep; fstep
                                · fstep; ftactic => exact hFail0
                                · fstep; fstep
                                  ftactic =>
                                    dsimp (config := { zeta := false }) only [Prod.fst, Prod.snd]
                                    rw [hkVerify.eq]
                                    unfold vgCevVerifyRecK
                                    exact cev_verify_rec_wp hRd32 hRd16 hRd8 hPop hNext hx rfl
                                      hwclen hEqLt hEqGe hBaseOff64 hGotAddr hCevAddr hGmBound
                                      hGmCapW hw32 hnBase32 hBaseWf hSound hCrefInRefs hCrefBnd
                                      hm_c hFailAll hOuter
                          · intro Js2 hJs2
                            sym =>
                              fsteps_nogrp
                              · ftactic => exact hFail0
                              · ftactic => rfl
                              · ftactic => rfl
                      · ftactic => rfl
                      · ftactic => rfl

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
