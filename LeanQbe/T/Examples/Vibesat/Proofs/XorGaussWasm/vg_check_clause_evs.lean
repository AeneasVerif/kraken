/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Arena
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
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

private theorem mul_succ_le {c b n : Nat} (h : b < n) : c * b + c ≤ c * n :=
  (Nat.mul_succ c b).symm ▸ Nat.mul_le_mul_left c h

private theorem rec_end_le {baseOff b nBase gmOff : Nat}
    (hb : b < nBase) (hGm : baseOff + 32 * nBase ≤ gmOff) :
    baseOff + 32 * b + 32 ≤ gmOff := by
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (mul_succ_le hb) baseOff) hGm

private theorem bv32_sw64_eq_ofNat (x : BitVec 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [bv_sw64_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))])

private theorem bv64_mul_const_toNat (x : BitVec 64) (c : Nat) (hc : c < 2 ^ 64)
    (h : c * x.toNat < 2 ^ 64) : (x * BitVec.ofNat 64 c).toNat = c * x.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mul_comm, Nat.mod_eq_of_lt h]

private theorem bv64_add_le_of_le {x : BitVec 64} {k sz lim wlen : Nat} (kBv : BitVec 64)
    (hk : kBv.toNat = k) (hks : k + sz ≤ lim) (hlim : x.toNat + lim ≤ wlen)
    (hw64 : wlen < 2 ^ 64) :
    (x + kBv).toNat = x.toNat + k ∧ (x + kBv).toNat + sz ≤ wlen := by
  have h1 : x.toNat + k + sz ≤ wlen :=
    Nat.le_trans (Nat.add_assoc x.toNat k sz ▸ Nat.add_le_add_left hks x.toNat) hlim
  have h2 := bv64_add_c x kBv k hk
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ sz) h1) hw64)
  exact ⟨h2, h2.symm ▸ h1⟩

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

private def CevFailPost (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals)
    (memBase : BitVec 64) (R : Mem 64 → Prop) (wmem : List UInt8) (gmOff nBase : Nat)
    (Q : Post [.bool]) : Prop :=
  ∀ w' m', w'.length = wmem.length → (∀ k < gmOff, w'[k]? = wmem[k]?) →
    (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
    CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m'

private def CevOuterPost (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (memBase cref64 i64v : BitVec 64)
    (targetCref32 : BitVec 32) (R : Mem 64 → Prop) (wmem : List UInt8)
    (baseOff gmOff nBase : Nat) (outerJ : Cont [i64, i64, i32]) : Prop :=
  ∀ w' m', w'.length = wmem.length → (∀ k < gmOff, w'[k]? = wmem[k]?) →
    (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
    GotMaskSound w' baseOff gmOff nBase F_cur → CevMemInv hp h ext vs memBase R w' m' →
    ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
      nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
      outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) m'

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
    (hFail : CevFailPost hp h ext vs memBase R wmem gmOff nBase Q)
    (hOuter : CevOuterPost F_cur hp h ext vs memBase cref64 i64v targetCref32 R wmem
      baseOff gmOff nBase outerJ) :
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
          have hc : mask32.toNat < 2 ^ k32.toNat % 2 ^ 32 := ‹_›
          rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide)
            (Nat.lt_of_le_of_lt (hkEq ▸ hkLe5) (by decide))), hkEq] at hc
          exact hc
        refine wasm_vg_popcnt32 hPop ?_
        sym =>
          fstep; fstep; fstep; fstep
          · fstep; ftactic => exact hFail0
          · ftactic =>
              have hPopOk :
                  (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
                  (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1 := by
                have hbv : (swarPopcnt32 mask32 &&& 1) = (rhs32 ^^^ 1) := ‹_›
                have hbm : BitVec.ofNat 32 mask32.toNat = mask32 :=
                  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask32.isLt])
                have hv := congrArg BitVec.toNat hbv
                rw [BitVec.toNat_xor, show (1 : BitVec 32).toNat = 1 from rfl, hRhsEq] at hv
                rw [hbm, hFrame.2.2.1]; exact hv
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
    (hFail : CevFailPost hp h ext vs memBase R wmem gmOff nBase Q)
    (hOuter : CevOuterPost F_cur hp h ext vs memBase cref64 i64v targetCref32 R wmem
      baseOff gmOff nBase outerJ) :
    wp Γ Q X (vgCevCheckBaseRecExpr hp memBase baseOff64 gotMaskAddr (BitVec.ofNat 64 nBase)
      cref64 i64v (BitVec.ofNat 64 nCev) h sz32 bidx32 mask32 targetCref32 outerJ) ml := by
  have hwf64 : wmem_c.length < 2 ^ 64 := hwclen.symm ▸ Nat.lt_trans hw64 (by decide)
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
        have hbLt : bidx32.toNat < nBase := ‹_›
        have hRecBnd : baseOff + 32 * bidx32.toNat + 32 ≤ gmOff := rec_end_le hbLt hGmBound
        have hRecW : baseOff + 32 * bidx32.toNat + 32 ≤ wmem_c.length :=
          Nat.le_trans hRecBnd (Nat.le_trans (Nat.le_add_right _ _) (hwclen.symm ▸ hGmCap))
        have hRecAddr : (baseOff64 + BitVec.setWidth 64 bidx32 * 32).toNat =
            baseOff + 32 * bidx32.toNat := by
          have hlt64 : baseOff64.toNat + 32 * (BitVec.setWidth 64 bidx32).toNat < 2 ^ 64 := by
            rw [hBaseOff, bv_sw64_nat]
            exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 32) hRecW) hwf64
          rw [bv64_rec_eq baseOff64 (BitVec.setWidth 64 bidx32) hlt64, hBaseOff, bv_sw64_nat]
        refine wasm_vg_rd8 hRd8 (P := CevCarvedMem hp h ext vs)
          (hRecAddr.symm ▸ Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 32) _) hRecW)
          hwf64 hm_c ?_
        sym =>
          fsteps_nogrp
          · ftactic => exact hFail0
          · ftactic =>
              have hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3 := by
                dsimp only [baseRecKind]
                rw [← rdU8_eq_of_lt hEqLt (off := baseOff + 32 * bidx32.toNat)
                  (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hRecBnd)]
                have h3 : BitVec.ofNat 32
                    (rdU8 wmem_c (baseOff64.toNat + bidx32.toNat * 32)).toNat = 3 := ‹_›
                rw [hBaseOff, Nat.mul_comm bidx32.toNat 32] at h3
                have := congrArg BitVec.toNat h3
                rwa [bv32_ofNat_u8_toNat] at this
              have hkLe5 : baseRecK wmem baseOff bidx32.toNat ≤ 5 :=
                baseRecWf_k_le5 (hBaseWf bidx32.toNat hbLt)
              have hFrame := baseRec_frame_eq hEqLt hRecBnd hkLe5
              have ⟨hRec1, hRec1W⟩ := bv64_add_le_of_le (k := 1) (sz := 1) (lim := 32) 1 rfl
                (by decide) (hRecAddr.symm ▸ hRecW) hwf64
              rw [hRecAddr] at hRec1
              refine wasm_vg_rd8 hRd8 (P := CevCarvedMem hp h ext vs) hRec1W hwf64 hm_c ?_
              sym =>
                fsteps_nogrp
                ftactic =>
                  have ⟨hRec2, hRec2W⟩ := bv64_add_le_of_le (k := 2) (sz := 1) (lim := 32) 2 rfl
                    (by decide) (hRecAddr.symm ▸ hRecW) hwf64
                  rw [hRecAddr] at hRec2
                  refine wasm_vg_rd8 hRd8 (P := CevCarvedMem hp h ext vs) hRec2W hwf64 hm_c ?_
                  have hkEq : (BitVec.ofNat 32 (rdU8 wmem_c
                      (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 1).toNat).toNat).toNat
                      = baseRecK wmem baseOff bidx32.toNat := by
                    dsimp only [baseRecK]
                    rw [bv32_ofNat_u8_toNat, hRec1, rdU8_eq_of_lt hEqLt
                      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 32) _) hRecBnd)]
                  have hRhsEq : (BitVec.ofNat 32 (rdU8 wmem_c
                      (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 2).toNat).toNat).toNat
                      = (baseRecRhs wmem baseOff bidx32.toNat).toNat := by
                    dsimp only [baseRecRhs]
                    rw [bv32_ofNat_u8_toNat, hRec2, rdU8_eq_of_lt hEqLt
                      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 32) _) hRecBnd),
                      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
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
    (hFail : CevFailPost hp h ext vs memBase R wmem gmOff nBase Q)
    (hOuter : CevOuterPost F_cur hp h ext vs memBase cref64 i64v targetCref32 R wmem
      baseOff gmOff nBase outerJ) :
    wp Γ Q X (vgCevVerifyRecExpr hp memBase baseOff64 gotMaskAddr (BitVec.ofNat 64 nBase)
      cevAddr64 cref64 i64v (BitVec.ofNat 64 nCev) addr0 h targetCref32 outerJ) ml := by
  subst hAddr0
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 :=
    Nat.lt_of_le_of_lt hx.bounds.dense.arena_len_le hx.bounds.dense.arena_cap_lt
  have hArenaLen : vs.arena.length = h.arena_cap.toNat := hx.lens .arena (by decide)
  have hArenaArr : h.arena_len.toNat ≤ vs.arena.length := by
    rw [hArenaLen]; exact hx.bounds.dense.arena_len_le
  have hwf64 : wmem_c.length < 2 ^ 64 := hwclen.symm ▸ Nat.lt_trans hw64 (by decide)
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  have hCr3Arr : cref64.toNat + 3 ≤ vs.arena.length := Nat.le_trans hCrefBnd hArenaArr
  have hCrLt : cref64.toNat < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hCr3Arr
  have hCr2Lt : cref64.toNat + 2 < vs.arena.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hCr3Arr
  have hCr2Nat : (cref64 + 2#64).toNat = cref64.toNat + 2 :=
    bv64_add_c cref64 2#64 2 rfl
      (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _)
        hCrefBnd) hArenaCap) (by decide))
  have hCr2Bv : (cref64 + 2#64).toNat < vs.arena.length := hCr2Nat.symm ▸ hCr2Lt
  have hCevW : cevAddr64.toNat + 12 ≤ wmem_c.length :=
    Nat.le_trans hCevAddr (Nat.le_trans (Nat.le_add_right _ _) (hwclen.symm ▸ hGmCap))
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
        have hCr2Eq : vs.arena[(cref64 + 2).toNat]'hCr2Bv =
            vs.arena[cref64.toNat + 2]'hCr2Lt := by
          congr 1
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
          exact ‹cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat›
        have ⟨_, hCev4W⟩ := bv64_add_le_of_le (k := 4) (sz := 4) (lim := 12) 4 rfl (by decide)
          hCevW hwf64
        have ⟨_, hCev8W⟩ := bv64_add_le_of_le (k := 8) (sz := 2) (lim := 12) 8 rfl (by decide)
          hCevW hwf64
        refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs) hCev4W hwf64 hm_c ?_
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wasm_vg_rd16 hRd16 (P := CevCarvedMem hp h ext vs) hCev8W hwf64 hm_c ?_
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
  have hGmBound : baseOff + 32 * nBase ≤ gmOff := Nat.le_trans (Nat.le_add_right _ _) hCevEnd
  have hw32 : wmem.length < 2 ^ 32 := hwlen.symm ▸ hCap32
  have hw64 : wmem.length < 2 ^ 64 := Nat.lt_trans hw32 (by decide)
  have hBaseCap : outOff.toNat + 32 ≤ gmOff := Nat.le_trans (Nat.le_add_right _ _) hGmBound
  have hGmCapW : gmOff + 4 * nBase ≤ wmem.length := hwlen.symm ▸ hGmCap
  have hOut32W : outOff.toNat + 32 ≤ wmem.length :=
    Nat.le_trans hBaseCap (Nat.le_trans (Nat.le_add_right _ _) hGmCapW)
  have hnBase32 : nBase < 2 ^ 32 := (rdU32At wmem (outOff.toNat + 8)).isLt
  have hnCev32 : nCev < 2 ^ 32 := (rdU32At wmem (outOff.toNat + 12)).isLt
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 :=
    Nat.lt_of_le_of_lt hx.bounds.dense.arena_len_le hx.bounds.dense.arena_cap_lt
  rw [cevCarvedMem_eq] at hm0
  have hm_init : CevMemInv hp h ext vs memBase R wmem m := by
    unfold wasmMemBytes at hm0; exact hm0
  clear hm0
  have ⟨hOut8Eq, hOut8⟩ := bv64_add_le_of_le (k := 8) (sz := 4) (lim := 32) 8#64 rfl (by decide)
    hOut32W hw64
  have ⟨hOut12Eq, hOut12⟩ := bv64_add_le_of_le (k := 12) (sz := 4) (lim := 32) 12#64 rfl (by decide)
    hOut32W hw64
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
                  rw [hOut8Eq]; exact bv32_sw64_eq_ofNat _
                have hnCevEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 12#64).toNat) =
                    BitVec.ofNat 64 nCev := by
                  rw [hOut12Eq]; exact bv32_sw64_eq_ofNat _
                have hBaseOff64 : (outOff + 32#64).toNat = baseOff :=
                  bv64_add_c outOff 32#64 32 rfl (Nat.lt_of_le_of_lt hOut32W hw64)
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
                  have hFailAll : CevFailPost hp h ext vs memBase R wmem gmOff nBase Q :=
                    fun w' m' h1 h2 h3 hm' =>
                      hPost false w' m' h1 h2 (fun i hi1 hi2 => h3 i hi1 (hwlen.symm ▸ hi2))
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
                            (fun i hi1 hi2 => hEqGe i hi1 (hwlen.symm ▸ hi2))
                            (fun _ => hSound) (cevMemInv_restore hm_c)
                        · rw [beq_false_of_ne hdone]; exact hFail0
                  · intro Js1 hJs1
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hevLt : ev_i.toNat < nCev :=
                            Nat.mod_eq_of_lt (Nat.lt_trans hnCev32 (by decide : 2 ^ 32 < 2 ^ 64)) ▸
                              ‹ev_i.toNat < nCev % 2 ^ 64›
                          have hCrefBnd : cref64.toNat + 3 ≤ h.arena_len.toNat := ‹_›
                          have hCrefInRefs := hCrefRefs hCrefBnd
                          have hwf64 : wmem_c.length < 2 ^ 64 := hwclen.symm ▸ hw64
                          have hCevAddr : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                              ev_i * 12#64).toNat + 12 ≤ gmOff := by
                            have h12ev : cevOff + 12 * ev_i.toNat + 12 ≤ gmOff := by
                              rw [Nat.add_assoc]
                              exact Nat.le_trans
                                (Nat.add_le_add_left (mul_succ_le (c := 12) hevLt) cevOff) hCevEnd
                            have hGm64 : gmOff < 2 ^ 64 :=
                              Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hGmCapW) hw64
                            have hCevOff64 : (outOff + 32#64 +
                                BitVec.ofNat 64 nBase * 32#64).toNat = cevOff := by
                              have hnb : (BitVec.ofNat 64 nBase).toNat = nBase :=
                                Common.bv64_ofNat_toNat (Nat.lt_trans hnBase32 (by decide))
                              have hlt : (outOff + 32#64).toNat +
                                  32 * (BitVec.ofNat 64 nBase).toNat < 2 ^ 64 := by
                                rw [hBaseOff64, hnb]; exact Nat.lt_of_le_of_lt hGmBound hGm64
                              change (outOff + 32#64 + BitVec.ofNat 64 nBase * 32).toNat = cevOff
                              rw [bv64_rec_eq (outOff + 32#64) (BitVec.ofNat 64 nBase) hlt,
                                hBaseOff64, hnb]; rfl
                            have hEv12 : (ev_i * 12#64).toNat = 12 * ev_i.toNat :=
                              bv64_mul_const_toNat ev_i 12 (by decide)
                                (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _)
                                  (Nat.le_trans (Nat.le_add_right _ 12) h12ev)) hGm64)
                            have hSum : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                                ev_i * 12#64).toNat = cevOff + 12 * ev_i.toNat := by
                              rw [bv64_add_nat _ _ (by
                                rw [hCevOff64, hEv12]
                                exact Nat.lt_of_le_of_lt
                                  (Nat.le_trans (Nat.le_add_right _ 12) h12ev) hGm64),
                                hCevOff64, hEv12]
                            exact hSum.symm ▸ h12ev
                          have hCevRd : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                              ev_i * 12#64).toNat + 4 ≤ wmem_c.length :=
                            Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 12) _)
                              (Nat.le_trans hCevAddr
                                (Nat.le_trans (Nat.le_add_right _ _) (hwclen.symm ▸ hGmCapW)))
                          refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs)
                            hCevRd hwf64 hm_c ?_
                          generalize rdU32At wmem_c
                            (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 +
                              ev_i * 12#64).toNat = evCref32
                          refine wp_join0 (fun m_j2 => m_j2 = ml) ?_ ?_
                          · intro _ m_j2 hm_j2
                            subst m_j2
                            peel_blocks
                            have hOuter : CevOuterPost F_cur hp h ext vs memBase cref64 ev_i
                                evCref32 R wmem baseOff gmOff nBase J := by
                              intro w' m' hw' heq1 heq2 hs' hm' nxt hnxtEq hle hlt
                              have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                              have hNxt64 := bv64_sw32_nat nxt
                                (Nat.lt_trans (Nat.lt_of_le_of_lt hle hArenaCap) (by decide))
                              have hev1 := bv64_add_c ev_i 1#64 1 rfl
                                (Nat.lt_of_le_of_lt hevLt (Nat.lt_trans hnCev32 (by decide)))
                              apply hJRec
                              · dsimp only; rw [hNxt64, hev1]
                                exact Nat.add_lt_add
                                  (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt hle) hlt)
                                  (Nat.sub_succ_lt_self nCev ev_i.toNat hevLt)
                              · refine ⟨w', hw', heq1, heq2, hs', hev1.symm ▸ hevLt,
                                  hNxt64.symm ▸ hle,
                                  (fun h3 => by rw [hNxt64, hnxtEq] at h3 ⊢; exact hNxt.2.2 h3),
                                  hm'⟩
                            sym =>
                              fstep; fstep; fstep
                              · fstep
                                ftactic =>
                                  have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
                                  have hCrefTrunc :
                                      (BitVec.setWidth 32 cref64).toNat = cref64.toNat :=
                                    bv_sw32_nat cref64
                                      (Nat.lt_trans (Nat.lt_of_le_of_lt hCrefLe hArenaCap)
                                        (by decide))
                                  dsimp (config := { zeta := false }) only [Prod.fst, Prod.snd]
                                  refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
                                  rw [hCrefTrunc]
                                  have hNxt64 := bv64_sw32_nat
                                    (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat)
                                    (Nat.lt_trans (Nat.lt_of_le_of_lt hNxt.2.1 hArenaCap)
                                      (by decide))
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply hJRec
                                      · dsimp only; rw [hNxt64]
                                        exact Nat.add_lt_add_right
                                          (Nat.sub_lt_sub_left
                                            (Nat.lt_of_lt_of_le hNxt.1 hNxt.2.1) hNxt.1) _
                                      · exact ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe,
                                          hNxt64.symm ▸ hNxt.2.1,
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
