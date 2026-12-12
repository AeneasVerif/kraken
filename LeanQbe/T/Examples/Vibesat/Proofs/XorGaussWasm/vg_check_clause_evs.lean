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

private theorem cev2_load_arena_step {hp memBase p : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {w : List UInt8}
    {m : Mem 64} {Q : BitVec 32 → Prop} (i : Nat)
    (hi : i < vs.arena.length) (hm : CevMemInv hp h ext vs memBase R w m)
    (heq : p = h.arena + BitVec.ofNat 64 (4 * i)) (hk : Q vs.arena[i]) :
    ∃ x, loadVal m i32 p = some x ∧ Q x := by
  have hm1 : (array (t := i32) h.arena vs.arena ⋆
      (Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.filter (· ∉ [.values, .arena])) vs ⋆
        swpSchedRegion h ⋆ bytes memBase w ⋆ R)) m := by
    dsimp only [CevMemInv, CevCarvedMem] at hm; exact sep_cast hm (by ac_rfl)
  exact load_array_step (t := i32) h.arena i (by decide) hi hm1 (by rw [heq]; rfl) hk

private theorem cev2_lt_of_ult_true {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

private theorem cev2_lt_of_ule_false {w : Nat} {a b : BitVec w} (h : BitVec.ule b a = false) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] using h

private theorem cev2_le_of_ule_true {w : Nat} {a b : BitVec w} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat := by
  simpa only [BitVec.ule, decide_eq_true_eq] using h

private theorem cev2_le_of_ult_false {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using h

c0_subexpr! vgCevPopMaskSub from Part1.vg_check_clause_evs_body at [
  letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
  letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
  letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2,
  loadSkip 1, letSkip 3, loadSkip 1, letSkip 3, jnzF, letSkip 1, jnzF, letSkip 4, jnzF,
  letSkip 1, callSkip 1, letSkip 1, callSkip 1,
  letSkip 2, jnzF, letSkip 3, callSkip 1, letSkip 1, jnzF, letSkip 1, callSkip 1,
  letSkip 1, callSkip 1]

private noncomputable abbrev vgCevPopAndMaskExpr (hp memBase recAddr gotMaskAddr nCev64
    cref64 i64v : Val i64) (h : FullHdr)
    (sz32 k32 rhs32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevPopMaskSub hp memBase gotMaskAddr nCev64
    h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v
    targetCref32 sz32 bidx32 mask32 recAddr k32 rhs32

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
  t_wp_unfold
  refine ⟨fun _ => hFail0, fun hmask_le => ?_⟩
  have hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat := by
    have hlt := cev2_lt_of_ule_false hmask_le
    have hkLt32 : k32.toNat < 32 := by omega
    have hpow : 2 ^ k32.toNat < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hkLt32
    rw [Nat.mod_eq_of_lt hkLt32] at hlt
    have hk5 : k32.toNat ≤ 5 := by omega
    have hshlN : (1#32 <<< k32.toNat).toNat = 2 ^ k32.toNat := by
      rcases (by omega : k32.toNat = 0 ∨ k32.toNat = 1 ∨ k32.toNat = 2 ∨
          k32.toNat = 3 ∨ k32.toNat = 4 ∨ k32.toNat = 5) with h0 | h1 | h2 | h3 | h4 | h5
      · rw [h0]; decide
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
      · rw [h4]; decide
      · rw [h5]; decide
    change mask32.toNat < (1#32 <<< k32.toNat).toNat at hlt
    rw [hshlN, hkEq] at hlt
    exact hlt
  refine wasm_vg_popcnt32 hPop ?_
  generalize hPopDef : swarPopcnt32 mask32 = pop32
  rw [wp_let_and_eq, wp_let_xor_eq, wp_let_cmp_eq, wp_jnz, wp_ret]
  simp only [evalBits_ne_bne, liftCmp, lift2, Arg.val_var, Arg.val_imm,
    cast_eq, bne_iff_ne]
  refine ⟨fun _ => hFail0, fun hpop_eq => ?_⟩
  have hPopOk :
      (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
      (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1 := by
    have hbv : (pop32 &&& 1#32) = (rhs32 ^^^ 1#32) := bne_eq_false_iff_eq.mp hpop_eq
    have hbm : BitVec.ofNat 32 mask32.toNat = mask32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask32.isLt]
    have hv := congrArg BitVec.toNat hbv
    rw [← hPopDef] at hv
    rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl, hRhsEq] at hv
    rw [hbm, hFrame.2.2.1]; exact hv
  exact cev_check_mask_and_scan_wp hRd32 hNext hx hwclen hEqLt hEqGe
    hGotAddr hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hknd3_w
    hMaskLt hPopOk hFrame hBaseWf hSound hCrefInRefs hNotGarb hSzEq
    hCrefSzBound hm_c hFail hOuter

c0_subexpr! vgCevCheckBaseSub from Part1.vg_check_clause_evs_body at [
  letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
  letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
  letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2,
  loadSkip 1, letSkip 3, loadSkip 1, letSkip 3, jnzF, letSkip 1, jnzF, letSkip 4, jnzF,
  letSkip 1, callSkip 1, letSkip 1, callSkip 1]

private noncomputable abbrev vgCevCheckBaseRecExpr (hp memBase baseOff64 gotMaskAddr nBase64
    cref64 i64v nCev64 : Val i64) (h : FullHdr)
    (sz32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevCheckBaseSub hp memBase gotMaskAddr nBase64 nCev64 baseOff64
    h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v
    targetCref32 sz32 bidx32 mask32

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
  t_wp_unfold
  refine ⟨fun _ => hFail0, fun hb_lt => ?_⟩
  have hbLt : bidx32.toNat < nBase := by
    have hlt := cev2_lt_of_ule_false hb_lt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans bidx32.isLt (by decide)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nBase < 2 ^ 64)] at hlt
    exact hlt
  have hRecAddr : (baseOff64 + BitVec.setWidth 64 bidx32 * 32).toNat =
      baseOff + 32 * bidx32.toNat := by wnf_omega
  have hRecBnd : baseOff + 32 * bidx32.toNat + 32 ≤ gmOff := by
    have := Nat.mul_le_mul_left 32 (by omega : bidx32.toNat + 1 ≤ nBase); omega
  refine cev_vg_rd8 hRd8 (by rw [hRecAddr]; omega) hwf64 hm_c ?_
  t_wp_unfold
  refine ⟨fun _ => hFail0, fun hkndEq3 => ?_⟩
  have hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3 := by
    dsimp only [baseRecKind]
    rw [← rdU8_eq_of_lt hEqLt (off := baseOff + 32 * bidx32.toNat) (by omega), ← hRecAddr]
    have := congrArg BitVec.toNat hkndEq3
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
  refine cev_vg_rd8 hRd8 (by rw [hRec1]; omega) hwf64 hm_c ?_
  t_wp_unfold
  have hRec2 : (baseOff64 + BitVec.setWidth 64 bidx32 * 32 + 2).toNat =
      baseOff + 32 * bidx32.toNat + 2 := by
    rw [bv64_add_c _ 2 2 (h := by omega), hRecAddr]
  refine cev_vg_rd8 hRd8 (by rw [hRec2]; omega) hwf64 hm_c ?_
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
  exact cev_check_pop_and_mask_wp hRd32 hPop hNext hx hwclen hEqLt hEqGe
    hGotAddr hGmBound hGmCap hw64 hbLt hkLe5 hRecAddr hkEq hRhsEq hknd3_w hFrame
    hBaseWf hSound hCrefInRefs hNotGarb hSzEq hCrefSzBound hm_c hFail hOuter

c0_subexpr! vgCevVerifyRecSub from Part1.vg_check_clause_evs_body at [
  letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
  letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
  letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2]

private noncomputable abbrev vgCevVerifyRecExpr (hp memBase baseOff64 gotMaskAddr nBase64
    cevAddr64 cref64 i64v nCev64 addr0 : Val i64) (h : FullHdr)
    (targetCref32 : Val i32) (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevVerifyRecSub hp memBase gotMaskAddr nBase64 nCev64 baseOff64
    h.cur_vars h.values h.arena h.arena_len (outerJ, ()) cref64 i64v
    cevAddr64 targetCref32 addr0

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
  have hCref4Eq : h.arena + cref64 * 4#64 = h.arena + BitVec.ofNat 64 (4 * cref64.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show (4 : Nat) % 2 ^ 64 = 4 from rfl, Nat.mul_comm 4]
  have hCref2Eq : h.arena + (cref64 + 2#64) * 4#64 =
      h.arena + BitVec.ofNat 64 (4 * (cref64.toNat + 2)) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl, show (4 : Nat) % 2 ^ 64 = 4 from rfl,
      Nat.mod_eq_of_lt (by omega : cref64.toNat + 2 < 2 ^ 64), Nat.mul_comm 4]
  dsimp only [vgCevVerifyRecExpr]
  t_wp_unfold
  refine cev2_load_arena_step cref64.toNat (by omega) hm_c hCref4Eq ?_
  refine cev2_load_arena_step (cref64.toNat + 2) (by omega) hm_c hCref2Eq ?_
  refine ⟨fun _ => hFail0, fun hAnd0 => ?_⟩
  have hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false := by
    have h524 := bv32_and_524288_eq_zero hAnd0
    simp only [arenaClauseGarb, arenaHdr,
      List.getElem?_eq_getElem (by omega : cref64.toNat < vs.arena.length), Option.getD_some]
    rw [show (0x00080000#32 : BitVec 32) = 524288#32 from rfl, h524]; decide
  let sz32 := vs.arena[cref64.toNat + 2]
  have hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat := by
    simp only [arenaClauseSize,
      List.getElem?_eq_getElem (by omega : cref64.toNat + 2 < vs.arena.length),
      Option.getD_some, sz32]
  refine ⟨fun _ => hFail0, fun _ => ?_⟩
  refine ⟨fun _ => hFail0, fun hsz_bnd => ?_⟩
  have hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat := by
    have hle := cev2_le_of_ult_false hsz_bnd
    have hadd : (cref64 + 3 + BitVec.setWidth 64 vs.arena[cref64.toNat + 2]).toNat =
        cref64.toNat + 3 + sz32.toNat := by
      dsimp only [sz32]; wnf_omega
    rw [hadd] at hle; exact hle
  refine cev_vg_rd32 hRd32
    (by rw [bv64_add_c cevAddr64 4 4 (h := by omega)]; omega) hwf64 hm_c ?_
  t_wp_unfold
  refine cev_vg_rd16 hRd16
    (by rw [bv64_add_c cevAddr64 8 8 (h := by omega)]; omega) hwf64 hm_c ?_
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
  have hOut8Eq : (outOff + 8#64).toNat = outOff.toNat + 8 :=
    bv64_add_c outOff 8#64 8 (h := by omega)
  have hOut12Eq : (outOff + 12#64).toNat = outOff.toNat + 12 :=
    bv64_add_c outOff 12#64 12 (h := by omega)
  have hOut8 : (outOff + 8#64).toNat + 4 ≤ wmem.length := by omega
  have hOut12 : (outOff + 12#64).toNat + 4 ≤ wmem.length := by omega
  unfold Func.wp Part1.vg_check_clause_evs_body
  rw [wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine cev_vg_rd32 hRd32 hOut8 hw64 hm_init ?_
  rw [wp_let_zext_eq, wp_let_add_eq]
  dsimp only [lift2, Arg.val_var, Arg.val_imm, cast_eq]
  refine cev_vg_rd32 hRd32 hOut12 hw64 hm_init ?_
  rw [wp_let_zext_eq, wp_let_cmp_eq, wp_jnz, wp_ret]
  refine ⟨fun _ => hPost true wmem m rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ => hSound0) (cevMemInv_restore hm_init),
    fun _ => ?_⟩
  have hl_cv : loadVal (h.At hp) i64 (hp + 776#64) = some h.cur_vars := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.cur_vars) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 776#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hl_vals : loadVal (h.At hp) i64 (hp + 64#64) = some h.values := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.values) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 64#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hl_arena : loadVal (h.At hp) i64 (hp + 112#64) = some h.arena := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.arena) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 112#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hl_alen : loadVal (h.At hp) i64 (hp + 48#64) = some h.arena_len := by
    have hwp : wp (rs := [i64]) Γ (fun (v, ()) _ => v = h.arena_len) (fun _ _ _ _ => False)
        (.load i64 (.imm (hp + 48#64)) (fun v => .ret (.var v, ()))) (h.At hp) := by
      have hm' : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
      sym => fsteps; ftactic => rfl
    rw [wp_load, Arg.val_imm] at hwp
    obtain ⟨v, hv, hret⟩ := hwp; rw [wp_ret] at hret
    dsimp only [vals, Arg.val] at hret; exact hret ▸ hv
  have hm0_c : (Eq (h.At hp) ⋆ (array (t := i8) h.values vs.values ⋆
      array (t := i32) h.arena vs.arena ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ [.values, .arena])) vs ⋆
      swpSchedRegion h ⋆ bytes memBase wmem ⋆ R)) m := by
    dsimp only [CevMemInv, CevCarvedMem] at hm_init; exact sep_cast hm_init (by ac_rfl)
  rw [wp_let_add_eq, wp_let_mul_eq, wp_let_add_eq, wp_let_add_eq, wp_load]
  refine ⟨h.cur_vars, by dsimp only; exact loadVal_frame hm0_c hl_cv, ?_⟩
  rw [wp_let_add_eq, wp_load]
  refine ⟨h.values, by dsimp only; exact loadVal_frame hm0_c hl_vals, ?_⟩
  rw [wp_let_add_eq, wp_load]
  refine ⟨h.arena, by dsimp only; exact loadVal_frame hm0_c hl_arena, ?_⟩
  rw [wp_let_add_eq, wp_load]
  refine ⟨h.arena_len, by dsimp only; exact loadVal_frame hm0_c hl_alen, ?_⟩
  dsimp (config := { zeta := false }) only [Arg.val_var, Arg.val_imm, lift2, cast_eq,
    Prod.fst, Prod.snd]
  have hnBaseEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 8#64).toNat) =
      BitVec.ofNat 64 nBase := by
    rw [hOut8Eq]; dsimp only [nBase, vxgNBase]; wnf_omega
  have hnCevEq : BitVec.setWidth 64 (rdU32At wmem (outOff + 12#64).toNat) =
      BitVec.ofNat 64 nCev := by
    rw [hOut12Eq]; dsimp only [nCev, vxgNCev]; wnf_omega
  have hBaseOff64 : (outOff + 32#64).toNat = baseOff := by
    rw [bv64_add_c outOff 32#64 32 (h := by omega)]; exact hBaseDef.symm
  have hCevOff64 : (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64).toNat = cevOff := by
    have := hBaseDef; have := hCevDef; wnf_omega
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
  rw [hnBaseEq, hnCevEq]
  refine wp_loop_inv (ts := [i64, i64, i32]) Inv
    (fun (cref64, ev_i, _, ()) _ => (h.arena_len.toNat - cref64.toNat) + (nCev - ev_i.toNat)) ?_ ?_
  · intro _ hJ
    t_wp_unfold
    refine hJ (0#64, 0#64, 0#32, ()) m ⟨wmem, rfl, (fun _ _ => rfl), (fun _ _ _ => rfl), hSound0,
      Nat.zero_le _, Nat.zero_le _, (fun h3 => cev_arenaRefs_zero hx.inv.witness.arena h3), hm_init⟩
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
    refine wp_join_group (fun (_ : Tup Val []) m_j1 => m_j1 = ml) ?_ ?_
    · rintro _ _ m_j1 hm_j1
      subst m_j1
      t_wp_unfold
      have hnb64 : (BitVec.ofNat 64 nCev).toNat = nCev := by wnf_omega
      by_cases hdone : ev_i = BitVec.ofNat 64 nCev
      · rw [beq_iff_eq.mpr hdone]
        exact hPost true wmem_c ml hwclen hEqLt
          (fun i hi1 hi2 => hEqGe i hi1 (by omega)) (fun _ => hSound) (cevMemInv_restore hm_c)
      · rw [beq_false_of_ne hdone]; exact hFail0
    · intro Js1 hJs1
      have hJs10 := hJs1 () ml rfl
      t_wp_unfold
      refine ⟨fun hev_lt => ?_, fun _ => hJs10⟩
      refine ⟨fun hcb_le => ?_, fun _ => hJs10⟩
      have hevLt : ev_i.toNat < nCev := by
        have h1 := cev2_lt_of_ult_true hev_lt
        wnf_omega
      have hCrefBnd : cref64.toNat + 3 ≤ h.arena_len.toNat := by
        have hle := cev2_le_of_ule_true hcb_le
        have := bv64_add_c cref64 3 3 (h := by omega)
        omega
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
      refine cev_vg_rd32 hRd32 hCevRd hwf64 hm_c ?_
      generalize hEvCrefEq : rdU32At wmem_c
        (outOff + 32#64 + BitVec.ofNat 64 nBase * 32#64 + ev_i * 12#64).toNat = evCref32
      refine wp_join_group (fun (_ : Tup Val []) m_j2 => m_j2 = ml) ?_ ?_
      · rintro _ _ m_j2 hm_j2
        subst m_j2
        peel_blocks
        have hOuter : ∀ w' m', w'.length = wmem.length →
            (∀ k < gmOff, w'[k]? = wmem[k]?) →
            (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
            GotMaskSound w' baseOff gmOff nBase F_cur →
            CevMemInv hp h ext vs memBase R w' m' →
            ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
              nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
              J (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), ev_i + 1#64, evCref32, ()) m' := by
          intro w' m' hw' heq1 heq2 hs' hm' nxt hnxtEq hle hlt
          have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
          have hNxt64 := bv64_sw32_nat nxt (by omega)
          have hev1 := bv64_add_c ev_i 1#64 1 (h := by omega)
          apply hJRec
          · dsimp only; rw [hNxt64, hev1]; omega
          · refine ⟨w', hw', heq1, heq2, hs', by rw [hev1]; omega,
              by rw [hNxt64]; exact hle,
              (fun h3 => by rw [hNxt64, hnxtEq] at h3 ⊢; exact hNxt.2.2 h3), hm'⟩
        rw [wp_let_zext_eq, wp_let_cmp_eq, wp_jnz]
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · rw [wp_let_trunc_eq]
          dsimp (config := { zeta := false }) only [Arg.val_var, Arg.val_imm, lift1, cast_eq,
            Prod.fst, Prod.snd]
          have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
          have hCrefTrunc : (BitVec.setWidth 32 cref64).toNat = cref64.toNat := by wnf_omega
          refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
          rw [hCrefTrunc]
          have hNxt64 := bv64_sw32_nat (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat)
            (by omega)
          t_wp_unfold
          refine ⟨fun _ => hFail0,
            fun _ => hJRec _ ml (by dsimp only; rw [hNxt64]; omega)
              ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound, hevLe, by rw [hNxt64]; exact hNxt.2.1,
                fun h3 => by rw [hNxt64] at h3 ⊢; exact hNxt.2.2 h3, hm_c⟩⟩
        · rw [wp_let_zext_eq, wp_let_cmp_eq, wp_jnz, wp_ret]
          refine ⟨fun _ => hFail0, fun _ => ?_⟩
          dsimp (config := { zeta := false }) only [Arg.val_var, Arg.val_imm, lift1, lift2,
            cast_eq, Prod.fst, Prod.snd]
          exact cev_verify_rec_wp hRd32 hRd16 hRd8 hPop hNext hx rfl
            hwclen hEqLt hEqGe hBaseOff64 hGotAddr hCevAddr hGmBound
            hGmCapW hw32 hnBase32 hBaseWf hSound hCrefInRefs hCrefBnd
            hm_c hFailAll hOuter
      · intro Js2 hJs2
        have hJs20 := hJs2 () ml rfl
        t_wp_unfold
        refine ⟨fun _ => ⟨fun _ => hFail0, fun _ => hJs20⟩, fun _ => hJs20⟩

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
