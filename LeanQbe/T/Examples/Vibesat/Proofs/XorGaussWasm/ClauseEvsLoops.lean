/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_clause_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# Framing, Byte-List & Inner-Loop Helpers for `vg_check_clause_evs`
(`Vibesat.Proofs.XorGaussWasm.ClauseEvsLoops`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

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
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & Spec Call Adapters -/

private def hasClauseEvsArrs : List ArrayFieldTag := [.values, .arena]

public def CevRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.filter (· ∉ [.values, .arena])) vs ⋆ swpSchedRegion h

public def CevHdrRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ CevRestMem hp h ext vs

@[expose] public def CevCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
    CevHdrRestMem hp h ext vs

fc_unfold CevCarvedMem

public theorem cevCarvedMem_hdr_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    CevCarvedMem hp h ext vs =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ CevRestMem hp h ext vs) := by
  unfold CevCarvedMem CevHdrRestMem; sep_perm

private theorem preprocessArrs_has_cevArrs :
    ∀ a ∈ hasClauseEvsArrs, a ∈ preprocessArrs := by decide

public theorem cevCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = CevCarvedMem hp h ext vs := by
  unfold SearchPrepMem CevCarvedMem CevHdrRestMem CevRestMem
  rw [ArrSet.carve hasClauseEvsArrs preprocessArrs_has_cevArrs preprocessArrs_nodup (by decide)]
  simp only [hasClauseEvsArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]
  sep_perm

@[expose] public def CevMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  (CevCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

fc_unfold CevMemInv

public theorem cevMemInv_restore {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hm : CevMemInv hp h ext vs memBase R w m) :
    (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase w ⋆ R) m := by
  rw [cevCarvedMem_eq]; unfold wasmMemBytes; exact hm

public theorem cev_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase : BitVec 64} {cref : BitVec 32} {R : Mem 64 → Prop}
    {w : List UInt8} {m' : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hm : CevMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cref, ()) k) m' := by
  have haOk : ArenaOk h vs.arena :=
    { len_le := hb.dense.arena_len_le
      cap := hl .arena (by decide)
      cap_lt := by have hlt := hb.dense.arena_cap_lt; unfold dimacsBound at hlt; omega }
  refine wp_call_of_spec _ _ (hNext (hp, cref, ()) m' _ X ⟨h, vs.arena,
    array (t := i8) h.values vs.values ⋆ CevRestMem hp h ext vs ⋆ bytes memBase w ⋆ R,
    haOk, by unfold CevMemInv CevCarvedMem CevHdrRestMem at hm; fperm hm, hk⟩)

/-! ## 2. Pure Byte-List & Arena Helpers -/

public theorem bv32_and_524288_eq_zero {x : BitVec 32}
    (h : x &&& (524288#32 ||| 4194304#32) = 0#32) : x &&& 524288#32 = 0#32 := by
  have h1 := congrArg (· &&& 524288#32) h
  have hm : (524288#32 ||| 4194304#32) &&& 524288#32 = 524288#32 := by decide
  rw [BitVec.and_assoc, hm] at h1
  simpa using h1

public theorem baseRec_frame_eq {wmem wmem_c : List UInt8} {baseOff gmOff b0 : Nat}
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?) (hb : baseOff + 32 * b0 + 32 ≤ gmOff)
    (hk5 : baseRecK wmem baseOff b0 ≤ 5) :
    baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 ∧
    baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 ∧
    baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 ∧
    baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 := by
  have hknd : baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 := by
    dsimp only [baseRecKind]; rw [rdU8_eq_of_lt hEqLt (by omega)]
  have hkk : baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 := by
    dsimp only [baseRecK]; rw [rdU8_eq_of_lt hEqLt (by omega)]
  have hrhs : baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 := by
    dsimp only [baseRecRhs]; rw [rdU8_eq_of_lt hEqLt (by omega)]
  have hvars : baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 := by
    dsimp only [baseRecVars]; dsimp only [baseRecK] at hkk hk5; rw [hkk]
    apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
    rw [rdU32At_eq_of_lt hEqLt (by omega)]
  exact ⟨hknd, hkk, hrhs, hvars⟩

private theorem mem_xorMaskClause_of_eq {wmem : List UInt8} {baseOff b : Nat}
    {t32 lit mask : BitVec 32} (hkLe : baseRecK wmem baseOff b ≤ 5)
    (ht : t32.toNat < baseRecK wmem baseOff b)
    (hVar : (lit >>> 1#32) = rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat))
    (hPol : (lit &&& 1#32) = (mask >>> (t32.toNat % 32) &&& 1#32)) :
    lit.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b) mask.toNat := by
  dsimp only [xorMaskClause]
  rw [List.mem_map]
  dsimp only [baseRecK] at ht
  refine ⟨t32.toNat, ?_, ?_⟩
  · rw [List.mem_range]; dsimp only [baseRecVars]
    simpa [List.length_map, List.length_range] using ht
  · have hk : (baseRecVars wmem baseOff b)[t32.toNat]?.getD 0 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      dsimp only [baseRecVars]; simp [ht]
    rw [hk]
    have hVarNat : lit.toNat / 2 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      have hbv := congrArg BitVec.toNat hVar
      have hdiv : (lit >>> 1#32).toNat = lit.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]
      omega
    have ht32 : t32.toNat < 32 := by dsimp only [baseRecK] at hkLe; omega
    have hPolNat : lit.toNat % 2 = (mask.toNat >>> t32.toNat) % 2 := by
      have hbv := congrArg BitVec.toNat hPol
      rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt ht32,
        Nat.and_one_is_mod, Nat.and_one_is_mod] at hbv
      exact hbv
    rw [← hVarNat]; dsimp only [mkLit]
    by_cases hbit : (mask.toNat >>> t32.toNat) % 2 = 1
    · simp only [hbit, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    · have hne : ((mask.toNat >>> t32.toNat) % 2 == 1) = false := beq_eq_false_iff_ne.mpr hbit
      simp only [hne, Bool.not_false, ↓reduceIte]; omega

public theorem cev_arenaRefs_zero {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hAr : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hLen : 3 ≤ h.arena_len.toNat) :
    0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
  arenaClauseRefs_zero_mem hAr (by omega)

public theorem cev_arenaRefs_next {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hAr : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    {r : Nat} (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    r < arenaNextOff vs.arena h.arena_len.toNat r ∧
      arenaNextOff vs.arena h.arena_len.toNat r ≤ h.arena_len.toNat ∧
      (arenaNextOff vs.arena h.arena_len.toNat r + 3 ≤ h.arena_len.toNat →
        arenaNextOff vs.arena h.arena_len.toNat r ∈
          arenaClauseRefs vs.arena h.arena_len.toNat) := by
  have hWf := hAr.refs_wf r hr
  have hB := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) (cref := r) hWf.1
  refine ⟨by omega, hB.2, fun h3 => ?_⟩
  rcases arenaClauseRefs_next_mem hAr hr with hend | hmem
  · omega
  · exact hmem

/-! ## 3. Variable-Matching Inner Loop (`vgCevMatchVarExpr` & `cev_match_var_wp`) -/

c0_subexpr! vgCevCheckMaskSub from Part1.vg_check_clause_evs_body at [
  letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
  letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
  letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2,
  loadSkip 1, letSkip 3, loadSkip 1, letSkip 3, jnzF, letSkip 1, jnzF, letSkip 4, jnzF,
  letSkip 1, callSkip 1, letSkip 1, callSkip 1,
  letSkip 2, jnzF, letSkip 3, callSkip 1, letSkip 1, jnzF, letSkip 1, callSkip 1,
  letSkip 1, callSkip 1,
  letSkip 2, jnzF, callSkip 1, letSkip 3, jnzF]

private c0_subexpr! vgCevScanLitsSub from vgCevCheckMaskSub at [
  letSkip 4, loadSkip 1, letSkip 2, jnzF, letSkip 6, loadSkip 1, letSkip 1, storeSkip 1]

private c0_subexpr! vgCevMatchVarSub from vgCevScanLitsSub at [
  body 0, letSkip 1, jnzT, letSkip 5, loadSkip 1, letSkip 3, jnzF, letSkip 2, loadSkip 1,
  letSkip 4, jnzF, entry, letSkip 4, jnzT, entry]

private noncomputable abbrev vgCevMatchVarExpr (memBase recAddr : Val i64)
    (k32 mask32 lit32 v32 seen32 : Val i32)
    (outJ : Cont [i32, Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevMatchVarSub memBase mask32 recAddr k32 seen32 lit32 v32 (outJ, ())

private theorem bv32_succ_sw (t : BitVec 32) (ht : t.toNat + 1 < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 t + 1)).toNat = t.toNat + 1 := by wnf_omega

private theorem cev_match_var_wp {Γ : Env} (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase recAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase b : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {k32 mask32 lit32 v32 seen32 : BitVec 32} {outJ : Cont [i32, Ty.bool, i32]}
    {Q : Post [.bool]} {X : XPost}
    (_hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff ≤ wmem.length) (hw64 : wmem_c.length < 2 ^ 64)
    (hbLt : b < nBase) (hkLe5 : baseRecK wmem baseOff b ≤ 5)
    (hRecAddr : recAddr.toNat = baseOff + 32 * b)
    (hkEq : k32.toNat = baseRecK wmem baseOff b)
    (hvEq : v32 = lit32 >>> 1#32)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : Q (false, ()) ml)
    (hOut : ∀ newSeen (found : Bool) tOut,
      (found = true → lit32.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat) →
      outJ (newSeen, found, tOut, ()) ml) :
    wp Γ Q X (vgCevMatchVarExpr memBase recAddr k32 mask32 lit32 v32 seen32 outJ) ml := by
  subst hvEq
  let k := baseRecK wmem baseOff b
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (t32, ()) m_t =>
    m_t = ml ∧ t32.toNat ≤ k
  dsimp only [vgCevMatchVarExpr]
  refine wp_loop_inv Inv (fun (t32, ()) _ => k - t32.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.zero_le _⟩
  · rintro _ ⟨t32, ⟨⟩⟩ m_t ⟨rfl, htLe⟩ hTRec
    peel_blocks
    sym =>
      fsteps_nogrp
      · ftactic =>
          have htLt : t32.toNat < k := by omega
          have hOffT : (recAddr + 12 + BitVec.setWidth 64 t32 * 4).toNat =
              baseOff + 32 * b + 12 + 4 * t32.toNat := by wnf_omega
          dsimp only
          refine wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs)
            (by rw [hOffT]; omega) hw64 hm_c ?_
          rw [hOffT, rdU32At_eq_of_lt hEqLt (by omega)]
          sym =>
            fsteps_nogrp
            · ftactic =>
                intro _
                have hVarEq : rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat) =
                    lit32 >>> 1#32 := ‹_›
                have hPolEq : (lit32 &&& 1#32) = (mask32 >>> t32 &&& 1#32) := ‹_›
                have hPolEq' : (lit32 &&& 1#32) = (mask32 >>> (t32.toNat % 32) &&& 1#32) := by
                  have ht32_lt : t32.toNat < 32 := by omega
                  have hs : mask32 >>> t32 = mask32 >>> (t32.toNat % 32) := by
                    apply BitVec.eq_of_toNat_eq
                    rw [show (mask32 >>> t32).toNat = (mask32 >>> t32.toNat).toNat from rfl,
                      Nat.mod_eq_of_lt ht32_lt]
                  rwa [← hs]
                exact mem_xorMaskClause_of_eq hkLe5 htLt hVarEq.symm hPolEq'
            · ftactic =>
                have h1 : (BitVec.setWidth 32 (BitVec.setWidth 64 t32 + 1)).toNat =
                    t32.toNat + 1 := bv32_succ_sw t32 (by omega)
                omega
            · ftactic =>
                have h1 : (BitVec.setWidth 32 (BitVec.setWidth 64 t32 + 1)).toNat =
                    t32.toNat + 1 := bv32_succ_sw t32 (by omega)
                exact ⟨rfl, by omega⟩
      · ftactic => exact fun hf => Bool.noConfusion hf

/-! ## 4. Clause-Literal Scan Loop (`vgCevScanLitsExpr` & `cev_scan_lits_wp`) -/

private noncomputable abbrev vgCevScanLitsExpr (hp memBase recAddr nCev64 cref64 i64v : Val i64)
    (h : FullHdr) (sz32 k32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [.bool] :=
  vgCevScanLitsSub hp memBase nCev64 h.cur_vars h.values h.arena
    (outerJ, ()) cref64 i64v targetCref32 sz32 mask32 recAddr k32

private noncomputable def vgCevMatchVarK := vgCevMatchVarSub
private noncomputable def vgCevScanLitsK := vgCevScanLitsSub

private c0_subexpr_slice! vgCevScanLitsSlice from vgCevScanLitsSub at []
  cut [kMatch at [body 0, letSkip 1, jnzT, letSkip 5, loadSkip 1, letSkip 3, jnzF,
         letSkip 2, loadSkip 1, letSkip 4, jnzF, entry, letSkip 4, jnzT, entry]]

private theorem cev_lit_bounds {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (_hx : XgHdrInv F0 F_cur hp h ext vs) (lit32 : BitVec 32)
    (hvLt : (lit32 >>> 1#32).toNat < h.cur_vars.toNat) :
    lit32.toNat < 2 * h.cur_vars.toNat := by
  have hdiv : (lit32 >>> 1#32).toNat = lit32.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem cev_lit_is_255 {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) {lit32 : BitVec 32}
    (hLitLt2V : lit32.toNat < 2 * h.cur_vars.toNat)
    (hIdxVals : lit32.toNat < vs.values.length)
    (hNotSgt : (BitVec.signExtend 32 0#8).slt (BitVec.signExtend 32 vs.values[lit32.toNat]) = false)
    (hValNeZero : vs.values[lit32.toNat] ≠ 0#8) :
    vs.values[lit32.toNat]?.getD 0#8 = 255#8 := by
  rcases hx.inv.witness.vals_domain lit32.toNat hLitLt2V with h0 | h1 | h255
  · rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h0
    exact absurd h0 hValNeZero
  · rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h1
    have h1s : (BitVec.signExtend 32 0#8).slt (BitVec.signExtend 32 1#8) = true := by decide
    rw [h1, h1s] at hNotSgt; cases hNotSgt
  · exact h255

private theorem cev_gotMask_sound_step {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {wmem wmem_c : List UInt8}
    {baseOff gmOff nBase : Nat} {bidx32 mask32 : BitVec 32}
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff + 4 * nBase ≤ wmem.length)
    (hbLt : bidx32.toNat < nBase)
    (hFrame : baseRecKind wmem_c baseOff bidx32.toNat = baseRecKind wmem baseOff bidx32.toNat ∧
      baseRecK wmem_c baseOff bidx32.toNat = baseRecK wmem baseOff bidx32.toNat ∧
      baseRecRhs wmem_c baseOff bidx32.toNat = baseRecRhs wmem baseOff bidx32.toNat ∧
      baseRecVars wmem_c baseOff bidx32.toNat = baseRecVars wmem baseOff bidx32.toNat)
    (hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3)
    (hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat)
    (hPopOk : (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
      (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1)
    (hBaseWf : ∀ b < nBase, BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b)
    (hSound : GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hEnt : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff bidx32.toNat) mask32.toNat))) :
    let newVal := rdU32At wmem_c (gmOff + 4 * bidx32.toNat) ||| (1#32 <<< mask32)
    GotMaskSound (wrU32Bytes wmem_c (gmOff + 4 * bidx32.toNat) newVal)
      baseOff gmOff nBase F_cur := by
  have hkLe5_c : ∀ b' < nBase,
      baseRecKind wmem_c baseOff b' = 2 ∨ baseRecKind wmem_c baseOff b' = 3 →
      baseRecK wmem_c baseOff b' ≤ 5 := by
    intro b' hb' hk'
    have hb'B : baseOff + 32 * b' + 32 ≤ gmOff := by
      have := Nat.mul_le_mul_left 32 (by omega : b' + 1 ≤ nBase); omega
    have hkndEq : baseRecKind wmem_c baseOff b' = baseRecKind wmem baseOff b' := by
      dsimp only [baseRecKind]
      exact congrArg UInt8.toNat (rdU8_eq_of_lt hEqLt (off := baseOff + 32 * b') (by omega))
    have hkkEq : baseRecK wmem_c baseOff b' = baseRecK wmem baseOff b' := by
      dsimp only [baseRecK]
      exact congrArg UInt8.toNat (rdU8_eq_of_lt hEqLt (off := baseOff + 32 * b' + 1) (by omega))
    rw [hkndEq] at hk'; rw [hkkEq]
    have hwf' := hBaseWf b' hb'; dsimp only [BaseRecWf] at hwf'
    rcases hk' with h2 | h3
    · rw [h2] at hwf'; simp only [show (2 = 1) = False by decide, ↓reduceIte] at hwf'; omega
    · rw [h3] at hwf'; simp only [show (3 = 1) = False by decide, ↓reduceIte] at hwf'; omega
  have hbm : BitVec.ofNat 32 mask32.toNat = mask32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask32.isLt]
  have hs := got_mask_sound_set hbLt hGmBound (by rw [hwclen]; exact hGmCap)
    hkLe5_c hSound (Or.inr (hFrame.1.trans hknd3_w)) (by rw [hFrame.2.1]; exact hMaskLt)
    hPopOk (by rw [hFrame.2.2.2]; exact hEnt)
  rwa [hbm] at hs

private theorem cev_scan_lits_wp {Γ : Env} (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase recAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase b nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {cref64 i64v : BitVec 64} {sz32 k32 mask32 targetCref32 : BitVec 32}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff ≤ wmem.length) (hw64 : wmem_c.length < 2 ^ 64)
    (hbLt : b < nBase) (hkLe5 : baseRecK wmem baseOff b ≤ 5)
    (hRecAddr : recAddr.toNat = baseOff + 32 * b)
    (hkEq : k32.toNat = baseRecK wmem baseOff b)
    (hCrefInRefs : cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false)
    (hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat)
    (hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : Q (false, ()) ml)
    (hEntailsToSound :
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)) →
      GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hOuter : GotMaskSound wmem_c baseOff gmOff nBase F_cur →
      ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
        nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) ml) :
    wp Γ Q X (vgCevScanLitsExpr hp memBase recAddr (BitVec.ofNat 64 nCev) cref64 i64v
      h sz32 k32 mask32 targetCref32 outerJ) ml := by
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 := by
    have := hx.bounds.dense.arena_len_le
    have := hx.bounds.dense.arena_cap_lt
    unfold dimacsBound at this; omega
  have hArenaLen : vs.arena.length = h.arena_cap.toNat := hx.lens .arena (by decide)
  have hArenaArr : h.arena_len.toNat ≤ vs.arena.length := by
    rw [hArenaLen]; exact hx.bounds.dense.arena_len_le
  have hValsLen : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  have hCurVarsLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hCurVarsCap : h.cur_vars.toNat < 2 ^ 29 := by
    have := hx.bounds.dense.max_vars_lt
    unfold dimacsBound at this; omega
  let sz := sz32.toNat
  let lits := arenaClauseLits vs.arena cref64.toNat
  have hLitsLen : lits.length = sz := by
    dsimp only [lits, arenaClauseLits, sz]
    rw [List.length_map, List.length_take, List.length_drop, ← hSzEq]
    omega
  let Inv : Tup Val [i32, i32] → Mem 64 → Prop := fun (seen32, j32, ()) mj =>
    mj = ml ∧ j32.toNat ≤ sz ∧
    ∀ r < j32.toNat,
      lits[r]?.getD 0 < 2 * h.cur_vars.toNat ∧
      (vs.values[lits[r]?.getD 0]?.getD 0#8 = 255#8 ∨
        lits[r]?.getD 0 ∈ xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)
  dsimp only [vgCevScanLitsExpr]
  refine wp_slice_opaque
    (k0 := vgCevMatchVarK memBase mask32 recAddr k32)
    (vgCevScanLitsSlice_eq hp memBase (BitVec.ofNat 64 nCev) h.cur_vars h.values h.arena
      (outerJ, ()) cref64 i64v targetCref32 sz32 mask32 recAddr k32)
    fun kMatch hkMatch => ?_
  unfold vgCevScanLitsSlice
  refine wp_loop_inv Inv (fun (_, j32, ()) _ => sz - j32.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.zero_le _, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
  · rintro _ ⟨seen32, j32, ⟨⟩⟩ mj ⟨rfl, hjLe, hjOk⟩ hJRec
    peel_blocks
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hjLt : j32.toNat < sz := ‹_›
          have hIdxArena : cref64.toNat + j32.toNat + 3 < vs.arena.length := by omega
          let lit32 := vs.arena[cref64.toNat + j32.toNat + 3]'hIdxArena
          have hvLt : (lit32 >>> 1#32).toNat < h.cur_vars.toNat := by
            have h0 : lit32.toNat / 2 < h.cur_vars.toNat := ‹_›
            simpa [Nat.shiftRight_eq_div_pow] using h0
          have hLitLt2V : lit32.toNat < 2 * h.cur_vars.toNat := cev_lit_bounds hx lit32 hvLt
          have hIdxVals : lit32.toNat < vs.values.length := by omega
          have hLitAtJ : lits[j32.toNat]?.getD 0 = lit32.toNat := by
            dsimp only [lits, arenaClauseLits]
            dsimp only [sz] at hjLt
            have hIdx3 : cref64.toNat + 3 + j32.toNat < vs.arena.length := by omega
            rw [← hSzEq, List.getElem?_map, List.getElem?_take,
              List.getElem?_drop, List.getElem?_eq_getElem hIdx3]
            simp only [hjLt, ↓reduceIte, Option.map_some, Option.getD_some]
            dsimp only [lit32]; congr 2; omega
          have hNotSgt : (0#32).slt (BitVec.signExtend 32 (vs.values[lit32.toNat]'hIdxVals)) =
              false := ‹_›
          refine wp_join_group (ts := [i32])
            (fun (newSeen, ()) m_next => m_next = mj ∧
              (vs.values[lit32.toNat]?.getD 0#8 = 255#8 ∨
                lit32.toNat ∈
                  xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)) ?_ ?_
          · rintro _ ⟨newSeen, ⟨⟩⟩ m_next ⟨rfl, hLitNext⟩
            peel_blocks
            have hj1 := bv32_succ_sw j32 (by omega)
            sym =>
              fsteps_nogrp
              · ftactic => rw [hj1]; omega
              · ftactic =>
                  refine ⟨rfl, by rw [hj1]; omega, fun r hr => ?_⟩
                  rw [hj1] at hr
                  by_cases hrj : r = j32.toNat
                  · subst hrj; rw [hLitAtJ]; exact ⟨hLitLt2V, hLitNext⟩
                  · exact hjOk r (by omega)
          · intro _ hJnext
            sym =>
              fsteps_nogrp
              · ftactic =>
                  refine wp_join_group (ts := [i32, Ty.bool, i32])
                    (fun p m_j4 => m_j4 = mj ∧ (p.snd.fst = true →
                      lit32.toNat ∈
                        xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)) ?_ ?_
                  · rintro _ ⟨ns, found, tOut, ⟨⟩⟩ m_j4 ⟨rfl, hFound⟩
                    peel_blocks
                    sym =>
                      fsteps_nogrp
                      ftactic => exact ⟨rfl, Or.inr (hFound ‹_›)⟩
                  · intro _ hJ4
                    dsimp only
                    rw [hkMatch.eq]
                    unfold vgCevMatchVarK
                    exact cev_match_var_wp hRd32 hx hwclen hEqLt hGmBound hGmCap hw64
                      hbLt hkLe5 hRecAddr hkEq rfl hm_c hFail
                      (fun ns found tOut hf =>
                        hJ4 (ns, found, tOut, ()) mj ⟨rfl, hf⟩)
              · ftactic =>
                  have hValNeZero : vs.values[lit32.toNat]'hIdxVals ≠ 0#8 := by
                    intro h0
                    have hnz : BitVec.signExtend 32 (vs.values[lit32.toNat]'hIdxVals) ≠ 0#32 := ‹_›
                    rw [h0] at hnz
                    exact hnz rfl
                  exact ⟨rfl, Or.inl (cev_lit_is_255 hx hLitLt2V hIdxVals hNotSgt
                    hValNeZero)⟩
      · ftactic =>
          have hjEqSz : j32.toNat = sz := by omega
          have hAllLits : ∀ l ∈ lits, l < 2 * h.cur_vars.toNat ∧
              (vs.values[l]?.getD 0#8 = 255#8 ∨
                l ∈ xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat) := by
            intro l hl
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hl
            have okr := hjOk r (by omega)
            rw [List.getElem?_eq_getElem hr, Option.getD_some] at okr
            exact okr
          have hArenaEnt := hx.inv.witness.arena.entails cref64.toNat hCrefInRefs hNotGarb
          have hXorEnt :=
            entailsClause_filter_vals_false hx.inv.witness hx.level0 hArenaEnt hAllLits
          have hSound1 := hEntailsToSound hXorEnt
          have hCrefTrunc : (BitVec.setWidth 32 cref64).toNat = cref64.toNat := by wnf_omega
          have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
          sym =>
            fsteps_nogrp
            ftactic =>
              dsimp only
              refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
              rw [hCrefTrunc]
              have hNxt32 : (BitVec.setWidth 64 (BitVec.ofNat 32
                  (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat))).toNat =
                  arenaNextOff vs.arena h.arena_len.toNat cref64.toNat := by wnf_omega
              sym =>
                fsteps_nogrp
                · ftactic => exact hSound1
                · ftactic => rfl
                · ftactic => exact hNxt.2.1
                · ftactic => exact hNxt.1

/-! ## 5. Mask-Check & Store Helper (`vgCevCheckMaskAndScanExpr` & `cev_check_mask_and_scan_wp`) -/

@[expose] public noncomputable def vgCevCheckMaskAndScanExpr
    (hp memBase recAddr gotMaskAddr nCev64 cref64 i64v : Val i64) (h : FullHdr)
    (sz32 k32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevCheckMaskSub hp memBase gotMaskAddr nCev64 h.cur_vars h.values h.arena
    (outerJ, ()) cref64 i64v targetCref32 sz32 bidx32 mask32 recAddr k32

private c0_subexpr_slice! vgCevCheckMaskSlice from vgCevCheckMaskSub at []
  cut [kScan at [letSkip 4, loadSkip 1, letSkip 2, jnzF, letSkip 6, loadSkip 1,
         letSkip 1, storeSkip 1]]

public theorem cev_check_mask_and_scan_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase recAddr gotMaskAddr cref64 i64v : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {sz32 k32 bidx32 mask32 targetCref32 : BitVec 32}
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
    (hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3)
    (hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat)
    (hPopOk : (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
      (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1)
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
    wp Γ Q X (vgCevCheckMaskAndScanExpr hp memBase recAddr gotMaskAddr (BitVec.ofNat 64 nCev)
      cref64 i64v h sz32 k32 bidx32 mask32 targetCref32 outerJ) ml := by
  subst hGotAddr
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  have hGmBndB : gmOff + 4 * bidx32.toNat + 4 ≤ wmem_c.length := by omega
  have hw64c : wmem_c.length < 2 ^ 64 := by omega
  unfold vgCevCheckMaskAndScanExpr
  refine wp_slice_opaque
    (k0 := vgCevScanLitsK hp memBase (BitVec.ofNat 64 nCev) h.cur_vars h.values h.arena
      (outerJ, ()) cref64 i64v targetCref32 sz32 mask32 recAddr k32)
    (vgCevCheckMaskSlice_eq hp memBase (memBase + BitVec.ofNat 64 gmOff)
      (BitVec.ofNat 64 nCev) h.cur_vars h.values h.arena (outerJ, ()) cref64 i64v
      targetCref32 sz32 bidx32 mask32 recAddr k32)
    fun kScan hkScan => ?_
  unfold vgCevCheckMaskSlice
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        rename_i m' pk hpk _ hm_c'
        dsimp +zetaDelta only at hpk
        have h32 : mask32.toNat < 32 := by
          have hp : 2 ^ baseRecK wmem baseOff bidx32.toNat ≤ 32 :=
            Nat.pow_le_pow_right (by decide) hkLe5
          omega
        have hShlMod : (1#32 <<< (mask32.toNat % 32)) = 1#32 <<< mask32 := by
          apply BitVec.eq_of_toNat_eq
          rw [show (1#32 <<< mask32).toNat = (1#32 <<< mask32.toNat).toNat from rfl,
            BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h32]
        let newVal := rdU32At wmem_c (gmOff + 4 * bidx32.toNat) ||| (1#32 <<< mask32)
        let wmem_c' := wrU32Bytes wmem_c (gmOff + 4 * bidx32.toNat) newVal
        have hpk_eq : pk = wmem_c' := by
          have hidx4 : 4 * bidx32.toNat + gmOff = gmOff + 4 * bidx32.toNat := by omega
          try rw [hidx4] at hpk
          dsimp only [wmem_c', newVal]
          rw [hpk, take_toBytes4_drop_eq_wrU32Bytes,
            int_ofBytes_take4_drop_eq_rdU32At hGmBndB, hShlMod]
        rw [hpk_eq] at hm_c'
        have hwlen' : wmem_c'.length = wmem.length := by
          dsimp only [wmem_c']; rw [wrU32Bytes_length hGmBndB, hwclen]
        have hw64' : wmem_c'.length < 2 ^ 64 := by omega
        have hEqLt' : ∀ k < gmOff, wmem_c'[k]? = wmem[k]? := fun k hk => by
          dsimp only [wmem_c']
          rw [wrU32Bytes_getElem?_ne hGmBndB (Or.inl (by omega)), hEqLt k hk]
        have hEqGe' : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length →
            wmem_c'[k]? = wmem[k]? := fun k hk1 hk2 => by
          dsimp only [wmem_c']
          rw [wrU32Bytes_getElem?_ne hGmBndB (Or.inr (by omega)), hEqGe k hk1 hk2]
        have hGmW : gmOff ≤ wmem.length := by omega
        have hEntToSound :
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (xorMaskClause (baseRecVars wmem baseOff bidx32.toNat)
                mask32.toNat)) →
            GotMaskSound wmem_c' baseOff gmOff nBase F_cur := fun hEnt =>
          cev_gotMask_sound_step hwclen hEqLt hGmBound hGmCap hbLt hFrame hknd3_w hMaskLt
            hPopOk hBaseWf hSound hEnt
        rw [hkScan.eq]
        unfold vgCevScanLitsK
        exact cev_scan_lits_wp hRd32 hNext hx hwlen' hEqLt' hGmBound hGmW hw64'
          hbLt hkLe5 hRecAddr hkEq hCrefInRefs hNotGarb hSzEq hCrefSzBound hm_c'
          (hFail wmem_c' m' hwlen' hEqLt' hEqGe' hm_c') hEntToSound
          (fun hs' nxt hnxt hnle hnlt =>
            hOuter wmem_c' m' hwlen' hEqLt' hEqGe' hs' hm_c' nxt hnxt hnle hnlt)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
