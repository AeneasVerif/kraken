/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdDeps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stage 13 Block-Aware `lk_sc_expr_deps_clean` WP
(`SingleFile/UnivIndStagesInner7CleanDeps`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` `maxHeartbeats`) generalizing MR 98's `lk_sc_expr_deps_clean_null_wp` from `blk = 0#64` to
arbitrary `LkCleanBlockRo st.1 blk` held in the immutable frame `R`:

1. **`lkScExprDepsCleanBlkSpec`**: total-safety spec for `lk_sc_expr_deps_clean` supporting BOTH
   `blk = 0#64` and non-null `LkCleanBlockRo`.
2. **`lk_sc_expr_deps_clean_blk_wp`**: complete real-C0 WP reusing `DepsStkMatches` from MR 98 and
   `lkScNameOkBlkRoSpec` from `UnivIndStagesInner7CleanRo`.
3. **`sfCanonΓL1_has_sc_expr_deps_clean_blk`**: direct lift into `sfCanonΓL1 lkSfRtLiveMod ro`
   (`0` mocks, `0` `Env.override`). -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanDeps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Runtime.ProofsContainers Runtime.HashMap Runtime.ProofsHashMap
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgCommon
open Env.Environment Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsDecl Env.ProofsEnv
open Env.ProofsEnvMut Env.Std3CleanCacheC0 Env.Std3CleanCacheWp
open TypeChecker.EngineWpState
open Kernel FullWpCanon FullWpBadHdr FullWpL1Env FullWpL1Env2 FullWpL1Check
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv
open UnivModeVTotalSafeRo
open UnivTcCicEnvWpLvlChk
open UnivAddDeclLeafTotalSafeBase UnivAddDeclLeafTotalSafeLvl UnivAddDeclLeafTotalSafeStructBase
open UnivLeafUpdQuotSafeUpdRo UnivLeafUpdQuotSafeUpdDeps
open UnivIndStagesInner7CleanRo
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivIndStagesInner7CleanDeps leaked arch imports: {arch.toList}"

public section

/-! ## 1. Block-Aware `lk_sc_expr_deps_clean` Total-Safety WP -/

private theorem bv64_shl1_nat (x : BitVec 64) (hx : x.toNat * 2 < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = x.toNat * 2 := by
  wnf; omega

private theorem bv64_shl1_bv (x : BitVec 64) (hx : x.toNat * 2 < 2 ^ 64) :
    (x <<< (1 : BitVec 64)).toNat = x.toNat * 2 := by
  wnf; omega

private theorem depsStkMatches_take_prefix {H : LkHeapMap} {oldVs newVs : List (BitVec 64)}
    {g : List (LkExpr × Bool)} (hm : DepsStkMatches H oldVs g)
    (hlen : g.length * 2 ≤ newVs.length)
    (hpref : newVs.take (g.length * 2) = oldVs.take (g.length * 2)) :
    DepsStkMatches H newVs g := by
  refine ⟨hlen, fun k hk => ?_⟩
  have h1 := congrArg (fun l => l.getD (k * 2) 0#64) hpref
  have h2 := congrArg (fun l => l.getD (k * 2 + 1) 0#64) hpref
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show k * 2 < g.length * 2 by omega,
    show k * 2 + 1 < g.length * 2 by omega, ↓reduceIte] at h1 h2
  rw [List.getD_eq_getElem?_getD, h1, List.getD_eq_getElem?_getD, h2]
  exact hm.2 k hk

private theorem depsStkMatches_push {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} {cur td : BitVec 64} {e : LkExpr} {isPost : Bool}
    (hm : DepsStkMatches H elems g) (hfit : g.length * 2 + 1 < elems.length)
    (he : LiveExprIn H cur e) (htd : (td &&& 1#64) = (if isPost then 1#64 else 0#64)) :
    DepsStkMatches H ((elems.set (g.length * 2) cur).set (g.length * 2 + 1) td)
      (g ++ [(e, isPost)]) := by
  refine ⟨by simp; omega, fun k hk => ?_⟩
  have hk' : k < g.length + 1 := by simpa using hk
  by_cases hke : k = g.length
  · subst hke
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_self (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_set_self (by simp; omega)]
    exact ⟨he, htd⟩
  · have hkl : k < g.length := by omega
    simp only [List.getElem_append_left hkl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hm.2 k hkl

private theorem depsStkMatches_pop {H : LkHeapMap} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} (hne : g ≠ []) (hm : DepsStkMatches H elems g) :
    ∃ (gInit : List (LkExpr × Bool)) (e : LkExpr) (isPost : Bool),
      g = gInit ++ [(e, isPost)] ∧ g.length = gInit.length + 1 ∧
      DepsStkMatches H elems gInit ∧
      LiveExprIn H (elems.getD (gInit.length * 2) 0#64) e ∧
      (elems.getD (gInit.length * 2 + 1) 0#64 &&& 1#64) = (if isPost then 1#64 else 0#64) ∧
      exprStkWeight g = exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight e) isPost := by
  obtain ⟨gInit, ⟨e, isPost⟩, rfl⟩ := list_snoc_of_ne_nil_lt hne
  have htop := hm.2 gInit.length (by simp)
  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem_cons_zero] at htop
  exact ⟨gInit, e, isPost, rfl, by simp,
    ⟨by have := hm.1; simp at this; omega, fun k hk => by
      have h1 := hm.2 k (by simp; omega); simpa [List.getElem_append_left hk] using h1⟩,
    htop.1, htop.2, by rw [exprStkWeight_append]; simp [exprStkWeight]⟩

private theorem deps_cleanup_wp {Γ : Env} {rt mraw cap stk : BitVec 64} {ok : BitVec 32}
    {mcap scap : Nat} {live0 : AllocMap} {R : Mem 64 → Prop} {regs : List RegionEntry}
    {elems : List (BitVec 64)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {Q : Post [i32]}
    (hDestroy : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hmNe : mraw ≠ 0#64) (hmNone : live0 mraw = none) (hmLe : 32 ≤ mcap) (hmFit : mcap ≤ 2 ^ 64)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) mL)
    (hQ : ∀ (regs' : List RegionEntry) (m' : Mem 64),
      (MultiHeapInv rt regs' live0 ⋆ R) m' → Q (ok, ()) m') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (.call (as := [i64, i64]) (bs := []) "c0_mheap_free"
        (Arg.var (t := i64) rt, Arg.var (t := i64) stk, ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "lk_hmap_destroy"
          (Arg.var (t := i64) rt, Arg.var (t := i64) mraw, ()) fun _ =>
          .call (as := [i64, i64]) (bs := []) "c0_mheap_free"
            (Arg.var (t := i64) rt, Arg.var (t := i64) mraw, ()) fun _ =>
            .ret (Arg.var (t := i32) ok, PUnit.unit)) mL := by
  have hmStkReg := array64_slack_to_region (by omega) hscapFit
    (by framecalc using hmL : (array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ R)) mL)
  have hstkLive : sVis.live stk = some scap := by
    unfold LkLeafHmap.live
    by_cases he : sVis.entries = 0#64
    · rw [ite_eq_left he, AllocMap.insert_self]
    · rw [ite_eq_right he]
      have hne : sVis.entries ≠ stk := fun h => by
        have hnz := (sVis.nzWf he).2.2.2.2.2.2.1; rw [h, AllocMap.insert_self] at hnz; cases hnz
      rw [AllocMap.insert_ne _ hne.symm, AllocMap.insert_self]
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, sVis.live, sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ R, ?_⟩
  rw [ite_eq_right hstkNe]
  refine ⟨scap, hstkLive, by framecalc using hmStkReg, fun regs1 m1 _ hm1 => ?_⟩
  let sVis1 := sVis.dropInsert
  have hlive1 : AllocMap.erase sVis.live stk = sVis1.live := sVis.dropInsert_live hstkNone
  rw [hlive1] at hm1
  have hmem1 : sVis.mem mraw = sVis1.mem mraw := rfl
  rw [hmem1] at hm1
  apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val]
  refine lkLeafHmap_destroy_step (s := sVis1) (R := region (mraw + 32#64) (mcap - 32) ⋆ R)
    (by framecalc using hm1) fun regs2 m2 hm2 => ?_
  have hmRegM := hmapHdr_slack_to_region hmLe hmFit
    (by framecalc using hm2 : (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
      region (mraw + 32#64) (mcap - 32) ⋆
      (MultiHeapInv rt regs2 (AllocMap.insert live0 mraw mcap) ⋆ R)) m2)
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs2, AllocMap.insert live0 mraw mcap, R, ?_⟩
  rw [ite_eq_right hmNe]
  refine ⟨mcap, AllocMap.insert_self live0 mraw mcap, by framecalc using hmRegM,
    fun regs3 m3 _ hm3 => ?_⟩
  rw [allocMap_erase_insert_self_of_none hmNone] at hm3
  sym => fsteps; ftactic => exact hQ regs3 m3 (by framecalc using hm3)

/-- General total-safety spec for `lk_sc_expr_deps_clean(rt, pool, env, e, lps, blk)` supporting
BOTH `blk = 0#64` and non-null `LkCleanBlockRo` held inside the immutable frame `R`. -/
@[expose] def lkScExprDepsCleanBlkSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, envRaw, e, lps, blk, ()) m Q _ =>
    ∃ (st : DecodeSt) (d : LkDecodeEnvData) (mObj : Mem 64) (regs : List RegionEntry)
      (live0 : AllocMap) (eV : LkExpr) (lpsV : List LkName) (R : Mem 64 → Prop),
      sfSafeEnvInv st envRaw d ∧ LkDecodeObjsRo st.1 mObj ∧ LiveExprIn st.1 e eV ∧
      LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty) lpsV lps ∧
      (∀ (F' : Mem 64 → Prop) (m' : Mem 64), (R ⋆ F') m' → LkCleanBlockRo st.1 blk m') ∧
      (MultiHeapInv rt regs live0 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ R) m ∧
      ∀ (rc : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        (rc = 0#32 ∨ rc = 1#32) →
        (MultiHeapInv rt regs' live0 ⋆ Eq mObj ⋆ d.mem st envRaw ⋆ R) m' → Q (rc, ()) m'

private def DepsLoopInv (rt mraw : BitVec 64) (mcap : Nat) (H : LkHeapMap) (live0 : AllocMap)
    (R : Mem 64 → Prop)
    (s : BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool)) (m : Mem 64) :
    Prop :=
  let (cap, stk, sp, g) := s
  ∃ (regs : List RegionEntry) (scap : Nat) (elems : List (BitVec 64))
    (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)),
    stk ≠ 0#64 ∧ AllocMap.insert live0 mraw mcap stk = none ∧
    64 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧
    cap.toNat * 16 ≤ scap ∧ scap ≤ 2 ^ 64 ∧
    elems.length = cap.toNat * 2 ∧ sp.toNat = g.length ∧ g.length ≤ cap.toNat ∧
    DepsStkMatches H elems g ∧
    (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ R) m

private theorem shl1_or1_and1 (d : BitVec 64) :
    (((d <<< (1 : BitVec 64)) ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h1
  · simp [BitVec.getLsbD]
  · have h0 : (1#64 : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD]
      have hpow : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      exact Nat.testBit_lt_two_pow (by omega)
    simp [h0]

private theorem shl1_and1 (d : BitVec 64) : ((d <<< (1 : BitVec 64)) &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | h1
  · simp
  · have h0 : (1#64 : BitVec 64).getLsbD i = false := by
      simp [BitVec.getLsbD]
      have hpow : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      exact Nat.testBit_lt_two_pow (by omega)
    simp [h0]

private theorem deps_write_pair {base : BitVec 64} {vs : List (BitVec 64)} {idx : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : idx.toNat * 2 + 1 < vs.length)
    (hfit : (idx.toNat * 2 + 1) * 8 < 2 ^ 64) (hm : (array64 base vs ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (base + (idx <<< (1 : BitVec 64)) * 8#64) (vs[idx.toNat * 2]'(by omega)) ⋆
       cell64 (base + ((idx <<< (1 : BitVec 64)) + 1#64) * 8#64)
         (vs[idx.toNat * 2 + 1]'h1) ⋆ R') m ∧
      ∀ (v0 v1 : BitVec 64) (m' : Mem 64),
        (cell64 (base + (idx <<< (1 : BitVec 64)) * 8#64) v0 ⋆
         cell64 (base + ((idx <<< (1 : BitVec 64)) + 1#64) * 8#64) v1 ⋆ R') m' →
        (array64 base ((vs.set (idx.toNat * 2) v0).set (idx.toNat * 2 + 1) v1) ⋆ R) m' := by
  obtain ⟨R', hp, hcl⟩ := array64_focus_pair_lt h1 hfit hm
  rw [← bv64_shl1_mul8_eq idx (by omega), ← bv64_shl1_add1_mul8_eq idx (by omega)] at hp hcl
  exact ⟨R', hp, hcl⟩

-- Compact 1-child, 2-child, 3-child stack push builders for compound expressions in
-- `lk_sc_expr_deps_clean`.
private theorem deps_push_step {H : LkHeapMap} {stk : BitVec 64} {elems : List (BitVec 64)}
    {g : List (LkExpr × Bool)} {sp ch tdCh : BitVec 64} {chV : LkExpr}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hsp : sp.toNat = g.length) (hfit : sp.toNat * 2 + 1 < elems.length)
    (hfit8 : (sp.toNat * 2 + 1) * 8 < 2 ^ 64) (hM : DepsStkMatches H elems g)
    (hCh : LiveExprIn H ch chV) (hTd : (tdCh &&& 1#64) = 0#64)
    (hm : (array64 stk elems ⋆ R) m) :
    ∃ R' : Mem 64 → Prop,
      (cell64 (stk + (sp <<< (1 : BitVec 64)) * 8#64) (elems[sp.toNat * 2]'(by omega)) ⋆
       cell64 (stk + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64)
         (elems[sp.toNat * 2 + 1]'hfit) ⋆ R') m ∧
      ∀ (m' : Mem 64),
        (cell64 (stk + (sp <<< (1 : BitVec 64)) * 8#64) ch ⋆
         cell64 (stk + ((sp <<< (1 : BitVec 64)) + 1#64) * 8#64) tdCh ⋆ R') m' →
        let elems' := (elems.set (sp.toNat * 2) ch).set (sp.toNat * 2 + 1) tdCh
        elems'.length = elems.length ∧
        DepsStkMatches H elems' (g ++ [(chV, false)]) ∧
        (array64 stk elems' ⋆ R) m' := by
  obtain ⟨R', hp, hcl⟩ := deps_write_pair (idx := sp) hfit hfit8 hm
  refine ⟨R', hp, fun m' hm' => ⟨by simp, ?_, hcl ch tdCh m' hm'⟩⟩
  simpa only [hsp] using
    depsStkMatches_push (isPost := false) hM (by omega) hCh hTd

private theorem comp_tag_props {e : LkExpr} (h : isCompoundExpr e = true) :
    lkExprTag e ≠ 0#32 ∧ lkExprTag e ≠ 9#32 ∧ lkExprTag e ≠ 1#32 ∧
    lkExprTag e ≠ 2#32 ∧ BitVec.ult 11#32 (lkExprTag e) = false ∧
    lkExprTag e ≠ 3#32 ∧ lkExprTag e ≠ 4#32 := by
  cases e <;> simp [isCompoundExpr, lkExprTag] at h ⊢

private c0_subexpr depsLoop from lk_sc_expr_deps_clean_body at
  [after_call "lk_hmap_init", after_call "c0_mheap_malloc", to_jnz, jnzF, to_group, entry, body 0]
private c0_subexpr depsTag from depsLoop at
  [to_jnz, jnzT, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, after_call "lk_hmap_get_or",
   to_jnz, jnzF, to_group, body 0]
private c0_subexpr depsCompGray from depsTag at
  [after_call "lk_obj_tag", to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_group, body 0]
private c0_subexpr depsCompPush from depsCompGray at
  [after_call "lk_hmap_insert", to_jnz, jnzF, to_group, body 0]

private theorem deps_comp_push_head_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw capP stkP sp cur td : BitVec 64} {mcap scapP : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regsP : List RegionEntry}
    {elemsP : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {mP : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hHead : match curE with | .app _ _ | .lam _ _ _ _ | .forallE _ _ _ _ => True | _ => False)
    (hcurLive : LiveExprIn st.1 cur curE)
    (b1 : stkP ≠ 0#64) (b2 : AllocMap.insert live0 mraw mcap stkP = none)
    (b3 : 64 ≤ capP.toNat) (b4 : capP.toNat ≤ 0x01000000)
    (b5 : capP.toNat * 16 ≤ scapP) (b6 : scapP ≤ 2 ^ 64)
    (b7 : elemsP.length = capP.toNat * 2) (b8 : gInit.length + 4 ≤ capP.toNat)
    (hsp1 : (sp - 1#64).toNat = gInit.length) (b9 : DepsStkMatches st.1 elemsP gInit)
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stkP elemsP ⋆
      region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
      Eq mObj ⋆ Rtail) mP)
    (hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
      (scap : Nat) (elems : List (BitVec 64))
      (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
      cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (cap, stk, spB, ok, ()) mC)
    (hContP : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
      _L (capP, stkP, spN, ()) mN) :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompPush (_Jbrk, ()) (_L, ()) (sp - 1#64) cur (td >>> (1 : BitVec 64))
        (lkExprTag curE) capP stkP 1#32) mP := by
  let Rstk : Mem 64 → Prop :=
    MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
    region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
    Eq mObj ⋆ Rtail
  obtain ⟨R0, hp0, hcl0⟩ := deps_write_pair (base := stkP) (vs := elemsP) (idx := sp - 1#64)
    (R := Rstk) (m := mP) (by omega) (by omega) (by dsimp only [Rstk]; framecalc using hmP)
  clear hmP
  sym => fsteps_nogrp; ftactic =>
    rename_i mP1 hmP1
    let tdPost := ((td >>> (1 : BitVec 64)) <<< (1 : BitVec 64)) ||| 1#64
    let elems1 := (elemsP.set ((sp - 1#64).toNat * 2) cur).set ((sp - 1#64).toNat * 2 + 1) tdPost
    have hmP1' : (array64 stkP elems1 ⋆ Rstk) mP1 := hcl0 cur tdPost mP1 (by framecalc using hmP1)
    have hmM1 : DepsStkMatches st.1 elems1 (gInit ++ [(curE, true)]) := by
      simpa [elems1, tdPost, hsp1] using depsStkMatches_push (isPost := true) b9
        (by omega) hcurLive (shl1_or1_and1 _)
    have hL1 : elems1.length = capP.toNat * 2 := by simp [elems1, b7]
    have hspP1 : (sp - 1#64 + 1#64).toNat = gInit.length + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP2 : (sp - 1#64 + 1#64 + 1#64).toNat = gInit.length + 2 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP3 : (sp - 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩; dsimp only [Blocks.get] at hJend
    have hEnd : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
        exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
        DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
        _Jend (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
      hJend (spN, 1#32, ()) mN (by sym => fsteps_nogrp; ftactic => exact hContP spN gN mN hlt hInv)
    clear hJend hmP1 hp0
    cases curE with
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => cases hHead
    | app fV aV =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨fp, ap, hC, hf, ha⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
        dsimp only [Prod.fst]
        obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
          (by omega) (by omega) hmM1 hf (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
        clear hmP1'
        sym => fsteps_nogrp; ftactic =>
          rename_i mP2 hmP2
          obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP2'; framecalc using hmP2') ?_
          dsimp only [Prod.fst]
          obtain ⟨Rb, hpb, hclb⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64)
            (by simp [hspP2]) (by omega) (by omega) hmM2 ha (shl1_and1 (td >>> (1 : BitVec 64)))
            hmP2'
          clear hmP2' hmP2 hpa
          sym => fsteps_nogrp; ftactic =>
            rename_i mP3 hmP3
            obtain ⟨hL3, hmM3, hmP3'⟩ := hclb mP3 (by framecalc using hmP3)
            exact hEnd (sp - 1#64 + 1#64 + 1#64 + 1#64) _ mP3
              (by simp only [exprStkWeight_append, exprStkWeight]
                  have := lkDfsFrameWeight_expand2 (w := lkExprWeight (.app fV aV))
                    (c1 := lkExprWeight fV) (c2 := lkExprWeight aV) rfl; omega)
              ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL3, hL2, hL1],
               by simp [hspP3], by simp; omega, hmM3,
               by rw [hL3, hL2, hL1, ← b7]; dsimp only [Rstk] at hmP3'; framecalc using hmP3'⟩
    | lam _ dV bV _ | forallE _ dV bV _ =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨_, dp, bp, hC, _, hd, hb⟩
      sym => fsteps_nogrp; ftactic =>
        rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; dsimp only [Blocks.get] at hJlf
        have hEndLf : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
            exprStkWeight gN <
              exprStkWeight gInit + lkDfsFrameWeight (1 + lkExprWeight dV + lkExprWeight bV) false →
            DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
            _Jlf (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
          hJlf (spN, 1#32, ()) mN
            (by sym => fsteps_nogrp; ftactic =>
              exact hEnd spN gN mN (by simp only [lkExprWeight]; exact hlt) hInv)
        clear hJlf
        dsimp only
        rintro ⟨_Jlf2, ⟨⟩⟩ ⟨hJlf2, _⟩; dsimp only [Blocks.get] at hJlf2
        have hEnterLf : _Jlf2 () mP1 := by
          apply hJlf2
          by_cases hdep : BitVec.ule 0x3FFFFFFFFFFFFFFF#64 (td >>> (1 : BitVec 64)) = true
          · have hExit := hClean capP stkP (sp - 1#64 + 1#64) 0#32 regsP scapP elems1 sVisP mP1
              b1 b2 b5 b6 hL1 (Or.inl rfl)
              (by rw [hL1, ← b7]; dsimp only [Rstk] at hmP1'; framecalc using hmP1')
            sym => fsteps_nogrp; ftactic => exact hExit
          · have hdepLt : BitVec.ult (td >>> (1 : BitVec 64)) 0x3FFFFFFFFFFFFFFF#64 = true := by
              have hf := Bool.eq_false_iff.mpr hdep
              simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hf
              simp only [BitVec.ult, decide_eq_true_eq]; exact hf
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
              dsimp only [Prod.fst]
              obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
                (by omega) (by omega) hmM1 hd (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
              clear hmP1' hJlf2
              sym => fsteps_nogrp; ftactic =>
                rename_i mP2 hmP2
                obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get2 hRo hC
                  (by dsimp only [Rstk] at hmP2'; framecalc using hmP2') ?_
                dsimp only [Prod.fst]
                obtain ⟨Rb, hpb, hclb⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64)
                  (by simp [hspP2]) (by omega) (by omega) hmM2 hb
                  (shl1_and1 ((td >>> (1 : BitVec 64)) + 1#64)) hmP2'
                clear hmP2' hmP2 hpa
                sym => fsteps_nogrp; ftactic =>
                  rename_i mP3 hmP3
                  obtain ⟨hL3, hmM3, hmP3'⟩ := hclb mP3 (by framecalc using hmP3)
                  exact hEndLf (sp - 1#64 + 1#64 + 1#64 + 1#64) _ mP3
                    (by simp only [exprStkWeight_append, exprStkWeight, lkExprWeight]
                        have := lkDfsFrameWeight_expand2
                          (w := 1 + lkExprWeight dV + lkExprWeight bV)
                          (c1 := lkExprWeight dV) (c2 := lkExprWeight bV) rfl; omega)
                    ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL3, hL2, hL1],
                     by simp [hspP3], by simp; omega, hmM3,
                     by rw [hL3, hL2, hL1, ← b7]; dsimp only [Rstk] at hmP3'; framecalc using hmP3'⟩
        clear hJlf2; sym => fsteps_nogrp

private theorem deps_comp_push_tail_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw capP stkP sp cur td : BitVec 64} {mcap scapP : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regsP : List RegionEntry}
    {elemsP : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {mP : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hTail : match curE with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hcurLive : LiveExprIn st.1 cur curE)
    (b1 : stkP ≠ 0#64) (b2 : AllocMap.insert live0 mraw mcap stkP = none)
    (b3 : 64 ≤ capP.toNat) (b4 : capP.toNat ≤ 0x01000000)
    (b5 : capP.toNat * 16 ≤ scapP) (b6 : scapP ≤ 2 ^ 64)
    (b7 : elemsP.length = capP.toNat * 2) (b8 : gInit.length + 4 ≤ capP.toNat)
    (hsp1 : (sp - 1#64).toNat = gInit.length) (b9 : DepsStkMatches st.1 elemsP gInit)
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stkP elemsP ⋆
      region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
      Eq mObj ⋆ Rtail) mP)
    (hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
      (scap : Nat) (elems : List (BitVec 64))
      (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
      cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (cap, stk, spB, ok, ()) mC)
    (hContP : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
      _L (capP, stkP, spN, ()) mN) :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompPush (_Jbrk, ()) (_L, ()) (sp - 1#64) cur (td >>> (1 : BitVec 64))
        (lkExprTag curE) capP stkP 1#32) mP := by
  let Rstk : Mem 64 → Prop :=
    MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
    region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
    Eq mObj ⋆ Rtail
  obtain ⟨R0, hp0, hcl0⟩ := deps_write_pair (base := stkP) (vs := elemsP) (idx := sp - 1#64)
    (R := Rstk) (m := mP) (by omega) (by omega) (by dsimp only [Rstk]; framecalc using hmP)
  clear hmP
  sym => fsteps_nogrp; ftactic =>
    rename_i mP1 hmP1
    let tdPost := ((td >>> (1 : BitVec 64)) <<< (1 : BitVec 64)) ||| 1#64
    let elems1 := (elemsP.set ((sp - 1#64).toNat * 2) cur).set ((sp - 1#64).toNat * 2 + 1) tdPost
    have hmP1' : (array64 stkP elems1 ⋆ Rstk) mP1 := hcl0 cur tdPost mP1 (by framecalc using hmP1)
    have hmM1 : DepsStkMatches st.1 elems1 (gInit ++ [(curE, true)]) := by
      simpa [elems1, tdPost, hsp1] using depsStkMatches_push (isPost := true) b9
        (by omega) hcurLive (shl1_or1_and1 _)
    have hL1 : elems1.length = capP.toNat * 2 := by simp [elems1, b7]
    have hspP1 : (sp - 1#64 + 1#64).toNat = gInit.length + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP2 : (sp - 1#64 + 1#64 + 1#64).toNat = gInit.length + 2 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP3 : (sp - 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 3 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hspP4 : (sp - 1#64 + 1#64 + 1#64 + 1#64 + 1#64).toNat = gInit.length + 4 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hNe5 : lkExprTag curE ≠ 5#32 := by
      cases curE <;> simp [lkExprTag] at hTail ⊢
    rintro ⟨_Jend, ⟨⟩⟩ ⟨hJend, _⟩; dsimp only [Blocks.get] at hJend
    have hEnd : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
        exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
        DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
        _Jend (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
      hJend (spN, 1#32, ()) mN (by sym => fsteps_nogrp; ftactic => exact hContP spN gN mN hlt hInv)
    clear hJend hmP1 hp0
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jlf, ⟨⟩⟩ ⟨hJlf, _⟩; dsimp only [Blocks.get] at hJlf
      have hEndLf : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
          exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
          DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
          _Jlf (spN, 1#32, ()) mN := fun spN gN mN hlt hInv =>
        hJlf (spN, 1#32, ()) mN
          (by sym => fsteps_nogrp; ftactic => exact hEnd spN gN mN hlt hInv)
      clear hJlf; dsimp only
      rintro ⟨_Jlf2, ⟨⟩⟩ ⟨hJlf2, _⟩; clear hJlf2
      cases curE with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _
      | app _ _ | lam _ _ _ _ | forallE _ _ _ _ => cases hTail
      | letE nmV tV vV bV ndV =>
        dsimp only [lkExprTag]; rcases hcurLive with ⟨_, tp, vp, bp, hC, _, ht, hv, hb⟩
        by_cases hdep : BitVec.ule 0x3FFFFFFFFFFFFFFF#64 (td >>> (1 : BitVec 64)) = true
        · have hExit := hClean capP stkP (sp - 1#64 + 1#64) 0#32 regsP scapP elems1 sVisP mP1
            b1 b2 b5 b6 hL1 (Or.inl rfl)
            (by rw [hL1, ← b7]; dsimp only [Rstk] at hmP1'; framecalc using hmP1')
          sym => fsteps; ftactic => exact hExit
        · have hdepLt : BitVec.ult (td >>> (1 : BitVec 64)) 0x3FFFFFFFFFFFFFFF#64 = true := by
            have hf := Bool.eq_false_iff.mpr hdep
            simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hf
            simp only [BitVec.ult, decide_eq_true_eq]; exact hf
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
            dsimp only [Prod.fst]
            obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
              (by omega) (by omega) hmM1 ht (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
            clear hmP1'
            sym => fsteps_nogrp; ftactic =>
              rename_i mP2 hmP2
              obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
              refine ro_ctor_get2 hRo hC (by dsimp only [Rstk] at hmP2'; framecalc using hmP2') ?_
              dsimp only [Prod.fst]
              obtain ⟨Rb, hpb, hclb⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64)
                (by simp [hspP2]) (by omega) (by omega) hmM2 hv (shl1_and1 (td >>> (1 : BitVec 64)))
                hmP2'
              clear hmP2' hmP2 hpa
              sym => fsteps_nogrp; ftactic =>
                rename_i mP3 hmP3
                obtain ⟨hL3, hmM3, hmP3'⟩ := hclb mP3 (by framecalc using hmP3)
                apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
                refine ro_ctor_get3 hRo hC (by dsimp only [Rstk] at hmP3'; framecalc using hmP3') ?_
                dsimp only [Prod.fst]
                obtain ⟨Rc, hpc, hclc⟩ := deps_push_step (sp := sp - 1#64 + 1#64 + 1#64 + 1#64)
                  (by simp [hspP3]) (by omega) (by omega) hmM3 hb
                  (shl1_and1 ((td >>> (1 : BitVec 64)) + 1#64)) hmP3'
                clear hmP3' hmP3 hpb
                sym => fsteps_nogrp; ftactic =>
                  rename_i mP4 hmP4
                  obtain ⟨hL4, hmM4, hmP4'⟩ := hclc mP4 (by framecalc using hmP4)
                  exact hEndLf (sp - 1#64 + 1#64 + 1#64 + 1#64 + 1#64) _ mP4
                    (by simp only [exprStkWeight_append, exprStkWeight]
                        have := lkDfsFrameWeight_expand3
                          (w := lkExprWeight (.letE nmV tV vV bV ndV))
                          (c1 := lkExprWeight tV) (c2 := lkExprWeight vV) (c3 := lkExprWeight bV)
                          rfl
                        omega)
                    ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL4, hL3, hL2, hL1],
                     by simp [hspP4], by simp; omega, hmM4,
                     by rw [hL4, hL3, hL2, hL1, ← b7]; dsimp only [Rstk] at hmP4'
                        framecalc using hmP4'⟩
      | mdata mdV bV =>
        dsimp only [lkExprTag]; rcases hcurLive with ⟨_, bp, hC, _, hb⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get1 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
          dsimp only [Prod.fst]
          obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
            (by omega) (by omega) hmM1 hb (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
          clear hmP1'
          sym => fsteps_nogrp; ftactic =>
            rename_i mP2 hmP2
            obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
            exact hEndLf (sp - 1#64 + 1#64 + 1#64) _ mP2
              (by simp only [exprStkWeight_append, exprStkWeight]
                  have := lkDfsFrameWeight_expand1 (w := lkExprWeight (.mdata mdV bV))
                    (c := lkExprWeight bV) rfl
                  omega)
              ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL2, hL1],
               by simp [hspP2], by simp; omega, hmM2,
               by rw [hL2, hL1, ← b7]; dsimp only [Rstk] at hmP2'; framecalc using hmP2'⟩
      | proj snmV idxV bV =>
        dsimp only [lkExprTag]; rcases hcurLive with ⟨_, _, bp, hC, _, _, hb⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
          refine ro_ctor_get2 hRo hC (by dsimp only [Rstk] at hmP1'; framecalc using hmP1') ?_
          dsimp only [Prod.fst]
          obtain ⟨Ra, hpa, hcla⟩ := deps_push_step (sp := sp - 1#64 + 1#64) (by simp [hspP1])
            (by omega) (by omega) hmM1 hb (shl1_and1 (td >>> (1 : BitVec 64))) hmP1'
          clear hmP1'
          sym => fsteps_nogrp; ftactic =>
            rename_i mP2 hmP2
            obtain ⟨hL2, hmM2, hmP2'⟩ := hcla mP2 (by framecalc using hmP2)
            exact hEndLf (sp - 1#64 + 1#64 + 1#64) _ mP2
              (by simp only [exprStkWeight_append, exprStkWeight]
                  have := lkDfsFrameWeight_expand1 (w := lkExprWeight (.proj snmV idxV bV))
                    (c := lkExprWeight bV) rfl
                  omega)
              ⟨regsP, scapP, _, sVisP, b1, b2, b3, b4, b5, b6, by rw [hL2, hL1],
               by simp [hspP2], by simp; omega, hmM2,
               by rw [hL2, hL1, ← b7]; dsimp only [Rstk] at hmP2'; framecalc using hmP2'⟩

private theorem deps_comp_push_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw capP stkP sp cur td : BitVec 64} {mcap scapP : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regsP : List RegionEntry}
    {elemsP : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP)}
    {mP : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hComp : isCompoundExpr curE = true) (hcurLive : LiveExprIn st.1 cur curE)
    (b1 : stkP ≠ 0#64) (b2 : AllocMap.insert live0 mraw mcap stkP = none)
    (b3 : 64 ≤ capP.toNat) (b4 : capP.toNat ≤ 0x01000000)
    (b5 : capP.toNat * 16 ≤ scapP) (b6 : scapP ≤ 2 ^ 64)
    (b7 : elemsP.length = capP.toNat * 2) (b8 : gInit.length + 4 ≤ capP.toNat)
    (hsp1 : (sp - 1#64).toNat = gInit.length) (b9 : DepsStkMatches st.1 elemsP gInit)
    (hmP : (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stkP elemsP ⋆
      region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
      Eq mObj ⋆ Rtail) mP)
    (hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
      (scap : Nat) (elems : List (BitVec 64))
      (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
      cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (cap, stk, spB, ok, ()) mC)
    (hContP : ∀ (spN : BitVec 64) (gN : List (LkExpr × Bool)) (mN : Mem 64),
      exprStkWeight gN < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) (capP, stkP, spN, gN) mN →
      _L (capP, stkP, spN, ()) mN) :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompPush (_Jbrk, ()) (_L, ()) (sp - 1#64) cur (td >>> (1 : BitVec 64))
        (lkExprTag curE) capP stkP 1#32) mP := by
  cases curE with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => simp [isCompoundExpr] at hComp
  | app _ _ | lam _ _ _ _ | forallE _ _ _ _ =>
    exact deps_comp_push_head_wp hGet hRo trivial hcurLive b1 b2 b3 b4 b5 b6 b7 b8 hsp1 b9 hmP
      hClean hContP
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    exact deps_comp_push_tail_wp hGet hRo trivial hcurLive b1 b2 b3 b4 b5 b6 b7 b8 hsp1 b9 hmP
      hClean hContP

private theorem deps_comp_gray_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {mObj : Mem 64}
    {rt mraw cap stk sp cur td : BitVec 64} {mcap scap : Nat} {curE : LkExpr}
    {live0 : AllocMap} {Rtail : Mem 64 → Prop} {regs : List RegionEntry}
    {elems : List (BitVec 64)} {gInit : List (LkExpr × Bool)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hHins : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hRo : LkDecodeObjsRo st.1 mObj)
    (hComp : isCompoundExpr curE = true) (hcurLive : LiveExprIn st.1 cur curE)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 64 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (hsp1 : (sp - 1#64).toNat = gInit.length)
    (hgLeCap : gInit.length + 1 ≤ cap.toNat) (hmatchInit : DepsStkMatches st.1 elems gInit)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆
      region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      Eq mObj ⋆ Rtail) mL)
    (hClean : ∀ (capB stkB spB : BitVec 64) (ok : BitVec 32) (regsB : List RegionEntry)
      (scapB : Nat) (elemsB : List (BitVec 64))
      (sVisB : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkB scapB))
      (mC : Mem 64),
      stkB ≠ 0#64 → AllocMap.insert live0 mraw mcap stkB = none →
      capB.toNat * 16 ≤ scapB → scapB ≤ 2 ^ 64 → elemsB.length = capB.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regsB sVisB.live ⋆ sVisB.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stkB elemsB ⋆
        region (stkB + BitVec.ofNat 64 (elemsB.length * 8)) (scapB - elemsB.length * 8) ⋆
        Eq mObj ⋆ Rtail) mC →
      _Jbrk (capB, stkB, spB, ok, ()) mC)
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool)) (ml' : Mem 64),
      exprStkWeight st'.2.2.2 < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ Rtail) st' ml' →
      _L (st'.1, st'.2.1, st'.2.2.1, ()) ml') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsCompGray rt mraw (_Jbrk, ()) (_L, ()) cap stk
        (sp - 1#64) cur (td >>> (1 : BitVec 64)) (lkExprTag curE) 1#32) mL := by
  apply wp_call_of_spec; apply hHins; dsimp only [vals, Arg.val]
  refine lkLeafHmap_insert_step (s := sVis)
    (R := region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      Eq mObj ⋆ Rtail)
    (by framecalc using hmL) fun okG regs1 sVis1 m1 hm1 => ?_
  dsimp only [Prod.fst]
  by_cases hokG : okG = 0#64
  · rw [hokG]
    have hExit := hClean cap stk (sp - 1#64) 0#32 regs1 scap elems sVis1 m1 hstkNe hstkNone
      hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm1)
    sym => fsteps_nogrp; ftactic => exact hExit
  · sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jrm, ⟨⟩⟩ ⟨hJrm, _⟩; dsimp only [Blocks.get] at hJrm
      have hRoom : ∀ (capP stkP : BitVec 64) (regsP : List RegionEntry) (scapP : Nat)
          (elemsP : List (BitVec 64))
          (sVisP : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkP scapP))
          (mP : Mem 64),
          stkP ≠ 0#64 → AllocMap.insert live0 mraw mcap stkP = none →
          64 ≤ capP.toNat → capP.toNat ≤ 0x01000000 →
          capP.toNat * 16 ≤ scapP → scapP ≤ 2 ^ 64 →
          elemsP.length = capP.toNat * 2 → gInit.length + 4 ≤ capP.toNat →
          DepsStkMatches st.1 elemsP gInit →
          (MultiHeapInv rt regsP sVisP.live ⋆ sVisP.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
            array64 stkP elemsP ⋆
            region (stkP + BitVec.ofNat 64 (elemsP.length * 8)) (scapP - elemsP.length * 8) ⋆
            Eq mObj ⋆ Rtail) mP →
          _Jrm (capP, stkP, 1#32, ()) mP :=
        fun capP stkP regsP scapP elemsP sVisP mP b1 b2 b3 b4 b5 b6 b7 b8 b9 hmP =>
          hJrm (capP, stkP, 1#32, ()) mP
            (deps_comp_push_wp hGet hRo hComp hcurLive b1 b2 b3 b4 b5 b6 b7 b8 hsp1 b9 hmP hClean
              (fun spN gN mN hlt hInv => ih (capP, stkP, spN, gN) mN hlt hInv))
      clear hJrm
      by_cases hNeed : cap.toNat < gInit.length + 4
      · have hgt : BitVec.ult cap (sp - 1#64 + 4#64) = true := by
          simp only [BitVec.ult]; rw [BitVec.toNat_add]
          exact decide_eq_true (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)
        have hncap := bv64_shl1_bv cap (by omega)
        have hncapN := bv64_shl1_nat cap (by omega)
        by_cases hhi : 0x01000000 < cap.toNat * 2
        · have hgtM : BitVec.ult 0x01000000#64 (cap <<< (1 : BitVec 64)) = true := by
            simp only [BitVec.ult]; exact decide_eq_true (by change 0x01000000 < _; omega)
          have hExit := hClean cap stk (sp - 1#64) 0#32 regs1 scap elems sVis1 m1 hstkNe hstkNone
            hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm1)
          sym => fsteps_nogrp; ftactic => exact hExit
        · have hleM : BitVec.ult 0x01000000#64 (cap <<< (1 : BitVec 64)) = false := by
            simp only [BitVec.ult]; exact decide_eq_false (by change ¬ (0x01000000 < _); omega)
          have hgtC : BitVec.ult cap (cap <<< (1 : BitVec 64)) = true := by
            simp only [BitVec.ult]; exact decide_eq_true (by omega)
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val]
            refine lkLeafStk_realloc_2word_step (ncap := cap <<< (1 : BitVec 64))
              (keepPairs := gInit.length) hstkNe hstkNone (by omega) (by omega) hcapSc hscapFit
              helLen (by omega) (by framecalc using hm1)
              (fun mO hmO => by
                dsimp only [Prod.fst]
                have hExit := hClean cap stk (sp - 1#64) 0#32 regs1 scap elems sVis1 mO hstkNe
                  hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hmO)
                sym => fsteps_nogrp; ftactic => exact hExit)
              (fun np regs' newScap newElems sVis' mN hnpNe hnpNone hnewLe hnewFit hlenN htakeN
                  hsEq hmN => by
                dsimp only [Prod.fst]
                have hgo := hRoom (cap <<< (1 : BitVec 64)) np regs' newScap newElems sVis' mN
                  hnpNe hnpNone (by omega) (by omega) hnewLe hnewFit hlenN (by omega)
                  (depsStkMatches_take_prefix hmatchInit (by omega) htakeN)
                  (by rw [hsEq mraw]; framecalc using hmN)
                sym => fsteps_nogrp; ftactic => exact hgo)
      · have hle : BitVec.ult cap (sp - 1#64 + 4#64) = false := by
          simp only [BitVec.ult]; rw [BitVec.toNat_add]
          exact decide_eq_false (by rw [show (4#64 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]; omega)
        have hgo := hRoom cap stk regs1 scap elems sVis1 m1 hstkNe hstkNone hcapLo hcapHi hcapSc
          hscapFit helLen (by omega) hmatchInit (by framecalc using hm1)
        sym => fsteps_nogrp; ftactic => exact hgo

private theorem deps_tag_wp {Γ : Env} {Q : Post [i32]} {st : DecodeSt} {d : LkDecodeEnvData}
    {mObj : Mem 64} {rt pool envRaw lps blk mraw cap stk sp cur td : BitVec 64}
    {mcap scap : Nat} {curE : LkExpr} {lpsV : List LkName} {live0 : AllocMap}
    {R : Mem 64 → Prop} {regs : List RegionEntry} {elems : List (BitVec 64)}
    {gInit : List (LkExpr × Bool)}
    {sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap)}
    {mL : Mem 64} {_Jbrk : Cont [i64, i64, i64, i32]} {_L : Cont [i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hHins : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNok : Γ.Has "lk_sc_name_ok" lkScNameOkBlkRoSpec)
    (hLc : Γ.Has "lk_sc_level_closed" lkScLevelClosedRoSpec)
    (hLlc : Γ.Has "lk_sc_level_list_closed" lkScLevelListClosedRoSpec)
    (hEnv : sfSafeEnvInv st envRaw d) (hRo : LkDecodeObjsRo st.1 mObj)
    (hBlk : ∀ (F' : Mem 64 → Prop) (m' : Mem 64), (R ⋆ F') m' → LkCleanBlockRo st.1 blk m')
    (hlps : LkListRealizes st.1 LkPersistMap.empty (LkName.Realizes st.1 LkPersistMap.empty)
      lpsV lps) (hcurLive : LiveExprIn st.1 cur curE)
    (hstkNe : stk ≠ 0#64) (hstkNone : AllocMap.insert live0 mraw mcap stk = none)
    (hcapLo : 64 ≤ cap.toNat) (hcapHi : cap.toNat ≤ 0x01000000)
    (hcapSc : cap.toNat * 16 ≤ scap) (hscapFit : scap ≤ 2 ^ 64)
    (helLen : elems.length = cap.toNat * 2) (hsp1 : (sp - 1#64).toNat = gInit.length)
    (hspLe : gInit.length < cap.toNat) (hmatchInit : DepsStkMatches st.1 elems gInit)
    (hmL : (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
      array64 stk elems ⋆
      region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
      (Eq mObj ⋆ (d.mem st envRaw ⋆ R))) mL)
    (hClean : ∀ (capB stkB spB : BitVec 64) (ok : BitVec 32) (regsB : List RegionEntry)
      (scapB : Nat) (elemsB : List (BitVec 64))
      (sVisB : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stkB scapB))
      (mC : Mem 64),
      stkB ≠ 0#64 → AllocMap.insert live0 mraw mcap stkB = none →
      capB.toNat * 16 ≤ scapB → scapB ≤ 2 ^ 64 → elemsB.length = capB.toNat * 2 →
      (ok = 0#32 ∨ ok = 1#32) →
      (MultiHeapInv rt regsB sVisB.live ⋆ sVisB.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stkB elemsB ⋆
        region (stkB + BitVec.ofNat 64 (elemsB.length * 8)) (scapB - elemsB.length * 8) ⋆
        (Eq mObj ⋆ (d.mem st envRaw ⋆ R))) mC →
      _Jbrk (capB, stkB, spB, ok, ()) mC)
    (hCont : ∀ (regsC : List RegionEntry)
      (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
      (mC : Mem 64),
      (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
        array64 stk elems ⋆
        region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
        (Eq mObj ⋆ (d.mem st envRaw ⋆ R))) mC →
      _L (cap, stk, sp - 1#64, ()) mC)
    (ih : ∀ (st' : BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool)) (ml' : Mem 64),
      exprStkWeight st'.2.2.2 < exprStkWeight gInit + lkDfsFrameWeight (lkExprWeight curE) false →
      DepsLoopInv rt mraw mcap st.1 live0 (Eq mObj ⋆ (d.mem st envRaw ⋆ R)) st' ml' →
      _L (st'.1, st'.2.1, st'.2.2.1, ()) ml') :
    wp (rs := [i32]) Γ Q (fun _ _ _ _ => False)
      (depsTag rt pool envRaw lps blk mraw (_Jbrk, ()) (_L, ()) cap stk
        (sp - 1#64) cur (td >>> (1 : BitVec 64))) mL := by
  apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
  refine ro_liveExpr_tag_spec hRo hcurLive (by framecalc using hmL) ?_
  dsimp only [Prod.fst]
  by_cases hComp : isCompoundExpr curE = true
  · obtain ⟨hn0, hn9, hn1, hn2, hle11, hn3, hn4⟩ := comp_tag_props hComp
    sym => fsteps_nogrp; ftactic =>
      rintro ⟨_Jgr, ⟨⟩⟩ ⟨hJgr, _⟩; dsimp only [Blocks.get] at hJgr
      have hEnterGr : _Jgr (1#32, ()) mL :=
        hJgr (1#32, ()) mL (deps_comp_gray_wp (Rtail := d.mem st envRaw ⋆ R)
          hRealloc hHins hGet hRo hComp hcurLive hstkNe hstkNone hcapLo hcapHi
          hcapSc hscapFit helLen hsp1 hspLe hmatchInit (by framecalc using hmL)
          (fun cB sB spB oB rB scB elB sVB mC a1 a2 a3 a4 a5 hokB hmC =>
            hClean cB sB spB oB rB scB elB sVB mC a1 a2 a3 a4 a5 hokB (by framecalc using hmC))
          ih)
      clear hJgr
      by_cases hProj : lkExprTag curE = 11#32
      · cases curE with
        | proj snmV _ _ =>
          rcases hcurLive with ⟨snmP, _, _, hC, hsnm, _, _⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
            dsimp only [Prod.fst]
            apply wp_call_of_spec; apply hNok
            dsimp only [vals, Arg.val, lkScNameOkBlkRoSpec]
            refine ⟨st, d, snmV, mObj, _, _, hEnv, hRo, hsnm,
              hBlk _ _ (by framecalc using hmL),
              by framecalc using hmL, by framecalc using hmL, fun rP => ?_⟩
            by_cases hrP : rP = 0#32
            · rw [hrP]
              have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL
                hstkNe hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
              sym => fsteps_nogrp; ftactic => exact hExit
            · sym => fsteps_nogrp
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | forallE _ _ _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ =>
          simp [lkExprTag] at hProj
      · sym => fsteps_nogrp
  · cases curE with
    | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _
    | mdata _ _ | proj _ _ _ => simp [isCompoundExpr] at hComp
    | bvar idxV =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨idxp, hC, _⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
        dsimp only [Prod.fst]
        by_cases hbad : (idxp &&& 1#64) = 0#64 ∨
            BitVec.ule (td >>> (1 : BitVec 64)) (idxp >>> (1 : BitVec 64)) = true
        · have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe
            hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
          rcases hbad with h0 | hge
          · sym => fsteps_nogrp; ftactic => exact hExit
          · by_cases h0 : (idxp &&& 1#64) = 0#64
            · sym => fsteps_nogrp; ftactic => exact hExit
            · sym => fsteps_nogrp; ftactic => exact hExit
        · obtain ⟨h1, hlt⟩ := not_or.mp hbad
          have hlt' : BitVec.ult (idxp >>> (1 : BitVec 64)) (td >>> (1 : BitVec 64)) = true := by
            have hf := Bool.eq_false_iff.mpr hlt
            simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hf
            simp only [BitVec.ult, decide_eq_true_eq]; exact hf
          have hgo := hCont regs sVis mL hmL
          sym => fsteps_nogrp; ftactic => exact hgo
    | lit _ =>
      dsimp only [lkExprTag]; have hgo := hCont regs sVis mL hmL
      sym => fsteps_nogrp; ftactic => exact hgo
    | fvar _ | mvar _ =>
      dsimp only [lkExprTag]
      have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe
        hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
      sym => fsteps_nogrp; ftactic => exact hExit
    | sort u0 =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨up, hC, hu0⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
        dsimp only [Prod.fst]
        apply wp_call_of_spec; apply hLc
        dsimp only [vals, Arg.val, lkScLevelClosedRoSpec]
        refine ⟨st.1, mObj, regs, sVis.live, u0, lpsV,
          sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
          region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
          d.mem st envRaw ⋆ R, hRo, hu0.1, hlps, by framecalc using hmL,
          fun r regs2 m2 hr hm2 => ?_⟩
        rcases hr with rfl | rfl
        · have hExit := hClean cap stk (sp - 1#64) 0#32 regs2 scap elems sVis m2
            hstkNe hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm2)
          sym => fsteps_nogrp; ftactic => exact hExit
        · have hgo := hCont regs2 sVis m2 (by framecalc using hm2)
          sym => fsteps_nogrp; ftactic => exact hgo
    | const nmV usV =>
      dsimp only [lkExprTag]; rcases hcurLive with ⟨nmp, usp, hC, hnm, hus⟩
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
        refine ro_ctor_get0 hRo hC (by framecalc using hmL) ?_
        dsimp only [Prod.fst]
        apply wp_call_of_spec; apply hNok
        dsimp only [vals, Arg.val, lkScNameOkBlkRoSpec]
        refine ⟨st, d, nmV, mObj, _, _, hEnv, hRo, hnm,
          hBlk _ _ (by framecalc using hmL),
          by framecalc using hmL, by framecalc using hmL, fun r1 => ?_⟩
        by_cases hr1 : r1 = 0#32
        · rw [hr1]
          have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe
            hstkNone hcapSc hscapFit helLen (Or.inl rfl) hmL
          sym => fsteps_nogrp; ftactic => exact hExit
        · sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val]
            refine ro_ctor_get1 hRo hC (by framecalc using hmL) ?_
            dsimp only [Prod.fst]
            apply wp_call_of_spec; apply hLlc
            dsimp only [vals, Arg.val, lkScLevelListClosedRoSpec]
            refine ⟨st.1, mObj, regs, sVis.live, usV, lpsV,
              sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆
              d.mem st envRaw ⋆ R, hRo, hus.1, hlps, by framecalc using hmL,
              fun r2 regs2 m2 hr2 hm2 => ?_⟩
            rcases hr2 with rfl | rfl
            · have hExit := hClean cap stk (sp - 1#64) 0#32 regs2 scap elems sVis m2
                hstkNe hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm2)
              sym => fsteps_nogrp; ftactic => exact hExit
            · have hgo := hCont regs2 sVis m2 (by framecalc using hm2)
              sym => fsteps_nogrp; ftactic => exact hgo

/-- Complete total-safety WP for real compiled `lk_sc_expr_deps_clean` supporting nullable
`LkCleanBlockRo` (`blk = 0#64` or live inductive-block names array in `R`). -/
theorem lk_sc_expr_deps_clean_blk_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hHinit : Γ.Has "lk_hmap_init" lkHmapInitSpec)
    (hHdest : Γ.Has "lk_hmap_destroy" lkHmapDestroySpec)
    (hHget : Γ.Has "lk_hmap_get_or" lkHmapGetOrSpec)
    (hHins : Γ.Has "lk_hmap_insert" lkHmapInsertSemSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNok : Γ.Has "lk_sc_name_ok" lkScNameOkBlkRoSpec)
    (hLc : Γ.Has "lk_sc_level_closed" lkScLevelClosedRoSpec)
    (hLlc : Γ.Has "lk_sc_level_list_closed" lkScLevelListClosedRoSpec) :
    ∀ xs m Q, lkScExprDepsCleanBlkSpec xs m Q (fun _ _ _ _ => False) →
      Func.wp Γ lk_sc_expr_deps_clean.body xs m Q (fun _ _ _ _ => False) := by
  dsimp [lk_sc_expr_deps_clean]
  rintro ⟨rt, pool, envRaw, e, lps, blk, ⟨⟩⟩ m Q
    ⟨st, d, mObj, regs0, live0, eV, lpsV, R, hEnv, hRo, he, hlps, hBlk, hm0, hQ⟩
  unfold Func.wp lk_sc_expr_deps_clean_body
  let Rf : Mem 64 → Prop := Eq mObj ⋆ (d.mem st envRaw ⋆ R)
  by_cases hrt0 : rt = 0#64
  · rw [hrt0]; sym => fsteps; ftactic => exact hQ 0#32 regs0 m (Or.inl rfl) hm0
  have henv0 := hEnv.1; obtain ⟨he0, heE⟩ := ro_liveExpr_ne0_even he
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
    refine ⟨regs0, live0, Rf, by dsimp only [Rf]; framecalc using hm0, fun mraw m1 hresM => ?_⟩
    rcases hresM with ⟨rfl, _, hm1⟩ |
      ⟨regs1, mcap, _, hmNe, _, hmLe, _, _, _, hmLt, hmNone, hm1⟩
    · sym => fsteps; ftactic =>
        exact hQ 0#32 regs0 m1 (Or.inl rfl) (by dsimp only [Rf] at hm1; framecalc using hm1)
    change 32 ≤ mcap at hmLe; have hmFit : mcap ≤ 2 ^ 64 := by omega
    obtain ⟨v0, v1, v2, v3, hmHdr⟩ := region_split_hmapHdr (p := mraw) (m := m1) hmLe hmFit
      (R := MultiHeapInv rt regs1 (AllocMap.insert live0 mraw mcap) ⋆ Rf) (by framecalc using hm1)
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hHinit; dsimp only [vals, Arg.val, lkHmapInitSpec]
      refine ⟨v0, v1, v2, v3,
        region (mraw + 32#64) (mcap - 32) ⋆
        MultiHeapInv rt regs1 (AllocMap.insert live0 mraw mcap) ⋆
        Rf, by framecalc using hmHdr, fun m2 hm2 => ?_⟩
      apply wp_call_of_spec; apply hMalloc; dsimp only [vals, Arg.val, c0MheapMallocSpec]
      refine ⟨regs1, AllocMap.insert live0 mraw mcap,
        lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆ Rf,
        by framecalc using hm2, fun sraw m3 hresS => ?_⟩
      rcases hresS with ⟨rfl, _, hm3⟩ |
        ⟨regs2, scap0, _, hsNe, _, hsLe, _, _, _, hsLt, hsNone, hm3⟩
      · sym => fsteps_nogrp; ftactic =>
          let sE : LkLeafHmap (AllocMap.insert live0 mraw mcap) := LkLeafHmap.empty _
          have hsm : sE.mem mraw = lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 := by
            funext mx; simp [sE, LkLeafHmap.mem, LkLeafHmap.empty, lkSlot24BufFoot, sep_emp]
          have hsl : sE.live = AllocMap.insert live0 mraw mcap := rfl
          apply wp_call_of_spec; apply hHdest; dsimp only [vals, Arg.val]
          refine lkLeafHmap_destroy_step (s := sE) (m := m3)
            (R := region (mraw + 32#64) (mcap - 32) ⋆ Rf)
            (by rw [hsl, hsm]; framecalc using hm3) fun regsD mD hmD => ?_
          have hmReg := hmapHdr_slack_to_region hmLe hmFit
            (by framecalc using hmD : (lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆
              region (mraw + 32#64) (mcap - 32) ⋆
              (MultiHeapInv rt regsD (AllocMap.insert live0 mraw mcap) ⋆ Rf)) mD)
          apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
          refine ⟨regsD, AllocMap.insert live0 mraw mcap, Rf, ?_⟩
          rw [ite_eq_right hmNe]
          refine ⟨mcap, AllocMap.insert_self live0 mraw mcap, by framecalc using hmReg,
            fun regsF mF _ hmF => ?_⟩
          rw [allocMap_erase_insert_self_of_none hmNone] at hmF
          sym => fsteps; ftactic =>
            exact hQ 0#32 regsF mF (Or.inl rfl) (by dsimp only [Rf] at hmF; framecalc using hmF)
      change 1024 ≤ scap0 at hsLe; have hsFit : scap0 ≤ 2 ^ 64 := by omega
      obtain ⟨elems0, helLen0, hmArr0⟩ := region_split_array64_lt (p := sraw) (m := m3) (n := 128)
        (by omega) hsFit
        (R := MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live0 mraw mcap) sraw scap0) ⋆
          lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 ⋆ region (mraw + 32#64) (mcap - 32) ⋆ Rf)
        (by framecalc using hm3)
      obtain ⟨Rp0, hp0, hcl0⟩ := array64_focus_pair_lt (idx := 0) (by omega) (by decide)
        (by framecalc using hmArr0 : (array64 sraw elems0 ⋆ _) m3)
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, BitVec.add_zero] at hp0 hcl0
      clear hmArr0 hm3 hm2 hmHdr hm1 hm0
      sym => fsteps_nogrp; ftactic =>
        rename_i m4 hm4
        have hmStk0 := hcl0 e 0#64 m4 (by framecalc using hm4)
        let elemsInit := (elems0.set 0 e).set 1 0#64
        have hmMatch0 : DepsStkMatches st.1 elemsInit [(eV, false)] := by
          have h0 : DepsStkMatches st.1 elems0 [] := ⟨by simp, fun _ hk => by cases hk⟩
          simpa [elemsInit] using
            depsStkMatches_push (isPost := false) h0 (by simp [helLen0]) he rfl
        let sVis0 : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) sraw scap0) :=
          LkLeafHmap.empty _
        rintro ⟨_Jbrk, ⟨⟩⟩ ⟨hJbrk, _⟩; dsimp only [Blocks.get] at hJbrk
        have hClean : ∀ (cap stk spB : BitVec 64) (ok : BitVec 32) (regs : List RegionEntry)
            (scap : Nat) (elems : List (BitVec 64))
            (sVis : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
            (mC : Mem 64),
            stk ≠ 0#64 → AllocMap.insert live0 mraw mcap stk = none →
            cap.toNat * 16 ≤ scap → scap ≤ 2 ^ 64 → elems.length = cap.toNat * 2 →
            (ok = 0#32 ∨ ok = 1#32) →
            (MultiHeapInv rt regs sVis.live ⋆ sVis.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
              array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf) mC →
            _Jbrk (cap, stk, spB, ok, ()) mC := fun cap stk spB ok regs scap elems sVis mC
              a1 a2 a3 a4 a5 hok hmC =>
          hJbrk (cap, stk, spB, ok, ()) mC (deps_cleanup_wp hHdest hFree hmNe hmNone hmLe hmFit
            a1 a2 a3 a4 a5 hmC fun regs' m' hm' =>
              hQ ok regs' m' hok (by dsimp only [Rf] at hm'; framecalc using hm'))
        clear hJbrk
        refine wp_while_record_mem (ts := [i64, i64, i64])
          (α := BitVec 64 × BitVec 64 × BitVec 64 × List (LkExpr × Bool))
          (fun s => (s.1, s.2.1, s.2.2.1, ()))
          (fun s => exprStkWeight s.2.2.2)
          (DepsLoopInv rt mraw mcap st.1 live0 Rf)
          (fun _L hL => hL (64#64, sraw, 1#64, [(eV, false)]) m4
            ⟨regs2, scap0, elemsInit, sVis0, hsNe, hsNone, by decide, by decide,
             by change 64 * 16 ≤ scap0; omega, hsFit, by simp [elemsInit, helLen0], by simp,
             by simp, hmMatch0, by
               have hl : elemsInit.length * 8 = 1024 := by simp [elemsInit, helLen0]
               have h128 : (128 * 8 : Nat) = 1024 := rfl; rw [h128] at hmStk0
               have hsm : sVis0.mem mraw = lkHmapHdrMem mraw 0#64 0#64 0#64 0#64 := by
                 funext mx; simp [sVis0, LkLeafHmap.mem, LkLeafHmap.empty, lkSlot24BufFoot, sep_emp]
               have hsl : sVis0.live =
                   AllocMap.insert (AllocMap.insert live0 mraw mcap) sraw scap0 := rfl
               rw [hl, hsm, hsl]; dsimp only [elemsInit, Rf] at hmStk0 ⊢; framecalc using hmStk0⟩)
          fun _L ⟨cap, stk, sp, g⟩ mL
            ⟨regs, scap, elems, sVis, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
             helLen, hspEq, hgleCap, hmatch, hmL⟩ ih => ?_
        dsimp only [Blocks.get]
        by_cases hsp0 : sp = 0#64
        · subst hsp0; have hExit := hClean cap stk 0#64 1#32 regs scap elems sVis mL hstkNe hstkNone
            hcapSc hscapFit helLen (Or.inr rfl) hmL
          clear ih hClean; sym => fsteps_nogrp
        have hgNe : g ≠ [] := fun h =>
          hsp0 (BitVec.eq_of_toNat_eq (by rw [h] at hspEq; simpa using hspEq))
        obtain ⟨gInit, curE, isPost, hgEq, hgLen, hmatchInit, hcurLive, htdOk, hwtEq⟩ :=
          depsStkMatches_pop hgNe hmatch
        have hspPos : 0 < sp.toNat := by omega
        have hspGt : BitVec.ult 0#64 sp = true := by simp [BitVec.ult, hspPos]
        have hsp1 : (sp - 1#64).toNat = gInit.length := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ sp.toNat; omega)]
          change sp.toNat - 1 = gInit.length; omega
        have hltP : gInit.length * 2 + 1 < elems.length := by omega
        obtain ⟨Rpop, hpPop, _⟩ := deps_write_pair (idx := sp - 1#64) (by omega) (by omega)
          (by framecalc using hmL : (array64 stk elems ⋆ _) mL)
        have hcurAt : elems[(sp - 1#64).toNat * 2]'(by omega) =
            elems.getD (gInit.length * 2) 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          congr 1; omega
        have htdAt : elems[(sp - 1#64).toNat * 2 + 1]'(by omega) =
            elems.getD (gInit.length * 2 + 1) 0#64 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltP, Option.getD_some]
          congr 1; omega
        rw [hcurAt, htdAt] at hpPop
        generalize hcurG : elems.getD (gInit.length * 2) 0#64 = cur at hpPop hcurLive
        generalize htdG : elems.getD (gInit.length * 2 + 1) 0#64 = td at hpPop htdOk
        have hCont : ∀ (regsC : List RegionEntry)
            (sVisC : LkLeafHmap (AllocMap.insert (AllocMap.insert live0 mraw mcap) stk scap))
            (mC : Mem 64),
            (MultiHeapInv rt regsC sVisC.live ⋆ sVisC.mem mraw ⋆ region (mraw + 32#64) (mcap - 32) ⋆
              array64 stk elems ⋆
              region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf) mC →
            _L (cap, stk, sp - 1#64, ()) mC := fun regsC sVisC mC hmC =>
          ih (cap, stk, sp - 1#64, gInit) mC
            (by dsimp only; rw [hwtEq]; cases isPost <;> simp [lkDfsFrameWeight] <;>
                  have := lkExprWeight_pos curE <;> omega)
            ⟨regsC, scap, elems, sVisC, hstkNe, hstkNone, hcapLo, hcapHi, hcapSc, hscapFit,
             helLen, hsp1, by omega, hmatchInit, hmC⟩
        cases isPost with
        | true =>
          simp only [↓reduceIte] at htdOk
          have hSave : True → _ := fun _ => hmL; clear hmL
          sym => fsteps_nogrp; ftactic =>
            have hmL := hSave trivial; clear hSave hpPop
            apply wp_call_of_spec; apply hHins; dsimp only [vals, Arg.val]
            refine lkLeafHmap_insert_step (s := sVis)
              (R := region (mraw + 32#64) (mcap - 32) ⋆ array64 stk elems ⋆
                region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf)
              (by framecalc using hmL) fun okI regs' sVis' m' hm' => ?_
            dsimp only [Prod.fst]
            by_cases hokI : okI = 0#64
            · rw [hokI]
              have hExit := hClean cap stk (sp - 1#64) 0#32 regs' scap elems sVis' m' hstkNe
                hstkNone hcapSc hscapFit helLen (Or.inl rfl) (by framecalc using hm')
              sym => fsteps_nogrp; ftactic => exact hExit
            · have hgo := hCont regs' sVis' m' (by framecalc using hm')
              sym => fsteps_nogrp; ftactic => exact hgo
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htdOk
          obtain ⟨hc0, hcE⟩ := ro_liveExpr_ne0_even hcurLive
          have hSave : True → _ := fun _ => hmL; clear hmL
          sym => fsteps_nogrp; ftactic =>
            have hmL := hSave trivial; clear hSave hpPop
            apply wp_call_of_spec; apply hHget; dsimp only [vals, Arg.val]
            refine lkLeafHmap_get_or_step (s := sVis)
              (R := MultiHeapInv rt regs sVis.live ⋆ region (mraw + 32#64) (mcap - 32) ⋆
                array64 stk elems ⋆
                region (stk + BitVec.ofNat 64 (elems.length * 8)) (scap - elems.length * 8) ⋆ Rf)
              (by framecalc using hmL) fun seen => ?_
            dsimp only [Prod.fst]
            by_cases hgray : seen = 0xFFFFFFFFFFFFFFFF#64
            · rw [hgray]
              have hExit := hClean cap stk (sp - 1#64) 0#32 regs scap elems sVis mL hstkNe hstkNone
                hcapSc hscapFit helLen (Or.inl rfl) hmL
              clear ih hCont hClean; sym => fsteps_nogrp
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jtag, ⟨⟩⟩ ⟨hJtag, _⟩; dsimp only [Blocks.get] at hJtag
              have hEnterTag : _Jtag () mL := hJtag () mL (deps_tag_wp hRealloc hHins hTag hGet
                hNok hLc hLlc hEnv hRo hBlk hlps hcurLive hstkNe hstkNone hcapLo hcapHi hcapSc
                hscapFit
                helLen hsp1 (by omega) hmatchInit hmL hClean hCont
                (fun st' ml' hlt hInv => ih st' ml' (by dsimp only; rw [hwtEq]; exact hlt) hInv))
              clear hJtag
              by_cases hskip : seen ≠ 0#64 ∧
                  BitVec.ule seen ((td >>> (1 : BitVec 64)) + 1#64) = true
              · rcases hskip with ⟨hs0, hsle⟩
                have hgo := hCont regs sVis mL hmL
                clear ih hClean hEnterTag; sym => fsteps_nogrp; ftactic => exact hgo
              · by_cases h0 : seen = 0#64
                · rw [h0]; clear ih hClean hCont; sym => fsteps_nogrp
                · have hf : BitVec.ule seen ((td >>> (1 : BitVec 64)) + 1#64) = false :=
                    Bool.eq_false_iff.mpr fun ht => hskip ⟨h0, ht⟩
                  clear ih hClean hCont; sym => fsteps_nogrp


/-! ## 2. Direct `sfCanonΓL1 lkSfRtLiveMod ro` Lift -/

private abbrev depsCoreCallees : List Fn :=
  [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc, lk_obj_tag, lk_ctor_get,
   lk_name_eq, lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]

private theorem depsCore_sub_lt : List.Sublist depsCoreCallees lkCoreFullMod.fns := by
  have hM : List.Sublist [c0_mheap_malloc, c0_mheap_free, c0_mheap_realloc] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["c0_mheap_malloc", "c0_mheap_free", "c0_mheap_realloc"] : List Sym).contains f.name) rfl
  have hO : List.Sublist [lk_obj_tag, lk_ctor_get] lkObj_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_obj_tag" || f.name == "lk_ctor_get") rfl
  have hN : List.Sublist [lk_name_eq] lkName_fns :=
    list_sublist_of_filter_eq_lt (fun f => f.name == "lk_name_eq") rfl
  have hH : List.Sublist [lk_hmap_init, lk_hmap_destroy, lk_hmap_get_or, lk_hmap_insert]
      lkHashMap_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      (["lk_hmap_init", "lk_hmap_destroy", "lk_hmap_get_or",
        "lk_hmap_insert"] : List Sym).contains f.name) rfl
  have h := lkCore_sub_of_parts hM hO hN (List.nil_sublist _) (List.nil_sublist _) hH
    (List.nil_sublist _)
  simpa only [List.nil_append, List.append_nil, List.cons_append] using h

private theorem depsFlags_sub_lt : List.Sublist [lk_env_is_entry_clean] lkStd3CleanFlags_fns :=
  list_sublist_of_filter_eq_lt (fun f => f.name == "lk_env_is_entry_clean") rfl

private theorem depsChk_sub_lt :
    List.Sublist [lk_sc_name_in_list, lk_sc_name_ok, lk_sc_level_closed,
      lk_sc_level_list_closed, lk_sc_expr_deps_clean] lkStd3CleanCheck_fns :=
  list_sublist_of_filter_eq_lt (fun f =>
    (["lk_sc_name_in_list", "lk_sc_name_ok", "lk_sc_level_closed",
      "lk_sc_level_list_closed", "lk_sc_expr_deps_clean"] : List Sym).contains f.name) rfl

/-- Lifts `lk_sc_expr_deps_clean` (`lkScExprDepsCleanBlkSpec`) directly into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`)! -/
theorem sfCanonΓL1_has_sc_expr_deps_clean_blk (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sc_expr_deps_clean" lkScExprDepsCleanBlkSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hRea := sfCanonΓL1_has_mheap_realloc ro hnd
  have hFre := sfCanonΓL1_has_mheap_free ro hnd
  have hTag := FullWpL1Env.sfCanonΓL1_has_obj_tag ro hnd
  have hGet := FullWpL1Env.sfCanonΓL1_has_ctor_get ro hnd
  have hHi := sfCanonΓL1_has_hmap_init ro hnd
  have hHd := sfCanonΓL1_has_hmap_destroy ro hnd
  have hHg := sfCanonΓL1_has_hmap_get_or ro hnd
  have hHs := sfCanonΓL1_has_hmap_insert_sem ro hnd
  have hInL := sfCanonΓL1_has_sc_name_in_list_ro ro hnd
  have hNok := sfCanonΓL1_has_sc_name_ok_blk_ro ro hnd
  have hLcChk : List.Sublist [lk_sc_name_in_list, lk_sc_level_closed] lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_sc_name_in_list" || f.name == "lk_sc_level_closed") rfl
  have hLc := sfL1_has_of_sub_d2 ro hnd
    (callees := depsCoreCallees ++ [lk_sc_name_in_list]) (f := lk_sc_level_closed)
    (by
      have hSc := std3Clean_parts_sub (List.nil_sublist _) (List.nil_sublist _) hLcChk
      simpa only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc] using
        std3Clean_sub_l1 depsCore_sub_lt (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_level_closed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_level_closed_ro_wp _ hMal hRea hFre hTag hGet hInL xs m Q hs)
  have hLlcChk : List.Sublist [lk_sc_level_closed, lk_sc_level_list_closed]
      lkStd3CleanCheck_fns :=
    list_sublist_of_filter_eq_lt (fun f =>
      f.name == "lk_sc_level_closed" || f.name == "lk_sc_level_list_closed") rfl
  have hLlc := sfL1_has_of_sub_d2 ro hnd
    (callees := depsCoreCallees ++ [lk_sc_level_closed]) (f := lk_sc_level_list_closed)
    (by
      have hSc := std3Clean_parts_sub (List.nil_sublist _) (List.nil_sublist _) hLlcChk
      simpa only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc] using
        std3Clean_sub_l1 depsCore_sub_lt (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_level_list_closed_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sc_level_list_closed_ro_wp _ hTag hGet hLc xs m Q _ hs)
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := depsCoreCallees ++ [lk_env_is_entry_clean, lk_sc_name_in_list, lk_sc_name_ok,
      lk_sc_level_closed, lk_sc_level_list_closed])
    (f := lk_sc_expr_deps_clean)
    (by
      have hSc := std3Clean_parts_sub depsFlags_sub_lt (List.nil_sublist _) depsChk_sub_lt
      simpa only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc] using
        std3Clean_sub_l1 depsCore_sub_lt (List.nil_sublist _) hSc)
    (by t_kernel_rfl) lk_sc_expr_deps_clean_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sc_expr_deps_clean_blk_wp _ hMal hRea hFre hHi hHd hHg hHs hTag hGet hNok hLc hLlc
        xs m Q hs)

end

/-! ## 3. Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 lkScExprDepsCleanBlkSpec
#assert_std3 lk_sc_expr_deps_clean_blk_wp
#assert_std3 sfCanonΓL1_has_sc_expr_deps_clean_blk

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivIndStagesInner7CleanDeps
