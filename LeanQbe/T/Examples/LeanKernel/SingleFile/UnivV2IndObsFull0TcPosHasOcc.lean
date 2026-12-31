/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage3Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Full `0`-TC-Hyp Closure — Shard 2b-1: Exact `lk_v2_ind_has_occ` Converse & InstFvar
  Preservation (`SingleFile/UnivV2IndObsFull0TcPosHasOcc`)

100% architecture-free (`0` ISA imports `#eval` guard including `LeanQbe.T.RiscV`,
`set_option autoImplicit false`, `set_option framecalc.check true`, `XPost := False`, `<= std3`,
`100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new
public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **`v2IndFull0Tc_noLit_instFvar` & `v2IndFull0Tc_noLet_instFvar`:**
   preserve `tcNoLitProjMData` and `v2ObsExprNoLet` under single-fvar instantiation.
2. **`v2IndFull0Tc_hasOcc_walk_both`:**
   upgrades `v2Obs_hasOcc_walk` on `tcNoLitProjMData ∧ v2ObsExprNoLet` expressions with the
   exact converse `r = 1#32 → v2Obs_lkExprHasOcc indNm eE = true`, ensuring `s3PlanPosBinders`
   tracks `lk_v2_ind_check_positivity`'s `ngIdx` advancement 100% identically for ALL inductives!
-/

set_option autoImplicit false
set_option framecalc.check true

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsFull0TcPosHasOcc leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosHasOcc

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.ProofsTwoZone
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase UnivDeclStepTotalSafeBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf
  lkTwoZoneExt_free_buf)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundHelpers
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeChecksBase
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage3Base
open UnivV2IndObsFieldBridgeWhnfCore (v2ObsExprNoLet)
open UnivV2Tc4DischargeMeta (tcNoLitProjMData)
open scoped LeanQbe.T.FC

/-! ## 1. `tcNoLitProjMData` & `v2ObsExprNoLet` Preservation Under Single-FVar Instantiation -/

public section

theorem v2IndFull0Tc_noLit_instFvar (fid : LkName) :
    ∀ (e : LkExpr) (k : Nat),
      tcNoLitProjMData e = true → tcNoLitProjMData (e.instantiatePure k [.fvar fid] false) = true
  | .bvar j, k, _ => by
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    split
    · rfl
    · split
      · rename_i hge hlt; have hz : j - k = 0 := by omega
        rw [hz]; split
        · simp [List.getD, tcNoLitProjMData]
        · simp [List.getD, LkExpr.liftLooseBVarsPure, tcNoLitProjMData]
      · rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => by
    simp [LkExpr.instantiatePure, tcNoLitProjMData]
  | .app f a, k, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    simp [LkExpr.instantiatePure, tcNoLitProjMData, v2IndFull0Tc_noLit_instFvar fid f k h.1,
      v2IndFull0Tc_noLit_instFvar fid a k h.2]
  | .lam _ d b _, k, h | .forallE _ d b _, k, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    simp [LkExpr.instantiatePure, tcNoLitProjMData, v2IndFull0Tc_noLit_instFvar fid d k h.1,
      v2IndFull0Tc_noLit_instFvar fid b (k + 1) h.2]
  | .letE _ t v b _, k, h => by
    simp only [tcNoLitProjMData, Bool.and_eq_true] at h
    simp [LkExpr.instantiatePure, tcNoLitProjMData, v2IndFull0Tc_noLit_instFvar fid t k h.1.1,
      v2IndFull0Tc_noLit_instFvar fid v k h.1.2, v2IndFull0Tc_noLit_instFvar fid b (k + 1) h.2]
  | .mvar _, _, h | .lit _, _, h | .mdata _ _, _, h | .proj _ _ _, _, h => by
    simp [tcNoLitProjMData] at h

theorem v2IndFull0Tc_noLet_instFvar (fid : LkName) :
    ∀ (e : LkExpr) (k : Nat),
      v2ObsExprNoLet e = true → v2ObsExprNoLet (e.instantiatePure k [.fvar fid] false) = true
  | .bvar j, k, _ => by
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    split
    · rfl
    · split
      · rename_i hge hlt; have hz : j - k = 0 := by omega
        rw [hz]; split
        · simp [List.getD, v2ObsExprNoLet]
        · simp [List.getD, LkExpr.liftLooseBVarsPure, v2ObsExprNoLet]
      · rfl
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => by
    simp [LkExpr.instantiatePure, v2ObsExprNoLet]
  | .app f a, k, h => by
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at h
    simp [LkExpr.instantiatePure, v2ObsExprNoLet, v2IndFull0Tc_noLet_instFvar fid f k h.1,
      v2IndFull0Tc_noLet_instFvar fid a k h.2]
  | .lam _ d b _, k, h | .forallE _ d b _, k, h => by
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at h
    simp [LkExpr.instantiatePure, v2ObsExprNoLet, v2IndFull0Tc_noLet_instFvar fid d k h.1,
      v2IndFull0Tc_noLet_instFvar fid b (k + 1) h.2]
  | .letE _ _ _ _ _, _, h => by simp [v2ObsExprNoLet] at h
  | .mdata _ x, k, h | .proj _ _ x, k, h => by
    simp [LkExpr.instantiatePure, v2ObsExprNoLet, v2IndFull0Tc_noLet_instFvar fid x k h]

end

/-! ## 2. Exact `lk_v2_ind_has_occ` Converse (`r = 1#32 → v2Obs_lkExprHasOcc = true`) -/

private def hoExprSize : LkExpr → Nat
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => 1
  | .app f a => 1 + hoExprSize f + hoExprSize a
  | .lam _ d b _ | .forallE _ d b _ => 1 + hoExprSize d + hoExprSize b
  | .letE _ t v b _ => 1 + hoExprSize t + hoExprSize v + hoExprSize b
  | .mdata _ x | .proj _ _ x => 1 + hoExprSize x

private theorem hoExprSize_pos (e : LkExpr) : 0 < hoExprSize e := by
  cases e <;> simp [hoExprSize] <;> omega

private theorem ho_hasOcc_loop_ne1 {Γc : Env} {rt pool indName raw : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName} {F : Mem 64 → Prop}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hInv : v2HeapInv H R) (hIndNm : LiveNameIn H indName indNm)
    (hIndNmR : HeapReach H (rcSupp R) indName) :
    ∀ (k : Nat) (sp : BitVec 64) (stk : List (BitVec 64)) (es : List LkExpr) (m : Mem 64)
      (Q : BitVec 32 → Mem 64 → Prop),
      stk.length = 512 → sp.toNat = es.length → sp.toNat ≤ 512 →
      es.foldl (fun acc x => acc + hoExprSize x) 0 ≤ k →
      (∀ j (hj : j < es.length) (hjs : j < stk.length),
        LiveExprIn H (stk[j]'hjs) (es[j]'hj) ∧ HeapReach H (rcSupp R) (stk[j]'hjs) ∧
        v2Obs_lkExprHasOcc indNm (es[j]'hj) = false ∧
        tcNoLitProjMData (es[j]'hj) = true ∧ v2ObsExprNoLet (es[j]'hj) = true) →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk ⋆ F) m →
      (∀ r stk' m', stk'.length = 512 →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk' ⋆ F) m' →
        r ≠ 1#32 → Q r m') →
      v2IndHasOccLoop Γc pool indName raw Q k sp m := by
  obtain ⟨_, _, _, _, _, _, hIsSc, hTag, hGet, hNameEq, _, _, _⟩ := hCal
  intro k; induction k with
  | zero =>
    intro sp stk es m Q hstkL hspE _ hSz _ hm hQ
    have hNil : es = [] := by
      cases es with
      | nil => rfl
      | cons x xs =>
        have hpos := hoExprSize_pos x
        have hge : ∀ (l : List LkExpr) (a : Nat),
            a ≤ l.foldl (fun acc y => acc + hoExprSize y) a := by
          intro l; induction l with
          | nil => intro _; exact Nat.le_refl _
          | cons _ _ ih => intro a; exact Nat.le_trans (Nat.le_add_right _ _) (ih _)
        have := hge xs (0 + hoExprSize x)
        simp only [List.foldl_cons] at hSz; omega
    subst hNil; have hsp0 : sp = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hspE)
    exact ⟨hsp0, hQ 0#32 stk m hstkL hm (by decide)⟩
  | succ k ih =>
    intro sp stk es m Q hstkL hspE hspLe hSz hLive hm hQ
    unfold v2IndHasOccLoop
    by_cases hgt : (0#64 : BitVec 64).ult sp = true
    · rw [ite_eq_left hgt]
      have hspPos : 0 < sp.toNat := by simp [BitVec.ult] at hgt; omega
      have hIdxLt : sp.toNat - 1 < es.length := by omega
      have hIdxStk : sp.toNat - 1 < stk.length := by omega
      have hSubNat : (sp - 1#64).toNat = sp.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; simp
      let curP := stk[sp.toNat - 1]'hIdxStk
      have hCurEq : ∃ curE, curE = es[sp.toNat - 1]'hIdxLt := ⟨_, rfl⟩
      obtain ⟨curE, hCurDef⟩ := hCurEq
      have hCurAll := hLive (sp.toNat - 1) hIdxLt hIdxStk
      rw [← hCurDef] at hCurAll
      obtain ⟨hCurL, hCurR, hCurNoOcc, hCurNo, hCurNl⟩ := hCurAll
      obtain ⟨Rarr, hA1, _⟩ := v2Obs_array64_split_idx stk raw (sp.toNat - 1) hIdxStk curP
      have hOffEq : raw + (sp - 1#64) * 8#64 = raw + BitVec.ofNat 64 ((sp.toNat - 1) * 8) := by
        congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, hSubNat]
      refine ⟨curP, _, by rw [hOffEq]; have h1 := hm; rw [hA1] at h1; fperm h1, ?_⟩
      obtain ⟨hCurNe, hCurNs, tg, _, _, hcCur⟩ := v2Obs_liveExpr_ctor_s1 hCurL
      rw [ite_eq_right hCurNe]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [hCurNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hm) hInv.1.2.2.2.2.2.1
      obtain ⟨hdr, _, htg, _, _, hmHdr⟩ := liveCtor_sep hLh hcCur
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun t m2 => t = BitVec.ofNat 32 tg ∧ m2 = m) hTag
        (by dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcCur.2.1]; decide)]
            refine ⟨hdr, _, by fperm hmHdr, ?_, rfl⟩
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, htg]))
        fun t m2 ⟨ht, hm2⟩ => ?_
      cases ht; cases hm2
      let esInit := es.take (sp.toNat - 1)
      have hEsSplit : es = esInit ++ [curE] := by
        have hlen : es.length = (sp.toNat - 1) + 1 := by omega
        have h1 := List.take_append_drop (sp.toNat - 1) es
        have hdrop : es.drop (sp.toNat - 1) = [curE] := by
          apply List.ext_getElem (by simp [hlen])
          intro j hj1 _; have hj0 : j = 0 := by simp at hj1; omega
          subst hj0; simp [hCurDef]
        rw [hdrop] at h1; exact h1.symm
      have hSzSplit :
          esInit.foldl (fun acc x => acc + hoExprSize x) 0 + hoExprSize curE ≤ k + 1 := by
        have h1 := hSz; rw [hEsSplit, List.foldl_append] at h1; simpa using h1
      have hInitLive : ∀ j (hj : j < esInit.length) (hjs : j < stk.length),
          LiveExprIn H (stk[j]'hjs) (esInit[j]'hj) ∧ HeapReach H (rcSupp R) (stk[j]'hjs) ∧
          v2Obs_lkExprHasOcc indNm (esInit[j]'hj) = false ∧
          tcNoLitProjMData (esInit[j]'hj) = true ∧ v2ObsExprNoLet (esInit[j]'hj) = true := by
        intro j hj hjs
        have hj' : j < es.length := by simp [esInit] at hj; omega
        simpa [esInit, List.getElem_take] using hLive j hj' hjs
      have hTagEq : ∀ {t0 : Nat} {os : List (BitVec 64)} {sc0 : List UInt8},
          LkTwoZoneCtor H LkPersistMap.empty curP t0 os sc0 → tg = t0 := fun hc =>
        (lkTwoZoneCtor_det (fun _ => Or.inr rfl) hcCur hc).1
      have hPopStep : ∀ (hSzPop : esInit.foldl (fun acc x => acc + hoExprSize x) 0 ≤ k),
          v2IndHasOccLoop Γc pool indName raw Q k (sp - 1#64) m := fun hSzPop =>
        ih (sp - 1#64) stk esInit m Q hstkL (by simp [esInit, hSubNat]; omega) (by omega)
          hSzPop hInitLive hm hQ
      cases curE with
      | bvar _ | fvar _ | mvar _ | sort _ =>
        have hTgLt : tg = 0 ∨ tg = 1 ∨ tg = 2 ∨ tg = 3 := by
          first
          | (obtain ⟨_, hc, _⟩ := hCurL; exact Or.inl (hTagEq hc))
          | (obtain ⟨_, hc, _⟩ := hCurL; exact Or.inr (Or.inl (hTagEq hc)))
          | (obtain ⟨_, hc, _⟩ := hCurL; exact Or.inr (Or.inr (Or.inl (hTagEq hc))))
          | (obtain ⟨_, hc, _⟩ := hCurL; exact Or.inr (Or.inr (Or.inr (hTagEq hc))))
        have hNot4 : BitVec.ofNat 32 tg ≠ 4#32 := by
          rcases hTgLt with rfl | rfl | rfl | rfl <;> decide
        have hNot5 : BitVec.ofNat 32 tg ≠ 5#32 := by
          rcases hTgLt with rfl | rfl | rfl | rfl <;> decide
        have hNot67 : ¬ (BitVec.ofNat 32 tg = 6#32 ∨ BitVec.ofNat 32 tg = 7#32) := by
          rcases hTgLt with rfl | rfl | rfl | rfl <;> decide
        have hNot8 : BitVec.ofNat 32 tg ≠ 8#32 := by
          rcases hTgLt with rfl | rfl | rfl | rfl <;> decide
        have hNot10 : BitVec.ofNat 32 tg ≠ 10#32 := by
          rcases hTgLt with rfl | rfl | rfl | rfl <;> decide
        have hNot11 : BitVec.ofNat 32 tg ≠ 11#32 := by
          rcases hTgLt with rfl | rfl | rfl | rfl <;> decide
        rw [ite_eq_right hNot4, ite_eq_right hNot5, ite_eq_right hNot67, ite_eq_right hNot8,
          ite_eq_right hNot10, ite_eq_right hNot11]
        exact hPopStep (by simp [hoExprSize] at hSzSplit; omega)
      | const cn ls =>
        obtain ⟨cnP, _, hcC, hCnL, _⟩ := hCurL
        have hTg4 : tg = 4 := hTagEq hcC; subst hTg4
        rw [ite_eq_left rfl]
        have ⟨eCn, _, _, hGetCn⟩ := v2_ctor_obj_cell64 (rt := rt) hcC (k := 0) (by simp) (by simp)
        refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m3 => r = cnP ∧ m3 = m) hGet
          (hGetCn (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun r m3 ⟨hr, hm3⟩ => ?_
        cases hr; cases hm3
        have hCnNe : cn ≠ indNm := by
          simp only [v2Obs_lkExprHasOcc, beq_eq_false_iff_ne] at hCurNoOcc; exact hCurNoOcc
        have hUp1 := v2Obs_upNameAt_of_twoZone hInv (by fperm hm) hCnL
          (TwoZoneReach.step hCurR eCn)
        have hUp2 := v2Obs_upNameAt_of_twoZone hInv (by fperm hm) hIndNm hIndNmR
        refine v2Call1_mono (v2Obs_call1_of_has
          (k := fun eq m4 => eq = 0#32 ∧ m4 = m) hNameEq
          ⟨cn, indNm, hUp1, hUp2, ⟨by simp [hCnNe], rfl⟩⟩)
          fun eq m4 ⟨heq, hm4⟩ => ?_
        cases heq; cases hm4; rw [ite_eq_right (by decide)]
        exact hPopStep (by simp [hoExprSize] at hSzSplit; omega)
      | app fE aE =>
        obtain ⟨fP, aP, hcA, hFL, hAL⟩ := hCurL
        have hTg5 : tg = 5 := hTagEq hcA; subst hTg5
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        have ⟨eF, _, _, hGetF⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 0) (by simp) (by simp)
        have ⟨eA, _, _, hGetA⟩ := v2_ctor_obj_cell64 (rt := rt) hcA (k := 1) (by simp) (by simp)
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]; exact hQ 2#32 stk m hstkL hm (by decide)
        · rw [ite_eq_right hov]
          have hSpAdd2 : sp.toNat - 1 + 2 ≤ 512 := by
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hSubNat] at hov
            have hlt : sp.toNat - 1 + 2 < 2 ^ 64 := by omega
            simp [Nat.mod_eq_of_lt hlt] at hov; omega
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m3 => r = fP ∧ m3 = m) hGet
            (hGetF (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun r m3 ⟨hr, hm3⟩ => ?_
          cases hr; cases hm3
          obtain ⟨R1, h1a, h1b⟩ := v2Obs_array64_split_idx stk raw (sp.toNat - 1) hIdxStk fP
          refine ⟨curP, _, by rw [hOffEq]; have h1 := hm; rw [h1a] at h1; fperm h1,
            fun m4 hm4 => ?_⟩
          let stk1 := stk.set (sp.toNat - 1) fP
          have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
            rw [hOffEq] at hm4; rw [h1b]; fperm hm4
          have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4') hInv.1.2.2.2.2.2.1
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m5 => r = aP ∧ m5 = m4) hGet
            (hGetA (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun r m5 ⟨hr, hm5⟩ => ?_
          cases hr; cases hm5
          have hIdx2 : sp.toNat < stk1.length := by simp [stk1, hstkL]; omega
          have hOff2 : raw + ((sp - 1#64) + 1#64) * 8#64 =
              raw + BitVec.ofNat 64 (sp.toNat * 8) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            have h1 : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
              rw [BitVec.toNat_add, hSubNat]; simp; omega
            simp [BitVec.toNat_mul, h1]
          obtain ⟨R2, h2a, h2b⟩ := v2Obs_array64_split_idx stk1 raw sp.toNat hIdx2 aP
          refine ⟨stk1[sp.toNat]'hIdx2, _, by rw [hOff2]; have h1 := hm4'; rw [h2a] at h1; fperm h1,
            fun m6 hm6 => ?_⟩
          let stk2 := stk1.set sp.toNat aP
          have hm6' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk2 ⋆ F) m6 := by
            rw [hOff2] at hm6; rw [h2b]; fperm hm6
          simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hCurNoOcc
          simp only [tcNoLitProjMData, Bool.and_eq_true] at hCurNo
          simp only [v2ObsExprNoLet, Bool.and_eq_true] at hCurNl
          have hAdd2 : ((sp - 1#64) + 2#64).toNat = sp.toNat - 1 + 2 := by
            rw [BitVec.toNat_add, hSubNat]; simp; omega
          refine ih ((sp - 1#64) + 2#64) stk2 (esInit ++ [fE, aE]) m6 Q
            (by simp [stk2, stk1, hstkL]) (by simp [esInit, hAdd2]; omega) (by omega)
            (by rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                simp [hoExprSize] at hSzSplit; omega)
            (fun j hj hjs => ?_) hm6' hQ
          by_cases hj1 : j < esInit.length
          · have hlt : j < sp.toNat - 1 := by simp [esInit] at hj1; omega
            have hGet2Eq : stk2[j]'hjs = stk[j]'(by omega) := by
              simp [stk2, stk1, List.getElem_set_ne (by omega : sp.toNat ≠ j),
                List.getElem_set_ne (by omega : sp.toNat - 1 ≠ j)]
            rw [hGet2Eq, List.getElem_append_left hj1]; exact hInitLive j hj1 (by omega)
          · by_cases hj2 : j = sp.toNat - 1
            · subst hj2
              have hGet2Eq : stk2[sp.toNat - 1]'hjs = fP := by
                simp [stk2, stk1, List.getElem_set_ne (by omega : sp.toNat ≠ sp.toNat - 1),
                  List.getElem_set_self]
              have hEsEq : (esInit ++ [fE, aE])[sp.toNat - 1]'hj = fE := by
                rw [List.getElem_append_right (by simp [esInit]; omega)]
                have h0 : sp.toNat - 1 - esInit.length = 0 := by simp [esInit]; omega
                simp [h0]
              rw [hGet2Eq, hEsEq]
              exact ⟨hFL, TwoZoneReach.step hCurR eF, hCurNoOcc.1, hCurNo.1, hCurNl.1⟩
            · have hjEq : j = sp.toNat := by simp [esInit] at hj hj1; omega
              subst hjEq
              have hGet2Eq : stk2[sp.toNat]'hjs = aP := by simp [stk2, List.getElem_set_self]
              have hEsEq : (esInit ++ [fE, aE])[sp.toNat]'hj = aE := by
                rw [List.getElem_append_right (by simp [esInit]; omega)]
                have h1 : sp.toNat - esInit.length = 1 := by simp [esInit]; omega
                simp [h1]
              rw [hGet2Eq, hEsEq]
              exact ⟨hAL, TwoZoneReach.step hCurR eA, hCurNoOcc.2, hCurNo.2, hCurNl.2⟩
      | lam _ dE bE _ | forallE _ dE bE _ =>
        obtain ⟨_, dP, bP, hcB, _, hDL, hBL⟩ := hCurL
        have hTg67 : tg = 6 ∨ tg = 7 := by
          first | exact Or.inl (hTagEq hcB) | exact Or.inr (hTagEq hcB)
        have hNot4 : BitVec.ofNat 32 tg ≠ 4#32 := by rcases hTg67 with rfl | rfl <;> decide
        have hNot5 : BitVec.ofNat 32 tg ≠ 5#32 := by rcases hTg67 with rfl | rfl <;> decide
        have hIs67 : BitVec.ofNat 32 tg = 6#32 ∨ BitVec.ofNat 32 tg = 7#32 := by
          rcases hTg67 with rfl | rfl <;> simp
        rw [ite_eq_right hNot4, ite_eq_right hNot5, ite_eq_left hIs67]
        have ⟨eD, _, _, hGetD⟩ := v2_ctor_obj_cell64 (rt := rt) hcB (k := 1) (by simp) (by simp)
        have ⟨eB, _, _, hGetB⟩ := v2_ctor_obj_cell64 (rt := rt) hcB (k := 2) (by simp) (by simp)
        by_cases hov : (512#64 : BitVec 64).ult ((sp - 1#64) + 2#64) = true
        · rw [ite_eq_left hov]; exact hQ 2#32 stk m hstkL hm (by decide)
        · rw [ite_eq_right hov]
          have hSpAdd2 : sp.toNat - 1 + 2 ≤ 512 := by
            simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, hSubNat] at hov
            have hlt : sp.toNat - 1 + 2 < 2 ^ 64 := by omega
            simp [Nat.mod_eq_of_lt hlt] at hov; omega
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m3 => r = dP ∧ m3 = m) hGet
            (hGetD (by decide) m hLh _ _ ⟨rfl, rfl⟩)) fun r m3 ⟨hr, hm3⟩ => ?_
          cases hr; cases hm3
          obtain ⟨R1, h1a, h1b⟩ := v2Obs_array64_split_idx stk raw (sp.toNat - 1) hIdxStk dP
          refine ⟨curP, _, by rw [hOffEq]; have h1 := hm; rw [h1a] at h1; fperm h1,
            fun m4 hm4 => ?_⟩
          let stk1 := stk.set (sp.toNat - 1) dP
          have hm4' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk1 ⋆ F) m4 := by
            rw [hOffEq] at hm4; rw [h1b]; fperm hm4
          have hLh4 := lkTwoZoneExt_to_liveHeapInv (by fperm hm4') hInv.1.2.2.2.2.2.1
          refine v2Call1_mono (v2Obs_call1_of_has (k := fun r m5 => r = bP ∧ m5 = m4) hGet
            (hGetB (by decide) m4 hLh4 _ _ ⟨rfl, rfl⟩)) fun r m5 ⟨hr, hm5⟩ => ?_
          cases hr; cases hm5
          have hIdx2 : sp.toNat < stk1.length := by simp [stk1, hstkL]; omega
          have hOff2 : raw + ((sp - 1#64) + 1#64) * 8#64 =
              raw + BitVec.ofNat 64 (sp.toNat * 8) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            have h1 : ((sp - 1#64) + 1#64).toNat = sp.toNat := by
              rw [BitVec.toNat_add, hSubNat]; simp; omega
            simp [BitVec.toNat_mul, h1]
          obtain ⟨R2, h2a, h2b⟩ := v2Obs_array64_split_idx stk1 raw sp.toNat hIdx2 bP
          refine ⟨stk1[sp.toNat]'hIdx2, _, by rw [hOff2]; have h1 := hm4'; rw [h2a] at h1; fperm h1,
            fun m6 hm6 => ?_⟩
          let stk2 := stk1.set sp.toNat bP
          have hm6' : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ array64 raw stk2 ⋆ F) m6 := by
            rw [hOff2] at hm6; rw [h2b]; fperm hm6
          simp only [v2Obs_lkExprHasOcc, Bool.or_eq_false_iff] at hCurNoOcc
          simp only [tcNoLitProjMData, Bool.and_eq_true] at hCurNo
          simp only [v2ObsExprNoLet, Bool.and_eq_true] at hCurNl
          have hAdd2 : ((sp - 1#64) + 2#64).toNat = sp.toNat - 1 + 2 := by
            rw [BitVec.toNat_add, hSubNat]; simp; omega
          refine ih ((sp - 1#64) + 2#64) stk2 (esInit ++ [dE, bE]) m6 Q
            (by simp [stk2, stk1, hstkL]) (by simp [esInit, hAdd2]; omega) (by omega)
            (by rw [List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
                simp [hoExprSize] at hSzSplit; omega)
            (fun j hj hjs => ?_) hm6' hQ
          by_cases hj1 : j < esInit.length
          · have hlt : j < sp.toNat - 1 := by simp [esInit] at hj1; omega
            have hGet2Eq : stk2[j]'hjs = stk[j]'(by omega) := by
              simp [stk2, stk1, List.getElem_set_ne (by omega : sp.toNat ≠ j),
                List.getElem_set_ne (by omega : sp.toNat - 1 ≠ j)]
            rw [hGet2Eq, List.getElem_append_left hj1]; exact hInitLive j hj1 (by omega)
          · by_cases hj2 : j = sp.toNat - 1
            · subst hj2
              have hGet2Eq : stk2[sp.toNat - 1]'hjs = dP := by
                simp [stk2, stk1, List.getElem_set_ne (by omega : sp.toNat ≠ sp.toNat - 1),
                  List.getElem_set_self]
              have hEsEq : (esInit ++ [dE, bE])[sp.toNat - 1]'hj = dE := by
                rw [List.getElem_append_right (by simp [esInit]; omega)]
                have h0 : sp.toNat - 1 - esInit.length = 0 := by simp [esInit]; omega
                simp [h0]
              rw [hGet2Eq, hEsEq]
              exact ⟨hDL, TwoZoneReach.step hCurR eD, hCurNoOcc.1, hCurNo.1, hCurNl.1⟩
            · have hjEq : j = sp.toNat := by simp [esInit] at hj hj1; omega
              subst hjEq
              have hGet2Eq : stk2[sp.toNat]'hjs = bP := by simp [stk2, List.getElem_set_self]
              have hEsEq : (esInit ++ [dE, bE])[sp.toNat]'hj = bE := by
                rw [List.getElem_append_right (by simp [esInit]; omega)]
                have h1 : sp.toNat - esInit.length = 1 := by simp [esInit]; omega
                simp [h1]
              rw [hGet2Eq, hEsEq]
              exact ⟨hBL, TwoZoneReach.step hCurR eB, hCurNoOcc.2, hCurNo.2, hCurNl.2⟩
      | letE _ _ _ _ _ => simp [v2ObsExprNoLet] at hCurNl
      | lit _ | mdata _ _ | proj _ _ _ => simp [tcNoLitProjMData] at hCurNo
    · rw [ite_eq_right hgt]; exact hQ 0#32 stk m hstkL hm (by decide)

public theorem v2IndFull0Tc_hasOcc_walk_both {Γc : Env} {rt pool indName e : BitVec 64}
    {H : LkHeapMap} {ext : AllocMap} {R : Bag} {indNm : LkName} {eE : LkExpr}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hCal : V2IndObsPosHelperCallees Γc)
    (hInv : v2HeapInv H R) (hFr : LkExtFramed ext F)
    (hIndNm : LiveNameIn H indName indNm) (hIndNmR : HeapReach H (rcSupp R) indName)
    (he : LiveExprIn H e eE) (heR : HeapReach H (rcSupp R) e)
    (heNo : tcNoLitProjMData eE = true) (heNl : v2ObsExprNoLet eE = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, indName, e, ())
      (fun res m' => (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' ∧
        (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) ∧
        (res = 0#32 → v2Obs_lkExprHasOcc indNm eE = false) ∧
        (res = 1#32 → v2Obs_lkExprHasOcc indNm eE = true)) m := by
  have h1 := v2Obs_hasOcc_walk (pool := pool) hCal hInv hFr hIndNm hIndNmR he heR hm
  by_cases hOcc : v2Obs_lkExprHasOcc indNm eE = true
  · exact v2Call1_mono h1 fun res m' ⟨hm', hr, h0⟩ => ⟨hm', hr, h0, fun _ => hOcc⟩
  · have hNoOcc : v2Obs_lkExprHasOcc indNm eE = false := Bool.eq_false_iff.mpr hOcc
    have hCal0 := hCal
    obtain ⟨_, hConj, hHasSpec, _, _, _, hIsSc, _, _, _, _, hMal, hFree⟩ := hCal0
    have hNe1 : v2Call1 Γc "lk_v2_ind_has_occ" [i64, i64, i64, i64] i32 (rt, pool, indName, e, ())
        (fun res _ => res ≠ 1#32) m := by
      refine v2Obs_call1_of_has hHasSpec ?_
      obtain ⟨heNe, heNs, _, _, _, _⟩ := v2Obs_liveExpr_ctor_s1 he
      dsimp only [v2IndHasOccSpec]; rw [ite_eq_right heNe]
      refine v2Call1_mono (v2Obs_call1_of_has (k := fun sc m1 => sc = 0#32 ∧ m1 = m) hIsSc
        (by dsimp only [lkIsScalarSpec]; rw [heNs]; exact ⟨rfl, rfl⟩)) fun sc m1 ⟨hsc, hm1⟩ => ?_
      cases hsc; cases hm1; rw [ite_eq_right (by decide)]
      refine v2Call1_mono (v2Obs_call1_of_has
        (k := fun raw m2 => raw = 0#64 ∨ ∃ cap, raw ≠ 0#64 ∧ 4096 ≤ cap ∧ raw.toNat + cap < 2 ^ 64 ∧
          ext raw = none ∧
          (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ region raw cap ⋆ F) m2)
        hMal (lkTwoZoneExt_malloc_buf hm fun p mx hres => by
          rcases hres with ⟨h0, _⟩ | ⟨cap, hne, _, hsz, _, _, _, hfit, hnone, _, hmx⟩
          · exact Or.inl h0
          · exact Or.inr ⟨cap, hne, hsz, hfit, hnone, by fperm hmx⟩))
        fun raw m2 hmal => ?_
      by_cases hraw0 : raw = 0#64
      · rw [ite_eq_left hraw0]; decide
      · rw [ite_eq_right hraw0]
        rcases hmal with h0 | ⟨cap, _, hcap4096, hfit, hnone, hm2⟩
        · exact absurd h0 hraw0
        have hm2Sp : ((region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096)) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m2 := by
          have h0 : (region raw cap ⋆
              (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m2 := by fperm hm2
          rw [region_split_at (a := 4096) (b := cap) hcap4096 (by omega)] at h0; exact h0
        obtain ⟨mReg, mRest, hu, hd, hReg, hRest⟩ := sep_iff.mp (by fperm hm2Sp :
          (region raw 4096 ⋆ _) m2)
        obtain ⟨stk0, hstk0L, hArr0⟩ := region_to_array64 512 (by decide) hReg
        have hmArr0 : (array64 raw stk0 ⋆ (region (raw + 4096#64) (cap - 4096) ⋆
            (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F))) m2 :=
          sep_iff.mpr ⟨mReg, mRest, hu, hd, hArr0, hRest⟩
        obtain ⟨R0s, hA01, hA02⟩ := v2Obs_array64_split_idx stk0 raw 0 (by omega) e
        have hRaw0 : raw + BitVec.ofNat 64 (0 * 8) = raw := by simp
        rw [hRaw0] at hA01 hA02
        refine ⟨stk0[0]'(by omega), _, by have h1 := hmArr0; rw [hA01] at h1; fperm h1,
          fun m3 hm3 => ?_⟩
        have hm3' : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆
            array64 raw (stk0.set 0 e) ⋆ (region (raw + 4096#64) (cap - 4096) ⋆ F)) m3 := by
          rw [hA02]; fperm hm3
        refine ⟨hoExprSize eE, ho_hasOcc_loop_ne1 hCal hInv hIndNm hIndNmR
          (hoExprSize eE) 1#64 (stk0.set 0 e) [eE] m3 _ (by simp [hstk0L]) rfl (by decide)
          (by simp) (fun j hj hjs => ?_) hm3' (fun res stk' m4 hstk'L hm4 hne1 => ?_)⟩
        · have hj0 : j = 0 := by simp at hj; omega
          subst hj0; simp [List.getElem_set_self]
          exact ⟨he, heR, hNoOcc, heNo, heNl⟩
        · have hm4Reg : (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆
              region raw cap ⋆ F) m4 := by
            have hA : (region raw 4096 ⋆ (region (raw + 4096#64) (cap - 4096) ⋆
                LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m4 :=
              sep_mono (fun _ (hx : array64 raw stk' _) => by
                have h := array64_to_region (by omega : 8 * stk'.length ≤ 2 ^ 64) hx
                rwa [show 8 * stk'.length = 4096 by omega] at h)
                (by fperm hm4 : (array64 raw stk' ⋆ _) m4)
            have hB : ((region raw 4096 ⋆ region (raw + 4096#64) (cap - 4096)) ⋆
                (LkTwoZoneExtInv rt H LkPersistMap.empty (ext.insert raw cap) ⋆ F)) m4 := by
              fperm hA
            rw [← region_split_at (a := 4096) (b := cap) hcap4096 (by omega)] at hB; fperm hB
          have hEraseEq : (ext.insert raw cap).erase raw = ext := by
            funext q; by_cases hqr : q = raw
            · subst hqr; simp [AllocMap.erase, hnone]
            · simp [AllocMap.erase, AllocMap.insert, hqr]
          exact v2Obs_call0_of_has hFree (lkTwoZoneExt_free_buf hraw0 (by omega)
            (by simp [AllocMap.insert]) (by rw [hEraseEq]; exact hFr) hm4Reg fun _ _ => hne1)
    exact v2Call1_mono (v2Obs_call1_conj hConj h1 hNe1)
      fun res m' ⟨⟨hm', hr, h0⟩, hne1⟩ => ⟨hm', hr, h0, fun h1 => absurd h1 hne1⟩

#assert_std3 v2IndFull0Tc_noLit_instFvar
#assert_std3 v2IndFull0Tc_noLet_instFvar
#assert_std3 v2IndFull0Tc_hasOcc_walk_both

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFull0TcPosHasOcc
