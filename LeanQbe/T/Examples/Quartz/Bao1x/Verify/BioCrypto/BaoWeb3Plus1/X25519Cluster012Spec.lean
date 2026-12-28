/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.Dma3Plus1
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1.X25519Cluster012Base
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.KahnRun
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StaticKahnCert
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio.StaticKahnInst
import LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa.Theorems

/-!
# Kahn Step Specifications for `X25519_3Bio` (`BaoWeb3Plus1.X25519Cluster012Spec`)

Private-helper module providing per-core step extraction (`core0At_stepSpec`, `workerAt_stepSpec`),
secret-independent observation/progress evaluators (`x25519SpecObs`, `x25519NextProg`), and the
shared `KahnMatches` successor constructor (`kahnMatches_mkNext`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.KrakenKit
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.VexPerspective
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_3Bio

@[expose] public section

private theorem coreExec_nil_eq' {ci : CoreImg} {cid : CoreId} {c₀ c₁ : BioCoreState}
    {im₀ im₁ : Imem} (h : CoreExec ci cid [] c₀ im₀ c₁ im₁) : c₀ = c₁ ∧ im₀ = im₁ := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem coreExec_drop_step' {ci : CoreImg} {cid : CoreId}
    {evs : List (W32 × CommEvent)} {p : Nat} {c₀ c cEnd : BioCoreState} {im₀ im imEnd : Imem}
    (hPre : CoreExec ci cid (evs.take p) c₀ im₀ c im)
    (hPost : CoreExec ci cid (evs.drop p) c im cEnd imEnd) (hp : p < evs.length) :
    c.pc = (evs[p]'hp).1 ∧
    ∃ c' im', StepMatchesComm ci cid c im c' im' (evs[p]'hp).2 ∧
      CoreExec ci cid (evs.take (p + 1)) c₀ im₀ c' im' ∧
      CoreExec ci cid (evs.drop (p + 1)) c' im' cEnd imEnd := by
  rw [List.drop_eq_getElem_cons hp] at hPost
  rcases hP : evs[p]'hp with ⟨pc, ev⟩
  rw [hP] at hPost
  cases hPost with
  | cons hStep hRest =>
    refine ⟨rfl, _, _, hStep, ?_, hRest⟩
    rw [List.take_succ_eq_append_getElem hp, hP]
    exact hPre.trans (.single hStep)

theorem core0At_stepSpec {kr : KahnRun3}
    (hLastPc : kr.sk.pcs0[kr.sk.tags0.length - 1]'(by
      rw [kr.sk.hLen0]
      have := kr.sk.hPos0
      omega) = 0x0ef8#32)
    {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 : BitVec 30} {p0 : Nat} {c0 : BioCoreState} {im0 : Imem}
    (hc0 : Core0At kr inp bio0 clk0 clk1 p0 c0 im0) (hle : p0 ≤ kr.sk.tags0.length) :
    (p0 = kr.sk.tags0.length → c0.trapped = true ∧ c0.pc = 0x0ef8#32) ∧
    (∀ (hp : p0 < kr.sk.tags0.length) (clk : BitVec 30),
      c0.pc = kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp) ∧
      let clk0' := if p0 = kr.sk.idxClk0 then clk else clk0
      let clk1' := if p0 = kr.sk.idxClk0 then 0#30
        else if p0 = kr.sk.idxClk1 then clk else clk1
      ∃ (ev : CommEvent) (c0' : BioCoreState) (im0' : Imem),
        EventMatchesSpec kr.sk (kr.stream inp bio0 clk0' clk1') clk0' clk1' 0 p0
          (kr.sk.pcs0[p0]'(kr.sk.hLen0 ▸ hp)) (kr.sk.tags0[p0]'hp) (c0.pc, ev) ∧
        StepMatchesComm c0Img 0 c0 im0 c0' im0' ev ∧
        Core0At kr inp bio0 clk0' clk1' (p0 + 1) c0' im0') := by
  rcases hc0 with ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
    hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0, hLe0, hMid0, hPost0⟩
  have hClkLt0 := kr.sk.hClkLt0
  have hClkLt1 := kr.sk.hClkLt1
  have hTotLen : evsPre.length + evsMid.length + evsPost.length = kr.sk.tags0.length := by
    have h := hTm0.1
    simp only [List.length_append] at h
    omega
  constructor
  · intro heq
    obtain ⟨_, hDrop⟩ := hPost0 (by omega)
    rw [List.drop_eq_nil_iff.mpr (by omega)] at hDrop
    rcases coreExec_nil_eq' hDrop with ⟨rfl, _⟩
    have hPc : c0.pc = 0x0ef8#32 := by
      have hPlen : 0 < evsPost.length := by omega
      obtain ⟨cPrev, imPrev, hPreP, hDropP⟩ := hPostEx.atStep (evsPost.length - 1) (by omega)
      obtain ⟨hpc, cLast, _, hSt, _, hRest⟩ := coreExec_drop_step' hPreP hDropP (by omega)
      rw [List.drop_eq_nil_iff.mpr (by omega)] at hRest
      rcases coreExec_nil_eq' hRest with ⟨rfl, _⟩
      have hPos0 := kr.sk.hPos0
      have hEvEq : (evsPre ++ evsMid ++ evsPost)[kr.sk.tags0.length - 1]'(by
          rw [hTm0.1]
          omega) = evsPost[evsPost.length - 1]'(by omega) := by
        rw [List.getElem_append_right (by grind)]
        simp [List.length_append, show kr.sk.tags0.length - 1 - (evsPre.length + evsMid.length) =
          evsPost.length - 1 by omega]
      have hm := hEvEq ▸ hTm0.2 (kr.sk.tags0.length - 1) (by omega)
        (by
          rw [kr.sk.hLen0]
          omega)
        (by
          rw [hTm0.1]
          omega)
      have hHalt : kr.sk.tags0[kr.sk.tags0.length - 1]'(by omega) = .halt :=
        (kr.sk.hHalt0 _ _).mpr (by omega)
      rw [hHalt] at hm
      rcases hm with ⟨hPcM, hEvM⟩
      cases hev : (evsPost[evsPost.length - 1]'(by omega)).2 <;> rw [hev] at hEvM hSt
      · exact hEvM.elim
      · exact hEvM.elim
      · exact hEvM.elim
      · exact hEvM.elim
      · exact hEvM.elim
      · exact hEvM.elim
      · exact hEvM.elim
      · have hStep := hSt.2.2.2.2.2.2.2 { ({} : BioSharedState) with
            imems := (Vec4.replicate {}).set 0 imPrev } 0#30 (Vec4.get_set_same _ 0 imPrev)
        have hPcStep : cLast.pc = cPrev.pc := by
          unfold stepCore at hStep
          simp only [hSt.2.2.1, Bool.false_eq_true, ↓reduceIte, hSt.2.2.2.1] at hStep
          split at hStep
          · cases hStep
            rfl
          · split at hStep
            · cases hStep
            · split at hStep
              · cases hStep
                rfl
              · split at hStep
                · split at hStep
                  · have h2 := congrArg (fun x => x.2.2) hStep
                    cases h2
                  · split at hStep <;> (have h2 := congrArg (fun x => x.2.2) hStep; cases h2)
                · have h2 := congrArg (fun x => x.2.2) hStep
                  cases h2
        rw [hPcStep, hpc, hPcM, hLastPc]
    exact ⟨hEndTr, hPc⟩
  · intro hp clk
    by_cases hlt0 : p0 < kr.sk.idxClk0
    · obtain ⟨hPre, hDrop, hMidAll⟩ := hLe0 (by omega)
      obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ := coreExec_drop_step' hPre hDrop (by omega)
      have hEvEq : (evsPre ++ evsMid ++ evsPost)[p0]'(hTm0.1 ▸ hp) = evsPre[p0]'(by omega) := by
        rw [List.getElem_append_left (by grind), List.getElem_append_left (by omega)]
      have hm := hEvEq ▸ hTm0.2 p0 hp (kr.sk.hLen0 ▸ hp) (hTm0.1 ▸ hp)
      simp only [show p0 ≠ kr.sk.idxClk0 by omega, show p0 ≠ kr.sk.idxClk1 by omega, ↓reduceIte]
      exact ⟨hpc.trans hm.1, _, c0', im0', by rwa [hpc], hSt,
        ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
          hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
          fun _ => ⟨hPre', hDrop', hMidAll⟩, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩⟩
    · by_cases heq0 : p0 = kr.sk.idxClk0
      · subst heq0
        obtain ⟨_, hDropPre, hMidAll⟩ := hLe0 (Nat.le_refl _)
        rw [List.drop_eq_nil_iff.mpr (by omega)] at hDropPre
        rcases coreExec_nil_eq' hDropPre with ⟨rfl, rfl⟩
        obtain ⟨evsMid', cB', imB', hMidLen', hMidEx', hPostAll'⟩ := hMidAll clk
        obtain ⟨evsPost', cEnd', imEnd', hPostEx', hEndLd', hEndTr', hTm0'⟩ := hPostAll' 0#30
        obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ :=
          coreExec_drop_step' (.nil c0 im0) hMidEx' (p := 0) (by omega)
        have hEvEq : (evsPre ++ evsMid' ++ evsPost')[kr.sk.idxClk0]'(hTm0'.1 ▸ hp) =
            evsMid'[0]'(by omega) := by
          rw [List.getElem_append_left (by grind), List.getElem_append_right (by omega)]
          simp [hPreLen]
        have hm := hEvEq ▸ hTm0'.2 kr.sk.idxClk0 hp (kr.sk.hLen0 ▸ hp) (hTm0'.1 ▸ hp)
        simp only [↓reduceIte]
        refine ⟨hpc.trans hm.1, _, c0', im0', by rwa [hpc], hSt,
          ⟨evsPre, c0, im0, evsMid', cB', imB', evsPost', cEnd', imEnd',
            hPreLen, hPreEx, hMidLen', hMidEx', hPostEx', hEndLd', hEndTr', hTm0',
            fun h => absurd h (by omega), fun _ _ => ?_, fun h => absurd h (by omega)⟩⟩
        rw [show kr.sk.idxClk0 + 1 - kr.sk.idxClk0 = 1 by omega]
        exact ⟨hPre', hDrop', hPostAll'⟩
      · by_cases hlt1 : p0 < kr.sk.idxClk1
        · obtain ⟨hPre, hDrop, hPostAll⟩ := hMid0 (by omega) (by omega)
          obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ := coreExec_drop_step' hPre hDrop (by omega)
          have hEvEq : (evsPre ++ evsMid ++ evsPost)[p0]'(hTm0.1 ▸ hp) =
              evsMid[p0 - kr.sk.idxClk0]'(by omega) := by
            rw [List.getElem_append_left (by grind), List.getElem_append_right (by omega)]
            simp [hPreLen]
          have hm := hEvEq ▸ hTm0.2 p0 hp (kr.sk.hLen0 ▸ hp) (hTm0.1 ▸ hp)
          simp only [show p0 ≠ kr.sk.idxClk0 by omega, show p0 ≠ kr.sk.idxClk1 by omega, ↓reduceIte]
          refine ⟨hpc.trans hm.1, _, c0', im0', by rwa [hpc], hSt,
            ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
              hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
              fun h => absurd h (by omega), fun _ _ => ?_, fun h => absurd h (by omega)⟩⟩
          rw [show p0 + 1 - kr.sk.idxClk0 = p0 - kr.sk.idxClk0 + 1 by omega]
          exact ⟨hPre', hDrop', hPostAll⟩
        · by_cases heq1 : p0 = kr.sk.idxClk1
          · subst heq1
            obtain ⟨_, hDropMid, hPostAll⟩ := hMid0 (by omega) (Nat.le_refl _)
            rw [List.drop_eq_nil_iff.mpr (by omega)] at hDropMid
            rcases coreExec_nil_eq' hDropMid with ⟨rfl, rfl⟩
            obtain ⟨evsPost', cEnd', imEnd', hPostEx', hEndLd', hEndTr', hTm0'⟩ := hPostAll clk
            have hPostLen' :
                evsPre.length + evsMid.length + evsPost'.length = kr.sk.tags0.length := by
              have h := hTm0'.1
              simp only [List.length_append] at h
              omega
            obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ :=
              coreExec_drop_step' (.nil c0 im0) hPostEx' (p := 0) (by omega)
            have hEvEq : (evsPre ++ evsMid ++ evsPost')[kr.sk.idxClk1]'(hTm0'.1 ▸ hp) =
                evsPost'[0]'(by omega) := by
              rw [List.getElem_append_right (by grind)]
              simp [List.length_append, hPreLen, hMidLen,
                show kr.sk.idxClk0 + (kr.sk.idxClk1 - kr.sk.idxClk0) = kr.sk.idxClk1 by omega]
            have hm := hEvEq ▸ hTm0'.2 kr.sk.idxClk1 hp (kr.sk.hLen0 ▸ hp) (hTm0'.1 ▸ hp)
            simp only [show kr.sk.idxClk1 ≠ kr.sk.idxClk0 by omega, ↓reduceIte]
            refine ⟨hpc.trans hm.1, _, c0', im0', by rwa [hpc], hSt,
              ⟨evsPre, cA, imA, evsMid, c0, im0, evsPost', cEnd', imEnd',
                hPreLen, hPreEx, hMidLen, hMidEx, hPostEx', hEndLd', hEndTr', hTm0',
                fun h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ => ?_⟩⟩
            rw [show kr.sk.idxClk1 + 1 - kr.sk.idxClk1 = 1 by omega]
            exact ⟨hPre', hDrop'⟩
          · obtain ⟨hPre, hDrop⟩ := hPost0 (by omega)
            obtain ⟨hpc, c0', im0', hSt, hPre', hDrop'⟩ := coreExec_drop_step' hPre hDrop (by omega)
            have hEvEq : (evsPre ++ evsMid ++ evsPost)[p0]'(hTm0.1 ▸ hp) =
                evsPost[p0 - kr.sk.idxClk1]'(by omega) := by
              rw [List.getElem_append_right (by grind)]
              simp [List.length_append, hPreLen, hMidLen,
                show kr.sk.idxClk0 + (kr.sk.idxClk1 - kr.sk.idxClk0) = kr.sk.idxClk1 by omega]
            have hm := hEvEq ▸ hTm0.2 p0 hp (kr.sk.hLen0 ▸ hp) (hTm0.1 ▸ hp)
            simp only [show p0 ≠ kr.sk.idxClk0 by omega,
              show p0 ≠ kr.sk.idxClk1 by omega, ↓reduceIte]
            refine ⟨hpc.trans hm.1, _, c0', im0', by rwa [hpc], hSt,
              ⟨evsPre, cA, imA, evsMid, cB, imB, evsPost, cEnd, imEnd,
                hPreLen, hPreEx, hMidLen, hMidEx, hPostEx, hEndLd, hEndTr, hTm0,
                fun h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ => ?_⟩⟩
            rw [show p0 + 1 - kr.sk.idxClk1 = p0 - kr.sk.idxClk1 + 1 by omega]
            exact ⟨hPre', hDrop'⟩

theorem workerAt_stepSpec {kr : KahnRun3} {ci : CoreImg} {cid : CoreId} {cid3 : Fin 3}
    {pcs : List W32} {tags : List CommTag} {preLen : Nat} {parkPc : W32}
    (hLen : pcs.length = tags.length) {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 : BitVec 30} {pw : Nat} {cw : BioCoreState} {imw : Imem}
    (hc : WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 pw cw imw) :
    (pw = tags.length → CorePark cid cw imw ∧ cw.pc = parkPc) ∧
    (∀ (hp : pw < tags.length) (clk1 : BitVec 30),
      cw.pc = pcs[pw]'(hLen ▸ hp) ∧
      ∃ (ev : CommEvent) (cw' : BioCoreState) (imw' : Imem),
        EventMatchesSpec kr.sk (kr.stream inp bio0 clk0 clk1) clk0 clk1 cid3 pw
          (pcs[pw]'(hLen ▸ hp)) (tags[pw]'hp) (cw.pc, ev) ∧
        StepMatchesComm ci cid cw imw cw' imw' ev ∧
        WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 (pw + 1) cw' imw') := by
  rcases hc with ⟨evsPre, cA, imA, evsPost, cEnd, imEnd,
    hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm, hLe, hGt⟩
  have hTotLen : evsPre.length + evsPost.length = tags.length := by
    have h := (hTm 0#30).1
    simp only [List.length_append] at h
    omega
  constructor
  · intro heq
    by_cases hle : pw ≤ preLen
    · obtain ⟨_, hD, _⟩ := hLe hle
      rw [List.drop_eq_nil_iff.mpr (by omega)] at hD
      rcases coreExec_nil_eq' hD with ⟨rfl, rfl⟩
      have hNil2 : evsPost = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hNil2] at hPostE
      rcases coreExec_nil_eq' hPostE with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
    · obtain ⟨_, hD⟩ := hGt (by omega)
      rw [List.drop_eq_nil_iff.mpr (by omega)] at hD
      rcases coreExec_nil_eq' hD with ⟨rfl, rfl⟩
      exact ⟨hPk, hPc⟩
  · intro hp clk1
    by_cases hlt : pw < preLen
    · obtain ⟨hP, hD, hAll⟩ := hLe (by omega)
      obtain ⟨hpc, cw', imw', hSt, hP', hD'⟩ := coreExec_drop_step' hP hD (by omega)
      have hEvEq : (evsPre ++ evsPost)[pw]'(by grind) =
          evsPre[pw]'(by omega) := List.getElem_append_left (by omega)
      have hm := hEvEq ▸ (hTm clk1).2 pw hp (hLen ▸ hp) ((hTm clk1).1 ▸ hp)
      exact ⟨hpc.trans hm.1, _, cw', imw', by rwa [hpc], hSt,
        ⟨evsPre, cA, imA, evsPost, cEnd, imEnd, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm,
          fun _ => ⟨hP', hD', hAll⟩, fun h => absurd h (by omega)⟩⟩
    · by_cases heq : pw = preLen
      · subst heq
        obtain ⟨_, hD, _⟩ := hLe (Nat.le_refl _)
        rw [List.drop_eq_nil_iff.mpr (by omega)] at hD
        rcases coreExec_nil_eq' hD with ⟨rfl, rfl⟩
        obtain ⟨hpc, cw', imw', hSt, hP', hD'⟩ :=
          coreExec_drop_step' (.nil cw imw) hPostE (p := 0) (by omega)
        have hEvEq : (evsPre ++ evsPost)[pw]'(by grind) =
            evsPost[0]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          simp [hPreL]
        have hm := hEvEq ▸ (hTm clk1).2 pw hp (hLen ▸ hp) ((hTm clk1).1 ▸ hp)
        refine ⟨hpc.trans hm.1, _, cw', imw', by rwa [hpc], hSt,
          ⟨evsPre, cw, imw, evsPost, cEnd, imEnd, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show pw + 1 - pw = 1 by omega]
        exact ⟨hP', hD'⟩
      · obtain ⟨hP, hD⟩ := hGt (by omega)
        obtain ⟨hpc, cw', imw', hSt, hP', hD'⟩ := coreExec_drop_step' hP hD (by omega)
        have hEvEq : (evsPre ++ evsPost)[pw]'(by grind) =
            evsPost[pw - preLen]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          simp [hPreL]
        have hm := hEvEq ▸ (hTm clk1).2 pw hp (hLen ▸ hp) ((hTm clk1).1 ▸ hp)
        refine ⟨hpc.trans hm.1, _, cw', imw', by rwa [hpc], hSt,
          ⟨evsPre, cA, imA, evsPost, cEnd, imEnd, hPreL, hPreE, hPostE, hLd, hPk, hPc, hTm,
            fun h => absurd h (by omega), fun _ => ?_⟩⟩
        rw [show pw + 1 - preLen = pw - preLen + 1 by omega]
        exact ⟨hP', hD'⟩

theorem workerAt_reclock' {kr : KahnRun3} {ci : CoreImg} {cid : CoreId} {cid3 : Fin 3}
    {pcs : List W32} {tags : List CommTag} {preLen : Nat} {parkPc : W32}
    {inp : List W32 × List W32} {bio0 : BioSystem} {clk0 clk0' : BitVec 30}
    {pw : Nat} {cw : BioCoreState} {imw : Imem}
    (hc : WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0 pw cw imw)
    (hle : pw ≤ preLen) :
    WorkerAt kr ci cid cid3 pcs tags preLen parkPc inp bio0 clk0' pw cw imw := by
  rcases hc with ⟨evsPre, cA, imA, _, _, _, hPreL, hPreE, _, _, _, _, _, hLe, _⟩
  obtain ⟨hP, hD, hAll⟩ := hLe hle
  obtain ⟨evsPost', cEnd', imEnd', hPostE', hLd', hPk', hPc', hTm'⟩ := hAll clk0'
  exact ⟨evsPre, cA, imA, evsPost', cEnd', imEnd', hPreL, hPreE, hPostE', hLd', hPk', hPc',
    hTm', fun _ => ⟨hP, hD, hAll⟩, fun h => absurd h (by omega)⟩

theorem aggregatedEvents_empty_fe (s : BioSharedState) (hfe : s.fifoEvents = {}) :
    s.aggregatedEvents = s.eventBits.zeroExtend 32 := by
  unfold BioSharedState.aggregatedEvents
  rw [hfe, show evalFifoEventBits s.fifos {} = 0#8 by simp [evalFifoEventBits]]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_zero]
  by_cases h24 : i < 24
  · simp [h24]
  · simp [h24, BitVec.getLsbD_of_ge s.eventBits i (by omega)]

theorem c0Pcs_elem_ok {p : Nat} (hp : p < x25519KahnRun3.sk.pcs0.length) :
    checkPcMemAndEv c0Img true true 0x0b70 (x25519KahnRun3.sk.pcs0[p]'hp) = true := by
  have hmem : x25519KahnRun3.sk.pcs0[p]'hp ∈ c0Pcs :=
    (congrArg (fun xs => x25519KahnRun3.sk.pcs0[p]'hp ∈ xs)
      (congrArg StaticKahn3.pcs0 x25519KahnRun3_sk_eq)).mp (List.getElem_mem hp)
  unfold c0Pcs at hmem
  rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
  rw [← hEq]
  exact c0RefAll_pcs_ok e he

theorem c1Pcs_elem_ok {p : Nat} (hp : p < x25519KahnRun3.sk.pcs1.length) :
    checkPcMemAndEv c1Img false false 0 (x25519KahnRun3.sk.pcs1[p]'hp) = true := by
  have hmem : x25519KahnRun3.sk.pcs1[p]'hp ∈ c1Pcs :=
    (congrArg (fun xs => x25519KahnRun3.sk.pcs1[p]'hp ∈ xs)
      (congrArg StaticKahn3.pcs1 x25519KahnRun3_sk_eq)).mp (List.getElem_mem hp)
  unfold c1Pcs at hmem
  rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
  rw [← hEq]
  exact c1RefAll_pcs_ok e he

theorem c2Pcs_elem_ok {p : Nat} (hp : p < x25519KahnRun3.sk.pcs2.length) :
    checkPcMemAndEv c2Img true false 0x0c12 (x25519KahnRun3.sk.pcs2[p]'hp) = true := by
  have hmem : x25519KahnRun3.sk.pcs2[p]'hp ∈ c2Pcs :=
    (congrArg (fun xs => x25519KahnRun3.sk.pcs2[p]'hp ∈ xs)
      (congrArg StaticKahn3.pcs2 x25519KahnRun3_sk_eq)).mp (List.getElem_mem hp)
  unfold c2Pcs at hmem
  rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
  rw [← hEq]
  exact c2RefAll_pcs_ok e he

/-- Exact secret-independent `(pc, bdmaBusAddr?, status)` observation for X25519 Cores `0..2`. -/
noncomputable def x25519SpecObs (cid : CoreId) (p0 p1 p2 : Nat) : BioObsEvent :=
  let sk := x25519KahnRun3.sk
  let tagStatus (t : CommTag) : StepStatus :=
    letI := Classical.propDecidable
    match t with
    | .push f => if kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (.push f) then .stepped
        else .blocked (.fifoFull f)
    | .pop f => if kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (.pop f) then .stepped
        else .blocked (.fifoEmpty f)
    | .waitEv b => if kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (.waitEv b) then .stepped
        else .blocked .event
    | .halt => .trapped
    | _ => .stepped
  match cid.val with
  | 0 =>
    if hp : p0 < sk.tags0.length then
      { pc := sk.pcs0[p0]'(sk.hLen0 ▸ hp), memAddr? := none,
        status := tagStatus (sk.tags0[p0]'hp) }
    else { pc := 0x0ef8#32, memAddr? := none, status := .blocked .trapped }
  | 1 =>
    if hp : p1 < sk.tags1.length then
      { pc := sk.pcs1[p1]'(sk.hLen1 ▸ hp), memAddr? := none,
        status := tagStatus (sk.tags1[p1]'hp) }
    else { pc := 0x0f58#32, memAddr? := none, status := .stepped }
  | _ =>
    if hp : p2 < sk.tags2.length then
      { pc := sk.pcs2[p2]'(sk.hLen2 ▸ hp), memAddr? := none,
        status := tagStatus (sk.tags2[p2]'hp) }
    else { pc := 0x0e24#32, memAddr? := none, status := .stepped }

/-- Exact secret-independent next progress triple `(q0, q1, q2)` on `.coreStep cid clk`. -/
noncomputable def x25519NextProg (cid : CoreId) (p0 p1 p2 : Nat) : Nat × Nat × Nat :=
  let sk := x25519KahnRun3.sk
  letI := Classical.propDecidable
  match cid.val with
  | 0 =>
    if hp : p0 < sk.tags0.length then
      if kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags0[p0]'hp) then
        (p0 + 1, p1, p2)
      else (p0, p1, p2)
    else (p0, p1, p2)
  | 1 =>
    if hp : p1 < sk.tags1.length then
      if kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags1[p1]'hp) then
        (p0, p1 + 1, p2)
      else (p0, p1, p2)
    else (p0, p1, p2)
  | _ =>
    if hp : p2 < sk.tags2.length then
      if kahnTagEnabled sk.tags0 sk.tags1 sk.tags2 p0 p1 p2 (sk.tags2[p2]'hp) then
        (p0, p1, p2 + 1)
      else (p0, p1, p2)
    else (p0, p1, p2)

theorem kahnMatches_mkNext {inp : List W32 × List W32} {bio0 : BioSystem}
    {clk0 clk1 clk : BitVec 30} {p0 p1 p2 : Nat} {s : BioSystem}
    {cid : CoreId} {cid3 : Fin 3} {ci : CoreImg} {p : Nat} {tags : List CommTag}
    {c' : BioCoreState} {im' : Imem} {shNext : BioSharedState}
    (hm : KahnMatches x25519KahnRun3 inp bio0 clk0 clk1 p0 p1 p2 (isolate012 s))
    (hImLd : TargetImemsLoaded .x25519_3bio s.shared.imems)
    (hCidVal : cid.val = cid3.val)
    (hCi : (cid3 = 0 → ci = c0Img) ∧ (cid3 = 1 → ci = c1Img) ∧ (cid3 = 2 → ci = c2Img))
    (hpEq : p = match cid3.val with | 0 => p0 | 1 => p1 | _ => p2)
    (hTags : tags = match cid3.val with
      | 0 => x25519KahnRun3.sk.tags0
      | 1 => x25519KahnRun3.sk.tags1
      | _ => x25519KahnRun3.sk.tags2)
    (hp : p < tags.length)
    (hEnTag : kahnTagEnabled x25519KahnRun3.sk.tags0 x25519KahnRun3.sk.tags1
      x25519KahnRun3.sk.tags2 p0 p1 p2 (tags[p]'hp))
    (hIm'Ld : ci.Loaded im')
    (hNextAt :
      let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
      let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
        else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
      (cid3 = 0 → Core0At x25519KahnRun3 inp bio0 clk0' clk1' (p0 + 1) c' im') ∧
      (cid3 = 1 → Core1At x25519KahnRun3 inp bio0 clk0' (p1 + 1) c' im') ∧
      (cid3 = 2 → Core2At x25519KahnRun3 inp bio0 clk0' (p2 + 1) c' im'))
    (hImN : shNext.imems = s.shared.imems.set cid im')
    (hFifN :
      let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
      let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
        else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
      let q0 := if cid3 = 0 then p0 + 1 else p0
      let q1 := if cid3 = 1 then p1 + 1 else p1
      let q2 := if cid3 = 2 then p2 + 1 else p2
      ∀ f : FifoId, (shNext.fifos.get f).entries =
        streamSlice (x25519KahnRun3.stream inp bio0 clk0' clk1' f)
          (x25519KahnRun3.sk.totPop f q0 q1 q2) (x25519KahnRun3.sk.totPush f q0 q1 q2))
    (hEvN : shNext.eventBits = x25519KahnRun3.sk.evBits
      (if cid3 = 0 then p0 + 1 else p0) (if cid3 = 1 then p1 + 1 else p1)
      (if cid3 = 2 then p2 + 1 else p2))
    (hFeN : shNext.fifoEvents = {}) :
    let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
    let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
      else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
    KahnMatches x25519KahnRun3 inp bio0 clk0' clk1'
      (if cid3 = 0 then p0 + 1 else p0) (if cid3 = 1 then p1 + 1 else p1)
      (if cid3 = 2 then p2 + 1 else p2)
      (isolate012 { s with cores := s.cores.set cid c', shared := shNext }) := by
  have hS := hm.2.2.2.1
  have hCid3 : cid3 = 0 ∨ cid3 = 1 ∨ cid3 = 2 := by
    rcases cid3 with ⟨_ | _ | _ | _, hn⟩ <;> first | omega | simp
  let clk0' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then clk else clk0
  let clk1' := if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0 then 0#30
    else if cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk1 then clk else clk1
  let q0 := if cid3 = 0 then p0 + 1 else p0
  let q1 := if cid3 = 1 then p1 + 1 else p1
  let q2 := if cid3 = 2 then p2 + 1 else p2
  have hS' : x25519KahnRun3.sk.SInv q0 q1 q2 := by
    rcases hCid3 with rfl | rfl | rfl
    · simp only [Fin.val_zero] at hpEq hTags
      subst hpEq
      subst hTags
      exact x25519KahnRun3.sk.hStep0 p p1 p2 hS hp hEnTag
    · simp only [Fin.val_one] at hpEq hTags
      subst hpEq
      subst hTags
      exact x25519KahnRun3.sk.hStep1 p0 p p2 hS hp hEnTag
    · simp only [Fin.val_two] at hpEq hTags
      subst hpEq
      subst hTags
      exact x25519KahnRun3.sk.hStep2 p0 p1 p hS hp hEnTag
  have hImNextLd : TargetImemsLoaded .x25519_3bio
      (isolate012 { s with cores := s.cores.set cid c', shared := shNext }).shared.imems := by
    rw [targetImemsLoaded_x25519_3bio_iff]
    have ⟨l0, l1, l2⟩ := (targetImemsLoaded_x25519_3bio_iff _).mp hImLd
    rcases hCid3 with rfl | rfl | rfl
    · have h0 : cid = 0 := Fin.ext hCidVal
      subst h0
      have hci : ci = c0Img := hCi.1 rfl
      subst hci
      exact ⟨by simp [isolate012, hImN, Vec4.get_set_of_ne, Vec4.get_set_same, hIm'Ld],
        by simp [isolate012, hImN, Vec4.get_set_of_ne, l1],
        by simp [isolate012, hImN, Vec4.get_set_of_ne, l2]⟩
    · have h1 : cid = 1 := Fin.ext hCidVal
      subst h1
      have hci : ci = c1Img := hCi.2.1 rfl
      subst hci
      exact ⟨by simp [isolate012, hImN, Vec4.get_set_of_ne, l0],
        by simp [isolate012, hImN, Vec4.get_set_of_ne, Vec4.get_set_same, hIm'Ld],
        by simp [isolate012, hImN, Vec4.get_set_of_ne, l2]⟩
    · have h2 : cid = 2 := Fin.ext hCidVal
      subst h2
      have hci : ci = c2Img := hCi.2.2 rfl
      subst hci
      exact ⟨by simp [isolate012, hImN, Vec4.get_set_of_ne, l0],
        by simp [isolate012, hImN, Vec4.get_set_of_ne, l1],
        by simp [isolate012, hImN, Vec4.get_set_of_ne, Vec4.get_set_same, hIm'Ld]⟩
  have hClk0Reclock : ∀ (h0 : cid3 = 0 ∧ p = x25519KahnRun3.sk.idxClk0),
      p1 ≤ x25519KahnRun3.c1PreClk0Len ∧ p2 ≤ x25519KahnRun3.c2PreClk0Len := fun h0 => by
    rcases h0 with ⟨rfl, hp0⟩
    simp only [Fin.val_zero] at hpEq
    have hp0Eq : p0 = x25519KahnRun3.sk.idxClk0 := hpEq.symm.trans hp0
    subst hp0Eq
    exact (x25519KahnRun3.hAtClk0 p1 p2 hS).2
  refine ⟨hm.1, hm.2.1, hm.2.2.1, hS', ?_, ?_, ?_, hm.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.1, hImNextLd, hFifN, hEvN, hFeN,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · rcases hCid3 with rfl | rfl | rfl
    · have h0 : cid = 0 := Fin.ext hCidVal
      subst h0
      simpa [q0, isolate012, hImN, Vec4.get_set_of_ne, Vec4.get_set_same] using hNextAt.1 rfl
    · have h1 : cid = 1 := Fin.ext hCidVal
      subst h1
      simpa [q0, clk0', clk1', isolate012, hImN, Vec4.get_set_of_ne] using hm.2.2.2.2.1
    · have h2 : cid = 2 := Fin.ext hCidVal
      subst h2
      simpa [q0, clk0', clk1', isolate012, hImN, Vec4.get_set_of_ne] using hm.2.2.2.2.1
  · rcases hCid3 with rfl | rfl | rfl
    · have h0 : cid = 0 := Fin.ext hCidVal
      subst h0
      have hOrig := hm.2.2.2.2.2.1
      have hSame : Core1At x25519KahnRun3 inp bio0 clk0' p1
          ((isolate012 s).cores.get 1) ((isolate012 s).shared.imems.get 1) := by
        by_cases hc : p = x25519KahnRun3.sk.idxClk0
        · exact workerAt_reclock' hOrig (hClk0Reclock ⟨rfl, hc⟩).1
        · simpa [clk0', hc] using hOrig
      simpa [q1, clk0', isolate012, hImN, Vec4.get_set_of_ne] using hSame
    · have h1 : cid = 1 := Fin.ext hCidVal
      subst h1
      simpa [q1, clk0', isolate012, hImN, Vec4.get_set_of_ne, Vec4.get_set_same] using
        hNextAt.2.1 rfl
    · have h2 : cid = 2 := Fin.ext hCidVal
      subst h2
      simpa [q1, clk0', isolate012, hImN, Vec4.get_set_of_ne] using hm.2.2.2.2.2.1
  · rcases hCid3 with rfl | rfl | rfl
    · have h0 : cid = 0 := Fin.ext hCidVal
      subst h0
      have hOrig := hm.2.2.2.2.2.2.1
      have hSame : Core2At x25519KahnRun3 inp bio0 clk0' p2
          ((isolate012 s).cores.get 2) ((isolate012 s).shared.imems.get 2) := by
        by_cases hc : p = x25519KahnRun3.sk.idxClk0
        · exact workerAt_reclock' hOrig (hClk0Reclock ⟨rfl, hc⟩).2
        · simpa [clk0', hc] using hOrig
      simpa [q2, clk0', isolate012, hImN, Vec4.get_set_of_ne] using hSame
    · have h1 : cid = 1 := Fin.ext hCidVal
      subst h1
      simpa [q2, clk0', isolate012, hImN, Vec4.get_set_of_ne] using hm.2.2.2.2.2.2.1
    · have h2 : cid = 2 := Fin.ext hCidVal
      subst h2
      simpa [q2, clk0', isolate012, hImN, Vec4.get_set_of_ne, Vec4.get_set_same] using
        hNextAt.2.2 rfl

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.BaoWeb3Plus1
