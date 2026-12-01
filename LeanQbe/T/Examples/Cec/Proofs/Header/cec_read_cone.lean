module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_read_cone
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_hint_u32
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Header

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Proofs.Common

private def cecHintU32AtSpec : Spec [i64] [Ty.bool, i32] :=
  fun (cxPtr, ()) m Q _ =>
    ∃ s bs R,
      s.hints_ptr.toNat ≤ s.hints_pos.toNat ∧
      s.hints_end.toNat = s.hints_ptr.toNat + bs.length ∧
      (Eq ((toCecCtx s).At cxPtr) ⋆ Spec.bytesMem s.hints_ptr bs ⋆ R) m ∧
      (if s.hints_pos.toNat ≤ s.hints_end.toNat ∧ 4 ≤ s.hints_end.toNat - s.hints_pos.toNat then
        let v := (Spec.rd32At bs (s.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec
        let s' := { s with hints_pos := s.hints_pos + 4#64 }
        ∀ m', (Eq ((toCecCtx s').At cxPtr) ⋆ Spec.bytesMem s.hints_ptr bs ⋆ R) m' →
          Q (true, v, ()) m'
      else Q (false, 0#32, ()) m)

private theorem hints_pos_add4_bounds {s sL : Spec.CecCtxState} {bs : List UInt8}
    (hS : { s with hints_pos := sL.hints_pos } = sL)
    (hRdL : StreamReadable s.hints_ptr sL.hints_pos s.hints_end bs)
    (hLe : sL.hints_pos.toNat ≤ sL.hints_end.toNat)
    (h4 : 4 ≤ sL.hints_end.toNat - sL.hints_pos.toNat) :
    (sL.hints_pos + 4#64).toNat = sL.hints_pos.toNat + 4 ∧
      s.hints_ptr.toNat ≤ (sL.hints_pos + 4#64).toNat ∧
      (sL.hints_pos + 4#64).toNat ≤ s.hints_end.toNat := by
  have hEndEq : sL.hints_end = s.hints_end := by rw [← hS]
  rw [hEndEq] at hLe h4
  have hlt1 : sL.hints_pos.toNat < 2 ^ 64 := sL.hints_pos.isLt
  have hlt2 : s.hints_end.toNat < 2 ^ 64 := s.hints_end.isLt
  have hAdd : (sL.hints_pos + 4#64).toNat = sL.hints_pos.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h1 := hRdL.1
  exact ⟨hAdd, by omega, by omega⟩

private theorem readConeOk_step {bs : List UInt8} {off newLen i : Nat} {nPi : BitVec 32}
    {coneL : List (BitVec 32)} {prev v : BitVec 32}
    (hRead : readConeOk bs off nPi.toNat newLen i coneL)
    (hConeBound : i < coneL.length)
    (hBoundEnd : off + 4 * (i + 1) ≤ bs.length)
    (hINew : i + 1 ≤ newLen)
    (hPrev : if i = 0 then prev = nPi else
      coneL[i - 1]? = some prev ∧ nPi.toNat < prev.toNat)
    (hvGt : prev.toNat < v.toNat)
    (hvLt : v.toNat < newLen)
    (hvEq : v = (Spec.rd32At bs (off + 4 * i)).toBitVec) :
    readConeOk bs off nPi.toNat newLen (i + 1) (coneL.set i v) := by
  have hnPiV : nPi.toNat < v.toNat := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hPrev
      subst hPrev
      exact hvGt
    · simp only [hi, ↓reduceIte] at hPrev
      omega
  refine ⟨hINew, hBoundEnd, ⟨hINew, by simp; omega, ?_, ?_⟩, ?_⟩
  · intro j hj
    by_cases hjEq : j = i
    · subst hjEq
      refine ⟨v, ?_, hnPiV, hvLt⟩
      rw [List.getElem?_set_self hConeBound]
    · rw [List.getElem?_set_ne (Ne.symm hjEq)]
      exact hRead.2.2.1.2.2.1 j (by omega)
  · intro j hj
    by_cases hjEq : j + 1 = i
    · have hjIdx : j = i - 1 := by omega
      have hiNe : i ≠ 0 := by omega
      simp only [hiNe, ↓reduceIte] at hPrev
      subst hjIdx
      refine ⟨prev, v, ?_, ?_, hvGt⟩
      · rw [List.getElem?_set_ne (by omega)]
        exact hPrev.1
      · have hjPlus : i - 1 + 1 = i := by omega
        rw [hjPlus, List.getElem?_set_self hConeBound]
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (Ne.symm hjEq)]
      exact hRead.2.2.1.2.2.2 j (by omega)
  · intro j hj
    by_cases hjEq : j = i
    · subst hjEq
      rw [List.getElem?_set_self hConeBound, hvEq]
    · rw [List.getElem?_set_ne (Ne.symm hjEq)]
      exact hRead.2.2.2 j (by omega)

public theorem cec_read_cone_wp (Γ : Env) (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
    ∀ xs m Q X, cecReadConeSpec xs m Q X → Func.wp Γ cec_read_cone_body xs m Q X := by
  rintro ⟨cx, nCone, ⟨⟩⟩ m Q X ⟨s, bs, cone, R, hRd, hLen, hMem, hQ⟩
  have hHintAt : Γ.Has "cec_hint_u32" cecHintU32AtSpec := by
    rintro ⟨cx', ⟨⟩⟩ m' Q' X' ⟨s', bs', R', h1, h2, hM', hQ'⟩
    refine hHint (cx', ()) m' Q' X' ⟨s', bs', R', h1, h2, ?_, ?_⟩
    · rw [cecCtxMem_eq_At]
      exact hM'
    · by_cases hc : s'.hints_pos.toNat ≤ s'.hints_end.toNat ∧
          4 ≤ s'.hints_end.toNat - s'.hints_pos.toNat
      · simp only [hc] at hQ' ⊢
        intro m'' hm''
        apply hQ'
        rw [← cecCtxMem_eq_At]
        exact hm''
      · simp only [hc] at hQ' ⊢
        exact hQ'
  rw [cecCtxMem_eq_At] at hMem
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hQ false s cone m
        · rw [cecCtxMem_eq_At]; exact hMem
        · rfl
        · simp
        · intro _; exact ⟨rfl, hRd.1, hRd.2.1⟩
    · fsteps_nogrp
      floop (prev : BitVec 32) (i : BitVec 32) (_ok : Bool) (_v : BitVec 32)
        ghost (sL : Spec.CecCtxState) (coneL : List (BitVec 32))
        inv
          (hI : i.toNat ≤ nCone.toNat)
          (hConeLen : coneL.length = cone.length)
          (hS : { s with hints_pos := sL.hints_pos } = sL)
          (hRdL : StreamReadable s.hints_ptr sL.hints_pos s.hints_end bs)
          (hPosNat : sL.hints_pos.toNat = s.hints_pos.toNat + 4 * i.toNat)
          (hRead : readConeOk bs (s.hints_pos.toNat - s.hints_ptr.toNat) s.n_pi.toNat
            s.new_len.toNat i.toNat coneL)
          (hPrev : if i = 0#32 then prev = s.n_pi else
            coneL[i.toNat - 1]? = some prev ∧ s.n_pi.toNat < prev.toNat)
        mem (Eq ((toCecCtx sL).At cx) ⋆ array (t := i32) s.cone_buf coneL ⋆
          Spec.bytesMem s.hints_ptr bs ⋆ R)
        decreasing (nCone.toNat - i.toNat)
      · fsteps
        ftactic =>
          have h1 : s.hints_ptr.toNat ≤ s.hints_pos.toNat := hRd.1
          have h2 : s.hints_pos.toNat ≤ s.hints_end.toNat := hRd.2.1
          have h3 : s.hints_end.toNat = s.hints_ptr.toNat + bs.length := hRd.2.2
          refine ⟨(s, cone), by simp, rfl, rfl, hRd, ?_, ?_, ?_, hMem⟩
          · simp
          · refine ⟨by simp, by simp; omega, ⟨by simp, by simp, ?_, ?_⟩, ?_⟩
            · intro j hj; simp at hj
            · intro j hj; simp at hj
            · intro j hj; simp at hj
          · simp
      · fsteps
        · fcall hHintAt
          · ftactic => split
            · ftactic =>
                intro m' hm'
                have hPtr : sL.hints_ptr = s.hints_ptr := by rw [← hS]
                rw [hPtr] at hm'
              fsteps
              · ftactic =>
                  have ⟨_, hB1, hB2⟩ := hints_pos_add4_bounds hS hRdL ‹_› ‹_›
                  apply hQ false { sL with hints_pos := sL.hints_pos + 4#64 } coneL m'
                  · rw [cecCtxMem_eq_At]
                    framecalc
                  · exact hConeLen
                  · simp
                  · intro _
                    have hEqS : { s with hints_pos := sL.hints_pos + 4#64 } =
                        { sL with hints_pos := sL.hints_pos + 4#64 } := by rw [← hS]
                    exact ⟨hEqS, hB1, hB2⟩
              · ftactic =>
                  have ⟨_, hB1, hB2⟩ := hints_pos_add4_bounds hS hRdL ‹_› ‹_›
                  apply hQ false { sL with hints_pos := sL.hints_pos + 4#64 } coneL m'
                  · rw [cecCtxMem_eq_At]
                    framecalc
                  · exact hConeLen
                  · simp
                  · intro _
                    have hEqS : { s with hints_pos := sL.hints_pos + 4#64 } =
                        { sL with hints_pos := sL.hints_pos + 4#64 } := by rw [← hS]
                    exact ⟨hEqS, hB1, hB2⟩
              · ftactic =>
                  have ⟨hAdd, hB1, hB2⟩ := hints_pos_add4_bounds hS hRdL ‹_› ‹_›
                  have hINext : (i + 1 : BitVec 32).toNat = i.toNat + 1 := by
                    have hlt := nCone.isLt
                    have h1Nat : (1 : BitVec 32).toNat = 1 := rfl
                    rw [BitVec.toNat_add, h1Nat]
                    exact Nat.mod_eq_of_lt (by omega)
                  have hConeB : i.toNat < coneL.length := by omega
                  have hOffEq : sL.hints_pos.toNat - s.hints_ptr.toNat =
                      (s.hints_pos.toNat - s.hints_ptr.toNat) + 4 * i.toNat := by
                    have := hRd.1; omega
                  have hNewEq : sL.new_len = s.new_len := by rw [← hS]
                  have hGtPrev : prev.toNat <
                      (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec.toNat := by
                    rw [← hPtr]; omega
                  have hLtNew :
                      (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec.toNat <
                        s.new_len.toNat := by
                    rw [← hPtr, ← hNewEq]; omega
                  have hRead' : readConeOk bs (s.hints_pos.toNat - s.hints_ptr.toNat) s.n_pi.toNat
                      s.new_len.toNat (i + 1).toNat
                      (coneL.set i.toNat
                        (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec) := by
                    rw [hINext]
                    refine readConeOk_step hRead hConeB ?_ (by omega) ?_ hGtPrev hLtNew
                      (by rw [hOffEq])
                    · have := hRd.2.2; have := hRd.1; omega
                    · by_cases hi : i.toNat = 0
                      · have hi0 : i = 0#32 := BitVec.eq_of_toNat_eq hi
                        simp only [hi0, ↓reduceIte] at hPrev
                        simp only [hi, ↓reduceIte]
                        exact hPrev
                      · have hi0 : i ≠ 0#32 := fun h => hi (by simp [h])
                        simp only [hi0, ↓reduceIte] at hPrev
                        simp only [hi, ↓reduceIte]
                        exact hPrev
                  refine ⟨({ sL with hints_pos := sL.hints_pos + 4#64 },
                    coneL.set i.toNat
                      (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec),
                    ⟨by rw [hINext]; omega, by simp [hConeLen], by rw [← hS],
                    ⟨hB1, hB2, hRd.2.2⟩, by rw [hAdd, hINext, hPosNat]; omega, ?_, ?_, ?_⟩,
                    by rw [hINext]; omega⟩
                  · simpa [hINext] using hRead'
                  · have hNe0 : i + 1 ≠ 0#32 := by
                      intro h
                      have := congrArg BitVec.toNat h
                      rw [hINext, BitVec.toNat_zero] at this
                      omega
                    simp only [hNe0, ↓reduceIte, hINext, Nat.add_sub_cancel]
                    refine ⟨?_, ?_⟩
                    · rw [hPtr, List.getElem?_set_self hConeB]
                    · have hNpiPrev : s.n_pi.toNat ≤ prev.toNat := by
                        by_cases hi : i.toNat = 0
                        · have hi0 : i = 0#32 := BitVec.eq_of_toNat_eq hi
                          simp only [hi0, ↓reduceIte] at hPrev
                          simp [hPrev]
                        · have hi0 : i ≠ 0#32 := fun h => hi (by simp [h])
                          simp only [hi0, ↓reduceIte] at hPrev
                          omega
                      omega
                  · framecalc
            · fsteps
              ftactic =>
                apply hQ false sL coneL mL
                · rw [cecCtxMem_eq_At]; exact hm
                · exact hConeLen
                · simp
                · intro _; exact ⟨hS, hRdL.1, hRdL.2.1⟩
          · ftactic =>
              have hEq : sL.hints_ptr = s.hints_ptr := by rw [← hS]
              rw [hEq]; exact hRdL.1
          · ftactic =>
              have h1 : sL.hints_ptr = s.hints_ptr := by rw [← hS]
              have h2 : sL.hints_end = s.hints_end := by rw [← hS]
              rw [h1, h2]; exact hRdL.2.2
        · ftactic =>
            have hEqI : i = nCone := by
              apply BitVec.eq_of_toNat_eq
              omega
            subst hEqI
            have hPosB : sL.hints_pos = s.hints_pos + BitVec.ofNat 64 (4 * i.toNat) := by
              apply BitVec.eq_of_toNat_eq
              have hlt : sL.hints_pos.toNat < 2 ^ 64 := sL.hints_pos.isLt
              simp [BitVec.toNat_add, hPosNat,
                Nat.mod_eq_of_lt (by omega : s.hints_pos.toNat + 4 * i.toNat < 2 ^ 64)]
            apply hQ true sL coneL mL
            · rw [cecCtxMem_eq_At]
              exact hm
            · exact hConeLen
            · intro _; exact ⟨hPosB, hS, hRead⟩
            · simp

end LeanQbe.T.Examples.Cec.Proofs.Header
