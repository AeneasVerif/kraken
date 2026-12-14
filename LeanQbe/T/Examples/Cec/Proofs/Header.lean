/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Src.Header
public import LeanQbe.T.Examples.Cec.Spec.Header
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx

/-!
# Segment Certificate for `Cec.Src.Header` (`Proofs.Header`)

Coalesced WP proofs for all `6` header/stream helpers (`cec_rd32`, `cec_rd32_at`, `cec_next_u32`,
`cec_hint_u32`, `cec_subst_lit`, `cec_read_cone`) and their `SegCert` (`cert`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Header

open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Header
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem cec_rd32_wp (Γ : Env) :
    ∀ xs m Q X, cecRd32Spec xs m Q X → Func.wp Γ cec_rd32_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨bs, R, hLen, hMem, hQ⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  rw [bytesMem_split p _ hLen, bytesMem_eq_bytes p _ (by simp)] at hMem
  sym =>
    fsteps
    ftactic =>
      have hTake : List.take 4 (b0 :: b1 :: b2 :: b3 :: rest) = [b0, b1, b2, b3] := rfl
      rw [hTake] at *
      exact cec_rd32_pack4_eq b0 b1 b2 b3 rest ▸ hQ

private theorem cec_rd32_at_wp (Γ : Env) (hRd : Γ.Has "cec_rd32" cecRd32Spec) :
    ∀ xs m Q X, cecRd32AtSpec xs m Q X → Func.wp Γ cec_rd32_at_body xs m Q X := by
  rintro ⟨pos, endPtr, ⟨⟩⟩ m Q X ⟨bufBase, bs, R, hPos, hEnd, hMem, hQ⟩
  have hPosLt : pos.toNat < 2 ^ 64 := pos.isLt
  have hEndLt : endPtr.toNat < 2 ^ 64 := endPtr.isLt
  by_cases hOk : pos.toNat ≤ endPtr.toNat ∧ 4 ≤ endPtr.toNat - pos.toNat
  · have hOff : pos.toNat - bufBase.toNat ≤ bs.length := by omega
    have hPosEq : pos = bufBase + BitVec.ofNat 64 (pos.toNat - bufBase.toNat) :=
      (ptr_add_sub_cancel_toNat hPos).symm
    rw [bytesMem_split bufBase bs hOff, ← hPosEq] at hMem
    simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRd
      fsteps
      ftactic =>
        rw [rd32At_drop bs (pos.toNat - bufBase.toNat)]
        exact hQ
  · simp only [hOk] at hQ
    sym =>
      fsteps
      · ftactic => exact hQ
      · ftactic => exact hQ

private theorem cec_next_u32_wp (Γ : Env) (hRdAt : Γ.Has "cec_rd32_at" cecRd32AtSpec) :
    ∀ xs m Q X, cecNextU32Spec xs m Q X → Func.wp Γ cec_next_u32_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, bs, R, hPos, hEnd, hMem, hQ⟩
  rw [cecCtxMem_eq_At] at hMem
  by_cases hOk : s.pos_ptr.toNat ≤ s.prob_end.toNat ∧ 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat
  · simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRdAt
      fsteps
      ftactic =>
        rw [cecCtxMem_eq_bytes, ← toCecCtx_set_pos_ptr]
        framecalc
  · simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRdAt
      fsteps
      ftactic => exact hQ

private theorem cec_hint_u32_wp (Γ : Env) (hRdAt : Γ.Has "cec_rd32_at" cecRd32AtSpec) :
    ∀ xs m Q X, cecHintU32Spec xs m Q X → Func.wp Γ cec_hint_u32_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, bs, R, hPos, hEnd, hMem, hQ⟩
  rw [cecCtxMem_eq_At] at hMem
  by_cases hOk : s.hints_pos.toNat ≤ s.hints_end.toNat ∧ 4 ≤ s.hints_end.toNat - s.hints_pos.toNat
  · simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRdAt
      fsteps
      ftactic =>
        rw [cecCtxMem_eq_bytes, ← toCecCtx_set_hints_pos]
        framecalc
  · simp only [hOk] at hQ
    sym =>
      fsteps
      fcall hRdAt
      fsteps
      ftactic => exact hQ

private theorem cec_subst_lit_wp (Γ : Env) :
    ∀ xs m Q X, cecSubstLitSpec xs m Q X → Func.wp Γ cec_subst_lit_body xs m Q X := by
  rintro ⟨subPtr, l, ⟨⟩⟩ m Q X ⟨sub, w, R, hLt, hGet, hMem, hQ⟩
  sym =>
    fsteps
    ftactic =>
      simp only [List.getElem?_eq_getElem hLt, Option.some.injEq] at hGet
      subst hGet
      exact hQ

section ReadCone

set_option framecalc.canonAddr true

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

private theorem readConeOk_init {bs : List UInt8} {ptr pos endP : BitVec 64}
    {nPi newLen : Nat} {cone : List (BitVec 32)}
    (hRd : StreamReadable ptr pos endP bs) :
    readConeOk bs (pos.toNat - ptr.toNat) nPi newLen 0 cone := by
  have h1 := hRd.1; have h2 := hRd.2.1; have h3 := hRd.2.2
  refine ⟨Nat.zero_le _, by omega, ⟨Nat.zero_le _, Nat.zero_le _, ?_, ?_⟩, ?_⟩
  · intro _ hj; exact False.elim (Nat.not_lt_zero _ hj)
  · intro _ hj; exact False.elim (Nat.not_lt_zero _ hj)
  · intro _ hj; exact False.elim (Nat.not_lt_zero _ hj)

private theorem rc_bv32_add1_lt {i n : BitVec 32} (h : i.toNat < n.toNat) :
    (i + 1 : BitVec 32).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem rc_step_arith {i nCone newLen coneLen coneLLen p0 ptr pL pEnd bsLen : Nat}
    (hiLt : i < nCone) (hnLe : nCone ≤ newLen) (hLen : newLen ≤ coneLen)
    (hCL : coneLLen = coneLen) (h1 : ptr ≤ p0) (h3 : pEnd = ptr + bsLen)
    (hPos : pL = p0 + 4 * i) (hB2 : pL + 4 ≤ pEnd) :
    i < coneLLen ∧ pL - ptr = p0 - ptr + 4 * i ∧ p0 - ptr + 4 * (i + 1) ≤ bsLen ∧
      i + 1 ≤ newLen ∧ i + 1 ≤ nCone ∧ pL + 4 = p0 + 4 * (i + 1) ∧
      nCone - (i + 1) < nCone - i := by omega

private theorem rc_prev_to_nat {i : BitVec 32} {nPi prev : BitVec 32} {coneL : List (BitVec 32)}
    (hPrev : if i = 0#32 then prev = nPi else
      coneL[i.toNat - 1]? = some prev ∧ nPi.toNat < prev.toNat) :
    (if i.toNat = 0 then prev = nPi else
      coneL[i.toNat - 1]? = some prev ∧ nPi.toNat < prev.toNat) ∧
    nPi.toNat ≤ prev.toNat := by
  by_cases hi : i.toNat = 0
  · have hi0 : i = 0#32 := BitVec.eq_of_toNat_eq hi
    simp only [hi0, ↓reduceIte] at hPrev
    simp only [hi, ↓reduceIte]
    exact ⟨hPrev, by rw [hPrev]; exact Nat.le_refl _⟩
  · have hi0 : i ≠ 0#32 := fun h => hi (by simp [h])
    simp only [hi0, ↓reduceIte] at hPrev
    simp only [hi, ↓reduceIte]
    exact ⟨hPrev, Nat.le_of_lt hPrev.2⟩

private theorem rc_add1_ne0 {i : BitVec 32} (h : (i + 1 : BitVec 32).toNat = i.toNat + 1) :
    i + 1 ≠ 0#32 := by
  intro hz
  have ht := congrArg BitVec.toNat hz
  rw [h, BitVec.toNat_zero] at ht
  omega

private theorem rc_pos_bv_eq {pL p0 : BitVec 64} {k : Nat} (h : pL.toNat = p0.toNat + k) :
    pL = p0 + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hlt : pL.toNat < 2 ^ 64 := pL.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), h]

private theorem cec_read_cone_wp (Γ : Env) (hHint : Γ.Has "cec_hint_u32" cecHintU32Spec) :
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
          refine ⟨(s, cone), Nat.zero_le _, rfl, rfl, hRd, by simp,
            readConeOk_init hRd, by simp, hMem⟩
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
                  have hiLt : i.toNat < nCone.toNat := ‹i.toNat < nCone.toNat›
                  have hnLe : nCone.toNat ≤ s.new_len.toNat :=
                    Nat.le_of_not_lt ‹¬ s.new_len.toNat < nCone.toNat›
                  have hINext : (i + 1 : BitVec 32).toNat = i.toNat + 1 := rc_bv32_add1_lt hiLt
                  have ⟨hConeB, hOffEq, hBoundEnd, hINew, hI1Le, hPos1, hDec⟩ :=
                    rc_step_arith hiLt hnLe hLen hConeLen hRd.1 hRd.2.2 hPosNat (hAdd ▸ hB2)
                  have hNewEq : sL.new_len = s.new_len := by rw [← hS]
                  have hGtPrev : prev.toNat <
                      (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec.toNat := by
                    rw [← hPtr]; exact Nat.lt_of_not_le ‹_›
                  have hLtNew :
                      (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec.toNat <
                        s.new_len.toNat := by
                    rw [← hPtr, ← hNewEq]; exact Nat.lt_of_not_le ‹_›
                  have ⟨hPrevNat, hNpiPrev⟩ := rc_prev_to_nat hPrev
                  have hRead' : readConeOk bs (s.hints_pos.toNat - s.hints_ptr.toNat) s.n_pi.toNat
                      s.new_len.toNat (i + 1).toNat
                      (coneL.set i.toNat
                        (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec) := by
                    rw [hINext]
                    exact readConeOk_step hRead hConeB hBoundEnd hINew hPrevNat hGtPrev hLtNew
                      (by rw [hOffEq])
                  refine ⟨({ sL with hints_pos := sL.hints_pos + 4#64 },
                    coneL.set i.toNat
                      (Spec.rd32At bs (sL.hints_pos.toNat - s.hints_ptr.toNat)).toBitVec),
                    ⟨hINext.symm ▸ hI1Le, by simp [hConeLen], by rw [← hS],
                    ⟨hB1, hB2, hRd.2.2⟩, by rw [hAdd, hINext]; exact hPos1, ?_, ?_, ?_⟩,
                    hINext.symm ▸ hDec⟩
                  · simpa [hINext] using hRead'
                  · have hNe0 : i + 1 ≠ 0#32 := rc_add1_ne0 hINext
                    simp only [hNe0, ↓reduceIte, hINext, Nat.add_sub_cancel]
                    refine ⟨by rw [hPtr, List.getElem?_set_self hConeB],
                      Nat.lt_of_le_of_lt hNpiPrev (hPtr.symm ▸ hGtPrev)⟩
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
            have hEqI : i = nCone := cec_bv32_eq_of_le_not_lt hI ‹¬ i.toNat < nCone.toNat›
            subst hEqI
            have hPosB : sL.hints_pos = s.hints_pos + BitVec.ofNat 64 (4 * i.toNat) :=
              rc_pos_bv_eq hPosNat
            apply hQ true sL coneL mL
            · rw [cecCtxMem_eq_At]
              exact hm
            · exact hConeLen
            · intro _; exact ⟨hPosB, hS, hRead⟩
            · simp

end ReadCone

public theorem specs_sigs :
    Spec.Header.specs.map SpecEntry.sig = cec_hdr_fns.map Fn.sig := rfl

public theorem cert :
    SegCert ([] : List SpecEntry) cec_hdr_fns Spec.Header.specs := by
  intro Γ _ hSat
  have hRdAt := hSat.has (List.mem_of_getElem? (i := 1) rfl) (by xfree)
  exact ⟨⟨⟨rfl, rfl, rfl⟩, cec_rd32_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_rd32_at_wp Γ (hSat.has (List.mem_of_getElem? (i := 0) rfl) (by xfree))⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_next_u32_wp Γ hRdAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_hint_u32_wp Γ hRdAt⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_subst_lit_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, cec_read_cone_wp Γ (hSat.has (List.mem_of_getElem? (i := 3) rfl) (by xfree))⟩,
    trivial⟩

end LeanQbe.T.Examples.Cec.Proofs.Header
