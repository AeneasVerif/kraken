/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_outs
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Src.Driver
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_parse_outs` (`Proofs.Driver.cec_parse_outs`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Header
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.Common

private theorem rd32At_eq_rd32LE_out (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
    rd32LE bs off = some (rd32At bs off, off + 4) := by
  have h0 : bs[off]?.getD 0 = bs[off] := by
    simp [List.getElem?_eq_getElem (by omega : off < bs.length)]
  have h1 : bs[off + 1]?.getD 0 = bs[off + 1] := by
    simp [List.getElem?_eq_getElem (by omega : off + 1 < bs.length)]
  have h2 : bs[off + 2]?.getD 0 = bs[off + 2] := by
    simp [List.getElem?_eq_getElem (by omega : off + 2 < bs.length)]
  have h3 : bs[off + 3]?.getD 0 = bs[off + 3] := by
    simp [List.getElem?_eq_getElem (by omega : off + 3 < bs.length)]
  simp [rd32LE, h, rd32At, h0, h1, h2, h3]

private theorem bv64_or_shl32_eq_encode_out (l0 l1 : BitVec 32) :
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))) =
      encodeGate64 (UInt32.ofBitVec l0) (UInt32.ofBitVec l1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeGate64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth]
  by_cases h32 : i < 32
  · simp [hi, h32]
  · simp [hi, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

private structure OutParseSt (s0 : CecCtxState) (probBs : List UInt8) where
  j : BitVec 32
  s : CecCtxState
  outW : List (BitVec 64)
  revOuts : List (UInt32 × UInt32)
  hsEq : { s0 with pos_ptr := s.pos_ptr } = s
  hstr : StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs
  hjLe : j.toNat ≤ s0.n_out.toNat
  houtLen : outW.length = s0.n_out.toNat
  hrevLen : revOuts.length = j.toNat
  hpair : ∀ k, k < j.toNat →
    ∃ p, revOuts.reverse[k]? = some p ∧ outW[k]? = some (encodeGate64 p.1 p.2) ∧
      p.1.toNat / 2 < s0.orig_len.toNat ∧ p.2.toNat / 2 < s0.orig_len.toNat
  hpref : parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
      (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
    parseOutPairs probBs s0.orig_len.toNat (s0.n_out.toNat - j.toNat)
      (s.pos_ptr.toNat - s0.prob_ptr.toNat) revOuts

private theorem outParseSt_push {s0 : CecCtxState} {probBs : List UInt8}
    (st : OutParseSt s0 probBs) (hjlt : st.j.toNat < s0.n_out.toNat)
    (hno : s0.n_out.toNat ≤ cecMaxOutNat)
    (l0 l1 : BitVec 32)
    (hl0 : (l0 >>> 1).toNat < s0.orig_len.toNat) (hl1 : (l1 >>> 1).toNat < s0.orig_len.toNat)
    (hrem : 4 ≤ st.s.prob_end.toNat - st.s.pos_ptr.toNat)
    (hrem2 : 4 ≤ st.s.prob_end.toNat - (st.s.pos_ptr + 4#64).toNat)
    (hl0Eq : l0 = (rd32At probBs (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat)).toBitVec)
    (hl1Eq : l1 =
      (rd32At probBs ((st.s.pos_ptr + 4#64).toNat - st.s.prob_ptr.toNat)).toBitVec) :
    let s' := { st.s with pos_ptr := (st.s.pos_ptr + 4#64) + 4#64 }
    let outW' := st.outW.set st.j.toNat
      (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64)))
    let rev' := (UInt32.ofBitVec l0, UInt32.ofBitVec l1) :: st.revOuts
    ∃ st' : OutParseSt s0 probBs,
      st'.j = st.j + 1#32 ∧ st'.s = s' ∧ st'.outW = outW' ∧ st'.revOuts = rev' := by
  have hj32 : st.j.toNat + 1 < 2 ^ 32 := by
    have := hno; unfold cecMaxOutNat at *; omega
  have hj1 : (st.j + 1#32).toNat = st.j.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt hj32]
  rcases st.hstr with ⟨hsb, hse, hlen⟩
  have hp4Lt : st.s.pos_ptr.toNat + 4 < 2 ^ 64 := by
    have := st.s.prob_end.isLt; omega
  have hp4 : (st.s.pos_ptr + 4#64).toNat = st.s.pos_ptr.toNat + 4 := by
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt hp4Lt]
  have hp8Lt : st.s.pos_ptr.toNat + 8 < 2 ^ 64 := by
    rw [hp4] at hrem2
    have := st.s.prob_end.isLt; omega
  have hp8 : ((st.s.pos_ptr + 4#64) + 4#64).toNat = st.s.pos_ptr.toNat + 8 := by
    rw [BitVec.toNat_add, hp4, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt hp8Lt]
  have hoff : (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4 ≤ probBs.length := by omega
  have hoff2 : ((st.s.pos_ptr + 4#64).toNat - st.s.prob_ptr.toNat) + 4 ≤ probBs.length := by
    rw [hp4]; omega
  have hdiv : ∀ x : BitVec 32, (x >>> 1).toNat = x.toNat / 2 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hl0Div : l0.toNat / 2 < s0.orig_len.toNat := by rwa [← hdiv]
  have hl1Div : l1.toNat / 2 < s0.orig_len.toNat := by rwa [← hdiv]
  let s' := { st.s with pos_ptr := (st.s.pos_ptr + 4#64) + 4#64 }
  let outW' := st.outW.set st.j.toNat
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64)))
  let rev' := (UInt32.ofBitVec l0, UInt32.ofBitVec l1) :: st.revOuts
  have hpair' : ∀ k, k < (st.j + 1#32).toNat →
      ∃ p, rev'.reverse[k]? = some p ∧ outW'[k]? = some (encodeGate64 p.1 p.2) ∧
        p.1.toNat / 2 < s0.orig_len.toNat ∧ p.2.toNat / 2 < s0.orig_len.toNat := by
    intro k hk
    rw [hj1] at hk
    simp only [rev', List.reverse_cons]
    have hrevSz : st.revOuts.reverse.length = st.j.toNat := by
      simp [st.hrevLen]
    by_cases heq : k = st.j.toNat
    · subst heq
      have hltLen : st.j.toNat < st.outW.length := by rw [st.houtLen]; exact hjlt
      refine ⟨(UInt32.ofBitVec l0, UInt32.ofBitVec l1), ?_, ?_, hl0Div, hl1Div⟩
      · rw [List.getElem?_append_right (by omega), hrevSz, Nat.sub_self]
        rfl
      · simp only [outW', List.getElem?_set_self hltLen, bv64_or_shl32_eq_encode_out]
    · have hltk : k < st.j.toNat := by omega
      obtain ⟨p, hrp, hop, h1, h2⟩ := st.hpair k hltk
      refine ⟨p, ?_, ?_, h1, h2⟩
      · rw [List.getElem?_append_left (by rw [hrevSz]; exact hltk)]; exact hrp
      · simp only [outW', List.getElem?_set_ne (Ne.symm heq)]; exact hop
  have hpref' : parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
        (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
      parseOutPairs probBs s0.orig_len.toNat (s0.n_out.toNat - (st.j + 1#32).toNat)
        (s'.pos_ptr.toNat - s'.prob_ptr.toNat) rev' := by
    rw [st.hpref]
    obtain ⟨m, hm⟩ : ∃ m, s0.n_out.toNat - st.j.toNat = m + 1 :=
      ⟨s0.n_out.toNat - st.j.toNat - 1, by omega⟩
    rw [hm]
    have hm' : s0.n_out.toNat - (st.j + 1#32).toNat = m := by rw [hj1]; omega
    rw [hm']
    have hr1 : rd32LE probBs (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) =
        some (UInt32.ofBitVec l0, (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4) := by
      rw [rd32At_eq_rd32LE_out probBs hoff, hl0Eq]
    have hr2 : rd32LE probBs ((st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4) =
        some (UInt32.ofBitVec l1, (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 8) := by
      have hsub4 : (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 4 =
          (st.s.pos_ptr + 4#64).toNat - st.s.prob_ptr.toNat := by rw [hp4]; omega
      rw [hsub4, rd32At_eq_rd32LE_out probBs hoff2, hl1Eq, hp4]
      have : ((st.s.pos_ptr.toNat + 4) - st.s.prob_ptr.toNat) + 4 =
          (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 8 := by omega
      rw [this]
    have hu0 : ((UInt32.ofBitVec l0) >>> 1).toNat < s0.orig_len.toNat := by
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
      simpa [Nat.shiftRight_eq_div_pow] using hl0Div
    have hu1 : ((UInt32.ofBitVec l1) >>> 1).toNat < s0.orig_len.toNat := by
      rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
      simpa [Nat.shiftRight_eq_div_pow] using hl1Div
    have hp8Sub : s'.pos_ptr.toNat - s'.prob_ptr.toNat =
        (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat) + 8 := by
      change ((st.s.pos_ptr + 4#64) + 4#64).toNat - st.s.prob_ptr.toNat = _
      rw [hp8]; omega
    have hpbEq : st.s.prob_ptr = s0.prob_ptr := by rw [← st.hsEq]
    rw [hpbEq] at hr1 hr2
    have hstep : parseOutPairs probBs s0.orig_len.toNat (m + 1)
          (st.s.pos_ptr.toNat - s0.prob_ptr.toNat) st.revOuts =
        parseOutPairs probBs s0.orig_len.toNat m
          (s'.pos_ptr.toNat - s'.prob_ptr.toNat) rev' := by
      have hguard : (decide ((UInt32.ofBitVec l0 >>> 1).toNat < s0.orig_len.toNat) &&
          decide ((UInt32.ofBitVec l1 >>> 1).toNat < s0.orig_len.toNat)) = true := by
        simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hl0Div, hl1Div]
      conv => lhs; unfold parseOutPairs
      rw [hr1]
      dsimp only
      rw [hr2]
      dsimp only
      simp only [hguard, ↓reduceIte]
      rw [← hpbEq, ← hp8Sub]
    exact hstep
  have hsEq' : { s0 with pos_ptr := s'.pos_ptr } = s' := by
    calc { s0 with pos_ptr := s'.pos_ptr }
        = { { s0 with pos_ptr := st.s.pos_ptr } with pos_ptr := (st.s.pos_ptr + 4#64) + 4#64 } :=
          rfl
      _ = s' := by rw [st.hsEq]
  have hstr' : StreamReadable s'.prob_ptr s'.pos_ptr s'.prob_end probBs := by
    change StreamReadable st.s.prob_ptr ((st.s.pos_ptr + 4#64) + 4#64) st.s.prob_end probBs
    exact ⟨by rw [hp8]; omega, by rw [hp8]; omega, hlen⟩
  have hprefOut : parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
        (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
      parseOutPairs probBs s0.orig_len.toNat (s0.n_out.toNat - (st.j + 1#32).toNat)
        (s'.pos_ptr.toNat - s0.prob_ptr.toNat) rev' := by
    have hpb' : s'.prob_ptr = s0.prob_ptr := by
      change st.s.prob_ptr = s0.prob_ptr; rw [← st.hsEq]
    rwa [hpb'] at hpref'
  exact ⟨⟨st.j + 1#32, s', outW', rev', hsEq', hstr',
    by omega, by simp [outW', st.houtLen], by simp [rev', st.hrevLen, hj1],
    hpair', hprefOut⟩, rfl, rfl, rfl, rfl⟩

/-- WP soundness proof for `cec_parse_outs`. -/
public theorem cec_parse_outs_wp (Γ : Env)
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X) :
    ∀ xs m Q X, cecParseOutsSpec xs m Q X →
      Func.wp Γ cec_parse_outs_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s0, outW0, probBs, R, hstr0, houtLen0, hnoLo, hnoHi, hm0, hQ⟩
  let hst0 : OutParseSt s0 probBs :=
    ⟨0#32, s0, outW0, [], rfl, hstr0, Nat.zero_le _, houtLen0, rfl,
      fun _ hk => by have h0 : (0#32 : BitVec 32).toNat = 0 := rfl; omega, rfl⟩
  rw [cecCtxMem_eq_At] at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32, .bool, i32, i32])
          (proj := fun st : OutParseSt s0 probBs × Bool × BitVec 32 × BitVec 32 =>
            (st.1.j, st.2.1, st.2.2.1, st.2.2.2, ()))
          (μ := fun st => s0.n_out.toNat - st.1.j.toNat)
          (Inv := fun _ => True)
          (MemPred := fun st => Eq ((toCecCtx st.1.s).At cxPtr) ⋆ array64 s0.out_pairs st.1.outW ⋆
            bytesMem s0.prob_ptr probBs)
          (R := R) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic => exact hJ ⟨hst0, false, 0#32, 0#32⟩ m trivial hm0
        · rintro J ⟨st, ok0, v0, v1⟩ ml _ hmst ih
          dsimp only at hmst ⊢
          rw [Blocks.get_here]
          dsimp only
          have hsEq := st.hsEq
          have hpb : st.s.prob_ptr = s0.prob_ptr := by rw [← hsEq]
          have hnout : st.s.n_out = s0.n_out := by rw [← hsEq]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hjlt : st.j.toNat < s0.n_out.toNat := by
                  have hlt' : st.j.toNat < st.s.n_out.toNat := by bv_omega
                  rwa [hnout] at hlt'
                sym =>
                  fsteps
                  ftactic =>
                    have hstr := st.hstr
                    apply wp_call_of_spec
                    apply hNext
                    unfold vals Arg.val; dsimp only
                    refine ⟨st.s, probBs, array64 s0.out_pairs st.outW ⋆ R,
                      hstr.1, hstr.2.2, ?_, ?_⟩
                    · rw [cecCtxMem_eq_At, hpb]; framecalc using hmst
                    · by_cases hrem : st.s.pos_ptr.toNat ≤ st.s.prob_end.toNat ∧
                          4 ≤ st.s.prob_end.toNat - st.s.pos_ptr.toNat
                      · simp only [hrem]
                        intro m1 hm1
                        rw [cecCtxMem_eq_At] at hm1
                        sym =>
                          fsteps
                          ftactic =>
                            let s1 := { st.s with pos_ptr := st.s.pos_ptr + 4#64 }
                            have hp4Lt : st.s.pos_ptr.toNat + 4 < 2 ^ 64 := by
                              have := st.s.prob_end.isLt; omega
                            have hp4 : s1.pos_ptr.toNat = st.s.pos_ptr.toNat + 4 := by
                              change (st.s.pos_ptr + 4#64).toNat = _
                              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
                                Nat.mod_eq_of_lt hp4Lt]
                            have hlen1 : s1.prob_end.toNat = s1.prob_ptr.toNat + probBs.length :=
                              hstr.2.2
                            apply wp_call_of_spec
                            apply hNext
                            unfold vals Arg.val; dsimp only
                            refine ⟨s1, probBs, array64 s0.out_pairs st.outW ⋆ R,
                              by have := hstr.1
                                 change st.s.prob_ptr.toNat ≤ s1.pos_ptr.toNat
                                 rw [hp4]; omega,
                              hlen1, ?_, ?_⟩
                            · rw [cecCtxMem_eq_At, hpb]; framecalc using hm1
                            by_cases hrem2 : s1.pos_ptr.toNat ≤ s1.prob_end.toNat ∧
                                4 ≤ s1.prob_end.toNat - s1.pos_ptr.toNat
                            · simp only [hrem2]
                              intro m2 hm2
                              let l0 : BitVec 32 :=
                                (rd32At probBs (st.s.pos_ptr.toNat - st.s.prob_ptr.toNat)).toBitVec
                              let l1 : BitVec 32 :=
                                (rd32At probBs (s1.pos_ptr.toNat - s1.prob_ptr.toNat)).toBitVec
                              rw [cecCtxMem_eq_At] at hm2
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hse2 : { s0 with pos_ptr := s1.pos_ptr + 4#64 } =
                                        { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                      calc { s0 with pos_ptr := s1.pos_ptr + 4#64 }
                                          = { { s0 with pos_ptr := st.s.pos_ptr } with
                                              pos_ptr := s1.pos_ptr + 4#64 } := rfl
                                        _ = { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                            rw [hsEq]
                                    refine hQ false { st.s with pos_ptr := s1.pos_ptr + 4#64 }
                                      st.outW _ (by rw [st.houtLen]) hse2 ?_
                                      (fun h => by cases h)
                                    have hpb2 : s1.prob_ptr = s0.prob_ptr := hpb
                                    rw [hpb2] at hm2
                                    rw [cecCtxMem_eq_At]; framecalc using hm2
                                · ftactic =>
                                    have hse2 : { s0 with pos_ptr := s1.pos_ptr + 4#64 } =
                                        { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                      calc { s0 with pos_ptr := s1.pos_ptr + 4#64 }
                                          = { { s0 with pos_ptr := st.s.pos_ptr } with
                                              pos_ptr := s1.pos_ptr + 4#64 } := rfl
                                        _ = { st.s with pos_ptr := s1.pos_ptr + 4#64 } := by
                                            rw [hsEq]
                                    refine hQ false { st.s with pos_ptr := s1.pos_ptr + 4#64 }
                                      st.outW _ (by rw [st.houtLen]) hse2 ?_
                                      (fun h => by cases h)
                                    have hpb2 : s1.prob_ptr = s0.prob_ptr := hpb
                                    rw [hpb2] at hm2
                                    rw [cecCtxMem_eq_At]; framecalc using hm2
                                · ftactic =>
                                    have horig : s1.orig_len = s0.orig_len := by
                                      change st.s.orig_len = s0.orig_len; rw [← hsEq]
                                    have hl0 : (l0 >>> 1).toNat < s0.orig_len.toNat := by
                                      rw [← horig]; exact Nat.lt_of_not_le (by assumption)
                                    have hl1 : (l1 >>> 1).toNat < s0.orig_len.toNat := by
                                      rw [← horig]; exact Nat.lt_of_not_le (by assumption)
                                    have hjLtLen : st.j.toNat < st.outW.length := by
                                      rw [st.houtLen]; exact hjlt
                                    obtain ⟨st', hj', hs', ho', hr'⟩ :=
                                      outParseSt_push st hjlt hnoHi l0 l1 hl0 hl1
                                        hrem.2 hrem2.2 rfl rfl
                                    sym =>
                                      fsteps
                                      ftactic =>
                                        rw [show st.j + (1 : BitVec 32) = st'.j from hj'.symm]
                                        refine ih ⟨st', true, l0, l1⟩ _
                                          (by dsimp only; rw [hj']; bv_omega) trivial ?_
                                        dsimp only
                                        rw [hs', ho', ← hpb]
                                        framecalc
                            · simp only [hrem2, ↓reduceIte]
                              sym =>
                                fsteps
                                ftactic =>
                                  have hse1 : { s0 with pos_ptr := s1.pos_ptr } = s1 := by
                                    calc { s0 with pos_ptr := s1.pos_ptr }
                                        = { { s0 with pos_ptr := st.s.pos_ptr } with
                                            pos_ptr := st.s.pos_ptr + 4#64 } := rfl
                                      _ = s1 := by rw [hsEq]
                                  refine hQ false s1 st.outW _ (by rw [st.houtLen])
                                    hse1 ?_ (fun h => by cases h)
                                  rw [hpb] at hm1
                                  rw [cecCtxMem_eq_At]; framecalc using hm1
                      · simp only [hrem, ↓reduceIte]
                        sym =>
                          fsteps
                          ftactic =>
                            refine hQ false st.s st.outW _ (by rw [st.houtLen]) hsEq ?_
                              (fun h => by cases h)
                            rw [cecCtxMem_eq_At]; framecalc using hmst
            · ftactic =>
                have hle := st.hjLe
                have hdone' : ¬st.j.toNat < st.s.n_out.toNat := by assumption
                rw [hnout] at hdone'
                have hdone : st.j.toNat = s0.n_out.toNat := by omega
                let outs := st.revOuts.reverse
                have hsEq' := st.hsEq
                have hOutInv : OutPairsInv st.s st.outW outs := by
                  refine ⟨by rw [← hsEq']; exact hnoLo, by rw [← hsEq']; exact hnoHi,
                    by rw [← hsEq']; simp [outs, st.hrevLen, hdone],
                    by rw [← hsEq']; exact st.houtLen, fun k hk => ?_⟩
                  rw [← hsEq'] at hk
                  rw [← hdone] at hk
                  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := st.hpair k hk
                  exact ⟨p, hp1, hp2, by rw [← hsEq']; exact hp3, by rw [← hsEq']; exact hp4⟩
                have hprefEnd : parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
                    (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
                    some (outs, st.s.pos_ptr.toNat - s0.prob_ptr.toNat) := by
                  rw [st.hpref, hdone, Nat.sub_self]
                  unfold parseOutPairs
                  rfl
                have hpe : st.s.prob_end = s0.prob_end := by rw [← hsEq]
                have hbeq : (st.s.pos_ptr == st.s.prob_end) =
                    decide (st.s.pos_ptr = s0.prob_end) := by
                  rw [hpe]; rfl
                rw [hbeq]
                refine hQ (decide (st.s.pos_ptr = s0.prob_end)) st.s st.outW ml st.houtLen hsEq
                  ?_ (fun htrue => ⟨outs, hOutInv, hprefEnd, of_decide_eq_true htrue⟩)
                rw [cecCtxMem_eq_At]; framecalc using hmst

end LeanQbe.T.Examples.Cec.Proofs.Driver
