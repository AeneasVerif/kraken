/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Driver.cec_parse_outs
public import LeanQbe.T.Examples.Cec.Spec.Header.cec_next_u32
public import LeanQbe.T.Examples.Cec.Src.Driver
public import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Driver.Basic
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.Arith

/-!
# FrameCalc WP proof of `cec_parse_outs` & Shared Pair-Stream Helpers
(`Proofs.Driver.cec_parse_outs`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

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

public theorem rd32At_eq_rd32LE (bs : List UInt8) {off : Nat} (h : off + 4 ≤ bs.length) :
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

public theorem bv64_or_shl32_eq_encodeGate64 (l0 l1 : BitVec 32) :
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))) =
      encodeGate64 (UInt32.ofBitVec l0) (UInt32.ofBitVec l1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeGate64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth]
  by_cases h32 : i < 32
  · simp [hi, h32]
  · simp [hi, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega]

public theorem u32_ofBV_lsr1_toNat (x : BitVec 32) :
    ((UInt32.ofBitVec x) >>> 1).toNat = x.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofBitVec]
  simp [Nat.shiftRight_eq_div_pow]

/-- Advance `StreamReadable` across two consecutive `u32`-LE reads (`+4#64 + 4#64`). -/
public theorem cec_stream_read_u32_pair {s0 s : CecCtxState} {probBs : List UInt8}
    {l0 l1 : BitVec 32}
    (hsEq : { s0 with pos_ptr := s.pos_ptr } = s)
    (hstr : StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs)
    (hrem : 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat)
    (hrem2 : 4 ≤ s.prob_end.toNat - (s.pos_ptr + 4#64).toNat)
    (hl0Eq : l0 = (rd32At probBs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec)
    (hl1Eq : l1 = (rd32At probBs ((s.pos_ptr + 4#64).toNat - s.prob_ptr.toNat)).toBitVec) :
    { s0 with pos_ptr := ({ s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }).pos_ptr } =
      { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 } ∧
    StreamReadable ({ s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }).prob_ptr
      ({ s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }).pos_ptr
      ({ s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }).prob_end probBs ∧
    ({ s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }).pos_ptr.toNat - s0.prob_ptr.toNat =
      (s.pos_ptr.toNat - s0.prob_ptr.toNat) + 8 ∧
    rd32LE probBs (s.pos_ptr.toNat - s0.prob_ptr.toNat) =
      some (UInt32.ofBitVec l0, (s.pos_ptr.toNat - s0.prob_ptr.toNat) + 4) ∧
    rd32LE probBs ((s.pos_ptr.toNat - s0.prob_ptr.toNat) + 4) =
      some (UInt32.ofBitVec l1, (s.pos_ptr.toNat - s0.prob_ptr.toNat) + 8) := by
  rcases hstr with ⟨hsb, hse, hlen⟩
  have hpb : s.prob_ptr = s0.prob_ptr := by rw [← hsEq]
  have hp4 : (s.pos_ptr + 4#64).toNat = s.pos_ptr.toNat + 4 := by
    have := s.prob_end.isLt
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hp8 : ((s.pos_ptr + 4#64) + 4#64).toNat = s.pos_ptr.toNat + 8 := by
    rw [hp4] at hrem2
    have := s.prob_end.isLt
    rw [BitVec.toNat_add, hp4, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hoff : (s.pos_ptr.toNat - s0.prob_ptr.toNat) + 4 ≤ probBs.length := by rw [← hpb]; omega
  have hoff2 : ((s.pos_ptr + 4#64).toNat - s0.prob_ptr.toNat) + 4 ≤ probBs.length := by
    rw [hp4, ← hpb]; omega
  refine ⟨by
      calc { s0 with pos_ptr := ((s.pos_ptr + 4#64) + 4#64) }
          = { { s0 with pos_ptr := s.pos_ptr } with pos_ptr := (s.pos_ptr + 4#64) + 4#64 } := rfl
        _ = { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 } := by rw [hsEq],
    ⟨by change s.prob_ptr.toNat ≤ _; rw [hp8]; omega,
     by change _ ≤ s.prob_end.toNat; rw [hp8]; omega, hlen⟩,
    by change ((s.pos_ptr + 4#64) + 4#64).toNat - s0.prob_ptr.toNat = _; rw [hp8, ← hpb]; omega,
    by rw [rd32At_eq_rd32LE probBs hoff, hl0Eq, hpb],
    ?_⟩
  have hsub4 : (s.pos_ptr.toNat - s0.prob_ptr.toNat) + 4 =
      (s.pos_ptr + 4#64).toNat - s0.prob_ptr.toNat := by rw [hp4, ← hpb]; omega
  rw [hsub4, rd32At_eq_rd32LE probBs hoff2, hl1Eq, hpb, hp4,
    show ((s.pos_ptr.toNat + 4) - s0.prob_ptr.toNat) + 4 =
      (s.pos_ptr.toNat - s0.prob_ptr.toNat) + 8 by rw [← hpb]; omega]

private theorem po_sep_of_eq {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m := heq ▸ h

/-- Single `cec_next_u32` call step shared by `cec_parse_gates` and `cec_parse_outs`. -/
public theorem wp_cec_next_u32_step {Γ : Env}
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X)
    {cxPtr arrPtr : BitVec 64} {s0 s : CecCtxState} {arrW : List (BitVec 64)}
    {probBs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [.bool]} {X : XPost}
    {K : Tup Val [.bool, i32] → Expr Val Cont [.bool]}
    (hsEq : { s0 with pos_ptr := s.pos_ptr } = s)
    (hstr : StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs)
    (hm : (Eq ((toCecCtx s).At cxPtr) ⋆ array64 arrPtr arrW ⋆
      bytesMem s0.prob_ptr probBs ⋆ R) m)
    (hFail : (cecCtxMem cxPtr s ⋆ array64 arrPtr arrW ⋆
      bytesMem s0.prob_ptr probBs ⋆ R) m → wp Γ Q X (K (false, 0#32, ())) m)
    (hOk : ∀ (s1 : CecCtxState) (m1 : Mem 64),
      s1 = { s with pos_ptr := s.pos_ptr + 4#64 } →
      { s0 with pos_ptr := s1.pos_ptr } = s1 →
      4 ≤ s.prob_end.toNat - s.pos_ptr.toNat →
      StreamReadable s1.prob_ptr s1.pos_ptr s1.prob_end probBs →
      (Eq ((toCecCtx s1).At cxPtr) ⋆ array64 arrPtr arrW ⋆
        bytesMem s0.prob_ptr probBs ⋆ R) m1 →
      wp Γ Q X
        (K (true, (rd32At probBs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec, ())) m1) :
    wp Γ Q X
      (Expr.call (rs := [.bool]) (as := [i64]) (bs := [.bool, i32])
        "cec_next_u32" (Arg.var cxPtr, ()) K) m := by
  have hpb : s.prob_ptr = s0.prob_ptr := by rw [← hsEq]
  apply wp_call_of_spec; apply hNext; dsimp only [vals, Arg.val]
  refine ⟨s, probBs, array64 arrPtr arrW ⋆ R, hstr.1, hstr.2.2,
    by rw [cecCtxMem_eq_At, hpb]; exact po_sep_of_eq hm (by ac_rfl), ?_⟩
  by_cases hrem : s.pos_ptr.toNat ≤ s.prob_end.toNat ∧ 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat
  · simp only [hrem]
    intro m1 hm1
    let s1 := { s with pos_ptr := s.pos_ptr + 4#64 }
    rw [cecCtxMem_eq_At] at hm1
    change (Eq ((toCecCtx s1).At cxPtr) ⋆ bytesMem s.prob_ptr probBs ⋆ _) m1 at hm1
    rw [hpb] at hm1
    have hsEq1 : { s0 with pos_ptr := s1.pos_ptr } = s1 := by
      calc { s0 with pos_ptr := s.pos_ptr + 4#64 }
          = { { s0 with pos_ptr := s.pos_ptr } with pos_ptr := s.pos_ptr + 4#64 } := rfl
        _ = s1 := by rw [hsEq]
    have hp4 : s1.pos_ptr.toNat = s.pos_ptr.toNat + 4 := by
      have := s.prob_end.isLt
      change (s.pos_ptr + 4#64).toNat = _
      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hstr1 : StreamReadable s1.prob_ptr s1.pos_ptr s1.prob_end probBs :=
      ⟨by change s.prob_ptr.toNat ≤ s1.pos_ptr.toNat; rw [hp4]; have := hstr.1; omega,
       by change s1.pos_ptr.toNat ≤ s.prob_end.toNat; rw [hp4]; omega, hstr.2.2⟩
    exact hOk s1 m1 rfl hsEq1 hrem.2 hstr1 (po_sep_of_eq hm1 (by ac_rfl))
  · simp only [hrem, ↓reduceIte]
    exact hFail (by rw [cecCtxMem_eq_At]; exact po_sep_of_eq hm (by ac_rfl))

private abbrev OutParseData :=
  BitVec 32 × CecCtxState × List (BitVec 64) × List (UInt32 × UInt32)

private def OutParseInv (s0 : CecCtxState) (probBs : List UInt8) (d : OutParseData) : Prop :=
  let (j, s, outW, revOuts) := d
  { s0 with pos_ptr := s.pos_ptr } = s ∧
  StreamReadable s.prob_ptr s.pos_ptr s.prob_end probBs ∧
  j.toNat ≤ s0.n_out.toNat ∧
  outW.length = s0.n_out.toNat ∧
  revOuts.length = j.toNat ∧
  (∀ k, k < j.toNat →
    ∃ p, revOuts.reverse[k]? = some p ∧ outW[k]? = some (encodeGate64 p.1 p.2) ∧
      p.1.toNat / 2 < s0.orig_len.toNat ∧ p.2.toNat / 2 < s0.orig_len.toNat) ∧
  parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
      (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
    parseOutPairs probBs s0.orig_len.toNat (s0.n_out.toNat - j.toNat)
      (s.pos_ptr.toNat - s0.prob_ptr.toNat) revOuts

private theorem bv32_add1_lt_po {j n : BitVec 32} (h : j.toNat < n.toNat) :
    (j + 1#32).toNat = j.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)

private theorem po_sub_succ_lt {j n : Nat} (h : j < n) : n - (j + 1) < n - j := by omega
private theorem po_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b := by omega

private theorem outParseInv_init {s0 : CecCtxState} {outW0 : List (BitVec 64)}
    {probBs : List UInt8}
    (hstr0 : StreamReadable s0.prob_ptr s0.pos_ptr s0.prob_end probBs)
    (houtLen0 : outW0.length = s0.n_out.toNat) :
    OutParseInv s0 probBs (0#32, s0, outW0, []) :=
  ⟨rfl, hstr0, Nat.zero_le _, houtLen0, rfl,
    fun _ hk => False.elim (Nat.not_lt_zero _ hk), rfl⟩

private theorem outParseInv_push {s0 s : CecCtxState} {probBs : List UInt8}
    {j : BitVec 32} {outW : List (BitVec 64)} {revOuts : List (UInt32 × UInt32)}
    (hinv : OutParseInv s0 probBs (j, s, outW, revOuts))
    (hjlt : j.toNat < s0.n_out.toNat)
    (l0 l1 : BitVec 32)
    (hl0 : (l0 >>> 1).toNat < s0.orig_len.toNat) (hl1 : (l1 >>> 1).toNat < s0.orig_len.toNat)
    (hrem : 4 ≤ s.prob_end.toNat - s.pos_ptr.toNat)
    (hrem2 : 4 ≤ s.prob_end.toNat - (s.pos_ptr + 4#64).toNat)
    (hl0Eq : l0 = (rd32At probBs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec)
    (hl1Eq : l1 = (rd32At probBs ((s.pos_ptr + 4#64).toNat - s.prob_ptr.toNat)).toBitVec) :
    OutParseInv s0 probBs
      (j + 1#32,
       { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 },
       outW.set j.toNat (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))),
       (UInt32.ofBitVec l0, UInt32.ofBitVec l1) :: revOuts) := by
  rcases hinv with ⟨hsEq, hstr, _, houtLen, hrevLen, hpair, hpref⟩
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := bv32_add1_lt_po hjlt
  have hl0Div : l0.toNat / 2 < s0.orig_len.toNat := by rwa [← bv32_lsr1_toNat]
  have hl1Div : l1.toNat / 2 < s0.orig_len.toNat := by rwa [← bv32_lsr1_toNat]
  obtain ⟨hsEq', hstr', hp8Sub, hr1, hr2⟩ :=
    cec_stream_read_u32_pair hsEq hstr hrem hrem2 hl0Eq hl1Eq
  let s' := { s with pos_ptr := (s.pos_ptr + 4#64) + 4#64 }
  let outW' := outW.set j.toNat
    (BitVec.setWidth 64 l0 ||| (BitVec.setWidth 64 l1 <<< (32 : BitVec 64)))
  let rev' := (UInt32.ofBitVec l0, UInt32.ofBitVec l1) :: revOuts
  have hpair' : ∀ k, k < (j + 1#32).toNat →
      ∃ p, rev'.reverse[k]? = some p ∧ outW'[k]? = some (encodeGate64 p.1 p.2) ∧
        p.1.toNat / 2 < s0.orig_len.toNat ∧ p.2.toNat / 2 < s0.orig_len.toNat := by
    intro k hk; rw [hj1] at hk; simp only [rev', List.reverse_cons]
    have hrevSz : revOuts.reverse.length = j.toNat := by simp [hrevLen]
    by_cases heq : k = j.toNat
    · subst heq
      have hltLen : j.toNat < outW.length := by rw [houtLen]; exact hjlt
      refine ⟨(UInt32.ofBitVec l0, UInt32.ofBitVec l1),
        by rw [List.getElem?_append_right (by omega), hrevSz, Nat.sub_self]; rfl,
        by simp only [outW', List.getElem?_set_self hltLen, bv64_or_shl32_eq_encodeGate64],
        hl0Div, hl1Div⟩
    · have hltk : k < j.toNat := by omega
      obtain ⟨p, hrp, hop, h1, h2⟩ := hpair k hltk
      exact ⟨p, by rw [List.getElem?_append_left (by rw [hrevSz]; exact hltk)]; exact hrp,
        by simp only [outW', List.getElem?_set_ne (Ne.symm heq)]; exact hop, h1, h2⟩
  have hprefOut : parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
        (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
      parseOutPairs probBs s0.orig_len.toNat (s0.n_out.toNat - (j + 1#32).toNat)
        (s'.pos_ptr.toNat - s0.prob_ptr.toNat) rev' := by
    rw [hpref,
      show s0.n_out.toNat - j.toNat = (s0.n_out.toNat - (j.toNat + 1)) + 1 by omega, hj1]
    generalize s0.n_out.toNat - (j.toNat + 1) = m
    have hguard : (decide ((UInt32.ofBitVec l0 >>> 1).toNat < s0.orig_len.toNat) &&
        decide ((UInt32.ofBitVec l1 >>> 1).toNat < s0.orig_len.toNat)) = true := by
      simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hl0Div, hl1Div]
    conv => lhs; unfold parseOutPairs
    rw [hr1]; dsimp only; rw [hr2]; dsimp only
    simp only [hguard, ↓reduceIte]
    rw [← hp8Sub]
  have hpb' : s'.prob_ptr = s0.prob_ptr := by
    change s.prob_ptr = s0.prob_ptr; rw [← hsEq]
  exact ⟨hsEq', hstr', hj1 ▸ Nat.succ_le_of_lt hjlt, by simp [houtLen], by simp [hrevLen, hj1],
    hpair', by rwa [hpb']⟩

/-- WP soundness proof for `cec_parse_outs`. -/
public theorem cec_parse_outs_wp (Γ : Env)
    (hNext : ∀ xs m Q X, cecNextU32Spec xs m Q X →
      Γ "cec_next_u32" [i64] [.bool, i32] xs m Q X) :
    ∀ xs m Q X, cecParseOutsSpec xs m Q X →
      Func.wp Γ cec_parse_outs_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s0, outW0, probBs, R, hstr0, houtLen0, hnoLo, hnoHi, hm0, hQ⟩
  have hinv0 := outParseInv_init hstr0 houtLen0
  rw [cecCtxMem_eq_At] at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_while_record (ts := [i32, .bool, i32, i32])
          (proj := fun st : OutParseData × Bool × BitVec 32 × BitVec 32 =>
            (st.1.1, st.2.1, st.2.2.1, st.2.2.2, ()))
          (μ := fun st => s0.n_out.toNat - st.1.1.toNat)
          (Inv := fun st => OutParseInv s0 probBs st.1)
          (MemPred := fun st => Eq ((toCecCtx st.1.2.1).At cxPtr) ⋆
            array64 s0.out_pairs st.1.2.2.1 ⋆ bytesMem s0.prob_ptr probBs)
          (R := R) ?_ ?_
        · intro J hJ
          sym =>
            fsteps
            ftactic => exact hJ ⟨(0#32, s0, outW0, []), false, 0#32, 0#32⟩ m hinv0 hm0
        · rintro J ⟨⟨j, s, outW, revOuts⟩, ok0, v0, v1⟩ ml hinv hmst ih
          dsimp only at hinv hmst ⊢
          rw [Blocks.get_here]; dsimp only
          have hsEq := hinv.1
          have hnout : s.n_out = s0.n_out := by rw [← hsEq]
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hjlt : j.toNat < s0.n_out.toNat := hnout ▸ ‹j.toNat < s.n_out.toNat›
                sym =>
                  fsteps
                  ftactic =>
                    apply wp_cec_next_u32_step hNext hsEq hinv.2.1 hmst
                    · intro hmF
                      sym =>
                        fsteps
                        ftactic =>
                          exact hQ false s outW _ hinv.2.2.2.1 hsEq hmF (fun h => by cases h)
                    intro s1 m1 hs1Def hsEq1 hrem1 hstr1 hm1
                    subst hs1Def
                    sym =>
                      fsteps
                      ftactic =>
                        apply wp_cec_next_u32_step hNext hsEq1 hstr1 hm1
                        · intro hmF1
                          sym =>
                            fsteps
                            ftactic =>
                              exact hQ false _ outW _ hinv.2.2.2.1 hsEq1 hmF1
                                (fun h => by cases h)
                        intro s2 m2 hs2Def hsEq2 hrem2 _ hm2
                        subst hs2Def
                        let s1 := { s with pos_ptr := s.pos_ptr + 4#64 }
                        let l0 : BitVec 32 :=
                          (rd32At probBs (s.pos_ptr.toNat - s.prob_ptr.toNat)).toBitVec
                        let l1 : BitVec 32 :=
                          (rd32At probBs (s1.pos_ptr.toNat - s1.prob_ptr.toNat)).toBitVec
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine hQ false _ outW _ hinv.2.2.2.1 hsEq2 ?_
                                (fun h => by cases h)
                              rw [cecCtxMem_eq_At]; exact po_sep_of_eq hm2 (by ac_rfl)
                          · ftactic =>
                              refine hQ false _ outW _ hinv.2.2.2.1 hsEq2 ?_
                                (fun h => by cases h)
                              rw [cecCtxMem_eq_At]; exact po_sep_of_eq hm2 (by ac_rfl)
                          · ftactic =>
                              have horig : s.orig_len = s0.orig_len := by rw [← hsEq]
                              have hl0 : (l0 >>> 1).toNat < s0.orig_len.toNat := by
                                rw [← horig]; exact Nat.lt_of_not_le (by assumption)
                              have hl1 : (l1 >>> 1).toNat < s0.orig_len.toNat := by
                                rw [← horig]; exact Nat.lt_of_not_le (by assumption)
                              have hjLtLen : j.toNat < outW.length := hinv.2.2.2.1.symm ▸ hjlt
                              have hinv' := outParseInv_push hinv hjlt l0 l1 hl0 hl1
                                hrem1 hrem2 rfl rfl
                              sym =>
                                fsteps
                                ftactic =>
                                  refine ih ⟨(j + 1#32, { s with pos_ptr := (s.pos_ptr + 4#64) +
                                      4#64 },
                                    outW.set j.toNat (BitVec.setWidth 64 l0 |||
                                      (BitVec.setWidth 64 l1 <<< (32 : BitVec 64))),
                                    (UInt32.ofBitVec l0, UInt32.ofBitVec l1) :: revOuts),
                                    true, l0, l1⟩ _
                                    (by dsimp only; rw [bv32_add1_lt_po hjlt]
                                        exact po_sub_succ_lt hjlt) hinv' ?_
                                  dsimp only; framecalc
            · ftactic =>
                rcases hinv with ⟨hsEq, _, hjLe, houtLen, hrevLen, hpair, hpref⟩
                have hdone : j.toNat = s0.n_out.toNat :=
                  po_eq_of_le_not_lt hjLe (hnout ▸ ‹¬ j.toNat < s.n_out.toNat›)
                let outs := revOuts.reverse
                have hOutInv : OutPairsInv s outW outs := by
                  refine ⟨by rw [← hsEq]; exact hnoLo, by rw [← hsEq]; exact hnoHi,
                    by rw [← hsEq]; simp [outs, hrevLen, hdone],
                    by rw [← hsEq]; exact houtLen, fun k hk => ?_⟩
                  rw [← hsEq, ← hdone] at hk
                  obtain ⟨p, hp1, hp2, hp3, hp4⟩ := hpair k hk
                  exact ⟨p, hp1, hp2, by rw [← hsEq]; exact hp3, by rw [← hsEq]; exact hp4⟩
                have hprefEnd : parseOutPairs probBs s0.orig_len.toNat s0.n_out.toNat
                    (s0.pos_ptr.toNat - s0.prob_ptr.toNat) [] =
                    some (outs, s.pos_ptr.toNat - s0.prob_ptr.toNat) := by
                  rw [hpref, hdone, Nat.sub_self]; unfold parseOutPairs; rfl
                have hpe : s.prob_end = s0.prob_end := by rw [← hsEq]
                rw [show (s.pos_ptr == s.prob_end) =
                  decide (s.pos_ptr = s0.prob_end) by rw [hpe]; rfl]
                refine hQ (decide (s.pos_ptr = s0.prob_end)) s outW ml houtLen hsEq
                  ?_ (fun htrue => ⟨outs, hOutInv, hprefEnd, of_decide_eq_true htrue⟩)
                rw [cecCtxMem_eq_At]; exact po_sep_of_eq hmst (by ac_rfl)

end LeanQbe.T.Examples.Cec.Proofs.Driver
