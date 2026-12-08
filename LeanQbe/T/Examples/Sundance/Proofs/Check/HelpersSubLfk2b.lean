/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubLfk2a
public import LeanQbe.T.Examples.GrindCheckers.Linarith.LfkProgram
public import LeanQbe.T.Examples.GrindCheckers.Linarith.OrderProgram
import LeanQbe.T.Examples.GrindCheckers.Linarith.Bytes
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.GrindInstances.Ring.Int
import Init.Grind.Ordered.Int

/-!
# FrameCalc WP Proofs: `ORD1` Edge Checker & `sc_check_sub_lfk` (`HelpersSubLfk2b`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings):
- `sc_check_ord_edges`
- `sc_check_sub_lfk` (linking directly to verified `lfk_check_bytes` and `order_check_unsat_bytes`!)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubCcLfk
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.Linarith
open scoped LeanQbe.T.FC

public section

/-! ## 1. Pure Helpers for `ORD1` & `LFK1` Bridges -/

private theorem bv64_toInt_gt_neg52' {x : BitVec 64}
    (h : BitVec.sle x (-4503599627370496#64) = false) :
    -0x10000000000000 < x.toInt := by
  have hlt := BitVec.sle_iff_toInt_le (x := x) (y := -4503599627370496#64)
  rw [show (-4503599627370496#64).toInt = -4503599627370496 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)

private theorem bv64_toInt_lt_pos52' {x : BitVec 64}
    (h : BitVec.sle 4503599627370496#64 x = false) :
    x.toInt < 0x10000000000000 := by
  have hlt := BitVec.sle_iff_toInt_le (x := 4503599627370496#64) (y := x)
  rw [show (4503599627370496#64).toInt = 4503599627370496 by decide] at hlt
  exact Classical.byContradiction fun hle => absurd (hlt.mpr (by omega)) (by rw [h]; decide)

private theorem bytesOf_i64_len {ws : List (BitVec 64)} {bs : List UInt8}
    (h : bytesOf (t := i64) ws = bs) : bs.length = 8 * ws.length := by
  subst bs; exact bytes64_length_eq ws

theorem rd64Bs_sliceBytes_eq {bs : List UInt8} {off len k : Nat}
    (hk : k + 8 ≤ len) :
    rd64Bs (sliceBytes bs off len) k = rd64Bs bs (off + k) := by
  unfold rd64Bs rd32Bs sliceBytes
  have h1 : ∀ r < 8, ((bs.drop off).take len).getD (k + r) 0 = bs.getD (off + k + r) 0 := by
    intro r hr
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : k + r < len), List.getElem?_drop]
    exact congrArg (fun idx => bs[idx]?.getD 0) (by omega)
  have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
  have h4 := h1 4 (by decide)
  have h5 := h1 5 (by decide); have h6 := h1 6 (by decide); have h7 := h1 7 (by decide)
  rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide), h4,
    show k + 4 + 1 = k + 5 by omega, show off + k + 4 + 1 = off + k + 5 by omega, h5,
    show k + 4 + 2 = k + 6 by omega, show off + k + 4 + 2 = off + k + 6 by omega, h6,
    show k + 4 + 3 = k + 7 by omega, show off + k + 4 + 3 = off + k + 7 by omega, h7]

theorem bytesOf_i64_getD_rd64Bs {ws : List (BitVec 64)} {bs : List UInt8}
    (h : bytesOf (t := i64) ws = bs) {k : Nat} (hk : k < ws.length) :
    (rd64Bs bs (8 * k)).toBitVec = ws.getD k 0#64 := by
  subst bs
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact bytesOf_i64_rd64Bs ws k hk

private theorem orderHypsHold_of_forall {α : Type} [LE α] [Lean.Grind.Ring α]
    (ctx : Lean.Grind.Linarith.Context α) (ws : List (BitVec 64)) :
    ∀ (n off : Nat),
      (∀ i < n,
        let uv := (ws.getD (off + 2 * i) 0#64).toNat
        let k := (ws.getD (off + 2 * i + 1) 0#64).toInt
        ctx.get (uv % 2 ^ 32) ≤ ctx.get (uv / 2 ^ 32) + @Int.cast α Lean.Grind.Ring.intCast k) →
      Linarith.orderHypsHold ctx (Linarith.decodeEdges ws off n)
  | 0, _, _ => trivial
  | n + 1, off, hall => by
    unfold Linarith.decodeEdges Linarith.orderHypsHold
    refine ⟨?_, orderHypsHold_of_forall ctx ws n (off + 2) fun i hi => ?_⟩
    · have h0 := hall 0 (Nat.zero_lt_succ n)
      simpa only [Nat.mul_zero, Nat.add_zero] using h0
    · have hi' := hall (i + 1) (by omega)
      rwa [show off + 2 * (i + 1) = off + 2 + 2 * i by omega] at hi'

private theorem ord_tmp_hyp_decode {eu ev ek : BitVec 64}
    (heu : eu.toNat < 4096) (hev : ev.toNat < 4096)
    (hekLo : -0x10000000000000 < ek.toInt) (hekHi : ek.toInt < 0x10000000000000) :
    let ws : List (BitVec 64) :=
      [768#64, eu + 1#64, 1#64, ev + 1#64, -1#64, 0#64, -ek]
    let bs := bytesOf (t := i64) ws
    bs.length = 56 ∧
    (rd64Bs bs 0).toNat / 256 < 2 ^ 24 ∧
    bs.length = 8 * (1 + 2 * (((rd64Bs bs 0).toNat / 256) % 2 ^ 24)) ∧
    linHypFromBytes bs =
      some ⟨.le, [⟨eu.toNat + 1, 1⟩, ⟨ev.toNat + 1, -1⟩, ⟨0, -ek.toInt⟩]⟩ := by
  intro ws bs
  have hlen : bs.length = 56 := bytesOf_i64_len (ws := ws) rfl
  have hr : ∀ k < 7, (rd64Bs bs (8 * k)).toBitVec = ws.getD k 0#64 :=
    fun k hk => bytesOf_i64_getD_rd64Bs (ws := ws) rfl hk
  have hr0 : (rd64Bs bs 0).toNat = 768 := by
    have := congrArg BitVec.toNat (hr 0 (by decide)); exact this
  have hneg : (-ek).toInt = -ek.toInt := bv64_neg_toInt_exact (by omega) (by omega)
  have heu1 : (eu + 1#64).toNat = eu.toNat + 1 := bv64_toNat_add_one (by omega)
  have hev1 : (ev + 1#64).toNat = ev.toNat + 1 := bv64_toNat_add_one (by omega)
  refine ⟨hlen, by rw [hr0]; decide, by rw [hlen, hr0], ?_⟩
  unfold linHypFromBytes
  simp only [hr0, show 768 % 256 = 0 from rfl, Linarith.decodeKind, ↓reduceIte,
    show 768 / 256 % 2 ^ 24 = 3 from rfl, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append]
  have hr1 : (rd64Bs bs 8).toNat = eu.toNat + 1 := by
    have := congrArg BitVec.toNat (hr 1 (by decide)); simpa [ws, heu1] using this
  have hr2 : (rd64Bs bs 16).toBitVec.toInt = 1 := by
    rw [show (16 : Nat) = 8 * 2 from rfl, hr 2 (by decide)]; rfl
  have hr3 : (rd64Bs bs 24).toNat = ev.toNat + 1 := by
    have := congrArg BitVec.toNat (hr 3 (by decide)); simpa [ws, hev1] using this
  have hr4 : (rd64Bs bs 32).toBitVec.toInt = -1 := by
    rw [show (32 : Nat) = 8 * 4 from rfl, hr 4 (by decide)]; rfl
  have hr5 : (rd64Bs bs 40).toNat = 0 := by
    have := congrArg BitVec.toNat (hr 5 (by decide)); exact this
  have hr6 : (rd64Bs bs 48).toBitVec.toInt = -ek.toInt := by
    rw [show (48 : Nat) = 8 * 6 from rfl, hr 6 (by decide)]; exact hneg
  simp only [hr1, hr2, hr3, hr4, hr5, hr6]

private theorem region_carve_ord_scratch {p : BitVec 64} {nVars : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hnvLe : nVars ≤ 4096)
    (hm : (region p (8 * (nVars + 1) + 1088) ⋆ R) m) :
    ∃ (tmpWs : List (BitVec 64)), tmpWs.length = 7 ∧
      (array (t := i64) p tmpWs ⋆ region (p + 56#64) 8 ⋆
        region (p + 64#64) (8 * (nVars + 1) + 1024) ⋆ R) m := by
  obtain ⟨tmpWs, hlen, hm1⟩ := region_carve_array64_frame (cnt := 7) (by omega) (by omega) hm
  have h56 : BitVec.ofNat 64 (8 * 7) = 56#64 := rfl
  rw [h56] at hm1
  have hsp := region_split_eq (a := p + 56#64) (n1 := 8) (n2 := 8 * (nVars + 1) + 1024)
    (n := 8 * (nVars + 1) + 1088 - 56) (by omega) (by omega)
  have h64 : p + 56#64 + BitVec.ofNat 64 8 = p + 64#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [h64] at hsp; rw [hsp] at hm1
  exact ⟨tmpWs, hlen, by framecalc using hm1⟩

private theorem ord_scratch_to_region {p : BitVec 64} {nVars : Nat}
    {tmpWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvLe : nVars ≤ 4096) (hlen : tmpWs.length = 7)
    (hm : (array (t := i64) p tmpWs ⋆ region (p + 56#64) 8 ⋆
      region (p + 64#64) (8 * (nVars + 1) + 1024) ⋆ R) m) :
    (region p (8 * (nVars + 1) + 1088) ⋆ R) m := by
  have hmA : (array64 p tmpWs ⋆ (region (p + 56#64) 8 ⋆
      region (p + 64#64) (8 * (nVars + 1) + 1024) ⋆ R)) m := by
    rw [array64_eq_array]; framecalc using hm
  have hr1 : (region p 56 ⋆ (region (p + 56#64) 8 ⋆
      region (p + 64#64) (8 * (nVars + 1) + 1024) ⋆ R)) m :=
    sep_mono (P := array64 p tmpWs) (P' := region p 56)
      (fun _ h => array64_to_region_len hlen (by omega) h) hmA
  have hr2 : ((region p 56 ⋆ region (p + 56#64) 8) ⋆
      (region (p + 64#64) (8 * (nVars + 1) + 1024) ⋆ R)) m := by framecalc using hr1
  rw [region_merge_of_sum rfl rfl (by decide : 56 + 8 ≤ 2 ^ 64)] at hr2
  have hr3 : ((region p 64 ⋆ region (p + 64#64) (8 * (nVars + 1) + 1024)) ⋆ R) m := by
    framecalc using hr2
  rwa [region_merge_of_sum rfl (by omega : 64 + (8 * (nVars + 1) + 1024) = 8 * (nVars + 1) + 1088)
    (by omega)] at hr3

private theorem wp_justify_lfk_hyp_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hJust : Γ.Has "sc_justify_lfk_hyp" scJustifyLfkHypSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes hypBytes : List UInt8}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {step : DecodedStep}
    {h : Linarith.LinHyp} {R : Mem 64 → Prop}
    {soff vmapPtr nvAndSort hypPtr scratchPtr : BitVec 64} {nVars arithSort : Nat}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hcs : st.curStep.toNat = stepIdx) (hstepAt : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hnvEq : nvAndSort.toNat % 2 ^ 32 = nVars) (hasEq : nvAndSort.toNat / 2 ^ 32 = arithSort)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4097) (hasLe : arithSort ≤ 1)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars))
    (hhLen8 : 8 ≤ hypBytes.length) (hhLen60 : hypBytes.length < 2 ^ 60)
    (hhLenEq : hypBytes.length = 8 * (1 + 2 * (((rd64Bs hypBytes 0).toNat / 256) % 2 ^ 24)))
    (hntLt : (rd64Bs hypBytes 0).toNat / 256 < 2 ^ 24)
    (hhDec : linHypFromBytes hypBytes = some h)
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort vsr.kind)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * nVars + 1024) ⋆ R) m)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes hypPtr hypBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region scratchPtr (8 * nVars + 1024) ⋆ R) m' →
      (rc = 1#64 →
        let vmap := vmapListFromBytes vmapBytes nVars
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M) vmap nVars) h
          else
            Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M) vmap nVars) h) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_justify_lfk_hyp"
      (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndSort,
       Arg.var hypPtr, Arg.var scratchPtr, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hJust (st.workPtr, soff, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, vmapBytes, hypBytes, factTerms, stepIdx, step, h, R,
       rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt, hconclLt, hftLen, hsoffEq,
       by rw [hnvEq]; exact hnvPos, by rw [hnvEq]; exact hnvLe, by rw [hasEq]; exact hasLe,
       by rw [hnvEq]; exact hvmLen, hhLen8, hhLen60, hhLenEq, hntLt, hhDec,
       by rw [hnvEq, hasEq]; exact hvmapOk, by rw [hnvEq]; exact hm,
       fun rc m' h01 hm' hok => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  rw [hnvEq] at hm' hok; rw [hasEq] at hok
  exact hk rc m' h01 hm' hok

/-! ## 2. `sc_check_ord_edges_wp` -/

private def OrdEdgesInv (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
    (probBytes certBytes ordBytes vmapBytes : List UInt8) (factTerms : List (BitVec 32))
    (ordWs : List (BitVec 64)) (ordPtr vmapPtr scratchPtr : BitVec 64)
    (stepIdx : Nat) (concl : TermId) (nVars arithSort nEdges : Nat) (R : Mem 64 → Prop)
    (s : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (e, ()) := s
  e.toNat ≤ nEdges ∧
  (∃ tmpWs : List (BitVec 64), tmpWs.length = 7 ∧
    (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      array (t := i64) scratchPtr tmpWs ⋆ region (scratchPtr + 56#64) 8 ⋆
      region (scratchPtr + 64#64) (8 * (nVars + 1) + 1024) ⋆ R) ml) ∧
  let vmap := vmapListFromBytes vmapBytes (nVars + 1)
  ∀ (M : Model (probToSig prob)), evalProb prob M →
    (∀ k < stepIdx,
      let raw := factTerms.getD k 0xFFFFFFFF#32
      raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
    ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
    ∀ i < e.toNat,
      let uv := (ordWs.getD (2 + 2 * i) 0#64).toNat
      let k := (ordWs.getD (3 + 2 * i) 0#64).toInt
      let _ : RealField M.R := M.realField
      if arithSort = 0 then
        (mkOrdIntCtx prob M (defaultVarEnv M) vmap nVars).get (uv % 2 ^ 32) ≤
          (mkOrdIntCtx prob M (defaultVarEnv M) vmap nVars).get (uv / 2 ^ 32) +
            @Int.cast Int Lean.Grind.Ring.intCast k
      else
        (mkOrdRealCtx prob M (defaultVarEnv M) vmap nVars).get (uv % 2 ^ 32) ≤
          (mkOrdRealCtx prob M (defaultVarEnv M) vmap nVars).get (uv / 2 ^ 32) +
            @Int.cast M.R Lean.Grind.Ring.intCast k

theorem sc_check_ord_edges_wp (Γ : Env)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hJust : Γ.Has "sc_justify_lfk_hyp" scJustifyLfkHypSpec) :
    ∀ xs m Q X, scCheckOrdEdgesSpec xs m Q X →
      Func.wp Γ sc_check_ord_edges_body xs m Q X := by
  rintro ⟨statePtr, soff, ordPtr, vmapPtr, nvAndSort, scratchPtr, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, ordBytes, vmapBytes, factTerms, ordWs,
     stepIdx, step, R, hstPtr, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt, hconclLt,
     hftLen, hsoffEq, hnvPos, hnvLe, hasLe, hvmLen, hordBo, hordLen, hneLe, hvmapOk, hm, hQ⟩
  subst hstPtr
  unfold Func.wp sc_check_ord_edges_body
  let nVars := nvAndSort.toNat % 2 ^ 32
  let arithSort := nvAndSort.toNat / 2 ^ 32
  let nEdges := (ordWs.getD 1 0#64).toNat
  have hordBytesLen : ordBytes.length = 8 * ordWs.length := bytesOf_i64_len hordBo
  have hordLen60 : ordBytes.length < 2 ^ 60 := by omega
  have hret0_carved : ∀ (tmpWs : List (BitVec 64)) (m' : Mem 64), tmpWs.length = 7 →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) scratchPtr tmpWs ⋆ region (scratchPtr + 56#64) 8 ⋆
        region (scratchPtr + 64#64) (8 * (nVars + 1) + 1024) ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro tmpWs m' hlen hm'
    have hr := ord_scratch_to_region (m := m') hnvLe hlen (by framecalc using hm')
    exact hQ 0#64 m' (Or.inl rfl) (by framecalc using hr) (fun hc => absurd hc (by decide))
  have hobEx : ∃ Ro, (bytes ordPtr ordBytes ⋆ Ro) mem := ⟨_, by framecalc using hm⟩
  obtain ⟨Ro, hobMem⟩ := hobEx
  have hcarve : ∃ tmpWs0 : List (BitVec 64), tmpWs0.length = 7 ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i64) scratchPtr tmpWs0 ⋆ region (scratchPtr + 56#64) 8 ⋆
        region (scratchPtr + 64#64) (8 * (nVars + 1) + 1024) ⋆ R) mem := by
    obtain ⟨tmpWs0, hlen, hm1⟩ := region_carve_ord_scratch (m := mem) hnvLe (by framecalc using hm)
    exact ⟨tmpWs0, hlen, by framecalc using hm1⟩
  obtain ⟨tmpWs0, htmp0Len, hm0⟩ := hcarve
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_rd64_imm hRd64 hobMem hordLen60 (by change 8 + 8 ≤ _; omega) ?_
      have hneR := rd64Bv64_eq_rd64Bs_of_off ordBytes (8 : BitVec 64) 8 rfl
      have hneW := bytesOf_i64_getD_rd64Bs hordBo (k := 1) (by omega)
      have hneEq : (rd64Bv64 ordBytes (8 : BitVec 64).toNat).toNat = nEdges := by
        rw [hneR]; exact congrArg BitVec.toNat hneW
      generalize hgne : rd64Bv64 ordBytes (8 : BitVec 64).toNat = neBv
      rw [hgne] at hneEq; clear hgne hobMem Ro hm
    fsteps_nogrp
    ftactic =>
      have hnvBv : (nvAndSort &&& 0xFFFFFFFF#64).toNat = nVars := bv64_and_u32_toNat nvAndSort
      have hasBv : (nvAndSort >>> (32 : BitVec 64)).toNat = arithSort :=
        bv64_shr32_toNat nvAndSort
      refine wp_loop_inv (ts := [i64])
        (OrdEdgesInv st prob cert probBytes certBytes ordBytes vmapBytes factTerms ordWs
          ordPtr vmapPtr scratchPtr stepIdx step.hdr.concl nVars arithSort nEdges R)
        (fun (e, ()) _ => nEdges - e.toNat) ?_ ?_
    · ftactic => rintro Je hJe; simp only [wp]
      exact hJe (0#64, ()) mem ⟨Nat.zero_le _, ⟨tmpWs0, htmp0Len, hm0⟩,
        fun _ _ _ _ _ hi => by change _ < 0 at hi; omega⟩
    · ftactic =>
        rintro Je ⟨e, ⟨⟩⟩ mlE ⟨heLe, ⟨tmpE, htmpELen, hmE⟩, hEdgesOk⟩ ihE
        try dsimp only [Blocks.get]
        refine wp_let_cmp_ult_split (fun heLt => ?_) (fun heGe => ?_)
      · tactic =>
          have heLt' : e.toNat < nEdges := by omega
          have ho1 : ((2#64 + 2#64 * e) * 8#64).toNat = 8 * (2 + 2 * e.toNat) := by bv_omega
          have ho2 : ((3#64 + 2#64 * e) * 8#64).toNat = 8 * (3 + 2 * e.toNat) := by bv_omega
          have hobE : ∃ Ro', (bytes ordPtr ordBytes ⋆ Ro') mlE := ⟨_, by framecalc using hmE⟩
          obtain ⟨Ro', hobMemE⟩ := hobE
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_rd64_at hRd64 hobMemE hordLen60
                (by change ((2#64 + 2#64 * e) * 8#64).toNat + 8 ≤ _; rw [ho1]; omega) ?_
            fsteps_nogrp
            ftactic =>
              refine wp_rd64_at hRd64 hobMemE hordLen60
                (by change ((3#64 + 2#64 * e) * 8#64).toNat + 8 ≤ _; rw [ho2]; omega) ?_
              dsimp only
              have huvR := rd64Bv64_eq_rd64Bs_of_off ordBytes ((2#64 + 2#64 * e) * 8#64)
                (8 * (2 + 2 * e.toNat)) ho1
              have hekR := rd64Bv64_eq_rd64Bs_of_off ordBytes ((3#64 + 2#64 * e) * 8#64)
                (8 * (3 + 2 * e.toNat)) ho2
              have huvW := bytesOf_i64_getD_rd64Bs hordBo (k := 2 + 2 * e.toNat) (by omega)
              have hekW := bytesOf_i64_getD_rd64Bs hordBo (k := 3 + 2 * e.toNat) (by omega)
              generalize hguv : rd64Bv64 ordBytes ((2#64 + 2#64 * e) * 8#64).toNat = uvBv
              generalize hgek : rd64Bv64 ordBytes ((3#64 + 2#64 * e) * 8#64).toNat = ekBv
              rw [hguv] at huvR; rw [hgek] at hekR; clear hguv hgek hobMemE Ro'
              have huvEq : uvBv = ordWs.getD (2 + 2 * e.toNat) 0#64 := huvR.trans huvW
              have hekEq : ekBv = ordWs.getD (3 + 2 * e.toNat) 0#64 := hekR.trans hekW
              have hret0E := hret0_carved tmpE mlE htmpELen hmE
            fsteps_nogrp
            all_goals ftactic => try exact hret0E
            ftactic =>
              rename_i pk0 hpk0 hpk0L _ _ pk1 hpk1 hpk1L _ _ pk2 hpk2 hpk2L _ _ pk3 hpk3 hpk3L
                _ _ pk4 hpk4 hpk4L _ _ pk5 hpk5 hpk5L _ mS pk6 hpk6 hpk6L hmS
              have heuLt : (uvBv &&& 0xFFFFFFFF#64).toNat < nVars := by
                have : ¬ (nvAndSort &&& 0xFFFFFFFF#64).toNat ≤ (uvBv &&& 0xFFFFFFFF#64).toNat := by
                  assumption
                omega
              have hevLt : (uvBv >>> (32 : BitVec 64)).toNat < nVars := by
                have : ¬ (nvAndSort &&& 0xFFFFFFFF#64).toNat ≤
                    (uvBv >>> (32 : BitVec 64)).toNat := by assumption
                omega
              have hekLo := bv64_toInt_gt_neg52' (by assumption)
              have hekHi := bv64_toInt_lt_pos52' (by assumption)
              let hypWs : List (BitVec 64) :=
                [768#64, (uvBv &&& 0xFFFFFFFF#64) + 1#64, 1#64,
                 (uvBv >>> (32 : BitVec 64)) + 1#64, -1#64, 0#64, -ekBv]
              have hpk6Eq : pk6 = hypWs := by
                have hlen7 : pk6.length = 7 := by
                  rw [hpk6L, hpk5L, hpk4L, hpk3L, hpk2L, hpk1L, hpk0L, htmpELen]
                apply List.ext_getElem (by simp [hlen7, hypWs])
                intro idx hi1 _
                have hi7 : idx < 7 := by omega
                rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨
                    idx = 4 ∨ idx = 5 ∨ idx = 6) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [hpk6, hpk5, hpk4, hpk3, hpk2, hpk1, hpk0, hypWs]
              rw [hpk6Eq] at hmS
              have hhypBytes : (bytes scratchPtr (bytesOf (t := i64) hypWs) ⋆
                  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
                    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
                    bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
                    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                    region (scratchPtr + 56#64) 8 ⋆
                    region (scratchPtr + 64#64) (8 * (nVars + 1) + 1024) ⋆ R)) mS := by
                have hba : array (t := i64) scratchPtr hypWs =
                    bytes scratchPtr (bytesOf (t := i64) hypWs) := by
                  rw [← array64_eq_array]
                  exact RegionBytes.array64_eq_bytes scratchPtr hypWs (by simp [hypWs])
                rw [← hba]; framecalc using hmS
              obtain ⟨hhLen56, hhntLt, hhLenEq, hhDec⟩ :=
                ord_tmp_hyp_decode (eu := uvBv &&& 0xFFFFFFFF#64)
                  (ev := uvBv >>> (32 : BitVec 64)) (ek := ekBv)
                  (by omega) (by omega) hekLo hekHi
              have hnv1Bv : ((nvAndSort &&& 0xFFFFFFFF#64) + 1#64).toNat = nVars + 1 := by
                rw [bv64_toNat_add_one (by omega), hnvBv]
              have hp1 := bv64_pack32_toNat (a := (nvAndSort &&& 0xFFFFFFFF#64) + 1#64)
                (b := nvAndSort >>> (32 : BitVec 64)) (by omega) (by omega)
              have hmJ : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
                  bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
                  bytes vmapPtr vmapBytes ⋆ bytes scratchPtr (bytesOf (t := i64) hypWs) ⋆
                  array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                  region (scratchPtr + 64#64) (8 * (nVars + 1) + 1024) ⋆
                  (bytes ordPtr ordBytes ⋆ region (scratchPtr + 56#64) 8 ⋆ R)) mS := by
                framecalc using hhypBytes
              refine wp_justify_lfk_hyp_at hJust hprob hwf htyp hcert hcdag hnpn hcs hstepAt
                hconclLt hftLen hsoffEq
                (by change (((nvAndSort &&& 0xFFFFFFFF#64) + 1#64) |||
                      ((nvAndSort >>> (32 : BitVec 64)) <<< (32 : BitVec 64))).toNat % 2 ^ 32 = _
                    rw [hp1.1, hnv1Bv])
                (by change (((nvAndSort &&& 0xFFFFFFFF#64) + 1#64) |||
                      ((nvAndSort >>> (32 : BitVec 64)) <<< (32 : BitVec 64))).toNat / 2 ^ 32 = _
                    rw [hp1.2, hasBv])
                (by omega) (by omega) hasLe (by omega) (by omega) (by omega) hhLenEq hhntLt
                hhDec hvmapOk hmJ fun rc mlJ h01 hmJ' hokJ => ?_
              have hba' : bytes scratchPtr (bytesOf (t := i64) hypWs) =
                  array (t := i64) scratchPtr hypWs := by
                rw [← array64_eq_array]
                exact (RegionBytes.array64_eq_bytes scratchPtr hypWs (by simp [hypWs])).symm
              have hmE' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
                  bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
                  bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
                  array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
                  array (t := i64) scratchPtr hypWs ⋆ region (scratchPtr + 56#64) 8 ⋆
                  region (scratchPtr + 64#64) (8 * (nVars + 1) + 1024) ⋆ R) mlJ := by
                rw [hba'] at hmJ'; framecalc using hmJ'
              refine wp_let_cmp_eq_imm_ret0 (hret0_carved hypWs mlJ rfl hmE') fun hrcNe => ?_
              have hrc1 : rc = 1#64 := h01.resolve_left hrcNe
              sym =>
                fsteps_nogrp
                · tactic =>
                    have hen := bv64_toNat_add_one (x := e) (by omega)
                    change nEdges - (e + 1#64).toNat < nEdges - e.toNat; omega
                · tactic =>
                    have hen := bv64_toNat_add_one (x := e) (by omega)
                    refine ⟨by change (e + 1#64).toNat ≤ nEdges; omega, ⟨hypWs, rfl, hmE'⟩,
                      fun M hM hF hnc i hi => ?_⟩
                    have hi' : i < e.toNat + 1 := by change i < (e + 1#64).toNat at hi; omega
                    by_cases hie : i = e.toNat
                    · subst hie
                      have hhypH := hokJ hrc1 M hM hF hnc
                      have heuEq : (uvBv &&& 0xFFFFFFFF#64).toNat =
                          (ordWs.getD (2 + 2 * e.toNat) 0#64).toNat % 2 ^ 32 := by
                        rw [bv64_and_u32_toNat, huvEq]
                      have hevEq : (uvBv >>> (32 : BitVec 64)).toNat =
                          (ordWs.getD (2 + 2 * e.toNat) 0#64).toNat / 2 ^ 32 := by
                        rw [bv64_shr32_toNat, huvEq]
                      dsimp only at hhypH ⊢
                      rw [← hekEq, ← heuEq, ← hevEq]
                      change if arithSort = 0 then _ else _ at hhypH
                      by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hhypH ⊢
                      · refine ord_edge_of_lfk_hyp_int (u := (uvBv &&& 0xFFFFFFFF#64).toNat)
                          (v := (uvBv >>> (32 : BitVec 64)).toNat) (k := ekBv.toInt) ?_ ?_ ?_ hhypH
                        · unfold mkLfkIntCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl
                        · unfold mkLfkIntCtx mkOrdIntCtx
                          rw [rarrayOfFn_get _ (by omega), rarrayOfFn_get _ (by omega)]
                          rfl
                        · unfold mkLfkIntCtx mkOrdIntCtx
                          rw [rarrayOfFn_get _ (by omega), rarrayOfFn_get _ (by omega)]
                          rfl
                      · letI : RealField M.R := M.realField
                        refine ord_edge_of_lfk_hyp_real (u := (uvBv &&& 0xFFFFFFFF#64).toNat)
                          (v := (uvBv >>> (32 : BitVec 64)).toNat) (k := ekBv.toInt) ?_ ?_ ?_ hhypH
                        · unfold mkLfkRealCtx; rw [rarrayOfFn_get _ (Nat.zero_le _)]; rfl
                        · unfold mkLfkRealCtx mkOrdRealCtx
                          rw [rarrayOfFn_get _ (by omega), rarrayOfFn_get _ (by omega)]
                          rfl
                        · unfold mkLfkRealCtx mkOrdRealCtx
                          rw [rarrayOfFn_get _ (by omega), rarrayOfFn_get _ (by omega)]
                          rfl
                    · exact hEdgesOk M hM hF hnc i (by omega)
      · tactic =>
          have heEq : e.toNat = nEdges := by omega
          have hr := ord_scratch_to_region (m := mlE) hnvLe htmpELen (by framecalc using hmE)
          simp only [wp]
          refine hQ 1#64 mlE (Or.inr rfl) (by framecalc using hr) fun _ M hM hF hnc => ?_
          have hall := hEdgesOk M hM hF hnc
          rw [heEq] at hall
          dsimp only at hall ⊢
          change if arithSort = 0 then _ else _
          by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hall ⊢
          · refine orderHypsHold_of_forall _ ordWs nEdges 2 fun i hi => ?_
            have h1 := hall i hi
            rwa [show 2 + 2 * i + 1 = 3 + 2 * i by omega]
          · letI : RealField M.R := M.realField
            refine orderHypsHold_of_forall _ ordWs nEdges 2 fun i hi => ?_
            have h1 := hall i hi
            rwa [show 2 + 2 * i + 1 = 3 + 2 * i by omega]

/-! ## 3. `sc_check_sub_lfk_wp` -/

private theorem lfk_route_ok {opc flags : UInt16}
    (ho : opc.toNat = 0x0084) :
    (flags.toNat = 0 → routeAuxSubKind opc flags = some .lfk1) ∧
    (flags.toNat = 1 → routeAuxSubKind opc flags = some .ord1) := by
  have ho' : opc = 0x0084 := u16_eq_of_toNat (by simpa using ho)
  subst ho'
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have hf' : flags = 0 := u16_eq_of_toNat (by simpa using hf); subst hf'; rfl
  · have hf' : flags = 1 := u16_eq_of_toNat (by simpa using hf); subst hf'; rfl

theorem wp_lfk_check_bytes_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    {pPtr pLen cPtr cLen wPtr wLen : BitVec 64} {pb cb wb : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes pPtr pb ⋆ bytes cPtr cb ⋆ bytes wPtr wb ⋆ R) m)
    (hpl : pLen.toNat = pb.length) (hcl : cLen.toNat = cb.length) (hwl : wLen.toNat = wb.length)
    (hp60 : pb.length < 2 ^ 60) (hc60 : cb.length < 2 ^ 60) (hw60 : wb.length < 2 ^ 60)
    (hk : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes pPtr pb ⋆ bytes cPtr cb ⋆ bytes wPtr wb' ⋆ R) m' →
      (rc = 1#64 → ∃ pws : List (BitVec 64), bytes64 pws = pb ∧ Spec.LfkUnsatWitness pws) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "lfk_check_bytes"
      (Arg.var pPtr, Arg.var pLen, Arg.var cPtr, Arg.var cLen, Arg.var wPtr, Arg.var wLen, ()) k)
      m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hLfk (pPtr, pLen, cPtr, cLen, wPtr, wLen, ()) m _ X
      ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hp60, hc60, hw60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_order_check_bytes_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hOrd : Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec)
    {pPtr pLen wPtr wLen : BitVec 64} {pb wb : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes pPtr pb ⋆ bytes wPtr wb ⋆ R) m)
    (hpl : pLen.toNat = pb.length) (hwl : wLen.toNat = wb.length)
    (hp60 : pb.length < 2 ^ 60) (hw60 : wb.length < 2 ^ 60)
    (hk : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64), wb'.length = wb.length →
      (bytes pPtr pb ⋆ bytes wPtr wb' ⋆ R) m' →
      (rc = 1#64 → ∃ pws : List (BitVec 64), bytes64 pws = pb ∧ Spec.OrderUnsatWitness pws) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "order_check_unsat_bytes"
      (Arg.var pPtr, Arg.var pLen, Arg.imm 0, Arg.imm 0, Arg.var wPtr, Arg.var wLen, ()) k) m := by
  simp only [wp]
  have hm' : (bytes pPtr pb ⋆ bytes 0#64 [] ⋆ bytes wPtr wb ⋆ R) m := by
    rw [bytes_nil]; framecalc using hm
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hOrd (pPtr, pLen, 0#64, 0#64, wPtr, wLen, ()) m _ X
      ⟨pb, [], wb, R, hm', hpl, rfl, hwl, hp60, by decide, hw60, fun rc wb' m' hlen hm1 hok => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  rw [bytes_nil] at hm1
  exact hk rc wb' m' hlen (by framecalc using hm1) hok

theorem wp_validate_vmap_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hVmap : Γ.Has "sc_validate_vmap" scValidateVmapSpec)
    {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {probPtr vmapPtr nVars startIdx arithSort : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ bytes vmapPtr vmapBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hnvLe : nVars.toNat ≤ 4097) (hstLe : startIdx.toNat ≤ nVars.toNat)
    (hasLe : arithSort.toNat ≤ 1)
    (hvmLen : vmapBytes.length = 4 * (1 + nVars.toNat))
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ∀ v, startIdx.toNat ≤ v → v < nVars.toNat →
        let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
        vt < prob.nodes.size ∧
        ∃ vn, prob.nodes[vt]? = some vn ∧
        ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
          ArithSortKindOk arithSort.toNat vsr.kind) →
      wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_validate_vmap"
      (Arg.var probPtr, Arg.var vmapPtr, Arg.var nVars, Arg.imm startIdx, Arg.var arithSort, ())
      k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hVmap (probPtr, vmapPtr, nVars, startIdx, arithSort, ()) m _ X
      ⟨prob, probBytes, vmapBytes, R, hm, hprob, hwf, hnvLe, hstLe, hasLe, hvmLen, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_check_ord_edges_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hOrdE : Γ.Has "sc_check_ord_edges" scCheckOrdEdgesSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes ordBytes vmapBytes : List UInt8}
    {factTerms : List (BitVec 32)} {ordWs : List (BitVec 64)}
    {stepIdx : Nat} {step : DecodedStep} {R : Mem 64 → Prop}
    {soff ordPtr vmapPtr nvAndSort scratchPtr : BitVec 64} {nVars arithSort : Nat}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hcs : st.curStep.toNat = stepIdx) (hstepAt : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hnvEq : nvAndSort.toNat % 2 ^ 32 = nVars) (hasEq : nvAndSort.toNat / 2 ^ 32 = arithSort)
    (hnvPos : 0 < nVars) (hnvLe : nVars ≤ 4096) (hasLe : arithSort ≤ 1)
    (hvmLen : vmapBytes.length = 4 * (2 + nVars))
    (hordBo : bytesOf (t := i64) ordWs = ordBytes)
    (hordLen : ordWs.length = 2 + 2 * (ordWs.getD 1 0#64).toNat)
    (hneLe : (ordWs.getD 1 0#64).toNat ≤ 0x4000000)
    (hvmapOk : ∀ v, 1 ≤ v → v < nVars + 1 →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk arithSort vsr.kind)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region scratchPtr (8 * (nVars + 1) + 1088) ⋆ R) m)
    (hk : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes ordPtr ordBytes ⋆ bytes vmapPtr vmapBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region scratchPtr (8 * (nVars + 1) + 1088) ⋆ R) m' →
      (rc = 1#64 →
        let vmap := vmapListFromBytes vmapBytes (nVars + 1)
        let nEdges := (ordWs.getD 1 0#64).toNat
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.orderHypsHold (mkOrdIntCtx prob M (defaultVarEnv M) vmap nVars)
              (Linarith.decodeEdges ordWs 2 nEdges)
          else
            Linarith.orderHypsHold (mkOrdRealCtx prob M (defaultVarEnv M) vmap nVars)
              (Linarith.decodeEdges ordWs 2 nEdges)) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_check_ord_edges"
      (Arg.var st.workPtr, Arg.var soff, Arg.var ordPtr, Arg.var vmapPtr,
       Arg.var nvAndSort, Arg.var scratchPtr, ()) k) m := by
  simp only [wp]
  refine ⟨fun r m' => wp Γ Q X (k r) m', X,
    hOrdE (st.workPtr, soff, ordPtr, vmapPtr, nvAndSort, scratchPtr, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, ordBytes, vmapBytes, factTerms, ordWs,
       stepIdx, step, R, rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcs, hstepAt, hconclLt,
       hftLen, hsoffEq, by rw [hnvEq]; exact hnvPos, by rw [hnvEq]; exact hnvLe,
       by rw [hasEq]; exact hasLe, by rw [hnvEq]; exact hvmLen, hordBo, hordLen, hneLe,
       by rw [hnvEq, hasEq]; exact hvmapOk, by rw [hnvEq]; exact hm,
       fun rc m' h01 hm' hok => ?_⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  rw [hnvEq] at hm' hok; rw [hasEq] at hok
  exact hk rc m' h01 hm' hok

private theorem bytes_split_prefix_aux_two {p : BitVec 64} {bs : List UInt8}
    {auxOff aOff aLen bOff bLen : Nat}
    (ha : aOff + aLen ≤ bs.length - auxOff) (hb : bOff + bLen ≤ bs.length - auxOff)
    (hdisj : aOff + aLen ≤ bOff ∨ bOff + bLen ≤ aOff)
    (haux : auxOff ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      bytes p bs =
        (bytes p (bs.take auxOff) ⋆
          bytes (p + BitVec.ofNat 64 (auxOff + aOff)) (sliceBytes bs (auxOff + aOff) aLen) ⋆
          bytes (p + BitVec.ofNat 64 (auxOff + bOff))
            (sliceBytes bs (auxOff + bOff) bLen) ⋆ F) := by
  have h1 := bytes_split_sliceBytes p bs 0 auxOff (by omega) hfit
  have h1' : bytes p bs = (bytes p (bs.take auxOff) ⋆
      bytes (p + BitVec.ofNat 64 auxOff) (bs.drop auxOff)) := by
    rw [h1, BitVec.add_zero, List.take_zero, bytes_nil]
    have htake0 : sliceBytes bs 0 auxOff = bs.take auxOff := by simp [sliceBytes]
    rw [htake0, Nat.zero_add]
    funext m; apply propext
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
  have hdLen : (bs.drop auxOff).length = bs.length - auxOff := List.length_drop
  obtain ⟨F0, h2⟩ := bytes_split_two_disjoint (p + BitVec.ofNat 64 auxOff) (bs.drop auxOff)
    aOff aLen bOff bLen (by omega) (by omega) hdisj (by omega)
  have hpa : p + BitVec.ofNat 64 auxOff + BitVec.ofNat 64 aOff =
      p + BitVec.ofNat 64 (auxOff + aOff) := ptr_add_ofNat_assoc p auxOff aOff
  have hpb : p + BitVec.ofNat 64 auxOff + BitVec.ofNat 64 bOff =
      p + BitVec.ofNat 64 (auxOff + bOff) := ptr_add_ofNat_assoc p auxOff bOff
  have hsa : sliceBytes (bs.drop auxOff) aOff aLen = sliceBytes bs (auxOff + aOff) aLen := by
    simp [sliceBytes, List.drop_drop]
  have hsb : sliceBytes (bs.drop auxOff) bOff bLen = sliceBytes bs (auxOff + bOff) bLen := by
    simp [sliceBytes, List.drop_drop]
  rw [hpa, hpb, hsa, hsb] at h2
  refine ⟨F0, ?_⟩
  funext m; apply propext; rw [h1', h2]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem linHyp_decodeTerms_eq {ws : List (BitVec 64)} {bs : List UInt8}
    (hbo : bytes64 ws = bs) {off : Nat} :
    ∀ (nt j : Nat), off + 1 + 2 * (j + nt) ≤ ws.length →
      Linarith.decodeTerms ws (off + 1 + 2 * j) nt =
        ((List.range nt).map fun i =>
          { var := (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + nt))))
              (8 * (1 + 2 * (j + i)))).toNat
            coeff := (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + nt))))
              (8 * (2 + 2 * (j + i)))).toBitVec.toInt })
  | 0, _, _ => rfl
  | nt + 1, j, hle => by
    unfold Linarith.decodeTerms
    have hrange : List.range (nt + 1) = 0 :: (List.range nt).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.map_map]
    have hbo' : bytesOf (t := i64) ws = bs := hbo
    have hvar : (ws.getD (off + 1 + 2 * j) 0#64).toNat =
        (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (1 + 2 * (j + 0)))).toNat := by
      simp only [Nat.add_zero]
      rw [rd64Bs_sliceBytes_eq (by omega),
        show 8 * off + 8 * (1 + 2 * j) = 8 * (off + 1 + 2 * j) by omega]
      exact (congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs hbo' (by omega))).symm
    have hcoef : (ws.getD (off + 1 + 2 * j + 1) 0#64).toInt =
        (rd64Bs (sliceBytes bs (8 * off) (8 * (1 + 2 * (j + (nt + 1)))))
          (8 * (2 + 2 * (j + 0)))).toBitVec.toInt := by
      simp only [Nat.add_zero]
      rw [rd64Bs_sliceBytes_eq (by omega),
        show 8 * off + 8 * (2 + 2 * j) = 8 * (off + 1 + 2 * j + 1) by omega]
      exact (congrArg BitVec.toInt (bytesOf_i64_getD_rd64Bs hbo' (by omega))).symm
    dsimp only
    rw [List.cons.injEq]
    constructor
    · simp only [hvar, hcoef]
    · have ih := linHyp_decodeTerms_eq hbo (off := off) nt (j + 1) (by omega)
      rw [show j + 1 + nt = j + (nt + 1) by omega] at ih
      rw [show off + 1 + 2 * j + 2 = off + 1 + 2 * (j + 1) by omega, ih]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      rw [show j + 1 + i = j + (i + 1) by omega]

private def lfkHeadEq (hs : List (Nat × Nat)) (off : Nat) : Prop :=
  match hs with | [] => True | (p, _) :: _ => p = off

private theorem lfk_decodeHyps_of_loop {pws : List (BitVec 64)} {lpBytes : List UInt8}
    (hbo : bytes64 pws = lpBytes)
    (hs : List (Nat × Nat)) :
    ∀ (off : Nat),
      (∀ (idx : Nat) (p nt : Nat), hs[idx]? = some (p, nt) →
        p < pws.length ∧ nt < 2 ^ 24 ∧ nt = (pws.getD p 0#64).toNat / 256 ∧
        p + 1 + 2 * nt ≤ pws.length ∧
        ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k) →
      lfkHeadEq hs off →
      (∀ idx, idx + 1 < hs.length →
        match hs[idx]?, hs[idx + 1]? with
        | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
        | _, _ => True) →
      let endOff := match hs.getLast? with | none => off | some (p, nt) => p + 1 + 2 * nt
      ∃ (hyps : List Linarith.LinHyp),
        Linarith.decodeHyps pws hs.length off = some (hyps, endOff) ∧
        hyps.length = hs.length ∧
        ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
          hs[idx]? = some (p, nt) → hyps[idx]? = some h →
          linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h := by
  induction hs with
  | nil =>
    intro off _ _ _
    exact ⟨[], rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons hd tl ih =>
    intro off hall hhd hchain
    rcases hd with ⟨p, nt⟩
    dsimp only [lfkHeadEq] at hhd; subst hhd
    obtain ⟨hpLt, hntLt, hntEq, hfit, hk, hkDec⟩ := hall 0 p nt rfl
    have hntMod : ((pws.getD p 0#64).toNat / 256) % 2 ^ 24 = nt := by
      rw [← hntEq, Nat.mod_eq_of_lt hntLt]
    have htl_hd : lfkHeadEq tl (p + 1 + 2 * nt) := by
      cases tl with
      | nil => trivial
      | cons hd2 _ => exact hchain 0 (by simp)
    obtain ⟨rest, hdecR, hlenR, hmemR⟩ := ih (p + 1 + 2 * nt)
      (fun idx p' nt' hget => hall (idx + 1) p' nt' hget) htl_hd
      (fun idx hidx => hchain (idx + 1) (by simp at hidx ⊢; omega))
    have hdec := lfk_decodeHyps_step hpLt hkDec (by rw [hntMod]; exact hfit)
      (by rw [hntMod]; exact hdecR)
    have hend : (match ((p, nt) :: tl).getLast? with
        | none => p | some (p', nt') => p' + 1 + 2 * nt') =
        (match tl.getLast? with
        | none => p + 1 + 2 * nt | some (p', nt') => p' + 1 + 2 * nt') := by
      cases tl <;> rfl
    rw [hend]
    refine ⟨⟨hk, Linarith.decodeTerms pws (p + 1) nt⟩ :: rest, ?_, by simp [hlenR], ?_⟩
    · simpa only [List.length_cons, hntMod] using hdec
    · intro idx p' nt' h' hget1 hget2
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget1 hget2
        obtain ⟨rfl, rfl⟩ := hget1; subst hget2
        have hbo' : bytesOf (t := i64) pws = lpBytes := hbo
        have hrd0 : (rd64Bs (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) 0).toNat =
            (pws.getD p 0#64).toNat := by
          rw [rd64Bs_sliceBytes_eq (by omega), Nat.add_zero]
          exact congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs hbo' hpLt)
        unfold linHypFromBytes
        simp only [hrd0, hkDec, hntMod]
        congr 1; congr 1
        have hdt := linHyp_decodeTerms_eq hbo (off := p) nt 0 (by omega)
        simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hdt.symm
      | succ idx' =>
        exact hmemR idx' p' nt' h' hget1 hget2

private theorem hypsHold_of_forall_idx {α : Type} [Lean.Grind.IntModule α] [LE α] [LT α]
    (ctx : Lean.Grind.Linarith.Context α) :
    ∀ (hs : List Linarith.LinHyp),
      (∀ (idx : Nat) (h : Linarith.LinHyp), hs[idx]? = some h → h.holds ctx) →
      Linarith.hypsHold ctx hs
  | [], _ => trivial
  | h :: rest, hall =>
    ⟨hall 0 h rfl, hypsHold_of_forall_idx ctx rest fun idx h' hg =>
      hall (idx + 1) h' (by simpa using hg)⟩

private theorem lfk_hyp_step_holds {prob : SundanceProb} {vmapBytes : List UInt8}
    {nVars arithSort stepIdx : Nat} {concl : TermId} {factTerms : List (BitVec 32)}
    {pws : List (BitVec 64)} {lpBytes : List UInt8} {hs : List (Nat × Nat)}
    {endOff : Nat} {hyps : List Linarith.LinHyp}
    (hwit : Spec.LfkUnsatWitness pws)
    (hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32)
    (hdec : Linarith.decodeHyps pws hs.length 2 = some (hyps, endOff))
    (hlen : hyps.length = hs.length)
    (hlink : ∀ (idx p nt : Nat) (h : Linarith.LinHyp),
      hs[idx]? = some (p, nt) → hyps[idx]? = some h →
      linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h)
    (hjust : ∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.LinHyp.holds
              (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h
          else
            Linarith.LinHyp.holds
              (mkLfkRealCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h) :
    ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      evalBoolNode (probToDag prob) M (defaultVarEnv M) concl := by
  intro M hM hF
  exact Classical.byContradiction fun hnc => by
    rw [hnhEq] at hdec
    by_cases has0 : arithSort = 0
    · refine subLfk_int_sound pws
        (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars)
        hyps endOff hwit hdec (hypsHold_of_forall_idx _ hyps fun idx h hg => ?_)
      have hidxLt : idx < hs.length := by
        have : idx < hyps.length := by
          cases Nat.lt_or_ge idx hyps.length with
          | inl hlt => exact hlt
          | inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
        omega
      obtain ⟨⟨p, nt⟩, hget⟩ : ∃ x, hs[idx]? = some x :=
        ⟨hs[idx]'hidxLt, List.getElem?_eq_getElem hidxLt⟩
      obtain ⟨h', hh', hhold⟩ := hjust idx p nt hget
      have heq := hlink idx p nt h hget hg
      rw [heq, Option.some.injEq] at hh'; subst hh'
      have hh := hhold M hM hF hnc
      simpa only [has0, ↓reduceIte] using hh
    · letI : RealField M.R := M.realField
      refine subLfk_real_sound pws
        (mkLfkRealCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars)
        hyps endOff hwit hdec (hypsHold_of_forall_idx _ hyps fun idx h hg => ?_)
      have hidxLt : idx < hs.length := by
        have : idx < hyps.length := by
          cases Nat.lt_or_ge idx hyps.length with
          | inl hlt => exact hlt
          | inr hge => rw [List.getElem?_eq_none hge] at hg; cases hg
        omega
      obtain ⟨⟨p, nt⟩, hget⟩ : ∃ x, hs[idx]? = some x :=
        ⟨hs[idx]'hidxLt, List.getElem?_eq_getElem hidxLt⟩
      obtain ⟨h', hh', hhold⟩ := hjust idx p nt hget
      have heq := hlink idx p nt h hget hg
      rw [heq, Option.some.injEq] at hh'; subst hh'
      have hh := hhold M hM hF hnc
      simpa only [has0, ↓reduceIte] using hh

private def lfkHypStart (hs : List (Nat × Nat)) (posW : Nat) : Prop :=
  match hs with | [] => posW = 2 | (p, _) :: _ => p = 2

private def SubLfkHypLoopInv (st : SundanceStateView) (prob : SundanceProb) (cert : SundanceCert)
    (probBytes certBytes vmapBytes lpBytes : List UInt8) (factTerms : List (BitVec 32))
    (stepIdx : Nat) (concl : TermId) (vmapPtr lpPtr : BitVec 64)
    (nVars arithSort nHyps plenW : Nat) (F : Mem 64 → Prop)
    (s : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (posW, hi, ()) := s
  hi.toNat ≤ nHyps ∧ posW.toNat ≤ plenW ∧
  (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
    bytes lpPtr lpBytes ⋆ bytes vmapPtr vmapBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ F) ml ∧
  ∃ hs : List (Nat × Nat), hs.length = hi.toNat ∧
    (match hs with | [] => posW.toNat = 2 | (p, _) :: _ => p = 2) ∧
    (match hs.getLast? with
      | none => posW.toNat = 2 | some (p, nt) => posW.toNat = p + 1 + 2 * nt) ∧
    (∀ idx, idx + 1 < hs.length →
      match hs[idx]?, hs[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) ∧
    (∀ (idx p nt : Nat), hs[idx]? = some (p, nt) →
      p < plenW ∧ nt < 2 ^ 24 ∧
      nt = (rd64Bs lpBytes (8 * p)).toNat / 256 ∧
      p + 1 + 2 * nt ≤ plenW ∧
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.LinHyp.holds
              (mkLfkIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h
          else
            Linarith.LinHyp.holds
              (mkLfkRealCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes nVars) nVars) h)

theorem lfk_hyp_list_snoc {hs : List (Nat × Nat)} {posW nt : Nat}
    (h1 : match hs with | [] => posW = 2 | (p, _) :: _ => p = 2)
    (h2 : match hs.getLast? with | none => posW = 2 | some (p, nt') => posW = p + 1 + 2 * nt')
    (h3 : ∀ idx, idx + 1 < hs.length →
      match hs[idx]?, hs[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) :
    (match hs ++ [(posW, nt)] with | [] => posW + 1 + 2 * nt = 2 | (p, _) :: _ => p = 2) ∧
    (match (hs ++ [(posW, nt)]).getLast? with
      | none => posW + 1 + 2 * nt = 2
      | some (p, nt') => posW + 1 + 2 * nt = p + 1 + 2 * nt') ∧
    (∀ idx, idx + 1 < (hs ++ [(posW, nt)]).length →
      match (hs ++ [(posW, nt)])[idx]?, (hs ++ [(posW, nt)])[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs with
    | nil => exact h1
    | cons hd tl => exact h1
  · simp
  · intro idx hidx
    rw [List.length_append, List.length_singleton] at hidx
    by_cases hlt : idx + 1 < hs.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]
      exact h3 idx hlt
    · have heq : idx + 1 = hs.length := by omega
      have hlast : hs[idx]? = hs.getLast? := by
        rw [List.getLast?_eq_getElem?, show hs.length - 1 = idx by omega]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
        show idx + 1 - hs.length = 0 by omega, List.getElem?_cons_zero, hlast]
      cases hgl : hs.getLast? with
      | none => trivial
      | some pr => rw [hgl] at h2; exact h2

theorem subLfk_hyp_decode_from_just {lpBytes : List UInt8} {p nt plenW : Nat}
    (hpLen : lpBytes.length = 8 * plenW) (hpLt : p < plenW)
    (hntLt : nt < 2 ^ 24) (hntEq : nt = (rd64Bs lpBytes (8 * p)).toNat / 256)
    (hfit : p + 1 + 2 * nt ≤ plenW)
    (hkindLt : (rd64Bs lpBytes (8 * p)).toNat % 256 ≤ 2) :
    let hBytes := sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))
    ∃ h, linHypFromBytes hBytes = some h ∧
      hBytes.length = 8 * (1 + 2 * nt) ∧
      (rd64Bs hBytes 0).toNat / 256 = nt := by
  intro hBytes
  have hbl : hBytes.length = 8 * (1 + 2 * nt) := by
    simp only [hBytes, sliceBytes, List.length_take, List.length_drop, hpLen]; omega
  have hrd0 : rd64Bs hBytes 0 = rd64Bs lpBytes (8 * p) := by
    dsimp only [hBytes]; rw [rd64Bs_sliceBytes_eq (by omega), Nat.add_zero]
  have hdecK : ∃ k, Linarith.decodeKind ((rd64Bs hBytes 0).toNat % 256) = some k := by
    rw [hrd0]
    rcases (by omega : (rd64Bs lpBytes (8 * p)).toNat % 256 = 0 ∨
      (rd64Bs lpBytes (8 * p)).toNat % 256 = 1 ∨
      (rd64Bs lpBytes (8 * p)).toNat % 256 = 2) with h0 | h1 | h2
    · exact ⟨.le, by simp [Linarith.decodeKind, h0]⟩
    · exact ⟨.lt, by simp [Linarith.decodeKind, h1]⟩
    · exact ⟨.eq, by simp [Linarith.decodeKind, h2]⟩
  obtain ⟨k, hk⟩ := hdecK
  unfold linHypFromBytes
  simp only [hk]
  exact ⟨_, rfl, hbl, by rw [hrd0]; exact hntEq.symm⟩

theorem wp_check_prob_typed_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    {prob : SundanceProb} {probBytes : List UInt8} {probPtr upto : BitVec 64}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes probPtr probBytes ⋆ R) m)
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hupto : upto.toNat = prob.nodes.size)
    (hk : ∀ rc : BitVec 64, (rc = 0#64 ∨ rc = 1#64) →
      (rc = 1#64 → ProbTyped prob) → wp Γ Q X (k (rc, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "sc_check_prob_typed"
      (Arg.var probPtr, Arg.var upto, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hTyped (probPtr, upto, ()) m _ X
      ⟨prob, probBytes, R, hm, hprob, hwf, fun rc h01 hok =>
        hk rc h01 fun h1 => by have := hok h1; rwa [hupto] at this⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem wp_let_cmp_ugt_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hle : a.toNat ≤ b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var a, Arg.var b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

theorem wp_let_sub_ugt_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hle : c.toNat ≤ (a - b).toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.sub i64) (Arg.var a, Arg.var b, ())) fun ⟨d, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var c, Arg.var d, ()))
        fun ⟨r, ⟨⟩⟩ => .jnz (Arg.var r) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hle (by bv_omega)

theorem wp_let_and_ne0_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a mask : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hz : a &&& mask = 0#64 → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm mask, ())) fun ⟨d, ⟨⟩⟩ =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var d, Arg.imm 0, ()))
        fun ⟨r, ⟨⟩⟩ => .jnz (Arg.var r) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hz (by assumption)

theorem wp_let_cmp_ult_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hge : b.toNat ≤ a.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hge (by bv_omega)

theorem wp_let_add2 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun d =>
      .let_ (Op.mk (.add i64) (Arg.var d.fst, Arg.var c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem region_to_bytes_ex {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) :
    ∃ bs : List UInt8, bs.length = n ∧ (bytes a bs ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨ml, mr, hun, hdisj, ⟨bs, hlen, hb⟩, hr⟩
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hun, hdisj, hb.symm, hr⟩⟩

theorem bytes_to_region_len {a : BitVec 64} {bs : List UInt8} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = n) (hm : (bytes a bs ⋆ R) m) :
    (region a n ⋆ R) m := by
  subst hlen; exact sep_mono (fun _ => bytes_to_region) hm

theorem bv64_add_toNat_eq {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bv64_sub_toNat_eq {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt; rw [BitVec.toNat_sub]; omega

theorem bv64_mul_toNat_eq {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem bv64_ne0_toNat_pos {a : BitVec 64} (h : a ≠ 0#64) : 0 < a.toNat := by
  cases Nat.eq_zero_or_pos a.toNat with
  | inl h0 => exact absurd (BitVec.eq_of_toNat_eq h0) h
  | inr hp => exact hp

theorem bv64_and7_eq0_mod8 {a : BitVec 64} (h : a &&& 7#64 = 0#64) : a.toNat % 8 = 0 := by
  have h1 : (a &&& 7#64).toNat = a.toNat % 8 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]; exact Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [← h1, h]; rfl

private theorem vmapOk_toNat_iff {prob : SundanceProb} {vmapBytes : List UInt8}
    {nv : Nat} {asBv : BitVec 64}
    (hv : ∀ v, 1 ≤ v → v < nv →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧ ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk asBv.toNat vsr.kind) :
    ∀ v, 1 ≤ v → v < nv →
      let vt := (rd32Bs vmapBytes (4 * (1 + v))).toNat
      vt < prob.nodes.size ∧ ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        ArithSortKindOk asBv.toNat vsr.kind :=
  hv

private theorem lfk_loop_mem_split {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {auxBase lpOff vmapOff : BitVec 64} {auxOff lpLen vmapLen : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hlpEnd : auxOff + lpOff.toNat + lpLen ≤ certBytes.length)
    (hvmEnd : auxOff + vmapOff.toNat + vmapLen ≤ certBytes.length)
    (hdisj : lpOff.toNat + lpLen ≤ vmapOff.toNat)
    (h60 : certBytes.length < 2 ^ 60)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem) :
    ∃ Floop : Mem 64 → Prop,
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take auxOff) ⋆
        bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + vmapOff)
          (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Floop) mem ∧
      ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take auxOff) ⋆
        bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + vmapOff)
          (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Floop) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
  have hlpPtr := bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  have hvmPtr := bv64_add_ofNat2_fast st.certPtr auxBase vmapOff habEq rfl (by omega)
  obtain ⟨Fcert, hsp⟩ := bytes_split_prefix_aux_two (p := st.certPtr) (bs := certBytes)
    (auxOff := auxOff) (aOff := lpOff.toNat) (aLen := lpLen)
    (bOff := vmapOff.toNat) (bLen := vmapLen)
    (by omega) (by omega) (Or.inl hdisj) (by omega) (by omega)
  refine ⟨array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ Fcert ⋆ R, ?_, ?_⟩
  · unfold CheckMem at hm; rw [hsp] at hm; rw [hlpPtr, hvmPtr]; framecalc using hm
  · intro m' hm'; unfold CheckMem; rw [hsp]; rw [hlpPtr, hvmPtr] at hm'; framecalc using hm'

private theorem lfk_hyp_step_mem {st : SundanceStateView}
    {probBytes certPrefix lpBytes vmapBytes : List UInt8}
    {factTerms : List (BitVec 32)} {lpPtr vmapPtr posW : BitVec 64}
    {nVars nt : Nat} {Floop : Mem 64 → Prop} {mlH : Mem 64}
    (hp8 : (posW * 8#64).toNat = 8 * posW.toNat)
    (hfit : 8 * posW.toNat + 8 * (1 + 2 * nt) ≤ lpBytes.length)
    (h60 : lpBytes.length < 2 ^ 60)
    (hswGe : 8 * nVars + 1024 ≤ st.subWorkLen.toNat)
    (hswLt : st.subWorkLen.toNat < 2 ^ 60)
    (hmH : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr certPrefix ⋆ bytes lpPtr lpBytes ⋆
      bytes vmapPtr vmapBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Floop) mlH) :
    ∃ Rj : Mem 64 → Prop,
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPrefix ⋆ bytes vmapPtr vmapBytes ⋆
        bytes (lpPtr + posW * 8#64) (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt))) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) (8 * nVars + 1024) ⋆ Rj) mlH ∧
      ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certPrefix ⋆ bytes vmapPtr vmapBytes ⋆
        bytes (lpPtr + posW * 8#64) (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt))) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) (8 * nVars + 1024) ⋆ Rj) m' →
        (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr certPrefix ⋆ bytes lpPtr lpBytes ⋆
          bytes vmapPtr vmapBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Floop) m' := by
  have hspH := bytes_split_sliceBytes lpPtr lpBytes (8 * posW.toNat) (8 * (1 + 2 * nt)) hfit
    (by omega)
  have hspW := region_split_eq (a := st.workPtr + st.subWorkOff)
    (n1 := 8 * nVars + 1024) (n2 := st.subWorkLen.toNat - (8 * nVars + 1024))
    (n := st.subWorkLen.toNat) (by omega) (by omega)
  have hptr : lpPtr + posW * 8#64 = lpPtr + BitVec.ofNat 64 (8 * posW.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [hp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨bytes lpPtr (lpBytes.take (8 * posW.toNat)) ⋆
    bytes (lpPtr + BitVec.ofNat 64 (8 * posW.toNat + 8 * (1 + 2 * nt)))
      (lpBytes.drop (8 * posW.toNat + 8 * (1 + 2 * nt))) ⋆
    region (st.workPtr + st.subWorkOff + BitVec.ofNat 64 (8 * nVars + 1024))
      (st.subWorkLen.toNat - (8 * nVars + 1024)) ⋆ Floop, ?_, ?_⟩
  · rw [hspH, hspW] at hmH; rw [hptr]; framecalc using hmH
  · intro m' hm'; rw [hspH, hspW]; rw [hptr] at hm'; framecalc using hm'

private theorem subLfkHypLoopInv_snoc {st : SundanceStateView} {prob : SundanceProb}
    {cert : SundanceCert} {probBytes certBytes vmapBytes lpBytes : List UInt8}
    {factTerms : List (BitVec 32)} {stepIdx : Nat} {concl : TermId}
    {vmapPtr lpPtr posW hi hhdrBv : BitVec 64}
    {nVars arithSort nHyps plenW : Nat} {Floop : Mem 64 → Prop} {mlJ : Mem 64}
    {hs : List (Nat × Nat)} {hyp : Linarith.LinHyp}
    (hhiLt : hi.toNat < nHyps) (hhi64 : hi.toNat + 1 < 2 ^ 64)
    (hposLt : posW.toNat < plenW)
    (hntLt : (hhdrBv >>> (8 : BitVec 64)).toNat < 2 ^ 24)
    (hntEq : (hhdrBv >>> (8 : BitVec 64)).toNat = (rd64Bs lpBytes (8 * posW.toNat)).toNat / 256)
    (hfit : posW.toNat + 1 + 2 * (hhdrBv >>> (8 : BitVec 64)).toNat ≤ plenW)
    (hplen64 : plenW < 2 ^ 60)
    (hmH' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes lpPtr lpBytes ⋆ bytes vmapPtr vmapBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Floop) mlJ)
    (hhsLen : hs.length = hi.toNat)
    (hhsStart : lfkHypStart hs posW.toNat)
    (hhsEnd : match hs.getLast? with
      | none => posW.toNat = 2 | some (pl, ntl) => posW.toNat = pl + 1 + 2 * ntl)
    (hhsChain : ∀ idx, idx + 1 < hs.length →
      match hs[idx]?, hs[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hhsAll : ∀ (idx : Nat) p nt, hs[idx]? = some (p, nt) →
      p < plenW ∧ nt < 2 ^ 24 ∧ nt = (rd64Bs lpBytes (8 * p)).toNat / 256 ∧
      p + 1 + 2 * nt ≤ plenW ∧
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M)
              (vmapListFromBytes vmapBytes nVars) nVars) h
          else
            Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M)
              (vmapListFromBytes vmapBytes nVars) nVars) h)
    (hhypDec : linHypFromBytes
      (sliceBytes lpBytes (8 * posW.toNat) (8 * (1 + 2 * (hhdrBv >>> (8 : BitVec 64)).toNat))) =
      some hyp)
    (hhypHolds : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) concl →
      let _ : RealField M.R := M.realField
      if arithSort = 0 then
        Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M)
          (vmapListFromBytes vmapBytes nVars) nVars) hyp
      else
        Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M)
          (vmapListFromBytes vmapBytes nVars) nVars) hyp) :
    SubLfkHypLoopInv st prob cert probBytes certBytes vmapBytes lpBytes factTerms
      stepIdx concl vmapPtr lpPtr nVars arithSort nHyps plenW Floop
      (posW + 1#64 + 2#64 * (hhdrBv >>> (8 : BitVec 64)), hi + 1#64, ()) mlJ := by
  let nt := (hhdrBv >>> (8 : BitVec 64)).toNat
  have hhn := bv64_toNat_add_one hhi64
  have h2nt : (2#64 * (hhdrBv >>> (8 : BitVec 64))).toNat = 2 * nt := by
    rw [bv64_mul_toNat_eq (by change 2 * nt < 2 ^ 64; omega)]; rfl
  have hpn : (posW + 1#64 + 2#64 * (hhdrBv >>> (8 : BitVec 64))).toNat =
      posW.toNat + 1 + 2 * nt := by
    rw [bv64_add_toNat_eq, bv64_add_toNat_eq (by change posW.toNat + 1 < 2 ^ 64; omega), h2nt]; rfl
    rw [bv64_add_toNat_eq (by change posW.toNat + 1 < 2 ^ 64; omega), h2nt]
    change posW.toNat + 1 + 2 * nt < 2 ^ 64; omega
  obtain ⟨hs1, hs2, hs3⟩ := lfk_hyp_list_snoc (by cases hs <;> exact hhsStart)
    (by cases hgl : hs.getLast? with
        | none => rw [hgl] at hhsEnd; exact hhsEnd
        | some p => rw [hgl] at hhsEnd; exact hhsEnd) hhsChain
  refine ⟨by change (hi + 1#64).toNat ≤ nHyps; omega,
    by change (posW + 1#64 + 2#64 * _).toNat ≤ _; rw [hpn]; omega,
    hmH', hs ++ [(posW.toNat, nt)], by simp [hhsLen, hhn],
    by rw [hpn]; exact hs1, by rw [hpn]; exact hs2, hs3, fun idx p' nt' hget => ?_⟩
  by_cases hlt : idx < hs.length
  · rw [List.getElem?_append_left hlt] at hget; exact hhsAll idx p' nt' hget
  · have heq : idx = hs.length := by
      have hlen' : idx < (hs ++ [(posW.toNat, nt)]).length := by
        cases Nat.lt_or_ge idx (hs ++ [(posW.toNat, nt)]).length with
        | inl h => exact h
        | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
      simp at hlen'; omega
    rw [List.getElem?_append_right (by omega), heq, Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact ⟨hposLt, hntLt, hntEq, hfit, hyp, hhypDec, hhypHolds⟩

private theorem lfk_call_mem_pack {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {auxBase lpOff lcOff : BitVec 64} {auxOff lpLen lcLen : Nat}
    {R : Mem 64 → Prop} {mlH : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hlpEnd : auxOff + lpOff.toNat + lpLen ≤ certBytes.length)
    (hlcEnd : auxOff + lcOff.toNat + lcLen ≤ certBytes.length)
    (hdisj : lpOff.toNat + lpLen ≤ lcOff.toNat ∨ lcOff.toNat + lcLen ≤ lpOff.toNat)
    (h60 : certBytes.length < 2 ^ 60)
    (hmFull : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mlH) :
    ∃ (wb : List UInt8) (Flk : Mem 64 → Prop),
      wb.length = st.subWorkLen.toNat ∧
      (bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + lcOff)
          (sliceBytes certBytes (auxOff + lcOff.toNat) lcLen) ⋆
        bytes (st.workPtr + st.subWorkOff) wb ⋆ Flk) mlH ∧
      ∀ wb' m', wb'.length = wb.length →
        (bytes (st.certPtr + auxBase + lpOff)
            (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
          bytes (st.certPtr + auxBase + lcOff)
            (sliceBytes certBytes (auxOff + lcOff.toNat) lcLen) ⋆
          bytes (st.workPtr + st.subWorkOff) wb' ⋆ Flk) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
  obtain ⟨Flk0, hcbTwo⟩ := bytes_split_two_disjoint st.certPtr certBytes
    (auxOff + lpOff.toNat) lpLen (auxOff + lcOff.toNat) lcLen
    hlpEnd hlcEnd (by omega) (by omega)
  have hlpPtr := bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  have hlcPtr := bv64_add_ofNat2_fast st.certPtr auxBase lcOff habEq rfl (by omega)
  have hregW : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) mlH := by
    unfold CheckMem at hmFull; framecalc using hmFull
  obtain ⟨wb, hwbLen, hmW⟩ := region_to_bytes_ex hregW
  refine ⟨wb, SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ Flk0 ⋆ R, hwbLen, ?_, ?_⟩
  · rw [hcbTwo] at hmW; rw [hlpPtr, hlcPtr]; framecalc using hmW
  · intro wb' m' hlen' hmF
    have hreg' : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes (st.certPtr + auxBase + lpOff)
            (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
          bytes (st.certPtr + auxBase + lcOff)
            (sliceBytes certBytes (auxOff + lcOff.toNat) lcLen) ⋆
          SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
          array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ Flk0 ⋆ R)) m' :=
      bytes_to_region_len (by rw [hlen', hwbLen]) (by framecalc using hmF)
    unfold CheckMem; rw [hcbTwo]; rw [hlpPtr, hlcPtr] at hreg'; framecalc using hreg'

private theorem lfk_branch_sound {prob : SundanceProb} {cert : SundanceCert}
    {vmapBytes lpBytes : List UInt8} {factTerms : List (BitVec 32)}
    {stepIdx nVars arithSort lpLen : Nat} {step : DecodedStep}
    {h1Bv : BitVec 64} {hs : List (Nat × Nat)} {pws : List (BitVec 64)}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .lfk1)
    (hlpBLen : lpBytes.length = lpLen) (hlpGe : 16 ≤ lpLen) (hlpMod8 : lpLen % 8 = 0)
    (hh1R : h1Bv = (rd64Bs lpBytes 8).toBitVec)
    (hhsLen : hs.length = (h1Bv &&& 0xFFFFFFFF#64).toNat)
    (hpwsBo : bytes64 pws = lpBytes)
    (hwit : Spec.LfkUnsatWitness pws)
    (hhsStart : lfkHeadEq hs 2)
    (hhsChain : ∀ idx, idx + 1 < hs.length →
      match hs[idx]?, hs[idx + 1]? with
      | some (p1, nt1), some (p2, _) => p2 = p1 + 1 + 2 * nt1
      | _, _ => True)
    (hhsAll : ∀ (idx : Nat) p nt, hs[idx]? = some (p, nt) →
      p < lpLen / 8 ∧ nt < 2 ^ 24 ∧ nt = (rd64Bs lpBytes (8 * p)).toNat / 256 ∧
      p + 1 + 2 * nt ≤ lpLen / 8 ∧
      ∃ h, linHypFromBytes (sliceBytes lpBytes (8 * p) (8 * (1 + 2 * nt))) = some h ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          let _ : RealField M.R := M.realField
          if arithSort = 0 then
            Linarith.LinHyp.holds (mkLfkIntCtx prob M (defaultVarEnv M)
              (vmapListFromBytes vmapBytes nVars) nVars) h
          else
            Linarith.LinHyp.holds (mkLfkRealCtx prob M (defaultVarEnv M)
              (vmapListFromBytes vmapBytes nVars) nVars) h) :
    (∃ (step : DecodedStep) (pws : List (BitVec 64)),
      cert.steps[stepIdx]? = some step ∧
      ((routeAuxSubKind step.hdr.opc step.hdr.flags = some .lfk1 ∧ Spec.LfkUnsatWitness pws) ∨
       (routeAuxSubKind step.hdr.opc step.hdr.flags = some .ord1 ∧
         Spec.OrderUnsatWitness pws))) ∧
    StepConclSound prob cert factTerms stepIdx := by
  have hpwsLen : pws.length = lpLen / 8 := by
    have := bytes64_length_eq pws; rw [hpwsBo, hlpBLen] at this; omega
  have hnhEq : hs.length = (pws.getD 1 0#64).toNat % 2 ^ 32 := by
    rw [hhsLen]
    have h1 : (rd64Bs lpBytes 8).toNat = (pws.getD 1 0#64).toNat :=
      congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs (bs := lpBytes) hpwsBo (k := 1) (by omega))
    have h2 : (h1Bv &&& 0xFFFFFFFF#64).toNat = (rd64Bs lpBytes 8).toNat % 2 ^ 32 := by
      rw [bv64_and_u32_toNat, hh1R]; rfl
    rw [h2, h1]
  obtain ⟨hyps, hdec, hlenH, hlink⟩ := lfk_decodeHyps_of_loop hpwsBo hs 2
    (fun idx p nt hg => by
      obtain ⟨hp, hnt, hntE, hfi, hyp, hhd, _⟩ := hhsAll idx p nt hg
      have hrpN : (rd64Bs lpBytes (8 * p)).toNat = (pws.getD p 0#64).toNat :=
        congrArg BitVec.toNat (bytesOf_i64_getD_rd64Bs hpwsBo (by omega : p < pws.length))
      have hkd : ∃ k, Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) = some k := by
        unfold linHypFromBytes at hhd; dsimp only at hhd
        rw [rd64Bs_sliceBytes_eq (by omega), Nat.add_zero, hrpN] at hhd
        cases hdk : Linarith.decodeKind ((pws.getD p 0#64).toNat % 256) with
        | none => rw [hdk] at hhd; cases hhd
        | some k => exact ⟨k, rfl⟩
      exact ⟨by omega, hnt, by rw [← hrpN]; exact hntE, by omega, hkd⟩)
    hhsStart hhsChain
  refine ⟨⟨step, pws, hstepAt, Or.inl ⟨hroute, hwit⟩⟩,
    stepConclSound_of_probDag hwf htyp hstepAt hconclLt fun M hM hF => ?_⟩
  exact lfk_hyp_step_holds hwit hnhEq hdec hlenH hlink
    (fun idx p nt hg => (hhsAll idx p nt hg).2.2.2.2) M hM hF

private theorem ord_edges_mem_pack {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {auxBase lpOff vmapOff : BitVec 64} {auxOff lpLen vmapLen nVars : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hlpEnd : auxOff + lpOff.toNat + lpLen ≤ certBytes.length)
    (hvmEnd : auxOff + vmapOff.toNat + vmapLen ≤ certBytes.length)
    (hdisj : lpOff.toNat + lpLen ≤ vmapOff.toNat)
    (h60 : certBytes.length < 2 ^ 60)
    (hswGe : 8 * (nVars + 1) + 1088 ≤ st.subWorkLen.toNat)
    (hswLt : st.subWorkLen.toNat < 2 ^ 60)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem) :
    ∃ Re : Mem 64 → Prop,
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take auxOff) ⋆
        bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + vmapOff)
          (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) (8 * (nVars + 1) + 1088) ⋆ Re) mem ∧
      ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take auxOff) ⋆
        bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.certPtr + auxBase + vmapOff)
          (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) (8 * (nVars + 1) + 1088) ⋆ Re) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
  have hlpPtr := bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  have hvmPtr := bv64_add_ofNat2_fast st.certPtr auxBase vmapOff habEq rfl (by omega)
  obtain ⟨Fcert, hcertSp⟩ := bytes_split_prefix_aux_two (p := st.certPtr) (bs := certBytes)
    (auxOff := auxOff) (aOff := lpOff.toNat) (aLen := lpLen)
    (bOff := vmapOff.toNat) (bLen := vmapLen)
    (by omega) (by omega) (Or.inl hdisj) (by omega) (by omega)
  have hspWork := region_split_eq (a := st.workPtr + st.subWorkOff)
    (n1 := 8 * (nVars + 1) + 1088) (n2 := st.subWorkLen.toNat - (8 * (nVars + 1) + 1088))
    (n := st.subWorkLen.toNat) (by omega) (by omega)
  refine ⟨region (st.workPtr + st.subWorkOff + BitVec.ofNat 64 (8 * (nVars + 1) + 1088))
      (st.subWorkLen.toNat - (8 * (nVars + 1) + 1088)) ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ Fcert ⋆ R, ?_, ?_⟩
  · unfold CheckMem at hm; rw [hcertSp, hspWork] at hm; rw [hlpPtr, hvmPtr]; framecalc using hm
  · intro m' hm'
    unfold CheckMem; rw [hcertSp, hspWork]; rw [hlpPtr, hvmPtr] at hm'; framecalc using hm'

private theorem ord_call_mem_pack {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {auxBase lpOff : BitVec 64} {auxOff lpLen : Nat}
    {R : Mem 64 → Prop} {mlE : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hlpEnd : auxOff + lpOff.toNat + lpLen ≤ certBytes.length)
    (h60 : certBytes.length < 2 ^ 60)
    (hmFull : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mlE) :
    ∃ (wb : List UInt8) (Ford : Mem 64 → Prop),
      wb.length = st.subWorkLen.toNat ∧
      (bytes (st.certPtr + auxBase + lpOff)
          (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
        bytes (st.workPtr + st.subWorkOff) wb ⋆ Ford) mlE ∧
      ∀ wb' m', wb'.length = wb.length →
        (bytes (st.certPtr + auxBase + lpOff)
            (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
          bytes (st.workPtr + st.subWorkOff) wb' ⋆ Ford) m' →
        (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
  have hlpPtr := bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  have hlpSlice := bytes_split_sliceBytes st.certPtr certBytes
    (auxOff + lpOff.toNat) lpLen hlpEnd (by omega)
  have hregW : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr certBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
        array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) mlE := by
    unfold CheckMem at hmFull; framecalc using hmFull
  obtain ⟨wb, hwbLen, hmW⟩ := region_to_bytes_ex hregW
  refine ⟨wb, SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take (auxOff + lpOff.toNat)) ⋆
    bytes (st.certPtr + BitVec.ofNat 64 (auxOff + lpOff.toNat + lpLen))
      (certBytes.drop (auxOff + lpOff.toNat + lpLen)) ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
    array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R, hwbLen, ?_, ?_⟩
  · rw [hlpSlice] at hmW; rw [hlpPtr]; framecalc using hmW
  · intro wb' m' hlen' hmF
    have hreg' : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (bytes (st.certPtr + auxBase + lpOff)
            (sliceBytes certBytes (auxOff + lpOff.toNat) lpLen) ⋆
          SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
          bytes st.certPtr (certBytes.take (auxOff + lpOff.toNat)) ⋆
          bytes (st.certPtr + BitVec.ofNat 64 (auxOff + lpOff.toNat + lpLen))
            (certBytes.drop (auxOff + lpOff.toNat + lpLen)) ⋆
          array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
          array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
          array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m' :=
      bytes_to_region_len (by rw [hlen', hwbLen]) (by framecalc using hmF)
    unfold CheckMem; rw [hlpSlice]; rw [hlpPtr] at hreg'; framecalc using hreg'

private theorem ord_branch_sound {prob : SundanceProb} {cert : SundanceCert}
    {vmapBytes lpBytes : List UInt8} {factTerms : List (BitVec 32)}
    {stepIdx nVars arithSort : Nat} {step : DecodedStep} {ordWs pws : List (BitVec 64)}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .ord1)
    (hordBo : bytes64 ordWs = lpBytes) (hpwsBo : bytes64 pws = lpBytes)
    (hwit : Spec.OrderUnsatWitness pws)
    (hokE : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx, let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      let _ : RealField M.R := M.realField
      if arithSort = 0 then
        Linarith.orderHypsHold
          (mkOrdIntCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes (nVars + 1)) nVars)
          (Linarith.decodeEdges ordWs 2 (ordWs.getD 1 0#64).toNat)
      else
        Linarith.orderHypsHold
          (mkOrdRealCtx prob M (defaultVarEnv M) (vmapListFromBytes vmapBytes (nVars + 1)) nVars)
          (Linarith.decodeEdges ordWs 2 (ordWs.getD 1 0#64).toNat)) :
    (∃ (step : DecodedStep) (pws : List (BitVec 64)),
      cert.steps[stepIdx]? = some step ∧
      ((routeAuxSubKind step.hdr.opc step.hdr.flags = some .lfk1 ∧ Spec.LfkUnsatWitness pws) ∨
       (routeAuxSubKind step.hdr.opc step.hdr.flags = some .ord1 ∧
         Spec.OrderUnsatWitness pws))) ∧
    StepConclSound prob cert factTerms stepIdx := by
  have hpwsEq : pws = ordWs := by
    have hlenEq : pws.length = ordWs.length := by
      have h1 := bytes64_length_eq pws; have h2 := bytes64_length_eq ordWs
      rw [hpwsBo] at h1; rw [hordBo] at h2; omega
    apply List.ext_getElem hlenEq
    intro i hi1 hi2
    have h3 := (bytesOf_i64_getD_rd64Bs (bs := lpBytes) hpwsBo hi1).symm.trans
      (bytesOf_i64_getD_rd64Bs (bs := lpBytes) hordBo hi2)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2] using h3
  subst hpwsEq
  refine ⟨⟨step, pws, hstepAt, Or.inr ⟨hroute, hwit⟩⟩,
    stepConclSound_of_probDag hwf htyp hstepAt hconclLt
      fun M hM hF => Classical.byContradiction fun hnc => ?_⟩
  have hed := hokE M hM hF hnc
  dsimp only at hed
  by_cases has0 : arithSort = 0 <;> simp only [has0, ↓reduceIte] at hed
  · exact subOrd_int_sound pws _ _ hwit rfl hed
  · letI : RealField M.R := M.realField
    exact subOrd_real_sound pws _ _ hwit rfl hed

private theorem lfk_vmap_slice_mem {st : SundanceStateView}
    {probBytes certBytes : List UInt8} {factTerms scopeWs litMapWs : List (BitVec 32)}
    {auxBase vmapOff : BitVec 64} {auxOff vmapLen : Nat}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (habEq : auxBase.toNat = auxOff)
    (hvmEnd : auxOff + vmapOff.toNat + vmapLen ≤ certBytes.length)
    (h60 : certBytes.length < 2 ^ 60)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem) :
    let vmapBytes := sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen
    vmapBytes.length = vmapLen ∧
    (∃ R1, (bytes (st.certPtr + auxBase + vmapOff) vmapBytes ⋆ R1) mem) ∧
    (∃ R2, (bytes st.probPtr probBytes ⋆
      bytes (st.certPtr + auxBase + vmapOff) vmapBytes ⋆ R2) mem) := by
  have hvmPtr := bv64_add_ofNat2_fast st.certPtr auxBase vmapOff habEq rfl (by omega)
  have hvmSp := bytes_split_sliceBytes st.certPtr certBytes
    (auxOff + vmapOff.toNat) vmapLen hvmEnd (by omega)
  refine ⟨by simp only [sliceBytes, List.length_take, List.length_drop]; omega, ?_, ?_⟩
  · unfold CheckMem at hm; rw [hvmSp] at hm; rw [hvmPtr]; exact ⟨_, by framecalc using hm⟩
  · unfold CheckMem at hm; rw [hvmSp] at hm; rw [hvmPtr]; exact ⟨_, by framecalc using hm⟩

theorem lfk_parse_hhdr_bounds {lpBytes : List UInt8} {posW hhdrBv lpLen : BitVec 64}
    (hhhR : hhdrBv = (rd64Bs lpBytes (8 * posW.toNat)).toBitVec)
    (hplenW : (lpLen >>> (3 : Nat)).toNat = lpLen.toNat / 8)
    (hposLt : posW.toNat < lpLen.toNat / 8) (hlp60 : lpLen.toNat < 2 ^ 60)
    (hntB : (hhdrBv >>> (8 : Nat)).toNat < 16777216)
    (hfitB : (posW + 1#64 + 2#64 * (hhdrBv >>> (8 : Nat))).toNat ≤ (lpLen >>> (3 : Nat)).toNat)
    (hkindB : (hhdrBv &&& 255#64).toNat ≤ 2) :
    (hhdrBv >>> (8 : Nat)).toNat = (rd64Bs lpBytes (8 * posW.toNat)).toNat / 256 ∧
    (hhdrBv >>> (8 : Nat)).toNat < 2 ^ 24 ∧
    posW.toNat + 1 + 2 * (hhdrBv >>> (8 : Nat)).toNat ≤ lpLen.toNat / 8 ∧
    (rd64Bs lpBytes (8 * posW.toNat)).toNat % 256 ≤ 2 := by
  have hntEq : (hhdrBv >>> (8 : Nat)).toNat =
      (rd64Bs lpBytes (8 * posW.toNat)).toNat / 256 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hhhR]; rfl
  have hntLt : (hhdrBv >>> (8 : Nat)).toNat < 2 ^ 24 := by omega
  have h2n : (2#64 * (hhdrBv >>> (8 : Nat))).toNat = 2 * (hhdrBv >>> (8 : Nat)).toNat := by
    rw [bv64_mul_toNat_eq (by change 2 * (hhdrBv >>> (8 : Nat)).toNat < 2 ^ 64; omega)]; rfl
  have hfit : posW.toNat + 1 + 2 * (hhdrBv >>> (8 : Nat)).toNat ≤ lpLen.toNat / 8 := by
    rw [bv64_add_toNat_eq (by rw [bv64_toNat_add_one (by omega), h2n]; omega),
      bv64_toNat_add_one (by omega), h2n, hplenW] at hfitB; omega
  have hmod : (hhdrBv &&& 255#64).toNat = (rd64Bs lpBytes (8 * posW.toNat)).toNat % 256 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod _ 8, hhhR]; rfl
  exact ⟨hntEq, hntLt, hfit, by omega⟩

private theorem ord_header_bounds {oh0Bv neBv lpOff lpLen : BitVec 64} {auxBytes : Nat}
    (hlpSum : lpOff.toNat + lpLen.toNat ≤ auxBytes) (haux60 : auxBytes < 2 ^ 60)
    (hnv0 : oh0Bv >>> (32 : Nat) ≠ 0#64)
    (hnvB : ¬ 4096 < (oh0Bv >>> (32 : Nat)).toNat)
    (hneB : ¬ 0x4000000 < neBv.toNat)
    (hlpEq : lpLen = (2#64 + 2#64 * neBv) * 8#64) :
    0 < (oh0Bv >>> (32 : Nat)).toNat ∧
    (oh0Bv >>> (32 : Nat)).toNat ≤ 4096 ∧
    neBv.toNat ≤ 0x4000000 ∧
    lpLen.toNat = (2 + 2 * neBv.toNat) * 8 ∧
    (lpOff + lpLen).toNat = lpOff.toNat + lpLen.toNat := by
  have hnvPos := bv64_ne0_toNat_pos hnv0
  have hneLe : neBv.toNat ≤ 0x4000000 := by omega
  have hm2 : (2#64 * neBv).toNat = 2 * neBv.toNat := by
    rw [bv64_mul_toNat_eq (by change 2 * neBv.toNat < 2 ^ 64; omega)]; rfl
  have ha2 : (2#64 + 2#64 * neBv).toNat = 2 + 2 * neBv.toNat := by
    rw [bv64_add_toNat_eq (by rw [hm2]; change 2 + _ < 2 ^ 64; omega), hm2]; rfl
  have h2 := congrArg BitVec.toNat hlpEq
  rw [bv64_mul8_toNat_fast (by rw [ha2]; omega), ha2] at h2
  exact ⟨hnvPos, by omega, hneLe, by omega, bv64_add_toNat_eq (by omega)⟩

theorem wp_load_cell64_0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]}
    (hm : (cell64 p v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_load_cell64_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {R : Mem 64 → Prop} {k : BitVec 64 → Expr Val Cont [i64]}
    (hm : (cell64 (p + off) v ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm off, ())) fun q =>
      .load i64 (Arg.var q.fst) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_cmp_uge_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hlt : a.toNat < b.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var a, Arg.imm b, ()))
      fun ⟨c, ⟨⟩⟩ => .jnz (Arg.var c) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hlt (by bv_omega)

theorem wp_let_and_ne_imm_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a mask val : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (heq : a &&& mask = val → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm mask, ())) fun d =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var d.fst, Arg.imm val, ()))
        fun r => .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact heq (by assumption)

theorem wp_let_add_imm_rd32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {p base off : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes p bs ⋆ R) m) (h60 : bs.length < 2 ^ 60)
    (hIn : (base + off).toNat + 4 ≤ bs.length)
    (hk : wp Γ Q X (k (rd32Bv64 bs (base + off).toNat, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var base, Arg.imm off, ())) fun q =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var p, Arg.var q.fst, ()) k) m := by
  sym => fsteps_nogrp; tactic => exact wp_rd32_at hRd32 hm h60 hIn hk

theorem wp_let_and_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a &&& b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_lshr_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {n : Nat} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hb : b.toNat = n) (hn : n < 64)
    (hk : wp Γ Q X (k (a >>> n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => rwa [hb, Nat.mod_eq_of_lt hn]

theorem sundanceStateAt_fields {st : SundanceStateView} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SundanceStateAt st.workPtr st ⋆ R) m) :
    (∃ R0, (cell64 st.workPtr st.probPtr ⋆ R0) m) ∧
    (∃ R16, (cell64 (st.workPtr + 16#64) st.certPtr ⋆ R16) m) ∧
    (∃ R32, (cell64 (st.workPtr + 32#64) st.workPtr ⋆ R32) m) ∧
    (∃ R48, (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ R48) m) ∧
    (∃ R104, (cell64 (st.workPtr + 104#64) st.subWorkOff ⋆ R104) m) ∧
    (∃ R112, (cell64 (st.workPtr + 112#64) st.subWorkLen ⋆ R112) m) := by
  obtain ⟨Rst, hmC⟩ := sundanceStateAt_cells (m := m) hm
  exact ⟨⟨_, by framecalc using hmC⟩, ⟨_, by framecalc using hmC⟩, ⟨_, by framecalc using hmC⟩,
    ⟨_, by framecalc using hmC⟩, ⟨_, by framecalc using hmC⟩, ⟨_, by framecalc using hmC⟩⟩

theorem wp_let_aoff {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {soff np : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (soff + (4#64 + np) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 4, Arg.var np, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var soff, Arg.var p2.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_vmap_bounds_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {certPtr auxBase vmapOff auxBytes nv c : BitVec 64}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hk : vmapOff.toNat ≤ auxBytes.toNat →
      ((nv + c) * 4#64).toNat ≤ (auxBytes - vmapOff).toNat →
      wp Γ Q X (k (certPtr + auxBase + vmapOff, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
      (Arg.var vmapOff, Arg.var auxBytes, ()))
      fun r1 => .jnz (Arg.var r1.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var nv, Arg.imm c, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 4, ())) fun p2 =>
      .let_ (Op.mk (.sub i64) (Arg.var auxBytes, Arg.var vmapOff, ())) fun p3 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p2.fst, Arg.var p3.fst, ()))
      fun r2 => .jnz (Arg.var r2.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var certPtr, Arg.var auxBase, ())) fun p4 =>
      .let_ (Op.mk (.add i64) (Arg.var p4.fst, Arg.var vmapOff, ())) k))) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega) (by bv_omega)

private theorem wp_let_swlen_lfk_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr swLen nv lpLen : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hcell : (cell64 (workPtr + 112#64) swLen ⋆ R) m) (h0 : Q (0#64, ()) m)
    (hk : (nv * 8#64 + 1024#64).toNat ≤ swLen.toNat →
      wp Γ Q X (k (lpLen >>> (3 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 112, ())) fun q =>
      .load i64 (Arg.var q.fst) fun sw =>
      .let_ (Op.mk (.mul i64) (Arg.var nv, Arg.imm 8, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.imm 1024, ())) fun p2 =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var sw, Arg.var p2.fst, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.lshr i64) (Arg.var lpLen, Arg.imm 3, ())) k)) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega)

private theorem wp_let_ord_len_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {lpLen neBv : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (heq : lpLen = (2#64 + 2#64 * neBv) * 8#64 → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var neBv, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.imm 2, Arg.var p1.fst, ())) fun p2 =>
      .let_ (Op.mk (.mul i64) (Arg.var p2.fst, Arg.imm 8, ())) fun p3 =>
      .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var lpLen, Arg.var p3.fst, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact heq (by assumption)

private theorem wp_let_add_align8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (scAlign8Bv (a + b), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun p =>
      .call (as := [i64]) (bs := [i64]) "sc_align8" (Arg.var p.fst, ()) k) m := by
  sym => fsteps_nogrp; tactic => exact wp_align8_at hAlign8 hk

private theorem wp_let_swlen_ord_check_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {workPtr swLen nv : BitVec 64} {R : Mem 64 → Prop} {e : Expr Val Cont [i64]}
    (hcell : (cell64 (workPtr + 112#64) swLen ⋆ R) m) (h0 : Q (0#64, ()) m)
    (hk : ((nv + 1#64) * 8#64 + 1088#64).toNat ≤ swLen.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var workPtr, Arg.imm 112, ())) fun q1 =>
      .load i64 (Arg.var q1.fst) fun sw =>
      .let_ (Op.mk (.add i64) (Arg.var nv, Arg.imm 1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.var p1.fst, Arg.imm 8, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var p2.fst, Arg.imm 1088, ())) fun p3 =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var sw, Arg.var p3.fst, ())) fun r =>
      .jnz (Arg.var r.fst) (.ret (Arg.imm 0, ())) e) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega)

private theorem wp_let_pack32 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {lo hi : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (lo ||| (hi <<< (32 : Nat)), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (Arg.var hi, Arg.imm 32, ())) fun p1 =>
      .let_ (Op.mk (.or i64) (Arg.var lo, Arg.var p1.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_let_add_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_add_var {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_max_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c d : BitVec 64} {Je : Cont [i64]} {P : Tup Val [i64] → Prop}
    (hJe : ∀ x, P x → Je x m)
    (h1 : (c + d).toNat < (a + b).toNat → P (a + b, ()))
    (h2 : (a + b).toNat ≤ (c + d).toNat → P (c + d, ())) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun p1 =>
      .let_ (Op.mk (.add i64) (Arg.var c, Arg.var d, ())) fun p2 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p1.fst, Arg.var p2.fst, ())) fun r =>
      .jnz (Arg.var r.fst)
        (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun p3 =>
          .jump Je (Arg.var p3.fst, ()))
        (.let_ (Op.mk (.add i64) (Arg.var c, Arg.var d, ())) fun p4 =>
          .jump Je (Arg.var p4.fst, ()))) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact h1 (by bv_omega)
    · tactic => exact h2 (by bv_omega)

theorem wp_let_disj_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c d : BitVec 64} {Jd : Cont []} {P : Tup Val [] → Prop}
    (h0 : Q (0#64, ()) m) (hJd : ∀ x, P x → Jd x m)
    (h1 : (a + b).toNat ≤ c.toNat → P ())
    (h2 : (c + d).toNat ≤ a.toNat → P ()) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun p1 =>
      .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var p1.fst, Arg.var c, ())) fun r1 =>
      .jnz (Arg.var r1.fst) (.jump Jd ())
        (.let_ (Op.mk (.add i64) (Arg.var c, Arg.var d, ())) fun p2 =>
         .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var p2.fst, Arg.var a, ())) fun r2 =>
         .jnz (Arg.var r2.fst) (.jump Jd ()) (.ret (Arg.imm 0, ())))) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact h1 (by bv_omega)
    · tactic => exact h2 (by bv_omega)

theorem wp_let_mul_imm {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a * b, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var a, Arg.imm b, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

theorem wp_let_hhdr_guards_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {hhdrBv ntBv posW plenW : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hk : (hhdrBv &&& 255#64).toNat ≤ 2 → ntBv.toNat < 16777216 →
      (posW + 1#64 + 2#64 * ntBv).toNat ≤ plenW.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.and i64) (Arg.var hhdrBv, Arg.imm 255, ())) fun p0 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p0.fst, Arg.imm 2, ())) fun r0 =>
      .jnz (Arg.var r0.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .uge i64 .bool (by decide))
        (Arg.var ntBv, Arg.imm 16777216, ())) fun r1 =>
      .jnz (Arg.var r1.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var ntBv, Arg.var plenW, ())) fun r2 =>
      .jnz (Arg.var r2.fst) (.ret (Arg.imm 0, ()))
      (.let_ (Op.mk (.add i64) (Arg.var posW, Arg.imm 1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var ntBv, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p3.fst, Arg.var plenW, ())) fun r3 =>
      .jnz (Arg.var r3.fst) (.ret (Arg.imm 0, ())) e)))) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega) (by bv_omega) (by bv_omega)

theorem wp_let_hyp_loop_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {posW ntBv hi : BitVec 64} {Jh : Cont [i64, i64]}
    (hJ : Jh (posW + 1#64 + 2#64 * ntBv, hi + 1#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var posW, Arg.imm 1, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var ntBv, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (Arg.var p1.fst, Arg.var p2.fst, ())) fun p3 =>
      .let_ (Op.mk (.add i64) (Arg.var hi, Arg.imm 1, ())) fun p4 =>
      .jump Jh (Arg.var p3.fst, Arg.var p4.fst, ())) m := by
  sym => fsteps_nogrp

theorem wp_let_eq1_jump {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {r : BitVec 64} {Jr : Cont [i64]}
    (hJr : ∀ v : Val i64, Q (v, ()) m → Jr (v, ()) m)
    (h1 : r = 1#64 → Q (1#64, ()) m) (h0 : r ≠ 1#64 → Q (0#64, ()) m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var r, Arg.imm 1, ())) fun c =>
      .jnz (Arg.var c.fst) (.jump Jr (Arg.imm 1, ())) (.jump Jr (Arg.imm 0, ()))) m := by
  sym =>
    fsteps_nogrp
    · tactic => exact h1 (by assumption)
    · tactic => exact h0 (by assumption)

private theorem sc_check_sub_lfk_ord1_wp {Γ : Env}
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec) (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hVmap : Γ.Has "sc_validate_vmap" scValidateVmapSpec)
    (hOrdE : Γ.Has "sc_check_ord_edges" scCheckOrdEdgesSpec)
    (hOrd : Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec)
    {Q : Post [i64]} {X : XPost} {st : SundanceStateView} {prob : SundanceProb}
    {cert : SundanceCert} {probBytes certBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {R Rcb : Mem 64 → Prop} {mem : Mem 64}
    {step : DecodedStep} {stepIdx : Nat} {soff auxBase auxBytes lpOff lpLen lcLen : BitVec 64}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size) (hsiEq : stepIdx = st.curStep.toNat)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .ord1)
    (hclen60 : certBytes.length < 2 ^ 60)
    (hauxB : cert.hdr.layout.auxOff + cert.hdr.auxBytes.toNat ≤ certBytes.length)
    (habEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (haxEq : auxBytes.toNat = cert.hdr.auxBytes.toNat)
    (hsoffStep : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hswLen32' : st.subWorkLen.toNat < 2 ^ 32)
    (hlpOffLe' : lpOff.toNat ≤ cert.hdr.auxBytes.toNat)
    (hlpLenLe : lpLen.toNat ≤ cert.hdr.auxBytes.toNat - lpOff.toNat) (hlpGe16 : 16 ≤ lpLen.toNat)
    (hlpPtrEq : st.certPtr + auxBase + lpOff =
      st.certPtr + BitVec.ofNat 64 (cert.hdr.layout.auxOff + lpOff.toNat))
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mem)
    (hcbMem : (bytes st.certPtr certBytes ⋆ Rcb) mem)
    (hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m')
    (hQ : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ step' pws, cert.steps[stepIdx]? = some step' ∧
          (routeAuxSubKind step'.hdr.opc step'.hdr.flags = some .lfk1 ∧
            Spec.LfkUnsatWitness pws ∨
           routeAuxSubKind step'.hdr.opc step'.hdr.flags = some .ord1 ∧
            Spec.OrderUnsatWitness pws)) ∧
        StepConclSound prob cert factTerms stepIdx) → Q (rc, ()) m') :
    wp Γ Q X
      (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var lcLen, Arg.imm 0, ())) fun p =>
       .jnz (Arg.var p.fst) (.ret (Arg.imm 0, ()))
       (.call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
          (Arg.var (st.certPtr + auxBase + lpOff), Arg.imm 0, ()) fun p =>
        .call (as := [i64, i64]) (bs := [i64]) "sc_rd64"
          (Arg.var (st.certPtr + auxBase + lpOff), Arg.imm 8, ()) fun p_1 =>
        .let_ (Op.mk (.and i64) (Arg.var p.fst, Arg.imm 4294967295, ())) fun p_2 =>
        .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var p_2.fst, Arg.imm 826561103, ()))
          fun p_3 => .jnz (Arg.var p_3.fst) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.lshr i64) (Arg.var p.fst, Arg.imm 32, ())) fun p =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p.fst, Arg.imm 0, ())) fun p_4 =>
         .jnz (Arg.var p_4.fst) (.ret (Arg.imm 0, ()))
         (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p.fst, Arg.imm 4096, ()))
            fun p_5 => .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0, ()))
          (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p_1.fst, Arg.imm 67108864, ()))
             fun p_6 => .jnz (Arg.var p_6.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.var p_1.fst, ())) fun p_7 =>
            .let_ (Op.mk (.add i64) (Arg.imm 2, Arg.var p_7.fst, ())) fun p_8 =>
            .let_ (Op.mk (.mul i64) (Arg.var p_8.fst, Arg.imm 8, ())) fun p_9 =>
            .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var lpLen, Arg.var p_9.fst, ()))
              fun p_10 => .jnz (Arg.var p_10.fst) (.ret (Arg.imm 0, ()))
            (.let_ (Op.mk (.add i64) (Arg.var lpOff, Arg.var lpLen, ())) fun p_11 =>
             .call (as := [i64]) (bs := [i64]) "sc_align8" (Arg.var p_11.fst, ()) fun p_12 =>
             .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p_12.fst, Arg.var auxBytes,
               ())) fun p_13 => .jnz (Arg.var p_13.fst) (.ret (Arg.imm 0, ()))
             (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 2, ())) fun p_14 =>
              .let_ (Op.mk (.mul i64) (Arg.var p_14.fst, Arg.imm 4, ())) fun p_15 =>
              .let_ (Op.mk (.sub i64) (Arg.var auxBytes, Arg.var p_12.fst, ())) fun p_16 =>
              .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p_15.fst, Arg.var p_16.fst,
                ())) fun p_17 => .jnz (Arg.var p_17.fst) (.ret (Arg.imm 0, ()))
              (.let_ (Op.mk (.add i64) (Arg.var st.certPtr, Arg.var auxBase, ())) fun p_18 =>
               .let_ (Op.mk (.add i64) (Arg.var p_18.fst, Arg.var p_12.fst, ())) fun p_19 =>
               .call (as := [i64, i64]) (bs := [i64]) "sc_rd32" (Arg.var p_19.fst, Arg.imm 0, ())
                 fun p_20 =>
               .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var p_20.fst, Arg.imm 1, ()))
                 fun p_21 => .jnz (Arg.var p_21.fst) (.ret (Arg.imm 0, ()))
               (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p_22 =>
                .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_validate_vmap"
                  (Arg.var st.probPtr, Arg.var p_19.fst, Arg.var p_22.fst, Arg.imm 1,
                    Arg.var p_20.fst, ()) fun p_23 =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_23.fst, Arg.imm 0, ()))
                  fun p_24 => .jnz (Arg.var p_24.fst) (.ret (Arg.imm 0, ()))
                (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 112, ())) fun p_25 =>
                 .load i64 (Arg.var p_25.fst) fun ld =>
                 .let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.imm 1, ())) fun p_26 =>
                 .let_ (Op.mk (.mul i64) (Arg.var p_26.fst, Arg.imm 8, ())) fun p_27 =>
                 .let_ (Op.mk (.add i64) (Arg.var p_27.fst, Arg.imm 1088, ())) fun p_28 =>
                 .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var ld, Arg.var p_28.fst, ()))
                   fun p_29 => .jnz (Arg.var p_29.fst) (.ret (Arg.imm 0, ()))
                 (.let_ (Op.mk (.shl i64) (Arg.var p_20.fst, Arg.imm 32, ())) fun p_30 =>
                  .let_ (Op.mk (.or i64) (Arg.var p.fst, Arg.var p_30.fst, ())) fun p_31 =>
                  .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun p_32 =>
                  .load i64 (Arg.var p_32.fst) fun ld =>
                  .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 104, ())) fun p_33 =>
                  .load i64 (Arg.var p_33.fst) fun ld_1 =>
                  .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var ld_1, ())) fun p_34 =>
                  .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "sc_check_ord_edges"
                    (Arg.var st.workPtr, Arg.var soff, Arg.var (st.certPtr + auxBase + lpOff),
                      Arg.var p_19.fst, Arg.var p_31.fst, Arg.var p_34.fst, ()) fun p_35 =>
                  .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_35.fst, Arg.imm 0, ()))
                    fun p_36 => .jnz (Arg.var p_36.fst) (.ret (Arg.imm 0, ()))
                  (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun p_37 =>
                   .load i64 (Arg.var p_37.fst) fun ld =>
                   .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 104, ())) fun p_38 =>
                   .load i64 (Arg.var p_38.fst) fun ld_2 =>
                   .let_ (Op.mk (.add i64) (Arg.var ld, Arg.var ld_2, ())) fun p_39 =>
                   .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 112, ())) fun p_40 =>
                   .load i64 (Arg.var p_40.fst) fun ld =>
                   .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
                     "order_check_unsat_bytes"
                     (Arg.var (st.certPtr + auxBase + lpOff), Arg.var lpLen, Arg.imm 0, Arg.imm 0,
                       Arg.var p_39.fst, Arg.var ld, ()) fun p_41 =>
                   .group (sig := [[i64]])
                     (fun _ => .cons (fun (p : Tup Val [i64]) => .ret (Arg.var p.fst, ())) .nil)
                     fun Js =>
                   .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var p_41.fst, Arg.imm 1, ()))
                     fun p_42 => .jnz (Arg.var p_42.fst)
                       (.jump Js.fst (Arg.imm 1, ())) (.jump Js.fst (Arg.imm 0, ())))))))))))))))
      mem := by
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨_, _, ⟨_, hc32⟩, _, ⟨_, hc104⟩, ⟨_, hc112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by unfold CheckMem at hm; framecalc using hm)
  refine wp_let_cmp_ne_imm_ret0 hret0M fun _ => ?_
  have hlpSlice := bytes_split_sliceBytes st.certPtr certBytes
    (cert.hdr.layout.auxOff + lpOff.toNat) lpLen.toNat (by omega) (by omega)
  let lpBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + lpOff.toNat) lpLen.toNat
  have hlpBLen : lpBytes.length = lpLen.toNat := by
    simp only [lpBytes, sliceBytes, List.length_take, List.length_drop]; omega
  obtain ⟨Rlp, hlpBMem⟩ : ∃ Rlp, (bytes (st.certPtr + auxBase + lpOff) lpBytes ⋆ Rlp) mem := by
    rw [hlpSlice] at hcbMem; rw [hlpPtrEq]; exact ⟨_, by framecalc using hcbMem⟩
  refine wp_rd64_imm hRd64 hlpBMem (by omega) (by change 0 + 8 ≤ _; omega) ?_
  refine wp_rd64_imm hRd64 hlpBMem (by omega) (by change 8 + 8 ≤ _; omega) ?_
  have hoh0R := rd64Bv64_eq_rd64Bs_of_off lpBytes (0 : BitVec 64) 0 rfl
  have hneR := rd64Bv64_eq_rd64Bs_of_off lpBytes (8 : BitVec 64) 8 rfl
  generalize hgoh0 : rd64Bv64 lpBytes (0 : BitVec 64).toNat = oh0Bv
  generalize hgne : rd64Bv64 lpBytes (8 : BitVec 64).toNat = neBv
  rw [hgoh0] at hoh0R; rw [hgne] at hneR; clear hgoh0 hgne hlpBMem Rlp; dsimp only
  refine wp_let_and_ne_imm_ret0 hret0M fun _ => ?_
  refine wp_let_lshr_imm (n := 32) rfl (by decide) ?_; dsimp only
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hnvNe0 => ?_
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hnvLe' => ?_
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hneLe' => ?_
  refine wp_let_ord_len_ret0 hret0M fun hlpEq => ?_
  refine wp_let_add_align8 hAlign8 ?_; dsimp only
  let nVars := (oh0Bv >>> (32 : Nat)).toNat
  change nVars ≤ 4096 at hnvLe'
  change neBv.toNat ≤ 0x4000000 at hneLe'
  obtain ⟨hnvPos, hnvLe, hneLe, hlpExact, hlpAdd⟩ := ord_header_bounds
    (lpOff := lpOff) (auxBytes := cert.hdr.auxBytes.toNat) (by omega) (by omega)
    hnvNe0 (Nat.not_lt.mpr hnvLe') (Nat.not_lt.mpr hneLe') hlpEq
  have hvaEq : (scAlign8Bv (lpOff + lpLen)).toNat = align8 (lpOff + lpLen).toNat :=
    scAlign8Bv_toNat (by rw [hlpAdd]; omega)
  generalize hgvo : scAlign8Bv (lpOff + lpLen) = vmapOff
  rw [hgvo] at hvaEq; clear hgvo
  refine wp_let_vmap_bounds_ret0 hret0M fun hvoLe' hvmLenB => ?_; dsimp only
  have hvoGe : lpOff.toNat + lpLen.toNat ≤ vmapOff.toNat := by unfold align8 at hvaEq; omega
  have hvoLe : vmapOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have hvmLenLe : (nVars + 2) * 4 ≤ cert.hdr.auxBytes.toNat - vmapOff.toNat := by
    change (((oh0Bv >>> (32 : Nat)) + 2#64) * 4#64).toNat ≤ (auxBytes - vmapOff).toNat at hvmLenB
    have ha2 : ((oh0Bv >>> (32 : Nat)) + 2#64).toNat = nVars + 2 := by
      rw [bv64_add_toNat_eq (by change nVars + 2 < 2 ^ 64; omega)]; rfl
    rw [bv64_sub_toNat_eq (by omega), bv64_mul4_toNat_fast (by rw [ha2]; omega), ha2] at hvmLenB
    omega
  let vmapLen := 4 * (2 + nVars)
  let vmapBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + vmapOff.toNat) vmapLen
  obtain ⟨hvmBLen, ⟨Rvm, hvmBMem⟩, ⟨R1, hpbVmMem⟩⟩ := lfk_vmap_slice_mem habEq
    (vmapOff := vmapOff) (vmapLen := vmapLen)
    (by dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega) hclen60 hm
  refine wp_rd32_imm hRd32 hvmBMem (by omega) (by change 0 + 4 ≤ _; omega) ?_
  generalize hgas : rd32Bv64 vmapBytes (0 : BitVec 64).toNat = arithSortBv
  clear hgas hvmBMem Rvm; dsimp only
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hasLe => ?_; change arithSortBv.toNat ≤ 1 at hasLe
  have hnv1 : ((oh0Bv >>> (32 : Nat)) + 1).toNat = nVars + 1 := bv64_toNat_add_one (by omega)
  refine wp_let_add_imm ?_; dsimp only
  refine wp_validate_vmap_at hVmap hpbVmMem hprob hwf (by rw [hnv1]; omega)
    (by rw [hnv1]; change 1 ≤ _; omega) hasLe
    (by rw [hvmBLen, hnv1]; dsimp only [vmapLen]; omega) fun rVm hrVm01 hrVmOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hrVmNe => ?_
  have hvmapOk' := vmapOk_toNat_iff (nv := nVars + 1)
    (fun v hv1 hvLt => hrVmOk (hrVm01.resolve_left hrVmNe) v hv1 (by rw [hnv1]; omega))
  clear hpbVmMem R1
  refine wp_let_swlen_ord_check_ret0 hc112 hret0M fun hswB => ?_
  refine wp_let_pack32 ?_; dsimp only
  refine wp_load_cell64_off hc32 ?_
  refine wp_load_cell64_off hc104 ?_
  refine wp_let_add_var ?_; dsimp only
  have hswGe : (nVars + 1) * 8 + 1088 ≤ st.subWorkLen.toNat := by
    change (((oh0Bv >>> (32 : Nat)) + 1) * 8#64 + 1088#64).toNat ≤ _ at hswB
    rw [bv64_add_toNat_eq (by
      rw [bv64_mul8_toNat_fast (by rw [hnv1]; omega), hnv1]; change _ + 1088 < 2 ^ 64; omega),
      bv64_mul8_toNat_fast (by rw [hnv1]; omega), hnv1] at hswB
    change 8 * (nVars + 1) + 1088 ≤ _ at hswB; omega
  obtain ⟨ordWs, hordWsLen, hordBo⟩ :=
    Linarith.exists_words (2 + 2 * neBv.toNat) lpBytes (by omega)
  have hordNe : (ordWs.getD 1 0#64).toNat = neBv.toNat := by
    have h1 := bytesOf_i64_getD_rd64Bs (bs := lpBytes) hordBo (k := 1) (by omega)
    rw [← congrArg BitVec.toNat h1, ← hneR]
  obtain ⟨Re, hmOrdE, hOrdEBack⟩ := ord_edges_mem_pack habEq
    (lpOff := lpOff) (vmapOff := vmapOff) (lpLen := lpLen.toNat) (vmapLen := vmapLen)
    (nVars := nVars) (by omega) (by dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega)
    hvoGe hclen60 (by dsimp only [nVars] at hswGe ⊢; omega) (by omega) hm
  have hpk := bv64_pack32_toNat (a := oh0Bv >>> (32 : Nat)) (b := arithSortBv)
    (by omega) (by omega)
  refine wp_check_ord_edges_at hOrdE hprob hwf htyp hcert hcdag hnpn hsiEq.symm
    hstepAt hconclLt hftLen hsoffStep hpk.1 hpk.2 hnvPos hnvLe hasLe hvmBLen
    hordBo (by omega) (by omega) hvmapOk' hmOrdE fun rcE mlE h01 hmE' hokE => ?_
  have hmFullE := hOrdEBack mlE hmE'
  refine wp_let_cmp_eq_imm_ret0 (hret0 mlE hmFullE) fun hrcENe => ?_
  have hrcE1 : rcE = 1#64 := h01.resolve_left hrcENe
  obtain ⟨wb, Ford, hwbLen, hmOrd, hOrdBack⟩ := ord_call_mem_pack habEq
    (lpOff := lpOff) (lpLen := lpLen.toNat) (by omega) hclen60 hmFullE
  obtain ⟨_, _, ⟨_, hc32E⟩, _, ⟨_, hc104E⟩, ⟨_, hc112E⟩⟩ :=
    sundanceStateAt_fields (m := mlE) (by unfold CheckMem at hmFullE; framecalc using hmFullE)
  refine wp_load_cell64_off hc32E ?_; refine wp_load_cell64_off hc104E ?_
  refine wp_let_add_var ?_; dsimp only; refine wp_load_cell64_off hc112E ?_
  refine wp_order_check_bytes_at hOrd hmOrd hlpBLen.symm hwbLen.symm
    (by rw [hlpBLen]; omega) (by rw [hwbLen]; omega) fun ordR wb' mlF hwb'Len hmF hordOk => ?_
  have hmF' := hOrdBack wb' mlF hwb'Len hmF
  refine wp_ret_val_grp fun Jr hJr => ?_
  exact wp_let_eq1_jump hJr (fun ho1 => by
    obtain ⟨pws, hpwsBo, hwit⟩ := hordOk ho1
    exact hQ 1#64 mlF (Or.inr rfl) hmF' fun _ =>
      ord_branch_sound hwf htyp hstepAt hconclLt hroute hordBo hpwsBo hwit (hokE hrcE1))
    (fun _ => hret0 mlF hmF')

theorem sc_check_sub_lfk_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hVmap : Γ.Has "sc_validate_vmap" scValidateVmapSpec)
    (hJust : Γ.Has "sc_justify_lfk_hyp" scJustifyLfkHypSpec)
    (hOrdE : Γ.Has "sc_check_ord_edges" scCheckOrdEdgesSpec)
    (hLfk : Γ.Has "lfk_check_bytes" lfkCheckBytesSpec)
    (hOrd : Γ.Has "order_check_unsat_bytes" orderCheckBytesSpec) :
    ∀ xs m Q X, scCheckSubLfkSpec xs m Q X →
      Func.wp Γ sc_check_sub_lfk_body xs m Q X := by
  rintro ⟨statePtr, stepIdxBv, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hstPtr, hsiEq, hstepLt, hinv, hm, hQ⟩
  subst hstPtr
  unfold Func.wp sc_check_sub_lfk_body
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hclen60 := hcv.len_lt; have hclen64 := hcv.len_64
  have hch := hcv.hdr_eq; have hstepB := hcv.step_bound; have hauxB := hcv.aux_bound
  have hswLt32 : cert.hdr.stepWords.toNat < 2 ^ 32 := UInt32.toNat_lt_size _
  have hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m' := fun m' hm' =>
    hQ 0#64 m' (Or.inl rfl) hm' (fun hc => absurd hc (by decide))
  have hret0M : Q (0#64, ()) mem := hret0 mem hm
  obtain ⟨⟨_, hcell0⟩, ⟨_, hcell16⟩, ⟨_, hcell32⟩, ⟨_, hcell48⟩, ⟨_, hcell104⟩, ⟨_, hcell112⟩⟩ :=
    sundanceStateAt_fields (m := mem) (by unfold CheckMem at hm; framecalc using hm)
  obtain ⟨Rcb, hcbMem⟩ : ∃ Rcb, (bytes st.certPtr certBytes ⋆ Rcb) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  dsimp only
  refine wp_load_cell64_0 hcell0 ?_; refine wp_load_cell64_off hcell16 ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 32 + 4 ≤ _; omega) ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 44 + 4 ≤ _; omega) ?_
  have hstoEq := certSecOff_bv64_toNat hch (5 : BitVec 64)
    (by change cert.hdr.layout.stepOff < 2 ^ 64; omega)
  have habEq := certSecOff_bv64_toNat hch (6 : BitVec 64)
    (by change cert.hdr.layout.auxOff < 2 ^ 64; omega)
  have hswEq := rd32Bv64_eq_of_off (32 : BitVec 64) rfl hcv.stepWords_eq
  have haxEq := rd32Bv64_eq_of_off (44 : BitVec 64) rfl hcv.auxBytes_eq
  generalize hgso : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
    (5 : BitVec 64).toNat) = stepOff
  generalize hgsw : rd32Bv64 certBytes (32 : BitVec 64).toNat = stepWords
  generalize hgab : BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout
    (6 : BitVec 64).toNat) = auxBase
  generalize hgax : rd32Bv64 certBytes (44 : BitVec 64).toNat = auxBytes
  rw [hgso] at hstoEq; rw [hgsw] at hswEq; rw [hgab] at habEq; rw [hgax] at haxEq
  clear hgso hgsw hgab hgax; dsimp only
  change stepOff.toNat = cert.hdr.layout.stepOff at hstoEq
  change auxBase.toNat = cert.hdr.layout.auxOff at habEq
  refine wp_findStep_at hFindStep hcbMem (by omega) (by omega) hclen60 fun soff hsoffOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hsoffNe => ?_
  obtain ⟨pos, hposEq, hposEnd, hsoffVal⟩ := hsoffOk hsoffNe
  have hsoffNat : soff.toNat = cert.hdr.layout.stepOff + 4 * pos := by
    rw [hsoffVal, BitVec.toNat_ofNat, hstoEq]; exact Nat.mod_eq_of_lt (by omega)
  have hsoffStep : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat := by
    rw [hsoffNat, hposEq, hstoEq]
  obtain ⟨step, hstepAt, hwEnd, hopcW, hflgW, hconclW, hnpW, hnaW, _, _, _, _, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  refine wp_rd32_at hRd32 hcbMem hclen60 (by change soff.toNat + 4 ≤ _; omega) ?_; dsimp only
  have hs4 : (soff + 4#64).toNat = soff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have hs8 : (soff + 8#64).toNat = soff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have hs12 : (soff + 12#64).toNat = soff.toNat + 12 :=
    bv64_add_toNat_eq (by change _ + 12 < _; omega)
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 4#64).toNat + 4 ≤ _; rw [hs4]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 8#64).toNat + 4 ≤ _; rw [hs8]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 12#64).toNat + 4 ≤ _; rw [hs12]; omega) ?_; dsimp only
  have hopcE := rd32Bv64_u16_of_off soff (by rw [hsoffStep]; omega) hopcW
  have hflgE := rd32Bv64_hi16_u16_of_off soff (by rw [hsoffStep]; omega) hflgW
  have hconclE := rd32Bv64_u32_of_off (soff + 4#64) (by rw [hs4, hsoffStep]; omega) hconclW
  have hnpE := rd32Bv64_u32_of_off (soff + 8#64) (by rw [hs8, hsoffStep]; omega) hnpW
  have hnaE := rd32Bv64_u32_of_off (soff + 12#64) (by rw [hs12, hsoffStep]; omega) hnaW
  generalize hgw0 : rd32Bv64 certBytes soff.toNat = w0Bv
  generalize hgc : rd32Bv64 certBytes (soff + 4).toNat = conclBv
  generalize hgnp : rd32Bv64 certBytes (soff + 8).toNat = npBv
  generalize hgna : rd32Bv64 certBytes (soff + 12).toNat = naBv
  change (rd32Bv64 certBytes soff.toNat &&& 65535#64).toNat = _ at hopcE
  change (rd32Bv64 certBytes soff.toNat >>> (16 : Nat)).toNat = _ at hflgE
  change (rd32Bv64 certBytes (soff + 4).toNat).toNat = _ at hconclE
  change (rd32Bv64 certBytes (soff + 8).toNat).toNat = _ at hnpE
  change (rd32Bv64 certBytes (soff + 12).toNat).toNat = _ at hnaE
  rw [hgw0] at hopcE hflgE; rw [hgc] at hconclE; rw [hgnp] at hnpE; rw [hgna] at hnaE
  clear hgw0 hgc hgnp hgna
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hopcB => ?_
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hflgB => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hnaB => ?_
  refine wp_load_cell64_off hcell48 ?_; refine wp_let_cmp_uge_ret0 hret0M fun hconclB => ?_
  refine wp_load_cell64_off hcell112 ?_; refine wp_let_cmp_uge_imm_ret0 hret0M fun hswLen32 => ?_
  refine wp_load_cell64_off hcell48 ?_
  have hopcEq : step.hdr.opc.toNat = 0x0084 := by
    have h := congrArg BitVec.toNat hopcB; change (w0Bv &&& 65535#64).toNat = 132 at h; omega
  have hflgLe : step.hdr.flags.toNat ≤ 1 := by
    change (w0Bv >>> (16 : Nat)).toNat ≤ 1 at hflgB; omega
  have hnaEq : step.hdr.nArg.toNat = 4 := by rw [← hnaE, hnaB]; rfl
  have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by omega
  have hswLen32' : st.subWorkLen.toNat < 2 ^ 32 := hswLen32
  obtain ⟨Rpb, hpbMem⟩ : ∃ Rpb, (bytes st.probPtr probBytes ⋆ Rpb) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  refine wp_check_prob_typed_at hTyped hpbMem hprob hwf hnpn fun rTyp hrTyp01 hrTypOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hrTypNe => ?_
  have htyp : ProbTyped prob := hrTypOk (hrTyp01.resolve_left hrTypNe)
  let ao := soff + (4#64 + npBv) * 4#64
  have haoff : ao.toNat = soff.toNat + 4 * (4 + step.hdr.nPrem.toNat) := by
    have h4np : (4#64 + npBv).toNat = 4 + step.hdr.nPrem.toNat := by
      rw [bv64_add_toNat_eq (by change 4 + npBv.toNat < 2 ^ 64; omega)]; change 4 + _ = _; omega
    have hm4 : ((4#64 + npBv) * 4#64).toNat = 4 * (4 + step.hdr.nPrem.toNat) := by
      rw [bv64_mul_toNat_eq (by rw [h4np]; change _ * 4 < 2 ^ 64; omega), h4np]
      change _ * 4 = _; omega
    rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4]
  clear hpbMem Rpb hcell0 hcell16 hcell48
  refine wp_let_aoff ?_; dsimp only
  have ha4 : (ao + 4#64).toNat = ao.toNat + 4 :=
    bv64_add_toNat_eq (by rw [haoff]; change _ + 4 < 2 ^ 64; omega)
  have ha8 : (ao + 8#64).toNat = ao.toNat + 8 :=
    bv64_add_toNat_eq (by rw [haoff]; change _ + 8 < 2 ^ 64; omega)
  have ha12 : (ao + 12#64).toNat = ao.toNat + 12 :=
    bv64_add_toNat_eq (by rw [haoff]; change _ + 12 < 2 ^ 64; omega)
  refine wp_rd32_at hRd32 hcbMem hclen60
    (by change ao.toNat + 4 ≤ _; rw [haoff]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (ao + 4#64).toNat + 4 ≤ _; rw [ha4, haoff]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (ao + 8#64).toNat + 4 ≤ _; rw [ha8, haoff]; omega) ?_
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (ao + 12#64).toNat + 4 ≤ _; rw [ha12, haoff]; omega) ?_
  generalize hglpo : rd32Bv64 certBytes (soff + (4 + npBv) * 4).toNat = lpOff
  generalize hglpl : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + 4).toNat = lpLen
  generalize hglco : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + 8).toNat = lcOff
  generalize hglcl : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + 12).toNat = lcLen
  clear hglpo hglpl hglco hglcl ha4 ha8 ha12 haoff ao; dsimp only
  refine wp_let_cmp_ugt_ret0 hret0M fun hlpOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hlpLenLe' => ?_
  refine wp_let_and_ne0_ret0 hret0M fun hlpAnd0 => ?_
  refine wp_let_cmp_ult_imm_ret0 hret0M fun hlpGe16 => ?_; change 16 ≤ lpLen.toNat at hlpGe16
  refine wp_let_add2 ?_; dsimp only
  have hlpOffLe' : lpOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
  have hlpLenLe : lpLen.toNat ≤ cert.hdr.auxBytes.toNat - lpOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hlpLenLe'; omega
  have hlpMod8 : lpLen.toNat % 8 = 0 := bv64_and7_eq0_mod8 hlpAnd0
  have hlpPtrEq : st.certPtr + auxBase + lpOff =
      st.certPtr + BitVec.ofNat 64 (cert.hdr.layout.auxOff + lpOff.toNat) :=
    bv64_add_ofNat2_fast st.certPtr auxBase lpOff habEq rfl (by omega)
  refine wp_let_cmp_eq_imm_split (fun hflg0 => ?_) (fun hflgNe0 => ?_)
  · -- Branch `flags == 0` (`LFK1`)
    have hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .lfk1 :=
      (lfk_route_ok hopcEq).1 (by
        have h := congrArg BitVec.toNat hflg0; change (w0Bv >>> (16 : Nat)).toNat = 0 at h; omega)
    refine wp_let_cmp_ugt_ret0 hret0M fun hlcOffLe => ?_
    refine wp_let_sub_ugt_ret0 hret0M fun hlcLenLe' => ?_
    refine wp_let_and_ne0_ret0 hret0M fun hlcAnd0 => ?_
    refine wp_let_cmp_ult_imm_ret0 hret0M fun hlcGe16 => ?_; change 16 ≤ lcLen.toNat at hlcGe16
    have hlcOffLe' : lcOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
    have hlcLenLe : lcLen.toNat ≤ cert.hdr.auxBytes.toNat - lcOff.toNat := by
      rw [bv64_sub_toNat_eq (by omega)] at hlcLenLe'; omega
    have hlcMod8 : lcLen.toNat % 8 = 0 := bv64_and7_eq0_mod8 hlcAnd0
    refine wp_join_grp_mem (fun () =>
      lpOff.toNat + lpLen.toNat ≤ lcOff.toNat ∨ lcOff.toNat + lcLen.toNat ≤ lpOff.toNat) ?_ ?_
    · rintro ⟨⟩ hdisj
      have hlpSlice := bytes_split_sliceBytes st.certPtr certBytes
        (cert.hdr.layout.auxOff + lpOff.toNat) lpLen.toNat (by omega) (by omega)
      let lpBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + lpOff.toNat) lpLen.toNat
      have hlpBLen : lpBytes.length = lpLen.toNat := by
        simp only [lpBytes, sliceBytes, List.length_take, List.length_drop]; omega
      obtain ⟨Rlp, hlpBMem⟩ : ∃ Rlp, (bytes (st.certPtr + auxBase + lpOff) lpBytes ⋆ Rlp) mem := by
        rw [hlpSlice] at hcbMem; rw [hlpPtrEq]; exact ⟨_, by framecalc using hcbMem⟩
      refine wp_rd64_imm hRd64 hlpBMem (by omega) (by change 0 + 8 ≤ _; omega) ?_
      refine wp_rd64_imm hRd64 hlpBMem (by omega) (by change 8 + 8 ≤ _; omega) ?_
      have hh0R := rd64Bv64_eq_rd64Bs_of_off lpBytes (0 : BitVec 64) 0 rfl
      have hh1R := rd64Bv64_eq_rd64Bs_of_off lpBytes (8 : BitVec 64) 8 rfl
      generalize hgh0 : rd64Bv64 lpBytes (0 : BitVec 64).toNat = h0Bv
      generalize hgh1 : rd64Bv64 lpBytes (8 : BitVec 64).toNat = h1Bv
      rw [hgh0] at hh0R; rw [hgh1] at hh1R; clear hgh0 hgh1 hlpBMem Rlp; dsimp only
      refine wp_let_and_ne_imm_ret0 hret0M fun _ => ?_
      refine wp_let_lshr_imm (n := 32) rfl (by decide) ?_
      refine wp_let_and_imm ?_; dsimp only
      refine wp_let_cmp_eq_imm_ret0 hret0M fun hnvNe0 => ?_
      refine wp_let_cmp_ugt_imm_ret0 hret0M fun hnvLe' => ?_
      change (h0Bv >>> (32 : Nat)).toNat ≤ 4096 at hnvLe'
      refine wp_let_cmp_eq_imm_ret0 hret0M fun hnhNe0 => ?_
      have hnvPos : 0 < (h0Bv >>> (32 : Nat)).toNat := bv64_ne0_toNat_pos hnvNe0
      have hnhPos : 0 < (h1Bv &&& 0xFFFFFFFF#64).toNat := bv64_ne0_toNat_pos hnhNe0
      refine wp_join_grp_mem (fun (endAb, ()) =>
        lpOff.toNat + lpLen.toNat ≤ endAb.toNat ∧
        lcOff.toNat + lcLen.toNat ≤ endAb.toNat ∧
        endAb.toNat ≤ cert.hdr.auxBytes.toNat) ?_ ?_
      · rintro ⟨endAb, ⟨⟩⟩ ⟨hendLp, hendLc, hendLe⟩
        refine wp_align8_at hAlign8 ?_; dsimp only
        have hvaEq : (scAlign8Bv endAb).toNat = align8 endAb.toNat :=
          scAlign8Bv_toNat (by omega)
        generalize hgvo : scAlign8Bv endAb = vmapOff
        rw [hgvo] at hvaEq; clear hgvo
        refine wp_let_vmap_bounds_ret0 hret0M fun hvoLe hvmLenB => ?_; dsimp only
        let nVars := (h0Bv >>> (32 : Nat)).toNat
        let nHyps := (h1Bv &&& 0xFFFFFFFF#64).toNat
        let vmapLen := 4 * (1 + nVars)
        have hvoGe : endAb.toNat ≤ vmapOff.toNat := by unfold align8 at hvaEq; omega
        have hvoLe' : vmapOff.toNat ≤ cert.hdr.auxBytes.toNat := by omega
        have hvmLenLe : (nVars + 1) * 4 ≤ cert.hdr.auxBytes.toNat - vmapOff.toNat := by
          change (((h0Bv >>> (32 : Nat)) + 1#64) * 4#64).toNat ≤
            (auxBytes - vmapOff).toNat at hvmLenB
          rw [bv64_sub_toNat_eq (by omega),
            bv64_mul_toNat_eq (by rw [bv64_toNat_add_one (by omega)]; change _ * 4 < 2 ^ 64; omega),
            bv64_toNat_add_one (by omega)] at hvmLenB
          change (nVars + 1) * 4 ≤ _ at hvmLenB; omega
        let vmapBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + vmapOff.toNat) vmapLen
        obtain ⟨hvmBLen, ⟨Rvm, hvmBMem⟩, ⟨R1, hpbVmMem⟩⟩ := lfk_vmap_slice_mem habEq
          (vmapOff := vmapOff) (vmapLen := vmapLen)
          (by dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega) hclen60 hm
        refine wp_rd32_imm hRd32 hvmBMem (by omega) (by change 0 + 4 ≤ _; omega) ?_
        generalize hgas : rd32Bv64 vmapBytes (0 : BitVec 64).toNat = arithSortBv
        clear hgas hvmBMem Rvm; dsimp only
        refine wp_let_cmp_ugt_imm_ret0 hret0M fun hasLe => ?_; change arithSortBv.toNat ≤ 1 at hasLe
        refine wp_validate_vmap_at hVmap hpbVmMem hprob hwf (by omega)
          (by change 1 ≤ _; omega) hasLe (by omega) fun rVm hrVm01 hrVmOk => ?_
        refine wp_let_cmp_eq_imm_ret0 hret0M fun hrVmNe => ?_
        have hvmapOk' := vmapOk_toNat_iff (hrVmOk (hrVm01.resolve_left hrVmNe))
        clear hpbVmMem R1
        refine wp_let_swlen_lfk_ret0 hcell112 hret0M fun hswB => ?_; dsimp only
        have hswGe : nVars * 8 + 1024 ≤ st.subWorkLen.toNat := by
          rw [bv64_add_toNat_eq (by
            rw [bv64_mul8_toNat_fast (by omega)]; change _ + 1024 < 2 ^ 64; omega),
            bv64_mul8_toNat_fast (by omega)] at hswB
          change 8 * nVars + 1024 ≤ _ at hswB; omega
        have hplenW : (lpLen >>> (3 : Nat)).toNat = lpLen.toNat / 8 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        obtain ⟨Floop, hmLoop0, hback⟩ := lfk_loop_mem_split habEq
          (lpOff := lpOff) (vmapOff := vmapOff) (lpLen := lpLen.toNat) (vmapLen := vmapLen)
          (by omega) (by dsimp only [vmapLen, nVars] at hvmLenLe ⊢; omega) (by omega) hclen60 hm
        refine wp_loop_inv (ts := [i64, i64])
          (SubLfkHypLoopInv st prob cert probBytes certBytes vmapBytes lpBytes factTerms
            stepIdxBv.toNat step.hdr.concl (st.certPtr + auxBase + vmapOff)
            (st.certPtr + auxBase + lpOff) nVars arithSortBv.toNat nHyps
            (lpLen.toNat / 8) Floop)
          (fun (_, hi, ()) _ => nHyps - hi.toNat) ?_ ?_
        · rintro Jh hJh; simp only [wp]
          exact hJh (2#64, 0#64, ()) mem ⟨Nat.zero_le _, by change 2 ≤ _; omega, hmLoop0,
            [], rfl, rfl, rfl, fun _ h => by simp at h, fun _ _ _ h => by cases h⟩
        · rintro Jh ⟨posW, hi, ⟨⟩⟩ mlH ⟨hhiLe, hposLe, hmH, hs, hhsLen, hhsStart, hhsEnd,
            hhsChain, hhsAll⟩ ihH
          try dsimp only [Blocks.get]
          refine wp_let_cmp_ult_split (fun hhiLt => ?_) (fun hhiGe => ?_)
          · have hret0H : Q (0#64, ()) mlH := hret0 mlH (hback mlH hmH)
            refine wp_let_cmp_uge_ret0 hret0H fun hposLt' => ?_
            have hposLt : posW.toNat < lpLen.toNat / 8 := by rw [← hplenW]; exact hposLt'
            obtain ⟨R', hlpBMemH⟩ : ∃ R', (bytes (st.certPtr + auxBase + lpOff) lpBytes ⋆ R') mlH :=
              ⟨_, by framecalc using hmH⟩
            have hp8 : (posW * 8#64).toNat = 8 * posW.toNat := bv64_mul8_toNat_fast (by omega)
            refine wp_let_mul_imm ?_; dsimp only
            refine wp_rd64_at hRd64 hlpBMemH (by omega)
              (by change (posW * 8#64).toNat + 8 ≤ _; rw [hp8]; omega) ?_
            have hhhR := rd64Bv64_eq_rd64Bs_of_off lpBytes (posW * 8#64) (8 * posW.toNat) hp8
            generalize hghh : rd64Bv64 lpBytes (posW * 8#64).toNat = hhdrBv
            rw [hghh] at hhhR; clear hghh hlpBMemH R'; dsimp only
            refine wp_let_lshr_imm (n := 8) rfl (by decide) ?_; dsimp only
            refine wp_let_hhdr_guards_ret0 hret0H fun hkindB hntB hfitB => ?_
            obtain ⟨hntEq, hntLt, hfit, hkindOk⟩ :=
              lfk_parse_hhdr_bounds hhhR hplenW hposLt (by omega) hntB hfitB hkindB
            let nt := (hhdrBv >>> (8 : Nat)).toNat
            obtain ⟨hyp, hhypDec, hhypLen, hhypNt⟩ := subLfk_hyp_decode_from_just
              (by omega) hposLt hntLt hntEq hfit hkindOk
            obtain ⟨Rj, hmJ, hJback⟩ := lfk_hyp_step_mem hp8 (nVars := nVars) (nt := nt)
              (by rw [hlpBLen]; dsimp only [nt]; omega) (by rw [hlpBLen]; omega)
              (by dsimp only [nVars] at hswGe ⊢; omega) (by omega) hmH
            obtain ⟨_, _, ⟨_, hc32L⟩, _, ⟨_, hc104L⟩, _⟩ :=
              sundanceStateAt_fields (m := mlH) (by framecalc using hmH)
            refine wp_let_pack32 ?_; dsimp only
            refine wp_let_mul_imm ?_; dsimp only
            refine wp_let_add_var ?_; dsimp only
            refine wp_load_cell64_off hc32L ?_; refine wp_load_cell64_off hc104L ?_
            refine wp_let_add_var ?_; dsimp only
            have hpk := bv64_pack32_toNat (a := h0Bv >>> (32 : Nat))
              (b := arithSortBv) (by omega) (by omega)
            refine wp_justify_lfk_hyp_at hJust hprob hwf htyp hcert hcdag hnpn
              hsiEq.symm hstepAt hconclLt hftLen hsoffStep hpk.1 hpk.2
              hnvPos (by omega) hasLe hvmBLen (by omega) (by omega)
              (by rw [hhypLen, hhypNt, Nat.mod_eq_of_lt hntLt])
              (by rw [hhypNt]; exact hntLt) hhypDec hvmapOk' hmJ
              fun rcJ mlJ h01 hmJ' hokJ => ?_
            have hmH' := hJback mlJ hmJ'
            refine wp_let_cmp_eq_imm_ret0 (hret0 mlJ (hback mlJ hmH')) fun hrcNe => ?_
            have hrc1 : rcJ = 1#64 := h01.resolve_left hrcNe
            have hhiLt' : hi.toNat < nHyps := hhiLt
            have hnh32 : nHyps < 2 ^ 32 := by
              dsimp only [nHyps]; rw [bv64_and_u32_toNat]; exact Nat.mod_lt _ (by decide)
            refine wp_let_hyp_loop_jump (ihH _ mlJ ?_ ?_)
            · have hhn := bv64_toNat_add_one (x := hi) (by omega)
              change nHyps - (hi + 1#64).toNat < nHyps - hi.toNat; omega
            · exact subLfkHypLoopInv_snoc hhiLt' (by omega) hposLt hntLt
                hntEq hfit (by omega) hmH' hhsLen hhsStart hhsEnd hhsChain hhsAll
                hhypDec (hokJ hrc1)
          · have hhiEq : hi.toNat = nHyps := by
              change nHyps ≤ hi.toNat at hhiGe; omega
            have hret0H : Q (0#64, ()) mlH := hret0 mlH (hback mlH hmH)
            refine wp_let_cmp_ne_ret0 hret0H fun _ => ?_
            obtain ⟨wb, Flk, hwbLen, hmLfk, hFlkBack⟩ := lfk_call_mem_pack habEq
              (by omega) (by omega) hdisj hclen60 (hback mlH hmH)
            have hlcBLen : (sliceBytes certBytes (cert.hdr.layout.auxOff + lcOff.toNat)
                lcLen.toNat).length = lcLen.toNat := by
              simp only [sliceBytes, List.length_take, List.length_drop]; omega
            obtain ⟨_, _, ⟨_, hc32H⟩, _, ⟨_, hc104H⟩, ⟨_, hc112H⟩⟩ :=
              sundanceStateAt_fields (m := mlH) (by framecalc using hmH)
            refine wp_let_add2 ?_; dsimp only
            refine wp_load_cell64_off hc32H ?_; refine wp_load_cell64_off hc104H ?_
            refine wp_let_add_var ?_; dsimp only; refine wp_load_cell64_off hc112H ?_
            refine wp_lfk_check_bytes_at hLfk hmLfk hlpBLen.symm hlcBLen.symm hwbLen.symm
              (by rw [hlpBLen]; omega) (by rw [hlcBLen]; omega) (by rw [hwbLen]; omega)
              fun lfkR wb' mlF hwb'Len hmF hlfkOk => ?_
            have hmF' := hFlkBack wb' mlF hwb'Len hmF
            refine wp_ret_val_grp fun Jr hJr => ?_
            exact wp_let_eq1_jump hJr (fun hl1 => by
              obtain ⟨pws, hpwsBo, hwit⟩ := hlfkOk hl1
              exact hQ 1#64 mlF (Or.inr rfl) hmF' fun _ =>
                lfk_branch_sound hwf htyp hstepAt hconclLt hroute hlpBLen hlpGe16 hlpMod8 hh1R
                  (by rw [hhsLen, hhiEq]) hpwsBo hwit
                  (by cases hs with | nil => trivial | cons hd tl => exact hhsStart)
                  hhsChain hhsAll) (fun _ => hret0 mlF hmF')
      · rintro Je hJe
        have hpA := bv64_add_toNat_eq (a := lpOff) (b := lpLen) (by omega)
        have hcA := bv64_add_toNat_eq (a := lcOff) (b := lcLen) (by omega)
        exact wp_let_max_jump hJe (fun _ => ⟨by omega, by omega, by omega⟩)
          (fun _ => ⟨by omega, by omega, by omega⟩)
    · rintro Jd hJd
      have hpA := bv64_add_toNat_eq (a := lpOff) (b := lpLen) (by omega)
      have hcA := bv64_add_toNat_eq (a := lcOff) (b := lcLen) (by omega)
      exact wp_let_disj_jump hret0M hJd (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by omega))
  · -- Branch `flags == 1` (`ORD1`)
    have hflg1 : step.hdr.flags.toNat = 1 := by
      have : (w0Bv >>> (16 : Nat)).toNat ≠ 0 := fun h => hflgNe0 (BitVec.eq_of_toNat_eq h)
      omega
    have hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .ord1 :=
      (lfk_route_ok hopcEq).2 hflg1
    exact sc_check_sub_lfk_ord1_wp hAlign8 hRd32 hRd64 hVmap hOrdE hOrd hprob hwf htyp hcert
      hcdag hnpn hsiEq hstepAt hconclLt hftLen hroute hclen60 hauxB habEq haxEq hsoffStep
      hswLen32' hlpOffLe' hlpLenLe hlpGe16 hlpPtrEq hm hcbMem hret0 hQ

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
