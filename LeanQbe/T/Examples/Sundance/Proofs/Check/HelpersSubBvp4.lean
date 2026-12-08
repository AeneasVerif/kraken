/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersSubBvp3
import LeanQbe.T.Examples.GrindCheckers.BvPoly.Cert
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import Init.Omega

/-!
# Sundance BVP1 Dispatcher WP Proof (`HelpersSubBvp4`)

FrameCalc WP proof (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for `sc_check_sub_bvp`, linking directly to verified
`GrindCheckers.BvPoly.bvpoly_check_bytes` and routing strictly by `StepOp.subBvp` (`0x0085`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes LeanQbe.T.Frontend.C0
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check.SubBvpLrat
open LeanQbe.T.Examples.Sundance.Proofs.Lib

public section

/-! ## 1. Pure Helpers for `BVP1` Word Decoding, Parsing & Soundness -/

private theorem bvp_route_ok {opc flags : UInt16}
    (ho : opc.toNat = 0x0085) (hf : flags.toNat = 0) :
    opc = StepOp.subBvp.toUInt16 ∧ routeAuxSubKind opc flags = some .bvp1_64 := by
  have ho' : opc = 0x0085 := u16_eq_of_toNat (by simpa using ho)
  have hf' : flags = 0 := u16_eq_of_toNat (by simpa using hf)
  subst ho' hf'; exact ⟨rfl, rfl⟩

private theorem bv_toBytes8_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

private theorem bv_exists_words64 :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytesOf (t := i64) ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := bv_exists_words64 k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++
      bytesOf (t := i64) ws = bs
    rw [hbw, bv_toBytes8_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb; rw [htb]; exact List.take_append_drop 8 bs

private theorem bv_parsePairsAt_split {ws : List (BitVec 64)} :
    ∀ (a b pos : Nat) {xs : List (List BvTerm × List BvTerm)} {endW : Nat},
      parsePairsAt ws (a + b) pos = some (xs, endW) →
      ∃ pos1 ys zs,
        parsePairsAt ws a pos = some (ys, pos1) ∧
        parsePairsAt ws b pos1 = some (zs, endW) ∧ xs = ys ++ zs
  | 0, b, pos, xs, endW, h => by
    rw [Nat.zero_add] at h
    exact ⟨pos, [], xs, rfl, h, rfl⟩
  | a + 1, b, pos, xs, endW, h => by
    rw [Nat.succ_add] at h
    obtain ⟨p, q, p1, p2, rest, hp, hq, hr, rfl⟩ := bv_parsePairsAt_succ_elim h
    obtain ⟨pos1, ys, zs, ha, hb, hEq⟩ := bv_parsePairsAt_split a b p2 hr
    refine ⟨pos1, (p, q) :: ys, zs, ?_, hb, by simp [hEq]⟩
    simp only [parsePairsAt, Option.bind_eq_bind, hp, hq, ha, Option.bind_some]

private theorem bv_parsePolysAt_zero_elim {ws : List (BitVec 64)} {pos endW : Nat}
    {polys : List (List BvTerm)} (h : parsePolysAt ws 0 pos = some (polys, endW)) :
    polys = [] ∧ endW = pos := by
  simp only [parsePolysAt, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

private theorem bv_parsePolysAt_succ_elim {ws : List (BitVec 64)} {k pos endW : Nat}
    {polys : List (List BvTerm)} (h : parsePolysAt ws (k + 1) pos = some (polys, endW)) :
    ∃ p pos1 rest,
      parsePolyAt ws pos = some (p, pos1) ∧
      parsePolysAt ws k pos1 = some (rest, endW) ∧
      polys = p :: rest := by
  simp only [parsePolysAt, Option.bind_eq_bind] at h
  cases hp : parsePolyAt ws pos with
  | none => rw [hp] at h; simp at h
  | some pp =>
    rcases pp with ⟨p, pos1⟩; rw [hp, Option.bind_some] at h
    cases hr : parsePolysAt ws k pos1 with
    | none => rw [hr] at h; simp at h
    | some pr =>
      rcases pr with ⟨rest, pe⟩; rw [hr, Option.bind_some] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨p, pos1, rest, rfl, hr, rfl⟩

private theorem bv_parseProbWords_of_parts {ws : List (BitVec 64)}
    {w mode pos1 pos2 : Nat} {lhs rhs : List (List BvTerm × List BvTerm)}
    {hyps : List (List BvTerm)}
    (h6 : 6 ≤ ws.length) (hmag : ws.getD 0 0#64 = bvPolyMagic)
    (hwEq : (ws.getD 1 0#64).toNat = w) (hw : ValidWidth w)
    (hmEq : (ws.getD 2 0#64).toNat = mode) (hmLe : mode ≤ 1)
    (hm1 : mode = 1 → (ws.getD 3 0#64).toNat = 0 ∧ (ws.getD 4 0#64).toNat = 0)
    (hl : parsePairsAt ws (ws.getD 3 0#64).toNat 6 = some (lhs, pos1))
    (hr : parsePairsAt ws (ws.getD 4 0#64).toNat pos1 = some (rhs, pos2))
    (hh : parsePolysAt ws (ws.getD 5 0#64).toNat pos2 = some (hyps, ws.length)) :
    parseProbWords ws = some ⟨w, mode, lhs, rhs, hyps⟩ := by
  unfold parseProbWords
  have h6' : ¬ ws.length < 6 := by omega
  have hmag' : (ws.getD 0 0#64 != bvPolyMagic) = false := by rw [hmag]; decide
  have hw' : (!(w == 8 || w == 16 || w == 32 || w == 64)) = false := by
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hmGt : ¬ mode > 1 := by omega
  have hm1' : (mode == 1 && ((ws.getD 3 0#64).toNat != 0 ||
      (ws.getD 4 0#64).toNat != 0)) = false := by
    by_cases h : mode = 1
    · obtain ⟨h3, h4⟩ := hm1 h; rw [h, h3, h4]; decide
    · simp [h]
  simp only [h6', hmag', hwEq, hw', hmEq, hmGt, hm1', Bool.false_eq_true, ↓reduceIte,
    Option.bind_eq_bind, hl, hr, hh, Option.bind_some, beq_self_eq_true]

private theorem bv64_ptr_add_ofNat (p a b : BitVec 64) {na : Nat} (ha : a.toNat = na) :
    p + BitVec.ofNat 64 na + BitVec.ofNat 64 b.toNat = p + a + b := by
  rw [← ha, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem bv64_ptr_add2 (p a b : BitVec 64) {na : Nat} (ha : a.toNat = na) :
    p + BitVec.ofNat 64 (na + b.toNat) = p + a + b := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ha, BitVec.ofNat_toNat, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.setWidth_eq]

private theorem bv_cert_split_pref_bp_vmap {certPtr auxBase bpOff vmapOff : BitVec 64}
    {certBytes : List UInt8} {auxOff bpLen vmapLen : Nat}
    (haux : auxBase.toNat = auxOff)
    (hbp : auxOff + bpOff.toNat + bpLen ≤ certBytes.length)
    (hvm : auxOff + vmapOff.toNat + vmapLen ≤ certBytes.length)
    (hdisj : bpOff.toNat + bpLen ≤ vmapOff.toNat)
    (hfit : certBytes.length < 2 ^ 60) :
    ∃ F : Mem 64 → Prop,
      bytes certPtr certBytes =
        (bytes certPtr (certBytes.take auxOff) ⋆
         bytes (certPtr + auxBase + bpOff) (sliceBytes certBytes (auxOff + bpOff.toNat) bpLen) ⋆
         bytes (certPtr + auxBase + vmapOff)
           (sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen) ⋆
         F) := by
  have hauxLe : auxOff ≤ certBytes.length := by omega
  have hsp0 : bytes certPtr certBytes =
      (bytes certPtr (certBytes.take auxOff) ⋆
       bytes (certPtr + BitVec.ofNat 64 auxOff) (certBytes.drop auxOff)) := by
    have h := bytes_split_sliceBytes certPtr certBytes 0 auxOff (by omega) (by omega)
    have h0 : certPtr + BitVec.ofNat 64 0 = certPtr := by bv_omega
    have hsl0 : sliceBytes certBytes 0 auxOff = certBytes.take auxOff := rfl
    have hnil : bytes certPtr (certBytes.take 0) = emp := by
      simp only [List.take_zero]; exact bytes_nil certPtr
    rw [h0, hsl0, Nat.zero_add, hnil] at h
    funext m; apply propext; rw [h]
    exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩
  have hdropL : (certBytes.drop auxOff).length = certBytes.length - auxOff := List.length_drop
  obtain ⟨F0, hsp2⟩ := bytes_split_two_disjoint (certPtr + BitVec.ofNat 64 auxOff)
    (certBytes.drop auxOff) bpOff.toNat bpLen vmapOff.toNat vmapLen
    (by omega) (by omega) (Or.inl hdisj) (by omega)
  have hptrBp := bv64_ptr_add_ofNat certPtr auxBase bpOff haux
  have hptrVm := bv64_ptr_add_ofNat certPtr auxBase vmapOff haux
  have hslBp : sliceBytes (certBytes.drop auxOff) bpOff.toNat bpLen =
      sliceBytes certBytes (auxOff + bpOff.toNat) bpLen := by
    simp only [sliceBytes, List.drop_drop]
  have hslVm : sliceBytes (certBytes.drop auxOff) vmapOff.toNat vmapLen =
      sliceBytes certBytes (auxOff + vmapOff.toNat) vmapLen := by
    simp only [sliceBytes, List.drop_drop]
  rw [hptrBp, hptrVm, hslBp, hslVm] at hsp2
  refine ⟨F0, ?_⟩
  funext m; apply propext; rw [hsp0, hsp2]
  exact ⟨fun hm => by framecalc using hm, fun hm => by framecalc using hm⟩

private theorem bv_cert_split_bp_bc {certPtr auxBase bpOff bcOff : BitVec 64}
    {certBytes : List UInt8} {auxOff bpLen bcLen : Nat}
    (haux : auxBase.toNat = auxOff)
    (hbp : auxOff + bpOff.toNat + bpLen ≤ certBytes.length)
    (hbc : auxOff + bcOff.toNat + bcLen ≤ certBytes.length)
    (hdisj : bpOff.toNat + bpLen ≤ bcOff.toNat ∨ bcOff.toNat + bcLen ≤ bpOff.toNat)
    (hfit : certBytes.length < 2 ^ 60) :
    ∃ F : Mem 64 → Prop,
      bytes certPtr certBytes =
        (bytes (certPtr + auxBase + bpOff) (sliceBytes certBytes (auxOff + bpOff.toNat) bpLen) ⋆
         bytes (certPtr + auxBase + bcOff) (sliceBytes certBytes (auxOff + bcOff.toNat) bcLen) ⋆
         F) := by
  obtain ⟨F, hsp⟩ := bytes_split_two_disjoint certPtr certBytes
    (auxOff + bpOff.toNat) bpLen (auxOff + bcOff.toNat) bcLen
    hbp hbc (by rcases hdisj with h | h <;> first | (left; omega) | (right; omega)) (by omega)
  rw [bv64_ptr_add2 certPtr auxBase bpOff haux, bv64_ptr_add2 certPtr auxBase bcOff haux] at hsp
  exact ⟨F, hsp⟩

/-! ## 2. Small WP Call & Address Combinators -/

private theorem wp_bv_poly_end_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    {buf buflen pos : BitVec 64} {bs : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (array (t := i64) buf bs ⋆ R) m)
    (hlen : buflen.toNat = bs.length) (h30 : bs.length < 2 ^ 30)
    (hk : ∀ r, (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
      pos.toNat < bs.length ∧ r.toNat ≤ bs.length ∧ pos.toNat < r.toNat ∧
      ∃ poly : List BvTerm, parsePolyAt bs pos.toNat = some (poly, r.toNat)) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_poly_end"
      (Arg.var buf, Arg.var buflen, Arg.var pos, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hPE (buf, buflen, pos, ()) m _ X ⟨bs, R, hm, hlen, h30, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_bv_justify_hyp_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hJH : Γ.Has "sc_bv_justify_hyp" scBvJustifyHypSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes polyBytes : List UInt8}
    {factTerms : List (BitVec 32)} {polyWs : List (BitVec 64)}
    {stepIdx : Nat} {step : DecodedStep} {poly : List BvTerm}
    {soff vmapPtr nvAndW polyPtr : BitVec 64} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hcur : st.curStep.toNat = stepIdx) (hstepAt : cert.steps[stepIdx]? = some step)
    (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoff : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hw : ValidWidth ((nvAndW.toNat / 256) % 256))
    (hvmap : BvVmapValid prob vmapBytes (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256))
    (hbo : bytesOf (t := i64) polyWs = polyBytes)
    (hparse : parsePolyAt polyWs 0 = some (poly, polyWs.length))
    (h60 : polyBytes.length < 2 ^ 60) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m)
    (hk : ∀ rc m', (rc = 0#64 ∨ rc = 1#64) →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes polyPtr polyBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ R) m' →
      (rc = 1#64 →
        let vmap := bvVmapFromBytes vmapBytes (nvAndW.toNat % 256)
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          evalPoly (mkBvPolyEnv prob M (defaultVarEnv M) ((nvAndW.toNat / 256) % 256) vmap)
            poly = 0#_) →
      wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_justify_hyp"
      (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndW,
       Arg.var polyPtr, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hJH (st.workPtr, soff, vmapPtr, nvAndW, polyPtr, ()) m _ X
      ⟨st, prob, cert, probBytes, certBytes, vmapBytes, polyBytes, factTerms, polyWs,
       stepIdx, step, poly, R, rfl, hprob, hwf, htyp, hcert, hcdag, hnpn, hcur, hstepAt,
       hconclLt, hftLen, hsoff, hw, hvmap, hbo, hparse, h60, hsw32, hm, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_bv_check_bytes_at {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec)
    {bpPtr bpLen bcPtr bcLen workPtr workLen : BitVec 64}
    {pb cb wb : List UInt8} {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hm : (bytes bpPtr pb ⋆ bytes bcPtr cb ⋆ bytes workPtr wb ⋆ R) m)
    (hpl : bpLen.toNat = pb.length) (hcl : bcLen.toNat = cb.length)
    (hwl : workLen.toNat = wb.length)
    (hp60 : pb.length < 2 ^ 60) (hc60 : cb.length < 2 ^ 60) (hw60 : wb.length < 2 ^ 60)
    (hk : ∀ r wb' m', wb'.length = wb.length → (r = 0#64 ∨ r = 1#64) →
      (bytes bpPtr pb ⋆ bytes bcPtr cb ⋆ bytes workPtr wb' ⋆ R) m' →
      (r = 1#64 → ∃ (ps : List (BitVec 64)) (p : BvPolyProb),
        bytesOf (t := i64) ps = pb ∧ parseProbWords ps = some p ∧ BvPolyValid p) →
      wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_bytes"
      (Arg.var bpPtr, Arg.var bpLen, Arg.var bcPtr, Arg.var bcLen,
       Arg.var workPtr, Arg.var workLen, ()) k) m := by
  simp only [wp]
  exact ⟨fun r m' => wp Γ Q X (k r) m', X,
    hCB (bpPtr, bpLen, bcPtr, bcLen, workPtr, workLen, ()) m _ X
      ⟨pb, cb, wb, R, hm, hpl, hcl, hwl, hp60, hc60, hw60, hk⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem wp_bvp_add3_ptr {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {a b c : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (a + b + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.var b, ())) fun s =>
      .let_ (Op.mk (.add i64) (Arg.var s.fst, Arg.var c, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bvp_pack_nv_w {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nVars width : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (nVars ||| (width <<< (8 : Nat)), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i64) (Arg.var width, Arg.imm 8, ())) fun s =>
      .let_ (Op.mk (.or i64) (Arg.var nVars, Arg.var s.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem bv_pack8_parts {lo hi : BitVec 64} (hlo : lo.toNat < 256) (hhi : hi.toNat < 256) :
    (lo ||| (hi <<< (8 : Nat))).toNat % 256 = lo.toNat ∧
    ((lo ||| (hi <<< (8 : Nat))).toNat / 256) % 256 = hi.toNat := by
  have hsh : (hi <<< (8 : Nat)).toNat = hi.toNat * 256 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hor : (lo ||| (hi <<< (8 : Nat))).toNat = lo.toNat + hi.toNat * 256 := by
    rw [BitVec.toNat_or, hsh]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    by_cases hi8 : i < 8
    · have h1 : (hi.toNat * 256).testBit i = false := by
        rw [Nat.mul_comm, show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_two_pow_mul]; simp; omega
      have h2 : (lo.toNat + hi.toNat * 256).testBit i = lo.toNat.testBit i := by
        rw [Nat.add_comm, Nat.mul_comm, show (256 : Nat) = 2 ^ 8 by decide,
          Nat.testBit_two_pow_mul_add _ (by omega : lo.toNat < 2 ^ 8)]; simp [hi8]
      rw [h1, h2, Bool.or_false]
    · have h1 : lo.toNat.testBit i = false := Nat.testBit_lt_two_pow (by
        calc lo.toNat < 2 ^ 8 := by omega
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : (lo.toNat + hi.toNat * 256).testBit i = (hi.toNat * 256).testBit i := by
        have hge : 8 ≤ i := by omega
        rw [Nat.add_comm, Nat.mul_comm, show (256 : Nat) = 2 ^ 8 by decide,
          Nat.testBit_two_pow_mul_add _ (by omega : lo.toNat < 2 ^ 8),
          Nat.testBit_two_pow_mul]; simp [hi8, hge]
      rw [h1, h2, Bool.false_or]
  rw [hor]; constructor <;> omega

private theorem wp_bvp_vmap_v_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k ((1#64 + v) * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var v, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bvp_ptr_add_mul8 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {base off : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hk : wp Γ Q X (k (base + off * 8#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var off, Arg.imm 8, ())) fun o =>
      .let_ (Op.mk (.add i64) (Arg.var base, Arg.var o.fst, ())) k) m := by
  sym => fsteps_nogrp; tactic => exact hk

private theorem wp_bvp_disj_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {aOff aLen bOff bLen : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (ha : aOff.toNat + aLen.toNat < 2 ^ 64)
    (hb : bOff.toNat + bLen.toNat < 2 ^ 64)
    (hk : (aOff.toNat + aLen.toNat ≤ bOff.toNat ∨ bOff.toNat + bLen.toNat ≤ aOff.toNat) →
      wp Γ Q X e m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => e) .nil) fun Js =>
      .let_ (Op.mk (.add i64) (Arg.var aOff, Arg.var aLen, ())) fun s1 =>
      .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (Arg.var s1.fst, Arg.var bOff, ())) fun c1 =>
      .jnz (Arg.var c1.fst) (.jump Js.fst ())
        (.let_ (Op.mk (.add i64) (Arg.var bOff, Arg.var bLen, ())) fun s2 =>
         .let_ (Op.mk (.cmp .ule i64 .bool (by decide))
           (Arg.var s2.fst, Arg.var aOff, ())) fun c2 =>
         .jnz (Arg.var c2.fst) (.jump Js.fst ()) (.ret (Arg.imm 0, ())))) m := by
  refine wp_join_grp0_bv (P := fun m' => m' = m ∧
    (aOff.toNat + aLen.toNat ≤ bOff.toNat ∨ bOff.toNat + bLen.toNat ≤ aOff.toNat))
    (fun m' ⟨hm', hd⟩ => by subst m'; exact hk hd) fun Js hJs => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hJs m ⟨rfl, Or.inl (by bv_omega)⟩
    · tactic => exact hJs m ⟨rfl, Or.inr (by bv_omega)⟩

private theorem wp_bvp_mode1_guard {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {mode nLhs nRhs : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hk : (mode.toNat = 1 → nLhs.toNat = 0 ∧ nRhs.toNat = 0) → wp Γ Q X e m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => e) .nil) fun Js =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var mode, Arg.imm 1, ())) fun c1 =>
      .jnz (Arg.var c1.fst)
        (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var nLhs, Arg.imm 0, ())) fun c2 =>
         .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var nRhs, Arg.imm 0, ())) fun c3 =>
            .jnz (Arg.var c3.fst) (.ret (Arg.imm 0, ())) (.jump Js.fst ())))
        (.jump Js.fst ())) m := by
  refine wp_join_grp0_bv (P := fun m' => m' = m ∧
    (mode.toNat = 1 → nLhs.toNat = 0 ∧ nRhs.toNat = 0))
    (fun m' ⟨hm', hm1⟩ => by subst m'; exact hk hm1) fun Js hJs => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hJs m ⟨rfl, fun _ => ⟨by bv_omega, by bv_omega⟩⟩
    · tactic => exact hJs m ⟨rfl, fun h => by exfalso; bv_omega⟩

private theorem wp_bvp_max_end {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {aOff aLen bOff bLen : BitVec 64} {k : Tup Val [i64] → Expr Val Cont [i64]}
    (ha : aOff.toNat + aLen.toNat < 2 ^ 64) (hb : bOff.toNat + bLen.toNat < 2 ^ 64)
    (hk : ∀ e : BitVec 64,
      aOff.toNat + aLen.toNat ≤ e.toNat → bOff.toNat + bLen.toNat ≤ e.toNat →
      e.toNat ≤ max (aOff.toNat + aLen.toNat) (bOff.toNat + bLen.toNat) →
      wp Γ Q X (k (e, ())) m) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons k .nil) fun Js =>
      .let_ (Op.mk (.add i64) (Arg.var aOff, Arg.var aLen, ())) fun s1 =>
      .let_ (Op.mk (.add i64) (Arg.var bOff, Arg.var bLen, ())) fun s2 =>
      .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.var s1.fst, Arg.var s2.fst, ())) fun c =>
      .jnz (Arg.var c.fst)
        (.let_ (Op.mk (.add i64) (Arg.var aOff, Arg.var aLen, ())) fun r1 =>
         .jump Js.fst (Arg.var r1.fst, ()))
        (.let_ (Op.mk (.add i64) (Arg.var bOff, Arg.var bLen, ())) fun r2 =>
         .jump Js.fst (Arg.var r2.fst, ()))) m := by
  refine wp_join_grp1_bv
    (P := fun e m' => m' = m ∧ aOff.toNat + aLen.toNat ≤ e.toNat ∧
      bOff.toNat + bLen.toNat ≤ e.toNat ∧
      e.toNat ≤ max (aOff.toNat + aLen.toNat) (bOff.toNat + bLen.toNat))
    (fun e m' ⟨hm', h1, h2, h3⟩ => by subst m'; exact hk e h1 h2 h3) fun Js hJs => ?_
  sym =>
    fsteps_nogrp
    · tactic => exact hJs _ m ⟨rfl, by bv_omega, by bv_omega, by bv_omega⟩
    · tactic => exact hJs _ m ⟨rfl, by bv_omega, by bv_omega, by bv_omega⟩

private theorem wp_bvp_check_vmap_bounds {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {vmapOff auxBytes : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m)
    (hk : vmapOff.toNat ≤ auxBytes.toNat → 4 ≤ auxBytes.toNat - vmapOff.toNat →
      wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
        (Arg.var vmapOff, Arg.var auxBytes, ())) fun c1 =>
      .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.sub i64) (Arg.var auxBytes, Arg.var vmapOff, ())) fun s =>
         .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (Arg.imm 4, Arg.var s.fst, ())) fun c2 =>
         .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ())) e)) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega) (by bv_omega)

private theorem wp_bvp_check_nvars_bounds {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {nVars vmapOff auxBytes : BitVec 64} {e : Expr Val Cont [i64]}
    (h0 : Q (0#64, ()) m) (hvo : vmapOff.toNat ≤ auxBytes.toNat)
    (hk : nVars.toNat ≤ 16 → 4 * (1 + nVars.toNat) ≤ auxBytes.toNat - vmapOff.toNat →
      wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
        (Arg.var nVars, Arg.imm 16, ())) fun c1 =>
      .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var nVars, ())) fun s1 =>
         .let_ (Op.mk (.mul i64) (Arg.var s1.fst, Arg.imm 4, ())) fun m4 =>
         .let_ (Op.mk (.sub i64) (Arg.var auxBytes, Arg.var vmapOff, ())) fun rem =>
         .let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
           (Arg.var m4.fst, Arg.var rem.fst, ())) fun c2 =>
         .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ())) e)) m := by
  sym => fsteps_nogrp; tactic => exact hk (by bv_omega) (by bv_omega)

private theorem wp_bvp_final_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes bpBytes bcBytes vmapBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {bpWs : List (BitVec 64)}
    {stepIdx : Nat} {step : DecodedStep} {bp : BvPolyProb}
    {auxBase bpOff bpLen bcOff bcLen : BitVec 64} {nVars : Nat} {R : Mem 64 → Prop}
    (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hopcEq : step.hdr.opc = StepOp.subBvp.toUInt16)
    (hroute : routeAuxSubKind step.hdr.opc step.hdr.flags = some .bvp1_64)
    (habEq : auxBase.toNat = cert.hdr.layout.auxOff)
    (hbpB : cert.hdr.layout.auxOff + bpOff.toNat + bpLen.toNat ≤ certBytes.length)
    (hbcB : cert.hdr.layout.auxOff + bcOff.toNat + bcLen.toNat ≤ certBytes.length)
    (hdisjAb : bpOff.toNat + bpLen.toNat ≤ bcOff.toNat ∨ bcOff.toNat + bcLen.toNat ≤ bpOff.toNat)
    (hclen60 : certBytes.length < 2 ^ 60)
    (hbpEq : bpBytes = sliceBytes certBytes (cert.hdr.layout.auxOff + bpOff.toNat) bpLen.toNat)
    (hbcEq : bcBytes = sliceBytes certBytes (cert.hdr.layout.auxOff + bcOff.toNat) bcLen.toNat)
    (hbpBLen : bpBytes.length = bpLen.toNat) (hbcBLen : bcBytes.length = bcLen.toNat)
    (hbpBo : bytesOf (t := i64) bpWs = bpBytes) (hparseBp : parseProbWords bpWs = some bp)
    (hsw32 : st.subWorkLen.toNat < 2 ^ 32) (hmodeLe : bp.mode ≤ 1)
    (hm : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m)
    (hdoneOk : ∀ (M : Model (probToSig prob)), evalProb prob M →
      (∀ k < stepIdx,
        let raw := factTerms.getD k 0xFFFFFFFF#32
        raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
        evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
      ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
      HypsZero (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
        (bvVmapFromBytes vmapBytes nVars)) bp.hyps)
    (hgoalOk : bp.mode = 0 →
      ∀ (M : Model (probToSig prob)), evalProb prob M →
        (∀ k < stepIdx,
          let raw := factTerms.getD k 0xFFFFFFFF#32
          raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
          evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
        ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
        evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
          (bvVmapFromBytes vmapBytes nVars)) bp.lhsProds ≠
          evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
            (bvVmapFromBytes vmapBytes nVars)) bp.rhsProds)
    (hQ : ∀ (rc : BitVec 64) (m' : Mem 64), (rc = 0#64 ∨ rc = 1#64) →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      (rc = 1#64 →
        (∃ (step : DecodedStep) (p : BvPolyProb),
          cert.steps[stepIdx]? = some step ∧ step.hdr.opc = StepOp.subBvp.toUInt16 ∧
          routeAuxSubKind step.hdr.opc step.hdr.flags = some .bvp1_64 ∧ BvPolyValid p) ∧
        StepConclSound prob cert factTerms stepIdx) → Q (rc, ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 32, ())) fun p32 =>
      .load i64 (Arg.var p32.fst) fun wp_v =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 104, ())) fun p104 =>
      .load i64 (Arg.var p104.fst) fun swo_v =>
      .let_ (Op.mk (.add i64) (Arg.var wp_v, Arg.var swo_v, ())) fun scr_v =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 112, ())) fun p112 =>
      .load i64 (Arg.var p112.fst) fun swl_v =>
      .call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bvpoly_check_bytes"
        (Arg.var (st.certPtr + auxBase + bpOff), Arg.var bpLen,
         Arg.var (st.certPtr + auxBase + bcOff), Arg.var bcLen,
         Arg.var scr_v.fst, Arg.var swl_v, ())
        (fun r => .ret (Arg.var r.fst, ()))) m := by
  obtain ⟨_, _, ⟨_, hc32⟩, _, ⟨_, hc104⟩, ⟨_, hc112⟩⟩ :=
    sundanceStateAt_fields (m := m) (by unfold CheckMem at hm; framecalc using hm)
  refine wp_load_cell64_off hc32 ?_; refine wp_load_cell64_off hc104 ?_
  refine wp_let_add_var ?_; dsimp only
  refine wp_load_cell64_off hc112 ?_
  obtain ⟨Fbc, hsplitBc⟩ := bv_cert_split_bp_bc habEq hbpB hbcB hdisjAb hclen60
  rw [← hbpEq, ← hbcEq] at hsplitBc
  have hmReg : (region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (bytes (st.certPtr + auxBase + bpOff) bpBytes ⋆
       bytes (st.certPtr + auxBase + bcOff) bcBytes ⋆ Fbc ⋆
       SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
       array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
       array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
       array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m := by
    unfold CheckMem at hm; rw [hsplitBc] at hm; framecalc using hm
  obtain ⟨wb, hwbL, hmWb⟩ := region_to_bytes_ex hmReg
  have hmCB : (bytes (st.certPtr + auxBase + bpOff) bpBytes ⋆
      bytes (st.certPtr + auxBase + bcOff) bcBytes ⋆
      bytes (st.workPtr + st.subWorkOff) wb ⋆
      (Fbc ⋆ SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
       array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
       array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
       array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ R)) m := by
    framecalc using hmWb
  refine wp_bv_check_bytes_at hCB hmCB hbpBLen.symm hbcBLen.symm hwbL.symm
    (by omega) (by omega) (by omega) fun rc wb' mF hwb'L h01 hmF hcbOk => ?_
  dsimp only; simp only [wp]
  have hmFinal : (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mF := by
    have hreg := bytes_to_region_len (bs := wb') (n := st.subWorkLen.toNat) (by omega)
      (m := mF) (by framecalc using hmF)
    unfold CheckMem; rw [hsplitBc]; framecalc using hreg
  refine hQ rc mF h01 hmFinal fun hrc1 => ?_
  obtain ⟨ps, p, hpsBo, hpsParse, hpValid⟩ := hcbOk hrc1
  have hpsEq : ps = bpWs := bytesOf64_inj (hpsBo.trans hbpBo.symm)
  subst hpsEq
  have hpEq : p = bp := Option.some.inj (hpsParse.symm.trans hparseBp)
  subst p
  refine ⟨⟨step, bp, hstepAt, hopcEq, hroute, hpValid⟩,
    stepConclSound_of_probDag hwf htyp hstepAt hconclLt fun M hM hF => ?_⟩
  by_cases hm0 : bp.mode = 0
  · exact subBvp_mode0_of_check M (defaultVarEnv M) hpValid hm0
      (fun hnc => hdoneOk M hM hF hnc) (fun hnc => hgoalOk hm0 M hM hF hnc)
  · exact subBvp_mode1_of_check M (defaultVarEnv M) hpValid (by omega)
      (fun hnc => hdoneOk M hM hF hnc)

private theorem bv_evalPoly_mkEnv_cast {prob : SundanceProb} (M : Model (probToSig prob))
    (ρ : VarEnv M) {vmapBytes : List UInt8} {n1 n2 w1 w2 : Nat} {p : List BvTerm}
    (hn : n1 = n2) (hw : w1 = w2)
    (h0 : evalPoly (mkBvPolyEnv prob M ρ w1 (bvVmapFromBytes vmapBytes n1)) p = 0#w1) :
    evalPoly (mkBvPolyEnv prob M ρ w2 (bvVmapFromBytes vmapBytes n2)) p = 0#w2 := by
  subst hn; subst hw; exact h0

private theorem wp_bvp_vmap_iter {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    {st : SundanceStateView} {prob : SundanceProb} {probBytes vmapBytes : List UInt8}
    {vmapPtr sortOff nodeOff vBv wBv : BitVec 64} {Rvm Rpb R48 : Mem 64 → Prop}
    {k : Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size)
    (hsoEq : sortOff.toNat = prob.hdr.layout.sortOff)
    (hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff)
    (hvmLen : 4 * (1 + vBv.toNat) + 4 ≤ vmapBytes.length)
    (hvm60 : vmapBytes.length < 2 ^ 60) (hv16 : vBv.toNat < 16)
    (hvmMem : (bytes vmapPtr vmapBytes ⋆ Rvm) m)
    (hpbMem : (bytes st.probPtr probBytes ⋆ Rpb) m)
    (hcell48 : (cell64 (st.workPtr + 48#64) st.nProbNodes ⋆ R48) m)
    (hret0 : Q (0#64, ()) m)
    (hk : (let vt := (rd32Bs vmapBytes (4 * (1 + vBv.toNat))).toNat
      vt < prob.nodes.size ∧
      ∃ vn, prob.nodes[vt]? = some vn ∧
      ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
        vsr.kind = .bv ∧ vsr.a.toNat = wBv.toNat) → wp Γ Q X k m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.imm 1, Arg.var vBv, ())) fun s =>
      .let_ (Op.mk (.mul i64) (Arg.var s.fst, Arg.imm 4, ())) fun o =>
      .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
        (Arg.var vmapPtr, Arg.var o.fst, ()) fun vt =>
      .let_ (Op.mk (.add i64) (Arg.var st.workPtr, Arg.imm 48, ())) fun p48 =>
      .load i64 (Arg.var p48.fst) fun npn =>
      .let_ (Op.mk (.cmp .uge i64 .bool (by decide)) (Arg.var vt.fst, Arg.var npn, ())) fun c1 =>
      .jnz (Arg.var c1.fst) (.ret (Arg.imm 0, ()))
        (.let_ (Op.mk (.mul i64) (Arg.var vt.fst, Arg.imm 16, ())) fun m16 =>
         .let_ (Op.mk (.add i64) (Arg.var nodeOff, Arg.var m16.fst, ())) fun no =>
         .let_ (Op.mk (.add i64) (Arg.var no.fst, Arg.imm 12, ())) fun no12 =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
           (Arg.var st.probPtr, Arg.var no12.fst, ()) fun vs =>
         .let_ (Op.mk (.mul i64) (Arg.var vs.fst, Arg.imm 16, ())) fun sm16 =>
         .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var sm16.fst, ())) fun so =>
         .let_ (Op.mk (.add i64) (Arg.var so.fst, Arg.imm 4, ())) fun so4 =>
         .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
           (Arg.var st.probPtr, Arg.var so4.fst, ()) fun sk =>
         .let_ (Op.mk (.cmp .ne i64 .bool (by decide)) (Arg.var sk.fst, Arg.imm 3, ())) fun c2 =>
         .jnz (Arg.var c2.fst) (.ret (Arg.imm 0, ()))
           (.let_ (Op.mk (.mul i64) (Arg.var vs.fst, Arg.imm 16, ())) fun sm16' =>
            .let_ (Op.mk (.add i64) (Arg.var sortOff, Arg.var sm16'.fst, ())) fun so' =>
            .let_ (Op.mk (.add i64) (Arg.var so'.fst, Arg.imm 8, ())) fun so8 =>
            .call (as := [i64, i64]) (bs := [i64]) "sc_rd32"
              (Arg.var st.probPtr, Arg.var so8.fst, ()) fun sw =>
            .let_ (Op.mk (.cmp .ne i64 .bool (by decide))
              (Arg.var sw.fst, Arg.var wBv, ())) fun c3 =>
            .jnz (Arg.var c3.fst) (.ret (Arg.imm 0, ())) k))) m := by
  have hpv := ProbWireView.of_decode hprob
  have hplen60 := hpv.len_lt; have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound
  have hvo4 : ((1#64 + vBv) * 4#64).toNat = 4 * (1 + vBv.toNat) := by
    have h1v : (1#64 + vBv).toNat = 1 + vBv.toNat := by
      rw [bv64_add_toNat_eq (by change 1 + vBv.toNat < _; omega)]; rfl
    rw [bv64_mul_toNat_eq (by rw [h1v]; change _ * 4 < _; omega), h1v]
    change (1 + vBv.toNat) * 4 = _; omega
  refine wp_bvp_vmap_v_off ?_; dsimp only
  refine wp_rd32_at hRd32 hvmMem hvm60
    (by change ((1#64 + vBv) * 4#64).toNat + 4 ≤ _; rw [hvo4]; omega) ?_; dsimp only
  let vtidBv := rd32Bv64 vmapBytes ((1#64 + vBv) * 4#64).toNat
  have hvtidE : vtidBv.toNat = (rd32Bs vmapBytes (4 * (1 + vBv.toNat))).toNat := by
    dsimp only [vtidBv]; rw [rd32Bv64_toNat, hvo4]
  refine wp_load_cell64_off hcell48 ?_; refine wp_let_cmp_uge_ret0 hret0 fun hvtidLt' => ?_
  have hvtidLt : vtidBv.toNat < prob.nodes.size := by
    change vtidBv.toNat < st.nProbNodes.toNat at hvtidLt'; omega
  obtain ⟨vn, hvnAt, hvnSid⟩ := hpv.node_sortId vtidBv.toNat hvtidLt
  have hvo12 : (nodeOff + vtidBv * 16#64 + 12#64).toNat =
      prob.hdr.layout.nodeOff + 16 * vtidBv.toNat + 12 := by
    rw [bv64_add_mul16_add_toNat_fast (by rw [hnoEq]; change _ + _ + 12 < _; omega), hnoEq]; rfl
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
    (by change (nodeOff + vtidBv * 16#64 + 12#64).toNat + 4 ≤ _; rw [hvo12]; omega) ?_; dsimp only
  let vsidBv := rd32Bv64 probBytes (nodeOff + vtidBv * 16#64 + 12#64).toNat
  have hvsidE : vsidBv.toNat = vn.sortId.toNat := by
    dsimp only [vsidBv]; rw [rd32Bv64_toNat, hvo12, ← hvnSid]
  have hvsidLt : vsidBv.toNat < prob.sorts.size := by
    rw [hvsidE]; exact (hwf.1.2 vtidBv.toNat hvtidLt vn hvnAt).2.1
  obtain ⟨vsr, hvsrAt, hvsrK, hvsrA⟩ := hpv.sort_get vsidBv.toNat hvsidLt
  have hsk4 : (sortOff + vsidBv * 16#64 + 4#64).toNat =
      prob.hdr.layout.sortOff + 16 * vsidBv.toNat + 4 := by
    rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 4 < _; omega), hsoEq]; rfl
  have hsw8 : (sortOff + vsidBv * 16#64 + 8#64).toNat =
      prob.hdr.layout.sortOff + 16 * vsidBv.toNat + 8 := by
    rw [bv64_add_mul16_add_toNat_fast (by rw [hsoEq]; change _ + _ + 8 < _; omega), hsoEq]; rfl
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
    (by change (sortOff + vsidBv * 16#64 + 4#64).toNat + 4 ≤ _; rw [hsk4]; omega) ?_; dsimp only
  refine wp_let_cmp_ne_imm_ret0 hret0 fun hvk3 => ?_
  refine wp_let_mul_imm ?_; dsimp only; refine wp_let_add_var ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hpbMem hplen60
    (by change (sortOff + vsidBv * 16#64 + 8#64).toNat + 4 ≤ _; rw [hsw8]; omega) ?_; dsimp only
  refine wp_let_cmp_ne_ret0 hret0 fun hvwEq => ?_
  have hvsrBv : vsr.kind = .bv := bv_sortKind_eq_bv (by
    have h := congrArg BitVec.toNat hvk3
    change (rd32Bv64 probBytes (sortOff + vsidBv * 16#64 + 4#64).toNat).toNat = 3 at h
    rw [rd32Bv64_toNat, hsk4, ← hvsrK] at h; exact h)
  have hvsrW : vsr.a.toNat = wBv.toNat := by
    have h := congrArg BitVec.toNat hvwEq
    change (rd32Bv64 probBytes (sortOff + vsidBv * 16#64 + 8#64).toNat).toNat = wBv.toNat at h
    rw [rd32Bv64_toNat, hsw8, ← hvsrA] at h; exact h
  exact hk ⟨by rw [← hvtidE]; exact hvtidLt, vn, by rw [← hvtidE]; exact hvnAt,
    vsr, by rw [← hvsidE]; exact hvsrAt, hvsrBv, hvsrW⟩

private theorem wp_bvp_loop4_step {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hJH : Γ.Has "sc_bv_justify_hyp" scBvJustifyHypSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes bpBytes : List UInt8}
    {factTerms : List (BitVec 32)} {bpWs : List (BitVec 64)}
    {stepIdx nextPos nVars w : Nat} {step : DecodedStep} {hPol : List BvTerm}
    {soff vmapPtr bpPtr nvAndW pwordsBv pos3Bv : BitVec 64} {Rtail : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size) (hcur : st.curStep.toNat = stepIdx)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hnvP : nvAndW.toNat % 256 = nVars) (hwP : (nvAndW.toNat / 256) % 256 = w)
    (hwValid : ValidWidth w) (hvmapValid : BvVmapValid prob vmapBytes nVars w)
    (hbpBo : bytesOf (t := i64) bpWs = bpBytes) (hbpWs30 : bpWs.length < 2 ^ 30)
    (hpwE : pwordsBv.toNat = bpWs.length) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hhPol : parsePolyAt bpWs pos3Bv.toNat = some (hPol, nextPos))
    (hm : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) m)
    (hret0 : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) m' → Q (0#64, ()) m')
    (hk : ∀ (nextBv : BitVec 64) (mH : Mem 64),
      nextBv.toNat = nextPos → nextBv.toNat ≤ bpWs.length →
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) mH →
      (∀ (M : Model (probToSig prob)), evalProb prob M →
        (∀ k < stepIdx,
          let raw := factTerms.getD k 0xFFFFFFFF#32
          raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
          evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
        ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
        evalPoly (mkBvPolyEnv prob M (defaultVarEnv M) w (bvVmapFromBytes vmapBytes nVars))
          hPol = 0#w) →
      wp Γ Q X (k (nextBv, ())) mH) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (Arg.var pos3Bv, Arg.imm 8, ())) fun o8 =>
      .let_ (Op.mk (.add i64) (Arg.var bpPtr, Arg.var o8.fst, ())) fun pp =>
      .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_justify_hyp"
        (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndW, Arg.var pp.fst, ())
        fun rH =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rH.fst, Arg.imm 0, ())) fun cH =>
      .jnz (Arg.var cH.fst) (.ret (Arg.imm 0, ()))
        (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_poly_end"
          (Arg.var bpPtr, Arg.var pwordsBv, Arg.var pos3Bv, ()) fun rN =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
           (Arg.var rN.fst, Arg.imm 0xFFFFFFFFFFFFFFFF, ())) fun cN =>
         .jnz (Arg.var cN.fst) (.ret (Arg.imm 0, ())) (k rN))) m := by
  have hsliceH := parsePolyAt_of_slice hhPol
  have hpos330 : pos3Bv.toNat < 2 ^ 30 := by omega
  have hm8 : pos3Bv * 8#64 = BitVec.ofNat 64 (8 * pos3Bv.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  let Fbp : Mem 64 → Prop := SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
    bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ bytes vmapPtr vmapBytes ⋆
    array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
    region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail
  have hbpJ : (bytes bpPtr bpBytes ⋆ Fbp) m := by dsimp only [Fbp]; framecalc using hm
  have hsl := bv_bytes64_slice_1 hbpBo (by omega)
    (lo := pos3Bv.toNat) (hi := nextPos) (by omega) hsliceH.2.2.1 hbpJ
  refine wp_bvp_ptr_add_mul8 ?_; dsimp only
  have hmJH : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ bytes vmapPtr vmapBytes ⋆
      bytes (bpPtr + pos3Bv * 8#64)
        (bytesOf (t := i64) ((bpWs.drop pos3Bv.toNat).take (nextPos - pos3Bv.toNat))) ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
      (array (t := i64) bpPtr (bpWs.take pos3Bv.toNat) ⋆
       array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * nextPos)) (bpWs.drop nextPos) ⋆
       Rtail)) m := by
    rw [hm8]; have h1 := hsl.1; dsimp only [Fbp] at h1; framecalc using h1
  refine wp_bv_justify_hyp_at hJH hprob hwf htyp hcert hcdag hnpn hcur hstepAt hconclLt hftLen
    hsoffEq (by rw [hwP]; exact hwValid) (by rw [hnvP, hwP]; exact hvmapValid)
    rfl hsliceH.1 (by rw [bv_bytesOf_i64_length]; omega) hsw32 hmJH
    fun rcH mH h01H hmH hokH => ?_
  have hmHJoin : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ bytes vmapPtr vmapBytes ⋆
      bytes bpPtr bpBytes ⋆ array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) mH := by
    have hmH' : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆ bytes vmapPtr vmapBytes ⋆
        bytes (bpPtr + pos3Bv * 8#64)
          (bytesOf (t := i64) ((bpWs.drop pos3Bv.toNat).take (nextPos - pos3Bv.toNat))) ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆
        (array (t := i64) bpPtr (bpWs.take pos3Bv.toNat) ⋆
         array (t := i64) (bpPtr + BitVec.ofNat 64 (8 * nextPos)) (bpWs.drop nextPos) ⋆
         Rtail)) mH := hmH
    rw [hm8] at hmH'
    have h1 := hsl.2 Fbp mH (by dsimp only [Fbp]; framecalc using hmH')
    dsimp only [Fbp] at h1; framecalc using h1
  refine wp_let_cmp_eq_imm_ret0 (hret0 mH hmHJoin) fun hrcHNe => ?_
  have hrcH1 : rcH = 1#64 := h01H.resolve_left hrcHNe
  have hbpArrH : (array (t := i64) bpPtr bpWs ⋆ Fbp) mH := by
    rw [bv_array64_eq_bytes bpPtr bpWs (by omega), hbpBo]; dsimp only [Fbp]; framecalc using hmHJoin
  refine wp_bv_poly_end_at hPE hbpArrH hpwE hbpWs30 fun nextBv hnextOk => ?_
  refine wp_let_cmp_eq_var_ret0 (hret0 mH hmHJoin) fun hnextNe => ?_
  obtain ⟨_, hnextLe, _, _, hhPol'⟩ := hnextOk (fun h => hnextNe (h.trans BitVec.ofNat_eq_ofNat))
  have hnextEq : nextBv.toNat = nextPos := by
    have h := Option.some.inj (hhPol.symm.trans hhPol'); exact (Prod.mk.inj h).2.symm
  exact hk nextBv mH hnextEq hnextLe hmHJoin fun M hM hF hnc =>
    bv_evalPoly_mkEnv_cast M (defaultVarEnv M) hnvP hwP (hokH hrcH1 M hM hF hnc)

private theorem wp_bvp_mode0_goal {Γ : Env} {Q : Post [i64]} {X : XPost} {ml : Mem 64}
    (hJG : Γ.Has "sc_bv_justify_goal" scBvJustifyGoalSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes bpBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {bpWs : List (BitVec 64)}
    {bp : BvPolyProb} {stepIdx : Nat} {step : DecodedStep}
    {soff vmapPtr bpPtr nvAndW modeBv nVarsBv wBv : BitVec 64}
    {R Rtail : Mem 64 → Prop} {kAfter : Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size) (hcur : st.curStep.toNat = stepIdx)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hpk8 : nvAndW.toNat % 256 = nVarsBv.toNat ∧ (nvAndW.toNat / 256) % 256 = wBv.toNat)
    (hwValid : ValidWidth wBv.toNat)
    (hvmapValid : BvVmapValid prob vmapBytes nVarsBv.toNat wBv.toNat)
    (hbpBo : bytesOf (t := i64) bpWs = bpBytes) (hbpWs30 : bpWs.length < 2 ^ 30)
    (hparseBp : parseProbWords bpWs = some bp) (hbpW : bp.width = wBv.toNat)
    (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (hmJ : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) ml)
    (hbackSplit : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) m' →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m')
    (hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m')
    (hk : ∀ mG, (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mG →
      (modeBv.toNat = 0 →
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
            (bvVmapFromBytes vmapBytes nVarsBv.toNat)) bp.lhsProds ≠
            evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
              (bvVmapFromBytes vmapBytes nVarsBv.toNat)) bp.rhsProds) →
      wp Γ Q X kAfter mG) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => kAfter) .nil) fun Jg =>
      .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var modeBv, Arg.imm 0, ())) fun cm =>
      .jnz (Arg.var cm.fst)
        (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_justify_goal"
          (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndW, Arg.var bpPtr, ())
          fun rG =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rG.fst, Arg.imm 0, ())) fun cG =>
         .jnz (Arg.var cG.fst) (.ret (Arg.imm 0, ())) (.jump Jg.fst ()))
        (.jump Jg.fst ())) ml := by
  refine wp_join_grp0_bv
    (P := fun mG => (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) mG ∧
      (modeBv.toNat = 0 →
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
            (bvVmapFromBytes vmapBytes nVarsBv.toNat)) bp.lhsProds ≠
            evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
              (bvVmapFromBytes vmapBytes nVarsBv.toNat)) bp.rhsProds))
    (fun mG ⟨hmG, hgoalOk⟩ => hk mG hmG hgoalOk) ?_
  rintro Jg hJg
  refine wp_let_cmp_eq_imm_split (fun hm0 => ?_) (fun hmNe0 => by
    simp only [wp]
    exact hJg ml ⟨hbackSplit ml hmJ, fun h => absurd (BitVec.eq_of_toNat_eq h) hmNe0⟩)
  refine wp_bv_justify_goal_at hJG hprob hwf htyp hcert hcdag hnpn hcur hstepAt
    hconclLt hftLen hsoffEq
    (by change ValidWidth ((nvAndW.toNat / 256) % 256); rw [hpk8.2]; exact hwValid)
    (by change bp.width = (nvAndW.toNat / 256) % 256; rw [hbpW, hpk8.2])
    (by change BvVmapValid _ _ (nvAndW.toNat % 256) ((nvAndW.toNat / 256) % 256)
        rw [hpk8.1, hpk8.2]; exact hvmapValid)
    hbpBo hbpWs30 hparseBp hsw32 hmJ fun rcG mG h01G hmG hokG => ?_
  refine wp_let_cmp_eq_imm_ret0 (hret0 mG (hbackSplit mG hmG)) fun hrcGNe => ?_
  simp only [wp]
  have hrcG1 : rcG = 1#64 := h01G.resolve_left hrcGNe
  refine hJg mG ⟨hbackSplit mG hmG, fun _ M hM hF hnc => ?_⟩
  have hg := hokG hrcG1 M hM hF hnc
  change evalSop (mkBvPolyEnv prob M (defaultVarEnv M) bp.width
    (bvVmapFromBytes vmapBytes (nvAndW.toNat % 256))) _ ≠ _ at hg
  rw [hpk8.1] at hg; exact hg

private theorem wp_bvp_loop4 {Γ : Env} {Q : Post [i64]} {X : XPost} {mem : Mem 64}
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hJH : Γ.Has "sc_bv_justify_hyp" scBvJustifyHypSpec)
    {st : SundanceStateView} {prob : SundanceProb} {cert : SundanceCert}
    {probBytes certBytes vmapBytes bpBytes : List UInt8}
    {factTerms scopeWs litMapWs : List (BitVec 32)} {bpWs : List (BitVec 64)}
    {accHyps : List (List BvTerm)} {stepIdx : Nat} {step : DecodedStep}
    {soff vmapPtr bpPtr nvAndW pwordsBv hypsStartBv nhypsBv nVarsBv wBv : BitVec 64}
    {R Rtail : Mem 64 → Prop} {kExit : Expr Val Cont [i64]}
    (hprob : decodeProbBytes? probBytes = some prob) (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    (hcert : decodeCertBytes? certBytes = some cert) (hcdag : CertDagWf prob cert)
    (hnpn : st.nProbNodes.toNat = prob.nodes.size) (hcur : st.curStep.toNat = stepIdx)
    (hstepAt : cert.steps[stepIdx]? = some step) (hconclLt : step.hdr.concl.toNat < prob.nodes.size)
    (hftLen : factTerms.length = cert.steps.size)
    (hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdx)
    (hpk8 : nvAndW.toNat % 256 = nVarsBv.toNat ∧ (nvAndW.toNat / 256) % 256 = wBv.toNat)
    (hwValid : ValidWidth wBv.toNat)
    (hvmapValid : BvVmapValid prob vmapBytes nVarsBv.toNat wBv.toNat)
    (hbpBo : bytesOf (t := i64) bpWs = bpBytes) (hbpWs30 : bpWs.length < 2 ^ 30)
    (hpwE : pwordsBv.toNat = bpWs.length)
    (hposLe : hypsStartBv.toNat ≤ bpWs.length) (hsw32 : st.subWorkLen.toNat < 2 ^ 32)
    (haccH : parsePolysAt bpWs nhypsBv.toNat hypsStartBv.toNat = some (accHyps, bpWs.length))
    (hmSplit0 : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) mem)
    (hbackSplit : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) m' →
      (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m')
    (hret0 : ∀ m', (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' →
      Q (0#64, ()) m')
    (hk : ∀ ml, (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
      bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
      bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
      array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
      region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) ml →
      (∀ (M : Model (probToSig prob)), evalProb prob M →
        (∀ k < stepIdx,
          let raw := factTerms.getD k 0xFFFFFFFF#32
          raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
          evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
        ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
        HypsZero (mkBvPolyEnv prob M (defaultVarEnv M) wBv.toNat
          (bvVmapFromBytes vmapBytes nVarsBv.toNat)) accHyps) →
      wp Γ Q X kExit ml) :
    wp Γ Q X (.group (sig := [[i64, i64]]) (fun Jjh => .cons (fun xs =>
      .let_ (Op.mk (.cmp .ult i64 .bool (by decide)) (Arg.var xs.snd.fst, Arg.var nhypsBv, ()))
        fun ci =>
      .jnz (Arg.var ci.fst)
        (.let_ (Op.mk (.mul i64) (Arg.var xs.fst, Arg.imm 8, ())) fun o8 =>
         .let_ (Op.mk (.add i64) (Arg.var bpPtr, Arg.var o8.fst, ())) fun pp =>
         .call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "sc_bv_justify_hyp"
           (Arg.var st.workPtr, Arg.var soff, Arg.var vmapPtr, Arg.var nvAndW, Arg.var pp.fst, ())
           fun rH =>
         .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (Arg.var rH.fst, Arg.imm 0, ())) fun cH =>
         .jnz (Arg.var cH.fst) (.ret (Arg.imm 0, ()))
           (.call (as := [i64, i64, i64]) (bs := [i64]) "bvpoly_poly_end"
             (Arg.var bpPtr, Arg.var pwordsBv, Arg.var xs.fst, ()) fun rN =>
            .let_ (Op.mk (.cmp .eq i64 .bool (by decide))
              (Arg.var rN.fst, Arg.imm 0xFFFFFFFFFFFFFFFF, ())) fun cN =>
            .jnz (Arg.var cN.fst) (.ret (Arg.imm 0, ()))
              (.let_ (Op.mk (.add i64) (Arg.var xs.snd.fst, Arg.imm 1, ())) fun i1 =>
               .jump Jjh.fst (Arg.var rN.fst, Arg.var i1.fst, ()))))
        kExit) .nil) fun Jjh => .jump Jjh.fst (Arg.var hypsStartBv, Arg.imm 0, ())) mem := by
  refine wp_loop_inv (ts := [i64, i64])
    (fun (pos3Bv, i3Bv, ()) ml =>
      i3Bv.toNat ≤ nhypsBv.toNat ∧ pos3Bv.toNat ≤ bpWs.length ∧
      (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
        bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
        bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
        array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
        region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) ml ∧
      ∃ doneH remH, accHyps = doneH ++ remH ∧
        parsePolysAt bpWs (nhypsBv.toNat - i3Bv.toNat) pos3Bv.toNat =
          some (remH, bpWs.length) ∧
        ∀ (M : Model (probToSig prob)), evalProb prob M →
          (∀ k < stepIdx,
            let raw := factTerms.getD k 0xFFFFFFFF#32
            raw ≠ 0xFFFFFFFF#32 → raw.toNat < prob.nodes.size →
            evalBoolNode (probToDag prob) M (defaultVarEnv M) (UInt32.ofBitVec raw)) →
          ¬ evalBoolNode (probToDag prob) M (defaultVarEnv M) step.hdr.concl →
          HypsZero (mkBvPolyEnv prob M (defaultVarEnv M) wBv.toNat
            (bvVmapFromBytes vmapBytes nVarsBv.toNat)) doneH)
    (fun (_, i3Bv, ()) _ => nhypsBv.toNat - i3Bv.toNat)
    (by rintro Jjh hJjh; simp only [wp]
        exact hJjh (hypsStartBv, 0#64, ()) mem ⟨Nat.zero_le _, hposLe, hmSplit0,
          [], accHyps, rfl, by simpa using haccH, fun _ _ _ _ _ hm => by cases hm⟩) ?_
  rintro Jjh ⟨pos3Bv, i3Bv, ⟨⟩⟩ ml
    ⟨hi3Le, hpos3Le, hmJ, doneH, remH, hhypsEq, hremH, hdoneOk⟩ ihJH
  try dsimp only [Blocks.get]
  refine wp_let_cmp_ult_split (fun hi3Lt => ?_) (fun hi3Ge => ?_)
  · change i3Bv.toNat < nhypsBv.toNat at hi3Lt
    rw [show nhypsBv.toNat - i3Bv.toNat =
      (nhypsBv.toNat - i3Bv.toNat - 1) + 1 by omega] at hremH
    obtain ⟨hPol, nextPos, restH, hhPol, hrestH, hremEq⟩ := bv_parsePolysAt_succ_elim hremH
    refine wp_bvp_loop4_step hPE hJH hprob hwf htyp hcert hcdag hnpn hcur hstepAt
      hconclLt hftLen hsoffEq hpk8.1 hpk8.2 hwValid hvmapValid hbpBo hbpWs30 hpwE hsw32
      hhPol hmJ (fun m' hm' => hret0 m' (hbackSplit m' hm'))
      fun nextBv mH hnextEq hnextLe hmHJoin hpolOk => ?_
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hi3_1 : (i3Bv + 1#64).toNat = i3Bv.toNat + 1 := bv64_toNat_add_one (by omega)
    refine ihJH (nextBv, i3Bv + 1#64, ()) mH (by dsimp only; rw [hi3_1]; omega)
      ⟨by omega, hnextLe, hmHJoin, doneH ++ [hPol], restH,
       by rw [hhypsEq, hremEq, List.append_assoc]; rfl,
       by rw [hi3_1, hnextEq, show nhypsBv.toNat - (i3Bv.toNat + 1) =
         nhypsBv.toNat - i3Bv.toNat - 1 by omega]; exact hrestH,
       fun M hM hF hnc h hmem => ?_⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hdoneOk M hM hF hnc h h1
    · rw [List.mem_singleton] at h2; subst h2; exact hpolOk M hM hF hnc
  · change nhypsBv.toNat ≤ i3Bv.toNat at hi3Ge
    rw [show nhypsBv.toNat - i3Bv.toNat = 0 by omega] at hremH
    obtain ⟨rfl, _⟩ := bv_parsePolysAt_zero_elim hremH
    rw [List.append_nil] at hhypsEq; subst hhypsEq
    exact hk ml hmJ hdoneOk

/-! ## 3. Main Theorem: `sc_check_sub_bvp_wp` -/

theorem sc_check_sub_bvp_wp (Γ : Env)
    (hAlign8 : Γ.Has "sc_align8" scAlign8Spec)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hFindStep : Γ.Has "sc_find_step_off" scFindStepOffSpec)
    (hTyped : Γ.Has "sc_check_prob_typed" scCheckProbTypedSpec)
    (hMask : Γ.Has "bvpoly_width_mask" widthMaskSpec)
    (hPE : Γ.Has "bvpoly_poly_end" polyEndSpec)
    (hJH : Γ.Has "sc_bv_justify_hyp" scBvJustifyHypSpec)
    (hJG : Γ.Has "sc_bv_justify_goal" scBvJustifyGoalSpec)
    (hCB : Γ.Has "bvpoly_check_bytes" checkBytesSpec) :
    ∀ xs m Q X, scCheckSubBvpSpec xs m Q X → Func.wp Γ sc_check_sub_bvp_body xs m Q X := by
  rintro ⟨statePtr, stepIdxBv, ⟨⟩⟩ mem Q X
    ⟨st, prob, cert, probBytes, certBytes, factTerms, scopeWs, litMapWs, R,
     hstPtr, hsiEq, hstepLt, hinv, hm, hQ⟩
  subst hstPtr
  unfold Func.wp sc_check_sub_bvp_body
  obtain ⟨hprob, hcert, hcdag, _, _, _, _, _, hnpn, _, _, _, _, hftLen, _, _, _, _, _, _, _, _⟩ :=
    hinv
  have hwf : ProbDagWf prob := hcdag.1
  have hpv := ProbWireView.of_decode hprob; have hcv := CertWireView.of_decode hcert
  have hplen60 := hpv.len_lt; have hplen64 := hpv.len_64; have hph := hpv.hdr_eq
  have hsoB := hpv.sort_bound; have hnoB := hpv.node_bound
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
  obtain ⟨Rpb, hpbMem⟩ : ∃ Rpb, (bytes st.probPtr probBytes ⋆ Rpb) mem :=
    ⟨_, by unfold CheckMem at hm; framecalc using hm⟩
  dsimp only
  refine wp_load_cell64_0 hcell0 ?_; refine wp_load_cell64_off hcell16 ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 32 + 4 ≤ _; omega) ?_
  refine wp_certSec_imm hCertSec hcbMem hclen64 hclen60 ?_
  refine wp_rd32_imm hRd32 hcbMem hclen60 (by change 44 + 4 ≤ _; omega) ?_
  let stepOff := BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout (5 : BitVec 64).toNat)
  let stepWords := rd32Bv64 certBytes (32 : BitVec 64).toNat
  let auxBase := BitVec.ofNat 64 (certSecOff (certHdrFromBs certBytes).layout (6 : BitVec 64).toNat)
  let auxBytes := rd32Bv64 certBytes (44 : BitVec 64).toNat
  have hstoEq : stepOff.toNat = cert.hdr.layout.stepOff :=
    certSecOff_bv64_toNat hch (5 : BitVec 64) (by change cert.hdr.layout.stepOff < 2 ^ 64; omega)
  have habEq : auxBase.toNat = cert.hdr.layout.auxOff :=
    certSecOff_bv64_toNat hch (6 : BitVec 64) (by change cert.hdr.layout.auxOff < 2 ^ 64; omega)
  have hswEq : stepWords.toNat = cert.hdr.stepWords.toNat :=
    rd32Bv64_eq_of_off (32 : BitVec 64) rfl hcv.stepWords_eq
  have haxEq : auxBytes.toNat = cert.hdr.auxBytes.toNat :=
    rd32Bv64_eq_of_off (44 : BitVec 64) rfl hcv.auxBytes_eq
  dsimp only
  refine wp_findStep_at hFindStep hcbMem
    (by change stepOff.toNat + 4 * stepWords.toNat ≤ _; rw [hstoEq, hswEq]; omega)
    (by change stepWords.toNat < _; rw [hswEq]; omega) hclen60 fun soff hsoffOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hsoffNe => ?_
  obtain ⟨posStep, hposEq, hposEnd, hsoffVal⟩ := hsoffOk hsoffNe
  change posStep + 4 ≤ stepWords.toNat at hposEnd
  have hsoffNat : soff.toNat = cert.hdr.layout.stepOff + 4 * posStep := by
    rw [hsoffVal, BitVec.toNat_ofNat]; change (stepOff.toNat + 4 * posStep) % 2 ^ 64 = _
    rw [hstoEq]; exact Nat.mod_eq_of_lt (by omega)
  have hsoffEq : soff.toNat = cert.hdr.layout.stepOff +
      4 * stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat := by
    rw [hsoffNat, hposEq]; change _ + 4 * stepWordOff _ stepOff.toNat _ = _; rw [hstoEq]
  obtain ⟨step, hstepAt, hswEnd, hopcW, hflagsW, hconclW, hnpW, hnaW, _, hargSz, _, hargW, _⟩ :=
    decodeCertBytes?_stepWordOff hcert hstepLt
  have hso4 : (soff + 4#64).toNat = soff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have hso8 : (soff + 8#64).toNat = soff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have hso12 : (soff + 12#64).toNat = soff.toNat + 12 :=
    bv64_add_toNat_eq (by change _ + 12 < _; omega)
  refine wp_rd32_at hRd32 hcbMem hclen60 (by change soff.toNat + 4 ≤ _; omega) ?_; dsimp only
  refine wp_let_and_imm ?_; refine wp_let_lshr_imm (n := 16) rfl (by decide) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 4#64).toNat + 4 ≤ _; rw [hso4]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 8#64).toNat + 4 ≤ _; rw [hso8]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (soff + 12#64).toNat + 4 ≤ _; rw [hso12]; omega) ?_; dsimp only
  let w0Bv := rd32Bv64 certBytes soff.toNat
  let conclBv := rd32Bv64 certBytes (soff + 4#64).toNat
  let npBv := rd32Bv64 certBytes (soff + 8#64).toNat
  let naBv := rd32Bv64 certBytes (soff + 12#64).toNat
  have hopcE : (w0Bv &&& 65535#64).toNat = step.hdr.opc.toNat :=
    rd32Bv64_u16_of_off soff (by rw [hsoffEq]; omega) hopcW
  have hflgE : (w0Bv >>> (16 : Nat)).toNat = step.hdr.flags.toNat :=
    rd32Bv64_hi16_u16_of_off soff (by rw [hsoffEq]; omega) hflagsW
  have hconclE : conclBv.toNat = step.hdr.concl.toNat :=
    rd32Bv64_u32_of_off (soff + 4#64) (by rw [hso4, hsoffEq]; omega) hconclW
  have hnpE : npBv.toNat = step.hdr.nPrem.toNat :=
    rd32Bv64_u32_of_off (soff + 8#64) (by rw [hso8, hsoffEq]; omega) hnpW
  have hnaE : naBv.toNat = step.hdr.nArg.toNat :=
    rd32Bv64_u32_of_off (soff + 12#64) (by rw [hso12, hsoffEq]; omega) hnaW
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hopc133 => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hflg0 => ?_
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hna4 => ?_
  obtain ⟨hopcEq, hroute⟩ := bvp_route_ok
    (by have h := congrArg BitVec.toNat hopc133; change (w0Bv &&& 65535#64).toNat = 133 at h
        rw [← hopcE]; exact h)
    (by have h := congrArg BitVec.toNat hflg0; change (w0Bv >>> (16 : Nat)).toNat = 0 at h
        rw [← hflgE]; exact h)
  have hnaNat : step.hdr.nArg.toNat = 4 := by
    have h := congrArg BitVec.toNat hna4; change naBv.toNat = 4 at h; omega
  refine wp_load_cell64_off hcell48 ?_; refine wp_let_cmp_uge_ret0 hret0M fun hconclLt' => ?_
  have hconclLt : step.hdr.concl.toNat < prob.nodes.size := by
    change conclBv.toNat < st.nProbNodes.toNat at hconclLt'; omega
  refine wp_load_cell64_off hcell112 ?_; refine wp_let_cmp_uge_imm_ret0 hret0M fun hsw32' => ?_
  have hsw32 : st.subWorkLen.toNat < 2 ^ 32 := by
    change st.subWorkLen.toNat < 0x100000000 at hsw32'; omega
  refine wp_load_cell64_off hcell48 ?_
  refine wp_check_prob_typed_at hTyped hpbMem hprob hwf hnpn fun rTyp hr01 hrOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hrTypNe => ?_
  have htyp : ProbTyped prob := hrOk (hr01.resolve_left hrTypNe)
  -- Read the 4 aux slice args: `bp_off`, `bp_len`, `bc_off`, `bc_len`
  let aoff := soff + (4#64 + npBv) * 4#64
  have haoffEq : aoff.toNat =
      cert.hdr.layout.stepOff +
        4 * (stepWordOff certBytes cert.hdr.layout.stepOff stepIdxBv.toNat + 4 +
          step.hdr.nPrem.toNat) := by
    dsimp only [aoff]
    have h4p : (4#64 + npBv).toNat = 4 + step.hdr.nPrem.toNat := by
      rw [bv64_add_toNat_eq (by change 4 + npBv.toNat < _; omega)]; change 4 + npBv.toNat = _; omega
    have hm4 : ((4#64 + npBv) * 4#64).toNat = 4 * (4 + step.hdr.nPrem.toNat) := by
      rw [bv64_mul_toNat_eq (by rw [h4p]; change _ * 4 < _; omega), h4p]; change _ * 4 = _; omega
    rw [bv64_add_toNat_eq (by rw [hm4]; omega), hm4, hsoffEq]; omega
  refine wp_let_aoff ?_; dsimp only
  have ha4 : (aoff + 4#64).toNat = aoff.toNat + 4 := bv64_add_toNat_eq (by change _ + 4 < _; omega)
  have ha8 : (aoff + 8#64).toNat = aoff.toNat + 8 := bv64_add_toNat_eq (by change _ + 8 < _; omega)
  have ha12 : (aoff + 12#64).toNat = aoff.toNat + 12 :=
    bv64_add_toNat_eq (by change _ + 12 < _; omega)
  refine wp_rd32_at hRd32 hcbMem hclen60 (by change aoff.toNat + 4 ≤ _; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (aoff + 4#64).toNat + 4 ≤ _; rw [ha4]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (aoff + 8#64).toNat + 4 ≤ _; rw [ha8]; omega) ?_; dsimp only
  refine wp_let_add_imm_rd32 hRd32 hcbMem hclen60
    (by change (aoff + 12#64).toNat + 4 ≤ _; rw [ha12]; omega) ?_; dsimp only
  let bpOff := rd32Bv64 certBytes aoff.toNat
  let bpLen := rd32Bv64 certBytes (aoff + 4#64).toNat
  let bcOff := rd32Bv64 certBytes (aoff + 8#64).toNat
  let bcLen := rd32Bv64 certBytes (aoff + 12#64).toNat
  have hbpLen32 : bpLen.toNat < 2 ^ 32 := by
    dsimp only [bpLen]; rw [rd32Bv64_toNat]; exact UInt32.toNat_lt_size _
  refine wp_let_cmp_ugt_ret0 hret0M fun hbpOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hbpLenLe' => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun hbcOffLe => ?_
  refine wp_let_sub_ugt_ret0 hret0M fun hbcLenLe' => ?_
  refine wp_let_and_ne0_ret0 hret0M fun hbpAnd0 => ?_
  refine wp_let_and_ne0_ret0 hret0M fun hbcAnd0 => ?_
  refine wp_let_cmp_ult_imm_ret0 hret0M fun hbpGe48 => ?_
  change bpOff.toNat ≤ auxBytes.toNat at hbpOffLe
  change bpLen.toNat ≤ (auxBytes - bpOff).toNat at hbpLenLe'
  change bcOff.toNat ≤ auxBytes.toNat at hbcOffLe
  change bcLen.toNat ≤ (auxBytes - bcOff).toNat at hbcLenLe'
  change 48 ≤ bpLen.toNat at hbpGe48
  have hbpLenLe : bpLen.toNat ≤ cert.hdr.auxBytes.toNat - bpOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hbpLenLe'; omega
  have hbcLenLe : bcLen.toNat ≤ cert.hdr.auxBytes.toNat - bcOff.toNat := by
    rw [bv64_sub_toNat_eq (by omega)] at hbcLenLe'; omega
  have hbpMod8 : bpLen.toNat % 8 = 0 := bv64_and7_eq0_mod8 hbpAnd0
  have hbcMod8 : bcLen.toNat % 8 = 0 := bv64_and7_eq0_mod8 hbcAnd0
  refine wp_bvp_disj_check hret0M (by change bpOff.toNat + bpLen.toNat < _; omega)
    (by change bcOff.toNat + bcLen.toNat < _; omega) fun hdisjAb => ?_
  change bpOff.toNat + bpLen.toNat ≤ bcOff.toNat ∨
    bcOff.toNat + bcLen.toNat ≤ bpOff.toNat at hdisjAb
  refine wp_bvp_add3_ptr ?_; dsimp only
  refine wp_bvp_add3_ptr ?_; dsimp only
  let bpPtr := st.certPtr + auxBase + bpOff
  let bcPtr := st.certPtr + auxBase + bcOff
  let bpBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + bpOff.toNat) bpLen.toNat
  let bcBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + bcOff.toNat) bcLen.toNat
  have hbpBLen : bpBytes.length = bpLen.toNat := by
    simp only [bpBytes, sliceBytes, List.length_take, List.length_drop]; omega
  have hbcBLen : bcBytes.length = bcLen.toNat := by
    simp only [bcBytes, sliceBytes, List.length_take, List.length_drop]; omega
  obtain ⟨bpWs, hbpWsL, hbpBo⟩ := bv_exists_words64 (bpLen.toNat / 8) bpBytes (by omega)
  have hbpWs30 : bpWs.length < 2 ^ 30 := by omega
  have hbpSlice := bytes_split_sliceBytes st.certPtr certBytes
    (cert.hdr.layout.auxOff + bpOff.toNat) bpLen.toNat (by omega) (by omega)
  have hbpPtrEq := bv64_ptr_add2 st.certPtr auxBase bpOff habEq
  obtain ⟨Rbp, hbpBMem⟩ : ∃ Rbp, (bytes bpPtr bpBytes ⋆ Rbp) mem := by
    rw [hbpSlice, hbpPtrEq] at hcbMem; exact ⟨_, by framecalc using hcbMem⟩
  -- Parse `BVP1` header words `0..5`
  refine wp_rd64_imm hRd64 hbpBMem (by omega) (by change 0 + 8 ≤ _; omega) ?_; dsimp only
  refine wp_let_cmp_ne_imm_ret0 hret0M fun hmagEq => ?_
  refine wp_rd64_imm hRd64 hbpBMem (by omega) (by change 8 + 8 ≤ _; omega) ?_; dsimp only
  refine wp_bv_width_mask_at hMask fun maskBv hmaskOk => ?_
  refine wp_let_cmp_eq_imm_ret0 hret0M fun hmaskNe0 => ?_
  refine wp_rd64_imm hRd64 hbpBMem (by omega) (by change 16 + 8 ≤ _; omega) ?_; dsimp only
  refine wp_rd64_imm hRd64 hbpBMem (by omega) (by change 24 + 8 ≤ _; omega) ?_; dsimp only
  refine wp_rd64_imm hRd64 hbpBMem (by omega) (by change 32 + 8 ≤ _; omega) ?_; dsimp only
  refine wp_rd64_imm hRd64 hbpBMem (by omega) (by change 40 + 8 ≤ _; omega) ?_; dsimp only
  let wBv := rd64Bv64 bpBytes (8 : BitVec 64).toNat
  let modeBv := rd64Bv64 bpBytes (16 : BitVec 64).toNat
  let nlhsBv := rd64Bv64 bpBytes (24 : BitVec 64).toNat
  let nrhsBv := rd64Bv64 bpBytes (32 : BitVec 64).toNat
  let nhypsBv := rd64Bv64 bpBytes (40 : BitVec 64).toNat
  have hmagWs : bpWs.getD 0 0#64 = bvPolyMagic := by
    have h0 := bv_rd64Bv64_of_bytesOf (k := 0) hbpBo (by omega)
    rw [← h0]; exact hmagEq
  have hwWs : wBv = bpWs.getD 1 0#64 := by
    dsimp only [wBv]; rw [show (8 : BitVec 64).toNat = 8 * 1 by decide]
    exact bv_rd64Bv64_of_bytesOf (k := 1) hbpBo (by omega)
  have hmWs : modeBv = bpWs.getD 2 0#64 := by
    dsimp only [modeBv]; rw [show (16 : BitVec 64).toNat = 8 * 2 by decide]
    exact bv_rd64Bv64_of_bytesOf (k := 2) hbpBo (by omega)
  have hnlWs : nlhsBv = bpWs.getD 3 0#64 := by
    dsimp only [nlhsBv]; rw [show (24 : BitVec 64).toNat = 8 * 3 by decide]
    exact bv_rd64Bv64_of_bytesOf (k := 3) hbpBo (by omega)
  have hnrWs : nrhsBv = bpWs.getD 4 0#64 := by
    dsimp only [nrhsBv]; rw [show (32 : BitVec 64).toNat = 8 * 4 by decide]
    exact bv_rd64Bv64_of_bytesOf (k := 4) hbpBo (by omega)
  have hnhWs : nhypsBv = bpWs.getD 5 0#64 := by
    dsimp only [nhypsBv]; rw [show (40 : BitVec 64).toNat = 8 * 5 by decide]
    exact bv_rd64Bv64_of_bytesOf (k := 5) hbpBo (by omega)
  have hwValid : ValidWidth wBv.toNat := (hmaskOk hmaskNe0).1
  refine wp_let_cmp_ugt_imm_ret0 hret0M fun hmodeLe => ?_; change modeBv.toNat ≤ 1 at hmodeLe
  refine wp_bvp_mode1_guard hret0M fun hmode1 => ?_
  change modeBv.toNat = 1 → nlhsBv.toNat = 0 ∧ nrhsBv.toNat = 0 at hmode1
  refine wp_let_lshr_imm (n := 3) rfl (by decide) ?_; dsimp only
  let pwordsBv := bpLen >>> (3 : Nat)
  have hpwE : pwordsBv.toNat = bpWs.length := by
    dsimp only [pwordsBv]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hbpWsL]
  refine wp_let_cmp_ugt_ret0 hret0M fun hnlLe => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun hnrLe => ?_
  refine wp_let_cmp_ugt_ret0 hret0M fun hnhLe => ?_
  change nlhsBv.toNat ≤ pwordsBv.toNat at hnlLe
  change nrhsBv.toNat ≤ pwordsBv.toNat at hnrLe
  change nhypsBv.toNat ≤ pwordsBv.toNat at hnhLe
  have hbpArr : (array (t := i64) bpPtr bpWs ⋆ Rbp) mem := by
    rw [bv_array64_eq_bytes bpPtr bpWs (by omega), hbpBo]; exact hbpBMem
  -- Loop 1: scan `n_lhs + n_rhs` product pairs via `bvpoly_poly_end`
  have hlrSum : (nlhsBv + nrhsBv).toNat = nlhsBv.toNat + nrhsBv.toNat :=
    bv64_add_toNat_eq (by omega)
  refine wp_loop_inv (ts := [i64, i64])
    (fun (posBv, iBv, ()) ml => ml = mem ∧ iBv.toNat ≤ nlhsBv.toNat + nrhsBv.toNat ∧
      posBv.toNat ≤ bpWs.length ∧
      ∃ pairs, parsePairsAt bpWs iBv.toNat 6 = some (pairs, posBv.toNat))
    (fun (_, iBv, ()) _ => nlhsBv.toNat + nrhsBv.toNat - iBv.toNat)
    (by rintro Jl hJl; simp only [wp]
        exact hJl (6#64, 0#64, ()) mem ⟨rfl, Nat.zero_le _, by change 6 ≤ _; omega, [], rfl⟩) ?_
  rintro Jl ⟨posBv, iBv, ⟨⟩⟩ ml ⟨hmlEq, hiLe, hposLe, accPairs, haccP⟩ ihL
  subst ml
  try dsimp only [Blocks.get]
  refine wp_let_add_var ?_; dsimp only
  refine wp_let_cmp_ult_split (fun hiLt => ?_) (fun hiGe => ?_)
  · change iBv.toNat < (nlhsBv + nrhsBv).toNat at hiLt; rw [hlrSum] at hiLt
    refine wp_bv_poly_end_at hPE hbpArr hpwE hbpWs30 fun p1Bv hp1Ok => ?_
    refine wp_let_cmp_eq_var_ret0 hret0M fun hp1Ne => ?_
    obtain ⟨_, hp1Le, _, poly1, hpoly1⟩ := hp1Ok (fun h => hp1Ne (h.trans BitVec.ofNat_eq_ofNat))
    refine wp_bv_poly_end_at hPE hbpArr hpwE hbpWs30 fun p2Bv hp2Ok => ?_
    refine wp_let_cmp_eq_var_ret0 hret0M fun hp2Ne => ?_
    obtain ⟨_, hp2Le, _, poly2, hpoly2⟩ := hp2Ok (fun h => hp2Ne (h.trans BitVec.ofNat_eq_ofNat))
    refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
    have hi1 : (iBv + 1#64).toNat = iBv.toNat + 1 := bv64_toNat_add_one (by omega)
    exact ihL (p2Bv, iBv + 1#64, ()) mem (by dsimp only; rw [hi1]; omega)
      ⟨rfl, by omega, hp2Le, accPairs ++ [(poly1, poly2)],
       by rw [hi1]; exact parsePairsAt_snoc haccP hpoly1 hpoly2⟩
  · change (nlhsBv + nrhsBv).toNat ≤ iBv.toNat at hiGe; rw [hlrSum] at hiGe
    have hiEq : iBv.toNat = nlhsBv.toNat + nrhsBv.toNat := by omega
    rw [hiEq] at haccP
    obtain ⟨pos1Nat, lhsProds, rhsProds, hlhsP, hrhsP, _⟩ :=
      bv_parsePairsAt_split nlhsBv.toNat nrhsBv.toNat 6 haccP
    -- Loop 2: scan `n_hyps` hypothesis polynomials via `bvpoly_poly_end`
    let hypsStartBv := posBv
    refine wp_loop_inv (ts := [i64, i64])
      (fun (pos2Bv, i2Bv, ()) ml => ml = mem ∧ i2Bv.toNat ≤ nhypsBv.toNat ∧
        pos2Bv.toNat ≤ bpWs.length ∧
        ∃ hyps, parsePolysAt bpWs i2Bv.toNat hypsStartBv.toNat = some (hyps, pos2Bv.toNat))
      (fun (_, i2Bv, ()) _ => nhypsBv.toNat - i2Bv.toNat)
      (by rintro Jh hJh; simp only [wp]
          exact hJh (hypsStartBv, 0#64, ()) mem ⟨rfl, Nat.zero_le _, hposLe, [], rfl⟩) ?_
    rintro Jh ⟨pos2Bv, i2Bv, ⟨⟩⟩ ml ⟨hml2, hi2Le, hpos2Le, accHyps, haccH⟩ ihH
    subst ml
    try dsimp only [Blocks.get]
    refine wp_let_cmp_ult_split (fun hi2Lt => ?_) (fun hi2Ge => ?_)
    · dsimp only at hi2Lt; change i2Bv.toNat < nhypsBv.toNat at hi2Lt
      refine wp_bv_poly_end_at hPE hbpArr hpwE hbpWs30 fun pNBv hpNOk => ?_
      refine wp_let_cmp_eq_var_ret0 hret0M fun hpNNe => ?_
      obtain ⟨_, hpNLe, _, polyH, hpolyH⟩ := hpNOk (fun h => hpNNe (h.trans BitVec.ofNat_eq_ofNat))
      refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
      have hi2_1 : (i2Bv + 1#64).toNat = i2Bv.toNat + 1 := bv64_toNat_add_one (by omega)
      exact ihH (pNBv, i2Bv + 1#64, ()) mem (by dsimp only; rw [hi2_1]; omega)
        ⟨rfl, by omega, hpNLe, accHyps ++ [polyH],
         by rw [hi2_1]; exact parsePolysAt_snoc haccH hpolyH⟩
    · dsimp only at hi2Ge; change nhypsBv.toNat ≤ i2Bv.toNat at hi2Ge
      have hi2Eq : i2Bv.toNat = nhypsBv.toNat := by omega
      rw [hi2Eq] at haccH
      refine wp_let_cmp_ne_ret0 hret0M fun hposEndW => ?_
      have hpos2End : pos2Bv.toNat = bpWs.length := by
        rw [← hpwE]; exact congrArg BitVec.toNat hposEndW
      rw [hpos2End] at haccH
      let bp : BvPolyProb := ⟨wBv.toNat, modeBv.toNat, lhsProds, rhsProds, accHyps⟩
      have hparseBp : parseProbWords bpWs = some bp :=
        bv_parseProbWords_of_parts (by omega) hmagWs (congrArg BitVec.toNat hwWs).symm hwValid
          (congrArg BitVec.toNat hmWs).symm hmodeLe
          (fun h => by rw [← hnlWs, ← hnrWs]; exact hmode1 h)
          (by rw [← hnlWs]; exact hlhsP) (by rw [← hnrWs]; exact hrhsP)
          (by rw [← hnhWs]; exact haccH)
      -- Parse & validate `vmap`
      refine wp_bvp_max_end (by change bpOff.toNat + bpLen.toNat < _; omega)
        (by change bcOff.toNat + bcLen.toNat < _; omega) fun endAbBv hgeBp hgeBc hleMax => ?_
      change bpOff.toNat + bpLen.toNat ≤ endAbBv.toNat at hgeBp
      change bcOff.toNat + bcLen.toNat ≤ endAbBv.toNat at hgeBc
      change endAbBv.toNat ≤ max (bpOff.toNat + bpLen.toNat) (bcOff.toNat + bcLen.toNat) at hleMax
      refine wp_align8_at hAlign8 ?_; dsimp only
      let vmapOff := scAlign8Bv endAbBv
      have hvaEq : vmapOff.toNat = align8 endAbBv.toNat := scAlign8Bv_toNat (by omega)
      have hvoGe : endAbBv.toNat ≤ vmapOff.toNat := by unfold align8 at hvaEq; omega
      refine wp_bvp_check_vmap_bounds hret0M fun hvoLe h4Le => ?_
      change vmapOff.toNat ≤ auxBytes.toNat at hvoLe
      change 4 ≤ auxBytes.toNat - vmapOff.toNat at h4Le
      refine wp_bvp_add3_ptr ?_; dsimp only
      let vmapPtr := st.certPtr + auxBase + vmapOff
      have hvm4Slice := bytes_split_sliceBytes st.certPtr certBytes
        (cert.hdr.layout.auxOff + vmapOff.toNat) 4 (by omega) (by omega)
      have hvmPtrEq := bv64_ptr_add2 st.certPtr auxBase vmapOff habEq
      obtain ⟨Rvm4, hvm4Mem⟩ : ∃ Rvm4, (bytes vmapPtr
          (sliceBytes certBytes (cert.hdr.layout.auxOff + vmapOff.toNat) 4) ⋆ Rvm4) mem := by
        rw [hvm4Slice, hvmPtrEq] at hcbMem; exact ⟨_, by framecalc using hcbMem⟩
      refine wp_rd32_imm hRd32 hvm4Mem (by simp [sliceBytes]; omega)
        (by change 0 + 4 ≤ _; simp [sliceBytes]; omega) ?_; dsimp only
      let nVarsBv := rd32Bv64 (sliceBytes certBytes (cert.hdr.layout.auxOff + vmapOff.toNat) 4)
        (0 : BitVec 64).toNat
      refine wp_bvp_check_nvars_bounds hret0M hvoLe fun hnv16 hvmRem => ?_
      change nVarsBv.toNat ≤ 16 at hnv16
      change 4 * (1 + nVarsBv.toNat) ≤ auxBytes.toNat - vmapOff.toNat at hvmRem
      let vmapLen := 4 * (1 + nVarsBv.toNat)
      let vmapBytes := sliceBytes certBytes (cert.hdr.layout.auxOff + vmapOff.toNat) vmapLen
      have hvmLen : vmapBytes.length = vmapLen := by
        simp only [vmapBytes, sliceBytes, List.length_take, List.length_drop]; omega
      obtain ⟨Fsplit, hcertSplit⟩ := bv_cert_split_pref_bp_vmap habEq
        (bpOff := bpOff) (vmapOff := vmapOff) (bpLen := bpLen.toNat) (vmapLen := vmapLen)
        (by omega) (by omega) (by omega) hclen60
      have hvmMem : (bytes vmapPtr vmapBytes ⋆
          (bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
           bytes bpPtr bpBytes ⋆ Fsplit ⋆ Rcb)) mem := by
        rw [hcertSplit] at hcbMem; framecalc using hcbMem
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      refine wp_probSec_imm hProbSec hpbMem hplen64 hplen60 ?_
      let sortOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (0#64).toNat)
      let nodeOff := BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout (2#64).toNat)
      have hsoEq : sortOff.toNat = prob.hdr.layout.sortOff :=
        probSecOff_bv64_toNat hph 0#64 (by change prob.hdr.layout.sortOff < _; omega)
      have hnoEq : nodeOff.toNat = prob.hdr.layout.nodeOff :=
        probSecOff_bv64_toNat hph 2#64 (by change prob.hdr.layout.nodeOff < _; omega)
      -- Loop 3: validate `vmap[0 ..< n_vars]`
      refine wp_loop_inv (ts := [i64])
        (fun (vBv, ()) ml => ml = mem ∧ vBv.toNat ≤ nVarsBv.toNat ∧
          ∀ k < vBv.toNat,
            let vt := (rd32Bs vmapBytes (4 * (1 + k))).toNat
            vt < prob.nodes.size ∧
            ∃ vn, prob.nodes[vt]? = some vn ∧
            ∃ vsr, prob.sorts[vn.sortId.toNat]? = some vsr ∧
              vsr.kind = .bv ∧ vsr.a.toNat = wBv.toNat)
        (fun (vBv, ()) _ => nVarsBv.toNat - vBv.toNat)
        (by rintro Jv hJv; simp only [wp]
            exact hJv (0#64, ()) mem
              ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
        ?_
      rintro Jv ⟨vBv, ⟨⟩⟩ ml ⟨hmlV, hvLe, hvOk⟩ ihV
      subst ml
      try dsimp only [Blocks.get]
      refine wp_let_cmp_ult_split (fun hvLt => ?_) (fun hvGe => ?_)
      · change vBv.toNat < nVarsBv.toNat at hvLt
        have hv16 : vBv.toNat < 16 := by omega
        have hvmFit : 4 * (1 + vBv.toNat) + 4 ≤ vmapBytes.length := by
          rw [hvmLen]; dsimp only [vmapLen]; omega
        have hvm60 : vmapBytes.length < 2 ^ 60 := by rw [hvmLen]; dsimp only [vmapLen]; omega
        refine wp_bvp_vmap_iter hRd32 hprob hwf hnpn hsoEq hnoEq
          hvmFit hvm60 hv16 hvmMem hpbMem hcell48 hret0M fun hvOne => ?_
        refine wp_let_add_imm_bv ?_; dsimp only; simp only [wp]
        have hv1 : (vBv + 1#64).toNat = vBv.toNat + 1 := bv64_toNat_add_one (by omega)
        refine ihV (vBv + 1#64, ()) mem (by dsimp only; rw [hv1]; omega)
          ⟨rfl, by omega, fun k hk => ?_⟩
        rw [hv1] at hk
        by_cases hlt : k < vBv.toNat
        · exact hvOk k hlt
        · have hkEq : k = vBv.toNat := by omega
          subst hkEq; exact hvOne
      · change nVarsBv.toNat ≤ vBv.toNat at hvGe
        have hvmapValid : BvVmapValid prob vmapBytes nVarsBv.toNat wBv.toNat :=
          ⟨hnv16, hvmLen, fun k hk => hvOk k (by omega)⟩
        refine wp_bvp_pack_nv_w ?_; dsimp only
        let nvAndW := nVarsBv ||| (wBv <<< (8 : Nat))
        have hwLt256 : wBv.toNat < 256 := by have := validWidth_le64 hwValid; omega
        have hpk8 := bv_pack8_parts (lo := nVarsBv) (hi := wBv) (by omega) hwLt256
        -- Opaque tail frame so `framecalc` touches 8 flat atoms (zero `sliceBytes` unfolding!)
        let Rtail : Mem 64 → Prop :=
          array (t := i32) (st.workPtr + st.scopeOff) scopeWs ⋆
          array (t := i32) (st.workPtr + st.litMapOff) litMapWs ⋆ Fsplit ⋆ R
        have hmSplit0 : (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
            bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) mem := by
          unfold CheckMem at hm; rw [hcertSplit] at hm; dsimp only [Rtail]; framecalc using hm
        have hbackSplit : ∀ m', (SundanceStateAt st.workPtr st ⋆ bytes st.probPtr probBytes ⋆
            bytes st.certPtr (certBytes.take cert.hdr.layout.auxOff) ⋆
            bytes vmapPtr vmapBytes ⋆ bytes bpPtr bpBytes ⋆
            array (t := i32) (st.workPtr + st.factOff) factTerms ⋆
            region (st.workPtr + st.subWorkOff) st.subWorkLen.toNat ⋆ Rtail) m' →
            (CheckMem st probBytes certBytes factTerms scopeWs litMapWs ⋆ R) m' := by
          intro m' hm'; unfold CheckMem; rw [hcertSplit]; dsimp only [Rtail] at hm'
          framecalc using hm'
        -- Loop 4: justify all `n_hyps` hypothesis polynomials + Mode-0 goal + final check
        refine wp_bvp_loop4 hPE hJH hprob hwf htyp hcert hcdag hnpn hsiEq.symm hstepAt hconclLt
          hftLen hsoffEq hpk8 hwValid hvmapValid hbpBo hbpWs30 hpwE hposLe hsw32 haccH
          hmSplit0 hbackSplit hret0 fun ml hmJ hdoneOk => ?_
        refine wp_bvp_mode0_goal hJG hprob hwf htyp hcert hcdag hnpn hsiEq.symm hstepAt hconclLt
          hftLen hsoffEq hpk8 hwValid hvmapValid hbpBo hbpWs30 hparseBp rfl hsw32 hmJ hbackSplit
          hret0 fun mG hmG hgoalOk =>
            wp_bvp_final_check hCB hwf htyp hstepAt hconclLt hopcEq hroute habEq
              (by change cert.hdr.layout.auxOff + bpOff.toNat + bpLen.toNat ≤ _; omega)
              (by change cert.hdr.layout.auxOff + bcOff.toNat + bcLen.toNat ≤ _; omega)
              hdisjAb hclen60 rfl rfl hbpBLen hbcBLen hbpBo hparseBp hsw32 hmodeLe hmG
              hdoneOk hgoalOk hQ

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
