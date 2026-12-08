/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Rules
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecsRules
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireHelpers
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersRules3a
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Sundance Checker Rules WP Proofs (Part 4a: `sc_check_dt_cycle`)

Verifies `sc_check_dt_cycle` against `scCheckDtCycleSpec` using
`RulesBridges.dtDirectSubterm_of_check`
and `RulesBridges.dtCycle_of_chain`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Rules
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem dtSubtermChain_snoc {sig : Sig} {M : Model sig} {dts : List DtDecl}
    {x y z : Σ id : Nat, M.D id}
    (h1 : DtSubtermChain M dts x y) (h2 : DtDirectSubterm M dts y z) :
    DtSubtermChain M dts x z := by
  induction h1 with
  | single h => exact .step h (.single h2)
  | step h _ ih => exact .step h (ih h2)

/-- Loop invariant for `sc_check_dt_cycle`: at step `r`, either `r = 0` or `args[r]` is reachable
by a nonempty `DtSubtermChain` from `xTid`. -/
private def DtCycleInv (prob : SundanceProb) (certBytes : List UInt8)
    (argsOff na : Nat) (xTid : TermId) (mem : Mem 64)
    (st : Tup Val [i64]) (ml : Mem 64) : Prop :=
  let (r, ()) := st
  ml = mem ∧ r.toNat + 1 ≤ na ∧
    (r.toNat = 0 ∨
      ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        ∃ (dx dy : Nat) (vx : M.D dx) (vy : M.D dy),
          evalDagNode (probToDag prob) M ρ xTid.toNat = some ⟨.dt dx, vx⟩ ∧
          evalDagNode (probToDag prob) M ρ
            (rd32Bs certBytes (argsOff + 4 * r.toNat)).toNat = some ⟨.dt dy, vy⟩ ∧
          DtSubtermChain M (probToDtDecls prob) ⟨dx, vx⟩ ⟨dy, vy⟩)

/-- Inner loop invariant searching `np.pool[1 ..< np.a1]` for `subTid`. -/
private def DtCycleFindInv (prob : SundanceProb) (np : NodeRec) (subTid : TermId) (mem : Mem 64)
    (st : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  let (found, k, ()) := st
  ml = mem ∧ 1 ≤ k.toNat ∧ k.toNat ≤ np.a1.toNat ∧
    (found ≠ 0#64 → ∃ j, 1 ≤ j ∧ j < np.a1.toNat ∧
      prob.pool[np.a0.toNat + j]? = some subTid)

private theorem dtCycle_extend {prob : SundanceProb} (hwf : ProbDagWf prob) (htyp : ProbTyped prob)
    {certBytes : List UInt8} {argsOff r : Nat} {xTid subTid parTid : TermId}
    {ns np : NodeRec} {srs srp : SortRec} {dw : DtDeclWire} {cw : DtCtorWire} {j : Nat}
    (hprev : r = 0 ∨
      ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
        ∃ (dx dy : Nat) (vx : M.D dx) (vy : M.D dy),
          evalDagNode (probToDag prob) M ρ xTid.toNat = some ⟨.dt dx, vx⟩ ∧
          evalDagNode (probToDag prob) M ρ
            (rd32Bs certBytes (argsOff + 4 * r)).toNat = some ⟨.dt dy, vy⟩ ∧
          DtSubtermChain M (probToDtDecls prob) ⟨dx, vx⟩ ⟨dy, vy⟩)
    (hr0 : r = 0 → subTid = xTid)
    (hsubBs : rd32Bs certBytes (argsOff + 4 * r) = subTid)
    (hparBs : rd32Bs certBytes (argsOff + 4 * (r + 1)) = parTid)
    (hns : prob.nodes[subTid.toNat]? = some ns)
    (hnp : prob.nodes[parTid.toNat]? = some np)
    (hsrs : prob.sorts[ns.sortId.toNat]? = some srs) (hdtS : srs.kind = .dt)
    (hsrp : prob.sorts[np.sortId.toNat]? = some srp) (hdtP : srp.kind = .dt)
    (hoP : np.op = NodeOp.symApp.toUInt16) (haP : np.ar = .symApp) (hge2 : 2 ≤ np.a1.toNat)
    (hcp : prob.pool[np.a0.toNat]? = some cw.ctorSym)
    (hdw : dw ∈ prob.dts.toList) (hdsid : dw.sortId = np.sortId) (hcw : cw ∈ dw.ctors.toList)
    (hj1 : 1 ≤ j) (hjLt : j < np.a1.toNat)
    (hsubP : prob.pool[np.a0.toNat + j]? = some subTid) :
    ∀ (M : Model (probToSig prob)) (ρ : VarEnv M),
      ∃ (dx dy : Nat) (vx : M.D dx) (vy : M.D dy),
        evalDagNode (probToDag prob) M ρ xTid.toNat = some ⟨.dt dx, vx⟩ ∧
        evalDagNode (probToDag prob) M ρ
          (rd32Bs certBytes (argsOff + 4 * (r + 1))).toNat = some ⟨.dt dy, vy⟩ ∧
        DtSubtermChain M (probToDtDecls prob) ⟨dx, vx⟩ ⟨dy, vy⟩ := by
  intro M ρ
  obtain ⟨xs, xp, hevS, hevP, hdir⟩ := dtDirectSubterm_of_check hwf htyp M ρ hns hnp hsrs hdtS
    hsrp hdtP hoP haP hge2 hcp hdw hdsid hcw hj1 hjLt hsubP
  rw [hparBs]
  rcases hprev with rfl | hch
  · have hxeq := hr0 rfl; subst hxeq
    exact ⟨srs.a.toNat, srp.a.toNat, xs, xp, hevS, hevP, .single hdir⟩
  · obtain ⟨dx, dy, vx, vy, hevX, hevCur, hchain⟩ := hch M ρ
    rw [hsubBs, hevS, Option.some.injEq] at hevCur
    have hdEq : dy = srs.a.toNat := by cases (Sigma.mk.inj hevCur).1; rfl
    subst hdEq
    have hvEq : vy = xs := (eq_of_heq (Sigma.mk.inj hevCur).2).symm
    subst hvEq
    exact ⟨dx, srp.a.toNat, vx, xp, hevX, hevP, dtSubtermChain_snoc hchain hdir⟩

/-- `sc_check_dt_cycle` satisfies `scCheckDtCycleSpec`. -/
theorem sc_check_dt_cycle_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hUnwrap : Γ.Has "sc_unwrap_not" scUnwrapNotSpec)
    (hFindCtor : Γ.Has "sc_dt_find_ctor" scDtFindCtorSpec) :
    ∀ xs m Q X, scCheckDtCycleSpec xs m Q X →
      Func.wp Γ sc_check_dt_cycle_body xs m Q X := by
  rintro ⟨probPtr, certPtr, soff, dtOff, concl, ⟨⟩⟩ mem Q X
    ⟨prob, cert, probBytes, certBytes, step, R, hm, hprob, hwf, htyp, hcert, hdt, hconcl,
      hsoffB, hnpW, hnaW, hQ⟩
  unfold Func.wp sc_check_dt_cycle_body
  have hv := ProbWireView.of_decode hprob
  have hcv := CertWireView.of_decode hcert
  have hlen60 := hv.len_lt; have hlen64 := hv.len_64; have hph := hv.hdr_eq
  have hclen60 := hcv.len_lt
  have hsortB := hv.sort_bound; have hnodeB := hv.node_bound
  have hpoolB := hv.pool_bound; have hdtB := hv.dt_bound; have hnnLt := hv.nNodes_lt
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp; fcall hProbSec
    ftactic =>
      have hno0 := probSecOff_bv64_toNat hph (2 : BitVec 64) (by simp [probSecOff]; omega)
      generalize hgno0 : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff0
      rw [hgno0] at hno0; clear hgno0
      change nodeOff0.toNat = prob.hdr.layout.nodeOff at hno0
    fcall hUnwrap; rename_i eqTid heqOk; fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      obtain ⟨nc, hnc, hoN, haN, heqE, heqLt⟩ := heqOk (by assumption)
      obtain ⟨ne, hne, hne0, hne1, hneop, hnear, _⟩ := hv.node_get nc.a0.toNat heqLt
    fcall hProbSec; fsteps_nogrp; fcall hProbSec; fsteps_nogrp; fcall hProbSec
    fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hnoEq := probSecOff_bv64_toNat hph (2 : BitVec 64) (by simp [probSecOff]; omega)
      have hpoEq := probSecOff_bv64_toNat hph (3 : BitVec 64) (by simp [probSecOff]; omega)
      have hsoEq := probSecOff_bv64_toNat hph (0 : BitVec 64) (by simp [probSecOff]; omega)
      have hnnEq := rd32Bv64_eq_of_off (16 : BitVec 64) rfl hv.nNodes_eq
      have hndtEq := rd32Bv64_eq_of_off (36 : BitVec 64) rfl hv.nDt_eq
      generalize hgn : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (2 : BitVec 64).toNat) = nodeOff
      generalize hgp : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (3 : BitVec 64).toNat) = poolOff
      generalize hgs : BitVec.ofNat 64 (probSecOff (probHdrFromBs probBytes).layout
        (0 : BitVec 64).toNat) = sortOff
      generalize hgnn : rd32Bv64 probBytes (16 : BitVec 64).toNat = nNodesBv
      generalize hgnd : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
      rw [hgn] at hnoEq; rw [hgp] at hpoEq; rw [hgs] at hsoEq
      rw [hgnn] at hnnEq; rw [hgnd] at hndtEq; clear hgn hgp hgs hgnn hgnd
      change nodeOff.toNat = prob.hdr.layout.nodeOff at hnoEq
      change poolOff.toNat = prob.hdr.layout.poolOff at hpoEq
      change sortOff.toNat = prob.hdr.layout.sortOff at hsoEq
    fsteps_nogrp; fcall hRd32
    ftactic =>
      have heop := rd32Bv64_u16_of_off (nodeOff + eqTid * 16 + 8) (by bv_omega) hneop
      have hear := rd32Bv64_hi16_u16_of_off (nodeOff + eqTid * 16 + 8) (by bv_omega) hnear
      generalize hgew : rd32Bv64 probBytes (nodeOff + eqTid * 16 + 8).toNat = ew2Bv
      rw [hgew] at heop hear; clear hgew
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    ftactic =>
      have hoE : ne.op = NodeOp.eq.toUInt16 := u16_eq_of_toNat (by simp [NodeOp.toUInt16]; bv_omega)
      have haE : ne.ar = .inline2 := arityCode_eq_inline2_of_shr16 hear (by assumption)
    fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32; fsteps_nogrp; fcall hRd32
    ftactic =>
      have hxEq := rd32Bv64_u32_of_off (nodeOff + eqTid * 16) (by bv_omega) hne0
      have hyEq := rd32Bv64_u32_of_off (nodeOff + eqTid * 16 + 4) (by bv_omega) hne1
      have hnpEq := rd32Bv64_eq_of_off (soff + 8) (by bv_omega) hnpW
      have hnaEq := rd32Bv64_eq_of_off (soff + 12) (by bv_omega) hnaW
      generalize hgx : rd32Bv64 probBytes (nodeOff + eqTid * 16).toNat = xTidBv
      generalize hgy : rd32Bv64 probBytes (nodeOff + eqTid * 16 + 4).toNat = yTidBv
      generalize hgnp : rd32Bv64 certBytes (soff + 8).toNat = npBv
      generalize hgna : rd32Bv64 certBytes (soff + 12).toNat = naBv
      rw [hgx] at hxEq; rw [hgy] at hyEq; rw [hgnp] at hnpEq; rw [hgna] at hnaEq
      clear hgx hgy hgnp hgna
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have hnaGe2 : 2 ≤ step.args.size := by bv_omega
      have haOff : (soff + (4 + npBv) * 4).toNat = soff.toNat + (4 + step.prems.size) * 4 := by
        bv_omega
    fcall hRd32
    ftactic =>
      have ha0R := rd32Bv64_eq_rd32Bs_of_off certBytes (soff + (4 + npBv) * 4)
        (soff + (4 + npBv) * 4).toNat rfl
      generalize hga0 : rd32Bv64 certBytes (soff + (4 + npBv) * 4).toNat = a0Bv
      rw [hga0] at ha0R; clear hga0
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have ha0Eq : rd32Bs certBytes (soff + (4 + npBv) * 4).toNat = ne.a0 := by
        have h2 : a0Bv = xTidBv := by assumption
        exact u32_eq_of_toNat (by rw [← ha0R, h2, hxEq])
    fcall hRd32
    ftactic =>
      have haLR := rd32Bv64_eq_rd32Bs_of_off certBytes
        (soff + (4 + npBv) * 4 + (naBv - 1) * 4)
        ((soff + (4 + npBv) * 4).toNat + 4 * (step.args.size - 1)) (by bv_omega)
      generalize hgaL : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + (naBv - 1) * 4).toNat = aLBv
      rw [hgaL] at haLR; clear hgaL
    fsteps_nogrp
    · tactic => exact hret0
    ftactic =>
      have haLastEq : rd32Bs certBytes ((soff + (4 + npBv) * 4).toNat +
          4 * (step.args.size - 1)) = ne.a1 := by
        have h2 : aLBv = yTidBv := by assumption
        exact u32_eq_of_toNat (by rw [← haLR, h2, hyEq])
      clear hProbSec hUnwrap hph hno0 heqOk hne0 hne1 hneop hnear heop hear hxEq hyEq ha0R haLR
      refine wp_loop_inv (ts := [i64])
        (DtCycleInv prob certBytes (soff + (4 + npBv) * 4).toNat step.args.size ne.a0 mem)
        (fun (r, ()) _ => step.args.size - r.toNat) ?_ ?_
    · ftactic => rintro J hJ
      fsteps
      tactic => exact ⟨rfl, by bv_omega, Or.inl (by bv_omega)⟩
    · ftactic =>
        rintro J ⟨r, ⟨⟩⟩ ml hinv ih
        rcases hinv with ⟨rfl, hrLe, hprev⟩
        try dsimp only [Blocks.get]
      fsteps_nogrp
      · ftactic =>
          have hrLt : r.toNat + 1 < step.args.size := by bv_omega
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hsubEq := rd32Bv64_eq_rd32Bs_of_off certBytes (soff + (4 + npBv) * 4 + r * 4)
            ((soff + (4 + npBv) * 4).toNat + 4 * r.toNat) (by bv_omega)
          have hparEq := rd32Bv64_eq_rd32Bs_of_off certBytes (soff + (4 + npBv) * 4 + (r + 1) * 4)
            ((soff + (4 + npBv) * 4).toNat + 4 * (r.toNat + 1)) (by bv_omega)
          generalize hgsub : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + r * 4).toNat = subBv
          generalize hgpar : rd32Bv64 certBytes (soff + (4 + npBv) * 4 + (r + 1) * 4).toNat = parBv
          rw [hgsub] at hsubEq; rw [hgpar] at hparEq; clear hgsub hgpar
        fsteps_nogrp
        · tactic => exact hret0
        · tactic => exact hret0
        ftactic =>
          have hsubLt : subBv.toNat < prob.nodes.size := by bv_omega
          have hparLt : parBv.toNat < prob.nodes.size := by bv_omega
          obtain ⟨ns, hns, _, _, _, _, hnss⟩ := hv.node_get subBv.toNat hsubLt
          obtain ⟨np, hnp, hnp0, hnp1, hnpop, hnpar, hnps⟩ := hv.node_get parBv.toNat hparLt
          have hssLt := node_sortId_lt htyp hsubLt hns
          have hpsLt := node_sortId_lt htyp hparLt hnp
          obtain ⟨srs, hsrs, hssk, _⟩ := hv.sort_get ns.sortId.toNat hssLt
          obtain ⟨srp, hsrp, hpsk, _⟩ := hv.sort_get np.sortId.toNat hpsLt
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hssidEq := rd32Bv64_u32_of_off (nodeOff + subBv * 16 + 12) (by bv_omega) hnss
          have hpsidEq := rd32Bv64_u32_of_off (nodeOff + parBv * 16 + 12) (by bv_omega) hnps
          generalize hgss : rd32Bv64 probBytes (nodeOff + subBv * 16 + 12).toNat = ssidBv
          generalize hgps : rd32Bv64 probBytes (nodeOff + parBv * 16 + 12).toNat = psidBv
          rw [hgss] at hssidEq; rw [hgps] at hpsidEq; clear hgss hgps
        fsteps_nogrp; fcall hRd32
        ftactic =>
          have hsks := rd32Bv64_u32_of_off (sortOff + ssidBv * 16 + 4) (by bv_omega) hssk
          generalize hgsks : rd32Bv64 probBytes (sortOff + ssidBv * 16 + 4).toNat = sksBv
          rw [hgsks] at hsks; clear hgsks
        fsteps_nogrp
        · tactic => exact hret0
        ftactic =>
          have hdtS : srs.kind = .dt := (sortKind_of_toNat hsks.symm).2.2.2.2 (by bv_omega)
        fcall hRd32
        ftactic =>
          have hskp := rd32Bv64_u32_of_off (sortOff + psidBv * 16 + 4) (by bv_omega) hpsk
          generalize hgskp : rd32Bv64 probBytes (sortOff + psidBv * 16 + 4).toNat = skpBv
          rw [hgskp] at hskp; clear hgskp
        fsteps_nogrp
        · tactic => exact hret0
        ftactic =>
          have hdtP : srp.kind = .dt := (sortKind_of_toNat hskp.symm).2.2.2.2 (by bv_omega)
        fcall hRd32
        ftactic =>
          have hpop := rd32Bv64_u16_of_off (nodeOff + parBv * 16 + 8) (by bv_omega) hnpop
          have hpar := rd32Bv64_hi16_u16_of_off (nodeOff + parBv * 16 + 8) (by bv_omega) hnpar
          generalize hgpw : rd32Bv64 probBytes (nodeOff + parBv * 16 + 8).toNat = pw2Bv
          rw [hgpw] at hpop hpar; clear hgpw
        fsteps_nogrp
        · tactic => exact hret0
        · tactic => exact hret0
        ftactic =>
          have hoP : np.op = NodeOp.symApp.toUInt16 :=
            u16_eq_of_toNat (by change np.op.toNat = 1; bv_omega)
          have haP : np.ar = .symApp := arityCode_eq_symApp_of_shr16 hpar (by assumption)
          obtain ⟨_, hpbp⟩ := pool_bound_of_typed_symApp htyp hparLt hnp haP
        fcall hRd32; fsteps_nogrp; fcall hRd32
        ftactic =>
          have hppoE := rd32Bv64_u32_of_off (nodeOff + parBv * 16) (by bv_omega) hnp0
          have hplenE := rd32Bv64_u32_of_off (nodeOff + parBv * 16 + 4) (by bv_omega) hnp1
          generalize hgppo : rd32Bv64 probBytes (nodeOff + parBv * 16).toNat = ppoBv
          generalize hgpln : rd32Bv64 probBytes (nodeOff + parBv * 16 + 4).toNat = plenBv
          rw [hgppo] at hppoE; rw [hgpln] at hplenE; clear hgppo hgpln
        fsteps_nogrp
        · tactic => exact hret0
        ftactic =>
          have hge2 : 2 ≤ np.a1.toNat := by bv_omega
          have hcp0 := hv.pool_get np.a0.toNat (by omega)
        fcall hRd32
        ftactic =>
          have hcsEq := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + ppoBv * 4)
            (prob.hdr.layout.poolOff + 4 * np.a0.toNat) (by bv_omega)
          generalize hgcs : rd32Bv64 probBytes (poolOff + ppoBv * 4).toNat = csymBv
          rw [hgcs] at hcsEq; clear hgcs
        fcall hFindCtor; rename_i fcR hfcOk; fsteps_nogrp
        · tactic => exact hret0
        ftactic =>
          obtain ⟨dw, hdw, cw, hcw, hds, hcsM, _⟩ := hfcOk (by assumption)
          have hcpC : prob.pool[np.a0.toNat]? = some cw.ctorSym := by
            rw [hcp0]; congr 1; exact u32_eq_of_toNat (by omega)
          have hsubId : (UInt32.ofNat subBv.toNat).toNat = subBv.toNat := u32_ofNat_toNat (by omega)
          have hparId : (UInt32.ofNat parBv.toNat).toNat = parBv.toNat := u32_ofNat_toNat (by omega)
          clear hssLt hpsLt hssidEq hsks hskp hpop hpar hcsEq hcp0 hfcOk
          refine wp_loop_inv (ts := [i64, i64])
            (DtCycleFindInv prob np (UInt32.ofNat subBv.toNat) ml)
            (fun (_, k, ()) _ => np.a1.toNat - k.toNat) ?_ ?_
        · ftactic => rintro Ji hJi
          fsteps
          tactic => exact ⟨rfl, by bv_omega, by bv_omega, fun h => absurd rfl h⟩
        · ftactic =>
            rintro Ji ⟨found, k, ⟨⟩⟩ ml2 hinvI ihI
            rcases hinvI with ⟨rfl, hk1, hkLe, hfound⟩
            try dsimp only [Blocks.get]
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < np.a1.toNat := by bv_omega
              have hpk := hv.pool_get (np.a0.toNat + k.toNat) (by omega)
              refine wp_join_grp_mem (fun (f', ()) => f' ≠ 0#64 →
                ∃ j, 1 ≤ j ∧ j < np.a1.toNat ∧
                  prob.pool[np.a0.toNat + j]? = some (UInt32.ofNat subBv.toNat)) ?_ ?_
            · ftactic => rintro ⟨f', ⟨⟩⟩ hf'
              fsteps_nogrp
              · tactic =>
                  have hkn : (k + 1).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                  omega
              · tactic =>
                  have hkn : (k + 1).toNat = k.toNat + 1 := by
                    rw [BitVec.toNat_add]; change (k.toNat + 1) % 2 ^ 64 = _; omega
                  exact ⟨rfl, by omega, by omega, hf'⟩
            · ftactic => rintro Jf hJf
              fsteps_nogrp; fcall hRd32
              ftactic =>
                have hpkR := rd32Bv64_eq_rd32Bs_of_off probBytes (poolOff + (ppoBv + k) * 4)
                  (prob.hdr.layout.poolOff + 4 * (np.a0.toNat + k.toNat)) (by bv_omega)
                generalize hgpk : rd32Bv64 probBytes (poolOff + (ppoBv + k) * 4).toNat = pkBv
                rw [hgpk] at hpkR; clear hgpk
              fsteps_nogrp
              · tactic =>
                  intro _; refine ⟨k.toNat, hk1, hkLt, ?_⟩
                  have h2 : pkBv = subBv := by assumption
                  rw [hpk]; congr 1; exact u32_eq_of_toNat (by rw [← hpkR, h2, hsubId])
              · tactic => exact hfound
          · tactic => exact hret0
          · tactic =>
              have hrN : (r + 1).toNat = r.toNat + 1 := by
                rw [BitVec.toNat_add]; change (r.toNat + 1) % 2 ^ 64 = _; omega
              omega
          · tactic =>
              obtain ⟨j, hj1, hjLt, hsubP⟩ := hfound (by assumption)
              have hrN : (r + 1).toNat = r.toNat + 1 := by
                rw [BitVec.toNat_add]; change (r.toNat + 1) % 2 ^ 64 = _; omega
              refine ⟨rfl, by omega, Or.inr ?_⟩
              rw [hrN]
              exact dtCycle_extend hwf htyp hprev
                (fun hr0 => by
                  apply u32_eq_of_toNat
                  rw [hsubId, hsubEq, hr0, Nat.mul_zero, Nat.add_zero, ha0Eq])
                (u32_eq_of_toNat (by rw [hsubId, hsubEq]))
                (u32_eq_of_toNat (by rw [hparId, hparEq]))
                (by rwa [hsubId]) (by rwa [hparId]) hsrs hdtS hsrp hdtP hoP haP hge2
                hcpC hdw (u32_eq_of_toNat (by omega)) hcw hj1 hjLt hsubP
      · tactic =>
          have hrEq : r.toNat = step.args.size - 1 := by bv_omega
          rcases hprev with hr0 | hch
          · omega
          · refine hQ 1#64 (Or.inr rfl) fun _ M ρ hdtAx => ?_
            obtain ⟨dx, dy, vx, vy, hevX, hevY, hchain⟩ := hch M ρ
            rw [hrEq, haLastEq] at hevY
            have hcid : (UInt32.ofNat concl.toNat).toNat = concl.toNat := u32_ofNat_toNat (by omega)
            exact dtCycle_of_chain hwf htyp M ρ hdtAx (by rwa [hcid]) hoN haN rfl hne hoE haE
              rfl rfl hevX hevY hchain

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
