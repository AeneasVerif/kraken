/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Proofs.Driver.D2Arena
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_gate
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_do_cone
public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver1Helpers
import LeanQbe.T.Logic.FrameCalc.WnfLemmas
meta import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Gate & Cone Loops of `ar_check_main` (`Arisca.Proofs.Driver.D2Loop`)

Gate and cone loop phases for `arisca_check_aig` / `ar_check_main`:
`main_gates_loop_wp` and `main_cones_loop_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly

private theorem gate_scratch_bounds {t0 : CmTabArrs} {g : Aig} {s0 : ArCtxState}
    (ht : t0.LenOk g s0) {sn sp mn : List (BitVec 32)} {mv dn : List (BitVec 64)}
    {gy : List (BitVec 32)} {gl gh : List (BitVec 64)}
    (lsn : sn.length = t0.stkN.length) (lsp : sp.length = t0.stkP.length)
    (lmn : mn.length = t0.memoN.length) (lmv : mv.length = t0.memoV.length)
    (ldn : dn.length = t0.dense.length) (lgy : gy.length = t0.gsy.length)
    (lgl : gl.length = t0.gcl.length) (lgh : gh.length = t0.gch.length) :
    160 ≤ sn.length ∧ 160 ≤ sp.length ∧ 64 ≤ mn.length ∧ 64 ≤ mv.length ∧
    128 ≤ dn.length ∧ 85 ≤ gy.length ∧ 16 ≤ gl.length ∧ 16 ≤ gh.length := by
  rcases ht with ⟨_, _, _, _, _, _, _, _, _, a, b, c, d, e, f, i, j⟩
  exact ⟨by rw [lsn, a]; decide, by rw [lsp, b]; decide, by rw [lmn, c]; decide,
    by rw [lmv, d]; decide, by rw [ldn, e]; decide, by rw [lgy, f]; decide,
    by rw [lgl, i]; decide, by rw [lgh, j]; decide⟩

private theorem arena_unpack_gate {s0 s : ArCtxState} {top0 : Nat} {t : CmTabArrs}
    {d : CmDynArrs}
    (hs : s = { s0 with
      pos := s.pos, rs_n := s.rs_n, rs_ptop := s.rs_ptop,
      g_lmask := s.g_lmask, g_tin := s.g_tin, g_tto := s.g_tto,
      g_outs := s.g_outs, g_innet := s.g_innet, g_inneg := s.g_inneg,
      g_lnode := s.g_lnode, g_vs := s.g_vs }) :
    cmArenaMem s s0 top0 t d =
      (aigArraysMem s t.aig t.olit ⋆
       netTablesMem s t.bindArr t.ruleOff t.ruleN t.partnerArr t.flippedArr t.inNetArr
         t.outRefArr ⋆
       gateScratchMem s t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
       rsMem s d.rsM d.rsL d.rsH d.rsPool ⋆
       (region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
        tMem s0 d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 ⋆
        qMem s0 d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip ⋆
        rMem s0 d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool ⋆
        region (s0.w + s0.top) (s0.wlen.toNat - s0.top.toNat))) := by
  dsimp only [cmArenaMem]
  have h1 : tMem s d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 =
      tMem s0 d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 := by
    (conv => lhs; rw [hs]); rfl
  have h2 : qMem s d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip =
      qMem s0 d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip := by
    (conv => lhs; rw [hs]); rfl
  have h3 : rMem s d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool =
      rMem s0 d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool := by
    (conv => lhs; rw [hs]); rfl
  rw [h1, h2, h3, show s.w = s0.w by rw [hs], show s.top = s0.top by rw [hs],
    show s.wlen = s0.wlen by rw [hs]]
  fperm

/-- `n_gates` loop of `ar_check_main`. -/
public theorem main_gates_loop_wp (Γ : LeanQbe.T.Env)
    (hGate : ∀ xs m Q X, arDoGateSpec xs m Q X → Γ "ar_do_gate" [i64] [.bool] xs m Q X)
    {cx aig aigLen art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s0 : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t0 : CmTabArrs} {d0 : CmDynArrs} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t0.LenOk g s0) (hdLen : d0.LenOk s0.qcap.toNat)
    (hAig : AigRep g t0.aig t0.olit)
    (hBind : BindRep s0 g t0.bindArr t0.inNetArr t0.outRefArr)
    (hpos0 : s0.pos.toNat ≤ s0.nw.toNat)
    (hrsn0 : s0.rs_n.toNat ≤ s0.rs_cap.toNat) (hrspt0 : s0.rs_ptop.toNat ≤ s0.rs_pcap.toNat)
    (hTot0 : monoTotalWords d0.rsPool d0.rsM s0.rs_n.toNat ≤ s0.rs_ptop.toNat)
    (hSy0 : SymsBound d0.rsPool d0.rsM s0.rs_n.toNat s0.n_nets.toNat)
    (hOk0 : ∀ i < s0.rs_n.toNat,
      (d0.rsPool.getD (d0.rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSort0 : RulesSorted d0.rsPool d0.rsM s0.rs_n.toNat)
    (hRep0 : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ t0.bindArr) s0.n_nets.toNat t0.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t0.bindArr) s0 t0.ruleOff t0.ruleN
        d0.rsM d0.rsL d0.rsH d0.rsPool)
    (hm0 : (arCtxMem cx s0 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s0 s0 top0 t0 d0 ⋆
      bytes aig aigBytes ⋆ R) m0)
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hNext : ∀ (s1 : ArCtxState) (t1 : CmTabArrs) (d1 : CmDynArrs) (m1 : Mem 64),
      t1.LenOk g s0 → d1.LenOk s0.qcap.toNat →
      s1 = { s0 with
        pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
        g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
        g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
        g_lnode := s1.g_lnode, g_vs := s1.g_vs } →
      s1.pos.toNat ≤ s0.nw.toNat →
      s1.rs_n.toNat ≤ s0.rs_cap.toNat → s1.rs_ptop.toNat ≤ s0.rs_pcap.toNat →
      monoTotalWords d1.rsPool d1.rsM s1.rs_n.toNat ≤ s1.rs_ptop.toNat →
      SymsBound d1.rsPool d1.rsM s1.rs_n.toNat s0.n_nets.toNat →
      (∀ i < s1.rs_n.toNat,
        (d1.rsPool.getD (d1.rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      RulesSorted d1.rsPool d1.rsM s1.rs_n.toNat →
      (∀ ρ : Nat → Bool,
        PartnerRep (cSig g ρ t0.bindArr) s0.n_nets.toNat t1.partnerArr ∧
        RulesRep s0.modW (cSig g ρ t0.bindArr) s1 t1.ruleOff t1.ruleN
          d1.rsM d1.rsL d1.rsH d1.rsPool) →
      t1.olit = t0.olit → t1.bindArr = t0.bindArr →
      t1.inNetArr = t0.inNetArr → t1.outRefArr = t0.outRefArr →
      (arCtxMem cx s1 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s1 s0 top0 t1 d1 ⋆
        bytes aig aigBytes ⋆ R) m1 →
      wp Γ Q X (cmConesExpr cx aig aigLen art artLen) m1) :
    wp Γ Q X (cmGatesExpr cx aig aigLen art artLen) m0 := by
  unfold cmGatesExpr
  have hrcap30 : s0.rs_cap.toNat < 2 ^ 30 := by
    rw [hb.rs_cap_eq]; have := hb.cap_hi; omega
  have hrpcap32 : s0.rs_pcap.toNat < 2 ^ 32 := by
    rw [hb.rs_pcap_eq, hb.pcap_eq]; have := hb.cap_hi; omega
  refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
      let ⟨i, ⟨⟩⟩ := args
      i.toNat ≤ s0.n_gates.toNat ∧ rem = s0.n_gates.toNat - i.toNat ∧
      ∃ (sL : ArCtxState)
        (ro rn pa sn sp mn : List (BitVec 32)) (mv dn : List (BitVec 64))
        (gy : List (BitVec 32)) (gl gh : List (BitVec 64))
        (rm : List (BitVec 32)) (rl rh : List (BitVec 64)) (rp : List (BitVec 32)),
        let tL : CmTabArrs := { t0 with
          ruleOff := ro, ruleN := rn, partnerArr := pa, stkN := sn, stkP := sp,
          memoN := mn, memoV := mv, dense := dn, gsy := gy, gcl := gl, gch := gh }
        let dL : CmDynArrs := { d0 with rsM := rm, rsL := rl, rsH := rh, rsPool := rp }
        ro.length = t0.ruleOff.length ∧ rn.length = t0.ruleN.length ∧
        pa.length = t0.partnerArr.length ∧ sn.length = t0.stkN.length ∧
        sp.length = t0.stkP.length ∧ mn.length = t0.memoN.length ∧
        mv.length = t0.memoV.length ∧ dn.length = t0.dense.length ∧
        gy.length = t0.gsy.length ∧ gl.length = t0.gcl.length ∧ gh.length = t0.gch.length ∧
        rm.length = d0.rsM.length ∧ rl.length = d0.rsL.length ∧
        rh.length = d0.rsH.length ∧ rp.length = d0.rsPool.length ∧
        sL = { s0 with
          pos := sL.pos, rs_n := sL.rs_n, rs_ptop := sL.rs_ptop,
          g_lmask := sL.g_lmask, g_tin := sL.g_tin, g_tto := sL.g_tto,
          g_outs := sL.g_outs, g_innet := sL.g_innet, g_inneg := sL.g_inneg,
          g_lnode := sL.g_lnode, g_vs := sL.g_vs } ∧
        sL.pos.toNat ≤ s0.nw.toNat ∧
        sL.rs_n.toNat ≤ s0.rs_cap.toNat ∧ sL.rs_ptop.toNat ≤ s0.rs_pcap.toNat ∧
        monoTotalWords rp rm sL.rs_n.toNat ≤ sL.rs_ptop.toNat ∧
        SymsBound rp rm sL.rs_n.toNat s0.n_nets.toNat ∧
        (∀ j < sL.rs_n.toNat,
          (rp.getD (rm.getD j 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        RulesSorted rp rm sL.rs_n.toNat ∧
        (∀ ρ : Nat → Bool,
          PartnerRep (cSig g ρ t0.bindArr) s0.n_nets.toNat pa ∧
          RulesRep s0.modW (cSig g ρ t0.bindArr) sL ro rn rm rl rh rp) ∧
        (arCtxMem cx sL ⋆ bytes s0.art artBytes ⋆ cmArenaMem sL s0 top0 tL dL ⋆
          bytes aig aigBytes ⋆ R) mL) ?_ ?_
  · intro J rem ⟨i, ⟨⟩⟩ mL hrec ⟨hi_le, _, sL, ro, rn, pa, sn, sp, mn, mv, dn, gy, gl, gh,
      rm, rl, rh, rp, lro, lrn, lpa, lsn, lsp, lmn, lmv, ldn, lgy, lgl, lgh,
      lrm, lrl, lrh, lrp, hsL, hposL, hrsnL, hrsptL, hTotL, hSyL, hOkL, hSortL, hRepL, hmL⟩
    have hng_eq : sL.n_gates = s0.n_gates := by rw [hsL]
    sym =>
      fsteps
      · ftactic =>
          have hi_lt : i.toNat < s0.n_gates.toNat := by wnf_omega
          have hip1 := bv32_add1_lt hi_lt
          let Rgate : Mem 64 → Prop :=
            region (s0.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
            tMem s0 d0.tm0 d0.tm1 d0.ts0 d0.tl0 d0.th0 d0.ts1 d0.tl1 d0.th1 d0.pool0 d0.pool1 ⋆
            qMem s0 d0.qm d0.qs d0.ql d0.qh d0.ix d0.ix2 d0.bx d0.vqOff d0.vq d0.vqSkip ⋆
            rMem s0 d0.rm d0.rl d0.rh d0.rm2 d0.rl2 d0.rh2 d0.rpool ⋆
            region (s0.w + s0.top) (s0.wlen.toNat - s0.top.toNat) ⋆ bytes aig aigBytes ⋆ R
          have hm_g : (arCtxMem cx sL ⋆ bytes sL.art artBytes ⋆
              aigArraysMem sL t0.aig t0.olit ⋆
              netTablesMem sL t0.bindArr ro rn pa t0.flippedArr t0.inNetArr t0.outRefArr ⋆
              gateScratchMem sL sn sp mn mv dn gy gl gh ⋆ rsMem sL rm rl rh rp ⋆ Rgate) mL := by
            rw [arena_unpack_gate hsL] at hmL
            rw [show sL.art = s0.art by rw [hsL]]
            dsimp only [Rgate]; fperm hmL
          have hBindL : BindRep sL g t0.bindArr t0.inNetArr t0.outRefArr :=
            bindRep_rw hBind (by rw [hsL]) (by rw [hsL]) (by rw [hsL]) (by rw [hsL])
          have hgs := gate_scratch_bounds htLen lsn lsp lmn lmv ldn lgy lgl lgh
          dsimp only [Arg.val]
          apply wp_call_of_spec
          refine hGate _ _ _ _ ⟨sL, g, artBytes, t0.aig, t0.olit, t0.bindArr,
            ro, rn, pa, t0.flippedArr, t0.inNetArr, t0.outRefArr,
            sn, sp, mn, mv, dn, gy, gl, gh, rm, rl, rh, rp, Rgate,
            by rw [show sL.I = s0.I by rw [hsL]]; exact hb.s_I,
            by rw [show sL.M = s0.M by rw [hsL]]; exact hb.s_M, hb.g_M_le,
            by rw [show sL.n_nets = s0.n_nets by rw [hsL]]; exact hb.nnets_bd,
            by rw [show sL.rs_cap = s0.rs_cap by rw [hsL]]; exact hrcap30,
            by rw [show sL.rs_pcap = s0.rs_pcap by rw [hsL]]; exact hrpcap32,
            by rw [show sL.art = s0.art by rw [hsL]]; exact hb.art_fit,
            by rw [show sL.nw = s0.nw by rw [hsL], hb.nw4]; exact Nat.le_refl _,
            hgs.1, hgs.2.1, hgs.2.2.1, hgs.2.2.2.1, hgs.2.2.2.2.1, hgs.2.2.2.2.2.1,
            hgs.2.2.2.2.2.2.1, hgs.2.2.2.2.2.2.2,
            by rw [show sL.modW = s0.modW by rw [hsL]; rfl, show sL.mlo = s0.mlo by rw [hsL],
                 show sL.mhi = s0.mhi by rw [hsL]]; exact hb.masks,
            hAig, hBindL, hTotL, hOkL, hSortL,
            fun ρ => by
              rw [show sL.n_nets = s0.n_nets by rw [hsL],
                  show sL.modW = s0.modW by rw [hsL]; rfl]
              exact hRepL ρ,
            hm_g,
            fun ok s' ro' rn' pa' sn' sp' mn' mv' dn' gy' gl' gh' rm' rl' rh' rp' m'
              hrsn' hrspt' hpos' hs' lro' lrn' lpa' lsn' lsp' lmn' lmv' ldn' lgy' lgl' lgh'
              lrm' lrl' lrh' lrp' hok' hm' => ?_⟩
          have hs'_s0 : s' = { s0 with
              pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
              g_lmask := s'.g_lmask, g_tin := s'.g_tin, g_tto := s'.g_tto,
              g_outs := s'.g_outs, g_innet := s'.g_innet, g_inneg := s'.g_inneg,
              g_lnode := s'.g_lnode, g_vs := s'.g_vs } := by rw [hs', hsL]
          let t' : CmTabArrs := { t0 with
            ruleOff := ro', ruleN := rn', partnerArr := pa', stkN := sn', stkP := sp',
            memoN := mn', memoV := mv', dense := dn', gsy := gy', gcl := gl', gch := gh' }
          let d' : CmDynArrs := { d0 with rsM := rm', rsL := rl', rsH := rh', rsPool := rp' }
          have hdLen' : d'.LenOk s0.qcap.toNat := by
            dsimp only [CmDynArrs.LenOk, d']
            rw [lrm', lrl', lrh', lrp', lrm, lrl, lrh, lrp]; exact hdLen
          have hm'_arena : (arCtxMem cx s' ⋆ bytes s0.art artBytes ⋆
              cmArenaMem s' s0 top0 t' d' ⋆ bytes aig aigBytes ⋆ R) m' := by
            rw [arena_unpack_gate hs'_s0]
            rw [show s'.art = s0.art by rw [hs'_s0]] at hm'
            dsimp only [Rgate] at hm'; fperm hm'
          cases ok
          · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
            have htLen' : t'.LenOk g s0 := by
              dsimp only [CmTabArrs.LenOk, t']
              rw [lro', lrn', lpa', lsn', lsp', lmn', lmv', ldn', lgy', lgl', lgh',
                lro, lrn, lpa, lsn, lsp, lmn, lmv, ldn, lgy, lgl, lgh]; exact htLen
            have hdGeom' : DynGeom s' top0 s0.qcap.toNat := by
              refine DynGeom.preserve hb.dgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                (Or.inl ⟨by rw [hs'_s0], by rw [hs'_s0]⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
                rw [hs'_s0]
            have htGeom' := by
              refine tgeom_rw (s := s') hb.tgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                ?_ ?_ ?_ <;> rw [hs'_s0]
            exact FC.Head.head_wp_ret rfl (hFail s' m' (collapse_dyn_and_tables hb htLen' hdLen'
              hdGeom' (by rw [hs'_s0]) (by rw [hs'_s0])
              (by rw [show s'.top = s0.top by rw [hs'_s0], show s'.wlen = s0.wlen by rw [hs'_s0]]
                  exact hb.top_le_wlen)
              htGeom' hm'_arena))
          · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
            sym =>
              fsteps
              ftactic =>
                obtain ⟨hTot', hSy', hOk', hSort', hRep'⟩ := hok' rfl
                have hpos'_s0 : s'.pos.toNat ≤ s0.nw.toNat := by
                  rw [show sL.nw = s0.nw by rw [hsL]] at hpos'; exact hpos' hposL
                exact hrec (s0.n_gates.toNat - (i + 1#32).toNat) (i + 1#32, ⟨⟩) m' (by omega)
                  ⟨by omega, by rw [hip1], s', ro', rn', pa', sn', sp', mn', mv', dn', gy', gl',
                    gh', rm', rl', rh', rp', lro'.trans lro, lrn'.trans lrn, lpa'.trans lpa,
                    lsn'.trans lsn, lsp'.trans lsp, lmn'.trans lmn, lmv'.trans lmv, ldn'.trans ldn,
                    lgy'.trans lgy, lgl'.trans lgl, lgh'.trans lgh, lrm'.trans lrm, lrl'.trans lrl,
                    lrh'.trans lrh, lrp'.trans lrp, hs'_s0, hpos'_s0,
                    by rw [show s0.rs_cap = sL.rs_cap by rw [hsL]]; exact hrsn',
                    by rw [show s0.rs_pcap = sL.rs_pcap by rw [hsL]]; exact hrspt', hTot',
                    by rw [show sL.n_nets = s0.n_nets by rw [hsL]] at hSy'; exact hSy' hSyL,
                    hOk', hSort', fun ρ => by
                      rw [show sL.n_nets = s0.n_nets by rw [hsL],
                          show s'.modW = s0.modW by rw [hs'_s0]; rfl] at hRep'
                      exact hRep' ρ,
                    hm'_arena⟩
      · ftactic =>
          have htLenL : ({ t0 with
              ruleOff := ro, ruleN := rn, partnerArr := pa, stkN := sn, stkP := sp,
              memoN := mn, memoV := mv, dense := dn, gsy := gy, gcl := gl, gch := gh } :
              CmTabArrs).LenOk g s0 := by
            dsimp only [CmTabArrs.LenOk]
            rw [lro, lrn, lpa, lsn, lsp, lmn, lmv, ldn, lgy, lgl, lgh]; exact htLen
          have hdLenL : ({ d0 with rsM := rm, rsL := rl, rsH := rh, rsPool := rp } :
              CmDynArrs).LenOk s0.qcap.toNat := by
            dsimp only [CmDynArrs.LenOk]; rw [lrm, lrl, lrh, lrp]; exact hdLen
          have hExitG := hNext sL _ _ mL htLenL hdLenL hsL hposL hrsnL hrsptL hTotL hSyL hOkL
            hSortL hRepL rfl rfl rfl rfl hmL
          unfold cmConesExpr cmGatesExpr at hExitG
          exact hExitG
  · intro J hJ
    sym =>
      fsteps
      ftactic =>
        exact hJ s0.n_gates.toNat (0#32, ⟨⟩) m0 ⟨Nat.zero_le _, Nat.sub_zero _, s0,
          t0.ruleOff, t0.ruleN, t0.partnerArr, t0.stkN, t0.stkP, t0.memoN, t0.memoV, t0.dense,
          t0.gsy, t0.gcl, t0.gch, d0.rsM, d0.rsL, d0.rsH, d0.rsPool,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, hpos0, hrsn0, hrspt0, hTot0, hSy0, hOk0, hSort0, hRep0, hm0⟩

private theorem arena_unpack_cone {s0 s1 s : ArCtxState} {top0 : Nat}
    {t : CmTabArrs} {d : CmDynArrs}
    (hs1 : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hs : s = { s1 with
      pos := s.pos, rs_n := s.rs_n, rs_ptop := s.rs_ptop,
      tc := s.tc, tn := s.tn, pc := s.pc, ptop := s.ptop, qn := s.qn,
      ix := s.ix, ix2 := s.ix2, cur_rm := s.cur_rm, cur_rl := s.cur_rl,
      cur_rh := s.cur_rh, cur_rp := s.cur_rp, cur_nr := s.cur_nr }) :
    cmArenaMem s s0 top0 t d =
      (array (t := i32) s.rule_off t.ruleOff ⋆ array (t := i32) s.rule_n t.ruleN ⋆
       array (t := i32) s.partner t.partnerArr ⋆ rsMem s d.rsM d.rsL d.rsH d.rsPool ⋆
       tMem s d.tm0 d.tm1 d.ts0 d.tl0 d.th0 d.ts1 d.tl1 d.th1 d.pool0 d.pool1 ⋆
       qMem s d.qm d.qs d.ql d.qh d.ix d.ix2 d.bx d.vqOff d.vq d.vqSkip ⋆
       (aigArraysMem s1 t.aig t.olit ⋆
        arrayPad i32 s1.bind t.bindArr ⋆ u32PadTail s1.rule_off t.ruleOff.length ⋆
        u32PadTail s1.rule_n t.ruleN.length ⋆ u32PadTail s1.partner t.partnerArr.length ⋆
        arrayPad i8 s1.flipped t.flippedArr ⋆ arrayPad i32 s1.in_net t.inNetArr ⋆
        arrayPad i32 s1.out_ref t.outRefArr ⋆
        gateScratchMem s1 t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch ⋆
        region (s1.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
        rMem s1 d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool ⋆
        region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat))) := by
  dsimp only [cmArenaMem]
  have h1 : aigArraysMem s t.aig t.olit = aigArraysMem s1 t.aig t.olit := by
    (conv => lhs; rw [hs]); rfl
  have h2 : gateScratchMem s t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch =
      gateScratchMem s1 t.stkN t.stkP t.memoN t.memoV t.dense t.gsy t.gcl t.gch := by
    (conv => lhs; rw [hs]); rfl
  have h3 : rMem s d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool =
      rMem s1 d.rm d.rl d.rh d.rm2 d.rl2 d.rh2 d.rpool := by
    (conv => lhs; rw [hs]); rfl
  rw [h1, h2, h3, netTablesMem_unpack]
  simp only [arrayPad_u32_unfold,
    show s.bind = s1.bind by rw [hs], show s.rule_off = s1.rule_off by rw [hs],
    show s.rule_n = s1.rule_n by rw [hs], show s.partner = s1.partner by rw [hs],
    show s.flipped = s1.flipped by rw [hs], show s.in_net = s1.in_net by rw [hs],
    show s.out_ref = s1.out_ref by rw [hs], show s.w = s1.w by rw [hs],
    show s.top = s1.top by rw [hs], show s.wlen = s1.wlen by rw [hs],
    show s0.w = s1.w by rw [hs1]]
  fperm

private theorem dyn_lenOk_cone {d1 dL : CmDynArrs} {cap : Nat} (hdL : dL.LenOk cap)
    {rm' rp' tm0' tm1' pool0' pool1' qm' ix' ix2' bx' vqOff' vq' : List (BitVec 32)}
    {rl' rh' ts0' tl0' th0' ts1' tl1' th1' qs' ql' qh' : List (BitVec 64)}
    {vqSkip' : List (BitVec 8)}
    (l1 : rm'.length = dL.rsM.length) (l2 : rl'.length = dL.rsL.length)
    (l3 : rh'.length = dL.rsH.length) (l4 : rp'.length = dL.rsPool.length)
    (l5 : tm0'.length = dL.tm0.length) (l6 : tm1'.length = dL.tm1.length)
    (l7 : ts0'.length = dL.ts0.length) (l8 : tl0'.length = dL.tl0.length)
    (l9 : th0'.length = dL.th0.length) (l10 : ts1'.length = dL.ts1.length)
    (l11 : tl1'.length = dL.tl1.length) (l12 : th1'.length = dL.th1.length)
    (l13 : pool0'.length = dL.pool0.length) (l14 : pool1'.length = dL.pool1.length)
    (l15 : qm'.length = dL.qm.length) (l16 : qs'.length = dL.qs.length)
    (l17 : ql'.length = dL.ql.length) (l18 : qh'.length = dL.qh.length)
    (l19 : ix'.length = dL.ix.length) (l20 : ix2'.length = dL.ix2.length)
    (l21 : bx'.length = dL.bx.length) (l22 : vqOff'.length = dL.vqOff.length)
    (l23 : vq'.length = dL.vq.length) (l24 : vqSkip'.length = dL.vqSkip.length)
    (e1 : dL.rm = d1.rm) (e2 : dL.rl = d1.rl) (e3 : dL.rh = d1.rh)
    (e4 : dL.rm2 = d1.rm2) (e5 : dL.rl2 = d1.rl2) (e6 : dL.rh2 = d1.rh2)
    (e7 : dL.rpool = d1.rpool) :
    ({ d1 with
       rsM := rm', rsL := rl', rsH := rh', rsPool := rp',
       tm0 := tm0', tm1 := tm1', ts0 := ts0', tl0 := tl0', th0 := th0',
       ts1 := ts1', tl1 := tl1', th1 := th1', pool0 := pool0', pool1 := pool1',
       qm := qm', qs := qs', ql := ql', qh := qh', ix := ix', ix2 := ix2',
       bx := bx', vqOff := vqOff', vq := vq', vqSkip := vqSkip' } : CmDynArrs).LenOk cap := by
  rcases hdL with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
    a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩
  exact ⟨l1.trans a1, l2.trans a2, l3.trans a3, l4.trans a4, l5.trans a5, l6.trans a6,
    l7.trans a7, l8.trans a8, l9.trans a9, l10.trans a10, l11.trans a11, l12.trans a12,
    l13.trans a13, l14.trans a14, l15.trans a15, l16.trans a16, l17.trans a17, l18.trans a18,
    l19.trans a19, l20.trans a20, l21.trans a21, l22.trans a22, l23.trans a23, l24.trans a24,
    e1 ▸ a25, e2 ▸ a26, e3 ▸ a27, e4 ▸ a28, e5 ▸ a29, e6 ▸ a30, e7 ▸ a31⟩

private theorem cone_len_bounds {s0 sL : ArCtxState} {g : Aig} {top0 : Nat}
    {aigBytes artBytes : List UInt8} {dL : CmDynArrs}
    (hb : CmBase s0 g top0 aigBytes artBytes) (hdL : dL.LenOk s0.qcap.toNat)
    (htc : sL.tcap = s0.tcap) (hqc : sL.qcap = s0.qcap) (hpc : sL.pcap = s0.pcap) :
    sL.tcap.toNat ≤ dL.tm0.length ∧ sL.tcap.toNat ≤ dL.tm1.length ∧
    sL.tcap.toNat ≤ dL.ts0.length ∧ sL.tcap.toNat ≤ dL.tl0.length ∧
    sL.tcap.toNat ≤ dL.th0.length ∧ sL.tcap.toNat ≤ dL.ts1.length ∧
    sL.tcap.toNat ≤ dL.tl1.length ∧ sL.tcap.toNat ≤ dL.th1.length ∧
    sL.pcap.toNat ≤ dL.pool0.length ∧ sL.pcap.toNat ≤ dL.pool1.length ∧
    sL.qcap.toNat ≤ dL.qm.length ∧ sL.qcap.toNat ≤ dL.qs.length ∧
    sL.qcap.toNat ≤ dL.ql.length ∧ sL.qcap.toNat ≤ dL.qh.length ∧
    sL.qcap.toNat ≤ dL.ix.length ∧ sL.qcap.toNat ≤ dL.ix2.length ∧
    dL.ix.length = dL.ix2.length ∧ sL.tcap.toNat ≤ dL.bx.length ∧
    sL.qcap.toNat ≤ dL.bx.length ∧ sL.qcap.toNat + 1 ≤ dL.vqOff.length ∧
    sL.pcap.toNat ≤ dL.vq.length ∧ sL.qcap.toNat ≤ dL.vqSkip.length := by
  rcases hdL with ⟨_, _, _, _, dtm0, dtm1, dts0, dtl0, dth0, dts1, dtl1, dth1, dp0, dp1,
    dqm, dqs, dql, dqh, dix, dix2, dbx, dvqo, dvq, dvqs, _⟩
  rw [htc, hqc, hpc, hb.tcap_eq, hb.pcap_eq]
  exact ⟨Nat.le_of_eq dtm0.symm, Nat.le_of_eq dtm1.symm, Nat.le_of_eq dts0.symm,
    Nat.le_of_eq dtl0.symm, Nat.le_of_eq dth0.symm, Nat.le_of_eq dts1.symm,
    Nat.le_of_eq dtl1.symm, Nat.le_of_eq dth1.symm, Nat.le_of_eq dp0.symm,
    Nat.le_of_eq dp1.symm, Nat.le_of_eq dqm.symm, Nat.le_of_eq dqs.symm,
    Nat.le_of_eq dql.symm, Nat.le_of_eq dqh.symm, Nat.le_of_eq dix.symm,
    Nat.le_of_eq dix2.symm, dix.trans dix2.symm, Nat.le_of_eq dbx.symm,
    Nat.le_of_eq dbx.symm, Nat.le_of_eq dvqo.symm, Nat.le_of_eq dvq.symm,
    Nat.le_of_eq dvqs.symm⟩

/-- `n_cones` loop of `ar_check_main`. -/
public theorem main_cones_loop_wp (Γ : LeanQbe.T.Env)
    (hCone : ∀ xs m Q X, arDoConeSpec xs m Q X → Γ "ar_do_cone" [i64] [.bool] xs m Q X)
    {cx aig aigLen art artLen : Val i64} {Q : Post [.bool]} {X : XPost}
    {s0 s1 : ArCtxState} {g : Aig} {top0 : Nat} {aigBytes artBytes : List UInt8}
    {t1 : CmTabArrs} {d1 : CmDynArrs} {R : Mem 64 → Prop} {m1 : Mem 64}
    (hb : CmBase s0 g top0 aigBytes artBytes)
    (htLen : t1.LenOk g s0) (hdLen : d1.LenOk s0.qcap.toNat)
    (hs1 : s1 = { s0 with
      pos := s1.pos, rs_n := s1.rs_n, rs_ptop := s1.rs_ptop,
      g_lmask := s1.g_lmask, g_tin := s1.g_tin, g_tto := s1.g_tto,
      g_outs := s1.g_outs, g_innet := s1.g_innet, g_inneg := s1.g_inneg,
      g_lnode := s1.g_lnode, g_vs := s1.g_vs })
    (hpc1 : s1.pc.toNat < 2) (htc1 : s1.tc.toNat < 2)
    (hpos1 : s1.pos.toNat ≤ s0.nw.toNat)
    (hrsn1 : s1.rs_n.toNat ≤ s0.rs_cap.toNat) (hrspt1 : s1.rs_ptop.toNat ≤ s0.rs_pcap.toNat)
    (hTot1 : monoTotalWords d1.rsPool d1.rsM s1.rs_n.toNat ≤ s1.rs_ptop.toNat)
    (hSy1 : SymsBound d1.rsPool d1.rsM s1.rs_n.toNat s0.n_nets.toNat)
    (hOk1 : ∀ i < s1.rs_n.toNat,
      (d1.rsPool.getD (d1.rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32)
    (hSort1 : RulesSorted d1.rsPool d1.rsM s1.rs_n.toNat)
    (hRep1 : ∀ ρ : Nat → Bool,
      PartnerRep (cSig g ρ t1.bindArr) s0.n_nets.toNat t1.partnerArr ∧
      RulesRep s0.modW (cSig g ρ t1.bindArr) s1 t1.ruleOff t1.ruleN
        d1.rsM d1.rsL d1.rsH d1.rsPool)
    (hm1 : (arCtxMem cx s1 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s1 s0 top0 t1 d1 ⋆
      bytes aig aigBytes ⋆ R) m1)
    (hFail : ∀ (s' : ArCtxState) (m' : Mem 64),
      (arCtxMem cx s' ⋆ region (s0.w + 776#64) (s0.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes s0.art artBytes ⋆ R) m' → Q (false, ⟨⟩) m')
    (hNext : ∀ (s2 : ArCtxState) (t2 : CmTabArrs) (d2 : CmDynArrs) (m2 : Mem 64),
      t2.LenOk g s0 → d2.LenOk s0.qcap.toNat →
      s2 = { s1 with
        pos := s2.pos, rs_n := s2.rs_n, rs_ptop := s2.rs_ptop,
        tc := s2.tc, tn := s2.tn, pc := s2.pc, ptop := s2.ptop, qn := s2.qn,
        ix := s2.ix, ix2 := s2.ix2, cur_rm := s2.cur_rm, cur_rl := s2.cur_rl,
        cur_rh := s2.cur_rh, cur_rp := s2.cur_rp, cur_nr := s2.cur_nr } →
      (s2.ix = s0.ix ∧ s2.ix2 = s0.ix2) ∨ (s2.ix = s0.ix2 ∧ s2.ix2 = s0.ix) →
      s2.pc.toNat < 2 → s2.tc.toNat < 2 → s2.pos.toNat ≤ s0.nw.toNat →
      s2.rs_n.toNat ≤ s0.rs_cap.toNat → s2.rs_ptop.toNat ≤ s0.rs_pcap.toNat →
      monoTotalWords d2.rsPool d2.rsM s2.rs_n.toNat ≤ s2.rs_ptop.toNat →
      SymsBound d2.rsPool d2.rsM s2.rs_n.toNat s0.n_nets.toNat →
      (∀ i < s2.rs_n.toNat,
        (d2.rsPool.getD (d2.rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) →
      RulesSorted d2.rsPool d2.rsM s2.rs_n.toNat →
      (∀ ρ : Nat → Bool,
        PartnerRep (cSig g ρ t1.bindArr) s0.n_nets.toNat t2.partnerArr ∧
        RulesRep s0.modW (cSig g ρ t1.bindArr) s2 t2.ruleOff t2.ruleN
          d2.rsM d2.rsL d2.rsH d2.rsPool) →
      t2.olit = t1.olit → t2.bindArr = t1.bindArr →
      t2.inNetArr = t1.inNetArr → t2.outRefArr = t1.outRefArr →
      (arCtxMem cx s2 ⋆ bytes s0.art artBytes ⋆ cmArenaMem s2 s0 top0 t2 d2 ⋆
        bytes aig aigBytes ⋆ R) m2 →
      wp Γ Q X (cmSp0Expr cx aig aigLen art artLen) m2) :
    wp Γ Q X (cmConesExpr cx aig aigLen art artLen) m1 := by
  unfold cmConesExpr cmGatesExpr
  have htcap30 : s0.tcap.toNat < 2 ^ 30 := by
    rw [hb.tcap_eq]; have := hb.cap_hi; omega
  have hqcap32 : s0.qcap.toNat + 16 < 2 ^ 32 := by have := hb.cap_hi; omega
  have hpcap32 : s0.pcap.toNat < 2 ^ 32 := by
    rw [hb.pcap_eq]; have := hb.cap_hi; omega
  have hrcap30 : s0.rs_cap.toNat < 2 ^ 30 := by
    rw [hb.rs_cap_eq]; have := hb.cap_hi; omega
  have hrpcap32 : s0.rs_pcap.toNat < 2 ^ 32 := by
    rw [hb.rs_pcap_eq, hb.pcap_eq]; have := hb.cap_hi; omega
  have hrpcap4g : s0.rs_pcap.toNat ≤ 4000000000 := by
    rw [hb.rs_pcap_eq, hb.pcap_eq]; have := hb.cap_hi; omega
  have h2nn32 : 2 * s0.n_nets.toNat < 2 ^ 32 := by have := hb.nnets_bd; omega
  refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i32]) (mL : Mem 64) =>
      let ⟨i, ⟨⟩⟩ := args
      i.toNat ≤ s0.n_cones.toNat ∧ rem = s0.n_cones.toNat - i.toNat ∧
      ∃ (sL : ArCtxState) (ro rn : List (BitVec 32)) (dL : CmDynArrs),
        let tL : CmTabArrs := { t1 with ruleOff := ro, ruleN := rn }
        ro.length = t1.ruleOff.length ∧ rn.length = t1.ruleN.length ∧
        dL.LenOk s0.qcap.toNat ∧
        dL.rm = d1.rm ∧ dL.rl = d1.rl ∧ dL.rh = d1.rh ∧
        dL.rm2 = d1.rm2 ∧ dL.rl2 = d1.rl2 ∧ dL.rh2 = d1.rh2 ∧ dL.rpool = d1.rpool ∧
        sL = { s1 with
          pos := sL.pos, rs_n := sL.rs_n, rs_ptop := sL.rs_ptop,
          tc := sL.tc, tn := sL.tn, pc := sL.pc, ptop := sL.ptop, qn := sL.qn,
          ix := sL.ix, ix2 := sL.ix2, cur_rm := sL.cur_rm, cur_rl := sL.cur_rl,
          cur_rh := sL.cur_rh, cur_rp := sL.cur_rp, cur_nr := sL.cur_nr } ∧
        ((sL.ix = s0.ix ∧ sL.ix2 = s0.ix2) ∨ (sL.ix = s0.ix2 ∧ sL.ix2 = s0.ix)) ∧
        sL.pc.toNat < 2 ∧ sL.tc.toNat < 2 ∧ sL.pos.toNat ≤ s0.nw.toNat ∧
        sL.rs_n.toNat ≤ s0.rs_cap.toNat ∧ sL.rs_ptop.toNat ≤ s0.rs_pcap.toNat ∧
        monoTotalWords dL.rsPool dL.rsM sL.rs_n.toNat ≤ sL.rs_ptop.toNat ∧
        SymsBound dL.rsPool dL.rsM sL.rs_n.toNat s0.n_nets.toNat ∧
        (∀ j < sL.rs_n.toNat,
          (dL.rsPool.getD (dL.rsM.getD j 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
        RulesSorted dL.rsPool dL.rsM sL.rs_n.toNat ∧
        (∀ ρ : Nat → Bool,
          RulesRep s0.modW (cSig g ρ t1.bindArr) sL ro rn
            dL.rsM dL.rsL dL.rsH dL.rsPool) ∧
        (arCtxMem cx sL ⋆ bytes s0.art artBytes ⋆ cmArenaMem sL s0 top0 tL dL ⋆
          bytes aig aigBytes ⋆ R) mL) ?_ ?_
  · intro J rem ⟨i, ⟨⟩⟩ mL hrec ⟨hi_le, _, sL, ro, rn, dL, lro, lrn, hdL,
      hrm, hrl, hrh, hrm2, hrl2, hrh2, hrp, hsL, hixSw, hpcL, htcL, hposL,
      hrsnL, hrsptL, hTotL, hSyL, hOkL, hSortL, hRepL, hmL⟩
    have hnc_eq : sL.n_cones = s0.n_cones := by rw [hsL, hs1]
    sym =>
      fsteps
      · ftactic =>
          have hi_lt : i.toNat < s0.n_cones.toNat := by wnf_omega
          have hip1 := bv32_add1_lt hi_lt
          let Rcone : Mem 64 → Prop :=
            aigArraysMem s1 t1.aig t1.olit ⋆ arrayPad i32 s1.bind t1.bindArr ⋆
            u32PadTail s1.rule_off ro.length ⋆ u32PadTail s1.rule_n rn.length ⋆
            u32PadTail s1.partner t1.partnerArr.length ⋆ arrayPad i8 s1.flipped t1.flippedArr ⋆
            arrayPad i32 s1.in_net t1.inNetArr ⋆ arrayPad i32 s1.out_ref t1.outRefArr ⋆
            gateScratchMem s1 t1.stkN t1.stkP t1.memoN t1.memoV t1.dense t1.gsy t1.gcl t1.gch ⋆
            region (s1.w + BitVec.ofNat 64 top0) (align8 top0 - top0) ⋆
            rMem s1 d1.rm d1.rl d1.rh d1.rm2 d1.rl2 d1.rh2 d1.rpool ⋆
            region (s1.w + s1.top) (s1.wlen.toNat - s1.top.toNat) ⋆ bytes aig aigBytes ⋆ R
          have hm_c : (arCtxMem cx sL ⋆ bytes sL.art artBytes ⋆
              array (t := i32) sL.rule_off ro ⋆ array (t := i32) sL.rule_n rn ⋆
              array (t := i32) sL.partner t1.partnerArr ⋆ rsMem sL dL.rsM dL.rsL dL.rsH dL.rsPool ⋆
              tMem sL dL.tm0 dL.tm1 dL.ts0 dL.tl0 dL.th0 dL.ts1 dL.tl1 dL.th1 dL.pool0 dL.pool1 ⋆
              qMem sL dL.qm dL.qs dL.ql dL.qh dL.ix dL.ix2 dL.bx dL.vqOff dL.vq dL.vqSkip ⋆
              Rcone) mL := by
            rw [arena_unpack_cone hs1 hsL, hrm, hrl, hrh, hrm2, hrl2, hrh2, hrp] at hmL
            rw [show sL.art = s0.art by rw [hsL, hs1]]
            dsimp only [Rcone]; fperm hmL
          dsimp only [Arg.val]
          apply wp_call_of_spec
          have hsL_tc : sL.tcap = s0.tcap := by rw [hsL, hs1]
          have hsL_qc : sL.qcap = s0.qcap := by rw [hsL, hs1]
          have hsL_pc : sL.pcap = s0.pcap := by rw [hsL, hs1]
          have hsL_rc : sL.rs_cap = s0.rs_cap := by rw [hsL, hs1]
          have hsL_rpc : sL.rs_pcap = s0.rs_pcap := by rw [hsL, hs1]
          have hsL_nn : sL.n_nets = s0.n_nets := by rw [hsL, hs1]
          have hcb := cone_len_bounds hb hdL hsL_tc hsL_qc hsL_pc
          refine hCone _ _ _ _ ⟨sL, artBytes, ro, rn, t1.partnerArr,
            dL.rsM, dL.rsL, dL.rsH, dL.rsPool, dL.tm0, dL.tm1, dL.ts0, dL.tl0, dL.th0,
            dL.ts1, dL.tl1, dL.th1, dL.pool0, dL.pool1, dL.qm, dL.qs, dL.ql, dL.qh,
            dL.ix, dL.ix2, dL.bx, dL.vqOff, dL.vq, dL.vqSkip,
            fun σ => ∃ ρ : Nat → Bool, σ = cSig g ρ t1.bindArr, Rcone,
            hpcL, htcL,
            hsL_tc ▸ htcap30, hsL_qc ▸ hb.cap_lo, hsL_qc ▸ hqcap32, hsL_pc ▸ hpcap32,
            hsL_rc ▸ hrcap30, hsL_rpc ▸ hrpcap32, hsL_rpc ▸ hrpcap4g,
            hsL_nn ▸ hb.nnets_bd, hsL_nn ▸ h2nn32,
            by rw [show sL.art = s0.art by rw [hsL, hs1]]; exact hb.art_fit,
            by rw [show sL.nw = s0.nw by rw [hsL, hs1], hb.nw4]; exact Nat.le_refl _,
            hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1, hcb.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hcb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            by rw [show sL.modW = s0.modW by rw [hsL, hs1]; rfl,
                 show sL.mlo = s0.mlo by rw [hsL, hs1],
                 show sL.mhi = s0.mhi by rw [hsL, hs1]]; exact hb.masks,
            hTotL, hOkL, hSortL, ⟨cSig g (fun _ => false) t1.bindArr, fun _ => false, rfl⟩,
            fun σ ⟨ρ, hρ⟩ => by
              subst hρ
              rw [show sL.n_nets = s0.n_nets by rw [hsL, hs1],
                  show sL.modW = s0.modW by rw [hsL, hs1]; rfl]
              exact ⟨(hRep1 ρ).1, hRepL ρ⟩,
            hm_c,
            fun ok s' ro' rn' rm' rl' rh' rp' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1'
              pool0' pool1' qm' qs' ql' qh' ix' ix2' bx' vqOff' vq' vqSkip' m'
              hpc' htc' hrsn' hrspt' hpos' hs' lro' lrn' lrm' lrl' lrh' lrp'
              ltm0' ltm1' lts0' ltl0' lth0' lts1' ltl1' lth1' lp0' lp1'
              lqm' lqs' lql' lqh' lix' lix2' hix_sw' lbx' lvqo' lvq' lvqs' hok' hm' => ?_⟩
          have hs'_s1 : s' = { s1 with
              pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
              tc := s'.tc, tn := s'.tn, pc := s'.pc, ptop := s'.ptop, qn := s'.qn,
              ix := s'.ix, ix2 := s'.ix2, cur_rm := s'.cur_rm, cur_rl := s'.cur_rl,
              cur_rh := s'.cur_rh, cur_rp := s'.cur_rp, cur_nr := s'.cur_nr } := by
            rw [hs', hsL]
          have hix_sw0 : (s'.ix = s0.ix ∧ s'.ix2 = s0.ix2) ∨
              (s'.ix = s0.ix2 ∧ s'.ix2 = s0.ix) := by
            rcases hixSw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hix_sw' with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨h3.trans h1, h4.trans h2⟩
            · exact Or.inr ⟨h3.trans h2, h4.trans h1⟩
            · exact Or.inr ⟨h3.trans h1, h4.trans h2⟩
            · exact Or.inl ⟨h3.trans h2, h4.trans h1⟩
          let t' : CmTabArrs := { t1 with ruleOff := ro', ruleN := rn' }
          let d' : CmDynArrs := { d1 with
            rsM := rm', rsL := rl', rsH := rh', rsPool := rp',
            tm0 := tm0', tm1 := tm1', ts0 := ts0', tl0 := tl0', th0 := th0',
            ts1 := ts1', tl1 := tl1', th1 := th1', pool0 := pool0', pool1 := pool1',
            qm := qm', qs := qs', ql := ql', qh := qh', ix := ix', ix2 := ix2',
            bx := bx', vqOff := vqOff', vq := vq', vqSkip := vqSkip' }
          have hdLen' : d'.LenOk s0.qcap.toNat :=
            dyn_lenOk_cone hdL lrm' lrl' lrh' lrp' ltm0' ltm1' lts0' ltl0' lth0' lts1' ltl1' lth1'
              lp0' lp1' lqm' lqs' lql' lqh' lix' lix2' lbx' lvqo' lvq' lvqs'
              hrm hrl hrh hrm2 hrl2 hrh2 hrp
          have hm'_arena : (arCtxMem cx s' ⋆ bytes s0.art artBytes ⋆
              cmArenaMem s' s0 top0 t' d' ⋆ bytes aig aigBytes ⋆ R) m' := by
            rw [arena_unpack_cone hs1 hs'_s1, lro', lrn']
            rw [show s'.art = s0.art by rw [hs'_s1, hs1]] at hm'
            dsimp only [Rcone] at hm'; fperm hm'
          cases ok
          · refine FC.Head.head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
            have htLen' : t'.LenOk g s0 := by
              dsimp only [CmTabArrs.LenOk, t']; rw [lro', lrn', lro, lrn]; exact htLen
            have hdGeom' : DynGeom s' top0 s0.qcap.toNat := by
              refine DynGeom.preserve hb.dgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                hix_sw0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hs'_s1, hs1]
            have htGeom' := by
              refine tgeom_rw (s := s') hb.tgeom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
                ?_ ?_ ?_ <;> rw [hs'_s1, hs1]
            exact FC.Head.head_wp_ret rfl (hFail s' m' (collapse_dyn_and_tables hb htLen' hdLen'
              hdGeom' (by rw [hs'_s1, hs1]) (by rw [hs'_s1, hs1])
              (by rw [show s'.top = s0.top by rw [hs'_s1, hs1],
                      show s'.wlen = s0.wlen by rw [hs'_s1, hs1]]; exact hb.top_le_wlen)
              htGeom' hm'_arena))
          · refine FC.Head.head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
            sym =>
              fsteps
              ftactic =>
                obtain ⟨hTot', hSy', hOk', hSort', hRep'⟩ := hok' rfl
                have hpos'_s0 : s'.pos.toNat ≤ s0.nw.toNat := by
                  rw [show sL.nw = s0.nw by rw [hsL, hs1]] at hpos'; exact hpos' hposL
                exact hrec (s0.n_cones.toNat - (i + 1#32).toNat) (i + 1#32, ⟨⟩) m' (by omega)
                  ⟨by omega, by rw [hip1], s', ro', rn', d', lro'.trans lro, lrn'.trans lrn,
                    hdLen', rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs'_s1, hix_sw0, hpc', htc',
                    hpos'_s0,
                    by rw [show s0.rs_cap = sL.rs_cap by rw [hsL, hs1]]; exact hrsn',
                    by rw [show s0.rs_pcap = sL.rs_pcap by rw [hsL, hs1]]; exact hrspt', hTot',
                    by rw [show sL.n_nets = s0.n_nets by rw [hsL, hs1]] at hSy'; exact hSy' hSyL,
                    hOk', hSort', fun ρ => by
                      rw [show s0.modW = s'.modW by rw [hs'_s1, hs1]; rfl]
                      exact hRep' (cSig g ρ t1.bindArr) ⟨ρ, rfl⟩,
                    hm'_arena⟩
      · ftactic =>
          have htLenL : ({ t1 with ruleOff := ro, ruleN := rn } : CmTabArrs).LenOk g s0 := by
            dsimp only [CmTabArrs.LenOk]; rw [lro, lrn]; exact htLen
          have hExitC := hNext sL _ dL mL htLenL hdL hsL hixSw hpcL htcL hposL hrsnL hrsptL hTotL
            hSyL hOkL hSortL (fun ρ => ⟨(hRep1 ρ).1, hRepL ρ⟩) rfl rfl rfl rfl hmL
          unfold cmSp0Expr cmConesExpr cmGatesExpr at hExitC
          exact hExitC
  · intro J hJ
    sym =>
      fsteps
      ftactic =>
        exact hJ s0.n_cones.toNat (0#32, ⟨⟩) m1 ⟨Nat.zero_le _, Nat.sub_zero _, s1,
          t1.ruleOff, t1.ruleN, d1, rfl, rfl, hdLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, Or.inl ⟨by rw [hs1], by rw [hs1]⟩, hpc1, htc1, hpos1, hrsn1, hrspt1,
          hTot1, hSy1, hOk1, hSort1, fun ρ => (hRep1 ρ).2, hm1⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
