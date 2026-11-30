/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base

/-!
# Shared Driver Geometry Lemmas (`Arisca.Proofs.Lib.Driver`)

Pure preservation lemma `DynGeom.preserve` over `Spec.Driver.DynGeom`.
Zero `Src.*` imports, zero `Proof.*` imports, zero hub imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T.Examples.Arisca.Spec

/-- Preserve `DynGeom` across `ar_check_main` field updates (including `ix`/`ix2` swaps). -/
public theorem DynGeom.preserve {s s' : ArCtxState} {top0 cap : Nat} (hg : DynGeom s top0 cap)
    (htop : s'.top = s.top) (hw : s'.w = s.w)
    (hrsm : s'.rs_m = s.rs_m) (hrsl : s'.rs_l = s.rs_l) (hrsh : s'.rs_h = s.rs_h)
    (hrsp : s'.rs_pool = s.rs_pool) (htm : s'.tm = s.tm) (hts : s'.ts = s.ts)
    (htl : s'.tl = s.tl) (hth : s'.th = s.th) (hpool : s'.pool = s.pool)
    (hqm : s'.qm = s.qm) (hqs : s'.qs = s.qs) (hql : s'.ql = s.ql) (hqh : s'.qh = s.qh)
    (hix : (s'.ix = s.ix ∧ s'.ix2 = s.ix2) ∨ (s'.ix = s.ix2 ∧ s'.ix2 = s.ix))
    (hbx : s'.bx = s.bx) (hvqo : s'.vq_off = s.vq_off) (hvq : s'.vq = s.vq)
    (hvqs : s'.vq_skip = s.vq_skip) (hrm : s'.rm = s.rm) (hrl : s'.rl = s.rl) (hrh : s'.rh = s.rh)
    (hrm2 : s'.rm2 = s.rm2) (hrl2 : s'.rl2 = s.rl2) (hrh2 : s'.rh2 = s.rh2)
    (hrp : s'.rpool = s.rpool) : DynGeom s' top0 cap :=
  { top_eq := htop ▸ hg.top_eq, rs_m_eq := hrsm ▸ hw ▸ hg.rs_m_eq,
    rs_l_eq := hrsl ▸ hrsm ▸ hg.rs_l_eq, rs_h_eq := hrsh ▸ hrsl ▸ hg.rs_h_eq,
    rs_pool_eq := hrsp ▸ hrsh ▸ hg.rs_pool_eq, tm0_eq := htm ▸ hrsp ▸ hg.tm0_eq,
    ts0_eq := hts ▸ htm ▸ hg.ts0_eq, tl0_eq := htl ▸ hts ▸ hg.tl0_eq,
    th0_eq := hth ▸ htl ▸ hg.th0_eq, tm1_eq := htm ▸ hth ▸ hg.tm1_eq,
    ts1_eq := hts ▸ htm ▸ hg.ts1_eq, tl1_eq := htl ▸ hts ▸ hg.tl1_eq,
    th1_eq := hth ▸ htl ▸ hg.th1_eq, pool0_eq := hpool ▸ hth ▸ hg.pool0_eq,
    pool1_eq := hpool ▸ hg.pool1_eq, qm_eq := hqm ▸ hpool ▸ hg.qm_eq,
    qs_eq := hqs ▸ hqm ▸ hg.qs_eq, ql_eq := hql ▸ hqs ▸ hg.ql_eq,
    qh_eq := hqh ▸ hql ▸ hg.qh_eq,
    ix_pair_eq := by
      rcases hix with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa only [h1, h2, hqh] using hg.ix_pair_eq
      · rw [h1, h2, hqh]; exact hg.ix_pair_eq.symm
    bx_eq := hbx ▸ hqh ▸ hg.bx_eq, vq_off_eq := hvqo ▸ hbx ▸ hg.vq_off_eq,
    vq_eq := hvq ▸ hvqo ▸ hg.vq_eq, vq_skip_eq := hvqs ▸ hvq ▸ hg.vq_skip_eq,
    rm_eq := hrm ▸ hvqs ▸ hg.rm_eq, rl_eq := hrl ▸ hrm ▸ hg.rl_eq,
    rh_eq := hrh ▸ hrl ▸ hg.rh_eq, rm2_eq := hrm2 ▸ hrh ▸ hg.rm2_eq,
    rl2_eq := hrl2 ▸ hrm2 ▸ hg.rl2_eq, rh2_eq := hrh2 ▸ hrl2 ▸ hg.rh2_eq,
    rpool_eq := hrp ▸ hrh2 ▸ hg.rpool_eq }

end LeanQbe.T.Examples.Arisca.Spec.Driver
