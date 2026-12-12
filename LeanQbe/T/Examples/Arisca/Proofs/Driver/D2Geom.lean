/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_aalloc
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Arisca.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Arisca.Proofs.Lib.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Parse.Basic
import LeanQbe.T.Logic.SlabChain
import LeanQbe.T.Logic.SlabLayout

/-!
# ARiSCA Dynamic Arena Geometry & Allocator Lemmas (`Arisca.Proofs.Driver.D2Geom`)

Exact `DynGeom` collapse lemmas and allocation step specification for `ar_setup_dynamic`.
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
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Parse

@[local framecalc ←] private theorem reg64_of_region (a : BitVec 64) (n : Nat)
    (hfit : FC.Later (8 * n ≤ 2 ^ 64)) (m : Mem 64) (h : region a (8 * n) m) :
    SlabChain.reg64 a n m :=
  SlabChain.reg64_of_region hfit h

@[local framecalc ←] private theorem regPad32_of_region (a : BitVec 64) (n : Nat)
    (hfit : FC.Later (align8 (4 * n) ≤ 2 ^ 64)) (m : Mem 64)
    (h : region a (align8 (4 * n)) m) : SlabChain.regPad32 a n m :=
  SlabChain.regPad32_of_region hfit h

@[local framecalc ←] private theorem regPad8_of_region (a : BitVec 64) (n : Nat)
    (hfit : FC.Later (align8 n ≤ 2 ^ 64)) (m : Mem 64)
    (h : region a (align8 n) m) : SlabChain.regPad8 a n m :=
  SlabChain.regPad8_of_region hfit h

@[local framecalc →] private theorem reg64_open (a : BitVec 64) (n : Nat) (m : Mem 64)
    (h : SlabChain.reg64 a n m) : ∃ xs : List (BitVec 64), xs.length = n ∧ array64 a xs m :=
  SlabChain.reg64_elim h

@[local framecalc →] private theorem regPad32_open (a : BitVec 64) (n : Nat) (m : Mem 64)
    (h : SlabChain.regPad32 a n m) :
    ∃ xs : List (BitVec 32), xs.length = n ∧ arrayPad i32 a xs m :=
  SlabChain.regPad32_elim h

@[local framecalc →] private theorem regPad8_open (a : BitVec 64) (n : Nat) (m : Mem 64)
    (h : SlabChain.regPad8 a n m) :
    ∃ xs : List (BitVec 8), xs.length = n ∧ arrayPad i8 a xs m :=
  SlabChain.regPad8_elim h

private theorem dyn_segs_sum (a4 a8 ap avo avs : Nat) :
    a4 + (a8 + (a8 + (ap + (a4 + (a8 + (a8 + (a8 + (a4 + (a8 + (a8 + (a8 + (ap + (ap +
      (a4 + (a8 + (a8 + (a8 + (a4 + (a4 + (a4 + (avo + (ap + (avs + (a4 + (a8 + (a8 +
      (a4 + (a8 + (a8 + ap))))))))))))))))))))))))))))) =
      9 * a4 + 15 * a8 + 5 * ap + avo + avs := by omega

private theorem pack_rsMem (s : ArCtxState) (cap : Nat) (h4 : align8 (4 * cap) ≤ 2 ^ 64)
    (h8 : 8 * cap ≤ 2 ^ 64) (hp : align8 (4 * (12 * cap)) ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region s.rs_m (align8 (4 * cap)) ⋆ region s.rs_l (8 * cap) ⋆
      region s.rs_h (8 * cap) ⋆ region s.rs_pool (align8 (4 * (12 * cap)))) m) :
    ∃ (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32)),
      rsM.length = cap ∧ rsL.length = cap ∧ rsH.length = cap ∧ rsPool.length = 12 * cap ∧
      rsMem s rsM rsL rsH rsPool m := by
  have hregs : (SlabChain.regPad32 s.rs_m cap ⋆ SlabChain.reg64 s.rs_l cap ⋆
      SlabChain.reg64 s.rs_h cap ⋆ SlabChain.regPad32 s.rs_pool (12 * cap)) m := by
    framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]
  clear hm
  framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]

private theorem pack_tMem (s : ArCtxState) (cap : Nat) (h4 : align8 (4 * cap) ≤ 2 ^ 64)
    (h8 : 8 * cap ≤ 2 ^ 64) (hp : align8 (4 * (12 * cap)) ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region (s.tm.getD 0 0#64) (align8 (4 * cap)) ⋆ region (s.ts.getD 0 0#64) (8 * cap) ⋆
      region (s.tl.getD 0 0#64) (8 * cap) ⋆ region (s.th.getD 0 0#64) (8 * cap) ⋆
      region (s.tm.getD 1 0#64) (align8 (4 * cap)) ⋆ region (s.ts.getD 1 0#64) (8 * cap) ⋆
      region (s.tl.getD 1 0#64) (8 * cap) ⋆ region (s.th.getD 1 0#64) (8 * cap) ⋆
      region (s.pool.getD 0 0#64) (align8 (4 * (12 * cap))) ⋆
      region (s.pool.getD 1 0#64) (align8 (4 * (12 * cap)))) m) :
    ∃ (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 : List (BitVec 32)),
      tm0.length = cap ∧ tm1.length = cap ∧ ts0.length = cap ∧ tl0.length = cap ∧
      th0.length = cap ∧ ts1.length = cap ∧ tl1.length = cap ∧ th1.length = cap ∧
      pool0.length = 12 * cap ∧ pool1.length = 12 * cap ∧
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 m := by
  have hregs : (SlabChain.regPad32 (s.tm.getD 0 0#64) cap ⋆
      SlabChain.reg64 (s.ts.getD 0 0#64) cap ⋆ SlabChain.reg64 (s.tl.getD 0 0#64) cap ⋆
      SlabChain.reg64 (s.th.getD 0 0#64) cap ⋆ SlabChain.regPad32 (s.tm.getD 1 0#64) cap ⋆
      SlabChain.reg64 (s.ts.getD 1 0#64) cap ⋆ SlabChain.reg64 (s.tl.getD 1 0#64) cap ⋆
      SlabChain.reg64 (s.th.getD 1 0#64) cap ⋆ SlabChain.regPad32 (s.pool.getD 0 0#64) (12 * cap) ⋆
      SlabChain.regPad32 (s.pool.getD 1 0#64) (12 * cap)) m := by
    framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]
  clear hm
  framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]

private theorem pack_qMem (s : ArCtxState) (cap : Nat) (h4 : align8 (4 * cap) ≤ 2 ^ 64)
    (h8 : 8 * cap ≤ 2 ^ 64) (hp : align8 (4 * (12 * cap)) ≤ 2 ^ 64)
    (hvo : align8 (4 * (cap + 1)) ≤ 2 ^ 64) (hvs : align8 cap ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region s.qm (align8 (4 * cap)) ⋆ region s.qs (8 * cap) ⋆
      region s.ql (8 * cap) ⋆ region s.qh (8 * cap) ⋆
      region s.ix (align8 (4 * cap)) ⋆ region s.ix2 (align8 (4 * cap)) ⋆
      region s.bx (align8 (4 * cap)) ⋆ region s.vq_off (align8 (4 * (cap + 1))) ⋆
      region s.vq (align8 (4 * (12 * cap))) ⋆ region s.vq_skip (align8 cap)) m) :
    ∃ (qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8)),
      qm.length = cap ∧ qs.length = cap ∧ ql.length = cap ∧ qh.length = cap ∧
      ix.length = cap ∧ ix2.length = cap ∧ bx.length = cap ∧ vqOff.length = cap + 1 ∧
      vq.length = 12 * cap ∧ vqSkip.length = cap ∧
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip m := by
  have hregs : (SlabChain.regPad32 s.qm cap ⋆ SlabChain.reg64 s.qs cap ⋆
      SlabChain.reg64 s.ql cap ⋆ SlabChain.reg64 s.qh cap ⋆ SlabChain.regPad32 s.ix cap ⋆
      SlabChain.regPad32 s.ix2 cap ⋆ SlabChain.regPad32 s.bx cap ⋆
      SlabChain.regPad32 s.vq_off (cap + 1) ⋆ SlabChain.regPad32 s.vq (12 * cap) ⋆
      SlabChain.regPad8 s.vq_skip cap) m := by
    framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]
  clear hm
  framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]

private theorem pack_rMem (s : ArCtxState) (cap : Nat) (h4 : align8 (4 * cap) ≤ 2 ^ 64)
    (h8 : 8 * cap ≤ 2 ^ 64) (hp : align8 (4 * (12 * cap)) ≤ 2 ^ 64) {m : Mem 64}
    (hm : (region s.rm (align8 (4 * cap)) ⋆ region s.rl (8 * cap) ⋆
      region s.rh (8 * cap) ⋆ region s.rm2 (align8 (4 * cap)) ⋆
      region s.rl2 (8 * cap) ⋆ region s.rh2 (8 * cap) ⋆
      region s.rpool (align8 (4 * (12 * cap)))) m) :
    ∃ (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
      (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64)) (rpool : List (BitVec 32)),
      rm.length = cap ∧ rl.length = cap ∧ rh.length = cap ∧ rm2.length = cap ∧
      rl2.length = cap ∧ rh2.length = cap ∧ rpool.length = 12 * cap ∧
      rMem s rm rl rh rm2 rl2 rh2 rpool m := by
  have hregs : (SlabChain.regPad32 s.rm cap ⋆ SlabChain.reg64 s.rl cap ⋆
      SlabChain.reg64 s.rh cap ⋆ SlabChain.regPad32 s.rm2 cap ⋆ SlabChain.reg64 s.rl2 cap ⋆
      SlabChain.reg64 s.rh2 cap ⋆ SlabChain.regPad32 s.rpool (12 * cap)) m := by
    framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]
  clear hm
  framecalc [-LeanQbe.T.FC.region_open, -fc_arrayPad]

private theorem dyn_pop_alloc {cx : BitVec 64} {s0 s : ArCtxState} {baseTop cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (htop0 : baseTop ≤ align8 s0.top.toNat)
    (hs_w : s.w = s0.w) (hgeom : DynGeom s s0.top.toNat cap)
    (hix1 : s.ix = s.qh + BitVec.ofNat 64 (8 * cap))
    (hix2 : s.ix2 = s.ix + BitVec.ofNat 64 (align8 (4 * cap)))
    (hm : (arCtxMem cx s ⋆
      region (s0.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m) :
    ∃ (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
      (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64)) (rpool : List (BitVec 32)),
      rsM.length = cap ∧ rsL.length = cap ∧ rsH.length = cap ∧
      rsPool.length = 12 * cap ∧ tm0.length = cap ∧ tm1.length = cap ∧
      ts0.length = cap ∧ tl0.length = cap ∧ th0.length = cap ∧ ts1.length = cap ∧
      tl1.length = cap ∧ th1.length = cap ∧ pool0.length = 12 * cap ∧
      pool1.length = 12 * cap ∧ qm.length = cap ∧ qs.length = cap ∧ ql.length = cap ∧
      qh.length = cap ∧ ix.length = cap ∧ ix2.length = cap ∧ bx.length = cap ∧
      vqOff.length = cap + 1 ∧ vq.length = 12 * cap ∧ vqSkip.length = cap ∧
      rm.length = cap ∧ rl.length = cap ∧ rh.length = cap ∧ rm2.length = cap ∧
      rl2.length = cap ∧ rh2.length = cap ∧ rpool.length = 12 * cap ∧
      (arCtxMem cx s ⋆
        region (s0.w + BitVec.ofNat 64 baseTop) (align8 s0.top.toNat - baseTop) ⋆
        rsMem s rsM rsL rsH rsPool ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
        rMem s rm rl rh rm2 rl2 rh2 rpool ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m := by
  let a4 := align8 (4 * cap)
  let a8 := 8 * cap
  let ap := 4 * (12 * cap)
  let avo := align8 (4 * (cap + 1))
  let avs := align8 cap
  let rs : List (BitVec 64 × Nat) :=
    [ (s0.w + BitVec.ofNat 64 baseTop, align8 s0.top.toNat - baseTop)
    , (s.rs_m, a4), (s.rs_l, a8), (s.rs_h, a8), (s.rs_pool, ap)
    , (s.tm.getD 0 0#64, a4), (s.ts.getD 0 0#64, a8), (s.tl.getD 0 0#64, a8)
    , (s.th.getD 0 0#64, a8), (s.tm.getD 1 0#64, a4), (s.ts.getD 1 0#64, a8)
    , (s.tl.getD 1 0#64, a8), (s.th.getD 1 0#64, a8)
    , (s.pool.getD 0 0#64, ap), (s.pool.getD 1 0#64, ap)
    , (s.qm, a4), (s.qs, a8), (s.ql, a8), (s.qh, a8)
    , (s.ix, a4), (s.ix2, a4), (s.bx, a4), (s.vq_off, avo)
    , (s.vq, ap), (s.vq_skip, avs)
    , (s.rm, a4), (s.rl, a8), (s.rh, a8), (s.rm2, a4)
    , (s.rl2, a8), (s.rh2, a8), (s.rpool, ap) ]
  have hsum : (rs.map Prod.snd).sum = s.top.toNat - baseTop := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [dyn_segs_sum, hgeom.top_eq]
    dsimp only [dynEndTop, a4, a8, ap, avo, avs]
    rw [show align8 (4 * (cap + 1)) = align8 (4 * cap + 4) from by rw [Nat.mul_add]]
    omega
  have hcon : SlabChain.Contig (s0.w + BitVec.ofNat 64 baseTop) rs :=
    ⟨rfl, by rw [hgeom.rs_m_eq, hs_w, addr_add_ofNat, Nat.add_sub_cancel' htop0],
      hgeom.rs_l_eq, hgeom.rs_h_eq, hgeom.rs_pool_eq, hgeom.tm0_eq,
      hgeom.ts0_eq, hgeom.tl0_eq, hgeom.th0_eq, hgeom.tm1_eq, hgeom.ts1_eq, hgeom.tl1_eq,
      hgeom.th1_eq, hgeom.pool0_eq, hgeom.pool1_eq, hgeom.qm_eq, hgeom.qs_eq,
      hgeom.ql_eq, hgeom.qh_eq, hix1, hix2,
      by rw [hgeom.bx_eq, hix2, hix1, addr_add_ofNat, addr_add_ofNat, Nat.two_mul],
      hgeom.vq_off_eq, hgeom.vq_eq, hgeom.vq_skip_eq, hgeom.rm_eq, hgeom.rl_eq,
      hgeom.rh_eq, hgeom.rm2_eq, hgeom.rl2_eq, hgeom.rh2_eq, hgeom.rpool_eq, trivial⟩
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  obtain ⟨m11, m12, hu1, hd1, h11, h12⟩ := sep_iff.mp h1
  obtain ⟨m111, m112, hu2, hd2, h111, h112⟩ := sep_iff.mp h11
  have hm_rs : ((arCtxMem cx s ⋆ SlabChain.regionSeq rs) ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, sep_iff.mpr ⟨m11, m12, hu1, hd1,
      sep_iff.mpr ⟨m111, m112, hu2, hd2, h111,
        SlabChain.region_to_regionSeq (s0.w + BitVec.ofNat 64 baseTop) rs hcon
          (by rw [hsum]; omega) m112 (hsum ▸ h112)⟩, h12⟩, h2⟩
  have hap : ap = align8 (4 * (12 * cap)) := by dsimp only [ap]; unfold align8; omega
  dsimp only [rs, SlabChain.regionSeq] at hm_rs
  rw [hap] at hm_rs
  have htot := hgeom.top_eq; dsimp only [dynEndTop] at htot
  have hvo : align8 (4 * (cap + 1)) = align8 (4 * cap + 4) := by rw [Nat.mul_add]
  have hlt_a4 : a4 ≤ 2 ^ 64 := by dsimp only [a4]; omega
  have hlt_a8 : a8 ≤ 2 ^ 64 := by dsimp only [a8]; omega
  have hlt_ap : align8 (4 * (12 * cap)) ≤ 2 ^ 64 := by rw [← hap]; dsimp only [ap]; omega
  have hlt_avo : align8 (4 * (cap + 1)) ≤ 2 ^ 64 := by rw [hvo]; omega
  have hlt_avs : avs ≤ 2 ^ 64 := by dsimp only [avs]; omega
  have hm_groups : (arCtxMem cx s ⋆
      (region (s0.w + BitVec.ofNat 64 baseTop) (align8 s0.top.toNat - baseTop) ⋆
      ((region s.rs_m a4 ⋆ region s.rs_l a8 ⋆ region s.rs_h a8 ⋆
        region s.rs_pool (align8 (4 * (12 * cap)))) ⋆
      ((region (s.tm.getD 0 0#64) a4 ⋆ region (s.ts.getD 0 0#64) a8 ⋆
        region (s.tl.getD 0 0#64) a8 ⋆ region (s.th.getD 0 0#64) a8 ⋆
        region (s.tm.getD 1 0#64) a4 ⋆ region (s.ts.getD 1 0#64) a8 ⋆
        region (s.tl.getD 1 0#64) a8 ⋆ region (s.th.getD 1 0#64) a8 ⋆
        region (s.pool.getD 0 0#64) (align8 (4 * (12 * cap))) ⋆
        region (s.pool.getD 1 0#64) (align8 (4 * (12 * cap)))) ⋆
      ((region s.qm a4 ⋆ region s.qs a8 ⋆ region s.ql a8 ⋆ region s.qh a8 ⋆
        region s.ix a4 ⋆ region s.ix2 a4 ⋆ region s.bx a4 ⋆ region s.vq_off avo ⋆
        region s.vq (align8 (4 * (12 * cap))) ⋆ region s.vq_skip avs) ⋆
      ((region s.rm a4 ⋆ region s.rl a8 ⋆ region s.rh a8 ⋆ region s.rm2 a4 ⋆
        region s.rl2 a8 ⋆ region s.rh2 a8 ⋆ region s.rpool (align8 (4 * (12 * cap)))) ⋆
      (region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R))))))) m :=
    sep_cast hm_rs (by simp only [sep_emp]; ac_rfl)
  obtain ⟨m_ctx, m_a, hu_a, hd_a, h_ctx, h_a⟩ := sep_iff.mp hm_groups
  obtain ⟨m_pre, m_b, hu_b, hd_b, h_pre, h_b⟩ := sep_iff.mp h_a
  obtain ⟨m_rs, m_c, hu_c, hd_c, h_rs, h_c⟩ := sep_iff.mp h_b
  obtain ⟨m_t, m_d, hu_d, hd_d, h_t, h_d⟩ := sep_iff.mp h_c
  obtain ⟨m_q, m_e, hu_e, hd_e, h_q, h_e⟩ := sep_iff.mp h_d
  obtain ⟨m_r, m_tail, hu_f, hd_f, h_r, h_tail⟩ := sep_iff.mp h_e
  obtain ⟨rsM, rsL, rsH, rsPool, l1, l2, l3, l4, hp_rs⟩ :=
    pack_rsMem s cap hlt_a4 hlt_a8 hlt_ap h_rs
  obtain ⟨tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
    l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, hp_t⟩ :=
    pack_tMem s cap hlt_a4 hlt_a8 hlt_ap h_t
  obtain ⟨qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip,
    l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, hp_q⟩ :=
    pack_qMem s cap hlt_a4 hlt_a8 hlt_ap hlt_avo hlt_avs h_q
  obtain ⟨rm, rl, rh, rm2, rl2, rh2, rpool,
    l25, l26, l27, l28, l29, l30, l31, hp_r⟩ :=
    pack_rMem s cap hlt_a4 hlt_a8 hlt_ap h_r
  have hm_out : (arCtxMem cx s ⋆
      region (s0.w + BitVec.ofNat 64 baseTop) (align8 s0.top.toNat - baseTop) ⋆
      rsMem s rsM rsL rsH rsPool ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
      rMem s rm rl rh rm2 rl2 rh2 rpool ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m :=
    sep_cast (sep_iff.mpr ⟨m_ctx, m_a, hu_a, hd_a, h_ctx,
      sep_iff.mpr ⟨m_pre, m_b, hu_b, hd_b, h_pre,
        sep_iff.mpr ⟨m_rs, m_c, hu_c, hd_c, hp_rs,
          sep_iff.mpr ⟨m_t, m_d, hu_d, hd_d, hp_t,
            sep_iff.mpr ⟨m_q, m_e, hu_e, hd_e, hp_q,
              sep_iff.mpr ⟨m_r, m_tail, hu_f, hd_f, hp_r, h_tail⟩⟩⟩⟩⟩⟩) (by ac_rfl)
  exact ⟨rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1, pool0, pool1,
    qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip, rm, rl, rh, rm2, rl2, rh2, rpool,
    l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20,
    l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, hm_out⟩

public theorem align8_sub_le (n : Nat) : align8 n ≤ n + 7 := by unfold align8; omega

public theorem dyn_slack_le {wlen : Nat} (top0 cap : Nat) (htop : align8 top0 ≤ top0 + 7)
    (hrem : 401 * cap + 4096 ≤ wlen - top0) :
    dynEndTop top0 cap ≤ wlen := by
  have ha4 := align8_sub_le (4 * cap)
  have havo := align8_sub_le (4 * cap + 4)
  have havs := align8_sub_le cap
  dsimp only [dynEndTop]
  omega

local macro "mk_dyn_cont" w:term "," baseTop:term "," wlen:term "," top:term ","
    nbytes:term "," cx:term "," s:term "," R:term "," Q:term : term =>
  `(∀ (ret newTop : BitVec 64) (m' : Mem 64),
      $baseTop ≤ newTop.toNat → newTop.toNat ≤ $wlen →
      (ret ≠ 0#64 → ret = $w + BitVec.ofNat 64 (align8 ($top).toNat) ∧
        newTop.toNat = align8 ($top).toNat + ($nbytes).toNat) →
      (arCtxMem $cx (toArCtxState (($s).toArCtx.set_top newTop)) ⋆
        region ($w + BitVec.ofNat 64 $baseTop) (newTop.toNat - $baseTop) ⋆
        region ($w + newTop) ($wlen - newTop.toNat) ⋆ $R) m' →
      $Q (ret, ⟨⟩) m')

/-- Single-step `fcall`-compatible spec for sequential `ar_aalloc` calls in `ar_setup_dynamic`.
Uses `toArCtxState (s.toArCtx.set_top newTop)` so chained calls keep `O(k)` linear AST size. -/
@[expose] public def dynAllocSpec (w : BitVec 64) (baseTop wlen : Nat) : Spec [i64, i64] [i64] :=
  fun ⟨cx, nbytes, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (top : BitVec 64) (R : Mem 64 → Prop),
      0 < w.toNat ∧ w.toNat + wlen < 2 ^ 64 ∧
      s.w = w ∧ s.wlen.toNat = wlen ∧ s.top = top ∧
      baseTop ≤ top.toNat ∧ top.toNat ≤ wlen ∧
      (arCtxMem cx s ⋆
        region (w + BitVec.ofNat 64 baseTop) (top.toNat - baseTop) ⋆
        region (w + top) (wlen - top.toNat) ⋆ R) m ∧
      mk_dyn_cont w, baseTop, wlen, top, nbytes, cx, s, R, Q

public theorem dyn_alloc_has (Γ : T.Env)
    (hAlloc : ∀ xs m Q X, arAallocSpec xs m Q X →
      Γ "ar_aalloc" [i64, i64] [i64] xs m Q X)
    (w : BitVec 64) (baseTop wlen : Nat) :
    Γ.Has "ar_aalloc" (dynAllocSpec w baseTop wlen) := by
  rintro ⟨cx, nbytes, ⟨⟩⟩ m Q X
    ⟨s, top, R, hwpos, hfit, hw_eq, hwl_eq, htop_eq, hbase, htop, hm, hk⟩
  cases hw_eq; cases htop_eq
  have hl : ArCtxLengthsOk s := by ar_ctx_lengths
  rw [← hwl_eq] at hm htop hfit
  exact ar_aalloc_seq_step (R := R) Γ hAlloc hwpos hfit hbase htop
    (by simpa only [sep_assoc] using hm)
    fun ret newTop m' hb ht hdisj hm' =>
      hk ret newTop m' hb (by rw [hwl_eq] at ht; exact ht)
        (fun hne => by
          rcases hdisj with ⟨rfl, _⟩ | ⟨_, hr, hn⟩
          · exact absurd rfl hne
          · exact ⟨hr, hn⟩)
        (by
          have hst : toArCtxState (s.toArCtx.set_top newTop) = { s with top := newTop } := by
            rw [toArCtx_set_top, toArCtxState_toArCtx (by ar_ctx_lengths)]
          rw [hst, ← hwl_eq]
          simpa only [sep_assoc] using hm')

public theorem dyn_fail_wrap {cx : BitVec 64} {s0 s' : ArCtxState} {baseTop : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hfit : s0.w.toNat + s0.wlen.toNat < 2 ^ 64)
    (hbase : baseTop ≤ s'.top.toNat) (htop : s'.top.toNat ≤ s0.wlen.toNat)
    (hm : (arCtxMem cx s' ⋆
      region (s0.w + BitVec.ofNat 64 baseTop) (s'.top.toNat - baseTop) ⋆
      region (s0.w + s'.top) (s0.wlen.toNat - s'.top.toNat) ⋆ R) m') :
    (arCtxMem cx s' ⋆
      region (s0.w + BitVec.ofNat 64 baseTop) (s0.wlen.toNat - baseTop) ⋆ R) m' := by
  framecalc

private theorem getD_set2_0 {l : List (BitVec 64)} {a b : BitVec 64} (h : l.length = 2) :
    ((l.set 0 a).set 1 b).getD 0 0#64 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide),
    List.getElem?_set_self (by omega)]
  rfl

private theorem getD_set2_1 {l : List (BitVec 64)} {a b : BitVec 64} (h : l.length = 2) :
    ((l.set 0 a).set 1 b).getD 1 0#64 = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [h])]; rfl

private theorem dyn_collapse_ord {s : ArCtxState} {top0 cap : Nat}
    {rsM rsPool tm0 tm1 pool0 pool1 qm ixA ixB bx vqOff vq rm rm2 rpool : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 qs ql qh rl rh rl2 rh2 : List (BitVec 64)}
    {vqSkip : List (BitVec 8)} {pA pB : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (htop : s.top.toNat = dynEndTop top0 cap) (_hle : align8 top0 ≤ s.top.toNat)
    (hfit : s.top.toNat ≤ 2 ^ 64)
    (hrsm : s.rs_m = s.w + BitVec.ofNat 64 (align8 top0))
    (hrsl : s.rs_l = s.rs_m + BitVec.ofNat 64 (align8 (4 * cap)))
    (hrsh : s.rs_h = s.rs_l + BitVec.ofNat 64 (8 * cap))
    (hrsp : s.rs_pool = s.rs_h + BitVec.ofNat 64 (8 * cap))
    (htm0 : s.tm.getD 0 0#64 = s.rs_pool + BitVec.ofNat 64 (4 * (12 * cap)))
    (hts0 : s.ts.getD 0 0#64 = s.tm.getD 0 0#64 + BitVec.ofNat 64 (align8 (4 * cap)))
    (htl0 : s.tl.getD 0 0#64 = s.ts.getD 0 0#64 + BitVec.ofNat 64 (8 * cap))
    (hth0 : s.th.getD 0 0#64 = s.tl.getD 0 0#64 + BitVec.ofNat 64 (8 * cap))
    (htm1 : s.tm.getD 1 0#64 = s.th.getD 0 0#64 + BitVec.ofNat 64 (8 * cap))
    (hts1 : s.ts.getD 1 0#64 = s.tm.getD 1 0#64 + BitVec.ofNat 64 (align8 (4 * cap)))
    (htl1 : s.tl.getD 1 0#64 = s.ts.getD 1 0#64 + BitVec.ofNat 64 (8 * cap))
    (hth1 : s.th.getD 1 0#64 = s.tl.getD 1 0#64 + BitVec.ofNat 64 (8 * cap))
    (hp0 : s.pool.getD 0 0#64 = s.th.getD 1 0#64 + BitVec.ofNat 64 (8 * cap))
    (hp1 : s.pool.getD 1 0#64 = s.pool.getD 0 0#64 + BitVec.ofNat 64 (4 * (12 * cap)))
    (hqm : s.qm = s.pool.getD 1 0#64 + BitVec.ofNat 64 (4 * (12 * cap)))
    (hqs : s.qs = s.qm + BitVec.ofNat 64 (align8 (4 * cap)))
    (hql : s.ql = s.qs + BitVec.ofNat 64 (8 * cap))
    (hqh : s.qh = s.ql + BitVec.ofNat 64 (8 * cap))
    (hpA : pA = s.qh + BitVec.ofNat 64 (8 * cap))
    (hpB : pB = pA + BitVec.ofNat 64 (align8 (4 * cap)))
    (hbx : s.bx = pB + BitVec.ofNat 64 (align8 (4 * cap)))
    (hvqo : s.vq_off = s.bx + BitVec.ofNat 64 (align8 (4 * cap)))
    (hvq : s.vq = s.vq_off + BitVec.ofNat 64 (align8 (4 * (cap + 1))))
    (hvqs : s.vq_skip = s.vq + BitVec.ofNat 64 (4 * (12 * cap)))
    (hrm : s.rm = s.vq_skip + BitVec.ofNat 64 (align8 cap))
    (hrl : s.rl = s.rm + BitVec.ofNat 64 (align8 (4 * cap)))
    (hrh : s.rh = s.rl + BitVec.ofNat 64 (8 * cap))
    (hrm2 : s.rm2 = s.rh + BitVec.ofNat 64 (8 * cap))
    (hrl2 : s.rl2 = s.rm2 + BitVec.ofNat 64 (align8 (4 * cap)))
    (hrh2 : s.rh2 = s.rl2 + BitVec.ofNat 64 (8 * cap))
    (hrp : s.rpool = s.rh2 + BitVec.ofNat 64 (8 * cap))
    (l1 : rsM.length = cap) (l2 : rsL.length = cap) (l3 : rsH.length = cap)
    (l4 : rsPool.length = 12 * cap) (l5 : tm0.length = cap) (l6 : tm1.length = cap)
    (l7 : ts0.length = cap) (l8 : tl0.length = cap) (l9 : th0.length = cap)
    (l10 : ts1.length = cap) (l11 : tl1.length = cap) (l12 : th1.length = cap)
    (l13 : pool0.length = 12 * cap) (l14 : pool1.length = 12 * cap)
    (l15 : qm.length = cap) (l16 : qs.length = cap) (l17 : ql.length = cap)
    (l18 : qh.length = cap) (l19 : ixA.length = cap) (l20 : ixB.length = cap)
    (l21 : bx.length = cap) (l22 : vqOff.length = cap + 1) (l23 : vq.length = 12 * cap)
    (l24 : vqSkip.length = cap) (l25 : rm.length = cap) (l26 : rl.length = cap)
    (l27 : rh.length = cap) (l28 : rm2.length = cap) (l29 : rl2.length = cap)
    (l30 : rh2.length = cap) (l31 : rpool.length = 12 * cap)
    (hm : (arrayPad i32 s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
      arrayPad i32 s.rs_pool rsPool ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      arrayPad i32 s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
      arrayPad i32 pA ixA ⋆ arrayPad i32 pB ixB ⋆ arrayPad i32 s.bx bx ⋆
      arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆ arrayPad i8 s.vq_skip vqSkip ⋆
      rMem s rm rl rh rm2 rl2 rh2 rpool ⋆ R) m) :
    (region (s.w + BitVec.ofNat 64 (align8 top0)) (s.top.toNat - align8 top0) ⋆ R) m := by
  have h4c : ∀ {xs : List (BitVec 32)},
      xs.length = cap → Ty.bytes i32 * xs.length = 4 * cap :=
    fun h => by simp [Ty.bytes, Ty.size, h]
  have h4p : ∀ {xs : List (BitVec 32)}, xs.length = 12 * cap →
      Ty.bytes i32 * xs.length = 4 * (12 * cap) :=
    fun h => by simp [Ty.bytes, Ty.size, h]
  have h4vo : Ty.bytes i32 * vqOff.length = 4 * (cap + 1) := by
    simp [Ty.bytes, Ty.size, l22]
  have h1vs : Ty.bytes i8 * vqSkip.length = cap := by simp [Ty.bytes, Ty.size, l24]
  let segs : List SlabSeg :=
    [SlabSeg.ofArrayAlign8 i32 rsM (4 * cap) (h4c l1),
     SlabSeg.ofArray64 rsL cap l2,
     SlabSeg.ofArray64 rsH cap l3,
     SlabSeg.ofArrayAlign8 i32 rsPool (4 * (12 * cap)) (h4p l4),
     SlabSeg.ofArrayAlign8 i32 tm0 (4 * cap) (h4c l5),
     SlabSeg.ofArray64 ts0 cap l7, SlabSeg.ofArray64 tl0 cap l8,
     SlabSeg.ofArray64 th0 cap l9,
     SlabSeg.ofArrayAlign8 i32 tm1 (4 * cap) (h4c l6),
     SlabSeg.ofArray64 ts1 cap l10, SlabSeg.ofArray64 tl1 cap l11,
     SlabSeg.ofArray64 th1 cap l12,
     SlabSeg.ofArrayAlign8 i32 pool0 (4 * (12 * cap)) (h4p l13),
     SlabSeg.ofArrayAlign8 i32 pool1 (4 * (12 * cap)) (h4p l14),
     SlabSeg.ofArrayAlign8 i32 qm (4 * cap) (h4c l15),
     SlabSeg.ofArray64 qs cap l16, SlabSeg.ofArray64 ql cap l17,
     SlabSeg.ofArray64 qh cap l18,
     SlabSeg.ofArrayAlign8 i32 ixA (4 * cap) (h4c l19),
     SlabSeg.ofArrayAlign8 i32 ixB (4 * cap) (h4c l20),
     SlabSeg.ofArrayAlign8 i32 bx (4 * cap) (h4c l21),
     SlabSeg.ofArrayAlign8 i32 vqOff (4 * (cap + 1)) h4vo,
     SlabSeg.ofArrayAlign8 i32 vq (4 * (12 * cap)) (h4p l23),
     SlabSeg.ofArrayAlign8 i8 vqSkip cap h1vs,
     SlabSeg.ofArrayAlign8 i32 rm (4 * cap) (h4c l25),
     SlabSeg.ofArray64 rl cap l26, SlabSeg.ofArray64 rh cap l27,
     SlabSeg.ofArrayAlign8 i32 rm2 (4 * cap) (h4c l28),
     SlabSeg.ofArray64 rl2 cap l29, SlabSeg.ofArray64 rh2 cap l30,
     SlabSeg.ofArrayAlign8 i32 rpool (4 * (12 * cap)) (h4p l31)]
  have hap : align8 (4 * (12 * cap)) = 4 * (12 * cap) := by
    rw [show 4 * (12 * cap) = 8 * (6 * cap) from by
      rw [← Nat.mul_assoc, show (4 * 12 : Nat) = 8 * 6 from rfl, Nat.mul_assoc]]
    exact align8_mul8 (6 * cap)
  have hvo : align8 (4 * (cap + 1)) = align8 (4 * cap + 4) := by rw [Nat.mul_add]
  have htot : SlabChain.totalBytes segs = s.top.toNat - align8 top0 := by
    have hde : dynEndTop top0 cap = align8 top0 +
        (9 * align8 (4 * cap) + 15 * (8 * cap) + 5 * (4 * (12 * cap)) +
         align8 (4 * cap + 4) + align8 cap) := by
      simp only [dynEndTop, Nat.add_assoc]
    rw [htop, hde, Nat.add_sub_cancel_left]
    simp only [segs, SlabChain.totalBytes, SlabSeg.ofArrayAlign8, SlabSeg.ofArray,
      SlabSeg.ofArray64, hap, hvo, Nat.add_zero]
    exact dyn_segs_sum _ _ _ _ _
  refine SlabChain.to_region_frame htot (Nat.le_trans (Nat.sub_le _ _) hfit) ?_
  have hm' := hm
  have hb32 : i32.bytes = 4 := rfl
  have hb8 : i8.bytes = 1 := rfl
  simp only [tMem, rMem, arrayPad, SlabSeg.ofArrayAlign8, SlabSeg.ofArray, hb32, hb8,
    l1, l4, l5, l6, l13, l14, l15, l19, l20, l21, l22, l23, l24, l25, l28, l31,
    Nat.one_mul, hap, Nat.sub_self, region_zero, sep_emp, sep_assoc] at hm'
  simp only [segs, SlabChain.eval, SlabSeg.ofArrayAlign8, SlabSeg.ofArray, SlabSeg.ofArray64,
    hap, Nat.sub_self, region_zero, sep_emp, sep_assoc]
  rw [← hrsm, ← hrsl, ← hrsh, ← hrsp, ← htm0, ← hts0, ← htl0, ← hth0, ← htm1, ← hts1,
    ← htl1, ← hth1, ← hp0, ← hp1, ← hqm, ← hqs, ← hql, ← hqh, ← hpA, ← hpB, ← hbx,
    ← hvqo, ← hvq, ← hvqs, ← hrm, ← hrl, ← hrh, ← hrm2, ← hrl2, ← hrh2, ← hrp]
  exact hm'

/-- Collapse `region baseTop..align8 top0 ⋆ rsMem ⋆ tMem ⋆ qMem ⋆ rMem ⋆ region top..wlen`
back to `region (s.w + baseTop) (s.wlen.toNat - baseTop)`. -/
public theorem dyn_collapse_avail {s : ArCtxState} {baseTop top0 cap : Nat}
    {rsM rsPool tm0 tm1 pool0 pool1 qm ix ix2 bx vqOff vq rm rm2 rpool : List (BitVec 32)}
    {rsL rsH ts0 tl0 th0 ts1 tl1 th1 qs ql qh rl rh rl2 rh2 : List (BitVec 64)}
    {vqSkip : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hg : DynGeom s top0 cap) (hb : baseTop ≤ align8 top0)
    (hle : s.top.toNat ≤ s.wlen.toNat) (hfit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (l1 : rsM.length = cap) (l2 : rsL.length = cap) (l3 : rsH.length = cap)
    (l4 : rsPool.length = 12 * cap) (l5 : tm0.length = cap) (l6 : tm1.length = cap)
    (l7 : ts0.length = cap) (l8 : tl0.length = cap) (l9 : th0.length = cap)
    (l10 : ts1.length = cap) (l11 : tl1.length = cap) (l12 : th1.length = cap)
    (l13 : pool0.length = 12 * cap) (l14 : pool1.length = 12 * cap)
    (l15 : qm.length = cap) (l16 : qs.length = cap) (l17 : ql.length = cap)
    (l18 : qh.length = cap) (l19 : ix.length = cap) (l20 : ix2.length = cap)
    (l21 : bx.length = cap) (l22 : vqOff.length = cap + 1) (l23 : vq.length = 12 * cap)
    (l24 : vqSkip.length = cap) (l25 : rm.length = cap) (l26 : rl.length = cap)
    (l27 : rh.length = cap) (l28 : rm2.length = cap) (l29 : rl2.length = cap)
    (l30 : rh2.length = cap) (l31 : rpool.length = 12 * cap)
    (hm : (region (s.w + BitVec.ofNat 64 baseTop) (align8 top0 - baseTop) ⋆
      rsMem s rsM rsL rsH rsPool ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
      rMem s rm rl rh rm2 rl2 rh2 rpool ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m) :
    (region (s.w + BitVec.ofNat 64 baseTop) (s.wlen.toNat - baseTop) ⋆ R) m := by
  have hal : align8 top0 ≤ s.top.toNat := by
    rw [hg.top_eq]; simp only [dynEndTop, Nat.add_assoc]; exact Nat.le_add_right _ _
  have htop64_le : s.top.toNat ≤ 2 ^ 64 := by
    have : s.top.toNat ≤ s.w.toNat + s.wlen.toNat := Nat.le_trans hle (Nat.le_add_left _ _)
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt this hfit)
  have htop64 : s.w.toNat + s.top.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hfit
  have hhm : (rsMem s rsM rsL rsH rsPool ⋆
      tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
      qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
      rMem s rm rl rh rm2 rl2 rh2 rpool ⋆
      (region (s.w + BitVec.ofNat 64 baseTop) (align8 top0 - baseTop) ⋆
       region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  have hcol : (region (s.w + BitVec.ofNat 64 (align8 top0)) (s.top.toNat - align8 top0) ⋆
      (region (s.w + BitVec.ofNat 64 baseTop) (align8 top0 - baseTop) ⋆
       region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R)) m := by
    rcases hg.ix_pair_eq with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hm0 : (arrayPad i32 s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          arrayPad i32 s.rs_pool rsPool ⋆
          tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          arrayPad i32 s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
          arrayPad i32 s.ix ix ⋆ arrayPad i32 s.ix2 ix2 ⋆ arrayPad i32 s.bx bx ⋆
          arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆
          arrayPad i8 s.vq_skip vqSkip ⋆ rMem s rm rl rh rm2 rl2 rh2 rpool ⋆
          (region (s.w + BitVec.ofNat 64 baseTop) (align8 top0 - baseTop) ⋆
           region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R)) m := by
        simpa only [rsMem, qMem, sep_assoc] using hhm
      have hbx' : s.bx = s.ix2 + BitVec.ofNat 64 (align8 (4 * cap)) := by
        rw [hg.bx_eq, h2, h1, addr_add_ofNat, addr_add_ofNat, Nat.two_mul]
      exact dyn_collapse_ord hg.top_eq hal htop64_le hg.rs_m_eq hg.rs_l_eq hg.rs_h_eq
        hg.rs_pool_eq hg.tm0_eq hg.ts0_eq hg.tl0_eq hg.th0_eq hg.tm1_eq hg.ts1_eq hg.tl1_eq
        hg.th1_eq hg.pool0_eq hg.pool1_eq hg.qm_eq hg.qs_eq hg.ql_eq hg.qh_eq h1 h2 hbx'
        hg.vq_off_eq hg.vq_eq hg.vq_skip_eq hg.rm_eq hg.rl_eq hg.rh_eq hg.rm2_eq hg.rl2_eq
        hg.rh2_eq hg.rpool_eq l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l19 l20 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 hm0
    · have hm0 : (arrayPad i32 s.rs_m rsM ⋆ array64 s.rs_l rsL ⋆ array64 s.rs_h rsH ⋆
          arrayPad i32 s.rs_pool rsPool ⋆
          tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
          arrayPad i32 s.qm qm ⋆ array64 s.qs qs ⋆ array64 s.ql ql ⋆ array64 s.qh qh ⋆
          arrayPad i32 s.ix2 ix2 ⋆ arrayPad i32 s.ix ix ⋆ arrayPad i32 s.bx bx ⋆
          arrayPad i32 s.vq_off vqOff ⋆ arrayPad i32 s.vq vq ⋆
          arrayPad i8 s.vq_skip vqSkip ⋆ rMem s rm rl rh rm2 rl2 rh2 rpool ⋆
          (region (s.w + BitVec.ofNat 64 baseTop) (align8 top0 - baseTop) ⋆
           region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R)) m := by
        simp only [rsMem, qMem, sep_assoc] at hhm
        exact sep_cast hhm (by ac_rfl)
      have hbx' : s.bx = s.ix + BitVec.ofNat 64 (align8 (4 * cap)) := by
        rw [hg.bx_eq, h1, h2, addr_add_ofNat, addr_add_ofNat, Nat.two_mul]
      exact dyn_collapse_ord hg.top_eq hal htop64_le hg.rs_m_eq hg.rs_l_eq hg.rs_h_eq
        hg.rs_pool_eq hg.tm0_eq hg.ts0_eq hg.tl0_eq hg.th0_eq hg.tm1_eq hg.ts1_eq hg.tl1_eq
        hg.th1_eq hg.pool0_eq hg.pool1_eq hg.qm_eq hg.qs_eq hg.ql_eq hg.qh_eq h2 h1 hbx'
        hg.vq_off_eq hg.vq_eq hg.vq_skip_eq hg.rm_eq hg.rl_eq hg.rh_eq hg.rm2_eq hg.rl2_eq
        hg.rh2_eq hg.rpool_eq l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17
        l18 l20 l19 l21 l22 l23 l24 l25 l26 l27 l28 l29 l30 l31 hm0
  have hcol1 : ((region (s.w + BitVec.ofNat 64 baseTop) (align8 top0 - baseTop) ⋆
      region (s.w + BitVec.ofNat 64 (align8 top0)) (s.top.toNat - align8 top0)) ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m :=
    sep_cast hcol (by ac_rfl)
  rw [region_merge_offset s.w hb hal htop64] at hcol1
  have hcol2 : ((region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
      region (s.w + s.top) (s.wlen.toNat - s.top.toNat)) ⋆ R) m :=
    sep_cast hcol1 (by ac_rfl)
  rw [← addr_add_toNat s.w s.top,
    region_merge_offset s.w (Nat.le_trans hb hal) hle hfit] at hcol2
  exact hcol2

public theorem dyn_finish_alloc {cx : BitVec 64} {s0 : ArCtxState} {baseTop : Nat}
    {cap p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
      p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 tp31 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlens : ArCtxLengthsOk s0) (_hfit : s0.w.toNat + s0.wlen.toNat < 2 ^ 64)
    (hcap16 : 16 ≤ cap.toNat) (hcapMax : cap.toNat ≤ 300000000)
    (hpw_nat : (cap * 12).toNat = 12 * cap.toNat)
    (hcap32_nat : (cap.setWidth 32).toNat = cap.toNat)
    (hp_rs :
      let t0 := align8 s0.top.toNat; let a4 := align8 (4 * cap.toNat)
      let a8 := 8 * cap.toNat
      p1 = s0.w + BitVec.ofNat 64 t0 ∧ p2 = s0.w + BitVec.ofNat 64 (t0 + a4) ∧
      p3 = s0.w + BitVec.ofNat 64 (t0 + a4 + a8) ∧
      p4 = s0.w + BitVec.ofNat 64 (t0 + a4 + 2 * a8))
    (hp_t :
      let t0 := align8 s0.top.toNat; let a4 := align8 (4 * cap.toNat)
      let a8 := 8 * cap.toNat; let ap := 4 * (12 * cap.toNat)
      p5 = s0.w + BitVec.ofNat 64 (t0 + a4 + 2 * a8 + ap) ∧
      p6 = s0.w + BitVec.ofNat 64 (t0 + 2 * a4 + 2 * a8 + ap) ∧
      p7 = s0.w + BitVec.ofNat 64 (t0 + 2 * a4 + 3 * a8 + ap) ∧
      p8 = s0.w + BitVec.ofNat 64 (t0 + 2 * a4 + 4 * a8 + ap) ∧
      p9 = s0.w + BitVec.ofNat 64 (t0 + 2 * a4 + 5 * a8 + ap) ∧
      p10 = s0.w + BitVec.ofNat 64 (t0 + 3 * a4 + 5 * a8 + ap) ∧
      p11 = s0.w + BitVec.ofNat 64 (t0 + 3 * a4 + 6 * a8 + ap) ∧
      p12 = s0.w + BitVec.ofNat 64 (t0 + 3 * a4 + 7 * a8 + ap) ∧
      p13 = s0.w + BitVec.ofNat 64 (t0 + 3 * a4 + 8 * a8 + ap) ∧
      p14 = s0.w + BitVec.ofNat 64 (t0 + 3 * a4 + 8 * a8 + 2 * ap))
    (hp_q :
      let t0 := align8 s0.top.toNat; let a4 := align8 (4 * cap.toNat)
      let a8 := 8 * cap.toNat; let ap := 4 * (12 * cap.toNat)
      let avo := align8 (4 * cap.toNat + 4)
      p15 = s0.w + BitVec.ofNat 64 (t0 + 3 * a4 + 8 * a8 + 3 * ap) ∧
      p16 = s0.w + BitVec.ofNat 64 (t0 + 4 * a4 + 8 * a8 + 3 * ap) ∧
      p17 = s0.w + BitVec.ofNat 64 (t0 + 4 * a4 + 9 * a8 + 3 * ap) ∧
      p18 = s0.w + BitVec.ofNat 64 (t0 + 4 * a4 + 10 * a8 + 3 * ap) ∧
      p19 = s0.w + BitVec.ofNat 64 (t0 + 4 * a4 + 11 * a8 + 3 * ap) ∧
      p20 = s0.w + BitVec.ofNat 64 (t0 + 5 * a4 + 11 * a8 + 3 * ap) ∧
      p21 = s0.w + BitVec.ofNat 64 (t0 + 6 * a4 + 11 * a8 + 3 * ap) ∧
      p22 = s0.w + BitVec.ofNat 64 (t0 + 7 * a4 + 11 * a8 + 3 * ap) ∧
      p23 = s0.w + BitVec.ofNat 64 (t0 + 7 * a4 + 11 * a8 + 3 * ap + avo) ∧
      p24 = s0.w + BitVec.ofNat 64 (t0 + 7 * a4 + 11 * a8 + 4 * ap + avo))
    (hp_r :
      let t0 := align8 s0.top.toNat; let a4 := align8 (4 * cap.toNat)
      let a8 := 8 * cap.toNat; let ap := 4 * (12 * cap.toNat)
      let av := align8 (4 * cap.toNat + 4) + align8 cap.toNat
      p25 = s0.w + BitVec.ofNat 64 (t0 + 7 * a4 + 11 * a8 + 4 * ap + av) ∧
      p26 = s0.w + BitVec.ofNat 64 (t0 + 8 * a4 + 11 * a8 + 4 * ap + av) ∧
      p27 = s0.w + BitVec.ofNat 64 (t0 + 8 * a4 + 12 * a8 + 4 * ap + av) ∧
      p28 = s0.w + BitVec.ofNat 64 (t0 + 8 * a4 + 13 * a8 + 4 * ap + av) ∧
      p29 = s0.w + BitVec.ofNat 64 (t0 + 9 * a4 + 13 * a8 + 4 * ap + av) ∧
      p30 = s0.w + BitVec.ofNat 64 (t0 + 9 * a4 + 14 * a8 + 4 * ap + av) ∧
      p31 = s0.w + BitVec.ofNat 64 (t0 + 9 * a4 + 15 * a8 + 4 * ap + av))
    (ht31_fin : tp31.toNat = dynEndTop s0.top.toNat cap.toNat)
    (ht0_le : baseTop ≤ align8 s0.top.toNat) (ht31 : tp31.toNat ≤ s0.wlen.toNat)
    (hm : (arCtxMem cx { s0 with
        top := tp31, rs_cap := cap.setWidth 32, rs_pcap := cap * 12,
        rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
        tm := (s0.tm.set 0 p5).set 1 p9, ts := (s0.ts.set 0 p6).set 1 p10,
        tl := (s0.tl.set 0 p7).set 1 p11, th := (s0.th.set 0 p8).set 1 p12,
        pcap := cap * 12, pool := (s0.pool.set 0 p13).set 1 p14,
        qcap := cap.setWidth 32, qm := p15, qs := p16, ql := p17, qh := p18,
        ix := p19, ix2 := p20, bx := p21, vq_off := p22, vq := p23, vq_skip := p24,
        rcap := cap.setWidth 32, rpcap := cap * 12,
        rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30,
        rpool := p31 } ⋆
      region (s0.w + BitVec.ofNat 64 baseTop) (tp31.toNat - baseTop) ⋆
      region (s0.w + tp31) (s0.wlen.toNat - tp31.toNat) ⋆ R) m) :
    ∃ (s' : ArCtxState) (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
      (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64)) (rpool : List (BitVec 32)),
      let capn := s'.qcap.toNat; let pw := s'.pcap.toNat
      16 ≤ capn ∧ capn ≤ 300000000 ∧ pw = 12 * capn ∧
      s'.rs_cap = s'.qcap ∧ s'.tcap = s'.qcap ∧ s'.rcap = s'.qcap ∧
      s'.rs_pcap = s'.pcap ∧ s'.rpcap = s'.pcap ∧ s'.top.toNat ≤ s'.wlen.toNat ∧
      DynGeom s' s0.top.toNat capn ∧
      s' = { s0 with
        top := s'.top, rs_cap := s'.rs_cap, rs_pcap := s'.rs_pcap, tcap := s'.tcap,
        pcap := s'.pcap, qcap := s'.qcap, rcap := s'.rcap, rpcap := s'.rpcap,
        rs_m := s'.rs_m, rs_l := s'.rs_l, rs_h := s'.rs_h, rs_pool := s'.rs_pool,
        tm := s'.tm, ts := s'.ts, tl := s'.tl, th := s'.th, pool := s'.pool,
        qm := s'.qm, qs := s'.qs, ql := s'.ql, qh := s'.qh, ix := s'.ix, ix2 := s'.ix2,
        bx := s'.bx, vq_off := s'.vq_off, vq := s'.vq, vq_skip := s'.vq_skip,
        rm := s'.rm, rl := s'.rl, rh := s'.rh, rm2 := s'.rm2, rl2 := s'.rl2,
        rh2 := s'.rh2, rpool := s'.rpool } ∧
      rsM.length = capn ∧ rsL.length = capn ∧ rsH.length = capn ∧
      rsPool.length = pw ∧ tm0.length = capn ∧ tm1.length = capn ∧
      ts0.length = capn ∧ tl0.length = capn ∧ th0.length = capn ∧
      ts1.length = capn ∧ tl1.length = capn ∧ th1.length = capn ∧
      pool0.length = pw ∧ pool1.length = pw ∧ qm.length = capn ∧
      qs.length = capn ∧ ql.length = capn ∧ qh.length = capn ∧
      ix.length = capn ∧ ix2.length = capn ∧ bx.length = capn ∧
      vqOff.length = capn + 1 ∧ vq.length = pw ∧ vqSkip.length = capn ∧
      rm.length = capn ∧ rl.length = capn ∧ rh.length = capn ∧
      rm2.length = capn ∧ rl2.length = capn ∧ rh2.length = capn ∧
      rpool.length = pw ∧
      (arCtxMem cx s' ⋆
        region (s0.w + BitVec.ofNat 64 baseTop) (align8 s0.top.toNat - baseTop) ⋆
        rsMem s' rsM rsL rsH rsPool ⋆
        tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s' qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
        rMem s' rm rl rh rm2 rl2 rh2 rpool ⋆
        region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ R) m := by
  obtain ⟨s32, hs32_eq⟩ : ∃ x : ArCtxState, x = { s0 with
    top := tp31, rs_cap := cap.setWidth 32, rs_pcap := cap * 12,
    rs_m := p1, rs_l := p2, rs_h := p3, rs_pool := p4, tcap := cap.setWidth 32,
    tm := (s0.tm.set 0 p5).set 1 p9, ts := (s0.ts.set 0 p6).set 1 p10,
    tl := (s0.tl.set 0 p7).set 1 p11, th := (s0.th.set 0 p8).set 1 p12,
    pcap := cap * 12, pool := (s0.pool.set 0 p13).set 1 p14, qcap := cap.setWidth 32,
    qm := p15, qs := p16, ql := p17, qh := p18, ix := p19, ix2 := p20, bx := p21,
    vq_off := p22, vq := p23, vq_skip := p24, rcap := cap.setWidth 32, rpcap := cap * 12,
    rm := p25, rl := p26, rh := p27, rm2 := p28, rl2 := p29, rh2 := p30, rpool := p31 } :=
    ⟨_, rfl⟩
  have htm0_v := getD_set2_0 (a := p5) (b := p9) hlens.tm
  have htm1_v := getD_set2_1 (a := p5) (b := p9) hlens.tm
  have hts0_v := getD_set2_0 (a := p6) (b := p10) hlens.ts
  have hts1_v := getD_set2_1 (a := p6) (b := p10) hlens.ts
  have htl0_v := getD_set2_0 (a := p7) (b := p11) hlens.tl
  have htl1_v := getD_set2_1 (a := p7) (b := p11) hlens.tl
  have hth0_v := getD_set2_0 (a := p8) (b := p12) hlens.th
  have hth1_v := getD_set2_1 (a := p8) (b := p12) hlens.th
  have hp0_v := getD_set2_0 (a := p13) (b := p14) hlens.pool
  have hp1_v := getD_set2_1 (a := p13) (b := p14) hlens.pool
  rcases hp_rs with ⟨hp1, hp2, hp3, hp4⟩
  rcases hp_t with ⟨hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14⟩
  rcases hp_q with ⟨hp15, hp16, hp17, hp18, hp19, hp20, hp21, hp22, hp23, hp24⟩
  rcases hp_r with ⟨hp25, hp26, hp27, hp28, hp29, hp30, hp31⟩
  have hcap_v : s32.qcap.toNat = cap.toNat := by rw [hs32_eq]; exact hcap32_nat
  have hpw_v : s32.pcap.toNat = 12 * cap.toNat := by rw [hs32_eq]; exact hpw_nat
  have hp_off : ∀ {a b : BitVec 64} {n1 n2 d : Nat},
      a = s0.w + BitVec.ofNat 64 n1 → b = s0.w + BitVec.ofNat 64 n2 → n2 = n1 + d →
      b = a + BitVec.ofNat 64 d := by
    intro a b n1 n2 d ha hb hn; rw [hb, ha, addr_add_ofNat, hn]
  have hix1 : s32.ix = s32.qh + BitVec.ofNat 64 (8 * cap.toNat) := by
    rw [hs32_eq]; exact hp_off hp18 hp19 (by omega)
  have hix2 : s32.ix2 = s32.ix + BitVec.ofNat 64 (align8 (4 * cap.toNat)) := by
    rw [hs32_eq]; exact hp_off hp19 hp20 (by omega)
  have hgeom : DynGeom s32 s0.top.toNat s32.qcap.toNat := by
    rw [hcap_v, hs32_eq]
    refine
      { top_eq := ht31_fin, rs_m_eq := hp1,
        rs_l_eq := hp_off hp1 hp2 (by omega), rs_h_eq := hp_off hp2 hp3 (by omega),
        rs_pool_eq := hp_off hp3 hp4 (by omega),
        tm0_eq := htm0_v.trans (hp_off hp4 hp5 (by omega)),
        ts0_eq := hts0_v.trans (hp_off (htm0_v.trans hp5) hp6 (by omega)),
        tl0_eq := htl0_v.trans (hp_off (hts0_v.trans hp6) hp7 (by omega)),
        th0_eq := hth0_v.trans (hp_off (htl0_v.trans hp7) hp8 (by omega)),
        tm1_eq := htm1_v.trans (hp_off (hth0_v.trans hp8) hp9 (by omega)),
        ts1_eq := hts1_v.trans (hp_off (htm1_v.trans hp9) hp10 (by omega)),
        tl1_eq := htl1_v.trans (hp_off (hts1_v.trans hp10) hp11 (by omega)),
        th1_eq := hth1_v.trans (hp_off (htl1_v.trans hp11) hp12 (by omega)),
        pool0_eq := hp0_v.trans (hp_off (hth1_v.trans hp12) hp13 (by omega)),
        pool1_eq := hp1_v.trans (hp_off (hp0_v.trans hp13) hp14 (by omega)),
        qm_eq := hp_off (hp1_v.trans hp14) hp15 (by omega),
        qs_eq := hp_off hp15 hp16 (by omega), ql_eq := hp_off hp16 hp17 (by omega),
        qh_eq := hp_off hp17 hp18 (by omega),
        ix_pair_eq := Or.inl (by rw [← hs32_eq]; exact ⟨hix1, hix2⟩),
        bx_eq := hp_off hp18 hp21 (by omega),
        vq_off_eq := hp_off hp21 hp22 (by omega),
        vq_eq := hp_off hp22 hp23 (by rw [Nat.mul_add]),
        vq_skip_eq := hp_off hp23 hp24 (by omega),
        rm_eq := hp_off hp24 hp25 (by omega), rl_eq := hp_off hp25 hp26 (by omega),
        rh_eq := hp_off hp26 hp27 (by omega), rm2_eq := hp_off hp27 hp28 (by omega),
        rl2_eq := hp_off hp28 hp29 (by omega), rh2_eq := hp_off hp29 hp30 (by omega),
        rpool_eq := hp_off hp30 hp31 (by omega) }
  obtain ⟨rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1,
    pool0, pool1, qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip,
    rm, rl, rh, rm2, rl2, rh2, rpool, hrsM, hrsL, hrsH, hrsPool,
    htm0_l, htm1_l, hts0_l, htl0_l, hth0_l, hts1_l, htl1_l, hth1_l,
    hp0_l, hp1_l, hqm_l, hqs_l, hql_l, hqh_l, hix_l, hix2_l, hbx_l,
    hvqo_l, hvq_l, hvqs_l, hrm_l, hrl_l, hrh_l, hrm2_l, hrl2_l, hrh2_l, hrp_l, hm_pop⟩ :=
    dyn_pop_alloc (s0 := s0) (s := s32) ht0_le (by rw [hs32_eq]) (hcap_v ▸ hgeom) hix1 hix2
      (by rw [hs32_eq]; exact hm)
  exact ⟨s32, rsM, rsL, rsH, rsPool, tm0, tm1, ts0, tl0, th0, ts1, tl1, th1,
    pool0, pool1, qm, qs, ql, qh, ix, ix2, bx, vqOff, vq, vqSkip,
    rm, rl, rh, rm2, rl2, rh2, rpool,
    hcap_v.symm ▸ hcap16, hcap_v.symm ▸ hcapMax,
    by change s32.pcap.toNat = 12 * s32.qcap.toNat; rw [hpw_v, hcap_v],
    by rw [hs32_eq], by rw [hs32_eq], by rw [hs32_eq], by rw [hs32_eq], by rw [hs32_eq],
    by rw [hs32_eq]; exact ht31, hgeom, by rw [hs32_eq],
    hcap_v ▸ hrsM, hcap_v ▸ hrsL, hcap_v ▸ hrsH, hpw_v ▸ hrsPool,
    hcap_v ▸ htm0_l, hcap_v ▸ htm1_l, hcap_v ▸ hts0_l, hcap_v ▸ htl0_l,
    hcap_v ▸ hth0_l, hcap_v ▸ hts1_l, hcap_v ▸ htl1_l, hcap_v ▸ hth1_l,
    hpw_v ▸ hp0_l, hpw_v ▸ hp1_l, hcap_v ▸ hqm_l, hcap_v ▸ hqs_l,
    hcap_v ▸ hql_l, hcap_v ▸ hqh_l, hcap_v ▸ hix_l, hcap_v ▸ hix2_l,
    hcap_v ▸ hbx_l, hcap_v ▸ hvqo_l, hpw_v ▸ hvq_l, hcap_v ▸ hvqs_l,
    hcap_v ▸ hrm_l, hcap_v ▸ hrl_l, hcap_v ▸ hrh_l, hcap_v ▸ hrm2_l,
    hcap_v ▸ hrl2_l, hcap_v ▸ hrh2_l, hpw_v ▸ hrp_l, hm_pop⟩

end LeanQbe.T.Examples.Arisca.Proofs.Driver
