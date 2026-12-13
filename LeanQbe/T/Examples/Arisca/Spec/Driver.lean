/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Specification Module for `Driver` (`Arisca.Spec.Driver`)

Dense 4-variable polynomial evaluation (`denseMono`, `denseTerm64`, `denseEval64`, `gsyMOff`,
`denseEvalNOut`), truth-table memo invariant (`TtMemoOk`), dynamic arena geometry (`dynEndTop`,
`DynGeom`), all `14` `Driver` function contracts, and the canonical `specs` table
(`specs_nodup`, `specs_noExit`, `specs_xfree`, `has_*`).
Zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly

/-! ## 1. Shared Driver Pure Definitions & Dynamic Geometry -/

/-- Indicator that all variables present in 4-bit `mask` hold under `σ4`. -/
@[expose] def denseMono (σ4 : Nat → Bool) (mask : Nat) : Bool :=
  (List.range 4).all (fun j => !mask.testBit j || σ4 j)

/-- Single term `d[mask]` of a 16-entry dense 4-variable polynomial (mod `2^64`). -/
@[expose] def denseTerm64 (σ4 : Nat → Bool) (d : List (BitVec 64)) (mask : Nat) : BitVec 64 :=
  if denseMono σ4 mask then d.getD mask 0#64 else 0#64

/-- Evaluation of a 16-entry dense 4-variable polynomial mod `2^64`. -/
@[expose] def denseEval64 (σ4 : Nat → Bool) (d : List (BitVec 64)) : BitVec 64 :=
  (List.range 16).foldl (fun acc mask => acc + denseTerm64 σ4 d mask) 0#64

/-- Fixed monomial-offset table `[0, 5, 10, ..., 75]` for `ar_dcanon` output in `gsy`. -/
@[expose] def gsyMOff : List (BitVec 32) :=
  (List.range 16).map (fun i => BitVec.ofNat 32 (5 * i))

/-- Evaluation of a 16-entry dense 4-variable polynomial over `vs[0..3]` mod `2^nOut`. -/
@[expose] def denseEvalNOut (nOut : Nat) (σ : Nat → Bool) (vs : List (BitVec 32))
    (d : List (BitVec 64)) : BitVec nOut :=
  (List.range 16).foldl (fun acc mask =>
    acc + if denseMono (fun j => σ (vs.getD j 0#32).toNat) mask then
      BitVec.ofInt nOut (d.getD mask 0#64).toInt else 0#nOut) 0#nOut

/-- Soundness invariant on `ar_ttsim` memo `(mn, mv)` over `0 .. nm - 1`. -/
@[expose] def TtMemoOk (g : Aig) (nleaf : Nat) (lnode : List (BitVec 32)) (lmask : List (BitVec 64))
    (all : BitVec 64) (nm : Nat) (mn : List (BitVec 32)) (mv : List (BitVec 64)) : Prop :=
  ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
    (∀ j < nleaf, (lmask.getD j 0#64).toNat.testBit t = g.nodeVal ρ (lnode.getD j 0#32).toNat) →
    ∀ k < nm, (mv.getD k 0#64).toNat.testBit t = g.nodeVal ρ (mn.getD k 0#32).toNat

/-- Byte offset after all `31` dynamic allocations starting from `align8 top0`. -/
@[expose] def dynEndTop (top0 cap : Nat) : Nat :=
  let t0 := align8 top0
  let pw := 12 * cap
  let a4 := align8 (4 * cap)
  let a8 := 8 * cap
  let ap := 4 * pw
  let avo := align8 (4 * cap + 4)
  let avs := align8 cap
  t0 + 9 * a4 + 15 * a8 + 5 * ap + avo + avs

/-- Exact contiguous pointer geometry for the `31` dynamic slabs allocated by `ar_setup_dynamic`. -/
structure DynGeom (s : ArCtxState) (top0 cap : Nat) : Prop where
  top_eq : s.top.toNat = dynEndTop top0 cap
  rs_m_eq : s.rs_m = s.w + BitVec.ofNat 64 (align8 top0)
  rs_l_eq : s.rs_l = s.rs_m + BitVec.ofNat 64 (align8 (4 * cap))
  rs_h_eq : s.rs_h = s.rs_l + BitVec.ofNat 64 (8 * cap)
  rs_pool_eq : s.rs_pool = s.rs_h + BitVec.ofNat 64 (8 * cap)
  tm0_eq : s.tm.getD 0 0#64 = s.rs_pool + BitVec.ofNat 64 (4 * (12 * cap))
  ts0_eq : s.ts.getD 0 0#64 = s.tm.getD 0 0#64 + BitVec.ofNat 64 (align8 (4 * cap))
  tl0_eq : s.tl.getD 0 0#64 = s.ts.getD 0 0#64 + BitVec.ofNat 64 (8 * cap)
  th0_eq : s.th.getD 0 0#64 = s.tl.getD 0 0#64 + BitVec.ofNat 64 (8 * cap)
  tm1_eq : s.tm.getD 1 0#64 = s.th.getD 0 0#64 + BitVec.ofNat 64 (8 * cap)
  ts1_eq : s.ts.getD 1 0#64 = s.tm.getD 1 0#64 + BitVec.ofNat 64 (align8 (4 * cap))
  tl1_eq : s.tl.getD 1 0#64 = s.ts.getD 1 0#64 + BitVec.ofNat 64 (8 * cap)
  th1_eq : s.th.getD 1 0#64 = s.tl.getD 1 0#64 + BitVec.ofNat 64 (8 * cap)
  pool0_eq : s.pool.getD 0 0#64 = s.th.getD 1 0#64 + BitVec.ofNat 64 (8 * cap)
  pool1_eq : s.pool.getD 1 0#64 = s.pool.getD 0 0#64 + BitVec.ofNat 64 (4 * (12 * cap))
  qm_eq : s.qm = s.pool.getD 1 0#64 + BitVec.ofNat 64 (4 * (12 * cap))
  qs_eq : s.qs = s.qm + BitVec.ofNat 64 (align8 (4 * cap))
  ql_eq : s.ql = s.qs + BitVec.ofNat 64 (8 * cap)
  qh_eq : s.qh = s.ql + BitVec.ofNat 64 (8 * cap)
  ix_pair_eq :
    (s.ix = s.qh + BitVec.ofNat 64 (8 * cap) ∧
      s.ix2 = s.ix + BitVec.ofNat 64 (align8 (4 * cap))) ∨
    (s.ix2 = s.qh + BitVec.ofNat 64 (8 * cap) ∧
      s.ix = s.ix2 + BitVec.ofNat 64 (align8 (4 * cap)))
  bx_eq : s.bx = s.qh + BitVec.ofNat 64 (8 * cap + 2 * align8 (4 * cap))
  vq_off_eq : s.vq_off = s.bx + BitVec.ofNat 64 (align8 (4 * cap))
  vq_eq : s.vq = s.vq_off + BitVec.ofNat 64 (align8 (4 * (cap + 1)))
  vq_skip_eq : s.vq_skip = s.vq + BitVec.ofNat 64 (4 * (12 * cap))
  rm_eq : s.rm = s.vq_skip + BitVec.ofNat 64 (align8 cap)
  rl_eq : s.rl = s.rm + BitVec.ofNat 64 (align8 (4 * cap))
  rh_eq : s.rh = s.rl + BitVec.ofNat 64 (8 * cap)
  rm2_eq : s.rm2 = s.rh + BitVec.ofNat 64 (8 * cap)
  rl2_eq : s.rl2 = s.rm2 + BitVec.ofNat 64 (align8 (4 * cap))
  rh2_eq : s.rh2 = s.rl2 + BitVec.ofNat 64 (8 * cap)
  rpool_eq : s.rpool = s.rh2 + BitVec.ofNat 64 (8 * cap)

/-! ## 2. Function Specifications -/

/-- WP specification for `ar_ttsim(cx, lit, nleaf, all)`. -/
@[expose] def arTtsimSpec : Spec [i64, i32, i32, i64] [.bool, i64] :=
  fun ⟨cx, lit, nleaf, all, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (stkN stkP memoN : List (BitVec 32)) (memoV dense : List (BitVec 64))
      (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64)) (R : Mem 64 → Prop),
      s.I.toNat = g.I ∧ s.M.toNat = g.M ∧ AigRep g aig olit ∧
      nleaf.toNat ≤ 6 ∧ 160 ≤ stkN.length ∧ 160 ≤ stkP.length ∧
      64 ≤ memoN.length ∧ 64 ≤ memoV.length ∧ (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
       gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ R) m ∧
      (∀ (ok : Bool) (v : BitVec 64)
         (stkN' stkP' memoN' : List (BitVec 32)) (memoV' : List (BitVec 64)) (m' : Mem 64),
         stkN'.length = stkN.length → stkP'.length = stkP.length →
         memoN'.length = memoN.length → memoV'.length = memoV.length →
         (ok = true → ∀ (t : Nat) (ρ : Nat → Bool), t < 64 → all.toNat.testBit t = true →
           (∀ j < nleaf.toNat, (s.g_lmask.getD j 0#64).toNat.testBit t =
               g.nodeVal ρ (s.g_lnode.getD j 0#32).toNat) →
           v.toNat.testBit t = g.litVal ρ lit.toNat) →
         (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
          gateScratchMem s stkN' stkP' memoN' memoV' dense gsy gcl gch ⋆ R) m' →
         Q (ok, v, ⟨⟩) m')

/-- WP specification for `ar_dzero(d)`. -/
@[expose] def arDzeroSpec : Spec [i64] [] :=
  fun ⟨dPtr, ⟨⟩⟩ m Q _ =>
    ∃ (d : List (BitVec 64)) (R : Mem 64 → Prop), 16 ≤ d.length ∧
      (array64 dPtr d ⋆ R) m ∧ (∀ (d' : List (BitVec 64)) (m' : Mem 64),
        d'.length = d.length → d'.drop 16 = d.drop 16 → (∀ i < 16, d'.getD i 0#64 = 0#64) →
        (∀ σ4 : Nat → Bool, denseEval64 σ4 d' = 0#64) → (array64 dPtr d' ⋆ R) m' → Q () m')

/-- WP specification for `ar_dlit(d, j, neg)`. -/
@[expose] def arDlitSpec : Spec [i64, i32, i32] [] :=
  fun ⟨dPtr, j, neg, ⟨⟩⟩ m Q _ =>
    ∃ (d : List (BitVec 64)) (R : Mem 64 → Prop), 16 ≤ d.length ∧ j.toNat < 4 ∧
      (array64 dPtr d ⋆ R) m ∧ (∀ (d' : List (BitVec 64)) (m' : Mem 64),
        d'.length = d.length → d'.drop 16 = d.drop 16 → (∀ σ4 : Nat → Bool, denseEval64 σ4 d' =
          if neg ≠ 0#32 then 1#64 - (if σ4 j.toNat then 1#64 else 0#64)
          else (if σ4 j.toNat then 1#64 else 0#64)) →
        (array64 dPtr d' ⋆ R) m' → Q () m')

/-- WP specification for `ar_dmul(a, b, c)`. -/
@[expose] def arDmulSpec : Spec [i64, i64, i64] [] :=
  fun ⟨pa, pb, pc, ⟨⟩⟩ m Q _ =>
    ∃ (a b c : List (BitVec 64)) (R : Mem 64 → Prop),
      16 ≤ a.length ∧ 16 ≤ b.length ∧ 16 ≤ c.length ∧
      (array64 pa a ⋆ array64 pb b ⋆ array64 pc c ⋆ R) m ∧ (∀ (c' : List (BitVec 64)) (m' : Mem 64),
        c'.length = c.length → c'.drop 16 = c.drop 16 →
        (∀ σ4 : Nat → Bool, denseEval64 σ4 c' = denseEval64 σ4 a * denseEval64 σ4 b) →
        (array64 pa a ⋆ array64 pb b ⋆ array64 pc c' ⋆ R) m' → Q () m')

/-- WP specification for `ar_daxpy(y, k, x)`. -/
@[expose] def arDaxpySpec : Spec [i64, i64, i64] [] :=
  fun ⟨py, k, px, ⟨⟩⟩ m Q _ =>
    ∃ (y x : List (BitVec 64)) (R : Mem 64 → Prop), 16 ≤ y.length ∧ 16 ≤ x.length ∧
      (array64 py y ⋆ array64 px x ⋆ R) m ∧ (∀ (y' : List (BitVec 64)) (m' : Mem 64),
        y'.length = y.length → y'.drop 16 = y.drop 16 →
        (∀ i < 16, y'.getD i 0#64 = y.getD i 0#64 + k * x.getD i 0#64) →
        (∀ σ4 : Nat → Bool, denseEval64 σ4 y' = denseEval64 σ4 y + k * denseEval64 σ4 x) →
        (array64 py y' ⋆ array64 px x ⋆ R) m' → Q () m')

/-- WP specification for `ar_dcanon(cx, D)`. -/
@[expose] def arDcanonSpec : Spec [i64, i64] [i32] :=
  fun ⟨cx, dPtr, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (d gcl gch : List (BitVec 64)) (gsy : List (BitVec 32))
      (R : Mem 64 → Prop), MasksOk s.modW s.mlo s.mhi ∧
      16 ≤ d.length ∧ 85 ≤ gsy.length ∧ 16 ≤ gcl.length ∧ 16 ≤ gch.length ∧
      (arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy ⋆
       array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ R) m ∧
      (∀ (k : BitVec 32) (gsy' : List (BitVec 32)) (gcl' gch' : List (BitVec 64))
         (m' : Mem 64), k.toNat ≤ 16 →
         gsy'.length = gsy.length → gcl'.length = gcl.length → gch'.length = gch.length →
         (∀ i < k.toNat, MonoSliceOk gsy' (5 * i) 80 ∧ (gsy'.getD (5 * i) 0#32).toNat ≤ 4 ∧
           ∀ sym ∈ symListAt gsy' (5 * i), ∃ j < 4, sym = (s.g_vs.getD j 0#32).toNat) →
         (∀ i < k.toNat, MonoSorted gsy' (5 * i)) →
         (∀ σ : Nat → Bool, polyEval s.modW σ gsy' gsyMOff gcl' gch' k.toNat =
             denseEvalNOut s.modW σ s.g_vs d) →
         (arCtxMem cx s ⋆ array64 dPtr d ⋆ arrayPad i32 s.gsy gsy' ⋆
          array64 s.gcl gcl' ⋆ array64 s.gch gch' ⋆ R) m' →
         Q (k, ⟨⟩) m')

/-- WP specification for `ar_install_rule(cx, o, n)`. -/
@[expose] def arInstallRuleSpec : Spec [i64, i32, i32] [.bool] :=
  fun ⟨cx, o, n, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (ruleOff ruleN partnerArr rsM : List (BitVec 32))
      (rsL rsH : List (BitVec 64)) (rsPool gsy : List (BitVec 32))
      (gcl gch : List (BitVec 64)) (R : Mem 64 → Prop),
      o.toNat < s.n_nets.toNat ∧ n.toNat ≤ 16 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧
      s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.n_nets.toNat ≤ ruleOff.length ∧ s.n_nets.toNat ≤ ruleN.length ∧
      s.n_nets.toNat ≤ partnerArr.length ∧
      s.rs_n.toNat ≤ s.rs_cap.toNat ∧ s.rs_ptop.toNat ≤ s.rs_pcap.toNat ∧
      s.rs_cap.toNat ≤ rsM.length ∧ s.rs_cap.toNat ≤ rsL.length ∧ s.rs_cap.toNat ≤ rsH.length ∧
      s.rs_pcap.toNat ≤ rsPool.length ∧
      80 ≤ gsy.length ∧ 16 ≤ gcl.length ∧ 16 ≤ gch.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      (∀ i < n.toNat,
        MonoSliceOk gsy (5 * i) 80 ∧ (gsy.getD (5 * i) 0#32).toNat + 1 < 2 ^ 32) ∧
      (∀ i < n.toNat, MonoSorted gsy (5 * i)) ∧
      (∀ i < s.rs_n.toNat,
        MonoSliceOk rsPool (rsM.getD i 0#32).toNat s.rs_ptop.toNat ∧
        (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∃ σ0 : Nat → Bool, PartnerRep σ0 s.n_nets.toNat partnerArr) ∧
      (arCtxMem cx s ⋆ array (t := i32) s.rule_off ruleOff ⋆ array (t := i32) s.rule_n ruleN ⋆
        array (t := i32) s.partner partnerArr ⋆ array (t := i32) s.gsy gsy ⋆
        array64 s.gcl gcl ⋆ array64 s.gch gch ⋆ rsMem s rsM rsL rsH rsPool ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState) (ruleOff' ruleN' rsM' : List (BitVec 32))
          (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32)) (m' : Mem 64),
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        s' = { s with rs_n := s'.rs_n, rs_ptop := s'.rs_ptop } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        (ok = true →
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (∀ bd : Nat, SymsBound rsPool rsM s.rs_n.toNat bd →
            (∀ i < n.toNat, ∀ x ∈ symListAt gsy (5 * i), x / 2 < bd) →
            SymsBound rsPool' rsM' s'.rs_n.toNat bd) ∧
          (∀ i < s'.rs_n.toNat,
            MonoSliceOk rsPool' (rsM'.getD i 0#32).toNat s'.rs_ptop.toNat ∧
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          (∀ σ : Nat → Bool,
            PartnerRep σ s.n_nets.toNat partnerArr →
            RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool →
            polyEval s.modW σ gsy gsyMOff gcl gch n.toNat =
              bv s.modW (σ (2 * o.toNat)) →
            RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
        (arCtxMem cx s' ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
          array (t := i32) s'.rule_n ruleN' ⋆ array (t := i32) s'.partner partnerArr ⋆
          array (t := i32) s'.gsy gsy ⋆ array64 s'.gcl gcl ⋆ array64 s'.gch gch ⋆
          rsMem s' rsM' rsL' rsH' rsPool' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_mask6(j)`. -/
@[expose] def arMask6Spec : Spec [i32] [i64] :=
  fun ⟨j, ⟨⟩⟩ m Q _ =>
    j.toNat < 6 ∧ Q (BitVec.ofNat 64 (xmask j.toNat), ⟨⟩) m

/-- WP specification for `ar_do_gate(cx)` (universal over AIG assignments `ρ`). -/
@[expose] def arDoGateSpec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (artBytes : List UInt8)
      (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
      (flippedArr : List (BitVec 8))
      (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
      (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32))
      (gcl gch : List (BitVec 64)) (rsM : List (BitVec 32))
      (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
      (R : Mem 64 → Prop),
      s.I.toNat = g.I ∧ s.M.toNat = g.M ∧ g.M ≤ 0x3FFFFFF0 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧
      s.rs_cap.toNat < 2 ^ 30 ∧ s.rs_pcap.toNat < 2 ^ 32 ∧
      s.art.toNat + artBytes.length < 2 ^ 64 ∧ 4 * s.nw.toNat ≤ artBytes.length ∧
      160 ≤ stkN.length ∧ 160 ≤ stkP.length ∧ 64 ≤ memoN.length ∧ 64 ≤ memoV.length ∧
      128 ≤ dense.length ∧ 85 ≤ gsy.length ∧ 16 ≤ gcl.length ∧ 16 ≤ gch.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      AigRep g aig olit ∧
      BindRep s g bindArr inNetArr outRefArr ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∀ ρ : Nat → Bool,
        PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
        RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool) ∧
      (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
        netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
        gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
        rsMem s rsM rsL rsH rsPool ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState)
          (ruleOff' ruleN' partnerArr' stkN' stkP' memoN' : List (BitVec 32))
          (memoV' dense' : List (BitVec 64)) (gsy' : List (BitVec 32))
          (gcl' gch' : List (BitVec 64)) (rsM' : List (BitVec 32))
          (rsL' rsH' : List (BitVec 64)) (rsPool' : List (BitVec 32))
          (m' : Mem 64),
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        (s.pos.toNat ≤ s.nw.toNat → s'.pos.toNat ≤ s.nw.toNat) →
        s' = { s with
          pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
          g_lmask := s'.g_lmask, g_tin := s'.g_tin, g_tto := s'.g_tto,
          g_outs := s'.g_outs, g_innet := s'.g_innet, g_inneg := s'.g_inneg,
          g_lnode := s'.g_lnode, g_vs := s'.g_vs } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        partnerArr'.length = partnerArr.length →
        stkN'.length = stkN.length → stkP'.length = stkP.length →
        memoN'.length = memoN.length → memoV'.length = memoV.length →
        dense'.length = dense.length → gsy'.length = gsy.length →
        gcl'.length = gcl.length → gch'.length = gch.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        (ok = true →
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
            SymsBound rsPool' rsM' s'.rs_n.toNat s.n_nets.toNat) ∧
          (∀ i < s'.rs_n.toNat,
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          (∀ ρ : Nat → Bool,
            PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr' ∧
            RulesRep s'.modW (cSig g ρ bindArr) s'
              ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
        (arCtxMem cx s' ⋆ bytes s'.art artBytes ⋆ aigArraysMem s' aig olit ⋆
          netTablesMem s' bindArr ruleOff' ruleN' partnerArr' flippedArr inNetArr outRefArr ⋆
          gateScratchMem s' stkN' stkP' memoN' memoV' dense' gsy' gcl' gch' ⋆
          rsMem s' rsM' rsL' rsH' rsPool' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_do_cone(cx)` (universal over `Valid : (Nat → Bool) → Prop`). -/
@[expose] def arDoConeSpec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (artBytes : List UInt8)
      (ruleOff ruleN partnerArr rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64))
      (rsPool tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
      (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
      (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
      (Valid : (Nat → Bool) → Prop) (R : Mem 64 → Prop),
      s.pc.toNat < 2 ∧ s.tc.toNat < 2 ∧
      s.tcap.toNat < 2 ^ 30 ∧ 16 ≤ s.qcap.toNat ∧ s.qcap.toNat + 16 < 2 ^ 32 ∧
      s.pcap.toNat < 2 ^ 32 ∧ s.rs_cap.toNat < 2 ^ 30 ∧
      s.rs_pcap.toNat < 2 ^ 32 ∧ s.rs_pcap.toNat ≤ 4000000000 ∧
      s.n_nets.toNat ≤ 0x3FFFFFFF ∧ 2 * s.n_nets.toNat < 2 ^ 32 ∧
      s.art.toNat + artBytes.length < 2 ^ 64 ∧ 4 * s.nw.toNat ≤ artBytes.length ∧
      s.tcap.toNat ≤ tm0.length ∧ s.tcap.toNat ≤ tm1.length ∧
      s.tcap.toNat ≤ ts0.length ∧ s.tcap.toNat ≤ tl0.length ∧ s.tcap.toNat ≤ th0.length ∧
      s.tcap.toNat ≤ ts1.length ∧ s.tcap.toNat ≤ tl1.length ∧ s.tcap.toNat ≤ th1.length ∧
      s.pcap.toNat ≤ pool0.length ∧ s.pcap.toNat ≤ pool1.length ∧
      s.qcap.toNat ≤ qm.length ∧ s.qcap.toNat ≤ qs.length ∧
      s.qcap.toNat ≤ ql.length ∧ s.qcap.toNat ≤ qh.length ∧
      s.qcap.toNat ≤ ix.length ∧ s.qcap.toNat ≤ ix2.length ∧ ix.length = ix2.length ∧
      s.tcap.toNat ≤ bx.length ∧ s.qcap.toNat ≤ bx.length ∧ s.qcap.toNat + 1 ≤ vqOff.length ∧
      s.pcap.toNat ≤ vq.length ∧ s.qcap.toNat ≤ vqSkip.length ∧
      MasksOk s.modW s.mlo s.mhi ∧
      monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat ∧
      (∀ i < s.rs_n.toNat, (rsPool.getD (rsM.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool rsM s.rs_n.toNat ∧
      (∃ σ0 : Nat → Bool, Valid σ0) ∧
      (∀ σ : Nat → Bool, Valid σ →
        PartnerRep σ s.n_nets.toNat partnerArr ∧
        RulesRep s.modW σ s ruleOff ruleN rsM rsL rsH rsPool) ∧
      (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ array (t := i32) s.rule_off ruleOff ⋆
        array (t := i32) s.rule_n ruleN ⋆ array (t := i32) s.partner partnerArr ⋆
        rsMem s rsM rsL rsH rsPool ⋆
        tMem s tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
        qMem s qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆ R) m ∧
      (∀ (ok : Bool) (s' : ArCtxState)
          (ruleOff' ruleN' rsM' : List (BitVec 32)) (rsL' rsH' : List (BitVec 64))
          (rsPool' tm0' tm1' : List (BitVec 32))
          (ts0' tl0' th0' ts1' tl1' th1' : List (BitVec 64))
          (pool0' pool1' qm' : List (BitVec 32)) (qs' ql' qh' : List (BitVec 64))
          (ix' ix2' bx' vqOff' vq' : List (BitVec 32)) (vqSkip' : List (BitVec 8))
          (m' : Mem 64),
        s'.pc.toNat < 2 → s'.tc.toNat < 2 →
        s'.rs_n.toNat ≤ s.rs_cap.toNat → s'.rs_ptop.toNat ≤ s.rs_pcap.toNat →
        (s.pos.toNat ≤ s.nw.toNat → s'.pos.toNat ≤ s.nw.toNat) →
        s' = { s with
          pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
          tc := s'.tc, tn := s'.tn, pc := s'.pc, ptop := s'.ptop, qn := s'.qn,
          ix := s'.ix, ix2 := s'.ix2, cur_rm := s'.cur_rm, cur_rl := s'.cur_rl,
          cur_rh := s'.cur_rh, cur_rp := s'.cur_rp, cur_nr := s'.cur_nr } →
        ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
        rsM'.length = rsM.length → rsL'.length = rsL.length →
        rsH'.length = rsH.length → rsPool'.length = rsPool.length →
        tm0'.length = tm0.length → tm1'.length = tm1.length →
        ts0'.length = ts0.length → tl0'.length = tl0.length → th0'.length = th0.length →
        ts1'.length = ts1.length → tl1'.length = tl1.length → th1'.length = th1.length →
        pool0'.length = pool0.length → pool1'.length = pool1.length →
        qm'.length = qm.length → qs'.length = qs.length →
        ql'.length = ql.length → qh'.length = qh.length →
        ix'.length = ix.length → ix2'.length = ix2.length →
        ((s'.ix = s.ix ∧ s'.ix2 = s.ix2) ∨ (s'.ix = s.ix2 ∧ s'.ix2 = s.ix)) →
        bx'.length = bx.length → vqOff'.length = vqOff.length →
        vq'.length = vq.length → vqSkip'.length = vqSkip.length →
        (ok = true →
          monoTotalWords rsPool' rsM' s'.rs_n.toNat ≤ s'.rs_ptop.toNat ∧
          (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
            SymsBound rsPool' rsM' s'.rs_n.toNat s.n_nets.toNat) ∧
          (∀ i < s'.rs_n.toNat,
            (rsPool'.getD (rsM'.getD i 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
          RulesSorted rsPool' rsM' s'.rs_n.toNat ∧
          (∀ σ : Nat → Bool, Valid σ →
            RulesRep s'.modW σ s' ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
        (arCtxMem cx s' ⋆ bytes s'.art artBytes ⋆ array (t := i32) s'.rule_off ruleOff' ⋆
          array (t := i32) s'.rule_n ruleN' ⋆ array (t := i32) s'.partner partnerArr ⋆
          rsMem s' rsM' rsL' rsH' rsPool' ⋆
          tMem s' tm0' tm1' ts0' tl0' th0' ts1' tl1' th1' pool0' pool1' ⋆
          qMem s' qm' qs' ql' qh' ix' ix2' bx' vqOff' vq' vqSkip' ⋆ R) m' →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_setup_dynamic(cx)`. -/
@[expose] def arSetupDynamicSpec : Spec [i64] [.bool] :=
  fun ⟨cx, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (baseTop : Nat) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      baseTop ≤ s.top.toNat ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧
      s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      (arCtxMem cx s ⋆
        region (s.w + BitVec.ofNat 64 baseTop) (s.top.toNat - baseTop) ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        ((ok = false ∧ ∃ s' : ArCtxState,
            s'.w = s.w ∧ s'.wlen = s.wlen ∧
            (arCtxMem cx s' ⋆
              region (s.w + BitVec.ofNat 64 baseTop) (s.wlen.toNat - baseTop) ⋆ R) m') ∨
         (ok = true ∧ ∃ (s' : ArCtxState)
            (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
            (tm0 tm1 : List (BitVec 32)) (ts0 tl0 th0 ts1 tl1 th1 : List (BitVec 64))
            (pool0 pool1 qm : List (BitVec 32)) (qs ql qh : List (BitVec 64))
            (ix ix2 bx vqOff vq : List (BitVec 32)) (vqSkip : List (BitVec 8))
            (rm : List (BitVec 32)) (rl rh : List (BitVec 64))
            (rm2 : List (BitVec 32)) (rl2 rh2 : List (BitVec 64))
            (rpool : List (BitVec 32)),
            let cap := s'.qcap.toNat
            let pw := s'.pcap.toNat
            16 ≤ cap ∧ cap ≤ 300000000 ∧ pw = 12 * cap ∧
            s'.rs_cap = s'.qcap ∧ s'.tcap = s'.qcap ∧ s'.rcap = s'.qcap ∧
            s'.rs_pcap = s'.pcap ∧ s'.rpcap = s'.pcap ∧
            s'.top.toNat ≤ s'.wlen.toNat ∧
            DynGeom s' s.top.toNat cap ∧
            s' = { s with
              top := s'.top, rs_cap := s'.rs_cap, rs_pcap := s'.rs_pcap,
              tcap := s'.tcap, pcap := s'.pcap, qcap := s'.qcap,
              rcap := s'.rcap, rpcap := s'.rpcap,
              rs_m := s'.rs_m, rs_l := s'.rs_l, rs_h := s'.rs_h, rs_pool := s'.rs_pool,
              tm := s'.tm, ts := s'.ts, tl := s'.tl, th := s'.th, pool := s'.pool,
              qm := s'.qm, qs := s'.qs, ql := s'.ql, qh := s'.qh,
              ix := s'.ix, ix2 := s'.ix2, bx := s'.bx,
              vq_off := s'.vq_off, vq := s'.vq, vq_skip := s'.vq_skip,
              rm := s'.rm, rl := s'.rl, rh := s'.rh,
              rm2 := s'.rm2, rl2 := s'.rl2, rh2 := s'.rh2, rpool := s'.rpool } ∧
            rsM.length = cap ∧ rsL.length = cap ∧ rsH.length = cap ∧ rsPool.length = pw ∧
            tm0.length = cap ∧ tm1.length = cap ∧
            ts0.length = cap ∧ tl0.length = cap ∧ th0.length = cap ∧
            ts1.length = cap ∧ tl1.length = cap ∧ th1.length = cap ∧
            pool0.length = pw ∧ pool1.length = pw ∧
            qm.length = cap ∧ qs.length = cap ∧ ql.length = cap ∧ qh.length = cap ∧
            ix.length = cap ∧ ix2.length = cap ∧ bx.length = cap ∧
            vqOff.length = cap + 1 ∧ vq.length = pw ∧ vqSkip.length = cap ∧
            rm.length = cap ∧ rl.length = cap ∧ rh.length = cap ∧
            rm2.length = cap ∧ rl2.length = cap ∧ rh2.length = cap ∧ rpool.length = pw ∧
            (arCtxMem cx s' ⋆
              region (s.w + BitVec.ofNat 64 baseTop) (align8 s.top.toNat - baseTop) ⋆
              rsMem s' rsM rsL rsH rsPool ⋆
              tMem s' tm0 tm1 ts0 tl0 th0 ts1 tl1 th1 pool0 pool1 ⋆
              qMem s' qm qs ql qh ix ix2 bx vqOff vq vqSkip ⋆
              rMem s' rm rl rh rm2 rl2 rh2 rpool ⋆
              region (s'.w + s'.top) (s'.wlen.toNat - s'.top.toNat) ⋆ R) m')) →
        Q (ok, ⟨⟩) m')

/-- WP specification for `arisca_check_aig(cx, art, art_len)` on already-parsed AIG arrays. -/
@[expose] def ariscaCheckAigSpec : Spec [i64, i64, i64] [.bool] :=
  fun ⟨cx, art, artLen, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (g : Aig) (aig : List (BitVec 64)) (olit : List (BitVec 32))
      (artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length ∧
      s.top.toNat ≤ s.wlen.toNat ∧
      s.aig = s.w + 776#64 ∧
      s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)) ∧
      AigArraysRep g aig olit ∧
      s.M.toNat = g.M ∧ s.I.toNat = g.I ∧
      s.A.toNat = g.ands.length ∧ s.O.toNat = g.outs.length ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧
      s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      artLen.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      (arCtxMem cx s ⋆
        array64 s.aig aig ⋆
        array (t := i32) s.olit olit ⋆
        region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
        bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

/-- WP specification for `ar_check_main(cx, aig, aig_len, art, art_len)`. -/
@[expose] def arCheckMainSpec : Spec [i64, i64, i64, i64, i64] [.bool] :=
  fun ⟨cx, aig, aigLen, art, artLen, ⟨⟩⟩ m Q _ =>
    ∃ (s : ArCtxState) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      0 < s.w.toNat ∧ s.top = 776#64 ∧ 776 ≤ s.wlen.toNat ∧
      s.w.toNat + s.wlen.toNat < 2 ^ 64 ∧
      aigLen.toNat = aigBytes.length ∧
      artLen.toNat = artBytes.length ∧
      art.toNat + artBytes.length < 2 ^ 64 ∧
      s.rs_n = 0#32 ∧ s.rs_ptop = 0#64 ∧ s.rs_cap = 0#32 ∧ s.rs_pcap = 0#64 ∧
      s.ptop = 0#64 ∧ s.tn = 0#32 ∧ s.qn = 0#32 ∧
      s.pc = 0#32 ∧ s.tc = 0#32 ∧ s.cur_nr = 0#32 ∧
      (arCtxMem cx s ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
        bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m ∧
      (∀ (ok : Bool) (m' : Mem 64),
        (ok = true → ∃ g : Aig,
          parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (∃ s' : ArCtxState,
          (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
            bytes aig aigBytes ⋆ bytes art artBytes ⋆ R) m') →
        Q (ok, ⟨⟩) m')

/-- WP specification for
`arisca_check_bytes(aig_ptr, aig_len, art_ptr, art_len, work_ptr, work_len)`. -/
@[expose] def ariscaCheckBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun ⟨aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩⟩ m Q _ =>
    ∃ (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop),
      aigLen.toNat = aigBytes.length ∧
      artLen.toNat = artBytes.length ∧
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m ∧
      (∀ (ret : BitVec 64) (m' : Mem 64),
        (ret = 20#64 → ∃ g : Aig,
          parseAig (toNatBytes aigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
        (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
          region workPtr workLen.toNat ⋆ R) m' →
        Q (ret, ⟨⟩) m')

/-! ## 3. Canonical `SpecEntry` Table & `Env.Has` Projections -/

/-- Canonical `14`-row `SpecEntry` table matching `Driver` functions 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"ar_ttsim", [i64, i32, i32, i64], [.bool, i64], arTtsimSpec, true⟩
  , ⟨"ar_dzero", [i64], [], arDzeroSpec, true⟩
  , ⟨"ar_dlit", [i64, i32, i32], [], arDlitSpec, true⟩
  , ⟨"ar_dmul", [i64, i64, i64], [], arDmulSpec, true⟩
  , ⟨"ar_daxpy", [i64, i64, i64], [], arDaxpySpec, true⟩
  , ⟨"ar_dcanon", [i64, i64], [i32], arDcanonSpec, true⟩
  , ⟨"ar_install_rule", [i64, i32, i32], [.bool], arInstallRuleSpec, true⟩
  , ⟨"ar_mask6", [i32], [i64], arMask6Spec, true⟩
  , ⟨"ar_do_gate", [i64], [.bool], arDoGateSpec, true⟩
  , ⟨"ar_do_cone", [i64], [.bool], arDoConeSpec, true⟩
  , ⟨"ar_setup_dynamic", [i64], [.bool], arSetupDynamicSpec, true⟩
  , ⟨"arisca_check_aig", [i64, i64, i64], [.bool], ariscaCheckAigSpec, true⟩
  , ⟨"ar_check_main", [i64, i64, i64, i64, i64], [.bool], arCheckMainSpec, true⟩
  , ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], ariscaCheckBytesSpec, true⟩ ]

theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by decide

theorem specs_noExit : specs.all SpecEntry.noExit = true := rfl

theorem specs_xfree : ∀ e ∈ specs, Spec.XFree e.spec := by
  intro e he
  repeat (cases he <;> first | xfree | rename_i he)

theorem has_ar_ttsim {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_ttsim" arTtsimSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 0) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_dzero {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_dzero" arDzeroSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 1) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_dlit {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_dlit" arDlitSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 2) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_dmul {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_dmul" arDmulSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 3) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_daxpy {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_daxpy" arDaxpySpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 4) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_dcanon {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_dcanon" arDcanonSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 5) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_install_rule {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_install_rule" arInstallRuleSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 6) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_mask6 {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_mask6" arMask6Spec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 7) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_do_gate {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_do_gate" arDoGateSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 8) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_do_cone {Γ : T.Env} (h : Γ.Sat specs) : Γ.Has "ar_do_cone" arDoConeSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 9) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_setup_dynamic {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_setup_dynamic" arSetupDynamicSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 10) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_arisca_check_aig {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "arisca_check_aig" ariscaCheckAigSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 11) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_ar_check_main {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "ar_check_main" arCheckMainSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 12) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

theorem has_arisca_check_bytes {Γ : T.Env} (h : Γ.Sat specs) :
    Γ.Has "arisca_check_bytes" ariscaCheckBytesSpec :=
  have hm := List.mem_of_getElem? (l := specs) (i := 13) rfl
  T.Env.Sat.has h hm (specs_xfree _ hm)

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
