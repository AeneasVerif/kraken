/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Examples.Arisca.Spec.Poly.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Driver Pure Definitions (`Arisca.Spec.Driver.Base`)

Dense 4-variable polynomial evaluation (`denseMono`, `denseTerm64`, `denseEval64`, `gsyMOff`,
`denseEvalNOut`), truth-table memo invariant (`TtMemoOk`), and dynamic arena geometry
(`dynEndTop`, `DynGeom`).
Zero `: Spec` contracts, zero `Src.*` imports, zero `Proof.*` imports, zero hub imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Spec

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

end LeanQbe.T.Examples.Arisca.Spec.Driver

end
