/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Sem
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Shared Parser Geometry Definitions (`Arisca.Spec.Parse.Base`)

Static AIG/ART/scratch slab geometry (`tablesEndTop`, `TablesGeom`) shared across
`Spec.Parse.*` and `Driver` proofs.
Zero `: Spec` contracts, zero `Src.*` imports, zero `Proof.*` imports.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.Spec.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Spec

/-- Total byte offset at the end of the `17` static/AIG/table/scratch slabs (`776 + ...`). -/
@[expose] def tablesEndTop (aigLen O nNets nIn nOut : Nat) : Nat :=
  let t0 := 776 + 8 * aigLen + align8 (4 * O)
  let t1 := t0 + align8 (4 * nNets)
  let t2 := t1 + align8 (4 * nNets)
  let t3 := t2 + align8 (4 * nNets)
  let t4 := t3 + align8 (4 * nNets)
  let t5 := t4 + align8 nNets
  let t6 := t5 + align8 (4 * nIn)
  let t7 := t6 + align8 (4 * nOut)
  t7 + 4 * arTTStk + 4 * arTTStk + 4 * arTTMaxAnd + 8 * arTTMaxAnd +
    8 * 128 + align8 (4 * 85) + 8 * 16 + 8 * 16

/-- Exact contiguous pointer geometry for `aigArraysMem`, `netTablesMem`, and `gateScratchMem`. -/
structure TablesGeom (s : ArCtxState) (aigLen O nNets nIn nOut top0 : Nat) : Prop where
  top_eq : top0 = tablesEndTop aigLen O nNets nIn nOut
  aig_eq : s.aig = s.w + 776#64
  olit_eq : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * aigLen)
  bind_eq :
    s.bind = s.w + BitVec.ofNat 64 (776 + 8 * aigLen + align8 (4 * O))
  rule_off_eq : s.rule_off = s.bind + BitVec.ofNat 64 (align8 (4 * nNets))
  rule_n_eq : s.rule_n = s.rule_off + BitVec.ofNat 64 (align8 (4 * nNets))
  partner_eq : s.partner = s.rule_n + BitVec.ofNat 64 (align8 (4 * nNets))
  flipped_eq : s.flipped = s.partner + BitVec.ofNat 64 (align8 (4 * nNets))
  in_net_eq : s.in_net = s.flipped + BitVec.ofNat 64 (align8 nNets)
  out_ref_eq : s.out_ref = s.in_net + BitVec.ofNat 64 (align8 (4 * nIn))
  stk_n_eq : s.stk_n = s.out_ref + BitVec.ofNat 64 (align8 (4 * nOut))
  stk_p_eq : s.stk_p = s.stk_n + BitVec.ofNat 64 (4 * arTTStk)
  memo_n_eq : s.memo_n = s.stk_p + BitVec.ofNat 64 (4 * arTTStk)
  memo_v_eq : s.memo_v = s.memo_n + BitVec.ofNat 64 (4 * arTTMaxAnd)
  dense_eq : s.dense = s.memo_v + BitVec.ofNat 64 (8 * arTTMaxAnd)
  gsy_eq : s.gsy = s.dense + BitVec.ofNat 64 (8 * 128)
  gcl_eq : s.gcl = s.gsy + BitVec.ofNat 64 (align8 (4 * 85))
  gch_eq : s.gch = s.gcl + BitVec.ofNat 64 (8 * 16)

end LeanQbe.T.Examples.Arisca.Spec.Parse

end
