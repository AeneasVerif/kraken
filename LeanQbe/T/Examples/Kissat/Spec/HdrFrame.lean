/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord

/-!
# Kissat Header Frame Relations & M6 Geometry (`Spec.HdrFrame`)

Defines:
1. `FullHdrCfg`, `@[reducible] FullHdr.cfg`, and `FullHdr.CfgEq` (agreement on the `52` immutable
   configuration and array-pointer words of `FullHdr`, as `h'.cfg = h.cfg`).
2. `M6Geom` and `m6Magic` for the `2,304`-byte `M6HdrExt` prefix (`array64 (hp - 2304#64) ext`).

Zero `Proof.*` imports, zero `Src.*` imports, zero `Spec` function contracts.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. `FullHdrCfg`, `FullHdr.cfg`, and `FullHdr.CfgEq` (`52` Immutable Words) -/

/-- Projection of the `52` immutable configuration and array-pointer words of `FullHdr`
(the image of legacy `FullCfg`). -/
public structure FullHdrCfg where
  mv : BitVec 64
  nc : BitVec 64
  arena_cap : BitVec 64
  wcap : BitVec 64
  values : BitVec 64
  mark : BitVec 64
  level : BitVec 64
  reason : BitVec 64
  trail : BitVec 64
  watch_vec : BitVec 64
  arena : BitVec 64
  watch_stk : BitVec 64
  delayed : BitVec 64
  tmp_lits : BitVec 64
  heap : BitVec 64
  pos : BitVec 64
  score : BitVec 64
  phases : BitVec 64
  min_stk : BitVec 64
  min_clr : BitVec 64
  min_depth : BitVec 64
  trail_pos : BitVec 64
  q_prev : BitVec 64
  q_next : BitVec 64
  q_stamp : BitVec 64
  phases_target : BitVec 64
  phases_best : BitVec 64
  wsort : BitVec 64
  shrink_stk : BitVec 64
  red_refs : BitVec 64
  glue_used : BitVec 64
  red_cap : BitVec 64
  delayed_cap : BitVec 64
  max_vars : BitVec 64
  bva_cap : BitVec 64
  flags : BitVec 64
  lit_mark : BitVec 64
  repr : BitVec 64
  sim_sig : BitVec 64
  frame_trail : BitVec 64
  frame_dec : BitVec 64
  work_stk1 : BitVec 64
  work_stk2 : BitVec 64
  tarjan_mark : BitVec 64
  tarjan_reach : BitVec 64
  walk_vals : BitVec 64
  walk_best : BitVec 64
  extend_stk : BitVec 64
  extend_cap : BitVec 64
  scratch_buf : BitVec 64
  scratch_cap : BitVec 64
  last_learned : BitVec 64

/-- Reducible view of the `52` immutable configuration and array-pointer words of `FullHdr`.
Preserved definitionally (`rfl`) under every mutable `FullHdr.set_*` setter. -/
@[expose, reducible] public def FullHdr.cfg (h : FullHdr) : FullHdrCfg :=
  ⟨h.d.mv, h.d.nc, h.arena_cap, h.wcap, h.values, h.mark, h.level, h.reason, h.trail, h.watch_vec,
   h.arena, h.watch_stk, h.delayed, h.tmp_lits, h.heap, h.pos, h.score, h.phases, h.min_stk,
   h.min_clr, h.min_depth, h.trail_pos, h.q_prev, h.q_next, h.q_stamp, h.phases_target,
   h.phases_best, h.wsort, h.shrink_stk, h.red_refs, h.glue_used, h.red_cap, h.delayed_cap,
   h.max_vars, h.bva_cap, h.flags, h.lit_mark, h.repr, h.sim_sig, h.frame_trail, h.frame_dec,
   h.work_stk1, h.work_stk2, h.tarjan_mark, h.tarjan_reach, h.walk_vals, h.walk_best, h.extend_stk,
   h.extend_cap, h.scratch_buf, h.scratch_cap, h.last_learned⟩

/-- Agreement on all `52` immutable configuration and array-pointer words of `FullHdr`. -/
public abbrev FullHdr.CfgEq (h h' : FullHdr) : Prop := h'.cfg = h.cfg

namespace FullHdr.CfgEq

public theorem refl (h : FullHdr) : h.CfgEq h := rfl

public theorem symm {h₁ h₂ : FullHdr} (h : h₁.CfgEq h₂) : h₂.CfgEq h₁ := Eq.symm h

public theorem trans {h₁ h₂ h₃ : FullHdr}
    (h₁₂ : h₁.CfgEq h₂) (h₂₃ : h₂.CfgEq h₃) : h₁.CfgEq h₃ :=
  Eq.trans h₂₃ h₁₂

end FullHdr.CfgEq

/-! ## 2. `M6Geom` & `m6Magic` (`2,304`-Byte `M6HdrExt` Prefix) -/

/-- M6 extension geometry (`2,304 ≤ hp.toNat` so `hp - 2304#64` does not underflow, and
`ext.length = 288`). Equivalent to legacy `FullM6HdrCfgOk ∧ M6HdrExtOk`. -/
public structure M6Geom (hp : BitVec 64) (ext : List (BitVec 64)) : Prop where
  cfg : 2304 ≤ hp.toNat
  len : ext.length = 288

/-- Initialization magic stored at `M6HdrExt` word `0` (`"M6HDREX1"`). -/
@[expose] public def m6Magic : BitVec 64 := 0x4D36484452455831#64

public theorem M6Geom.set {hp : BitVec 64} {ext : List (BitVec 64)}
    (h : M6Geom hp ext) (k : Nat) (v : BitVec 64) : M6Geom hp (ext.set k v) :=
  ⟨h.cfg, by rw [List.length_set]; exact h.len⟩

end LeanQbe.T.Examples.Kissat.Spec
