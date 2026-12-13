/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Examples.Kissat.Spec.ArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Spec.UnsatPkg
public import LeanQbe.T.Examples.Kissat.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Relabel

/-!
# Shared Parse Footprints, Bounds, Invariants & Tumble Map (`Spec.Parse.Base`)

Pure array-footprint tag lists (`activateArrs`, `tumbleFinishArrs`, `parseClauseArrs`,
`parseArrs`), `ParseHdrBounds`, `ParseMarksZero`, `ParseSparseInvW`, pure tumble renaming
predicates (`TumbleMapInv`, `TumbleInv`, `tumblePi`, `tumbleLit`, `TumbleCovers`, `CnfVarsLt`,
`TumbleValsRel`, `TumbleUnusedZero`), and factored pre/post packages shared by `Spec/Parse/*.lean`
and `Proofs/Parse/*.lean` (`0` `: Spec` definitions, `0` `Src.*` imports, `0` `Proof.*` imports,
`0` `FullMem`, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Parse

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense

/-! ## 1. Parse / Activation / Tumble Header Constants & Array Footprints -/

/-- `glue_used` word index recording total activated variables (`TUM_GU_ACTIVATED = 31`). -/
@[expose] def tumGuActivated : Nat := 31

/-- Variable flag bit `FL_ACTIVE = 1u`. -/
@[expose] def flActive : BitVec 32 := 1#32

/-- Full initial activation flag mask (`FL_ACTIVE | FL_SUBSUME | ... | FL_SWEEP = 0x7F9u`). -/
@[expose] def flActivateMask : BitVec 32 := 0x000007F9#32

/-- Extend stack marker bits (`EXT_BLK_FLAG`, `EXT_PERM_FLAG`, `EXT_UNMAPPED`). -/
@[expose] def extBlkFlag : BitVec 32 := 0x80000000#32
@[expose] def extPermFlag : BitVec 32 := 0x20000000#32
@[expose] def extUnmapped : BitVec 32 := 0x7FFFFFFF#32

/-- Exact `8`-array transitive footprint of `kissat_activate_literal`. -/
@[expose] def activateArrs : List ArrayFieldTag :=
  [.flags, .glue_used, .q_prev, .q_next, .q_stamp, .score, .heap, .pos]

/-- Exact `2`-array footprint of `kissat_tumble_finish`. -/
@[expose] def tumbleFinishArrs : List ArrayFieldTag :=
  [.frame_dec, .extend_stk]

/-- Exact `24`-array transitive footprint of `kissat_parse_clause`. -/
@[expose] def parseClauseArrs : List ArrayFieldTag :=
  [.values, .lit_mark, .mark, .flags, .level, .reason, .trail, .trail_pos, .tmp_lits,
   .frame_trail, .frame_dec, .watch_vec, .arena, .watch_stk, .phases, .heap, .pos,
   .q_prev, .q_next, .q_stamp, .wsort, .score, .glue_used, .last_learned]

/-- Exact `26`-array transitive footprint of `kissat_parse_dimacs_body{,_impl}`. -/
@[expose] def parseArrs : List ArrayFieldTag :=
  parseClauseArrs ++ [.delayed, .extend_stk]

/-! ## 2. Spatial Footprint Abbreviations -/

/-- Spatial footprint of `kissat_activate_literal`: `FullHdr` and the `8` arrays in
`activateArrs`. -/
@[expose] def ActivateMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h activateArrs vs

/-- Spatial footprint of `kissat_tumble_finish`: `FullHdr`, `frame_dec`, and `extend_stk`. -/
@[expose] def TumbleFinishMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h tumbleFinishArrs vs

/-- Spatial footprint of `kissat_parse_clause`: `FullHdr` and the `24` arrays in
`parseClauseArrs`. -/
@[expose] def ParseClauseMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ ArrSet h parseClauseArrs vs

/-- M6 spatial footprint of `kissat_parse_dimacs_body{,_impl}`: `FullHdr` at `hp`,
`2,304`-byte `M6HdrExt` prefix at `hp - 2304#64`, and the `26` arrays in `parseArrs`. -/
@[expose] def ParseM6Mem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h parseArrs vs

/-! ## 3. Small-Footprint Bounds, Header Updates & Sparse Witness Invariants -/

/-- Minimal header bounds required by `kissat_activate_literal`. -/
structure ActivateBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat

/-- Minimal header bounds required by `kissat_tumble_finish`. -/
structure TumbleFinishBounds (h : FullHdr) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  mv_lt : h.d.mv.toNat < dimacsBound
  mv_le_max : h.d.mv.toNat ≤ h.max_vars.toNat
  extend_cap_lt : h.extend_cap.toNat < dimacsBound

/-- Header capacity and cursor bounds required across clause ingestion and DIMACS body parsing. -/
structure ParseHdrBounds (h : FullHdr) : Prop where
  dense : DenseHdrBounds h
  mv_lt : h.d.mv.toNat < dimacsBound
  mv_le_max : h.d.mv.toNat ≤ h.max_vars.toNat
  nc_lt : h.d.nc.toNat < dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat

/-- Cleared variable and literal marks (`mark[0 ..< max_vars)` and `lit_mark[0 ..< 2*max_vars)`).
-/
@[expose] def ParseMarksZero (h : FullHdr) (mrk lm : List (BitVec 8)) : Prop :=
  (∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8) ∧
  (∀ l < 2 * h.max_vars.toNat, lm[l]?.getD 0#8 = 0#8)

/-- Explicit-witness sparse-mode invariant over `FullHdr` + `ArrVals`:
level-`0` `CoreWitnessInv`, cleared mark tables, non-tautological `ArenaVarsNodup`,
`LastLearnedWf`, `extend_len ≤ extend_cap`, and `dense_mode = 0#64`. -/
structure ParseSparseInvW (F0 : CNF Nat) (F_cur : List (List Nat))
    (h : FullHdr) (vs : ArrVals) : Prop where
  witness : CoreWitnessInv F0 F_cur h vs
  watch_ok : DenseWatchLargeOk h vs
  cur_level_zero : h.cur_level = 0#64
  marks_clear : ParseMarksZero h vs.mark vs.lit_mark
  arena_nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  last_learned : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  first_red_ok : FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena
  extend_len_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  dense_zero : h.dense_mode = 0#64

/-- Existentially witnessed sparse-mode parse invariant. -/
@[expose] def ParseSparseInv (F0 : CNF Nat) (h : FullHdr) (vs : ArrVals) : Prop :=
  ∃ F_cur, ParseSparseInvW F0 F_cur h vs

/-- Exact `FullHdr` update performed by `kissat_activate_literal`. -/
@[expose] noncomputable def activateHdr (h : FullHdr)
    (unass ql qf qcs qsi qss hl : BitVec 64) : FullHdr :=
  ((((((h.set_unassigned unass).set_q_last ql).set_q_first qf).set_q_cur_stamp
    qcs).set_q_search_idx qsi).set_q_search_stamp qss).set_heap_len hl

/-- Header fields preserved across `kissat_parse_clause`. -/
structure ParseClauseHdrPres (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  cur_level : h'.cur_level = h.cur_level
  propagated : h'.propagated = h.propagated
  fuel : h'.fuel = h.fuel
  oom : h'.oom = h.oom
  probing : h'.probing = h.probing
  inconsistent : h'.inconsistent = h.inconsistent
  dense_mode : h'.dense_mode = h.dense_mode
  tmp_len : h'.tmp_len = h.tmp_len
  min_clr_len : h'.min_clr_len = h.min_clr_len
  delayed_len : h'.delayed_len = h.delayed_len
  search_ticks : h'.search_ticks = h.search_ticks
  stable : h'.stable = h.stable

/-! ## 4. Pure Parse-Local Tumble Renaming Invariants (`FullMem`-Free) -/

/-- Parse-local tumble table invariant (`fd = frame_dec`, `next = extend_len`). -/
@[expose] def TumbleMapInv (mv next : Nat) (fd : List (BitVec 32)) : Prop :=
  next ≤ mv ∧
  (List.range mv).countP (fun e => decide (fd[e]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) = next ∧
  (∀ e < mv, fd[e]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∨
    (fd[e]?.getD 0xFFFFFFFF#32).toNat < next) ∧
  (∀ e₁ < mv, ∀ e₂ < mv,
    fd[e₁]?.getD 0xFFFFFFFF#32 = fd[e₂]?.getD 0xFFFFFFFF#32 →
    fd[e₁]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 → e₁ = e₂)

/-- Conditional tumble invariant (`tum = decide (mv < extend_cap)`). -/
@[expose] def TumbleInv (tum : Bool) (mv next : Nat) (fd : List (BitVec 32)) : Prop :=
  tum = true → TumbleMapInv mv next fd

/-- Variable renaming `π : Nat → Nat` induced by `frame_dec` when `tum = true`. -/
@[expose] def tumblePi (tum : Bool) (fd : List (BitVec 32)) (e : Nat) : Nat :=
  if tum then (fd[e]?.getD 0xFFFFFFFF#32).toNat else e

/-- Literal renaming corresponding to `tumblePi`. -/
@[expose] def tumbleLit (tum : Bool) (fd : List (BitVec 32)) (l : Nat) : Nat :=
  2 * tumblePi tum fd (l / 2) + l % 2

/-- Every variable occurring in `F` is mapped in `fd` when `tum = true`. -/
@[expose] def TumbleCovers (tum : Bool) (fd : List (BitVec 32)) (F : CNF Nat) : Prop :=
  tum = true → ∀ v, CNF.VarMem v F → fd[v]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32

/-- Every variable occurring in `F` is strictly below `mv`. -/
@[expose] def CnfVarsLt (mv : Nat) (F : CNF Nat) : Prop :=
  ∀ v, CNF.VarMem v F → v < mv

/-- External-vs-internal `values[]` correspondence during parse-time `UnitUnsatTrace`. -/
@[expose] def TumbleValsRel (tum : Bool) (mv : Nat) (fd : List (BitVec 32))
    (vext vint : List (BitVec 8)) : Prop :=
  ∀ l < 2 * mv,
    vext[l]?.getD 0#8 =
      if tum = true ∧ fd[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 then 0#8
      else vint[tumbleLit tum fd l]?.getD 0#8

/-- Internal variables `[next .. mv)` remain unassigned (`0#8`) while no propagation has run. -/
@[expose] def TumbleUnusedZero (tum : Bool) (mv next : Nat) (vint : List (BitVec 8)) : Prop :=
  tum = true → ∀ l, 2 * next ≤ l → l < 2 * mv → vint[l]?.getD 0#8 = 0#8

/-! ## 5. Factored `kissat_parse_dimacs_body{,_impl}` Pre & Post Packages -/

/-- Shared precondition for `kissat_parse_dimacs_body_impl` and `kissat_parse_dimacs_body`. -/
structure ParseBodyPre (hp cend cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) : Prop where
  m6 : M6Geom hp ext
  bounds : ParseHdrBounds h
  lens : ArrLensOk h parseArrs vs
  cend_eq : cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length
  cnf_fit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64
  i0_le : i0 ≤ cnfBytes.length
  header_ok : parseHeader cnfBytes = some (h.d.mv.toNat, h.d.nc.toNat, cnfBytes.drop i0)
  cur_vars_eq : h.cur_vars = h.d.mv
  d_cur_eq : h.d.cur = cnf_ptr + BitVec.ofNat 64 i0
  cur_level_zero : h.cur_level = 0#64
  trail_end_zero : h.trail_end = 0#64
  propagated_zero : h.propagated = 0#64
  arena_len_zero : h.arena_len = 0#64
  oom_zero : h.oom = 0#64
  probing_zero : h.probing = 0#64
  inconsistent_zero : h.inconsistent = 0#64
  values_zero : vs.values = List.replicate (2 * h.max_vars.toNat) 0#8
  wvec_zero : vs.watch_vec = List.replicate (4 * h.max_vars.toNat) 0#32
  sparse : ParseSparseInv (shiftDownCnf CNF.empty) h vs

/-- Shared postcondition for `kissat_parse_dimacs_body_impl` and `kissat_parse_dimacs_body`. -/
structure ParseBodyPost (hp : BitVec 64) (cnfBytes : List UInt8) (i0 : Nat)
    (h : FullHdr) (vs : ArrVals)
    (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) : Prop where
  m6 : M6Geom hp ext'
  cfg : h.CfgEq h'
  bounds : ParseHdrBounds h'
  lens : ArrLensOk h' parseArrs vs'
  fuel : h'.fuel = h.fuel
  probing : h'.probing = 0#64
  min_clr_len : h'.min_clr_len = h.min_clr_len
  ret_cases : r = 0#64 ∨ r = 1#64 ∨ r = 20#64
  oom_ok : r ≠ 0#64 → h'.oom = 0#64
  r20_unsat : r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat
  r1_inv : r = 1#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
    ParseSparseInv (shiftDownCnf cnf) h' vs' ∧ h'.cur_level = 0#64
  unit_trace :
    UnitUnsatTrace h.d.mv.toNat (vs.values.take (2 * h.d.mv.toNat))
      (cnfBytes.drop i0) h.d.nc.toNat → r = 20#64
  glue_used23_eq : vs'.glue_used[23]? = vs.glue_used[23]?

end LeanQbe.T.Examples.Kissat.Spec.Parse
