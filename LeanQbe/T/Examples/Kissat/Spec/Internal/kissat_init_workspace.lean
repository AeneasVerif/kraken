/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Examples.Kissat.Spec.Lib.InternalFull
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Specification of `kissat_init_workspace` (`Spec.Internal.kissat_init_workspace`)

Clean, `FullMem`-free contract for `kissat_init_workspace(cnf_ptr, cend, work_base, avail, fuel)`
(`0` `Proof.*` imports, `0` theorems, `P-Spec = 0`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Internal

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-- Geometry, pointer-chain, cursor, and initialized header invariants established on a
successful return from `kissat_init_workspace(cnf_ptr, cend, work_base, avail, fuel)`. -/
structure InitWorkspaceHdrOk (h : FullHdr) (hp : BitVec 64) (availHdr : Nat)
    (cnf_ptr : BitVec 64) (cnfBytes : List UInt8) (j : Nat) (rest : List UInt8)
    (fuel : BitVec 64) : Prop where
  mv_lt : h.d.mv.toNat < dimacsBound
  max_vars_eq : h.max_vars.toNat = h.d.mv.toNat + h.bva_cap.toNat
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  nc_lt : h.d.nc.toNat < dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  wcap_lt : h.wcap.toNat < 2 * dimacsBound
  delayed_cap_lt : h.delayed_cap.toNat < dimacsBound
  red_cap_lt : h.red_cap.toNat < 2 * dimacsBound
  extend_cap_lt : h.extend_cap.toNat < dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  avail_ge : 1152 ≤ availHdr
  hp_fit : hp.toNat + availHdr < 2 ^ 64
  hsize :
    fullFixedBytes h.max_vars.toNat + 4 * h.arena_cap.toNat + 4 * h.wcap.toNat +
      12 * h.delayed_cap.toNat + 4 * h.red_cap.toNat +
      4 * h.extend_cap.toNat + 4 * h.scratch_cap.toNat ≤ availHdr
  ptrs_eq : initPtrsUpd h hp h.max_vars.toNat = h
  watch_stk_eq : h.watch_stk = h.arena + BitVec.ofNat 64 (4 * h.arena_cap.toNat)
  delayed_eq : h.delayed = h.watch_stk + BitVec.ofNat 64 (4 * h.wcap.toNat)
  red_refs_eq : h.red_refs = h.delayed + BitVec.ofNat 64 (12 * h.delayed_cap.toNat)
  extend_stk_eq : h.extend_stk = h.red_refs + BitVec.ofNat 64 (4 * h.red_cap.toNat)
  scratch_buf_eq : h.scratch_buf = h.extend_stk + BitVec.ofNat 64 (4 * h.extend_cap.toNat)
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  wlen_le : h.wlen.toNat ≤ h.wcap.toNat
  trail_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  propagated_le : h.propagated.toNat ≤ h.trail_end.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  parse_ok : parseHeader cnfBytes = some (h.d.mv.toNat, h.d.nc.toNat, rest)
  j_le : j ≤ cnfBytes.length
  drop_eq : cnfBytes.drop j = rest
  d_cur_eq : h.d.cur = cnf_ptr + BitVec.ofNat 64 j
  cur_vars_eq : h.cur_vars = h.d.mv
  arena_len_eq : h.arena_len = 0#64
  wlen_eq : h.wlen = 1#64
  trail_end_eq : h.trail_end = 0#64
  propagated_eq : h.propagated = 0#64
  cur_level_eq : h.cur_level = 0#64
  fuel_eq : h.fuel = fuel
  oom_eq : h.oom = 0#64
  incons_eq : h.inconsistent = 0#64
  probing_eq : h.probing = 0#64

/-- `FullMem`-free contract for `kissat_init_workspace(cnf_ptr, cend, work_base, avail, fuel)`. -/
@[expose] def kissatInitWorkspaceSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (cnf_ptr, cend, work_base, avail, fuel, ()) m Q _ =>
    ∃ (cnfBytes : List UInt8) (R : Mem 64 → Prop),
      cend = cnf_ptr + BitVec.ofNat 64 cnfBytes.length ∧
      cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
      work_base.toNat + avail.toNat < 2 ^ 64 ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m ∧
      (∀ m', (bytes cnf_ptr cnfBytes ⋆ region work_base avail.toNat ⋆ R) m' →
        (avail.toNat < 3456 ∨
          ∀ mv nc rest, parseHeader cnfBytes = some (mv, nc, rest) →
            avail.toNat - 2304 < fullFixedBytes mv + nc * 40 + 136) →
        Q (0#64, ()) m') ∧
      (∀ (h : FullHdr) (ext : List (BitVec 64)) (j : Nat) (rest : List UInt8) (m' : Mem 64),
        let hp := work_base + 2304#64
        3456 ≤ avail.toNat →
        ext.length = 288 →
        InitWorkspaceHdrOk h hp (avail.toNat - 2304) cnf_ptr cnfBytes j rest fuel →
        (bytes cnf_ptr cnfBytes ⋆ array64 work_base ext ⋆ Eq (h.At hp) ⋆
          region (hp + 1152#64) (avail.toNat - 3456) ⋆ R) m' →
        Q (hp, ()) m')

end LeanQbe.T.Examples.Kissat.Spec.Internal
