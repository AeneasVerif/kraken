/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.HdrRecord
public import LeanQbe.T.Examples.Kissat.Spec.HdrFrame
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import Kraken.Separation

/-!
# Shared Constants & Invariant Structures for `Spec.Extend`

Pure definitions and footprint invariants shared by the per-function specifications under
`Spec/Extend/*.lean` (zero `Src.*`, zero `Proof.*`, zero `Spec` function contracts).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Extend

open LeanQbe.T

/-! ## 1. Bitmask Constants (`kissat_internal.h`) -/

/-- Literal mask stripping the binary watch flag (`PW_LIT_MASK = 0x7FFFFFFFu`). -/
@[expose] def pwLitMask : BitVec 32 := 0x7FFFFFFF#32

/-- Extension stack block header marker (`EXT_BLK_FLAG = 0x80000000u`). -/
@[expose] def extBlkFlag : BitVec 32 := 0x80000000#32

/-- Extension stack compaction marker (`EXT_COMPACT_FLAG = 0x40000000u`). -/
@[expose] def extCompactFlag : BitVec 32 := 0x40000000#32

/-- Extension stack compaction count mask (`EXT_CNT_MASK = 0x3FFFFFFFu`). -/
@[expose] def extCntMask : BitVec 32 := 0x3FFFFFFF#32

/-- Extension stack permutation marker (`EXT_PERM_FLAG = 0x20000000u`). -/
@[expose] def extPermFlag : BitVec 32 := 0x20000000#32

/-- Extension stack permutation variable count mask (`EXT_PERM_MASK = 0x1FFFFFFFu`). -/
@[expose] def extPermMask : BitVec 32 := 0x1FFFFFFF#32

/-- Variable flag bit for eliminated variables (`FL_ELIM = 2u`). -/
@[expose] def flElim : BitVec 32 := 2#32

/-- Variable flag bit for substituted variables (`FL_SUBST = 4u`). -/
@[expose] def flSubst : BitVec 32 := 4#32

/-! ## 2. Pure Footprint Bounds & Array-Length Invariants -/

/-- Bounds and array lengths required by `kissat_weaken_binary`. -/
structure WeakenOk (h : FullHdr) (vals : List (BitVec 8))
    (lvl ext : List (BitVec 32)) : Prop where
  vals_len : vals.length = 2 * h.max_vars.toNat
  lvl_len : lvl.length = h.max_vars.toNat
  ext_len : ext.length = h.extend_cap.toNat
  el_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  cv_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  mv_bound : h.max_vars.toNat < 2 ^ 30
  ec_bound : h.extend_cap.toNat < 2 ^ 30

/-- Bounds and array lengths required by `kissat_weaken_clause`. -/
structure WeakenClauseOk (h : FullHdr) (vals : List (BitVec 8))
    (lvl ar ext : List (BitVec 32)) : Prop where
  weaken : WeakenOk h vals lvl ext
  ar_len : ar.length = h.arena_cap.toNat
  al_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  ac_bound : h.arena_cap.toNat < 2 ^ 30

/-- Bounds and array lengths required by `kissat_unpermute_model`. -/
structure UnpermuteOk (h : FullHdr) (vals : List (BitVec 8))
    (ext : List (BitVec 32)) : Prop where
  vals_len : vals.length = 2 * h.max_vars.toNat
  ext_len : ext.length = h.extend_cap.toNat
  el_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  mv_bound : h.max_vars.toNat < 2 ^ 30
  ec_bound : h.extend_cap.toNat < 2 ^ 30

/-- Bounds and array lengths required by `kissat_extend_stack` and `kissat_extend`. -/
structure ExtendStackOk (h : FullHdr) (vals : List (BitVec 8))
    (fl ext : List (BitVec 32)) : Prop where
  vals_len : vals.length = 2 * h.max_vars.toNat
  fl_len : fl.length = h.max_vars.toNat
  ext_len : ext.length = h.extend_cap.toNat
  el_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  mv_bound : h.max_vars.toNat < 2 ^ 30
  ec_bound : h.extend_cap.toNat < 2 ^ 30

/-- Project `ExtendStackOk` down to `UnpermuteOk` for `kissat_unpermute_model` calls. -/
theorem ExtendStackOk.toUnpermuteOk {h : FullHdr} {vals : List (BitVec 8)}
    {fl ext : List (BitVec 32)} (ok : ExtendStackOk h vals fl ext) :
    UnpermuteOk h vals ext :=
  ⟨ok.vals_len, ok.ext_len, ok.el_le, ok.mv_bound, ok.ec_bound⟩

end LeanQbe.T.Examples.Kissat.Spec.Extend
