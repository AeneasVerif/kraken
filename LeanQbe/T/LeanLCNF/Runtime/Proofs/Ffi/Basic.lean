/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.GrindAttr
public import LeanQbe.T.Logic.Rules
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared Memory & Arithmetic Helpers for `Runtime.Proofs.Ffi` (`Runtime.Proofs.Ffi.Basic`)

Shared bump-arena, `ByteArray`, and sentineled-`Nat` framing/alignment lemmas used across the
15 per-function `Runtime.Proofs.Ffi.<c_fn>` leaves. Zero legacy imports, zero `public section`,
`framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

/-! ## Shared Bump-Arena, `ByteArray`, and Sentineled-`Nat` Helpers -/

public theorem ffi_sub_rem (st : RtC0State) :
    (2 ^ 64 - st.hdr.s_cur.toNat + st.hdr.s_end.toNat) % 2 ^ 64 = st.rem := by
  have := st.curLeEnd
  have := st.hdr.s_end.isLt
  unfold RtC0State.rem; omega

public theorem ffi_ba_sz_mask_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat = baAllocBytes len.toNat := by
  have hcap : len.toNat ≤ 268435416 := by unfold ffiBaMaxCap at h; exact h
  have hsum : (24 + len + 7 : BitVec 64).toNat = 24 + len.toNat + 7 := by
    have hlt1 : 24 + len.toNat < 2 ^ 64 := by omega
    have hlt2 : 24 + len.toNat + 7 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl,
      show (7 : BitVec 64).toNat = 7 from rfl, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  rw [show (18446744073709551608 : BitVec 64) = 0xfffffffffffffff8#64 from rfl,
    bv64_and_not7_toNat, hsum]
  unfold baAllocBytes align8
  omega

public theorem ffi_ba_sz_mask_lt (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64)).toNat ≤ 268435448 := by
  rw [ffi_ba_sz_mask_toNat len h]
  unfold baAllocBytes align8 ffiBaMaxCap at *
  omega

public theorem ffi_ba_wrap_sz_toNat (len : BitVec 64) (h : len.toNat ≤ ffiBaMaxCap) :
    ((24 + len + 7 &&& 18446744073709551608 : BitVec 64).toNat +
      (16 : BitVec 64).toNat) % 2 ^ 64 = baAllocBytes len.toNat + 16 := by
  have hlt : baAllocBytes len.toNat + 16 < 2 ^ 64 := by
    unfold baAllocBytes align8 ffiBaMaxCap at *; omega
  rw [ffi_ba_sz_mask_toNat len h, show (16 : BitVec 64).toNat = 16 from rfl, Nat.mod_eq_of_lt hlt]

public theorem ffi_ba_alloc_bytes_bounds (len : Nat) (h : len ≤ ffiBaMaxCap) :
    rtMinObjBytes ≤ baAllocBytes len ∧ baAllocBytes len < rtMaxObjBytes ∧
    24 ≤ baAllocBytes len ∧ baAllocBytes len ≤ 2 ^ 64 ∧
    baAllocBytes len ≤ 268435448 := by
  unfold baAllocBytes align8 ffiBaMaxCap rtMinObjBytes rtMaxObjBytes at *
  omega

public theorem ffi_rtC0Inv_withEnd_eq {rt : BitVec 64} {st : RtC0State} {wptr wend : BitVec 64}
    {wcap tailPad : Nat} {hle : st.hdr.s_cur.toNat ≤ wptr.toNat} {R : Mem 64 → Prop} {m : Mem 64}
    (hsplit : region st.hdr.s_cur st.rem =
      (region (st.withEnd wptr hle).hdr.s_cur (st.withEnd wptr hle).rem ⋆
        region wptr wcap ⋆ region wend tailPad))
    (hm : (array64 rt st.extraArgs ⋆
      array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
      array64 (rt + 33024#64) st.freeList ⋆
      LcnfC0Rt.At rt (st.withEnd wptr hle).hdr ⋆
      array64 st.hdr.s_work st.workBuf ⋆
      smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
      largeFreeList st.hdr.s_large_free st.largeNodes ⋆
      region st.hdr.s_cur st.rem ⋆ R) m) :
    (rtC0Inv rt (st.withEnd wptr hle) ⋆ region wptr wcap ⋆ region wend tailPad ⋆ R) m := by
  rw [hsplit] at hm
  unfold rtC0Inv
  change (array64 rt st.extraArgs ⋆
    array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
    array64 (rt + 33024#64) st.freeList ⋆
    LcnfC0Rt.At rt (st.withEnd wptr hle).hdr ⋆
    array64 st.hdr.s_work st.workBuf ⋆
    smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
    largeFreeList st.hdr.s_large_free st.largeNodes ⋆
    region (st.withEnd wptr hle).hdr.s_cur (st.withEnd wptr hle).rem ⋆
    region wptr wcap ⋆ region wend tailPad ⋆ R) m
  exact sep_ac hm

public theorem ffi_nat_nlimbs_bv (len : BitVec 64) :
    ((len >>> 3) + 1 : BitVec 64) = BitVec.ofNat 64 (natSLimbCount len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (2 ^ 3 : Nat) = 8 from rfl, BitVec.toNat_ofNat]
  change (len.toNat / 8 + 1) % 2 ^ 64 = natSLimbCount len.toNat % 2 ^ 64
  have hl : len.toNat / 8 + 1 < 2 ^ 64 := by have := len.isLt; omega
  unfold natSLimbCount
  rw [Nat.mod_eq_of_lt hl]

public theorem ffi_nat_sz_bv (len : BitVec 64) (hmax : len.toNat ≤ ffiNatMaxBytes)
    (hgt : 7 < len.toNat) :
    (16 + 8 * ((len >>> 3) + 1) : BitVec 64) = BitVec.ofNat 64 (natSAllocBytes len.toNat) := by
  have hszEq : natSAllocBytes len.toNat = 16 + 8 * natSLimbCount len.toNat := by
    unfold natSAllocBytes; rw [ite_eq_right (by omega)]
  rw [ffi_nat_nlimbs_bv, hszEq]
  have hsz64 : 16 + 8 * natSLimbCount len.toNat < 2 ^ 64 := by
    unfold natSLimbCount ffiNatMaxBytes at *; omega
  change (16#64 : BitVec 64) + 8#64 * BitVec.ofNat 64 (natSLimbCount len.toNat) =
    BitVec.ofNat 64 (16 + 8 * natSLimbCount len.toNat)
  bv_omega

public theorem ffi_nat_sz_rhs_eq (len : BitVec 64)
    (hmax : len.toNat ≤ ffiNatMaxBytes) (hgt : 7 < len.toNat) :
    ((16 : BitVec 64).toNat + (8 : BitVec 64).toNat *
      ((len.toNat / 2 ^ (OfNat.ofNat 3 : Nat) + (1 : BitVec 64).toNat) % 2 ^ 64)) % 2 ^ 64 =
      natSAllocBytes len.toNat := by
  have hnl : len.toNat / 8 + 1 < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  have hsz : 16 + 8 * (len.toNat / 8 + 1) < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  change (16 + 8 * ((len.toNat / 8 + 1) % 2 ^ 64)) % 2 ^ 64 = natSAllocBytes len.toNat
  unfold natSAllocBytes natSLimbCount
  rw [ite_eq_right (by omega : ¬ len.toNat ≤ 7), Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hsz]

public theorem ffi_nat_wrap_sz_rhs_eq (len : BitVec 64)
    (hmax : len.toNat ≤ ffiNatMaxBytes) (hgt : 7 < len.toNat) :
    ((16 : BitVec 64).toNat + (8 : BitVec 64).toNat *
      ((len.toNat / 2 ^ (OfNat.ofNat 3 : Nat) + (1 : BitVec 64).toNat) % 2 ^ 64) +
      (16 : BitVec 64).toNat) % 2 ^ 64 =
      natSAllocBytes len.toNat + 16 := by
  have hnl : len.toNat / 8 + 1 < 2 ^ 64 := by unfold ffiNatMaxBytes at hmax; omega
  have hsz : 16 + 8 * (len.toNat / 8 + 1) + 16 < 2 ^ 64 := by
    unfold ffiNatMaxBytes at hmax; omega
  change (16 + 8 * ((len.toNat / 8 + 1) % 2 ^ 64) + 16) % 2 ^ 64 = natSAllocBytes len.toNat + 16
  unfold natSAllocBytes natSLimbCount
  rw [ite_eq_right (by omega : ¬ len.toNat ≤ 7), Nat.mod_eq_of_lt hnl, Nat.mod_eq_of_lt hsz]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
