/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.FfiPilot.Base
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.FfiPilot

/-!
# Shared Arithmetic & Representation Helpers for `FfiPilot` (`Runtime.Proofs.FfiPilot.Basic`)

`BitVec 64` bounds/mask helpers and `BaCanon` / `RtNatRep` invariants shared across the `6`
per-function `Runtime.Proofs.FfiPilot.<c_fn>` leaves. Zero `public section`, zero legacy or hub
imports.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem bv64_jnz_sub_lt_false {a b : BitVec 64}
    (h : (0xffffffffffffffff#64 - b).ult a = false) :
    b.toNat + a.toNat < 2 ^ 64 := by
  rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, bv64_sub_max_lt_iff] at h
  omega

public theorem bv64_jnz_sub_lt_true {a b : BitVec 64} (hfit : b.toNat + a.toNat < 2 ^ 64)
    (h : (0xffffffffffffffff#64 - b).ult a = true) : False := by
  rw [BitVec.ult_eq_decide, decide_eq_true_iff, bv64_sub_max_lt_iff] at h
  omega

public theorem bv64_len_shr56_eq_zero (len : Nat) (h : len ≤ 0x00ffffffffffffff) :
    (BitVec.ofNat 64 len >>> 56) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.shiftRight_eq_div_pow,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  exact Nat.div_eq_of_lt (by omega)

public theorem bv64_len_and_mask56_eq (len : Nat) (h : len ≤ 0x00ffffffffffffff) :
    (BitVec.ofNat 64 len &&& 0x00ffffffffffffff#64) = BitVec.ofNat 64 len := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 from by decide,
    Nat.mod_eq_of_lt (by omega : len < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 56,
    Nat.mod_eq_of_lt (by omega)]

public theorem ba_len_le_max {baObj : LcnfObj} (hcanon : BaCanon baObj) :
    baObj.scalarData.length ≤ ffiBaMaxCap := by
  have h1 := hcanon.2.2.2.2.2.2.1
  have h2 := hcanon.2.2.2.2.2.2.2.1
  have h3 := hcanon.2.2.2.2.2.2.2.2
  unfold baMaxCap at h3
  unfold ffiBaMaxCap
  omega

public theorem natBytesLen_ne_invalid {len : Nat} (hmax : len ≤ ffiNatMaxBytes) :
    BitVec.ofNat 64 len ≠ 18446744073709551615#64 := by
  intro h
  have hn := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold ffiNatMaxBytes at hmax; omega),
    show (18446744073709551615#64 : BitVec 64).toNat = 2 ^ 64 - 1 from by decide] at hn
  unfold ffiNatMaxBytes at hmax
  omega

public theorem nat_tagged_props {a : BitVec 64} {val : Nat} {objs : List LcnfObj}
    {bs : List UInt8} (hrep : RtNatRep a val objs) (hbs : bytesOfNatS val = some bs)
    (hodd : (a &&& 1#64) ≠ 0#64) :
    bs.length ≤ 7 ∧ (a >>> 1) = BitVec.ofNat 64 (natOfBytesS bs) := by
  have hnatEq : natOfBytesS bs = val := natOfBytesS_of_bytesOfNatS hbs
  have hvalSmall : val < 2 ^ 63 := Nat.lt_of_not_le fun hbig => by
    rw [RtNatRep, ite_eq_right (Nat.not_lt_of_ge hbig)] at hrep
    exact hodd hrep.1
  have hle7 : bs.length ≤ 7 := (natOfBytesS_lt_2p63_iff bs).mp (by rwa [hnatEq])
  have haEq : a = BitVec.ofNat 64 (2 * val + 1) := by
    simpa [RtNatRep, hvalSmall] using hrep
  refine ⟨hle7, ?_⟩
  rw [haEq, hnatEq]
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 * val + 1 < 2 ^ 64 := by have := natOfBytesS_lt_2p63 hle7; omega
  have hv : val < 2 ^ 64 := by have := natOfBytesS_lt_2p63 hle7; omega
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt hv]
  omega

public theorem nat_mpz_props {a : BitVec 64} {val : Nat} {objs : List LcnfObj}
    {bs : List UInt8} (hrep : RtNatRep a val objs) (hbs : bytesOfNatS val = some bs)
    (heven : (a &&& 1#64) = 0#64) (hmpzFit : a.toNat + 16 + bs.length < 2 ^ 64) :
    ∃ (idx : Nat) (hidx : idx < objs.length) (obj : LcnfObj),
      objs[idx]'hidx = obj ∧ obj.addr = a ∧
      RtMpzNatCanon obj (natOfBytesS bs) ∧ a + 16#64 ≠ 0#64 ∧
      (a + 16#64).toNat + bs.length < 2 ^ 64 := by
  have hbig : ¬ val < 2 ^ 63 := fun hlt => by
    have ha : a = BitVec.ofNat 64 (2 * val + 1) := by simpa [RtNatRep, hlt] using hrep
    have hand : (a &&& 1#64) = 1#64 := by
      rw [ha]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : 2 * val + 1 < 2 ^ 64), Nat.and_one_is_mod]
      omega
    rw [hand] at heven
    exact absurd heven (by decide)
  have hrepBig := hrep
  rw [RtNatRep, ite_eq_right hbig] at hrepBig
  rcases hrepBig with ⟨_, obj, hobjMem, hobjAddr, hcanon⟩
  have hnatEq : natOfBytesS bs = val := natOfBytesS_of_bytesOfNatS hbs
  have hcanonBs : RtMpzNatCanon obj (natOfBytesS bs) := by rwa [hnatEq]
  have ha16Nz : a + 16#64 ≠ 0#64 := fun h => by
    have h16 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : a.toNat + 16 < 2 ^ 64),
      show (0#64 : BitVec 64).toNat = 0 from rfl] at h16
    omega
  have ha16Fit : (a + 16#64).toNat + bs.length < 2 ^ 64 := by
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : a.toNat + 16 < 2 ^ 64)]
    exact hmpzFit
  obtain ⟨idx, hidx, hobjEq⟩ := List.mem_iff_getElem.mp hobjMem
  exact ⟨idx, hidx, obj, hobjEq, hobjAddr, hcanonBs, ha16Nz, ha16Fit⟩

public theorem ffiCarve_stCarved_rem {st : RtC0State} {req : BitVec 64}
    (hok : ffiCarveOk st req) :
    (st.withEnd (ffiCarveWptr st req) (ffiCarveWptr_props hok).2.2.2.2.1).rem =
      (ffiCarveWend st.hdr.s_end).toNat - ffiCarveWcap req - st.hdr.s_cur.toNat := by
  dsimp [RtC0State.rem, RtC0State.withEnd]
  rw [(ffiCarveWptr_props hok).2.2.2.1]

end LeanQbe.T.LeanLCNF.Runtime.Proofs.FfiPilot
