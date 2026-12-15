/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Cells
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FcFieldsExt
meta import LeanQbe.T.Logic.FcFieldsExt
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared `Ffi` Scratch-Carve Framing & Byte/Limb Bridges (`Runtime.Proofs.Lib.Ffi`)

Top-down `s_end` scratch carve/reclaim separation-logic framing (`rtC0Inv_carve_top_split`,
`rtC0Inv_restore_top_merge`), canonical `FfiRes.ok` / `MPZ` memory layout theorems, byte-to-limb
algebra (`array64_eq_bytesN8`, `bytes_eq_array64_of_len_mul8`, `mpzNatCanon_natOfBytesS_split`,
`taggedNat_natOfBytesS_cell64_split`, `sentinelByteIdx_mpz_spec`), and small FFI framing helpers
for Wave 2 (`L5`, `L6`).

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T.FC.Fields

public theorem RtC0State.PreservesMeta.toExceptEnd {st st' : RtC0State}
    (h : st'.PreservesMeta st) : st'.PreservesMetaExceptEnd st := by
  fc_same

public theorem RtC0State.PreservesMetaExceptEnd.refl (st : RtC0State) :
    st.PreservesMetaExceptEnd st := by
  fc_same

public theorem RtC0State.PreservesMetaExceptEnd.trans {st1 st2 st3 : RtC0State}
    (h12 : st2.PreservesMetaExceptEnd st1) (h23 : st3.PreservesMetaExceptEnd st2) :
    st3.PreservesMetaExceptEnd st1 := by
  fc_same

public theorem RtC0State.preservesMeta_of_exceptEnd {st st' : RtC0State}
    (h : st'.PreservesMetaExceptEnd st) (hend : st'.hdr.s_end = st.hdr.s_end) :
    st'.PreservesMeta st := by
  fc_same

public theorem RtC0State.withEnd_preservesMetaExceptEnd (st : RtC0State) (newEnd : BitVec 64)
    (hle : st.hdr.s_cur.toNat ≤ newEnd.toNat) :
    (st.withEnd newEnd hle).PreservesMetaExceptEnd st := by
  fc_same

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec

public theorem FfiResOkCanon.wf {o : LcnfObj} {val : BitVec 64}
    (h : FfiResOkCanon o val) : o.Wf := by
  rcases h with ⟨h0, h8, hrc, hcs, ho, ht, hf, hs⟩
  have htb : o.totalBytes = 16 := by
    simp [LcnfObj.totalBytes, ht, hcs, arrayTag, sarrayTag, stringTag, mpzTag]
  refine ⟨h0, h8, by simp [hrc], by rw [hcs]; decide, by rw [ho]; decide, by rw [ht]; decide,
    by rw [htb]; decide, by rw [htb]; decide, by rw [htb], ?_⟩
  simp [ht, closureTag, arrayTag, sarrayTag, stringTag, mpzTag, hf, ho, hs, hcs]

public theorem bv64_and_not7_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = (x.toNat / 8) * 8 := by
  have hbits : x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    have hm : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = decide (3 ≤ i) := by
      revert i; decide
    rw [hm]
    by_cases h3 : i < 3
    · simp [h3, Nat.not_le_of_gt h3]
    · simp [Nat.le_of_not_lt h3, hi, h3]
  rw [hbits, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]

public theorem ffiCarveWend_props (sEnd : BitVec 64) :
    (ffiCarveWend sEnd).toNat ≤ sEnd.toNat ∧
    (ffiCarveWend sEnd).toNat % 8 = 0 ∧
    sEnd.toNat - (ffiCarveWend sEnd).toNat < 8 := by
  unfold ffiCarveWend
  rw [bv64_and_not7_toNat]
  omega

public theorem ffiCarveWptr_props {st : RtC0State} {reqBytes : BitVec 64}
    (hok : ffiCarveOk st reqBytes) :
    let wend := ffiCarveWend st.hdr.s_end
    let wcap := ffiCarveWcap reqBytes
    let wptr := ffiCarveWptr st reqBytes
    8 ≤ wcap ∧ wcap % 8 = 0 ∧ wcap < 2 ^ 64 ∧
    wptr.toNat = wend.toNat - wcap ∧
    st.hdr.s_cur.toNat ≤ wptr.toNat ∧
    wptr ≠ 0#64 ∧ wptr.toNat % 8 = 0 ∧
    st.hdr.s_cur + BitVec.ofNat 64 (wptr.toNat - st.hdr.s_cur.toNat) = wptr ∧
    wptr + BitVec.ofNat 64 wcap = wend := by
  rcases hok with ⟨hnz, hhi, hcurLe, hwcapLe⟩
  have hreqPos : 0 < reqBytes.toNat := Nat.pos_of_ne_zero fun h0 =>
    hnz (BitVec.eq_of_toNat_eq h0)
  have hwcapLo : 8 ≤ ffiCarveWcap reqBytes := by unfold ffiCarveWcap align8; omega
  have hwcapMod : ffiCarveWcap reqBytes % 8 = 0 := by unfold ffiCarveWcap align8; omega
  have hwcapLt : ffiCarveWcap reqBytes < 2 ^ 64 := by unfold ffiCarveWcap align8; omega
  have hwendProps := ffiCarveWend_props st.hdr.s_end
  have hwcapLeWend : ffiCarveWcap reqBytes ≤ (ffiCarveWend st.hdr.s_end).toNat := by omega
  have hbvLe : BitVec.ofNat 64 (ffiCarveWcap reqBytes) ≤ ffiCarveWend st.hdr.s_end := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
    exact hwcapLeWend
  have hwptrNat : (ffiCarveWptr st reqBytes).toNat =
      (ffiCarveWend st.hdr.s_end).toNat - ffiCarveWcap reqBytes := by
    unfold ffiCarveWptr
    rw [BitVec.toNat_sub_of_le hbvLe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwcapLt]
  have hcurLeWptr : st.hdr.s_cur.toNat ≤ (ffiCarveWptr st reqBytes).toNat := by omega
  have hcurPos : 0 < st.hdr.s_cur.toNat := Nat.pos_of_ne_zero fun h0 =>
    st.curNz (BitVec.eq_of_toNat_eq h0)
  have hwptrNz : ffiCarveWptr st reqBytes ≠ 0#64 := fun h0 => by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  have hwptrMod : (ffiCarveWptr st reqBytes).toNat % 8 = 0 := by rw [hwptrNat]; omega
  have hadd1 : st.hdr.s_cur +
      BitVec.ofNat 64 ((ffiCarveWptr st reqBytes).toNat - st.hdr.s_cur.toNat) =
      ffiCarveWptr st reqBytes := by
    apply BitVec.eq_of_toNat_eq
    have hwlt := (ffiCarveWptr st reqBytes).isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hadd2 : ffiCarveWptr st reqBytes + BitVec.ofNat 64 (ffiCarveWcap reqBytes) =
      ffiCarveWend st.hdr.s_end := by
    unfold ffiCarveWptr
    bv_omega
  exact ⟨hwcapLo, hwcapMod, hwcapLt, hwptrNat, hcurLeWptr, hwptrNz, hwptrMod, hadd1, hadd2⟩

end LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

/-! ## 1. Top-Down `s_end` Carve & Reclaim Framing Theorems -/

public theorem ffiCarveWcap_bv_eq {reqBytes : BitVec 64} (hhi : reqBytes.toNat ≤ 2 ^ 64 - 8) :
    ((reqBytes + 7#64) &&& 0xfffffffffffffff8#64) = BitVec.ofNat 64 (ffiCarveWcap reqBytes) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and_not7_toNat, BitVec.toNat_add, show (7#64 : BitVec 64).toNat = 7 from rfl,
    Nat.mod_eq_of_lt (by omega : reqBytes.toNat + 7 < 2 ^ 64)]
  unfold ffiCarveWcap align8
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Separation-logic framing theorem (split): carving `[wptr, wend)` from the top of `rtC0Inv`'s
bump arena splits `region st.hdr.s_cur st.rem` cleanly into the reduced bump arena
`region stCarved.hdr.s_cur stCarved.rem`, the disjoint carved workspace `region wptr wcap`,
and the trailing `< 8`-byte alignment pad `region wend tailPad`. -/
public theorem rtC0Inv_carve_top_split {st : RtC0State} {reqBytes : BitVec 64}
    (hok : ffiCarveOk st reqBytes) :
    let wend := ffiCarveWend st.hdr.s_end
    let wcap := ffiCarveWcap reqBytes
    let wptr := ffiCarveWptr st reqBytes
    let hle : st.hdr.s_cur.toNat ≤ wptr.toNat := (ffiCarveWptr_props hok).2.2.2.2.1
    let stCarved := st.withEnd wptr hle
    let tailPad := st.hdr.s_end.toNat - wend.toNat
    region st.hdr.s_cur st.rem =
      (region stCarved.hdr.s_cur stCarved.rem ⋆
        region wptr wcap ⋆
        region wend tailPad) ∧
    stCarved.rem + wcap + tailPad = st.rem ∧
    stCarved.PreservesMetaExceptEnd st := by
  have hp := ffiCarveWptr_props hok
  have hwp := ffiCarveWend_props st.hdr.s_end
  rcases hp with ⟨_, _, _, hwptrNat, hcurLeWptr, _, _, hadd1, hadd2⟩
  have hwendLe := hwp.1
  have hendLt := st.hdr.s_end.isLt
  have hcurLeWend := hok.2.2.1
  have hwcapLeDiff := hok.2.2.2
  have hremEq : st.rem =
      (st.withEnd (ffiCarveWptr st reqBytes) hcurLeWptr).rem +
        (ffiCarveWcap reqBytes + (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat)) := by
    simp only [RtC0State.rem, RtC0State.withEnd]
    omega
  have hsplit1 : region st.hdr.s_cur st.rem =
      (region st.hdr.s_cur (st.withEnd (ffiCarveWptr st reqBytes) hcurLeWptr).rem ⋆
        region (ffiCarveWptr st reqBytes)
          (ffiCarveWcap reqBytes + (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat))) := by
    conv => lhs; rw [hremEq]
    rw [region_split (by simp only [RtC0State.rem, RtC0State.withEnd]; omega)]
    simp only [RtC0State.rem, RtC0State.withEnd]
    rw [hadd1]
  have hsplit2 :
      region (ffiCarveWptr st reqBytes)
        (ffiCarveWcap reqBytes + (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat)) =
      (region (ffiCarveWptr st reqBytes) (ffiCarveWcap reqBytes) ⋆
        region (ffiCarveWend st.hdr.s_end)
          (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat)) := by
    rw [region_split (by omega), hadd2]
  refine ⟨?_, ?_, st.withEnd_preservesMetaExceptEnd _ hcurLeWptr⟩
  · rw [hsplit1, hsplit2, ← sep_assoc]
    rfl
  · simp only [RtC0State.rem, RtC0State.withEnd]; omega

/-- Separation-logic framing theorem (reclaim): after arbitrary allocations inside `[cur, wptr)`
producing `stMid` with `stMid.hdr.s_end = wptr`, restoring `s_end := savedEnd` merges the carved
workspace `region wptr wcap` and alignment pad `region wend tailPad` back into `stMid`'s bump
arena with 100% reclaim and restores `PreservesMeta st`. -/
public theorem rtC0Inv_restore_top_merge {st stMid : RtC0State}
    {wptr wend savedEnd : BitVec 64} {wcap tailPad : Nat}
    (hMidEnd : stMid.hdr.s_end = wptr)
    (hadd1 : wptr + BitVec.ofNat 64 wcap = wend)
    (hnat1 : wptr.toNat + wcap = wend.toNat)
    (hnat2 : wend.toNat + tailPad = savedEnd.toNat) :
    let hle : stMid.hdr.s_cur.toNat ≤ savedEnd.toNat := by
      have := stMid.curLeEnd; rw [hMidEnd] at this; omega
    let stRestored := stMid.withEnd savedEnd hle
    (region stMid.hdr.s_cur stMid.rem ⋆ region wptr wcap ⋆ region wend tailPad) =
      region stRestored.hdr.s_cur stRestored.rem ∧
    stRestored.rem = stMid.rem + wcap + tailPad ∧
    (stMid.PreservesMetaExceptEnd st → savedEnd = st.hdr.s_end →
      stRestored.PreservesMeta st) := by
  have hcurLeWptr : stMid.hdr.s_cur.toNat ≤ wptr.toNat := hMidEnd ▸ stMid.curLeEnd
  have hcurLeSaved : stMid.hdr.s_cur.toNat ≤ savedEnd.toNat := by omega
  have hsavedLt := savedEnd.isLt
  have hptr1 : stMid.hdr.s_cur + BitVec.ofNat 64 stMid.rem = wptr := by
    apply BitVec.eq_of_toNat_eq
    have hwlt := wptr.isLt
    simp only [RtC0State.rem, hMidEnd]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hm1 : (region wptr wcap ⋆ region wend tailPad) = region wptr (wcap + tailPad) := by
    rw [← hadd1]
    exact region_merge_eq rfl (by omega)
  have hm2 : (region stMid.hdr.s_cur stMid.rem ⋆ region wptr (wcap + tailPad)) =
      region stMid.hdr.s_cur (stMid.rem + (wcap + tailPad)) := by
    rw [← hptr1]
    exact region_merge_eq rfl (by simp only [RtC0State.rem, hMidEnd]; omega)
  have hremEq : (stMid.withEnd savedEnd hcurLeSaved).rem = stMid.rem + wcap + tailPad := by
    simp only [RtC0State.rem, RtC0State.withEnd, hMidEnd]; omega
  refine ⟨?_, hremEq, fun hmeta hsaved => ?_⟩
  · rw [sep_assoc, hm1, hm2]
    congr 1
    rw [hremEq, Nat.add_assoc]
  · exact RtC0State.preservesMeta_of_exceptEnd
      (hmeta.trans (stMid.withEnd_preservesMetaExceptEnd savedEnd hcurLeSaved))
      hsaved

/-! ## 2. Canonical `FfiRes.ok`, `MPZ`, and Byte ↔ 64-bit Limb Separation Bridges -/

public theorem mkFfiResOkObj_canon {p val : BitVec 64} (hp0 : p ≠ 0#64) (hp8 : p.toNat % 8 = 0) :
    FfiResOkCanon (mkFfiResOkObj p val) val :=
  ⟨hp0, hp8, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mkFfiResOkObj_header (p val : BitVec 64) :
    (mkFfiResOkObj p val).header = ffiResOkHeader := by
  dsimp only [mkFfiResOkObj, LcnfObj.header]; decide

public theorem lcnfObjMem_mkFfiResOkObj (p val : BitVec 64) :
    lcnfObjMem (mkFfiResOkObj p val) =
      (cell64 p ffiResOkHeader ⋆ cell64 (p + 8#64) val) := by
  unfold lcnfObjMem
  simp only [mkFfiResOkObj, closureTag, arrayTag, sarrayTag, stringTag, mpzTag,
    show (0 : Nat) ≠ 245 by decide, show (0 : Nat) ≠ 246 by decide,
    show (0 : Nat) ≠ 248 by decide, show (0 : Nat) ≠ 249 by decide,
    show (0 : Nat) ≠ 250 by decide, ↓reduceIte,
    List.length_singleton, List.length_nil, Nat.mul_one, Nat.add_zero, Nat.sub_self,
    array64_cons, array64_nil, bytes_nil_eq, region_zero, sep_emp]
  rw [← mkFfiResOkObj_header p val]
  rfl

private theorem mkMpzNatObj_header (p : BitVec 64) (limbs : List (BitVec 64)) :
    (mkMpzNatObj p limbs).header = mpzHeaderWord := by
  dsimp only [mkMpzNatObj, LcnfObj.header]; decide

public theorem lcnfObjMem_mkMpzNatObj (p : BitVec 64) (limbs : List (BitVec 64)) :
    lcnfObjMem (mkMpzNatObj p limbs) =
      (cell64 p mpzHeaderWord ⋆
        cell64 (p + 8#64) (BitVec.ofNat 64 limbs.length ||| (BitVec.ofNat 64 limbs.length <<< 32)) ⋆
        array64 (p + 16#64) limbs) := by
  unfold lcnfObjMem
  simp only [mkMpzNatObj, LcnfObj.mpzMeta, mpzTag, closureTag, arrayTag, sarrayTag, stringTag,
    show (250 : Nat) ≠ 245 by decide, show (250 : Nat) ≠ 246 by decide,
    show (250 : Nat) ≠ 248 by decide, show (250 : Nat) ≠ 249 by decide, ↓reduceIte]
  rw [← mkMpzNatObj_header p limbs]
  rfl

private theorem intToBytes_nat_eq_natToBytesLE : ∀ (k n : Nat),
    Int.toBytes k (n : Int) = natToBytesLE k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [Int.toBytes, natToBytesLE]
    have hdiv : (n : Int) / 256 = ((n / 256 : Nat) : Int) := by omega
    rw [hdiv, intToBytes_nat_eq_natToBytesLE k (n / 256)]
    rfl

private theorem bytesToNatLE_intToBytes8 (v : BitVec 64) :
    bytesToNatLE (Int.toBytes 8 (v.toNat : Int)) = v.toNat := by
  rw [intToBytes_nat_eq_natToBytesLE, bytesToNatLE_natToBytesLE,
    show 2 ^ (8 * 8) = 2 ^ 64 from rfl, Nat.mod_eq_of_lt v.isLt]

private theorem bytesToNatLE_bytesN8 (xs : List (BitVec 64)) :
    bytesToNatLE (bytesN 8 xs) = limbsVal xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hcons : bytesN 8 (x :: xs) = Int.toBytes 8 (x.toNat : Int) ++ bytesN 8 xs := rfl
    rw [hcons, bytesToNatLE_append, Int.toBytes_length, bytesToNatLE_intToBytes8,
      limbsVal_cons, show 2 ^ (8 * 8) = 2 ^ 64 from rfl, ih]

public theorem array64_eq_bytesN8 (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesN 8 xs) := by
  rw [array64_eq_word8Array, word8Array_eq a xs h]
  rfl

private theorem bytesToLimbs64_length (k : Nat) (bs : List UInt8) :
    (bytesToLimbs64 k bs).length = k := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => simp [bytesToLimbs64, ih]

private theorem bytesN8_bytesToLimbs64 : ∀ (k : Nat) (bs : List UInt8),
    bs.length = 8 * k → bytesN 8 (bytesToLimbs64 k bs) = bs
  | 0, bs, hlen => by
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have htakeLen : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlt64 : bytesToNatLE (bs.take 8) < 2 ^ 64 := by
      have h := bytesToNatLE_lt (bs.take 8)
      rwa [htakeLen] at h
    have hnat : natToBytesLE 8 (bytesToNatLE (bs.take 8)) = bs.take 8 := by
      have h := natToBytesLE_bytesToNatLE (bs.take 8)
      rwa [htakeLen] at h
    have hhead : Int.toBytes 8 (BitVec.ofNat 64 (bytesToNatLE (bs.take 8))).toNat = bs.take 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, intToBytes_nat_eq_natToBytesLE, hnat]
    have hdropLen : (bs.drop 8).length = 8 * k := by simp; omega
    have hcons : bytesN 8 (bytesToLimbs64 (k + 1) bs) =
        Int.toBytes 8 (BitVec.ofNat 64 (bytesToNatLE (bs.take 8))).toNat ++
        bytesN 8 (bytesToLimbs64 k (bs.drop 8)) := rfl
    rw [hcons, hhead, bytesN8_bytesToLimbs64 k (bs.drop 8) hdropLen, List.take_append_drop]

/-- Convert any `8 * k`-byte `bytes a bs` slice directly into `array64 a limbs` with exact value
preservation (`limbsVal limbs = bytesToNatLE bs`). -/
public theorem bytes_eq_array64_of_len_mul8 {a : BitVec 64} {bs : List UInt8} {k : Nat}
    (hlen : bs.length = 8 * k) (hfit : 8 * k ≤ 2 ^ 64) :
    let limbs := bytesToLimbs64 k bs
    limbs.length = k ∧
    bytesN 8 limbs = bs ∧
    limbsVal limbs = bytesToNatLE bs ∧
    bytes a bs = array64 a limbs := by
  have hlenL := bytesToLimbs64_length k bs
  have hbn := bytesN8_bytesToLimbs64 k bs hlen
  have hval : limbsVal (bytesToLimbs64 k bs) = bytesToNatLE bs := by
    rw [← bytesToNatLE_bytesN8, hbn]
  have harr : bytes a bs = array64 a (bytesToLimbs64 k bs) := by
    rw [array64_eq_bytesN8 a _ (by rw [hlenL]; exact hfit), hbn]
  exact ⟨hlenL, hbn, hval, harr⟩

/-- For any canonical `MPZ` encoding `natOfBytesS bs`, `8 ≤ bs.length`, `limbs.length = bs.length /
8 + 1`, and its raw byte representation is `bs ++ [1] ++ pad0` verbatim. -/
public theorem mpzNatCanon_natOfBytesS_bytesN8 {obj : LcnfObj} {bs : List UInt8}
    (h : RtMpzNatCanon obj (natOfBytesS bs)) :
    8 ≤ bs.length ∧
    obj.limbs.length = natSLimbCount bs.length ∧
    bytesN 8 obj.limbs =
      bs ++ [1] ++ List.replicate (8 * obj.limbs.length - bs.length - 1) 0 := by
  rcases h with ⟨_, _, _, _, h1, _, hlast, hval, hge63⟩
  have hge8 : 8 ≤ bs.length := by
    exact Nat.le_of_not_lt fun hlt =>
      Nat.not_lt_of_ge hge63 (natOfBytesS_lt_2p63 (by omega))
  have hne : obj.limbs ≠ [] := fun he => by simp [he] at h1
  have hlog : (limbsVal obj.limbs).log2 = 8 * bs.length := by rw [hval, natOfBytesS_log2]
  have hlb : 2 ^ (64 * (obj.limbs.length - 1)) ≤ limbsVal obj.limbs := by
    rw [list_getLast!_eq_getLast _ hne] at hlast
    exact limbsVal_ge_pow_of_nonzero_last hne hlast
  have hub : limbsVal obj.limbs < 2 ^ (64 * obj.limbs.length) := limbsVal_lt_pow obj.limbs
  have hpos : limbsVal obj.limbs ≠ 0 := by rw [hval]; exact Nat.ne_of_gt (natOfBytesS_pos bs)
  have hloLog : 64 * (obj.limbs.length - 1) ≤ (limbsVal obj.limbs).log2 :=
    (Nat.le_log2 hpos).mpr hlb
  have hhiLog : (limbsVal obj.limbs).log2 < 64 * obj.limbs.length :=
    (Nat.log2_lt hpos).mpr hub
  have hlimbsLen : obj.limbs.length = natSLimbCount bs.length := by unfold natSLimbCount; omega
  have hpadLen : (bs ++ [1] ++ List.replicate (8 * obj.limbs.length - bs.length - 1) 0).length =
      (bytesN 8 obj.limbs).length := by
    rw [bytesN_length]
    simp [hlimbsLen, natSLimbCount]
    omega
  have hpadVal :
      bytesToNatLE (bs ++ [1] ++ List.replicate (8 * obj.limbs.length - bs.length - 1) 0) =
      bytesToNatLE (bytesN 8 obj.limbs) := by
    rw [bytesToNatLE_append, bytesToNatLE_replicate_zero, Nat.mul_zero, Nat.add_zero,
      ← natOfBytesS_eq_bytesToNatLE_snoc, bytesToNatLE_bytesN8, hval]
  exact ⟨hge8, hlimbsLen, bytesToNatLE_inj hpadLen.symm hpadVal.symm⟩

/-- Zero-copy separation-logic split for boxed sentineled `Nat` (`L ≥ 8`):
`array64 (obj.addr + 16#64) obj.limbs` splits directly into `bytes (obj.addr + 16#64) bs`
framed against the trailing sentinel + zero-padding bytes. -/
public theorem mpzNatCanon_natOfBytesS_split {obj : LcnfObj} {bs : List UInt8}
    (h : RtMpzNatCanon obj (natOfBytesS bs)) :
    array64 (obj.addr + 16#64) obj.limbs =
      (bytes (obj.addr + 16#64) bs ⋆
        bytes (obj.addr + 16#64 + BitVec.ofNat 64 bs.length)
          ([1] ++ List.replicate (8 * obj.limbs.length - bs.length - 1) 0)) := by
  have hfit : 8 * obj.limbs.length ≤ 2 ^ 64 := by
    have hmax := h.2.2.2.2.2.1
    unfold ffiMpzMaxLimbs at hmax; omega
  have hbn := (mpzNatCanon_natOfBytesS_bytesN8 h).2.2
  rw [array64_eq_bytesN8 _ _ hfit, hbn, List.append_assoc]
  have hlen :
      bs.length +
        ([1] ++ List.replicate (8 * obj.limbs.length - bs.length - 1) (0 : UInt8)).length =
      8 * obj.limbs.length := by
    have hl := congrArg List.length hbn
    rw [bytesN_length, List.length_append, List.length_append] at hl
    rw [List.length_append]
    omega
  exact bytes_append (obj.addr + 16#64) bs _ (by rw [hlen]; exact hfit)

/-- Staged `rt->scratch[0]` separation-logic split for small sentineled `Nat` (`L ≤ 7`):
`cell64 scr (BitVec.ofNat 64 (natOfBytesS bs))` splits directly into `bytes scr bs` framed
against `[1] ++ 0^(7 - L)`. -/
public theorem taggedNat_natOfBytesS_cell64_split (scr : BitVec 64) {bs : List UInt8}
    (hle : bs.length ≤ 7) :
    cell64 scr (BitVec.ofNat 64 (natOfBytesS bs)) =
      (bytes scr bs ⋆
        bytes (scr + BitVec.ofNat 64 bs.length) ([1] ++ List.replicate (7 - bs.length) 0)) := by
  have hlt64 : natOfBytesS bs < 2 ^ 64 :=
    Nat.lt_trans (natOfBytesS_lt_2p63 hle) (by decide)
  have h1 : cell64 scr (BitVec.ofNat 64 (natOfBytesS bs)) =
      bytes scr (Int.toBytes 8 ((BitVec.ofNat 64 (natOfBytesS bs)).toNat : Int)) := by
    rw [cell64_eq_word8]
    rfl
  have hbytesEq : Int.toBytes 8 ((BitVec.ofNat 64 (natOfBytesS bs)).toNat : Int) =
      bs ++ ([1] ++ List.replicate (7 - bs.length) 0) := by
    apply bytesToNatLE_inj
    · rw [Int.toBytes_length]; simp; omega
    · rw [bytesToNatLE_intToBytes8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
        ← List.append_assoc, bytesToNatLE_append, bytesToNatLE_replicate_zero,
        Nat.mul_zero, Nat.add_zero, ← natOfBytesS_eq_bytesToNatLE_snoc]
  rw [h1, hbytesEq]
  exact bytes_append scr bs _ (by simp; omega)

/-- Characterization of `sentinelByteIdx` on the top limb of a canonical `MPZ`. -/
public theorem sentinelByteIdx_mpz_spec {obj : LcnfObj} {n : Nat}
    (h : RtMpzNatCanon obj n) :
    let top := obj.limbs.getLast!
    let k := sentinelByteIdx top
    (k < 8 ↔ ∃ bs : List UInt8, bytesOfNatS n = some bs) ∧
    (∀ bs : List UInt8, bytesOfNatS n = some bs →
      k < 8 ∧ 8 * (obj.limbs.length - 1) + k = bs.length) := by
  rcases h with ⟨_, _, _, _, h1, _, hlast, hval, hge63⟩
  have hne : obj.limbs ≠ [] := fun he => by simp [he] at h1
  have hlast' : obj.limbs.getLast hne ≠ 0#64 := by rwa [← list_getLast!_eq_getLast _ hne]
  have hlogEq := limbsVal_log2 hne hlast'
  rw [hval] at hlogEq
  have hclz : (obj.limbs.getLast hne).clz.toNat =
      64 - ((obj.limbs.getLast hne).toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]
    simp [hlast']
  have htopNz : (obj.limbs.getLast hne).toNat ≠ 0 := fun h0 =>
    hlast' (BitVec.eq_of_toNat_eq h0)
  have htopLogLt : (obj.limbs.getLast hne).toNat.log2 < 64 :=
    (Nat.log2_lt htopNz).mpr (obj.limbs.getLast hne).isLt
  have hnLog : n.log2 = 64 * (obj.limbs.length - 1) + (obj.limbs.getLast hne).toNat.log2 := by
    rw [hlogEq, hclz]; omega
  have htopEq : obj.limbs.getLast! = obj.limbs.getLast hne := list_getLast!_eq_getLast _ hne
  have hposN : 0 < n := by omega
  have hmodIff : (obj.limbs.getLast hne).toNat.log2 % 8 = 0 ↔ n.log2 % 8 = 0 := by rw [hnLog]; omega
  constructor
  · constructor
    · intro hk
      dsimp only [sentinelByteIdx] at hk
      rw [htopEq, ite_eq_right hlast'] at hk
      split at hk
      · rename_i hmodTop
        have hmodN : n.log2 % 8 = 0 := hmodIff.mp hmodTop
        exact ⟨natToBytesLE (n.log2 / 8) n, by simp [bytesOfNatS, hposN, hmodN]⟩
      · omega
    · rintro ⟨bs, hbs⟩
      unfold bytesOfNatS at hbs
      split at hbs
      · rename_i hc
        have hmodTop : (obj.limbs.getLast hne).toNat.log2 % 8 = 0 := hmodIff.mpr hc.2
        dsimp only [sentinelByteIdx]
        rw [htopEq, ite_eq_right hlast', ite_eq_left hmodTop]
        omega
      · nomatch hbs
  · intro bs hbs
    unfold bytesOfNatS at hbs
    split at hbs
    · rename_i hc
      have hmodTop : (obj.limbs.getLast hne).toNat.log2 % 8 = 0 := hmodIff.mpr hc.2
      have hbsEq := Option.some.inj hbs
      have hbsLen : bs.length = n.log2 / 8 := by rw [← hbsEq, natToBytesLE_length]
      dsimp only [sentinelByteIdx]
      rw [htopEq, ite_eq_right hlast', ite_eq_left hmodTop]
      exact ⟨by omega, by rw [hbsLen, hnLog]; omega⟩
    · nomatch hbs

/-! ## 3. Shared Non-WP FFI Framing Helpers (for Wave 2 `L5`/`L6`) -/

private theorem rtC0Inv_store_s_end {rt : BitVec 64} {st : RtC0State} (newEnd : BitVec 64)
    (hle : st.hdr.s_cur.toNat ≤ newEnd.toNat) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (rtC0Inv rt st ⋆ R) m) :
    storeOk m i64 (rt + 33560) ∧
      (array64 rt st.extraArgs ⋆
        array64 (rt + BitVec.ofNat 64 rtGlobalsOff) st.globals ⋆
        array64 (rt + 33024#64) st.freeList ⋆
        LcnfC0Rt.At rt (st.withEnd newEnd hle).hdr ⋆
        array64 st.hdr.s_work st.workBuf ⋆
        smallPoolsAt st.freeList st.smallPools rtNumClasses ⋆
        largeFreeList st.hdr.s_large_free st.largeNodes ⋆
        region st.hdr.s_cur st.rem ⋆ R) (storeMem m i64 (rt + 33560) newEnd) := by
  have h1 := LcnfC0Rt.store_s_end newEnd (RtCommon.rtC0Inv_hdr_focus hm)
  exact ⟨h1.1, by fperm h1.2⟩

public theorem region_to_2cells_rem_ffi {p : BitVec 64} {bytes : Nat} (hge : 16 ≤ bytes)
    (hfit : bytes ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p bytes ⋆ R) m) :
    ∃ w0 w1 : BitVec 64,
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ region (p + 16#64) (bytes - 16) ⋆ R) m := by
  have h8 : 8 ≤ bytes := Nat.le_trans (by decide) hge
  have h16 : 8 + (bytes - 16) = bytes - 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ← Nat.sub_sub,
      Nat.add_sub_of_le (Nat.le_sub_of_add_le hge)]
  rw [← region_merge_eq (a := p) (n1 := 8) (n2 := bytes - 8) (Nat.add_sub_of_le h8) hfit,
      ← region_merge_eq (a := p + 8#64) (n1 := 8) (n2 := bytes - 16) h16
        (Nat.le_trans (Nat.sub_le _ _) hfit)] at hm
  obtain ⟨m1, mR, rfl, hdR, h1, hR⟩ := sep_iff.mp hm
  obtain ⟨m1a, m1b, rfl, hd1, h1a, h1b⟩ := sep_iff.mp h1
  obtain ⟨m2a, m2b, rfl, hd2, h2a, h2b⟩ := sep_iff.mp h1b
  obtain ⟨w0, hw0⟩ := region_to_cell64 h1a
  obtain ⟨w1, hw1⟩ := region_to_cell64 h2a
  rw [BitVec.add_assoc] at h2b
  exact ⟨w0, w1, sep_iff.mpr ⟨m1a.union (m2a.union m2b), mR, rfl, hdR,
    by rw [sep_assoc]; exact sep_iff.mpr ⟨m1a, m2a.union m2b, rfl, hd1, hw0,
      sep_iff.mpr ⟨m2a, m2b, rfl, hd2, hw1, h2b⟩⟩, hR⟩⟩

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
