/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi.Base
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Containers
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared Separation & Scratch-Carve Helpers for `FfiPilot` (`Runtime.Proofs.Lib.FfiPilot`)

ByteArray payload shell (`baObjShell`, `baObj_payload_split/merge`), tagged `rt->scratch[0]`
staging (`taggedScrTail`, `tagged_array64_split/merge`), MPZ heap shell (`mpzHeapShell`,
`mpz_heap_split/merge`), XOR scratch restoration, and carve-reclaim arithmetic helpers moved
out of `LcnfC0FfiPilotProof0.lean` for Wave 2 (`L6`).

Zero legacy `LcnfC0*Proof/Spec` imports, zero `public section`, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Ffi

public theorem bv64_sub_max_lt_iff (a b : BitVec 64) :
    (0xffffffffffffffff#64 - b).toNat < a.toNat ↔ 2 ^ 64 ≤ b.toNat + a.toNat := by
  rw [BitVec.toNat_sub]
  have hb : b.toNat ≤ 2 ^ 64 - 1 := Nat.le_pred_of_lt b.isLt
  have h1 : ((2 ^ 64 - b.toNat) + (0xffffffffffffffff#64 : BitVec 64).toNat) % 2 ^ 64 =
      2 ^ 64 - 1 - b.toNat := by
    rw [show (0xffffffffffffffff#64 : BitVec 64).toNat = 2 ^ 64 - 1 from by decide]
    omega
  rw [h1]
  omega

public theorem bv8_xor_u8_eq (b : UInt8) (k : BitVec 64) :
    UInt8.ofNat
      (((BitVec.setWidth 64 (BitVec.ofNat 8 b.toNat) ^^^ (k &&& 255#64)).setWidth 8).toNat) =
      b ^^^ UInt8.ofNat k.toNat := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toBitVec_xor, BitVec.toNat_xor, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_and]
  have hb : b.toNat < 256 := b.toNat_lt
  have hbv : b.toBitVec.toNat = b.toNat := rfl
  have hmod : (b.toNat ^^^ k.toNat % 2 ^ 8) % 2 ^ 8 = b.toNat ^^^ k.toNat % 2 ^ 8 :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hb (Nat.mod_lt k.toNat (by decide)))
  have hU : (UInt8.ofNat k.toNat).toBitVec.toNat = k.toNat % 256 := UInt8.toNat_ofNat
  rw [hbv, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)),
    show (255 : Nat) % 2 ^ 64 = 255 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 8,
    show ∀ n : Nat, (UInt8.ofNat n).toBitVec.toNat = n % 256 from fun _ => UInt8.toNat_ofNat,
    hmod, show (2 ^ 8 : Nat) = 256 from rfl]
  have hxorLt : b.toNat ^^^ k.toNat % 256 < 256 :=
    Nat.xor_lt_two_pow (n := 8) hb (Nat.mod_lt k.toNat (by decide))
  rw [Nat.mod_eq_of_lt hxorLt, hU]

@[expose] public def baObjShell (baObj : LcnfObj) : Mem 64 → Prop :=
  cell64 baObj.addr baObj.header ⋆
  cell64 (baObj.addr + 8#64) (BitVec.ofNat 64 baObj.arrSize) ⋆
  cell64 (baObj.addr + 16#64) (BitVec.ofNat 64 baObj.cap) ⋆
  region (baObj.addr + BitVec.ofNat 64 (24 + baObj.scalarData.length))
    (baObj.totalBytes - (24 + baObj.scalarData.length))

public theorem baObj_eq_fc {o : LcnfObj} (hc : BaCanon o) :
    lcnfObjMem o = (bytes (o.addr + 24#64) o.scalarData ⋆ baObjShell o) := by
  rw [lcnfObjMem_sarray_eq hc.2.2.2.2.2.1]; dsimp only [baObjShell]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

public theorem baObj_payload_split {baObj : LcnfObj} (hc : BaCanon baObj)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (lcnfObjMem baObj ⋆ R) m) :
    (bytes (baObj.addr + 24#64) baObj.scalarData ⋆ (baObjShell baObj ⋆ R)) m := by
  rw [baObj_eq_fc hc] at hm; exact sep_ac hm

public theorem baObj_payload_merge {baObj : LcnfObj} (hc : BaCanon baObj)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes (baObj.addr + 24#64) baObj.scalarData ⋆ (baObjShell baObj ⋆ R)) m) :
    (lcnfObjMem baObj ⋆ R) m := by
  rw [baObj_eq_fc hc]; exact sep_ac hm

@[expose] public def taggedScrTail (scr : BitVec 64) (bs : List UInt8)
    (tl : List (BitVec 64)) : Mem 64 → Prop :=
  bytes (scr + BitVec.ofNat 64 bs.length) ([1] ++ List.replicate (7 - bs.length) 0) ⋆
  array64 (scr + 8#64) tl

public theorem tagged_eq_fc {scr : BitVec 64} {bs : List UInt8} {tl : List (BitVec 64)}
    (hle7 : bs.length ≤ 7) :
    array64 scr (BitVec.ofNat 64 (natOfBytesS bs) :: tl) =
      (bytes scr bs ⋆ taggedScrTail scr bs tl) := by
  rw [array64_cons, taggedNat_natOfBytesS_cell64_split scr hle7]
  dsimp only [taggedScrTail]; funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

public theorem tagged_array64_split {scr : BitVec 64} {bs : List UInt8} {tl : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hle7 : bs.length ≤ 7)
    (hm : (array64 scr (BitVec.ofNat 64 (natOfBytesS bs) :: tl) ⋆ R) m) :
    (bytes scr bs ⋆ (taggedScrTail scr bs tl ⋆ R)) m := by
  rw [tagged_eq_fc hle7] at hm; exact sep_ac hm

public theorem tagged_array64_merge {scr : BitVec 64} {bs : List UInt8} {tl : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hle7 : bs.length ≤ 7)
    (hm : (bytes scr bs ⋆ (taggedScrTail scr bs tl ⋆ R)) m) :
    (array64 scr (BitVec.ofNat 64 (natOfBytesS bs) :: tl) ⋆ R) m := by
  rw [tagged_eq_fc hle7]; exact sep_ac hm

@[expose] public def mpzHeapShell (objs : List LcnfObj) (idx : Nat) (a : BitVec 64)
    (obj : LcnfObj) (bs : List UInt8) : Mem 64 → Prop :=
  bytes (a + 16#64 + BitVec.ofNat 64 bs.length)
    ([1] ++ List.replicate (8 * obj.limbs.length - bs.length - 1) 0) ⋆
  cell64 a obj.header ⋆ cell64 (a + 8#64) obj.mpzMeta ⋆
  lcnfHeap (objs.take idx) ⋆ lcnfHeap (objs.drop (idx + 1))

public theorem mpz_eq_fc {objs : List LcnfObj} {idx : Nat} (hi : idx < objs.length)
    {obj : LcnfObj} {bs : List UInt8} {a : BitVec 64}
    (hobj : objs[idx] = obj) (haddr : obj.addr = a)
    (hcanon : RtMpzNatCanon obj (natOfBytesS bs)) :
    lcnfHeap objs = (bytes (a + 16#64) bs ⋆ mpzHeapShell objs idx a obj bs) := by
  rw [lcnfHeap_focus objs hi, hobj, lcnfObjMem_mpz_eq hcanon.2.1,
    mpzNatCanon_natOfBytesS_split (obj := obj) hcanon, haddr]
  dsimp only [mpzHeapShell]; funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

public theorem mpz_heap_split {objs : List LcnfObj} {idx : Nat} (hi : idx < objs.length)
    {obj : LcnfObj} {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hobj : objs[idx] = obj) (haddr : obj.addr = a)
    (hcanon : RtMpzNatCanon obj (natOfBytesS bs))
    (hm : (lcnfHeap objs ⋆ R) m) :
    (bytes (a + 16#64) bs ⋆ (mpzHeapShell objs idx a obj bs ⋆ R)) m := by
  rw [mpz_eq_fc hi hobj haddr hcanon] at hm; exact sep_ac hm

public theorem mpz_heap_merge {objs : List LcnfObj} {idx : Nat} (hi : idx < objs.length)
    {obj : LcnfObj} {bs : List UInt8} {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hobj : objs[idx] = obj) (haddr : obj.addr = a)
    (hcanon : RtMpzNatCanon obj (natOfBytesS bs))
    (hm : (bytes (a + 16#64) bs ⋆ (mpzHeapShell objs idx a obj bs ⋆ R)) m) :
    (lcnfHeap objs ⋆ R) m := by
  rw [mpz_eq_fc hi hobj haddr hcanon]; exact sep_ac hm

public theorem restore_xor_scratch_region {wptr : BitVec 64} {len wcap : Nat}
    {outData : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : outData.length = len) (hle : len ≤ wcap) (hfit : wcap ≤ 2 ^ 64)
    (hm : (bytes wptr outData ⋆
      region (wptr + BitVec.ofNat 64 len) (wcap - len) ⋆ R) m) :
    (region wptr wcap ⋆ R) m := by
  rw [show wcap = len + (wcap - len) by omega, region_split (by omega)]
  framecalc [-FC.region_open]

public theorem bytesOfNatS_len_le {val : Nat} {bs : List UInt8} {a : BitVec 64}
    {objs : List LcnfObj} (hrep : RtNatRep a val objs) (hbs : bytesOfNatS val = some bs) :
    bs.length ≤ ffiNatMaxBytes := by
  have hnat : natOfBytesS bs = val := natOfBytesS_of_bytesOfNatS hbs
  by_cases hsmall : val < 2 ^ 63
  · have := (natOfBytesS_lt_2p63_iff bs).mp (by rwa [hnat])
    unfold ffiNatMaxBytes; omega
  · rw [RtNatRep, ite_eq_right hsmall] at hrep
    rcases hrep with ⟨_, obj, _, _, hcanon⟩
    rw [← hnat] at hcanon
    have hlimbs := (mpzNatCanon_natOfBytesS_bytesN8 hcanon).2.1
    have hmax := hcanon.2.2.2.2.2.1
    unfold ffiMpzMaxLimbs at hmax
    unfold natSLimbCount at hlimbs
    unfold ffiNatMaxBytes
    omega

public theorem ffiCarve_wend_add_tail (st : RtC0State) :
    (ffiCarveWend st.hdr.s_end).toNat +
      (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat) =
      st.hdr.s_end.toNat := by
  have := (ffiCarveWend_props st.hdr.s_end).1; omega

public theorem ffiCarve_wptr_add_wcap {st : RtC0State} {req : BitVec 64}
    (hok : ffiCarveOk st req) :
    (ffiCarveWptr st req).toNat + ffiCarveWcap req = (ffiCarveWend st.hdr.s_end).toNat := by
  have h1 := (ffiCarveWptr_props hok).2.2.2.1
  have h2 := Nat.le_trans hok.2.2.2 (Nat.sub_le _ _)
  omega

public theorem ffiCarve_rem_reclaim {st : RtC0State} {req : BitVec 64}
    (hok : ffiCarveOk st req) :
    (st.withEnd (ffiCarveWptr st req) (ffiCarveWptr_props hok).2.2.2.2.1).rem +
      ffiCarveWcap req + (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat) =
      st.rem := by
  change (ffiCarveWptr st req).toNat - st.hdr.s_cur.toNat +
      ffiCarveWcap req + (st.hdr.s_end.toNat - (ffiCarveWend st.hdr.s_end).toNat) =
    st.hdr.s_end.toNat - st.hdr.s_cur.toNat
  have h1 := ffiCarve_wptr_add_wcap hok
  have h2 := ffiCarve_wend_add_tail st
  have h3 := (ffiCarveWptr_props hok).2.2.2.2.1
  omega

end LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
