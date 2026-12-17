/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.EmitLemmasBase
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.FastInterp.WordDescrLemmas
import LeanQbe.T.FastInterp.WordBitLemmas
import LeanQbe.T.FastInterp.OpSimLemmas
import LeanQbe.T.FastInterp.AVMFrameLemmas

/-!
# Shift, Rotate, and Bit-Count Emission Soundness (`EmitLemmasShift`)

Proves per-opcode emission soundness:
* `emitOp_{shl,lshr,ashr,rotl,rotr}_sound` across `.bool` and `.bits n` (`n ∈ [0, 64]`).
* `emitOp_{bswap,clz,ctz,popcnt}_sound`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-! ## Pure-Kernel Arithmetic, Word, and Frame Micro-Kit -/

private theorem lt_of_add {a k b : Nat} (h : a + k ≤ b) (hk : 1 ≤ k := by decide) : a < b :=
  Nat.le_trans (Nat.add_le_add_left hk a) h

private theorem add_lt_of_add {a k m b : Nat} (h : a + m ≤ b) (hkm : k < m := by decide) :
    a + k < b :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkm a) h

private theorem add_le_of_add {a k m b : Nat} (h : a + m ≤ b) (hkm : k ≤ m := by decide) :
    a + k ≤ b :=
  Nat.le_trans (Nat.add_le_add_left hkm a) h

private theorem u16_eq_of_lt {k b : Nat} (hk : k < b) (h65 : b < 65536) :
    (UInt16.ofNat k).toNat = k :=
  u16_toNat_ofNat_lt (Nat.lt_trans hk h65)

private theorem fset_ne_lt {f : List UInt64} {s : Slot} {k a : Nat} (v : UInt64)
    (hs : a ≤ s.toNat) (hk : k < a) : (AVM.frameSet f s v)[k]? = f[k]? :=
  frameSet_getElem?_ne v (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hs))

private theorem fset_self_at {f : List UInt64} {s : Slot} {i n : Nat} (v : UInt64)
    (hsi : s.toNat = i) (hlen : f.length = n) (hi : i < n) :
    (AVM.frameSet f s v)[i]? = some v := by
  rw [← hsi]; exact frameSet_getElem?_self v (hlen.symm ▸ hsi.symm ▸ hi)

private theorem fg_self_eq {f : List UInt64} {s : Slot} {i n : Nat} (v : UInt64)
    (hsi : s.toNat = i) (hlen : f.length = n) (hi : i < n) :
    AVM.frameGet (AVM.frameSet f s v) s = v :=
  frameGet_frameSet_self v (hlen.symm ▸ hsi.symm ▸ hi)

private theorem fset_len {f : List UInt64} {s : Slot} {v : UInt64} {n : Nat}
    (h : f.length = n) : (AVM.frameSet f s v).length = n := by
  rw [frameSet_length, h]

private theorem ne_of_eq_lt {a b x y : Nat} (ha : a = x) (hb : b = y) (hxy : x < y) : a ≠ b :=
  ha ▸ hb ▸ Nat.ne_of_lt hxy

private theorem ne_of_eq_gt {a b x y : Nat} (ha : a = x) (hb : b = y) (hxy : y < x) : a ≠ b :=
  ha ▸ hb ▸ Nat.ne_of_gt hxy

private theorem add_imm1_le {a k m b c : Nat} (hc : c ≤ 1) (h : a + m ≤ b)
    (hkm : k + 1 ≤ m := by decide) : a + k + c ≤ b :=
  Nat.le_trans (Nat.add_le_add_left hc (a + k))
    (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hkm a) h)

private theorem u64_nat_ne_zero {n : Nat} (hpos : 0 < n) (hn64 : n ≤ 64) :
    (n.toUInt64 == 0) = false := by
  apply beq_false_of_ne; intro h
  have h1 := congrArg UInt64.toNat h
  rw [nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat', UInt64.toNat_zero,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn64 (by decide))] at h1
  exact Nat.ne_of_gt hpos h1

private theorem u64_mod_lt_64 {n : Nat} (hpos : 0 < n) (hn64 : n ≤ 64) (x : UInt64) :
    (x % n.toUInt64).toNat < 64 := by
  rw [UInt64.toNat_mod, nat_toUInt64_eq_ofNat, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hn64 (by decide))]
  exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hpos) hn64

private theorem u64_sub64_mod64_lt {x : UInt64} (hz : x % 64 ≠ 0) :
    ((64 : UInt64) - x % 64).toNat < 64 := by
  have hm : (x % 64).toNat < 64 := by
    rw [UInt64.toNat_mod, show (64 : UInt64).toNat = 64 by decide]
    exact Nat.mod_lt _ (by decide)
  have hpos : 0 < (x % 64).toNat :=
    Nat.pos_of_ne_zero (fun h => hz (UInt64.toNat.inj (h.trans UInt64.toNat_zero.symm)))
  have hle : x % 64 ≤ 64 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (64 : UInt64).toNat = 64 by decide]; exact Nat.le_of_lt hm)
  rw [UInt64.toNat_sub_of_le _ _ hle, show (64 : UInt64).toNat = 64 by decide]
  exact Nat.sub_lt (by decide) hpos

private theorem u64_sub64_and63 {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    ((64 : UInt64) - UInt64.ofNat k) &&& 63 = UInt64.ofNat (64 - k) := by
  have hsub : (64 : UInt64) - UInt64.ofNat k = UInt64.ofNat (64 - k) := by
    apply UInt64.toNat.inj
    have hle : UInt64.ofNat k ≤ 64 := UInt64.le_iff_toNat_le.mpr (by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk64 (by decide)),
        show (64 : UInt64).toNat = 64 by decide]
      exact Nat.le_of_lt hk64)
    rw [UInt64.toNat_sub_of_le _ _ hle, show (64 : UInt64).toNat = 64 by decide,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans hk64 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.sub_lt (by decide) hk0) (by decide))]
  rw [hsub]
  apply u64_and63_of_lt
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (Nat.sub_lt (by decide) hk0) (by decide))]
  exact Nat.sub_lt (by decide) hk0

private theorem u8_add_and63_toUInt64 {a b : Nat} (h : a + b < 64) :
    ((UInt8.ofNat a + UInt8.ofNat b) &&& 63).toUInt64 =
      (UInt8.ofNat a).toUInt64 + (UInt8.ofNat b).toUInt64 := by
  have ha : a < 64 := Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
  have hb : b < 64 := Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
  have ha8 : a < 256 := Nat.lt_trans ha (by decide)
  have hb8 : b < 256 := Nat.lt_trans hb (by decide)
  have hab8 : a + b < 256 := Nat.lt_trans h (by decide)
  have hsum : UInt8.ofNat a + UInt8.ofNat b = UInt8.ofNat (a + b) := by
    apply UInt8.toNat.inj
    rw [UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat', UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt ha8, Nat.mod_eq_of_lt hb8, Nat.mod_eq_of_lt hab8]
  rw [hsum, u8_and63_ofNat_toUInt64 h, u8_ofNat_toUInt64 ha8, u8_ofNat_toUInt64 hb8]
  apply UInt64.toNat.inj
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)),
    Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]

private theorem u8_sub_toUInt64 {n k : Nat} (hkn : k ≤ n) (hn : n < 64) :
    (UInt8.ofNat n - UInt8.ofNat k).toUInt64 = UInt64.ofNat (n - k) := by
  have hk : k < 64 := Nat.lt_of_le_of_lt hkn hn
  have hle : UInt8.ofNat k ≤ UInt8.ofNat n := UInt8.le_iff_toNat_le.mpr (by
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
    exact hkn)
  apply UInt64.toNat.inj
  rw [UInt8.toNat_toUInt64, UInt8.toNat_sub_of_le _ _ hle, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
    UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le n k) hn) (by decide))]

/-! ## Word Equivalence Helpers for Shifts, Rotates, and `ctz` -/

private theorem evalSra64_eq_ashrWord64 (va vb : BitVec 64) :
    evalSra64 (encVal (t := .bits 64) va) (encVal (t := .bits 64) vb) =
      ashrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalAshr_eq_ashrWord (by decide) (Nat.le_refl 64) va vb]
  dsimp only [evalSra64, evalAshr]
  rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide,
    show (64 : UInt64) - 64 = 0 by decide, widthMask_64, u64_and_mask64,
    UInt64.shiftLeft_zero, UInt64.zero_add, u64_and63_eq_mod64,
    encVal_eq_enc, encVal_eq_enc]

private theorem evalSrai64_eq_ashrWord64 (va vb : BitVec 64) :
    evalSrai64 (UInt8.ofNat (vb.toNat % 64)) (encVal (t := .bits 64) va) =
      ashrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalSra64_eq_ashrWord64 va vb]; dsimp only [evalSrai64, evalSra64]
  have h : (UInt8.ofNat (vb.toNat % 64) &&& 63).toUInt64 =
      encVal (t := .bits 64) vb &&& 63 := by
    rw [u8_and63_ofNat_toUInt64 (Nat.mod_lt _ (by decide)), u64_and63_eq_mod64,
      ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; rfl
  rw [h]

private theorem evalSrazw_eq_ashrWord32 (va vb : BitVec 32) :
    evalSrazw (encVal (t := .bits 32) va) (encVal (t := .bits 32) vb) =
      ashrWord 32 (enc (.bits 32) va) (enc (.bits 32) vb) := by
  rw [← evalAshr_eq_ashrWord (by decide) (by decide) va vb]
  dsimp only [evalSrazw, evalAshr]
  rw [show (UInt8.ofNat 32).toUInt64 = (32 : UInt64) by decide,
    show (64 : UInt64) - 32 = 32 by decide, widthMask_32, u64_and31_eq_mod32,
    encVal_eq_enc, encVal_eq_enc]

private theorem zext32_evalSraiw_eq_ashrWord32 (va vb : BitVec 32) :
    zext32 (evalSraiw (UInt8.ofNat (vb.toNat % 32)) (encVal (t := .bits 32) va)) =
      ashrWord 32 (enc (.bits 32) va) (enc (.bits 32) vb) := by
  rw [← evalSrazw_eq_ashrWord32 va vb]; dsimp only [zext32, evalSraiw, evalSrazw]
  have h : (UInt8.ofNat (vb.toNat % 32) &&& 31).toUInt64 =
      encVal (t := .bits 32) vb &&& 31 := by
    rw [u8_and31_ofNat_toUInt64 (Nat.mod_lt _ (by decide)), u64_and31_eq_mod32,
      ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      u8_mod_toUInt64 (by decide) (by decide) vb]; rfl
  rw [h]

private theorem evalRol64_eq_rotlWord64 (va vb : BitVec 64) :
    evalRol64 (encVal (t := .bits 64) va) (encVal (t := .bits 64) vb) =
      rotlWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRotl_eq_rotlWord (by decide) (Nat.le_refl 64) va vb]
  dsimp only [evalRol64, evalRotl]
  rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide, widthMask_64, u64_and_mask64,
    u64_and63_eq_mod64, encVal_eq_enc, encVal_eq_enc]
  by_cases hz : enc (.bits 64) vb % 64 = 0
  · rw [hz, show ((64 : UInt64) - 0) &&& 63 = 0 by decide, show (64 : UInt64) - 0 = 64 by decide]
    apply UInt64.toNat.inj; simp [UInt64.toNat_or, UInt64.toNat_shiftRight]
  · rw [u64_and63_of_lt (u64_sub64_mod64_lt hz)]

private theorem evalRor64_eq_rotrWord64 (va vb : BitVec 64) :
    evalRor64 (encVal (t := .bits 64) va) (encVal (t := .bits 64) vb) =
      rotrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRotr_eq_rotrWord (by decide) (Nat.le_refl 64) va vb]
  dsimp only [evalRor64, evalRotr]
  rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide, widthMask_64, u64_and_mask64,
    u64_and63_eq_mod64, encVal_eq_enc, encVal_eq_enc]
  by_cases hz : enc (.bits 64) vb % 64 = 0
  · rw [hz, show ((64 : UInt64) - 0) &&& 63 = 0 by decide, show (64 : UInt64) - 0 = 64 by decide]
    apply UInt64.toNat.inj; simp [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  · rw [u64_and63_of_lt (u64_sub64_mod64_lt hz)]

private theorem evalRori64_rotl64 (va vb : BitVec 64) (hpos : 0 < vb.toNat % 64) :
    evalRori64 (UInt8.ofNat (64 - vb.toNat % 64)) (encVal (t := .bits 64) va) =
      rotlWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRol64_eq_rotlWord64 va vb]; dsimp only [evalRori64, evalRol64]
  have hbm : vb.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have hsub_lt : 64 - vb.toNat % 64 < 64 := Nat.sub_lt (by decide) hpos
  have hsh : encVal (t := .bits 64) vb &&& 63 = UInt64.ofNat (vb.toNat % 64) := by
    rw [u64_and63_eq_mod64, ← u8_ofNat_toUInt64 (Nat.lt_trans hbm (by decide)),
      u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; rfl
  have h1 : (UInt8.ofNat (64 - vb.toNat % 64) &&& 63).toUInt64 =
      UInt64.ofNat (64 - vb.toNat % 64) := u8_and63_ofNat_toUInt64 hsub_lt
  have h2 : (64 - UInt64.ofNat (64 - vb.toNat % 64)) &&& 63 = UInt64.ofNat (vb.toNat % 64) := by
    rw [u64_sub64_and63 (Nat.sub_pos_of_lt hbm) hsub_lt, Nat.sub_sub_self (Nat.le_of_lt hbm)]
  have h3 : (64 - UInt64.ofNat (vb.toNat % 64)) &&& 63 = UInt64.ofNat (64 - vb.toNat % 64) :=
    u64_sub64_and63 hpos hbm
  rw [h1, h2, hsh, h3, UInt64.or_comm]

private theorem evalRori64_rotr64 (va vb : BitVec 64) :
    evalRori64 (UInt8.ofNat (vb.toNat % 64)) (encVal (t := .bits 64) va) =
      rotrWord 64 (enc (.bits 64) va) (enc (.bits 64) vb) := by
  rw [← evalRor64_eq_rotrWord64 va vb]; dsimp only [evalRori64, evalRor64]
  have hbm : vb.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  have h1 : (UInt8.ofNat (vb.toNat % 64) &&& 63).toUInt64 =
      encVal (t := .bits 64) vb &&& 63 := by
    rw [u8_and63_ofNat_toUInt64 hbm, u64_and63_eq_mod64,
      ← u8_ofNat_toUInt64 (Nat.lt_trans hbm (by decide)),
      u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; rfl
  rw [h1]

private theorem ctz64_le_64 (x : UInt64) : (ctz64 x).toNat ≤ 64 := by
  dsimp only [ctz64]
  by_cases hx : (x == 0) = true
  · simp [hx]
  · have hxf : (x == 0) = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    have hstep : ∀ (acc : UInt64) (k : Nat) (b : Bool) (bound : Nat),
        acc.toNat ≤ bound → bound + k ≤ 64 →
        (if b then acc + UInt64.ofNat k else acc).toNat ≤ bound + k := by
      intro acc k b bound hacc hbd
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans hacc (Nat.le_add_right _ _)
      · have hle : acc.toNat + k ≤ bound + k := Nat.add_le_add_right hacc k
        have h64 : acc.toNat + k ≤ 64 := Nat.le_trans hle hbd
        have hk64 : k ≤ 64 := Nat.le_trans (Nat.le_add_left k bound) hbd
        simp only [↓reduceIte, UInt64.toNat_add, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk64 (by decide : 64 < 2 ^ 64)),
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h64 (by decide : 64 < 2 ^ 64))]
        exact hle
    let b1 := (x &&& 0x00000000ffffffff == 0)
    let y1 := if b1 then x >>> 32 else x
    let n1 : UInt64 := if b1 then 0 + 32 else 0
    let b2 := (y1 &&& 0x000000000000ffff == 0)
    let y2 := if b2 then y1 >>> 16 else y1
    let n2 := if b2 then n1 + 16 else n1
    let b3 := (y2 &&& 0x00000000000000ff == 0)
    let y3 := if b3 then y2 >>> 8 else y2
    let n3 := if b3 then n2 + 8 else n2
    let b4 := (y3 &&& 0x000000000000000f == 0)
    let y4 := if b4 then y3 >>> 4 else y3
    let n4 := if b4 then n3 + 4 else n3
    let b5 := (y4 &&& 0x0000000000000003 == 0)
    let y5 := if b5 then y4 >>> 2 else y4
    let n5 := if b5 then n4 + 2 else n4
    let b6 := (y5 &&& 0x0000000000000001 == 0)
    have h1 : n1.toNat ≤ 32 := hstep 0 32 b1 0 (by decide) (by decide)
    have h2 : n2.toNat ≤ 48 := hstep n1 16 b2 32 h1 (by decide)
    have h3 : n3.toNat ≤ 56 := hstep n2 8 b3 48 h2 (by decide)
    have h4 : n4.toNat ≤ 60 := hstep n3 4 b4 56 h3 (by decide)
    have h5 : n5.toNat ≤ 62 := hstep n4 2 b5 60 h4 (by decide)
    have h6 := hstep n5 1 b6 62 h5 (by decide)
    exact Nat.le_trans h6 (by decide)

/-! ## Shift Cases (`shl`, `lshr`, `ashr`) -/

public theorem emitOp_shl_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.shl t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.shl t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.shl t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.shl t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.shl t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.shl t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.shl t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.shl t) (opRB64Supported_eq (.shl t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_shl_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : shlWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_shl_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    have hsim' : shlWord n (encVal va) (encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      have hsh : (encVal va <<< (encVal vb % UInt64.ofNat n)) &&& widthMask n = encVal vr := by
        rw [widthMask_eq_mask64 hsup]; simpa [shlWord, hne0] using hsim'
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        rw [widthMask_64, u64_and_mask64] at hsh
        exact reachIn_emitShiftFixed h65 s vs 64 a b va vb vr .sll .slli
          (fun x y => x <<< (y &&& 63)) (fun amt x => x <<< (amt &&& 63).toUInt64)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_sll hg; rw [hga] at hs; exact hs)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_slli hg; rw [hga] at hs; exact hs)
          (by rw [u64_and63_eq_mod64]; exact hsh)
          (by rw [u8_and63_ofNat_toUInt64 (Nat.mod_lt _ (by decide)),
                ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; exact hsh)
          hcode hrel hreq hlen ha hb
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        by_cases hn32 : n = 32
        · subst hn32
          simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
          rw [widthMask_32] at hsh
          exact reachIn_emitShiftFixed h65 s vs 32 a b va vb vr .sllzw .sllizw
            (fun x y => (x <<< (y &&& 31)) &&& RB64.mask32)
            (fun amt x => (x <<< (amt &&& 31).toUInt64) &&& RB64.mask32)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_sllzw hg; rw [hga] at hs; exact hs)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_sllizw hg; rw [hga] at hs; exact hs)
            (by rw [u64_and31_eq_mod32]; exact hsh)
            (by rw [u8_and31_ofNat_toUInt64 (Nat.mod_lt _ (by decide)),
                  ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                  u8_mod_toUInt64 (by decide) (by decide) vb]; exact hsh)
            hcode hrel hreq hlen ha hb
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
          simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
          have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
          have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_eq_of_lt hvs_lt h65
          have hdu_ge : vs.length ≤ (UInt16.ofNat vs.length).toNat := Nat.le_of_eq hdu.symm
          cases b with
          | imm c =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .sll .slli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .sllzw .sllizw
              else
                let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
                pre ++ [.slli d sa (UInt8.ofNat (c.toNat % n)), .andi d d (widthMask n)]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hca := argImmCost_le_one a
            rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
                (Nat.le_trans (Nat.add_le_add_left hca _) hreq1) h65 hlen with
              ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
            rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg1, hrest⟩
            let m1 := QbeToRB64.materializeArg vs.length vs.length a
            let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
            have hs1 := step_of_codeAt_slli (s := s1) hg1
            have hbm : c.toNat % n < n := Nat.mod_lt _ hpos
            have hbm64 : c.toNat % n < 64 := Nat.lt_trans hbm hnlt64
            have hamt : (UInt8.ofNat (c.toNat % n) &&& 63).toUInt64 =
                encVal (t := .bits n) c % UInt64.ofNat n := by
              rw [u8_and63_ofNat_toUInt64 hbm64,
                ← u8_ofNat_toUInt64 (Nat.lt_trans hbm64 (by decide)), u8_mod_toUInt64 hpos hsup c]
            rw [show s1.frame = f1 from rfl, hga, hamt] at hs1
            let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length)
              (encVal va <<< (encVal c % UInt64.ofNat n))
            have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
            have hr12 : RB64.ReachIn R (m1.1.length + 1) s
                { s with pc := s.pc + (m1.1.length + 1), frame := f2 } := by
              simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1)
            have hcAnd : RB64.CodeSliceAt R.code (s.pc + (m1.1.length + 1))
                [.andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)] := by
              simpa only [Nat.add_assoc] using hrest
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + 1), frame := f2 }
            have hs2 := step_of_codeAt_andi (s := s2) (codeSliceAt_singleton_get hcAnd)
            have hfg : AVM.frameGet f2 (UInt16.ofNat vs.length) =
                encVal va <<< (encVal c % UInt64.ofNat n) := fg_self_eq _ hdu hflen1 hvs_lt
            rw [show s2.frame = f2 from rfl, hfg, hsh] at hs2
            let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal vr)
            have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
            have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
              (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans (hpres1 k hk))
            have hv3 : f3[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen2 hvs_lt
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f3, by simpa only [s2,
              Nat.add_assoc] using reachIn_trans hr12 (reachIn_step hs2),
              hflen3, hreq1,
              envRel_push1 hrel (hflen3.trans hlen.symm) (hlen.symm ▸ hvs_lt)
                (Nat.lt_trans hvs_lt h65) hpres3 vr hv3,
              hpres3⟩
          | var j =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .sll .slli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .sllzw .sllizw
              else
                let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let (pre2, sb, sc2) :=
                  QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
                let tn := UInt16.ofNat sc2
                pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tn sb tn, .sll d sa tn,
                  .andi d d (widthMask n)]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hca := argImmCost_le_one a
            let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
            let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
            let tn := UInt16.ofNat m2.2.2
            have hcode' : RB64.CodeSliceAt R.code s.pc
                ((m1.1 ++ m2.1) ++ [.movi tn n.toUInt64, .uremt tn m2.2.1 tn,
                  .sll (UInt16.ofNat vs.length) m1.2.1 tn,
                  .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)]) := by
              simpa only [List.append_assoc] using hcode
            have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
            rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
                (Nat.le_succ _) (by rw [hcb0, Nat.add_zero]; exact add_imm1_le hca hreq (by decide))
                h65 hlen with
              ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
            have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
              simpa only [hcb0, Nat.add_zero] using hsc2
            have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
              hsc2'.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hca _)
                (by rw [Nat.add_assoc]; exact hreq)
            have hsc2_ge : vs.length ≤ m2.2.2 :=
              hsc2'.symm ▸ Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
            have htn : tn.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
            have htn_ge : vs.length ≤ tn.toNat := htn ▸ hsc2_ge
            have hm12 : m1.2.2 = m2.2.2 := rfl
            have hne_tn_a : tn.toNat ≠ m1.2.1.toNat := htn ▸ hm12 ▸ Nat.ne_of_gt hlt1
            have hne_tn_b : tn.toNat ≠ m2.2.1.toNat := htn ▸ Nat.ne_of_gt hlt2
            have hcTail := codeSliceAt_append_right hcode'
            rw [List.length_append] at hcTail
            rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
            have hg3 := codeSliceAt_singleton_get hc3
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
            have hs0 := step_of_codeAt_movi (s := s2) hg0
            let f3 := AVM.frameSet f2 tn n.toUInt64
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
            have hs1 := step_of_codeAt_uremt (s :=
              s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
            have hnz : (n.toUInt64 == 0) = false := u64_nat_ne_zero hpos hsup
            have htn3 : AVM.frameGet f3 tn = n.toUInt64 := fg_self_eq _ htn hflen2 hsc2_lt
            have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
              rw [frameGet_frameSet_ne _ hne_tn_b, hgb]
            rw [show s3.frame = f3 from rfl, htn3, hgb3, hnz] at hs1
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            let remv := encVal vb % n.toUInt64
            let f4 := AVM.frameSet f3 tn remv
            let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
            have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
            have hs2 := step_of_codeAt_sll (s :=
              s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
            have htn4 : AVM.frameGet f4 tn = remv := fg_self_eq _ htn hflen3 hsc2_lt
            have hga4 : AVM.frameGet f4 m1.2.1 = encVal va := by
              rw [frameGet_frameSet_ne _ hne_tn_a, frameGet_frameSet_ne _ hne_tn_a, hga]
            have hrem_lt : remv.toNat < 64 := u64_mod_lt_64 hpos hsup (encVal vb)
            rw [show s4.frame = f4 from rfl, hga4, htn4, u64_and63_of_lt hrem_lt] at hs2
            let f5 := AVM.frameSet f4 (UInt16.ofNat vs.length) (encVal va <<< remv)
            let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
            have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
            have hs3 := step_of_codeAt_andi (s :=
              s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
            have hd5 : AVM.frameGet f5 (UInt16.ofNat vs.length) = encVal va <<< remv :=
              fg_self_eq _ hdu hflen4 hvs_lt
            have hsh' : (encVal va <<< remv) &&& widthMask n = encVal vr := by
              dsimp only [remv]; rw [nat_toUInt64_eq_ofNat]; exact hsh
            rw [show s5.frame = f5 from rfl, hd5, hsh'] at hs3
            let f6 := AVM.frameSet f5 (UInt16.ofNat vs.length) (encVal vr)
            have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5
            have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1)
                (reachIn_trans (reachIn_step hs2) (reachIn_step hs3))))
            have hpres6 : ∀ k, k < vs.length → f6[k]? = s.frame[k]? := fun k hk =>
              (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
                ((fset_ne_lt _ htn_ge hk).trans ((fset_ne_lt _ htn_ge hk).trans
                  (hpres2 k (Nat.lt_succ_of_lt hk)))))
            have hv6 : f6[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen5 hvs_lt
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f6, by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hrAll, hflen6, hreq1,
              envRel_push1 hrel (hflen6.trans hlen.symm) (hlen.symm ▸ hvs_lt)
                (Nat.lt_trans hvs_lt h65) hpres6 vr hv6,
              hpres6⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

public theorem emitOp_lshr_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.lshr t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.lshr t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.lshr t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.lshr t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.lshr t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.lshr t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.lshr t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.lshr t) (opRB64Supported_eq (.lshr t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_lshr_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : lshrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_lshr_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    have hsim' : lshrWord n (encVal va) (encVal vb) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      have hsh : encVal va >>> (encVal vb % UInt64.ofNat n) = encVal vr := by
        simpa [lshrWord, hne0] using hsim'
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        exact reachIn_emitShiftFixed h65 s vs 64 a b va vb vr .srl .srli
          (fun x y => x >>> (y &&& 63)) (fun amt x => x >>> (amt &&& 63).toUInt64)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_srl hg; rw [hga] at hs; exact hs)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_srli hg; rw [hga] at hs; exact hs)
          (by rw [u64_and63_eq_mod64]; exact hsh)
          (by rw [u8_and63_ofNat_toUInt64 (Nat.mod_lt _ (by decide)),
                ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                u8_mod_toUInt64 (by decide) (Nat.le_refl 64) vb]; exact hsh)
          hcode hrel hreq hlen ha hb
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        by_cases hn32 : n = 32
        · subst hn32
          simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
          exact reachIn_emitShiftFixed h65 s vs 32 a b va vb vr .srlzw .srli
            (fun x y => x >>> (y &&& 31)) (fun amt x => x >>> (amt &&& 63).toUInt64)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_srlzw hg; rw [hga] at hs; exact hs)
            (fun st _ _ _ hg hga => by
              have hs := step_of_codeAt_srli hg; rw [hga] at hs; exact hs)
            (by rw [u64_and31_eq_mod32]; exact hsh)
            (by rw [u8_and63_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                  ← u8_ofNat_toUInt64 (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
                  u8_mod_toUInt64 (by decide) (by decide) vb]; exact hsh)
            hcode hrel hreq hlen ha hb
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
          simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
          have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
          have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_eq_of_lt hvs_lt h65
          have hdu_ge : vs.length ≤ (UInt16.ofNat vs.length).toNat := Nat.le_of_eq hdu.symm
          cases b with
          | imm c =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .srl .srli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.imm c) .srlzw .srli
              else
                let (pre, sa, _) := QbeToRB64.materializeArg vs.length vs.length a
                pre ++ [.srli d sa (UInt8.ofNat (c.toNat % n))]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hca := argImmCost_le_one a
            rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
                (Nat.le_trans (Nat.add_le_add_left hca _) hreq1) h65 hlen with
              ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
            let m1 := QbeToRB64.materializeArg vs.length vs.length a
            let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
            have hs1 := step_of_codeAt_srli (s := s1)
              (codeSliceAt_singleton_get (codeSliceAt_append_right hcode))
            have hbm : c.toNat % n < n := Nat.mod_lt _ hpos
            have hbm64 : c.toNat % n < 64 := Nat.lt_trans hbm hnlt64
            have hamt : (UInt8.ofNat (c.toNat % n) &&& 63).toUInt64 =
                encVal (t := .bits n) c % UInt64.ofNat n := by
              rw [u8_and63_ofNat_toUInt64 hbm64,
                ← u8_ofNat_toUInt64 (Nat.lt_trans hbm64 (by decide)), u8_mod_toUInt64 hpos hsup c]
            rw [show s1.frame = f1 from rfl, hga, hamt, hsh] at hs1
            let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
            have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
            have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
              (fset_ne_lt _ hdu_ge hk).trans (hpres1 k hk)
            have hv2 : f2[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen1 hvs_lt
            simp only [List.length_append, List.length_singleton]
            exact ⟨f2, by simpa only [s1, Nat.add_assoc] using reachIn_trans hr1 (reachIn_step hs1),
              hflen2, hreq1,
              envRel_push1 hrel (hflen2.trans hlen.symm) (hlen.symm ▸ hvs_lt)
                (Nat.lt_trans hvs_lt h65) hpres2 vr hv2,
              hpres2⟩
          | var j =>
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              if n == 0 then [.movi d 0]
              else if n == 64 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .srl .srli
              else if n == 32 then QbeToRB64.emitShiftFixed vs.length n a (.var j) .srlzw .srli
              else
                let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let (pre2, sb, sc2) :=
                  QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
                let tn := UInt16.ofNat sc2
                pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tn sb tn, .srl d sa tn]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hca := argImmCost_le_one a
            let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
            let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
            let tn := UInt16.ofNat m2.2.2
            have hcode' : RB64.CodeSliceAt R.code s.pc
                ((m1.1 ++ m2.1) ++ [.movi tn n.toUInt64, .uremt tn m2.2.1 tn,
                  .srl (UInt16.ofNat vs.length) m1.2.1 tn]) := by
              simpa only [List.append_assoc] using hcode
            have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
            rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
                (Nat.le_succ _) (by rw [hcb0, Nat.add_zero]; exact add_imm1_le hca hreq (by decide))
                h65 hlen with
              ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
            have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
              simpa only [hcb0, Nat.add_zero] using hsc2
            have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
              hsc2'.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hca _)
                (by rw [Nat.add_assoc]; exact hreq)
            have hsc2_ge : vs.length ≤ m2.2.2 :=
              hsc2'.symm ▸ Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)
            have htn : tn.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
            have htn_ge : vs.length ≤ tn.toNat := htn ▸ hsc2_ge
            have hm12 : m1.2.2 = m2.2.2 := rfl
            have hne_tn_a : tn.toNat ≠ m1.2.1.toNat := htn ▸ hm12 ▸ Nat.ne_of_gt hlt1
            have hne_tn_b : tn.toNat ≠ m2.2.1.toNat := htn ▸ Nat.ne_of_gt hlt2
            have hcTail := codeSliceAt_append_right hcode'
            rw [List.length_append] at hcTail
            rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            have hg2 := codeSliceAt_singleton_get hc2
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
            have hs0 := step_of_codeAt_movi (s := s2) hg0
            let f3 := AVM.frameSet f2 tn n.toUInt64
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
            have hs1 := step_of_codeAt_uremt (s :=
              s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
            have hnz : (n.toUInt64 == 0) = false := u64_nat_ne_zero hpos hsup
            have htn3 : AVM.frameGet f3 tn = n.toUInt64 := fg_self_eq _ htn hflen2 hsc2_lt
            have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
              rw [frameGet_frameSet_ne _ hne_tn_b, hgb]
            rw [show s3.frame = f3 from rfl, htn3, hgb3, hnz] at hs1
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            let remv := encVal vb % n.toUInt64
            let f4 := AVM.frameSet f3 tn remv
            let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
            have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
            have hs2 := step_of_codeAt_srl (s :=
              s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
            have htn4 : AVM.frameGet f4 tn = remv := fg_self_eq _ htn hflen3 hsc2_lt
            have hga4 : AVM.frameGet f4 m1.2.1 = encVal va := by
              rw [frameGet_frameSet_ne _ hne_tn_a, frameGet_frameSet_ne _ hne_tn_a, hga]
            have hrem_lt : remv.toNat < 64 := u64_mod_lt_64 hpos hsup (encVal vb)
            rw [show s4.frame = f4 from rfl, hga4, htn4, u64_and63_of_lt hrem_lt] at hs2
            have hsh' : encVal va >>> remv = encVal vr := by
              dsimp only [remv]; rw [nat_toUInt64_eq_ofNat]; exact hsh
            rw [hsh'] at hs2
            let f5 := AVM.frameSet f4 (UInt16.ofNat vs.length) (encVal vr)
            have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
            have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)))
            have hpres5 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
              (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ htn_ge hk).trans
                ((fset_ne_lt _ htn_ge hk).trans (hpres2 k (Nat.lt_succ_of_lt hk))))
            have hv5 : f5[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen4 hvs_lt
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f5, by simpa only [s4, s3, s2, Nat.add_assoc] using hrAll, hflen5, hreq1,
              envRel_push1 hrel (hflen5.trans hlen.symm) (hlen.symm ▸ hvs_lt)
                (Nat.lt_trans hvs_lt h65) hpres5 vr hv5,
              hpres5⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

public theorem emitOp_ashr_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.ashr t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.ashr t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.ashr t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.ashr t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.ashr t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.ashr t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.ashr t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.ashr t) (opRB64Supported_eq (.ashr t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_ashr_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : ashrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_ashr_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hreq
        exact reachIn_emitShiftFixed h65 s vs 64 a b va vb vr .sra .srai evalSra64 evalSrai64
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_sra hg; rw [hga] at hs; exact hs)
          (fun st _ _ _ hg hga => by have hs := step_of_codeAt_srai hg; rw [hga] at hs; exact hs)
          (by rw [evalSra64_eq_ashrWord64, encVal_eq_enc]; exact hsim.1)
          (by rw [evalSrai64_eq_ashrWord64, encVal_eq_enc]; exact hsim.1)
          hcode hrel hreq hlen ha hb
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        by_cases hn32 : n = 32
        · subst hn32
          simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte] at hreq
          have hvs_lt : vs.length < info.numSlots.toNat := hreq
          have hvs65 : vs.length < 65536 := Nat.lt_trans hvs_lt h65
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_eq_of_lt hvs_lt h65
          have hdu_ge : vs.length ≤ (UInt16.ofNat vs.length).toNat := Nat.le_of_eq hdu.symm
          have hrr : evalSrazw (encVal va) (encVal vb) = encVal vr := by
            rw [evalSrazw_eq_ashrWord32, encVal_eq_enc]; exact hsim.1
          have hri : zext32 (evalSraiw (UInt8.ofNat (vb.toNat % 32)) (encVal va)) = encVal vr := by
            rw [zext32_evalSraiw_eq_ashrWord32, encVal_eq_enc]; exact hsim.1
          cases a with
          | var i =>
            have hga := envRel_lookupV hrel hvs65 ha
            cases b with
            | imm c =>
              dsimp only [evalArg] at hb; injection hb with hb; subst hb
              change RB64.CodeSliceAt R.code s.pc
                [.sraiw (UInt16.ofNat vs.length) (slotOf vs.length i) (UInt8.ofNat (c.toNat % 32)),
                 .zextw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)] at hcode
              change ∃ frame', RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := frame' } ∧ _
              rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
              have hs0 := step_of_codeAt_sraiw hg0
              rw [hga] at hs0
              let v1 := evalSraiw (UInt8.ofNat (c.toNat % 32)) (encVal va)
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) v1
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              have hflen1 : f1.length = info.numSlots.toNat := fset_len hlen
              have hs1 := step_of_codeAt_zextw (s := s1) (codeSliceAt_singleton_get hrest)
              have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = v1 :=
                fg_self_eq _ hdu hlen hvs_lt
              rw [show s1.frame = f1 from rfl, hd1, hri] at hs1
              let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
              have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
              have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
                (fset_ne_lt _ hdu_ge hk).trans (fset_ne_lt _ hdu_ge hk)
              have hv2 : f2[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen1 hvs_lt
              have hr12 := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
              exact ⟨f2, by simpa only [s1, Nat.add_assoc] using hr12, hflen2, hreq,
                envRel_push1 hrel (hflen2.trans hlen.symm) (hlen.symm ▸ hvs_lt) hvs65
                  hpres2 vr hv2,
                hpres2⟩
            | var j =>
              have hgb := envRel_lookupV hrel hvs65 hb
              change RB64.CodeSliceAt R.code s.pc
                [.srazw (UInt16.ofNat vs.length) (slotOf vs.length i) (slotOf vs.length j)] at hcode
              change ∃ frame', RB64.ReachIn R 1 s { s with pc := s.pc + 1, frame := frame' } ∧ _
              have hs0 := step_of_codeAt_srazw (codeSliceAt_singleton_get hcode)
              rw [hga, hgb, hrr] at hs0
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal vr)
              have hflen1 : f1.length = info.numSlots.toNat := fset_len hlen
              have hpres1 : ∀ k, k < vs.length → f1[k]? = s.frame[k]? := fun k hk =>
                fset_ne_lt _ hdu_ge hk
              have hv1 : f1[vs.length]? = some (encVal vr) := fset_self_at _ hdu hlen hvs_lt
              exact ⟨f1, reachIn_step hs0, hflen1, hreq,
                envRel_push1 hrel (hflen1.trans hlen.symm) (hlen.symm ▸ hvs_lt) hvs65
                  hpres1 vr hv1,
                hpres1⟩
          | imm c1 =>
            dsimp only [evalArg] at ha; injection ha with ha; subst ha
            cases b with
            | imm c2 =>
              dsimp only [evalArg] at hb; injection hb with hb; subst hb
              change RB64.CodeSliceAt R.code s.pc
                [.movi (UInt16.ofNat vs.length) (encVal c1),
                 .sraiw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                   (UInt8.ofNat (c2.toNat % 32)),
                 .zextw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)] at hcode
              change ∃ frame', RB64.ReachIn R 3 s { s with pc := s.pc + 3, frame := frame' } ∧ _
              rcases codeSliceAt_cons.mp hcode with ⟨hg0, hc1⟩
              rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
              have hs0 := step_of_codeAt_movi hg0
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              have hflen1 : f1.length = info.numSlots.toNat := fset_len hlen
              have hs1 := step_of_codeAt_sraiw (s := s1) hg1
              have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
                fg_self_eq _ hdu hlen hvs_lt
              rw [show s1.frame = f1 from rfl, hd1] at hs1
              let v2 := evalSraiw (UInt8.ofNat (c2.toNat % 32)) (encVal c1)
              let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) v2
              let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
              have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
              have hs2 := step_of_codeAt_zextw (s := s2)
                (by simpa only [s2, s1, Nat.add_assoc] using codeSliceAt_singleton_get hc2)
              have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) = v2 :=
                fg_self_eq _ hdu hflen1 hvs_lt
              rw [show s2.frame = f2 from rfl, hd2, hri] at hs2
              let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) (encVal vr)
              have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
              have hpres3 : ∀ k, k < vs.length → f3[k]? = s.frame[k]? := fun k hk =>
                (fset_ne_lt _ hdu_ge hk).trans
                  ((fset_ne_lt _ hdu_ge hk).trans (fset_ne_lt _ hdu_ge hk))
              have hv3 : f3[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen2 hvs_lt
              have hr123 := reachIn_trans (reachIn_step hs0)
                (reachIn_trans (reachIn_step hs1) (reachIn_step hs2))
              exact ⟨f3, by simpa only [s2, s1, Nat.add_assoc] using hr123, hflen3, hreq,
                envRel_push1 hrel (hflen3.trans hlen.symm) (hlen.symm ▸ hvs_lt) hvs65
                  hpres3 vr hv3,
                hpres3⟩
            | var j =>
              have hgb := envRel_lookupV hrel hvs65 hb
              have hjlt : (slotOf vs.length j).toNat < vs.length := (envRel_evalArg hrel hvs65 hb).2
              change RB64.CodeSliceAt R.code s.pc
                [.movi (UInt16.ofNat vs.length) (encVal c1),
                 .srazw (UInt16.ofNat vs.length) (UInt16.ofNat vs.length)
                   (slotOf vs.length j)] at hcode
              change ∃ frame', RB64.ReachIn R 2 s { s with pc := s.pc + 2, frame := frame' } ∧ _
              rcases codeSliceAt_cons.mp hcode with ⟨hg0, hrest⟩
              have hs0 := step_of_codeAt_movi hg0
              let f1 := AVM.frameSet s.frame (UInt16.ofNat vs.length) (encVal c1)
              let s1 : AVM.State := { s with pc := s.pc + 1, frame := f1 }
              have hflen1 : f1.length = info.numSlots.toNat := fset_len hlen
              have hs1 := step_of_codeAt_srazw (s := s1) (codeSliceAt_singleton_get hrest)
              have hd1 : AVM.frameGet f1 (UInt16.ofNat vs.length) = encVal c1 :=
                fg_self_eq _ hdu hlen hvs_lt
              have hgb1 : AVM.frameGet f1 (slotOf vs.length j) = encVal vb := by
                dsimp only [f1]
                rw [frameGet_frameSet_ne _ (ne_of_eq_gt hdu rfl hjlt), hgb]
              rw [show s1.frame = f1 from rfl, hd1, hgb1, hrr] at hs1
              let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) (encVal vr)
              have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
              have hpres2 : ∀ k, k < vs.length → f2[k]? = s.frame[k]? := fun k hk =>
                (fset_ne_lt _ hdu_ge hk).trans (fset_ne_lt _ hdu_ge hk)
              have hv2 : f2[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen1 hvs_lt
              have hr12 := reachIn_trans (reachIn_step hs0) (reachIn_step hs1)
              exact ⟨f2, by simpa only [s1, Nat.add_assoc] using hr12, hflen2, hreq,
                envRel_push1 hrel (hflen2.trans hlen.symm) (hlen.symm ▸ hvs_lt) hvs65
                  hpres2 vr hv2,
                hpres2⟩
        · have hne32 : (n == 32) = false := beq_false_of_ne hn32
          simp only [hne0, hne32, hne64, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hreq
          have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
          have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
          have hvs65 : vs.length < 65536 := Nat.lt_trans hvs_lt h65
          have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_eq_of_lt hvs_lt h65
          have hdu_ge : vs.length ≤ (UInt16.ofNat vs.length).toNat := Nat.le_of_eq hdu.symm
          have h64mn_lt : 64 - n < 64 := Nat.sub_lt (by decide) hpos
          let sh := UInt8.ofNat (64 - n)
          have hsh63 : (sh &&& 63).toUInt64 = sh.toUInt64 := by
            rw [u8_and63_ofNat_toUInt64 h64mn_lt,
              u8_ofNat_toUInt64 (Nat.lt_trans h64mn_lt (by decide))]
          cases b with
          | imm c =>
            have hcode_eq : QbeToRB64.emitOp vs.length ⟨.ashr (.bits n), (a, .imm c, ())⟩ =
                let d := UInt16.ofNat vs.length
                let amt := UInt8.ofNat (c.toNat % n)
                let m := QbeToRB64.materializeArg vs.length vs.length a
                m.1 ++ [.slli d m.2.1 sh, .srai d d (sh + amt), .andi d d (widthMask n)] := by
              change (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) = _
              simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hcode_eq] at hcode ⊢
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hca := argImmCost_le_one a
            rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha (Nat.le_refl _)
                (Nat.le_trans (Nat.add_le_add_left hca _) hreq1) h65 hlen with
              ⟨f1, hr1, hflen1, _, hpres1, hga, _, _⟩
            rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            have hg2 := codeSliceAt_singleton_get hc2
            let m1 := QbeToRB64.materializeArg vs.length vs.length a
            let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
            have hs0 := step_of_codeAt_slli (s := s1) hg0
            rw [show s1.frame = f1 from rfl, hga, hsh63] at hs0
            let v1 := encVal va <<< sh.toUInt64
            let f2 := AVM.frameSet f1 (UInt16.ofNat vs.length) v1
            let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
            have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
            have hs1 := step_of_codeAt_srai (s :=
              s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
            have hd2 : AVM.frameGet f2 (UInt16.ofNat vs.length) = v1 :=
              fg_self_eq _ hdu hflen1 hvs_lt
            rw [show s2.frame = f2 from rfl, hd2] at hs1
            let amt := UInt8.ofNat (c.toNat % n)
            have hsum_lt : (64 - n) + c.toNat % n < 64 := by
              have := Nat.add_lt_add_left (Nat.mod_lt c.toNat hpos) (64 - n)
              rwa [Nat.sub_add_cancel hsup] at this
            have hsh_add : ((sh + amt) &&& 63).toUInt64 = sh.toUInt64 + amt.toUInt64 :=
              u8_add_and63_toUInt64 hsum_lt
            let v2 := evalSrai64 (sh + amt) v1
            let f3 := AVM.frameSet f2 (UInt16.ofNat vs.length) v2
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
            have hs2 := step_of_codeAt_andi (s := s3)
              (by simpa only [s3, s2, s1, Nat.add_assoc] using hg2)
            have hd3 : AVM.frameGet f3 (UInt16.ofNat vs.length) = v2 :=
              fg_self_eq _ hdu hflen2 hvs_lt
            have hres : v2 &&& widthMask n = encVal vr := by
              have h0 := evalAshrI_eq_ashrWord hpos hsup va c
              rw [← encVal_eq_enc va, ← encVal_eq_enc c] at h0
              have hs0 : ashrWord n (encVal va) (encVal c) = encVal vr := by
                rw [encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]; exact hsim.1
              rw [hs0] at h0
              rw [← h0]
              dsimp only [v2, v1, evalSrai64, evalAshrI]
              rw [hsh_add]
            rw [show s3.frame = f3 from rfl, hd3, hres] at hs2
            let f4 := AVM.frameSet f3 (UInt16.ofNat vs.length) (encVal vr)
            have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
            have hrAll := reachIn_trans hr1 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1) (reachIn_step hs2)))
            have hpres4 : ∀ k, k < vs.length → f4[k]? = s.frame[k]? := fun k hk =>
              (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
                ((fset_ne_lt _ hdu_ge hk).trans (hpres1 k hk)))
            have hv4 : f4[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen3 hvs_lt
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f4, by simpa only [s3, s2, s1, Nat.add_assoc] using hrAll, hflen4, hreq1,
              envRel_push1 hrel (hflen4.trans hlen.symm) (hlen.symm ▸ hvs_lt) hvs65
                hpres4 vr hv4,
              hpres4⟩
          | var j =>
            have hcode_eq : QbeToRB64.emitOp vs.length ⟨.ashr (.bits n), (a, .var j, ())⟩ =
                let d := UInt16.ofNat vs.length
                let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
                let tn := UInt16.ofNat m2.2.2
                m1.1 ++ m2.1 ++ [.slli d m1.2.1 sh, .srai d d sh, .movi tn n.toUInt64,
                  .uremt tn m2.2.1 tn, .sra d d tn, .andi d d (widthMask n)] := by
              change (if n == 0 then _ else if n == 64 then _ else if n == 32 then _ else _) = _
              simp only [hne0, hne64, hne32, Bool.false_eq_true, ↓reduceIte]; rfl
            rw [hcode_eq] at hcode ⊢
            have hca := argImmCost_le_one a
            let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
            let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
            let tn := UInt16.ofNat m2.2.2
            let d := UInt16.ofNat vs.length
            have hcode' : RB64.CodeSliceAt R.code s.pc
                ((m1.1 ++ m2.1) ++ [.slli d m1.2.1 sh, .srai d d sh, .movi tn n.toUInt64,
                  .uremt tn m2.2.1 tn, .sra d d tn, .andi d d (widthMask n)]) := by
              simpa only [List.append_assoc] using hcode
            have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
            rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
                (Nat.le_succ _) (by rw [hcb0, Nat.add_zero]; exact add_imm1_le hca hreq (by decide))
                h65 hlen with
              ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
            have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
              simpa only [hcb0, Nat.add_zero] using hsc2
            have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
              hsc2'.symm ▸ Nat.lt_of_le_of_lt (Nat.add_le_add_left hca _)
                (by rw [Nat.add_assoc]; exact hreq)
            have hsc2_ge1 : vs.length + 1 ≤ m2.2.2 := hsc2'.symm ▸ Nat.le_add_right _ _
            have hdu' : d.toNat = vs.length := hdu
            have htn : tn.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
            have htn_ge : vs.length ≤ tn.toNat := htn ▸ Nat.le_of_lt hsc2_ge1
            have hne_d_b : d.toNat ≠ m2.2.1.toNat := by
              have hjlt := (envRel_evalArg hrel hvs65 hb).2
              exact hdu' ▸ Nat.ne_of_gt hjlt
            have hne_tn_b : tn.toNat ≠ m2.2.1.toNat := htn ▸ Nat.ne_of_gt hlt2
            have hne_tn_d : tn.toNat ≠ d.toNat := ne_of_eq_gt htn hdu' hsc2_ge1
            have hcTail := codeSliceAt_append_right hcode'
            rw [List.length_append] at hcTail
            rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
            rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
            rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
            rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
            rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
            have hg5 := codeSliceAt_singleton_get hc5
            let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
            have hs0 := step_of_codeAt_slli (s := s2) hg0
            rw [show s2.frame = f2 from rfl, hga, hsh63] at hs0
            let f3 := AVM.frameSet f2 d (encVal va <<< sh.toUInt64)
            let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
            have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
            have hs1 := step_of_codeAt_srai (s :=
              s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
            have hd3 : AVM.frameGet f3 d = encVal va <<< sh.toUInt64 :=
              fg_self_eq _ hdu' hflen2 hvs_lt
            have hsext : evalSrai64 sh (encVal va <<< sh.toUInt64) =
                (sext64 sh (encVal va)).toUInt64 := by
              dsimp only [evalSrai64, sext64]; rw [hsh63]
            rw [show s3.frame = f3 from rfl, hd3, hsext] at hs1
            let sx := (sext64 sh (encVal va)).toUInt64
            let f4 := AVM.frameSet f3 d sx
            let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
            have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
            have hs2 := step_of_codeAt_movi (s :=
              s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
            let f5 := AVM.frameSet f4 tn n.toUInt64
            let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
            have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
            have hs3 := step_of_codeAt_uremt (s := s5)
              (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
            have hnz : (n.toUInt64 == 0) = false := u64_nat_ne_zero hpos hsup
            have htn5 : AVM.frameGet f5 tn = n.toUInt64 := fg_self_eq _ htn hflen4 hsc2_lt
            have hgb5 : AVM.frameGet f5 m2.2.1 = encVal vb := by
              rw [frameGet_frameSet_ne _ hne_tn_b, frameGet_frameSet_ne _ hne_d_b,
                frameGet_frameSet_ne _ hne_d_b, hgb]
            rw [show s5.frame = f5 from rfl, htn5, hgb5, hnz] at hs3
            simp only [Bool.false_eq_true, ↓reduceIte] at hs3
            let remv := encVal vb % n.toUInt64
            let f6 := AVM.frameSet f5 tn remv
            let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
            have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5
            have hs4 := step_of_codeAt_sra (s := s6)
              (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
            have htn6 : AVM.frameGet f6 tn = remv := fg_self_eq _ htn hflen5 hsc2_lt
            have hd6 : AVM.frameGet f6 d = sx := by
              rw [frameGet_frameSet_ne _ hne_tn_d, frameGet_frameSet_ne _ hne_tn_d]
              exact fg_self_eq _ hdu' hflen3 hvs_lt
            rw [show s6.frame = f6 from rfl, hd6, htn6] at hs4
            let f7 := AVM.frameSet f6 d (evalSra64 sx remv)
            let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
            have hflen7 : f7.length = info.numSlots.toNat := fset_len hflen6
            have hs5 := step_of_codeAt_andi (s := s7)
              (by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg5)
            have hd7 : AVM.frameGet f7 d = evalSra64 sx remv := fg_self_eq _ hdu' hflen6 hvs_lt
            have hrem_lt : remv.toNat < 64 := u64_mod_lt_64 hpos hsup (encVal vb)
            have hres : evalSra64 sx remv &&& widthMask n = encVal vr := by
              dsimp only [evalSra64, sx]
              rw [u64_and63_of_lt hrem_lt, widthMask_eq_mask64 hsup]
              dsimp only [remv]
              rw [nat_toUInt64_eq_ofNat, encVal_eq_enc, encVal_eq_enc, encVal_eq_enc]
              have hsx : ((sext64 sh (enc (.bits n) va)).toUInt64).toInt64 =
                  (sextWord n 64 (enc (.bits n) va)).toInt64 := by
                rw [sext64_eq_toInt64_sextWord hpos hsup va]; rfl
              rw [hsx]
              simpa [ashrWord, Ty.wordWidth, hne0] using hsim.1
            rw [show s7.frame = f7 from rfl, hd7, hres] at hs5
            let f8 := AVM.frameSet f7 d (encVal vr)
            have hflen8 : f8.length = info.numSlots.toNat := fset_len hflen7
            have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
              (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2)
                (reachIn_trans (reachIn_step hs3) (reachIn_trans (reachIn_step hs4)
                  (reachIn_step hs5))))))
            have hpres8 : ∀ k, k < vs.length → f8[k]? = s.frame[k]? := fun k hk =>
              (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
                ((fset_ne_lt _ htn_ge hk).trans ((fset_ne_lt _ htn_ge hk).trans
                  ((fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
                    (hpres2 k (Nat.lt_succ_of_lt hk)))))))
            have hv8 : f8[vs.length]? = some (encVal vr) := fset_self_at _ hdu' hflen7 hvs_lt
            simp only [List.length_append, List.length_cons, List.length_nil]
            exact ⟨f8, by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hrAll, hflen8,
              hreq1, envRel_push1 hrel (hflen8.trans hlen.symm) (hlen.symm ▸ hvs_lt) hvs65
                hpres8 vr hv8,
              hpres8⟩
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

/-! ## Rotate Cases (`rotl`, `rotr`) -/

private theorem reachIn_rot_sub64_imm {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (_hn0 : 0 < n) (hn64 : n < 64)
    (a : Arg K (.bits n)) (va vr : Val (.bits n)) (amt : Nat) (_hamt0 : 0 < amt) (hamt : amt < n)
    (isLeft : Bool)
    (hres : ((if isLeft then encVal va <<< UInt64.ofNat amt else encVal va >>> UInt64.ofNat amt) |||
      (if isLeft then encVal va >>> UInt64.ofNat (n - amt)
        else encVal va <<< UInt64.ofNat (n - amt))) &&&
      widthMask n = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (let d := UInt16.ofNat vs.length
       let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
       let tlo := UInt16.ofNat sc1
       pre ++ [if isLeft then .slli tlo sa (UInt8.ofNat amt) else .srli tlo sa (UInt8.ofNat amt),
               if isLeft then .srli d sa (UInt8.ofNat (n - amt))
                 else .slli d sa (UInt8.ofNat (n - amt)),
               .or d tlo d, .andi d d (widthMask n)]))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 6 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat) (ha : evalArg vs a = some va) :
    let d := UInt16.ofNat vs.length
    let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
    let tlo := UInt16.ofNat sc1
    let code :=
      pre ++ [if isLeft then .slli tlo sa (UInt8.ofNat amt) else .srli tlo sa (UInt8.ofNat amt),
                        if isLeft then .srli d sa (UInt8.ofNat (n - amt))
                          else .slli d sa (UInt8.ofNat (n - amt)),
                        .or d tlo d, .andi d d (widthMask n)]
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only at hcode ⊢
  have hca := argImmCost_le_one a
  let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
  rcases reachIn_materializeArg (codeSliceAt_append_left hcode) hrel ha
      (Nat.le_succ _) (add_imm1_le hca hreq (by decide)) h65 hlen with
    ⟨f1, hr1, hflen1, _, hpres1, hga, hlt1, hsc1⟩
  have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
  have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
  have hsc1_le2 : m1.2.2 ≤ vs.length + 2 :=
    hsc1 ▸ Nat.le_trans (Nat.add_le_add_left hca _) (by rw [Nat.add_assoc]; exact Nat.le_refl _)
  have hsc1_ge1 : vs.length + 1 ≤ m1.2.2 := hsc1 ▸ Nat.le_add_right _ _
  have hsc1_lt : m1.2.2 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt hsc1_le2 (add_lt_of_add hreq (by decide : 2 < 6))
  let d := UInt16.ofNat vs.length
  let tlo := UInt16.ofNat m1.2.2
  have hdu : d.toNat = vs.length := u16_eq_of_lt hvs_lt h65
  have htlo : tlo.toNat = m1.2.2 := u16_eq_of_lt hsc1_lt h65
  have hdu_ge : vs.length ≤ d.toNat := hdu ▸ Nat.le_refl _
  have htlo_ge : vs.length ≤ tlo.toNat := htlo ▸ Nat.le_of_lt hsc1_ge1
  have hne_tlo_a : tlo.toNat ≠ m1.2.1.toNat := htlo ▸ hsc1.symm ▸ Nat.ne_of_gt hlt1
  have hne_d_tlo : d.toNat ≠ tlo.toNat := ne_of_eq_lt hdu htlo hsc1_ge1
  have hamt64 : amt < 64 := Nat.lt_trans hamt hn64
  have hsub64 : n - amt < 64 := Nat.lt_of_le_of_lt (Nat.sub_le n amt) hn64
  rcases codeSliceAt_cons.mp (codeSliceAt_append_right hcode) with ⟨hg0, hc1⟩
  rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
  rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
  have hg3 := codeSliceAt_singleton_get hc3
  let s1 : AVM.State := { s with pc := s.pc + m1.1.length, frame := f1 }
  let vlo := if isLeft then encVal va <<< UInt64.ofNat amt else encVal va >>> UInt64.ofNat amt
  let vhi :=
    if isLeft then encVal va >>> UInt64.ofNat (n - amt) else encVal va <<< UInt64.ofNat (n - amt)
  have hs0 : RB64.step R s1 = .next
      { s1 with pc := s1.pc + 1, frame := AVM.frameSet f1 tlo vlo } := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg0 ⊢
      have hs := step_of_codeAt_srli (s := s1) hg0
      rw [show s1.frame = f1 from rfl, hga, u8_and63_ofNat_toUInt64 hamt64] at hs
      exact hs
    · simp only [↓reduceIte] at hg0 ⊢
      have hs := step_of_codeAt_slli (s := s1) hg0
      rw [show s1.frame = f1 from rfl, hga, u8_and63_ofNat_toUInt64 hamt64] at hs
      exact hs
  let f2 := AVM.frameSet f1 tlo vlo
  let s2 : AVM.State := { s1 with pc := s1.pc + 1, frame := f2 }
  have hflen2 : f2.length = info.numSlots.toNat := fset_len hflen1
  have hga2 : AVM.frameGet f2 m1.2.1 = encVal va := by rw [frameGet_frameSet_ne _ hne_tlo_a, hga]
  have hs1 : RB64.step R s2 = .next { s2 with pc := s2.pc + 1, frame := AVM.frameSet f2 d vhi } :=
    by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg1 ⊢
      have hs := step_of_codeAt_slli (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
      rw [show s2.frame = f2 from rfl, hga2, u8_and63_ofNat_toUInt64 hsub64] at hs
      exact hs
    · simp only [↓reduceIte] at hg1 ⊢
      have hs := step_of_codeAt_srli (s := s2) (by simpa only [s2, s1, Nat.add_assoc] using hg1)
      rw [show s2.frame = f2 from rfl, hga2, u8_and63_ofNat_toUInt64 hsub64] at hs
      exact hs
  let f3 := AVM.frameSet f2 d vhi
  let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
  have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
  have hs2 := step_of_codeAt_or (s := s3) (by simpa only [s3, s2, s1, Nat.add_assoc] using hg2)
  have htlo3 : AVM.frameGet f3 tlo = vlo := by
    rw [frameGet_frameSet_ne _ hne_d_tlo]; exact fg_self_eq _ htlo hflen1 hsc1_lt
  have hd3 : AVM.frameGet f3 d = vhi := fg_self_eq _ hdu hflen2 hvs_lt
  rw [show s3.frame = f3 from rfl, htlo3, hd3] at hs2
  let f4 := AVM.frameSet f3 d (vlo ||| vhi)
  let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
  have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
  have hs3 := step_of_codeAt_andi (s :=
    s4) (by simpa only [s4, s3, s2, s1, Nat.add_assoc] using hg3)
  have hd4 : AVM.frameGet f4 d = vlo ||| vhi := fg_self_eq _ hdu hflen3 hvs_lt
  rw [show s4.frame = f4 from rfl, hd4, hres] at hs3
  let f5 := AVM.frameSet f4 d (encVal vr)
  have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
  have hrAll := reachIn_trans hr1 (reachIn_trans (reachIn_step hs0)
    (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2) (reachIn_step hs3))))
  have hpres5 : ∀ k, k < vs.length → f5[k]? = s.frame[k]? := fun k hk =>
    (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
      ((fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ htlo_ge hk).trans
        (hpres1 k (Nat.lt_succ_of_lt hk)))))
  have hv5 : f5[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen4 hvs_lt
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact ⟨f5, by simpa only [s4, s3, s2, s1, Nat.add_assoc] using hrAll, hflen5, hreq1,
    envRel_push1 hrel (hflen5.trans hlen.symm) (hlen.symm ▸ hvs_lt)
      (Nat.lt_trans hvs_lt h65) hpres5 vr hv5,
    hpres5⟩

private theorem reachIn_rot_sub64_var {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {n : Nat} (hn0 : 0 < n) (hn64 : n < 64)
    (a : Arg K (.bits n)) (j : Nat) (va vb vr : Val (.bits n))
    (isLeft : Bool)
    (hres :
      let amt := encVal vb % UInt64.ofNat n
      let rsh := UInt64.ofNat n - amt
      ((if isLeft then encVal va <<< amt else encVal va >>> amt) |||
       (if isLeft then encVal va >>> rsh else encVal va <<< rsh)) &&&
      widthMask n = encVal vr)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (let d := UInt16.ofNat vs.length
       let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
       let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
       let tn := UInt16.ofNat sc2
       let tamt := UInt16.ofNat (sc2 + 1)
       let trsh := UInt16.ofNat (sc2 + 2)
       let tlo := UInt16.ofNat (sc2 + 3)
       pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
         if isLeft then .sll tlo sa tamt else .srl tlo sa tamt,
         if isLeft then .srl d sa trsh else .sll d sa trsh,
         .or d tlo d, .andi d d (widthMask n)]))
    (hrel : EnvRel vs s.frame) (hreq : vs.length + 6 ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (ha : evalArg vs a = some va) (hb : evalArg vs (.var j : Arg K (.bits n)) = some vb) :
    let d := UInt16.ofNat vs.length
    let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
    let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1 (.var j : Arg K (.bits n))
    let tn := UInt16.ofNat sc2
    let tamt := UInt16.ofNat (sc2 + 1)
    let trsh := UInt16.ofNat (sc2 + 2)
    let tlo := UInt16.ofNat (sc2 + 3)
    let code := pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
      if isLeft then .sll tlo sa tamt else .srl tlo sa tamt,
      if isLeft then .srl d sa trsh else .sll d sa trsh,
      .or d tlo d, .andi d d (widthMask n)]
    ∃ frame',
      RB64.ReachIn R code.length s { s with pc := s.pc + code.length, frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup (as := [.bits n]) (vr, ()) vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  dsimp only at hcode ⊢
  have hca := argImmCost_le_one a
  let m1 := QbeToRB64.materializeArg vs.length (vs.length + 1) a
  let m2 := QbeToRB64.materializeArg vs.length m1.2.2 (.var j : Arg K (.bits n))
  let d := UInt16.ofNat vs.length
  let tn := UInt16.ofNat m2.2.2
  let tamt := UInt16.ofNat (m2.2.2 + 1)
  let trsh := UInt16.ofNat (m2.2.2 + 2)
  let tlo := UInt16.ofNat (m2.2.2 + 3)
  have hcode' : RB64.CodeSliceAt R.code s.pc
      ((m1.1 ++ m2.1) ++ [.movi tn n.toUInt64, .uremt tamt m2.2.1 tn, .sub trsh tn tamt,
        if isLeft then .sll tlo m1.2.1 tamt else .srl tlo m1.2.1 tamt,
        if isLeft then .srl d m1.2.1 trsh else .sll d m1.2.1 trsh,
        .or d tlo d, .andi d d (widthMask n)]) := by
    simpa only [List.append_assoc] using hcode
  have hcb0 : argImmCost (.var j : Arg K (.bits n)) = 0 := rfl
  rcases reachIn_mat2 a (.var j) va vb (codeSliceAt_append_left hcode') hrel ha hb
      (Nat.le_succ _) (by rw [hcb0, Nat.add_zero]; exact add_imm1_le hca hreq (by decide))
      h65 hlen with
    ⟨f2, hr2, hflen2, _, hpres2, hga, hgb, hlt1, hlt2, hsc2⟩
  have hsc2' : m2.2.2 = vs.length + 1 + argImmCost a := by
    simpa only [hcb0, Nat.add_zero] using hsc2
  have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
  have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
  have hsc2_le2 : m2.2.2 ≤ vs.length + 2 :=
    hsc2'.symm ▸ Nat.le_trans (Nat.add_le_add_left hca _)
      (by rw [Nat.add_assoc]; exact Nat.le_refl _)
  have hsc2_ge1 : vs.length + 1 ≤ m2.2.2 := hsc2'.symm ▸ Nat.le_add_right _ _
  have hsc2_lt : m2.2.2 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt hsc2_le2 (add_lt_of_add hreq (by decide : 2 < 6))
  have hsc21_lt : m2.2.2 + 1 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hsc2_le2 1)
      (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 3 < 6))
  have hsc22_lt : m2.2.2 + 2 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hsc2_le2 2)
      (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 4 < 6))
  have hsc23_lt : m2.2.2 + 3 < info.numSlots.toNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hsc2_le2 3)
      (by rw [Nat.add_assoc]; exact add_lt_of_add hreq (by decide : 5 < 6))
  have hdu : d.toNat = vs.length := u16_eq_of_lt hvs_lt h65
  have htn : tn.toNat = m2.2.2 := u16_eq_of_lt hsc2_lt h65
  have htamt : tamt.toNat = m2.2.2 + 1 := u16_eq_of_lt hsc21_lt h65
  have htrsh : trsh.toNat = m2.2.2 + 2 := u16_eq_of_lt hsc22_lt h65
  have htlo : tlo.toNat = m2.2.2 + 3 := u16_eq_of_lt hsc23_lt h65
  have hdu_ge : vs.length ≤ d.toNat := hdu ▸ Nat.le_refl _
  have htn_ge : vs.length ≤ tn.toNat := htn ▸ Nat.le_of_lt hsc2_ge1
  have htamt_ge : vs.length ≤ tamt.toNat := Nat.le_trans htn_ge (htn ▸ htamt ▸ Nat.le_succ _)
  have htrsh_ge : vs.length ≤ trsh.toNat := Nat.le_trans htamt_ge (htamt ▸ htrsh ▸ Nat.le_succ _)
  have htlo_ge : vs.length ≤ tlo.toNat := Nat.le_trans htrsh_ge (htrsh ▸ htlo ▸ Nat.le_succ _)
  have hlt1' : m1.2.1.toNat < m2.2.2 := hlt1
  have hlt2' : m2.2.1.toNat < m2.2.2 := hlt2
  have hcTail := codeSliceAt_append_right hcode'
  rw [List.length_append] at hcTail
  rcases codeSliceAt_cons.mp hcTail with ⟨hg0, hc1⟩
  rcases codeSliceAt_cons.mp hc1 with ⟨hg1, hc2⟩
  rcases codeSliceAt_cons.mp hc2 with ⟨hg2, hc3⟩
  rcases codeSliceAt_cons.mp hc3 with ⟨hg3, hc4⟩
  rcases codeSliceAt_cons.mp hc4 with ⟨hg4, hc5⟩
  rcases codeSliceAt_cons.mp hc5 with ⟨hg5, hc6⟩
  have hg6 := codeSliceAt_singleton_get hc6
  let s2 : AVM.State := { s with pc := s.pc + (m1.1.length + m2.1.length), frame := f2 }
  have hs0 := step_of_codeAt_movi (s := s2) hg0
  let f3 := AVM.frameSet f2 tn n.toUInt64
  let s3 : AVM.State := { s2 with pc := s2.pc + 1, frame := f3 }
  have hflen3 : f3.length = info.numSlots.toNat := fset_len hflen2
  have hs1 := step_of_codeAt_uremt (s := s3) (by simpa only [s3, s2, Nat.add_assoc] using hg1)
  have hnz : (n.toUInt64 == 0) = false := u64_nat_ne_zero hn0 (Nat.le_of_lt hn64)
  have htn3 : AVM.frameGet f3 tn = n.toUInt64 := fg_self_eq _ htn hflen2 hsc2_lt
  have hgb3 : AVM.frameGet f3 m2.2.1 = encVal vb := by
    rw [frameGet_frameSet_ne _ (htn ▸ Nat.ne_of_gt hlt2'), hgb]
  rw [show s3.frame = f3 from rfl, htn3, hgb3, hnz] at hs1
  simp only [Bool.false_eq_true, ↓reduceIte] at hs1
  let amtv := encVal vb % UInt64.ofNat n
  let rshv := UInt64.ofNat n - amtv
  let f4 := AVM.frameSet f3 tamt amtv
  let s4 : AVM.State := { s3 with pc := s3.pc + 1, frame := f4 }
  have hflen4 : f4.length = info.numSlots.toNat := fset_len hflen3
  have hs2 := step_of_codeAt_sub (s := s4) (by simpa only [s4, s3, s2, Nat.add_assoc] using hg2)
  have htn4 : AVM.frameGet f4 tn = UInt64.ofNat n := by
    rw [frameGet_frameSet_ne _ (ne_of_eq_gt htamt htn (Nat.lt_succ_self _)), htn3]
  have htamt4 : AVM.frameGet f4 tamt = amtv := fg_self_eq _ htamt hflen3 hsc21_lt
  rw [show s4.frame = f4 from rfl, htn4, htamt4] at hs2
  let f5 := AVM.frameSet f4 trsh rshv
  let s5 : AVM.State := { s4 with pc := s4.pc + 1, frame := f5 }
  have hflen5 : f5.length = info.numSlots.toNat := fset_len hflen4
  have hn_u64 : n < 2 ^ 64 := Nat.lt_trans hn64 (by decide)
  have hamt_lt : amtv.toNat < n := by
    dsimp only [amtv]
    rw [UInt64.toNat_mod, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn_u64]
    exact Nat.mod_lt _ hn0
  have hamt_lt64 : amtv.toNat < 64 := Nat.lt_trans hamt_lt hn64
  have hrsh_lt : rshv.toNat < 64 := by
    dsimp only [rshv]
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn_u64]
      exact Nat.le_of_lt hamt_lt), UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn_u64]
    exact Nat.lt_of_le_of_lt (Nat.sub_le n _) hn64
  have hga5 : AVM.frameGet f5 m1.2.1 = encVal va := by
    rw [frameGet_frameSet_ne _
        (htrsh ▸ Nat.ne_of_gt (Nat.lt_trans hlt1' (Nat.lt_add_of_pos_right (by decide)))),
      frameGet_frameSet_ne _ (htamt ▸ Nat.ne_of_gt (Nat.lt_succ_of_lt hlt1')),
      frameGet_frameSet_ne _ (htn ▸ Nat.ne_of_gt hlt1'), hga]
  have htamt5 : AVM.frameGet f5 tamt = amtv := by
    rw [frameGet_frameSet_ne _ (ne_of_eq_gt htrsh htamt (Nat.lt_succ_self _)), htamt4]
  let vlo := if isLeft then encVal va <<< amtv else encVal va >>> amtv
  let vhi := if isLeft then encVal va >>> rshv else encVal va <<< rshv
  have hs3 : RB64.step R s5 = .next
      { s5 with pc := s5.pc + 1, frame := AVM.frameSet f5 tlo vlo } := by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg3 ⊢
      have hs := step_of_codeAt_srl (s :=
        s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
      rw [show s5.frame = f5 from rfl, hga5, htamt5, u64_and63_of_lt hamt_lt64] at hs; exact hs
    · simp only [↓reduceIte] at hg3 ⊢
      have hs := step_of_codeAt_sll (s :=
        s5) (by simpa only [s5, s4, s3, s2, Nat.add_assoc] using hg3)
      rw [show s5.frame = f5 from rfl, hga5, htamt5, u64_and63_of_lt hamt_lt64] at hs; exact hs
  let f6 := AVM.frameSet f5 tlo vlo
  let s6 : AVM.State := { s5 with pc := s5.pc + 1, frame := f6 }
  have hflen6 : f6.length = info.numSlots.toNat := fset_len hflen5
  have hga6 : AVM.frameGet f6 m1.2.1 = encVal va := by
    rw [frameGet_frameSet_ne _
        (htlo ▸ Nat.ne_of_gt (Nat.lt_trans hlt1' (Nat.lt_add_of_pos_right (by decide)))),
      hga5]
  have htrsh6 : AVM.frameGet f6 trsh = rshv := by
    rw [frameGet_frameSet_ne _ (ne_of_eq_gt htlo htrsh (Nat.lt_succ_self _))]
    exact fg_self_eq _ htrsh hflen4 hsc22_lt
  have hs4 : RB64.step R s6 = .next { s6 with pc := s6.pc + 1, frame := AVM.frameSet f6 d vhi } :=
    by
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg4 ⊢
      have hs := step_of_codeAt_sll (s :=
        s6) (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
      rw [show s6.frame = f6 from rfl, hga6, htrsh6, u64_and63_of_lt hrsh_lt] at hs; exact hs
    · simp only [↓reduceIte] at hg4 ⊢
      have hs := step_of_codeAt_srl (s :=
        s6) (by simpa only [s6, s5, s4, s3, s2, Nat.add_assoc] using hg4)
      rw [show s6.frame = f6 from rfl, hga6, htrsh6, u64_and63_of_lt hrsh_lt] at hs; exact hs
  let f7 := AVM.frameSet f6 d vhi
  let s7 : AVM.State := { s6 with pc := s6.pc + 1, frame := f7 }
  have hflen7 : f7.length = info.numSlots.toNat := fset_len hflen6
  have hs5 := step_of_codeAt_or (s :=
    s7) (by simpa only [s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg5)
  have htlo7 : AVM.frameGet f7 tlo = vlo := by
    rw [frameGet_frameSet_ne _
      (ne_of_eq_lt hdu htlo (Nat.lt_trans hsc2_ge1 (Nat.lt_add_of_pos_right (by decide))))]
    exact fg_self_eq _ htlo hflen5 hsc23_lt
  have hd7 : AVM.frameGet f7 d = vhi := fg_self_eq _ hdu hflen6 hvs_lt
  rw [show s7.frame = f7 from rfl, htlo7, hd7] at hs5
  let f8 := AVM.frameSet f7 d (vlo ||| vhi)
  let s8 : AVM.State := { s7 with pc := s7.pc + 1, frame := f8 }
  have hflen8 : f8.length = info.numSlots.toNat := fset_len hflen7
  have hs6 := step_of_codeAt_andi (s := s8)
    (by simpa only [s8, s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hg6)
  have hd8 : AVM.frameGet f8 d = vlo ||| vhi := fg_self_eq _ hdu hflen7 hvs_lt
  rw [show s8.frame = f8 from rfl, hd8, hres] at hs6
  let f9 := AVM.frameSet f8 d (encVal vr)
  have hflen9 : f9.length = info.numSlots.toNat := fset_len hflen8
  have hrAll := reachIn_trans hr2 (reachIn_trans (reachIn_step hs0)
    (reachIn_trans (reachIn_step hs1) (reachIn_trans (reachIn_step hs2)
      (reachIn_trans (reachIn_step hs3) (reachIn_trans (reachIn_step hs4)
        (reachIn_trans (reachIn_step hs5) (reachIn_step hs6)))))))
  have hpres9 : ∀ k, k < vs.length → f9[k]? = s.frame[k]? := fun k hk =>
    (fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ hdu_ge hk).trans
      ((fset_ne_lt _ hdu_ge hk).trans ((fset_ne_lt _ htlo_ge hk).trans
        ((fset_ne_lt _ htrsh_ge hk).trans ((fset_ne_lt _ htamt_ge hk).trans
          ((fset_ne_lt _ htn_ge hk).trans (hpres2 k (Nat.lt_succ_of_lt hk))))))))
  have hv9 : f9[vs.length]? = some (encVal vr) := fset_self_at _ hdu hflen8 hvs_lt
  simp only [List.length_append, List.length_cons, List.length_nil]
  exact ⟨f9, by simpa only [s8, s7, s6, s5, s4, s3, s2, Nat.add_assoc] using hrAll, hflen9, hreq1,
    envRel_push1 hrel (hflen9.trans hlen.symm) (hlen.symm ▸ hvs_lt)
      (Nat.lt_trans hvs_lt h65) hpres9 vr hv9,
    hpres9⟩

public theorem emitOp_rotl_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.rotl t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.rotl t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.rotl t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.rotl t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.rotl t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.rotl t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.rotl t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.rotl t) (opRB64Supported_eq (.rotl t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_rotl_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : rotlWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_rotl_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    dsimp only [Ty.wordWidth] at hsim
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, ↓reduceIte] at hreq
        have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
        have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
        have hvs65 : vs.length < 65536 := Nat.lt_trans hvs_lt h65
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_eq_of_lt hvs_lt h65
        have hdu_ge : vs.length ≤ (UInt16.ofNat vs.length).toNat := Nat.le_of_eq hdu.symm
        have hrol : evalRol64 (encVal va) (encVal vb) = encVal vr := by
          rw [evalRol64_eq_rotlWord64, encVal_eq_enc]; exact hsim.1
        cases a with
        | imm c1 =>
          cases b with
          | imm c2 =>
            dsimp only [evalArg] at ha hb
            injection ha with ha; subst ha; injection hb with hb; subst hb
            have hv : evalRotl 64 RB64.mask64 (encVal c1) (encVal c2) = encVal vr := by
              rw [← widthMask_64, show (64 : UInt8) = UInt8.ofNat 64 from rfl,
                encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
                evalRotl_eq_rotlWord (by decide) (Nat.le_refl 64) c1 c2]
              exact hsim.1
            exact reachIn_emitMovi h65 s vs vr _ hv hcode hrel hreq1 hlen
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.imm c1) (.var j) va vb vr .rol
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_rol hg; rw [hga, hgb, hrol] at hs; exact hs)
              hcode hrel hreq hlen ha hb
        | var i =>
          cases b with
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.var i) (.var j) va vb vr .rol
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_rol hg; rw [hga, hgb, hrol] at hs; exact hs)
              hcode hrel hreq hlen ha hb
          | imm c =>
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hla := envRel_lookupV hrel hvs65 ha
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              let amt := c.toNat % 64
              let sa := slotOf vs.length i
              if amt == 0 then [.mov d sa] else [.rori d sa (UInt8.ofNat (64 - amt))]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            by_cases hamt : c.toNat % 64 = 0
            · have hb0 : (c.toNat % 64 == 0) = true := beq_iff_eq.mpr hamt
              simp only [hb0, ↓reduceIte] at hcode ⊢
              have hv : encVal va = encVal vr := by
                have hmod : enc (.bits 64) c % 64 = 0 := by
                  apply UInt64.toNat.inj
                  rw [UInt64.toNat_mod, enc_bits_toNat (Nat.le_refl 64),
                    show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_zero]
                  exact hamt
                rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
                simp [rotlWord, hmod]
              have hs := step_of_codeAt_mov (codeSliceAt_singleton_get hcode)
              rw [hla, hv] at hs
              exact ⟨_, reachIn_step hs, fset_len hlen, hreq1,
                envRel_cons hrel (hlen.symm ▸ hvs_lt) hvs65 (.bits 64) vr,
                fun k hk => fset_ne_lt _ hdu_ge hk⟩
            · have hb0 : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
              have hs := step_of_codeAt_rori (codeSliceAt_singleton_get hcode)
              have hri : evalRori64 (UInt8.ofNat (64 - c.toNat % 64)) (encVal va) = encVal vr := by
                rw [evalRori64_rotl64 va c (Nat.pos_of_ne_zero hamt), encVal_eq_enc]; exact hsim.1
              rw [hla, hri] at hs
              exact ⟨_, reachIn_step hs, fset_len hlen, hreq1,
                envRel_cons hrel (hlen.symm ▸ hvs_lt) hvs65 (.bits 64) vr,
                fun k hk => fset_ne_lt _ hdu_ge hk⟩
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq
        have hemit_rotl : QbeToRB64.emitOp vs.length
            ⟨.rotl (.bits n), (a, b, ())⟩ =
            match b with
            | .imm c =>
              let amt := c.toNat % n
              if amt == 0 then QbeToRB64.emitMoveArg vs.length a
              else
                let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let tlo := UInt16.ofNat sc1
                pre ++ [.slli tlo sa (UInt8.ofNat amt),
                  .srli (UInt16.ofNat vs.length) sa (UInt8.ofNat (n - amt)),
                  .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                  .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)]
            | .var j =>
              let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
              let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1
                (.var j : Arg K (.bits n))
              let tn := UInt16.ofNat sc2
              let tamt := UInt16.ofNat (sc2 + 1)
              let trsh := UInt16.ofNat (sc2 + 2)
              let tlo := UInt16.ofNat (sc2 + 3)
              pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
                .sll tlo sa tamt, .srl (UInt16.ofNat vs.length) sa trsh,
                .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)] := by
          cases a <;> cases b <;>
            (change (if n == 0 then _ else if n == 64 then _ else _) = _;
             simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte])
        rw [hemit_rotl] at hcode ⊢
        cases b with
        | imm c =>
          dsimp only [evalArg] at hb; injection hb with hb; subst hb
          dsimp only at hcode ⊢
          by_cases hamt : c.toNat % n = 0
          · have hb0 : (c.toNat % n == 0) = true := beq_iff_eq.mpr hamt
            simp only [hb0, ↓reduceIte] at hcode ⊢
            have hv : encVal vr = encVal va := by
              have hmod : enc (.bits n) c % UInt64.ofNat n = 0 := by
                apply UInt64.toNat.inj
                rw [UInt64.toNat_mod, enc_bits_toNat hsup, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (Nat.lt_trans hnlt64 (by decide)), UInt64.toNat_zero]
                exact hamt
              rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
              simp [rotlWord, hn0, hmod]
            exact reachIn_emitMoveArg h65 s vs a va vr hv hcode hrel (lt_of_add hreq) hlen ha
          · have hb0 : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hres : ((encVal va <<< UInt64.ofNat (c.toNat % n)) |||
                (encVal va >>> UInt64.ofNat (n - c.toNat % n))) &&& widthMask n = encVal vr := by
              have h0 := evalRotlI_eq_rotlWord hpos hsup va c
              rw [hsim.1, ← encVal_eq_enc vr] at h0
              rw [← h0]; dsimp only [evalRotlI]
              have hlt : c.toNat % n < n := Nat.mod_lt _ hpos
              have hsub : (UInt8.ofNat n - UInt8.ofNat (c.toNat % n)).toUInt64 =
                  UInt64.ofNat (n - c.toNat % n) := u8_sub_toUInt64 (Nat.le_of_lt hlt) hnlt64
              rw [u8_ofNat_toUInt64 (Nat.lt_trans (Nat.lt_trans hlt hnlt64) (by decide)),
                hsub, encVal_eq_enc]
            exact reachIn_rot_sub64_imm h65 s vs hpos hnlt64 a va vr (c.toNat % n)
              (Nat.pos_of_ne_zero hamt) (Nat.mod_lt _ hpos) true hres hcode hrel hreq hlen ha
        | var j =>
          dsimp only at hcode ⊢
          have hres : ((encVal va <<< (encVal vb % UInt64.ofNat n)) |||
              (encVal va >>> (UInt64.ofNat n - encVal vb % UInt64.ofNat n))) &&&
              widthMask n = encVal vr := by
            have h0 := evalRotl_eq_rotlWord hpos hsup va vb
            rw [hsim.1, ← encVal_eq_enc vr] at h0
            rw [← h0]; dsimp only [evalRotl]
            rw [u8_ofNat_toUInt64 (Nat.lt_trans hnlt64 (by decide)), encVal_eq_enc, encVal_eq_enc]
          exact reachIn_rot_sub64_var h65 s vs hpos hnlt64 a j va vb vr true
            hres hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

public theorem emitOp_rotr_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536)
    (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a b : Arg K t) (r : Tup Val [t])
    (hsup : opRB64Supported (.rotr t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc
      (QbeToRB64.emitOp vs.length ⟨.rotr t, (a, b, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.rotr t, (a, b, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.rotr t, (a, b, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.rotr t, (a, b, ())⟩).length s
        { s with
          pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.rotr t, (a, b, ())⟩).length
          frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧
      vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧
      (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.rotr t) (a, b, ()) r heval with ⟨xs, hxs, hceval⟩
  have hsim := opSim (.rotr t) (opRB64Supported_eq (.rotr t) ▸ hsup) xs r hceval
  rcases xs with ⟨va, vb, ⟨⟩⟩; rcases r with ⟨vr, ⟨⟩⟩
  rcases evalArgs_two hxs with ⟨ha, hb⟩
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  cases t with
  | bool =>
    rw [opReqSlots_rotr_bool] at hreq
    have hval : encVal vr = encVal va := by
      have h0 : rotrWord 1 (enc .bool va) (enc .bool vb) = enc .bool vr := hsim.1
      rw [← encVal_eq_enc va, ← encVal_eq_enc vb, ← encVal_eq_enc vr] at h0
      rw [← h0]; cases va <;> cases vb <;> decide
    exact reachIn_emitMoveArg h65 s vs a va vr hval hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_rotr_bits] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    dsimp only [Ty.wordWidth] at hsim
    by_cases hn0 : n = 0
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte] at hreq
      exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hne0 : (n == 0) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hreq
      by_cases hn64 : n = 64
      · subst hn64
        simp only [beq_self_eq_true, ↓reduceIte] at hreq
        have hvs_lt : vs.length < info.numSlots.toNat := lt_of_add hreq
        have hreq1 : vs.length + 1 ≤ info.numSlots.toNat := hvs_lt
        have hvs65 : vs.length < 65536 := Nat.lt_trans hvs_lt h65
        have hdu : (UInt16.ofNat vs.length).toNat = vs.length := u16_eq_of_lt hvs_lt h65
        have hdu_ge : vs.length ≤ (UInt16.ofNat vs.length).toNat := Nat.le_of_eq hdu.symm
        have hror : evalRor64 (encVal va) (encVal vb) = encVal vr := by
          rw [evalRor64_eq_rotrWord64, encVal_eq_enc]; exact hsim.1
        cases a with
        | imm c1 =>
          cases b with
          | imm c2 =>
            dsimp only [evalArg] at ha hb
            injection ha with ha; subst ha; injection hb with hb; subst hb
            have hv : evalRotr 64 RB64.mask64 (encVal c1) (encVal c2) = encVal vr := by
              rw [← widthMask_64, show (64 : UInt8) = UInt8.ofNat 64 from rfl,
                encVal_eq_enc, encVal_eq_enc, encVal_eq_enc,
                evalRotr_eq_rotrWord (by decide) (Nat.le_refl 64) c1 c2]
              exact hsim.1
            exact reachIn_emitMovi h65 s vs vr _ hv hcode hrel hreq1 hlen
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.imm c1) (.var j) va vb vr .ror
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_ror hg; rw [hga, hgb, hror] at hs; exact hs)
              hcode hrel hreq hlen ha hb
        | var i =>
          cases b with
          | var j =>
            exact reachIn_emitBinNoImm h65 s vs (.var i) (.var j) va vb vr .ror
              (fun st _ _ _ hg hga hgb => by
                have hs := step_of_codeAt_ror hg; rw [hga, hgb, hror] at hs; exact hs)
              hcode hrel hreq hlen ha hb
          | imm c =>
            dsimp only [evalArg] at hb; injection hb with hb; subst hb
            have hla := envRel_lookupV hrel hvs65 ha
            let code : List RB64.Instr :=
              let d := UInt16.ofNat vs.length
              let amt := c.toNat % 64
              let sa := slotOf vs.length i
              if amt == 0 then [.mov d sa] else [.rori d sa (UInt8.ofNat amt)]
            change RB64.CodeSliceAt R.code s.pc code at hcode
            change ∃ frame', RB64.ReachIn R code.length s
              { s with pc := s.pc + code.length, frame := frame' } ∧ _
            dsimp only [code] at hcode ⊢
            by_cases hamt : c.toNat % 64 = 0
            · have hb0 : (c.toNat % 64 == 0) = true := beq_iff_eq.mpr hamt
              simp only [hb0, ↓reduceIte] at hcode ⊢
              have hv : encVal va = encVal vr := by
                have hmod : enc (.bits 64) c % 64 = 0 := by
                  apply UInt64.toNat.inj
                  rw [UInt64.toNat_mod, enc_bits_toNat (Nat.le_refl 64),
                    show (64 : UInt64).toNat = 64 by decide, UInt64.toNat_zero]
                  exact hamt
                rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
                simp [rotrWord, hmod]
              have hs := step_of_codeAt_mov (codeSliceAt_singleton_get hcode)
              rw [hla, hv] at hs
              exact ⟨_, reachIn_step hs, fset_len hlen, hreq1,
                envRel_cons hrel (hlen.symm ▸ hvs_lt) hvs65 (.bits 64) vr,
                fun k hk => fset_ne_lt _ hdu_ge hk⟩
            · have hb0 : (c.toNat % 64 == 0) = false := beq_false_of_ne hamt
              simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
              have hs := step_of_codeAt_rori (codeSliceAt_singleton_get hcode)
              have hri : evalRori64 (UInt8.ofNat (c.toNat % 64)) (encVal va) = encVal vr := by
                rw [evalRori64_rotr64 va c, encVal_eq_enc]; exact hsim.1
              rw [hla, hri] at hs
              exact ⟨_, reachIn_step hs, fset_len hlen, hreq1,
                envRel_cons hrel (hlen.symm ▸ hvs_lt) hvs65 (.bits 64) vr,
                fun k hk => fset_ne_lt _ hdu_ge hk⟩
      · have hne64 : (n == 64) = false := beq_false_of_ne hn64
        have hnlt64 : n < 64 := Nat.lt_of_le_of_ne hsup hn64
        simp only [hne64, Bool.false_eq_true, ↓reduceIte] at hreq
        have hemit_rotr : QbeToRB64.emitOp vs.length
            ⟨.rotr (.bits n), (a, b, ())⟩ =
            match b with
            | .imm c =>
              let amt := c.toNat % n
              if amt == 0 then QbeToRB64.emitMoveArg vs.length a
              else
                let (pre, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
                let tlo := UInt16.ofNat sc1
                pre ++ [.srli tlo sa (UInt8.ofNat amt),
                  .slli (UInt16.ofNat vs.length) sa (UInt8.ofNat (n - amt)),
                  .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                  .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)]
            | .var j =>
              let (pre1, sa, sc1) := QbeToRB64.materializeArg vs.length (vs.length + 1) a
              let (pre2, sb, sc2) := QbeToRB64.materializeArg vs.length sc1
                (.var j : Arg K (.bits n))
              let tn := UInt16.ofNat sc2
              let tamt := UInt16.ofNat (sc2 + 1)
              let trsh := UInt16.ofNat (sc2 + 2)
              let tlo := UInt16.ofNat (sc2 + 3)
              pre1 ++ pre2 ++ [.movi tn n.toUInt64, .uremt tamt sb tn, .sub trsh tn tamt,
                .srl tlo sa tamt, .sll (UInt16.ofNat vs.length) sa trsh,
                .or (UInt16.ofNat vs.length) tlo (UInt16.ofNat vs.length),
                .andi (UInt16.ofNat vs.length) (UInt16.ofNat vs.length) (widthMask n)] := by
          cases a <;> cases b <;>
            (change (if n == 0 then _ else if n == 64 then _ else _) = _;
             simp only [hne0, hne64, Bool.false_eq_true, ↓reduceIte])
        rw [hemit_rotr] at hcode ⊢
        cases b with
        | imm c =>
          dsimp only [evalArg] at hb; injection hb with hb; subst hb
          dsimp only at hcode ⊢
          by_cases hamt : c.toNat % n = 0
          · have hb0 : (c.toNat % n == 0) = true := beq_iff_eq.mpr hamt
            simp only [hb0, ↓reduceIte] at hcode ⊢
            have hv : encVal vr = encVal va := by
              have hmod : enc (.bits n) c % UInt64.ofNat n = 0 := by
                apply UInt64.toNat.inj
                rw [UInt64.toNat_mod, enc_bits_toNat hsup, UInt64.toNat_ofNat',
                  Nat.mod_eq_of_lt (Nat.lt_trans hnlt64 (by decide)), UInt64.toNat_zero]
                exact hamt
              rw [encVal_eq_enc, encVal_eq_enc, ← hsim.1]
              simp [rotrWord, hn0, hmod]
            exact reachIn_emitMoveArg h65 s vs a va vr hv hcode hrel (lt_of_add hreq) hlen ha
          · have hb0 : (c.toNat % n == 0) = false := beq_false_of_ne hamt
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
            have hres : ((encVal va >>> UInt64.ofNat (c.toNat % n)) |||
                (encVal va <<< UInt64.ofNat (n - c.toNat % n))) &&& widthMask n = encVal vr := by
              have h0 := evalRotrI_eq_rotrWord hpos hsup va c
              rw [hsim.1, ← encVal_eq_enc vr] at h0
              rw [← h0]; dsimp only [evalRotrI]
              have hlt : c.toNat % n < n := Nat.mod_lt _ hpos
              have hsub : (UInt8.ofNat n - UInt8.ofNat (c.toNat % n)).toUInt64 =
                  UInt64.ofNat (n - c.toNat % n) := u8_sub_toUInt64 (Nat.le_of_lt hlt) hnlt64
              rw [u8_ofNat_toUInt64 (Nat.lt_trans (Nat.lt_trans hlt hnlt64) (by decide)),
                hsub, encVal_eq_enc]
            exact reachIn_rot_sub64_imm h65 s vs hpos hnlt64 a va vr (c.toNat % n)
              (Nat.pos_of_ne_zero hamt) (Nat.mod_lt _ hpos) false hres hcode hrel hreq hlen ha
        | var j =>
          dsimp only at hcode ⊢
          have hres : ((encVal va >>> (encVal vb % UInt64.ofNat n)) |||
              (encVal va <<< (UInt64.ofNat n - encVal vb % UInt64.ofNat n))) &&&
              widthMask n = encVal vr := by
            have h0 := evalRotr_eq_rotrWord hpos hsup va vb
            rw [hsim.1, ← encVal_eq_enc vr] at h0
            rw [← h0]; dsimp only [evalRotr]
            rw [u8_ofNat_toUInt64 (Nat.lt_trans hnlt64 (by decide)), encVal_eq_enc, encVal_eq_enc]
          exact reachIn_rot_sub64_var h65 s vs hpos hnlt64 a j va vb vr false
            hres hcode hrel hreq hlen ha hb
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

/-! ## Per-Opcode Bit-Count Soundness (`bswap`, `clz`, `ctz`, `popcnt`) -/

public section

theorem emitOp_bswap_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    {t : Ty} (a : Arg K t) (r : Tup Val [t]) (hsup : opRB64Supported (.bswap t) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.bswap t, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.bswap t, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.bswap t, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.bswap t, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.bswap t, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.bswap t) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.bswap t) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [tyFiSupported_eq] at hsup
  cases t with
  | bool =>
    simp only [Ty.wordSupported, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
    exact reachIn_emitMoveArg h65 s vs a va vr (by rw [encVal_eq_enc, encVal_eq_enc, hsim.1])
      hcode hrel hreq hlen ha
  | bits n =>
    rw [opReqSlots_bswap] at hreq
    simp only [Ty.wordSupported, decide_eq_true_eq] at hsup
    simp only [Ty.wordSupported, hsup, decide_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hsim
    let nb := 8 * (n / 8)
    let code : List RB64.Instr :=
      let d := UInt16.ofNat vs.length
      if nb == 0 then [.movi d 0]
      else if nb == 64 then QbeToRB64.emitUnary vs.length a .rev8
      else QbeToRB64.emitUnary vs.length a
        (fun dst sa => .opt (.bswapw dst sa (UInt8.ofNat (64 - nb))))
    change RB64.CodeSliceAt R.code s.pc code at hcode
    change ∃ frame', RB64.ReachIn R code.length s
      { s with pc := s.pc + code.length, frame := frame' } ∧ _
    dsimp only [code] at hcode ⊢
    by_cases hnb0 : nb = 0
    · have hdiv0 : n / 8 = 0 := (Nat.mul_eq_zero.mp hnb0).resolve_left (by decide)
      simp only [hnb0, beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hvr : 0 = encVal vr := by
        rw [encVal_eq_enc, ← hsim.1]; simp [bswapWord, Ty.wordWidth, hdiv0, bswapBytes]
      exact reachIn_emitMovi h65 s vs vr 0 hvr hcode hrel hreq hlen
    · have hnbpos : 0 < nb := Nat.pos_of_ne_zero hnb0
      simp only [beq_false_of_ne hnb0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      have hx : bswap64 (encVal va) >>> (UInt8.ofNat (64 - nb)).toUInt64 = encVal vr := by
        rw [encVal_eq_enc, encVal_eq_enc, bswap64_shr_eq_bswapWord hnbpos hsup va]; exact hsim.1
      by_cases hnb64 : nb = 64
      · simp only [hnb64, beq_self_eq_true, ↓reduceIte] at hcode ⊢
        rw [hnb64, show (UInt8.ofNat (64 - 64)).toUInt64 = 0 by decide,
          UInt64.shiftRight_zero] at hx
        exact reachIn_emitUnary h65 s vs a va vr .rev8 bswap64
          (fun _ _ _ hg => step_of_codeAt_rev8 hg) hx hcode hrel hreq hlen ha
      · simp only [beq_false_of_ne hnb64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
        exact reachIn_emitUnary h65 s vs a va vr
          (fun dst sa => .opt (.bswapw dst sa (UInt8.ofNat (64 - nb))))
          (fun x => bswap64 x >>> (UInt8.ofNat (64 - nb)).toUInt64)
          (fun _ _ _ hg => step_of_codeAt_bswapw hg) hx hcode hrel hreq hlen ha
  | float _ | pair _ _ => simp [Ty.wordSupported] at hsup

theorem emitOp_clz_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.clz n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.clz n, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.clz n, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.clz n, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.clz n, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.clz n, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.clz n) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.clz n) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_clz] at hreq
  let code : List RB64.Instr :=
    let d := UInt16.ofNat vs.length
    if n == 0 then [.movi d 0]
    else if n == 64 then QbeToRB64.emitUnary vs.length a .clz
    else QbeToRB64.emitUnary vs.length a
      (fun dst sa => .opt (.clzw dst sa (UInt8.ofNat (64 - n))))
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hx : clz64 (encVal va) - (UInt8.ofNat (64 - n)).toUInt64 = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, clz64_sub_eq_clzAux hpos hsup va]; exact hsim.1
    by_cases hn64 : n = 64
    · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      rw [show (UInt8.ofNat 0).toUInt64 = 0 by decide, UInt64.sub_zero] at hx
      exact reachIn_emitUnary h65 s vs a va vr .clz clz64
        (fun _ _ _ hg => step_of_codeAt_clz hg) hx hcode hrel hreq hlen ha
    · simp only [beq_false_of_ne hn64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitUnary h65 s vs a va vr
        (fun dst sa => .opt (.clzw dst sa (UInt8.ofNat (64 - n))))
        (fun x => clz64 x - (UInt8.ofNat (64 - n)).toUInt64)
        (fun _ _ _ hg => step_of_codeAt_clzw hg) hx hcode hrel hreq hlen ha

theorem emitOp_ctz_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.ctz n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.ctz n, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.ctz n, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.ctz n, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.ctz n, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.ctz n, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.ctz n) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.ctz n) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_ctz] at hreq
  let code : List RB64.Instr :=
    let d := UInt16.ofNat vs.length
    if n == 0 then [.movi d 0]
    else if n == 64 then QbeToRB64.emitUnary vs.length a .ctz
    else QbeToRB64.emitUnary vs.length a (fun dst sa => .opt (.ctzw dst sa (UInt8.ofNat n)))
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hx : evalCtz (UInt8.ofNat n) (enc (.bits n) va) = encVal vr := by
      rw [encVal_eq_enc, evalCtz_eq_ctzAux hpos hsup va]; exact hsim.1
    by_cases hn64 : n = 64
    · subst hn64; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
      have hx64 : ctz64 (encVal va) = encVal vr := by
        rw [← hx, encVal_eq_enc]; dsimp only [evalCtz]
        rw [show (UInt8.ofNat 64).toUInt64 = (64 : UInt64) by decide]
        have hle : ¬ (ctz64 (enc (.bits 64) va) > (64 : UInt64)) := by
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, show (64 : UInt64).toNat = 64 by decide]
          exact Nat.not_lt_of_ge (ctz64_le_64 _)
        simp [hle]
      exact reachIn_emitUnary h65 s vs a va vr .ctz ctz64
        (fun _ _ _ hg => step_of_codeAt_ctz hg) hx64 hcode hrel hreq hlen ha
    · simp only [beq_false_of_ne hn64, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
      exact reachIn_emitUnary h65 s vs a va vr
        (fun dst sa => .opt (.ctzw dst sa (UInt8.ofNat n)))
        (evalCtz (UInt8.ofNat n)) (fun _ _ _ hg => step_of_codeAt_ctzw hg)
        (by rw [encVal_eq_enc]; exact hx) hcode hrel hreq hlen ha

theorem emitOp_popcnt_sound {R : RB64.Prog} {info : RB64.FnInfo}
    (h65 : info.numSlots.toNat < 65536) (s : AVM.State) (vs : List ((t : Ty) × Val t))
    (n : Nat) (a : Arg K (.bits n)) (r : Tup Val [.bits n])
    (hsup : opRB64Supported (.popcnt n) = true)
    (hcode : RB64.CodeSliceAt R.code s.pc (QbeToRB64.emitOp vs.length ⟨.popcnt n, (a, ())⟩))
    (hrel : EnvRel vs s.frame)
    (hreq : QbeToRB64.opReqSlots vs.length ⟨.popcnt n, (a, ())⟩ ≤ info.numSlots.toNat)
    (hlen : s.frame.length = info.numSlots.toNat)
    (heval : evalOp vs ⟨.popcnt n, (a, ())⟩ = some r) :
    ∃ frame',
      RB64.ReachIn R (QbeToRB64.emitOp vs.length ⟨.popcnt n, (a, ())⟩).length s
        { s with pc := s.pc + (QbeToRB64.emitOp vs.length ⟨.popcnt n, (a, ())⟩).length,
                 frame := frame' } ∧
      frame'.length = info.numSlots.toNat ∧ vs.length + 1 ≤ info.numSlots.toNat ∧
      EnvRel (pushTup r vs) frame' ∧ (∀ k, k < vs.length → frame'[k]? = s.frame[k]?) := by
  rcases evalOp_unfold (.popcnt n) (a, ()) r heval with ⟨⟨va, ⟨⟩⟩, hxs, hceval⟩
  rcases r with ⟨vr, ⟨⟩⟩; have ha := evalArgs_one hxs
  have hsim := opSim (.popcnt n) (opRB64Supported_eq _ ▸ hsup) (va, ()) (vr, ()) hceval
  dsimp only [evalWord, encWordTup] at hsim
  dsimp only [opRB64Supported, opCodeFiSupported] at hsup; simp only [decide_eq_true_eq] at hsup
  simp only [hsup, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsim
  rw [opReqSlots_popcnt] at hreq
  let code : List RB64.Instr :=
    if n == 0 then [.movi (UInt16.ofNat vs.length) 0] else QbeToRB64.emitUnary vs.length a .cpop
  change RB64.CodeSliceAt R.code s.pc code at hcode
  change ∃ frame', RB64.ReachIn R code.length s
    { s with pc := s.pc + code.length, frame := frame' } ∧ _
  dsimp only [code] at hcode ⊢
  by_cases hn0 : n = 0
  · subst hn0; simp only [beq_self_eq_true, ↓reduceIte] at hcode ⊢
    exact reachIn_emitMovi h65 s vs vr 0 (bv0_encVal_eq_zero vr).symm hcode hrel hreq hlen
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte] at hcode ⊢
    have hx : popcnt64 (encVal va) = encVal vr := by
      rw [encVal_eq_enc, encVal_eq_enc, popcnt64_eq_popcntAux hpos hsup va]; exact hsim.1
    exact reachIn_emitUnary h65 s vs a va vr .cpop popcnt64
      (fun _ _ _ hg => step_of_codeAt_cpop hg) hx hcode hrel hreq hlen ha

end

end LeanQbe.T.FastInterp.RB64
