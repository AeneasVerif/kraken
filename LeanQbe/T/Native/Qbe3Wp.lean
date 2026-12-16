/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Interp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# PHOAS 3-`ByteArray` Singleton-`Wp` Kernel Trigger (`LeanQbe.T.Native.Qbe3Wp`)

Pure, arch-free (`0` Amd64/Arm64 imports, `0` `@[extern]`, `0` `unsafe`, `0` bytecode, `<= std3`)
native-evaluation trigger and soundness layer over PHOAS `LeanQbe.T.Module`:

1. **Fixed 3-`ByteArray` signature (`Qbe3Out`):**
   `ByteArray × ByteArray × ByteArray → UInt64 × ByteArray × ByteArray × ByteArray`,
   mapping directly to 6 register arguments `(p0, l0, p1, l1, p2, l2)` on SysV x86-64 and
   AAPCS64 AArch64 at the canonical page-strided base address `qbe3BaseAddr = 0x1000000000`
   (`64 GiB`, matching `MAP_FIXED_NOREPLACE` native execution).
2. **Compact kernel `ByteArray` representations:**
   `zeroByteArray` and `paddedByteArray` give `O(1)` kernel `Expr`s for large zero/sparse scratch
   buffers, with `O(1)` GMP `natSlice` prefix-extraction lemmas
   (`paddedByteArray_take_eq_sizedBytes`, `zeroByteArray_take_eq_sizedBytes`).
3. **PHOAS singleton-postcondition `Func.wp` gate (`Qbe3Wp`, `Qbe3WpSingleton`, `evalQbe3Wp`):**
   `evalQbe3Wp mod fn b0 b1 b2 hwp` runs `FlatModule.ofModule mod` + `specInterpFlat` via
   constructive `Acc.rec` fuel search (`0` `Classical.choose`), satisfying definitional proof
   irrelevance (`evalQbe3Wp_irrel : rfl`), uniqueness (`evalQbe3Wp_unique`), arbitrary postcondition
   soundness (`evalQbe3Wp_sound`), and arch-free `Realization` agreement
   (`evalQbe3Wp_rc_eq_of_realization`).
4. **Zero-axiom `NativeProc` bridges:**
   Direct bridges from 3-buffer 6-arg `NativeProc`s (`in2Scr1`, `in1Scr2`, `in3Scr0`) to
   `Qbe3WpSingleton`, `NativeProc.Returns`, and `NativeProc.post` with `0` minted axioms.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Fixed 3-`ByteArray` Signature, Compact Constructors & Canonical Arena -/

/-- Return tuple of the fixed 3-`ByteArray` ABI: `(rc, b0', b1', b2')`. -/
public abbrev Qbe3Out := UInt64 × ByteArray × ByteArray × ByteArray

/-- Fixed 6-argument QBE signature `(p0, l0, p1, l1, p2, l2)`. -/
@[expose] public def qbe3Sig : List Ty := [i64, i64, i64, i64, i64, i64]

/-- Canonical page-aligned base address (`64 GiB = 0x10_0000_0000`), strictly below both
39-bit Arm64 (`512 GiB`) and 47-bit x86-64 (`128 TiB`) user VA limits. -/
@[expose] public def qbe3BaseAddr : Nat := 0x1000000000

/-- Maximum combined byte size of `(b0, b1, b2)` (`64 GiB = 2^36` B, `≤ maxNativeArenaBytes`). -/
@[expose] public def qbe3MaxBytes : Nat := 0x1000000000

/-- Zero-filled `ByteArray` of length `n` (`O(1)` kernel `Expr` for large scratch buffers). -/
@[expose] public def zeroByteArray (n : Nat) : ByteArray :=
  ⟨Array.replicate n 0⟩

/-- Compact kernel `ByteArray` of logical length `totalLen`: the first `pfxLen` bytes come from
`(SizedBytes.mk pfxLen pfxNat).toByteArray` and any remaining `totalLen - pfxLen` bytes are `0`. -/
@[expose] public def paddedByteArray (pfxLen pfxNat totalLen : Nat) : ByteArray :=
  let pfx := (SizedBytes.mk pfxLen pfxNat).toByteArray
  if pfxLen ≥ totalLen then pfx.extract 0 totalLen
  else pfx ++ zeroByteArray (totalLen - pfxLen)

/-- Canonical base address of buffer `0` (`qbe3BaseAddr`). -/
@[expose] public def qbe3P0 : BitVec 64 :=
  BitVec.ofNat 64 qbe3BaseAddr

/-- Canonical base address of buffer `1` (`qbe3BaseAddr + arenaStride b0.size`). -/
@[expose] public def qbe3P1 (b0 : ByteArray) : BitVec 64 :=
  BitVec.ofNat 64 (qbe3BaseAddr + arenaStride b0.size)

/-- Canonical base address of buffer `2`
(`qbe3BaseAddr + arenaStride b0.size + arenaStride b1.size`). -/
@[expose] public def qbe3P2 (b0 b1 : ByteArray) : BitVec 64 :=
  BitVec.ofNat 64 (qbe3BaseAddr + arenaStride b0.size + arenaStride b1.size)

/-- The 3-buffer `(baseAddr, bytes)` descriptor list at `qbe3BaseAddr`. -/
@[expose] public def qbe3Bufs (b0 b1 b2 : ByteArray) : List (BitVec 64 × List UInt8) :=
  [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)]

/-- The 6 register arguments `(p0, l0, p1, l1, p2, l2)` for `(b0, b1, b2)` at `qbe3BaseAddr`. -/
@[expose] public def qbe3Args (b0 b1 b2 : ByteArray) : Tup Val qbe3Sig :=
  (qbe3P0, BitVec.ofNat 64 b0.size,
   qbe3P1 b0, BitVec.ofNat 64 b1.size,
   qbe3P2 b0 b1, BitVec.ofNat 64 b2.size, ())

/-- Canonical initial `Kraken.Mem 64` holding `(b0, b1, b2)` at `(qbe3P0, qbe3P1 b0, qbe3P2 b0 b1)`.
-/
@[expose] public def qbe3InitMem (b0 b1 b2 : ByteArray) : Mem 64 :=
  ((b0.data.toList.At qbe3P0).union (b1.data.toList.At (qbe3P1 b0))).union
    (b2.data.toList.At (qbe3P2 b0 b1))

/-- Read back `(rc, b0', b1', b2')` from post-state `m'` at `(qbe3P0, qbe3P1 b0, qbe3P2 b0 b1)`. -/
@[expose] public def qbe3ReadOut (b0 b1 b2 : ByteArray) (rets : Tup Val [i64]) (m' : Mem 64) :
    Option Qbe3Out :=
  match m'.loadBytes qbe3P0 b0.size,
        m'.loadBytes (qbe3P1 b0) b1.size,
        m'.loadBytes (qbe3P2 b0 b1) b2.size with
  | some r0, some r1, some r2 =>
    some (UInt64.ofBitVec rets.1, ⟨r0.toArray⟩, ⟨r1.toArray⟩, ⟨r2.toArray⟩)
  | _, _, _ => none

/-! ### Compact `ByteArray` & Arena Geometry Lemmas -/

public theorem zeroByteArray_size (n : Nat) : (zeroByteArray n).size = n := by
  simp [zeroByteArray, ByteArray.size]

public theorem zeroByteArray_data_toList (n : Nat) :
    (zeroByteArray n).data.toList = List.replicate n 0 := by
  simp [zeroByteArray]

public theorem sizedBytes_toByteArray_size (sb : SizedBytes) :
    sb.toByteArray.size = sb.len := by
  have h := congrArg List.length (SizedBytes.toByteArray_data_toList sb)
  rw [Array.length_toList, SizedBytes.toList_length] at h
  exact h

private theorem byteArray_append_data_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  change (ByteArray.append a b).data.toList = _
  simp [ByteArray.append]

private theorem byteArray_extract_zero_data_toList (a : ByteArray) (n : Nat) :
    (a.extract 0 n).data.toList = a.data.toList.take n := by
  simp [ByteArray.extract, ByteArray.copySlice, Array.toList_extract]

public theorem paddedByteArray_data_toList (pfxLen pfxNat totalLen : Nat) :
    (paddedByteArray pfxLen pfxNat totalLen).data.toList =
      if pfxLen ≥ totalLen then
        (decodeBytesAux pfxNat pfxLen).take totalLen
      else
        decodeBytesAux pfxNat pfxLen ++ List.replicate (totalLen - pfxLen) 0 := by
  unfold paddedByteArray
  by_cases hge : pfxLen ≥ totalLen
  · simp only [hge, ↓reduceIte, byteArray_extract_zero_data_toList,
      SizedBytes.toByteArray_data_toList, SizedBytes.toList]
  · simp only [hge, ↓reduceIte, byteArray_append_data_toList,
      SizedBytes.toByteArray_data_toList, SizedBytes.toList, zeroByteArray_data_toList]

public theorem paddedByteArray_size (pfxLen pfxNat totalLen : Nat) :
    (paddedByteArray pfxLen pfxNat totalLen).size = totalLen := by
  have h := congrArg List.length (paddedByteArray_data_toList pfxLen pfxNat totalLen)
  rw [Array.length_toList] at h
  by_cases hge : pfxLen ≥ totalLen
  · simp only [hge, ↓reduceIte, List.length_take, decodeBytesAux_length] at h
    have hmin : min totalLen pfxLen = totalLen := Nat.min_eq_left hge
    rw [hmin] at h
    exact h
  · simp only [hge, ↓reduceIte, List.length_append, decodeBytesAux_length,
      List.length_replicate] at h
    change (paddedByteArray pfxLen pfxNat totalLen).data.size = totalLen
    omega

private theorem littleEndian_replicate_zero (k : Nat) :
    littleEndian (List.replicate k (0 : UInt8)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, littleEndian, ih]

private theorem shiftLeft_one_eq_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

/-- `O(1)` kernel-fast prefix check for `paddedByteArray`: verifies that the first `outLen` bytes
of `paddedByteArray pfxLen pfxNat totalLen` equal `(SizedBytes.mk outLen outNat).toList` using
only native GMP `Nat.mod` + `Nat.shiftLeft` (zero byte-by-byte kernel decoding). -/
public theorem paddedByteArray_take_eq_sizedBytes (pfxLen pfxNat totalLen outLen outNat : Nat)
    (hle : outLen ≤ totalLen)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    (paddedByteArray pfxLen pfxNat totalLen).data.toList.take outLen =
      (SizedBytes.mk outLen outNat).toList := by
  rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow] at hmod
  rw [paddedByteArray_data_toList, SizedBytes.toList]
  by_cases hge : pfxLen ≥ totalLen
  · simp only [hge, ↓reduceIte, List.take_take, Nat.min_eq_left hle]
    have hmin : min outLen pfxLen = outLen := Nat.min_eq_left (Nat.le_trans hle hge)
    rw [hmin] at hmod
    rw [take_decodeBytesAux pfxNat (Nat.le_trans hle hge),
      ← decodeBytesAux_mod pfxNat outLen, hmod, decodeBytesAux_mod outNat outLen]
  · simp only [hge, ↓reduceIte, List.take_append]
    rw [decodeBytesAux_length]
    by_cases hout : outLen ≤ pfxLen
    · have hmin : min outLen pfxLen = outLen := Nat.min_eq_left hout
      rw [hmin] at hmod
      have hsub : outLen - pfxLen = 0 := Nat.sub_eq_zero_of_le hout
      rw [hsub, List.take_zero, List.append_nil, take_decodeBytesAux pfxNat hout,
        ← decodeBytesAux_mod pfxNat outLen, hmod, decodeBytesAux_mod outNat outLen]
    · have hlt : pfxLen < outLen := Nat.lt_of_not_ge hout
      have hmin : min outLen pfxLen = pfxLen := Nat.min_eq_right (Nat.le_of_lt hlt)
      rw [hmin] at hmod
      rw [List.take_of_length_le (by rw [decodeBytesAux_length]; exact Nat.le_of_lt hlt),
        List.take_replicate, Nat.min_eq_left (by omega)]
      have hlen : (decodeBytesAux pfxNat pfxLen ++ List.replicate (outLen - pfxLen) 0).length =
          outLen := by
        rw [List.length_append, decodeBytesAux_length, List.length_replicate]; omega
      have hkey := (decodeBytesAux_eq_iff outNat
        (decodeBytesAux pfxNat pfxLen ++ List.replicate (outLen - pfxLen) 0)).mpr ?_
      · rw [hlen] at hkey; exact hkey.symm
      · rw [hlen, littleEndian_append, decodeBytesAux_length,
          littleEndian_decodeBytesAux_eq, littleEndian_replicate_zero,
          Nat.mul_zero, Nat.add_zero, hmod]

/-- `O(1)` kernel-fast prefix check for `zeroByteArray`: the first `outLen` bytes equal
`(SizedBytes.mk outLen outNat).toList` iff `outNat % (1 <<< (8 * outLen)) = 0`. -/
public theorem zeroByteArray_take_eq_sizedBytes (totalLen outLen outNat : Nat)
    (hle : outLen ≤ totalLen)
    (hmod : outNat % (Nat.shiftLeft 1 (8 * outLen)) = 0) :
    (zeroByteArray totalLen).data.toList.take outLen =
      (SizedBytes.mk outLen outNat).toList := by
  rw [shiftLeft_one_eq_pow] at hmod
  rw [zeroByteArray_data_toList, List.take_replicate, Nat.min_eq_left hle, SizedBytes.toList]
  have hlen : (List.replicate outLen (0 : UInt8)).length = outLen := List.length_replicate
  have hkey := (decodeBytesAux_eq_iff outNat (List.replicate outLen 0)).mpr
    (by rw [hlen, littleEndian_replicate_zero, hmod])
  rw [hlen] at hkey
  exact hkey.symm

private theorem arenaStride_le_add_4096 (n : Nat) : arenaStride n ≤ n + 4096 := by
  unfold arenaStride
  have h := Nat.div_add_mod n 4096
  omega

private theorem qbe3_bounds {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    qbe3BaseAddr + arenaStride b0.size + arenaStride b1.size + arenaStride b2.size < 2 ^ 64 := by
  have hs0 := arenaStride_le_add_4096 b0.size
  have hs1 := arenaStride_le_add_4096 b1.size
  have hs2 := arenaStride_le_add_4096 b2.size
  dsimp only [qbe3BaseAddr, qbe3MaxBytes] at hfit ⊢
  omega

public theorem qbe3P0_toNat : qbe3P0.toNat = qbe3BaseAddr := by
  decide

public theorem qbe3P1_toNat {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    (qbe3P1 b0).toNat = qbe3BaseAddr + arenaStride b0.size := by
  have hb := qbe3_bounds hfit
  dsimp only [qbe3P1]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem qbe3P2_toNat {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    (qbe3P2 b0 b1).toNat = qbe3BaseAddr + arenaStride b0.size + arenaStride b1.size := by
  have hb := qbe3_bounds hfit
  dsimp only [qbe3P2]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

public theorem qbe3Bufs_noWrap {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    ArenaNoWrap (qbe3Bufs b0 b1 b2) := by
  have hb := qbe3_bounds hfit
  have hgt0 := arenaStride_gt b0.size
  have hgt1 := arenaStride_gt b1.size
  have hgt2 := arenaStride_gt b2.size
  intro p hp
  simp only [qbe3Bufs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [qbe3P0_toNat, Array.length_toList]; change qbe3BaseAddr + b0.size < 2 ^ 64; omega
  · rw [qbe3P1_toNat hfit, Array.length_toList]; change _ + b1.size < 2 ^ 64; omega
  · rw [qbe3P2_toNat hfit, Array.length_toList]; change _ + b2.size < 2 ^ 64; omega

private theorem at_inter_empty_of_le {p₁ p₂ : BitVec 64} {bs₁ bs₂ : List UInt8}
    (hle : p₁.toNat + bs₁.length ≤ p₂.toNat) (h2 : p₂.toNat + bs₂.length < 2 ^ 64) :
    (bs₁.At p₁).inter (bs₂.At p₂) = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro a ha
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at ha
  rcases ha with ⟨⟨i, hi, rfl⟩, ⟨j, hj, hij⟩⟩
  have hnat := congrArg BitVec.toNat hij
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

public theorem qbe3InitMem_arenaMem {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    arenaMem (qbe3Bufs b0 b1 b2) (qbe3InitMem b0 b1 b2) := by
  have hb := qbe3_bounds hfit
  have hgt0 := arenaStride_gt b0.size
  have hgt1 := arenaStride_gt b1.size
  have hgt2 := arenaStride_gt b2.size
  have hp0 := qbe3P0_toNat
  have hp1 := qbe3P1_toNat hfit
  have hp2 := qbe3P2_toNat hfit
  have hl0 : b0.data.toList.length = b0.size := Array.length_toList
  have hl1 : b1.data.toList.length = b1.size := Array.length_toList
  have hl2 : b2.data.toList.length = b2.size := Array.length_toList
  have hd01 : (b0.data.toList.At qbe3P0).inter (b1.data.toList.At (qbe3P1 b0)) = ∅ :=
    at_inter_empty_of_le (by omega) (by omega)
  have hd02 : (b0.data.toList.At qbe3P0).inter (b2.data.toList.At (qbe3P2 b0 b1)) = ∅ :=
    at_inter_empty_of_le (by omega) (by omega)
  have hd12 : (b1.data.toList.At (qbe3P1 b0)).inter (b2.data.toList.At (qbe3P2 b0 b1)) = ∅ :=
    at_inter_empty_of_le (by omega) (by omega)
  have hsep12 : (Eq (b1.data.toList.At (qbe3P1 b0)) ⋆ Eq (b2.data.toList.At (qbe3P2 b0 b1)))
      ((b1.data.toList.At (qbe3P1 b0)).union (b2.data.toList.At (qbe3P2 b0 b1))) :=
    sep_iff.mpr ⟨_, _, rfl, hd12, rfl, rfl⟩
  have hd0_12 : (b0.data.toList.At qbe3P0).inter
      ((b1.data.toList.At (qbe3P1 b0)).union (b2.data.toList.At (qbe3P2 b0 b1))) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]
    intro a ha
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at ha
    rcases ha with ⟨h0, h1 | h2⟩
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hd01 a
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, h1⟩)
    · exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hd02 a
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, h2⟩)
  have hunion : qbe3InitMem b0 b1 b2 =
      (b0.data.toList.At qbe3P0).union
        ((b1.data.toList.At (qbe3P1 b0)).union (b2.data.toList.At (qbe3P2 b0 b1))) := by
    unfold qbe3InitMem
    apply ExtHashMap.ext_getElem?
    intro k
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases (b2.data.toList.At (qbe3P2 b0 b1))[k]? <;>
      cases (b1.data.toList.At (qbe3P1 b0))[k]? <;>
      cases (b0.data.toList.At qbe3P0)[k]? <;> rfl
  simp only [qbe3Bufs, arenaMem, sep_emp]
  rw [hunion]
  exact sep_iff.mpr ⟨_, _, rfl, hd0_12, rfl, hsep12⟩

/-! ## 2. PHOAS `Qbe3Wp` / `Qbe3WpSingleton` & Pure-Lean `evalQbe3Wp` Trigger -/

/-- PHOAS `Func.wp` postcondition judgment for the fixed 3-`ByteArray` `(p0, l0, p1, l1, p2, l2)`
call at `qbe3BaseAddr` (`64 GiB`, page-strided), with zero externs, zero `stackalloc`, and zero
abnormal exits. -/
@[expose] public def Qbe3Wp (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (P : Qbe3Out → Prop) : Prop :=
  mod.externs = [] ∧
  mod.noStackAlloc = true ∧
  b0.size + b1.size + b2.size ≤ qbe3MaxBytes ∧
  ∃ (Γ : Env) (body : Func qbe3Sig [i64]),
    ModuleOk Γ mod ∧
    (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ mod.fns ∧
    Func.wp Γ body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun rets m' => ∃ out : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some out ∧ P out)
      (fun _ _ _ _ => False)

/-- Stronger placement-polymorphic PHOAS `Func.wp` judgment quantifying over ALL disjoint
non-wrapping placements `(p0, p1, p2)` of `(b0, b1, b2)` inside a specific `U : QbeUnit`. -/
@[expose] public def Qbe3WpAll (U : QbeUnit) (fn : Sym) (b0 b1 b2 : ByteArray)
    (P : Qbe3Out → Prop) : Prop :=
  U.mod.externs = [] ∧
  U.mod.noStackAlloc = true ∧
  b0.size + b1.size + b2.size ≤ qbe3MaxBytes ∧
  ∃ body : Func qbe3Sig [i64],
    (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
    ∀ (p0 p1 p2 : BitVec 64) (m : Mem 64),
      ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList), (p2, b2.data.toList)] →
      arenaMem [(p0, b0.data.toList), (p1, b1.data.toList), (p2, b2.data.toList)] m →
      Func.wp U.env body
        (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size, p2, BitVec.ofNat 64 b2.size, ())
        m
        (fun rets m' =>
          ∃ b0' b1' b2' : List UInt8,
            m'.loadBytes p0 b0.size = some b0' ∧
            m'.loadBytes p1 b1.size = some b1' ∧
            m'.loadBytes p2 b2.size = some b2' ∧
            P (UInt64.ofBitVec rets.1, ⟨b0'.toArray⟩, ⟨b1'.toArray⟩, ⟨b2'.toArray⟩))
        (fun _ _ _ _ => False)

public theorem Qbe3WpAll.toQbe3Wp {U : QbeUnit} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3WpAll U fn b0 b1 b2 P) :
    Qbe3Wp U.mod fn b0 b1 b2 P := by
  rcases h with ⟨hext, hno, hfit, body, hmem, hall⟩
  refine ⟨hext, hno, hfit, U.env, body, U.modOk, hmem, ?_⟩
  have hwp := hall qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) (qbe3InitMem b0 b1 b2)
    (qbe3Bufs_noWrap hfit) (qbe3InitMem_arenaMem hfit)
  refine wp_mono (fun rets m' ⟨r0, r1, r2, h0, h1, h2, hP⟩ => ?_)
    (fun _ _ _ _ hx => hx) _ _ hwp
  refine ⟨(UInt64.ofBitVec rets.1, ⟨r0.toArray⟩, ⟨r1.toArray⟩, ⟨r2.toArray⟩), ?_, hP⟩
  simp [qbe3ReadOut, h0, h1, h2]

/-- Singleton-postcondition PHOAS `Func.wp` certificate required by `evalQbe3Wp`: proves that
executing `fn` in `mod` on `(b0, b1, b2)` terminates safely with zero abnormal exits and yields
one unique `out : Qbe3Out`. -/
@[expose] public def Qbe3WpSingleton (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray) : Prop :=
  ∃ out : Qbe3Out, Qbe3Wp mod fn b0 b1 b2 (fun res => res = out)

/-- Spec-level 3-`ByteArray` interpreter over `FlatModule.ofModule` + `specInterpFlat` at
`qbe3BaseAddr`. -/
@[expose] public def interpQbe3Call (fm : FlatModule) (fn : Sym) (b0 b1 b2 : ByteArray)
    (fuel : Nat) : Option Qbe3Out :=
  match lookupFnLinear fm fn qbe3Sig [i64] with
  | some body =>
    match specInterpFlat fm fuel [] (pushTup (qbe3Args b0 b1 b2) []) body
        (qbe3InitMem b0 b1 b2) with
    | .ok rets m' => qbe3ReadOut b0 b1 b2 rets m'
    | _ => none
  | none => none

/-- Step relation for constructive unbounded fuel search over `2 ^ e`. -/
@[expose] public def qbe3FuelStep (P : Nat → Bool) (m n : Nat) : Prop :=
  m = n + 1 ∧ P n = false

public theorem qbe3FuelAcc (P : Nat → Bool) :
    ∀ k n, P (n + k) = true → Acc (qbe3FuelStep P) n
  | 0, n, h => Acc.intro n fun _ hr =>
      False.elim (Bool.noConfusion (Eq.trans h.symm hr.2))
  | k + 1, n, h => Acc.intro n fun m hr =>
      qbe3FuelAcc P k m (by rw [hr.1, Nat.succ_add]; exact h)

/-- Recursive fuel search via `Acc.rec` (computable, `0` `Classical.choice`). -/
@[expose] public def qbe3FindFuelAux (P : Nat → Bool) :
    (n : Nat) → Acc (qbe3FuelStep P) n → {m : Nat // P m = true} :=
  fun n hacc => WellFounded.fixF (C := fun _ => {m : Nat // P m = true})
    (fun k ih =>
      match h : P k with
      | true => ⟨k, h⟩
      | false => ih (k + 1) ⟨rfl, h⟩) n hacc

/-- Constructively find the least `n : Nat` with `P n = true` given `∃ n, P n = true`. -/
@[expose] public def qbe3FindFuel (P : Nat → Bool) (h : ∃ n, P n = true) :
    {n : Nat // P n = true} :=
  qbe3FindFuelAux P 0 (let ⟨n, hn⟩ := h; qbe3FuelAcc P n 0 (by rw [Nat.zero_add]; exact hn))

/-! ### `specInterpFlat (FlatModule.ofModule M)` = `interpFlat M` Bridge -/

private theorem specPushTBlocks_eq_pushTBlocks {rs : List Ty} :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) →
    (acc : List ((_ts : List Ty) × TFlat rs)) →
    specPushTBlocks bodies acc = pushTBlocks bodies acc
  | [], .nil, _ => rfl
  | _ :: _, .cons b bs, acc => specPushTBlocks_eq_pushTBlocks bs (⟨_, b⟩ :: acc)

private theorem specGroupFrame_eq_ofTBlocks {rs : List Ty} {sig : List (List Ty)}
    (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t)) :
    specGroupFrame bodies vs = GroupFrame.ofTBlocks bodies vs := by
  unfold specGroupFrame GroupFrame.ofTBlocks
  rw [specPushTBlocks_eq_pushTBlocks]

private theorem lookupFnLinearLoop_eq_find?_nodup (fns : List Fn) (i : Nat) (arr : Array FlatFn)
    (harr : arr.toList = fns.map FlatFn.ofFn) (hi : i ≤ fns.length)
    (hnd : ((fns.drop i).map Fn.name).Nodup) (f : Sym) (as bs : List Ty) :
    lookupFnLinearLoop arr i f as bs =
      Option.map reifyFunc
        (match (fns.drop i).find? (fun fn => fn.name == f && Ty.listBeq fn.as as &&
            Ty.listBeq fn.rs bs) with
        | some fn =>
          match listTyDecEq fn.as as, listTyDecEq fn.rs bs with
          | isTrue h1, isTrue h2 => some (h1 ▸ h2 ▸ fn.body)
          | _, _ => none
        | none => none) := by
  have harr_sz : arr.size = fns.length := by
    rw [← Array.length_toList, harr, List.length_map]
  by_cases hilt : i < fns.length
  · have hdrop : fns.drop i = fns[i] :: fns.drop (i + 1) := List.drop_eq_getElem_cons hilt
    have hi_arr : i < arr.size := by omega
    have h1 : (fns.map FlatFn.ofFn)[i]'(by rw [List.length_map]; exact hilt) =
        FlatFn.ofFn fns[i] := List.getElem_map ..
    have h2 : arr.toList[i]'(by rw [Array.length_toList]; exact hi_arr) =
        (fns.map FlatFn.ofFn)[i]'(by rw [List.length_map]; exact hilt) :=
      list_getElem_eq_of_eq harr i _ _
    have hget : arr[i] = FlatFn.ofFn fns[i] := by
      rw [← Array.getElem_toList hi_arr, h2, h1]
    unfold lookupFnLinearLoop
    rw [dite_eq_left hi_arr, hget, hdrop]
    dsimp only [FlatFn.ofFn]
    by_cases hnm : fns[i].name == f
    · have hf_eq : fns[i].name = f := beq_iff_eq.mp hnm
      rw [hdrop, List.map_cons, List.nodup_cons] at hnd
      have hnone_tail :
          ((fns.drop (i + 1)).find? fun fn =>
            fn.name == f && Ty.listBeq fn.as as && Ty.listBeq fn.rs bs) = none := by
        rw [List.find?_eq_none]
        intro g hg
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hgn _
        exact hnd.1 (hf_eq ▸ List.mem_map.mpr ⟨g, hg, hgn.1⟩)
      simp only [hnm, ↓reduceIte]
      by_cases hsig : (Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
      · simp only [hsig, ↓reduceIte]
        rw [List.find?_cons_of_pos (by
          change (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
          simp [hnm, hsig])]
        have hba : Ty.listBeq fns[i].as as = true := (Bool.and_eq_true_iff.mp hsig).1
        have has_eq : fns[i].as = as := Ty.listBeq_iff_eq.mp hba
        cases hda : listTyDecEq fns[i].as as with
        | isFalse hne => exact absurd has_eq hne
        | isTrue ha =>
          cases ha
          cases hdr : listTyDecEq fns[i].rs bs with
          | isFalse _ =>
            dsimp only
            rw [hda, hdr]
            rfl
          | isTrue hr =>
            cases hr
            dsimp only
            rw [hda, hdr]
            rfl
      · have hfsig : (Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = false :=
          Bool.eq_false_iff.mpr hsig
        simp only [hsig, Bool.false_eq_true, ↓reduceIte]
        rw [List.find?_cons_of_neg (by
          change ¬ (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
          rw [Bool.and_assoc, hfsig, Bool.and_false]; simp), hnone_tail]
        rfl
    · simp only [hnm, Bool.false_eq_true, ↓reduceIte]
      rw [List.find?_cons_of_neg (by
        change ¬ (fns[i].name == f && Ty.listBeq fns[i].as as && Ty.listBeq fns[i].rs bs) = true
        simp [hnm])]
      rw [hdrop, List.map_cons, List.nodup_cons] at hnd
      exact lookupFnLinearLoop_eq_find?_nodup fns (i + 1) arr harr (by omega) hnd.2 f as bs
  · have heq : i = fns.length := by omega
    subst heq
    unfold lookupFnLinearLoop
    have hi_arr : ¬ fns.length < arr.size := by omega
    rw [dite_eq_right hi_arr]
    simp only [List.drop_length, List.find?, Option.map_none]
termination_by fns.length - i

private theorem lookupFnLinear_ofModule_eq_lookupFn {M : Module} (hnd : M.namesNodup)
    (f : Sym) (as bs : List Ty) :
    lookupFnLinear (FlatModule.ofModule M) f as bs = (lookupFn M f as bs).map reifyFunc := by
  have hnd_fns : (M.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
  have h := lookupFnLinearLoop_eq_find?_nodup M.fns 0 (FlatModule.ofModule M).fns
    (FlatModule.ofModule_refines M) (Nat.zero_le _) hnd_fns f as bs
  simp only [List.drop_zero] at h
  exact h

private theorem specEvalArg_eq_evalArg (vs : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) :
    specEvalArg vs a = evalArg vs a := by
  cases a <;> rfl

private theorem specEvalArgs_eq_evalArgs (vs : List ((t : Ty) × Val t)) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → specEvalArgs vs args = evalArgs vs args
  | [], () => rfl
  | _ :: _, (a, as) => by
    simp only [specEvalArgs, evalArgs, specEvalArg_eq_evalArg, specEvalArgs_eq_evalArgs]

private theorem specEvalOp_eq_evalOp (vs : List ((t : Ty) × Val t)) {rs : List Ty}
    (op : Op K rs) : specEvalOp vs op = evalOp vs op := by
  simp only [specEvalOp, evalOp, specEvalArgs_eq_evalArgs]

private theorem specLookupLabel_eq_lookupLabel {rs : List Ty} :
    (ls : List (GroupFrame rs)) → (j : Nat) → specLookupLabel ls j = lookupLabel ls j
  | [], _ => rfl
  | fr :: rest, j => by
    unfold specLookupLabel lookupLabel
    by_cases h : j < fr.entries.length
    · simp only [h, ↓reduceIte]; rfl
    · simp only [h, ↓reduceIte, specLookupLabel_eq_lookupLabel rest]

private theorem specInterpFlat_ofModule_eq_interpFlat {M : Module} (hnd : M.namesNodup) :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m : Mem 64),
      specInterpFlat (FlatModule.ofModule M) fuel ls vs tf m = interpFlat M fuel ls vs tf m
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, _, ls, vs, tf, m => by
    cases tf with
    | let_ op k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalOp_eq_evalOp]
      cases evalOp vs op with
      | none => rfl
      | some r => exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls (pushTup r vs) k m
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt => rfl
    | ret vs' =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArgs_eq_evalArgs]
      rfl
    | exit f args =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArgs_eq_evalArgs]
      rfl
    | load t a k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArg_eq_evalArg]
      cases evalArg vs a with
      | none => rfl
      | some av =>
        dsimp only
        cases loadVal m t av with
        | none => rfl
        | some v => exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls (⟨t, v⟩ :: vs) k m
    | store v a k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArg_eq_evalArg, specEvalArg_eq_evalArg]
      cases evalArg vs v with
      | none => rfl
      | some vv =>
        cases evalArg vs a with
        | none => rfl
        | some av =>
          dsimp only
          cases m.loadInt av _ with
          | none => rfl
          | some _ =>
            exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls vs k (storeMem m _ av vv)
    | call f bs args k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArgs_eq_evalArgs]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only
        rw [lookupFnLinear_ofModule_eq_lookupFn hnd]
        cases lookupFn M f _ bs with
        | none => rfl
        | some calleeBody =>
          dsimp only [Option.map]
          rw [specInterpFlat_ofModule_eq_interpFlat hnd fuel [] (pushTup vargs [])
            (reifyFunc calleeBody) m]
          cases interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | ok rets m' =>
            exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls (pushTup rets vs) k m'
          | outOfFuel | ub | exit _ _ _ => rfl
    | callTable tbl bs idx args k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArg_eq_evalArg, specEvalArgs_eq_evalArgs]
      cases evalArg vs idx with
      | none => rfl
      | some vidx =>
        cases evalArgs vs args with
        | none => rfl
        | some vargs =>
          dsimp only
          cases tbl.targets[vidx.toNat]? with
          | none => rfl
          | some f =>
            dsimp only
            rw [lookupFnLinear_ofModule_eq_lookupFn hnd]
            cases lookupFn M f _ bs with
            | none => rfl
            | some calleeBody =>
              dsimp only [Option.map]
              rw [specInterpFlat_ofModule_eq_interpFlat hnd fuel [] (pushTup vargs [])
                (reifyFunc calleeBody) m]
              cases interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | ok rets m' =>
                exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls (pushTup rets vs) k m'
              | outOfFuel | ub | exit _ _ _ => rfl
    | jnz c t e =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArg_eq_evalArg]
      cases evalArg vs c with
      | none => rfl
      | some b =>
        cases b
        · exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls vs e m
        · exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls vs t m
    | jump j args =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specEvalArgs_eq_evalArgs, specLookupLabel_eq_lookupLabel]
      cases evalArgs vs args with
      | none => rfl
      | some vargs =>
        dsimp only
        cases lookupLabel ls j with
        | none => rfl
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          dsimp only
          cases listTyDecEq ts' _ with
          | isFalse _ => rfl
          | isTrue hts =>
            exact specInterpFlat_ofModule_eq_interpFlat hnd fuel ls_tgt
              (pushTup (hts ▸ vargs) vs_tgt) b m
    | group bodies k =>
      dsimp only [specInterpFlat, interpFlat]
      rw [specGroupFrame_eq_ofTBlocks]
      exact specInterpFlat_ofModule_eq_interpFlat hnd fuel
        (GroupFrame.ofTBlocks bodies vs :: ls) vs k m

private theorem nat_le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega

private theorem qbe3Wp_to_ofModule {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3Wp mod fn b0 b1 b2 P) :
    mod.externs = [] ∧ mod.noStackAlloc = true ∧ b0.size + b1.size + b2.size ≤ qbe3MaxBytes ∧
    ∃ (Γ : Env) (body : Func qbe3Sig [i64]),
      ModuleOk Γ mod ∧
      (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ mod.fns ∧
      body.Wf ∧
      Func.wp (Env.ofModule mod Γ) body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
        (fun rets m' => ∃ out : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some out ∧ P out)
        (fun _ _ _ _ => False) := by
  rcases h with ⟨hext, hno, hfit, Γ, body, hM, hmem, hwp⟩
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := hM.fnsOk pre ⟨fn, qbe3Sig, [i64], body⟩ post' hsplit
  refine ⟨hext, hno, hfit, Γ, body, hM, hmem, hwf, wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) (qbe3Args b0 b1 b2) (Tup.units _))
    hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwp⟩
  rcases List.mem_append.mp hmem_g with hp | he
  · exact List.mem_append_left _ (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
  · simp [hext] at he

/-- Any `Qbe3Wp` certificate guarantees termination of `interpQbe3Call` at some power-of-two fuel
`2 ^ e` with an output satisfying `P`. -/
public theorem interpQbe3Call_exists_pow2_of_wp {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (h : Qbe3Wp mod fn b0 b1 b2 P) :
    ∃ (e : Nat) (out : Qbe3Out),
      interpQbe3Call (FlatModule.ofModule mod) fn b0 b1 b2 (2 ^ e) = some out ∧ P out := by
  rcases qbe3Wp_to_ofModule h with ⟨hext, hno, _, Γ, body, hM, hmem, _, hwp⟩
  haveI : ModuleNoStackAlloc mod := ⟨hno⟩
  obtain ⟨fuel, rets, m', hrun, out, hread, hP⟩ :=
    interpFn_terminates_of_wp hM hext hmem hwp
  have hrun2 : interpFlat mod (2 ^ fuel) [] (pushTup (qbe3Args b0 b1 b2) []) (reifyFunc body)
      (qbe3InitMem b0 b1 b2) = .ok rets m' :=
    (interpFn_mono (nat_le_two_pow fuel) (by rw [hrun]; intro hc; cases hc)).trans hrun
  refine ⟨fuel, out, ?_, hP⟩
  unfold interpQbe3Call
  rw [lookupFnLinear_of_mem (FlatModule.ofModule_refines mod) hM.nodup hmem]
  dsimp only
  rw [specInterpFlat_ofModule_eq_interpFlat hM.nodup, hrun2]
  exact hread

/-- Constructive existence of a terminating `2 ^ e` fuel run from `Qbe3WpSingleton`. -/
public theorem interpQbe3Call_exists_pow2 {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    (hwp : Qbe3WpSingleton mod fn b0 b1 b2) :
    ∃ e : Nat, (interpQbe3Call (FlatModule.ofModule mod) fn b0 b1 b2 (2 ^ e)).isSome = true := by
  obtain ⟨out, h⟩ := hwp
  obtain ⟨e, out', hcall, _⟩ := interpQbe3Call_exists_pow2_of_wp h
  exact ⟨e, by rw [hcall]; rfl⟩

/-- **Kernel-recognized PHOAS 3-`ByteArray` native-evaluation trigger (`evalQbe3Wp`).**
Pure-Lean definition executes `FlatModule.ofModule mod` + `specInterpFlat`
(`LeanQbe.T.Native.Interp`) at canonical page-strided `qbe3BaseAddr` (`64 GiB`) via constructive
`Acc.rec` fuel search (`0` `Classical.choose`, `0` `@[extern]`, `0` bytecode, `<= std3`). -/
@[expose] public def evalQbe3Wp (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (hwp : Qbe3WpSingleton mod fn b0 b1 b2) : Qbe3Out :=
  let fm := FlatModule.ofModule mod
  let res := qbe3FindFuel
    (fun e => (interpQbe3Call fm fn b0 b1 b2 (2 ^ e)).isSome)
    (interpQbe3Call_exists_pow2 hwp)
  (interpQbe3Call fm fn b0 b1 b2 (2 ^ res.1)).get res.2

/-! ## 3. Core Soundness, Proof Irrelevance & `Realization` Bridges (`<= std3`) -/

/-- Kernel-definitional proof irrelevance of `evalQbe3Wp` (`rfl`). -/
public theorem evalQbe3Wp_irrel (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (h₁ h₂ : Qbe3WpSingleton mod fn b0 b1 b2) :
    evalQbe3Wp mod fn b0 b1 b2 h₁ = evalQbe3Wp mod fn b0 b1 b2 h₂ :=
  rfl

/-- Every `evalQbe3Wp` call witnesses a `2 ^ e` `interpQbe3Call` returning its exact result. -/
public theorem evalQbe3Wp_witness (mod : Module) (fn : Sym) (b0 b1 b2 : ByteArray)
    (hwp : Qbe3WpSingleton mod fn b0 b1 b2) :
    ∃ e : Nat,
      interpQbe3Call (FlatModule.ofModule mod) fn b0 b1 b2 (2 ^ e) =
        some (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  unfold evalQbe3Wp
  dsimp only
  let fm := FlatModule.ofModule mod
  let res := qbe3FindFuel
    (fun e => (interpQbe3Call fm fn b0 b1 b2 (2 ^ e)).isSome)
    (interpQbe3Call_exists_pow2 hwp)
  exact ⟨res.1, (Option.some_get res.2).symm⟩

/-- Partial soundness of `interpQbe3Call` against ANY `Qbe3Wp` postcondition `P`. -/
public theorem interpQbe3Call_sound {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} {fuel : Nat} {out : Qbe3Out}
    (hwp : Qbe3Wp mod fn b0 b1 b2 P)
    (hrun : interpQbe3Call (FlatModule.ofModule mod) fn b0 b1 b2 fuel = some out) :
    P out := by
  rcases qbe3Wp_to_ofModule hwp with ⟨hext, _, _, Γ, body, hM, hmem, hwf, hwp_mod⟩
  let fm := FlatModule.ofModule mod
  have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines mod) hM.nodup hmem
  unfold interpQbe3Call at hrun
  rw [hlook] at hrun
  dsimp only at hrun
  have hrenorm := Func.renorm_spec hwf hwp_mod
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
  have hEnv := flatEnv_sound_of_moduleOk hM hext (FlatModule.ofModule_refines mod)
  have hok := specInterpFlat_sound fm (Env.ofModule mod Γ) hEnv fuel _ _ [] []
    (pushTup (qbe3Args b0 b1 b2) []) (reifyFunc body) (qbe3InitMem b0 b1 b2) .nil hrenorm
  cases hs : specInterpFlat fm fuel [] (pushTup (qbe3Args b0 b1 b2) [])
      (reifyFunc body) (qbe3InitMem b0 b1 b2) with
  | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
  | ok rets m' =>
    rw [hs] at hrun hok
    dsimp only [SpecOk] at hok
    dsimp only at hrun
    rcases hok with ⟨out', hread', hP'⟩
    rw [hread'] at hrun
    cases hrun
    exact hP'

/-- **Arbitrary-postcondition soundness (`evalQbe3Wp_sound`):** `evalQbe3Wp` satisfies EVERY
`Qbe3Wp` postcondition `P` provable for `(mod, fn, b0, b1, b2)`. -/
public theorem evalQbe3Wp_sound {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    (hP : Qbe3Wp mod fn b0 b1 b2 P) :
    P (evalQbe3Wp mod fn b0 b1 b2 hwp) := by
  obtain ⟨e, hrun⟩ := evalQbe3Wp_witness mod fn b0 b1 b2 hwp
  exact interpQbe3Call_sound hP hrun

/-- **Singleton uniqueness (`evalQbe3Wp_unique`):** for ANY `out : Qbe3Out`, any proof of
`Qbe3Wp mod fn b0 b1 b2 (fun r => r = out)` forces `evalQbe3Wp mod fn b0 b1 b2 hwp = out`. -/
public theorem evalQbe3Wp_unique {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {out : Qbe3Out} (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    (h : Qbe3Wp mod fn b0 b1 b2 (fun r => r = out)) :
    evalQbe3Wp mod fn b0 b1 b2 hwp = out :=
  evalQbe3Wp_sound hwp h

/-- Any terminating `interpQbe3Call` at any fuel equals `evalQbe3Wp`. -/
public theorem evalQbe3Wp_eq_of_interpQbe3Call {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {fuel : Nat} {out : Qbe3Out}
    (hwp : Qbe3WpSingleton mod fn b0 b1 b2)
    (hrun : interpQbe3Call (FlatModule.ofModule mod) fn b0 b1 b2 fuel = some out) :
    evalQbe3Wp mod fn b0 b1 b2 hwp = out := by
  obtain ⟨out0, h0⟩ := hwp
  have h1 : out = out0 := interpQbe3Call_sound (P := fun r => r = out0) h0 hrun
  have h2 : evalQbe3Wp mod fn b0 b1 b2 ⟨out0, h0⟩ = out0 := evalQbe3Wp_unique ⟨out0, h0⟩ h0
  exact h2.trans h1.symm

/-- Canonical 3-input `NativeAbi` (`#[ptr 0, len 0, ptr 1, len 1, ptr 2, len 2]`, `scratch := #[]`,
`outs := #[]`) used by arch-free `Realization` agreement theorems. -/
@[expose] public def qbe3InAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2]

private theorem nativeArgs_in3Scr0 (p0 p1 p2 : BitVec 64) (b0 b1 b2 : ByteArray) :
    nativeArgs [(p0, b0.data.toList), (p1, b1.data.toList), (p2, b2.data.toList)] []
      qbe3InAbi.args.toList =
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 b2.size, ()) := by
  have hl0 : b0.data.toList.length = b0.size := Array.length_toList
  have hl1 : b1.data.toList.length = b1.size := Array.length_toList
  have hl2 : b2.data.toList.length = b2.size := Array.length_toList
  change (p0, BitVec.ofNat 64 b0.data.toList.length,
          p1, BitVec.ofNat 64 b1.data.toList.length,
          p2, BitVec.ofNat 64 b2.data.toList.length, ()) = _
  rw [hl0, hl1, hl2]

/-- Arch-free `Realization` agreement (`evalQbe3Wp_rc_eq_of_realization`): for ANY machine
semantics `sem` (e.g. `Amd64.Native.byteSem` or `Arm64.Native.byteSem`) and ANY verified
`R : Realization sem U` exporting `fn`, whenever `(U, fn, b0, b1, b2)` has a placement-polymorphic
singleton proof `Qbe3WpAll U`, EVERY conforming native run `R.image.Returns sem` returns the exact
return code `(evalQbe3Wp U.mod fn b0 b1 b2 hwp).1`! -/
public theorem evalQbe3Wp_rc_eq_of_realization {sem : NativeSem} {U : QbeUnit}
    (R : Realization sem U) {fn : Sym} (hfn : fn ∈ R.exports)
    {b0 b1 b2 : ByteArray} {out : Qbe3Out}
    (hall : Qbe3WpAll U fn b0 b1 b2 (fun r => r = out))
    {obs : NativeObs}
    (hret : R.image.Returns sem fn qbe3InAbi
      #[b0.data.toList, b1.data.toList, b2.data.toList] obs) :
    obs.rc = (evalQbe3Wp U.mod fn b0 b1 b2 ⟨out, hall.toQbe3Wp⟩).1.toBitVec := by
  have heval : evalQbe3Wp U.mod fn b0 b1 b2 ⟨out, hall.toQbe3Wp⟩ = out :=
    evalQbe3Wp_unique ⟨out, hall.toQbe3Wp⟩ hall.toQbe3Wp
  rw [heval]
  let ins : NativeInputs := #[b0.data.toList, b1.data.toList, b2.data.toList]
  let dom : NativeDom := fun ins' =>
    nativeArenaDom qbe3InAbi maxNativeArenaBytes ins' && decide (ins' = ins)
  have hdom : dom ins = true := by
    have hwf : qbe3InAbi.wellFormed ins.size = true := by
      have hsz : ins.size = 3 := rfl
      rw [hsz]; decide
    have hfit := hall.2.2.1
    have hsum : (ins.toList.map List.length).sum + qbe3InAbi.scratch.toList.sum ≤
        maxNativeArenaBytes := by
      have hl0 : b0.data.toList.length = b0.size := Array.length_toList
      have hl1 : b1.data.toList.length = b1.size := Array.length_toList
      have hl2 : b2.data.toList.length = b2.size := Array.length_toList
      change b0.data.toList.length + (b1.data.toList.length + (b2.data.toList.length + 0)) + 0 ≤
        maxNativeArenaBytes
      dsimp only [maxNativeArenaBytes, qbe3MaxBytes] at hfit ⊢
      omega
    dsimp only [dom, nativeArenaDom, NativeAbi.guardDom]
    rw [hwf, Bool.true_and, decide_eq_true hsum, Bool.true_and, decide_eq_true rfl]
  have hspec : QbeCallSpec U fn qbe3InAbi dom (fun _ o => o.rc = out.1.toBitVec) := by
    rcases hall with ⟨_, _, _, body, hmem, hall_wp⟩
    refine ⟨body, hmem, by decide, fun ins' h => (Bool.and_eq_true_iff.mp h).1, ?_⟩
    intro ins' hd' inBufs scrBufs hin hscr hnwi _ m hm
    have hins_eq : ins' = ins := of_decide_eq_true (Bool.and_eq_true_iff.mp hd').2
    subst hins_eq
    rcases hin with ⟨hinLen, hinGet⟩
    rcases hscr with ⟨hscrLen, _⟩
    have hscrNil : scrBufs = [] := List.eq_nil_of_length_eq_zero hscrLen
    subst hscrNil
    rcases inBufs with _ | ⟨⟨p0, s0⟩, _ | ⟨⟨p1, s1⟩, _ | ⟨⟨p2, s2⟩, rest⟩⟩⟩
    · simp [ins] at hinLen
    · simp [ins] at hinLen
    · simp [ins] at hinLen
    · rcases rest with _ | ⟨_, _⟩
      · have hs0 : s0 = b0.data.toList := hinGet 0 (by show 0 < 3; decide)
        have hs1 : s1 = b1.data.toList := hinGet 1 (by show 1 < 3; decide)
        have hs2 : s2 = b2.data.toList := hinGet 2 (by show 2 < 3; decide)
        subst hs0; subst hs1; subst hs2
        have hm' : arenaMem [(p0, b0.data.toList), (p1, b1.data.toList),
            (p2, b2.data.toList)] m := by
          simpa [arenaMem, sep_emp] using hm
        rw [nativeArgs_in3Scr0]
        refine wp_mono (fun rets _ ⟨_, _, _, _, _, _, heq⟩ => ?_)
          (fun _ _ _ _ hx => hx) _ _ (hall_wp p0 p1 p2 m hnwi hm')
        refine ⟨#[], ArenaReadsOuts.empty, ?_⟩
        have hrc : UInt64.ofBitVec rets.1 = out.1 := congrArg Prod.fst heq
        exact congrArg UInt64.toBitVec hrc
      · simp [ins] at hinLen
  exact CodeImage.post_of_returns (R.lift hfn hspec) hdom hret

/-! ## 4. Memory-Domain Preservation & Zero-Axiom 3-Buffer `NativeProc` Bridges -/

private theorem mem_subset_storeMem {m : Mem 64} {t : Ty} {a : BitVec 64} {v : Val t}
    (k : BitVec 64) (hk : k ∈ m) : k ∈ storeMem m t a v := by
  dsimp only [storeMem]
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
  exact Or.inl hk

private theorem interpFlat_mem_subset {M : Module} :
    ∀ (fuel : Nat) {rs : List Ty} (ls : List (GroupFrame rs))
      (vs : List ((t : Ty) × Val t)) (tf : TFlat rs) (m m' : Mem 64) (rets : Tup Val rs),
      interpFlat M fuel ls vs tf m = .ok rets m' →
      ∀ k ∈ m, k ∈ m'
  | 0, _, _, _, _, _, _, _, h => by cases h
  | fuel + 1, _, ls, vs, tf, m, m', rets, h => by
    cases tf with
    | let_ op k =>
      dsimp only [interpFlat] at h
      cases hop : evalOp vs op with
      | none => rw [hop] at h; cases h
      | some r =>
        rw [hop] at h
        exact interpFlat_mem_subset fuel ls (pushTup r vs) k m m' rets h
    | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ | hlt =>
      cases h
    | exit _ args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args <;> rw [ha] at h <;> cases h
    | load t a k =>
      dsimp only [interpFlat] at h
      cases ha : evalArg vs a with
      | none => rw [ha] at h; cases h
      | some av =>
        rw [ha] at h; dsimp only at h
        cases hl : loadVal m t av with
        | none => rw [hl] at h; cases h
        | some v =>
          rw [hl] at h
          exact interpFlat_mem_subset fuel ls (⟨t, v⟩ :: vs) k m m' rets h
    | store v a k =>
      dsimp only [interpFlat] at h
      cases hv : evalArg vs v with
      | none => rw [hv] at h; cases h
      | some vv =>
        cases ha : evalArg vs a with
        | none => rw [hv, ha] at h; cases h
        | some av =>
          rw [hv, ha] at h; dsimp only at h
          cases hl : m.loadInt av _ with
          | none => rw [hl] at h; cases h
          | some _ =>
            rw [hl] at h
            intro addr haddr
            exact interpFlat_mem_subset fuel ls vs k (storeMem m _ av vv) m' rets h addr
              (mem_subset_storeMem addr haddr)
    | call f bs args k =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupFn M f _ bs with
        | none => rw [hl] at h; cases h
        | some calleeBody =>
          rw [hl] at h; dsimp only at h
          cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
          | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
          | ok rc m1 =>
            rw [hc] at h
            intro addr haddr
            exact interpFlat_mem_subset fuel ls (pushTup rc vs) k m1 m' rets h addr
              (interpFlat_mem_subset fuel [] (pushTup vargs []) (reifyFunc calleeBody) m m1 rc hc
                addr haddr)
    | callTable tbl bs idx args k =>
      dsimp only [interpFlat] at h
      cases hi : evalArg vs idx with
      | none => rw [hi] at h; cases h
      | some vidx =>
        cases ha : evalArgs vs args with
        | none => rw [hi, ha] at h; cases h
        | some vargs =>
          rw [hi, ha] at h; dsimp only at h
          cases ht : tbl.targets[vidx.toNat]? with
          | none => rw [ht] at h; cases h
          | some f =>
            rw [ht] at h; dsimp only at h
            cases hl : lookupFn M f _ bs with
            | none => rw [hl] at h; cases h
            | some calleeBody =>
              rw [hl] at h; dsimp only at h
              cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc calleeBody) m with
              | outOfFuel | ub | exit _ _ _ => rw [hc] at h; cases h
              | ok rc m1 =>
                rw [hc] at h
                intro addr haddr
                exact interpFlat_mem_subset fuel ls (pushTup rc vs) k m1 m' rets h addr
                  (interpFlat_mem_subset fuel [] (pushTup vargs []) (reifyFunc calleeBody)
                    m m1 rc hc addr haddr)
    | jnz c t e =>
      dsimp only [interpFlat] at h
      cases hc : evalArg vs c with
      | none => rw [hc] at h; cases h
      | some b =>
        rw [hc] at h
        cases b
        · exact interpFlat_mem_subset fuel ls vs e m m' rets h
        · exact interpFlat_mem_subset fuel ls vs t m m' rets h
    | jump j args =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs args with
      | none => rw [ha] at h; cases h
      | some vargs =>
        rw [ha] at h; dsimp only at h
        cases hl : lookupLabel ls j with
        | none => rw [hl] at h; cases h
        | some entry =>
          rcases entry with ⟨ts', b, vs_tgt, ls_tgt⟩
          rw [hl] at h; dsimp only at h
          cases hd : listTyDecEq ts' _ with
          | isFalse _ => rw [hd] at h; cases h
          | isTrue hts =>
            rw [hd] at h; dsimp only at h
            exact interpFlat_mem_subset fuel ls_tgt (pushTup (hts ▸ vargs) vs_tgt) b m m' rets h
    | ret vs' =>
      dsimp only [interpFlat] at h
      cases ha : evalArgs vs vs' with
      | none => rw [ha] at h; cases h
      | some _ =>
        rw [ha] at h; cases h
        intro addr haddr; exact haddr
    | group bodies k =>
      dsimp only [interpFlat] at h
      exact interpFlat_mem_subset fuel (GroupFrame.ofTBlocks bodies vs :: ls) vs k m m' rets h

private theorem loadBytes_isSome_of_mem {m : Mem 64} {a : BitVec 64} {n : Nat}
    (hall : ∀ i < n, a + BitVec.ofNat 64 i ∈ m) :
    ∃ bs : List UInt8, m.loadBytes a n = some bs := by
  have haux : ∀ (xs : List Nat), (∀ i ∈ xs, a + BitVec.ofNat 64 i ∈ m) →
      ∃ bs : List UInt8, (xs.map fun i => m.get? (a + BitVec.ofNat 64 i)).mapM id = some bs := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x rest ih =>
      intro hx
      have hmem : a + BitVec.ofNat 64 x ∈ m := hx x List.mem_cons_self
      obtain ⟨b, hb⟩ : ∃ b, m.get? (a + BitVec.ofNat 64 x) = some b := by
        rw [ExtHashMap.mem_iff_isSome_getElem?] at hmem
        cases hg : m[a + BitVec.ofNat 64 x]? with
        | none => rw [hg] at hmem; cases hmem
        | some v => exact ⟨v, by rwa [ExtHashMap.get?_eq_getElem?]⟩
      obtain ⟨bs, hbs⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      refine ⟨b :: bs, ?_⟩
      simp only [List.map_cons, List.mapM_cons, id_eq, hb]
      rw [hbs]; rfl
  obtain ⟨bs, hbs⟩ := haux (List.range n) (fun i hi => hall i (List.mem_range.mp hi))
  exact ⟨bs, by rw [mem_loadBytes_def]; exact hbs⟩

private theorem qbe3ReadOut_isSome_of_mem_subset {b0 b1 b2 : ByteArray} {m' : Mem 64}
    (hsub : ∀ k ∈ qbe3InitMem b0 b1 b2, k ∈ m') (rets : Tup Val [i64]) :
    ∃ out : Qbe3Out, qbe3ReadOut b0 b1 b2 rets m' = some out := by
  have hmem0 : ∀ i < b0.size, qbe3P0 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub
    unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inl (Or.inl ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩))
  have hmem1 : ∀ i < b1.size, qbe3P1 b0 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub
    unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff]
    exact Or.inl (Or.inr ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩))
  have hmem2 : ∀ i < b2.size, qbe3P2 b0 b1 + BitVec.ofNat 64 i ∈ m' := fun i hi => by
    apply hsub
    unfold qbe3InitMem
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    exact Or.inr ((mem_At_iff _ _ _).mpr ⟨i, by rw [Array.length_toList]; exact hi, rfl⟩)
  obtain ⟨r0, hr0⟩ := loadBytes_isSome_of_mem hmem0
  obtain ⟨r1, hr1⟩ := loadBytes_isSome_of_mem hmem1
  obtain ⟨r2, hr2⟩ := loadBytes_isSome_of_mem hmem2
  exact ⟨(UInt64.ofBitVec rets.1, ⟨r0.toArray⟩, ⟨r1.toArray⟩, ⟨r2.toArray⟩), by
    simp [qbe3ReadOut, hr0, hr1, hr2]⟩

private theorem list_mapM_id_append {α : Type} :
    ∀ (xs ys : List (Option α)) (r : List α),
      (xs ++ ys).mapM id = some r →
      ∃ r1 r2, xs.mapM id = some r1 ∧ ys.mapM id = some r2 ∧ r = r1 ++ r2 ∧ r1.length = xs.length
  | [], ys, r, h => ⟨[], r, rfl, h, rfl, rfl⟩
  | ox :: xs, ys, r, h => by
    simp only [List.cons_append, List.mapM_cons, id_eq, Option.bind_eq_bind] at h
    cases ox with
    | none => simp at h
    | some x =>
      simp only [Option.bind_some] at h
      cases htl : List.mapM id (xs ++ ys) with
      | none => rw [htl] at h; simp at h
      | some tl =>
        rw [htl] at h
        cases h
        obtain ⟨r1, r2, h1, h2, hr, hlen⟩ := list_mapM_id_append xs ys tl htl
        refine ⟨x :: r1, r2, ?_, h2, by rw [hr]; rfl, by simp [hlen]⟩
        simp only [List.mapM_cons, id_eq, h1]; rfl

private theorem loadBytes_prefix_of_loadBytes {m : Mem 64} {a : BitVec 64} {n len : Nat}
    {bs : List UInt8} (hle : len ≤ n) (h : m.loadBytes a n = some bs) :
    m.loadBytes a len = some (bs.take len) := by
  rw [mem_loadBytes_def] at h ⊢
  have hrng : List.range n = List.range len ++ (List.range n).drop len := by
    have ht : (List.range n).take len = List.range len := by
      apply List.ext_getElem
      · simp [Nat.min_eq_left hle]
      · intro i hi1 _; simp
    rw [← ht, List.take_append_drop]
  rw [hrng, List.map_append] at h
  obtain ⟨r1, r2, h1, _, hbs, hlen⟩ := list_mapM_id_append _ _ bs h
  have hlen' : r1.length = len := by simpa using hlen
  rw [hbs, List.take_left' hlen']
  exact h1

/-- Core upgrade: given `Qbe3Wp` (any postcondition `P`) and `mod.opsDet = true`, automatically
upgrades to `Qbe3WpSingleton mod fn b0 b1 b2` via `ModuleOk.orRun` + `interpFlat_complete`
(`<= std3`, zero per-module relocation proofs required!). -/
public theorem qbe3WpSingleton_of_qbe3Wp_opsDet {mod : Module} {fn : Sym} {b0 b1 b2 : ByteArray}
    {P : Qbe3Out → Prop} (hdet : mod.opsDet = true) (h : Qbe3Wp mod fn b0 b1 b2 P) :
    Qbe3WpSingleton mod fn b0 b1 b2 := by
  rcases qbe3Wp_to_ofModule h with ⟨hext, hno, hfit, Γ, body, hM, hmem, hwf, hwp_mod⟩
  haveI : ModuleNoStackAlloc mod := ⟨hno⟩
  obtain ⟨fuel, rets, m', hrun, out, hread, _⟩ :=
    interpFn_terminates_of_wp hM hext hmem hwp_mod
  have hM' : ModuleOk (Γ.orRun mod) mod := hM.orRun hdet
  have hrun_ok : runEnv mod fn qbe3Sig [i64] (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    ⟨body, fuel, .ok rets m', lookupFn_of_mem hM.nodup hmem, hrun,
      (fun hc => by cases hc), ⟨out, hread, rfl⟩⟩
  have hwp_sing : Func.wp (Γ.orRun mod) body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    runEnv_wp_of_mem hM.nodup hdet (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf
      (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) hrun_ok
  exact ⟨out, hext, hno, hfit, Γ.orRun mod, body, hM', hmem, hwp_sing⟩

/-! ### Direct 3-Buffer `NativeProc` Layouts (`in2Scr1`, `in1Scr2`, `in3Scr0`) -/

/-- The 3 standard 6-argument `(p0, l0, p1, l1, p2, l2)` `NativeAbi` layouts across LeanQbe. -/
public inductive Qbe3Layout where
  /-- 2 inputs + 1 scratch (`#[ptr 0, len 0, ptr 1, len 1, scratchPtr 0, scratchLen 0]`,
  `scratch = #[w]`, `outs` optional). Covers `lrat`, `cec`, `cecFd`, `arisca`, `ac`, `cc`, `field`,
  `lfkDirect`, `sundance`, `polyNorm`, `rx`, `bwen*`. -/
  | in2Scr1 (w : Nat) (outs : Array (Nat × Nat))
  /-- 1 input + 2 scratch (`#[ptr 0, len 0, scratchPtr 0, scratchLen 0, scratchPtr 1,
  scratchLen 1]`, `scratch = #[w0, w1]`, `outs = #[]`). Covers `ariscaWasmProc`. -/
  | in1Scr2 (w0 w1 : Nat)
  /-- 3 inputs + 0 scratch (`#[ptr 0, len 0, ptr 1, len 1, ptr 2, len 2]`, `scratch = #[]`,
  `outs = #[]`). Covers `elabToMiter`, `modWordToMiter`, `mulCutLink`, `trimWitness`,
  `verilogSpan`. -/
  | in3Scr0

/-- The `NativeAbi` corresponding to a `Qbe3Layout`. -/
@[expose] public def Qbe3Layout.abi : Qbe3Layout → NativeAbi
  | .in2Scr1 w outs =>
    NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] #[w] outs
  | .in1Scr2 w0 w1 =>
    NativeAbi.ofArgs
      #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .scratchPtr 1, .scratchLen 1] #[w0, w1] #[]
  | .in3Scr0 =>
    NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .ptr 2, .len 2] #[] #[]

private theorem qbe3_bufs_split_arenaMem {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    (arenaMem [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ⋆
      arenaMem [(qbe3P2 b0 b1, b2.data.toList)]) (qbe3InitMem b0 b1 b2) ∧
    (arenaMem [(qbe3P0, b0.data.toList)] ⋆
      arenaMem [(qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)])
      (qbe3InitMem b0 b1 b2) ∧
    (arenaMem [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList),
      (qbe3P2 b0 b1, b2.data.toList)] ⋆ arenaMem []) (qbe3InitMem b0 b1 b2) := by
  have hm := qbe3InitMem_arenaMem hfit
  have h1 : arenaMem ([(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ++
      [(qbe3P2 b0 b1, b2.data.toList)]) (qbe3InitMem b0 b1 b2) := hm
  rw [arenaMem_append] at h1
  have h2 : arenaMem ([(qbe3P0, b0.data.toList)] ++
      [(qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)]) (qbe3InitMem b0 b1 b2) := hm
  rw [arenaMem_append] at h2
  have h3 : arenaMem (qbe3Bufs b0 b1 b2 ++ []) (qbe3InitMem b0 b1 b2) := by
    simpa [List.append_nil] using hm
  rw [arenaMem_append] at h3
  exact ⟨h1, h2, h3⟩

private theorem qbe3_noWrap_splits {b0 b1 b2 : ByteArray}
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    (ArenaNoWrap [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)] ∧
      ArenaNoWrap [(qbe3P2 b0 b1, b2.data.toList)]) ∧
    (ArenaNoWrap [(qbe3P0, b0.data.toList)] ∧
      ArenaNoWrap [(qbe3P1 b0, b1.data.toList), (qbe3P2 b0 b1, b2.data.toList)]) ∧
    (ArenaNoWrap (qbe3Bufs b0 b1 b2) ∧ ArenaNoWrap []) := by
  have hnw := qbe3Bufs_noWrap hfit
  refine ⟨⟨fun p hp => hnw p ?_, fun p hp => hnw p ?_⟩,
          ⟨fun p hp => hnw p ?_, fun p hp => hnw p ?_⟩,
          ⟨hnw, fun _ hp => nomatch hp⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [qbe3Bufs]
  · simp only [List.mem_singleton] at hp; subst hp; simp [qbe3Bufs]
  · simp only [List.mem_singleton] at hp; subst hp; simp [qbe3Bufs]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [qbe3Bufs]

private theorem qbe3WpSingleton_of_wp_at_init {U : QbeUnit} {fn : Sym} {b0 b1 b2 : ByteArray}
    {Q : Post [i64]}
    (hext : U.mod.externs = []) (hdet : U.mod.opsDet = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes)
    {body : Func qbe3Sig [i64]} (hmem : (⟨fn, qbe3Sig, [i64], body⟩ : Fn) ∈ U.mod.fns)
    (hwp : Func.wp U.env body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      Q (fun _ _ _ _ => False)) :
    Qbe3WpSingleton U.mod fn b0 b1 b2 := by
  haveI hnoM : ModuleNoStackAlloc U.mod := ModuleNoStackAlloc.of_opsDet hdet
  rcases List.mem_iff_append.mp hmem with ⟨pre, post', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := U.modOk.fnsOk pre ⟨fn, qbe3Sig, [i64], body⟩ post' hsplit
  have hwp_mod : Func.wp (Env.ofModule U.mod U.env) body (qbe3Args b0 b1 b2)
      (qbe3InitMem b0 b1 b2) Q (fun _ _ _ _ => False) := by
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwp
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [hext] at he
  obtain ⟨fuel, rets, m', hrun, _⟩ := interpFn_terminates_of_wp U.modOk hext hmem hwp_mod
  have hsub := interpFlat_mem_subset fuel [] (pushTup (qbe3Args b0 b1 b2) [])
    (reifyFunc body) (qbe3InitMem b0 b1 b2) m' rets hrun
  obtain ⟨out, hread⟩ := qbe3ReadOut_isSome_of_mem_subset hsub rets
  have hM' : ModuleOk (U.env.orRun U.mod) U.mod := U.modOk.orRun hdet
  have hrun_ok : runEnv U.mod fn qbe3Sig [i64] (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    ⟨body, fuel, .ok rets m', lookupFn_of_mem U.modOk.nodup hmem, hrun,
      (fun hc => by cases hc), ⟨out, hread, rfl⟩⟩
  have hwp_sing : Func.wp (U.env.orRun U.mod) body (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) :=
    runEnv_wp_of_mem U.modOk.nodup hdet (Γ := U.env.orRun U.mod)
      (fun _ _ _ _ _ _ _ hr => Or.inr hr) hmem hwf (qbe3Args b0 b1 b2) (qbe3InitMem b0 b1 b2)
      (fun r m'' => ∃ o, qbe3ReadOut b0 b1 b2 r m'' = some o ∧ o = out)
      (fun _ _ _ _ => False) hrun_ok
  exact ⟨out, hext, hnoM.noStackAlloc, hfit, U.env.orRun U.mod, body, hM', hmem, hwp_sing⟩

/-- Direct bridge from ANY `opsDet` `in2Scr1` `NativeProc` (`2` inputs + `1` scratch) to
`Qbe3WpSingleton` (`<= std3`, zero axioms!). -/
public theorem qbe3WpSingleton_of_in2Scr1 {P : NativeProc} {w : Nat}
    {outsSpec : Array (Nat × Nat)}
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (habi : P.abi = (Qbe3Layout.in2Scr1 w outsSpec).abi)
    (b0 b1 : ByteArray)
    (hdom : P.dom #[b0.data.toList, b1.data.toList] = true)
    (hfit : b0.size + b1.size + w ≤ qbe3MaxBytes) :
    Qbe3WpSingleton P.unit.mod P.fn b0 b1 (zeroByteArray w) := by
  have hfit' : b0.size + b1.size + (zeroByteArray w).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hspec : QbeCallSpec P.unit P.fn (Qbe3Layout.in2Scr1 w outsSpec).abi P.dom P.post :=
    habi ▸ P.spec
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  let inBufs := [(qbe3P0, b0.data.toList), (qbe3P1 b0, b1.data.toList)]
  let scrBufs := [(qbe3P2 b0 b1, (zeroByteArray w).data.toList)]
  have hin : ArenaMatchesInputs inBufs #[b0.data.toList, b1.data.toList] :=
    ⟨rfl, fun i hi => by
      rcases i with _ | _ | k
      · rfl
      · rfl
      · simp at hi; omega⟩
  have hscr : ArenaMatchesScratch scrBufs #[w] :=
    ⟨rfl, fun j hj => by
      rcases j with _ | k
      · exact zeroByteArray_data_toList w
      · simp at hj⟩
  have hnw := (qbe3_noWrap_splits hfit').1
  have hm := (qbe3_bufs_split_arenaMem hfit').1
  have hwp0 := hwp #[b0.data.toList, b1.data.toList] hdom inBufs scrBufs hin hscr hnw.1 hnw.2
    (qbe3InitMem b0 b1 (zeroByteArray w)) hm
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in2Scr1 w outsSpec).abi.args.toList =
      qbe3Args b0 b1 (zeroByteArray w) := by
    have hl0 : b0.data.toList.length = b0.size := Array.length_toList
    have hl1 : b1.data.toList.length = b1.size := Array.length_toList
    have hl2 : (zeroByteArray w).data.toList.length = (zeroByteArray w).size := Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 b0.data.toList.length,
            qbe3P1 b0, BitVec.ofNat 64 b1.data.toList.length,
            qbe3P2 b0 b1, BitVec.ofNat 64 (zeroByteArray w).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  rw [hargs] at hwp0
  exact qbe3WpSingleton_of_wp_at_init hext hdet hfit' hmem hwp0

/-- Direct bridge from ANY `opsDet` `in1Scr2` `NativeProc` (`1` input + `2` scratch, e.g.
`ariscaWasmProc`) to `Qbe3WpSingleton` (`<= std3`, zero axioms!). -/
public theorem qbe3WpSingleton_of_in1Scr2 {P : NativeProc} {w0 w1 : Nat}
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (b0 : ByteArray)
    (hdom : P.dom #[b0.data.toList] = true)
    (hfit : b0.size + w0 + w1 ≤ qbe3MaxBytes) :
    Qbe3WpSingleton P.unit.mod P.fn b0 (zeroByteArray w0) (zeroByteArray w1) := by
  have hfit' : b0.size + (zeroByteArray w0).size + (zeroByteArray w1).size ≤ qbe3MaxBytes := by
    simpa [zeroByteArray_size] using hfit
  have hspec : QbeCallSpec P.unit P.fn (Qbe3Layout.in1Scr2 w0 w1).abi P.dom P.post :=
    habi ▸ P.spec
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  let inBufs := [(qbe3P0, b0.data.toList)]
  let scrBufs := [(qbe3P1 b0, (zeroByteArray w0).data.toList),
                  (qbe3P2 b0 (zeroByteArray w0), (zeroByteArray w1).data.toList)]
  have hin : ArenaMatchesInputs inBufs #[b0.data.toList] :=
    ⟨rfl, fun i hi => by
      rcases i with _ | k
      · rfl
      · simp at hi⟩
  have hscr : ArenaMatchesScratch scrBufs #[w0, w1] :=
    ⟨rfl, fun j hj => by
      rcases j with _ | _ | k
      · exact zeroByteArray_data_toList w0
      · exact zeroByteArray_data_toList w1
      · simp at hj; omega⟩
  have hnw := (qbe3_noWrap_splits hfit').2.1
  have hm := (qbe3_bufs_split_arenaMem hfit').2.1
  have hwp0 := hwp #[b0.data.toList] hdom inBufs scrBufs hin hscr hnw.1 hnw.2
    (qbe3InitMem b0 (zeroByteArray w0) (zeroByteArray w1)) hm
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in1Scr2 w0 w1).abi.args.toList =
      qbe3Args b0 (zeroByteArray w0) (zeroByteArray w1) := by
    have hl0 : b0.data.toList.length = b0.size := Array.length_toList
    have hl1 : (zeroByteArray w0).data.toList.length = (zeroByteArray w0).size :=
      Array.length_toList
    have hl2 : (zeroByteArray w1).data.toList.length = (zeroByteArray w1).size :=
      Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 b0.data.toList.length,
            qbe3P1 b0, BitVec.ofNat 64 (zeroByteArray w0).data.toList.length,
            qbe3P2 b0 (zeroByteArray w0),
            BitVec.ofNat 64 (zeroByteArray w1).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  rw [hargs] at hwp0
  exact qbe3WpSingleton_of_wp_at_init hext hdet hfit' hmem hwp0

/-- Direct bridge from ANY `opsDet` `in3Scr0` `NativeProc` (`3` inputs + `0` scratch) to
`Qbe3WpSingleton` (`<= std3`, zero axioms!). -/
public theorem qbe3WpSingleton_of_in3Scr0 {P : NativeProc}
    (hext : P.unit.mod.externs = []) (hdet : P.unit.mod.opsDet = true)
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (b0 b1 b2 : ByteArray)
    (hdom : P.dom #[b0.data.toList, b1.data.toList, b2.data.toList] = true)
    (hfit : b0.size + b1.size + b2.size ≤ qbe3MaxBytes) :
    Qbe3WpSingleton P.unit.mod P.fn b0 b1 b2 := by
  have hspec : QbeCallSpec P.unit P.fn Qbe3Layout.in3Scr0.abi P.dom P.post := habi ▸ P.spec
  rcases hspec with ⟨body, hmem, _, _, hwp⟩
  let inBufs := qbe3Bufs b0 b1 b2
  have hin : ArenaMatchesInputs inBufs #[b0.data.toList, b1.data.toList, b2.data.toList] :=
    ⟨rfl, fun i hi => by
      rcases i with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · simp at hi; omega⟩
  have hscr : ArenaMatchesScratch [] #[] := ⟨rfl, fun _ hj => by simp at hj⟩
  have hnw := (qbe3_noWrap_splits hfit).2.2
  have hm := (qbe3_bufs_split_arenaMem hfit).2.2
  have hwp0 := hwp #[b0.data.toList, b1.data.toList, b2.data.toList] hdom inBufs [] hin hscr
    hnw.1 hnw.2 (qbe3InitMem b0 b1 b2) hm
  have hargs : nativeArgs inBufs [] Qbe3Layout.in3Scr0.abi.args.toList = qbe3Args b0 b1 b2 :=
    nativeArgs_in3Scr0 qbe3P0 (qbe3P1 b0) (qbe3P2 b0 b1) b0 b1 b2
  rw [hargs] at hwp0
  exact qbe3WpSingleton_of_wp_at_init hext hdet hfit hmem hwp0

/-! ### Zero-Axiom `NativeProc.Returns` & `NativeProc.post` Eliminators from `evalQbe3Wp` -/

private theorem nativeProc_returns_of_evalQbe3Wp_core {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} {spec : QbeCallSpec U fn abi dom post}
    {ins : NativeInputs} {b0 b1 b2 : ByteArray}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hext : U.mod.externs = []) (hdom : dom ins = true)
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) (qbe3InitMem b0 b1 b2))
    (hsig : nativeSig abi.args.toList = qbe3Sig)
    (hargs : hsig ▸ nativeArgs inBufs scrBufs abi.args.toList = qbe3Args b0 b1 b2)
    (hwp : Qbe3WpSingleton U.mod fn b0 b1 b2)
    {outs : NativeOutputs}
    (hread_outs : ∀ rets m', qbe3ReadOut b0 b1 b2 rets m' =
      some (evalQbe3Wp U.mod fn b0 b1 b2 hwp) →
      ArenaReadsOuts m' scrBufs abi.outs outs) :
    (NativeProc.mk U fn abi dom post spec).Returns ins
      ⟨(evalQbe3Wp U.mod fn b0 b1 b2 hwp).1.toBitVec, outs⟩ := by
  obtain ⟨e, hrun⟩ := evalQbe3Wp_witness U.mod fn b0 b1 b2 hwp
  refine ⟨hdom, fun post' hspec' => ?_⟩
  rcases hspec' with ⟨body, hmem, _, _, hwp'⟩
  have hwp0 := hwp' ins hdom inBufs scrBufs hin hscr hnwi hnws (qbe3InitMem b0 b1 b2) hm
  rcases List.mem_iff_append.mp hmem with ⟨pre, post'', hsplit⟩
  have ⟨hwf, hcalls, _⟩ := U.modOk.fnsOk pre
    ⟨fn, nativeSig abi.args.toList, [i64], body⟩ post'' hsplit
  have hwp_mod : Func.wp (Env.ofModule U.mod U.env) body
      (nativeArgs inBufs scrBufs abi.args.toList) (qbe3InitMem b0 b1 b2)
      (fun rets m' => ∃ outs' : NativeOutputs,
        ArenaReadsOuts m' scrBufs abi.outs outs' ∧ post' ins ⟨rets.1, outs'⟩)
      (fun _ _ _ _ => False) := by
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) _ (Tup.units _))
      hcalls (fun g as bs hmem_g _ _ _ _ hg => ⟨?_, hg⟩) _ hwp0
    rcases List.mem_append.mp hmem_g with hp | he
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hp)
    · simp [hext] at he
  let fm := FlatModule.ofModule U.mod
  have hlook := lookupFnLinear_of_mem (FlatModule.ofModule_refines U.mod)
    U.modOk.nodup hmem
  have hfn_eq : ∀ {as : List Ty} (has : as = qbe3Sig)
      (body' : Func as [i64]) (args' : Tup Val as),
      has ▸ args' = qbe3Args b0 b1 b2 →
      body'.Wf →
      lookupFnLinear fm fn as [i64] = some (reifyFunc body') →
      Func.wp (Env.ofModule U.mod U.env) body' args' (qbe3InitMem b0 b1 b2)
        (fun rets m' => ∃ outs' : NativeOutputs,
          ArenaReadsOuts m' scrBufs abi.outs outs' ∧ post' ins ⟨rets.1, outs'⟩)
        (fun _ _ _ _ => False) →
      post' ins ⟨(evalQbe3Wp U.mod fn b0 b1 b2 hwp).1.toBitVec, outs⟩ := by
    intro as has body' args' hargs' hwf' hlook' hwp_mod'
    subst has
    dsimp only at hargs'
    rw [hargs'] at hwp_mod'
    unfold interpQbe3Call at hrun
    rw [hlook'] at hrun
    dsimp only at hrun
    have hrenorm := Func.renorm_spec hwf' hwp_mod'
    dsimp only [Func.wp, Func.renorm, denoteFunc] at hrenorm
    have hEnv := flatEnv_sound_of_moduleOk U.modOk hext (FlatModule.ofModule_refines U.mod)
    have hok := specInterpFlat_sound fm (Env.ofModule U.mod U.env) hEnv (2 ^ e) _ _ [] []
      (pushTup (qbe3Args b0 b1 b2) []) (reifyFunc body') (qbe3InitMem b0 b1 b2) .nil hrenorm
    cases hs : specInterpFlat fm (2 ^ e) [] (pushTup (qbe3Args b0 b1 b2) [])
        (reifyFunc body') (qbe3InitMem b0 b1 b2) with
    | outOfFuel | ub | exit _ _ _ => rw [hs] at hrun; cases hrun
    | ok rets m' =>
      rw [hs] at hrun hok
      dsimp only [SpecOk] at hok
      dsimp only at hrun
      obtain ⟨outs', hreads', hpost'⟩ := hok
      have hreads_ours := hread_outs rets m' hrun
      have houts_eq := ArenaReadsOuts.unique hreads_ours hreads'
      subst houts_eq
      have hrc_eq : (evalQbe3Wp U.mod fn b0 b1 b2 hwp).1.toBitVec = rets.1 := by
        unfold qbe3ReadOut at hrun
        cases h0 : m'.loadBytes qbe3P0 b0.size <;>
          cases h1 : m'.loadBytes (qbe3P1 b0) b1.size <;>
          cases h2 : m'.loadBytes (qbe3P2 b0 b1) b2.size <;>
          simp only [h0, h1, h2] at hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · cases hrun
        · exact congrArg (fun x : Qbe3Out => x.1.toBitVec) (Option.some.inj hrun).symm
      rw [hrc_eq]
      exact hpost'
  exact hfn_eq hsig body (nativeArgs inBufs scrBufs abi.args.toList) hargs hwf hlook hwp_mod

private theorem arenaMatchesInputs_sized1 (p0 : BitVec 64) (sb0 : SizedBytes) :
    ArenaMatchesInputs [(p0, sb0.toByteArray.data.toList)] (sizedInputs #[sb0]) := by
  refine ⟨by simp [sizedInputs], fun i hi => ?_⟩
  rcases i with _ | k
  · simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  · simp [sizedInputs] at hi

private theorem arenaMatchesInputs_sized2 (p0 p1 : BitVec 64) (sb0 sb1 : SizedBytes) :
    ArenaMatchesInputs [(p0, sb0.toByteArray.data.toList), (p1, sb1.toByteArray.data.toList)]
      (sizedInputs #[sb0, sb1]) := by
  refine ⟨by simp [sizedInputs], fun i hi => ?_⟩
  rcases i with _ | _ | k
  · simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  · simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  · simp [sizedInputs] at hi; omega

private theorem arenaMatchesInputs_sized3 (p0 p1 p2 : BitVec 64) (sb0 sb1 sb2 : SizedBytes) :
    ArenaMatchesInputs [(p0, sb0.toByteArray.data.toList), (p1, sb1.toByteArray.data.toList),
      (p2, sb2.toByteArray.data.toList)] (sizedInputs #[sb0, sb1, sb2]) := by
  refine ⟨by simp [sizedInputs], fun i hi => ?_⟩
  rcases i with _ | _ | _ | k
  · simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  · simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  · simp [sizedInputs, SizedBytes.toByteArray_data_toList]
  · simp [sizedInputs] at hi; omega

/-- Zero-axiom `NativeProc.Returns` bridge for `in2Scr1` with `outs = #[]` (`rc`-only):
requires ONLY `(evalQbe3Wp ...).1 = rc` (proved by `Eq.refl` under the swapped kernel hook, with
ZERO large scratch buffers in the emitted proof term!). -/
public theorem nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut {P : NativeProc} {w : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 =
      rc) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hext habi hdom hwp hrc ⊢
  subst habi
  have hfit' : sb0.toByteArray.size + sb1.toByteArray.size + (zeroByteArray w).size ≤
      qbe3MaxBytes := by
    simpa [sizedBytes_toByteArray_size, zeroByteArray_size] using hfit
  let inBufs := [(qbe3P0, sb0.toByteArray.data.toList),
                 (qbe3P1 sb0.toByteArray, sb1.toByteArray.data.toList)]
  let scrBufs := [(qbe3P2 sb0.toByteArray sb1.toByteArray, (zeroByteArray w).data.toList)]
  have hin : ArenaMatchesInputs inBufs (sizedInputs #[sb0, sb1]) :=
    arenaMatchesInputs_sized2 qbe3P0 (qbe3P1 sb0.toByteArray) sb0 sb1
  have hscr : ArenaMatchesScratch scrBufs (Qbe3Layout.in2Scr1 w #[]).abi.scratch :=
    ⟨rfl, fun j hj => by
      rcases j with _ | k
      · exact zeroByteArray_data_toList w
      · simp [Qbe3Layout.abi, NativeAbi.ofArgs] at hj⟩
  have hnw := (qbe3_noWrap_splits hfit').1
  have hm := (qbe3_bufs_split_arenaMem hfit').1
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in2Scr1 w #[]).abi.args.toList =
      qbe3Args sb0.toByteArray sb1.toByteArray (zeroByteArray w) := by
    have hl0 : sb0.toByteArray.data.toList.length = sb0.toByteArray.size := Array.length_toList
    have hl1 : sb1.toByteArray.data.toList.length = sb1.toByteArray.size := Array.length_toList
    have hl2 : (zeroByteArray w).data.toList.length = (zeroByteArray w).size := Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 sb0.toByteArray.data.toList.length,
            qbe3P1 sb0.toByteArray, BitVec.ofNat 64 sb1.toByteArray.data.toList.length,
            qbe3P2 sb0.toByteArray sb1.toByteArray,
            BitVec.ofNat 64 (zeroByteArray w).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  have hret := nativeProc_returns_of_evalQbe3Wp_core (spec := spec) (outs := sizedOutputs #[])
    hext hdom hin hscr hnw.1 hnw.2 hm rfl hargs hwp
    (fun _ _ _ => by
      have h0 : sizedOutputs #[] = #[] := by simp [sizedOutputs]
      rw [h0]
      exact ArenaReadsOuts.empty)
  rwa [hrc] at hret

/-- Zero-axiom `NativeProc.Returns` bridge for `in2Scr1` with 1 scratch slice `#[(0, outLen)]`
and `paddedByteArray` readback (`O(1)` GMP `natSlice`, zero byte-by-byte kernel decoding!). -/
public theorem nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1 {P : NativeProc} {w outLen : Nat}
    {sb0 sb1 : SizedBytes} {rc : UInt64} {pfxLen pfxNat outNat : Nat}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1]) = true)
    (hfit : sb0.len + sb1.len + w ≤ qbe3MaxBytes)
    (hle : outLen ≤ w)
    (hwp : Qbe3WpSingleton P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray (zeroByteArray w) hwp).1 =
      rc)
    (hb2 : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray
        (zeroByteArray w) hwp).2.2.2 = paddedByteArray pfxLen pfxNat w)
    (hmod : pfxNat % (Nat.shiftLeft 1 (8 * min outLen pfxLen)) =
      outNat % (Nat.shiftLeft 1 (8 * outLen))) :
    P.Returns (sizedInputs #[sb0, sb1]) ⟨rc.toBitVec, sizedOutputs #[⟨outLen, outNat⟩]⟩ := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hext habi hdom hwp hrc hb2 ⊢
  subst habi
  have hfit' : sb0.toByteArray.size + sb1.toByteArray.size + (zeroByteArray w).size ≤
      qbe3MaxBytes := by
    simpa [sizedBytes_toByteArray_size, zeroByteArray_size] using hfit
  let inBufs := [(qbe3P0, sb0.toByteArray.data.toList),
                 (qbe3P1 sb0.toByteArray, sb1.toByteArray.data.toList)]
  let scrBufs := [(qbe3P2 sb0.toByteArray sb1.toByteArray, (zeroByteArray w).data.toList)]
  have hin : ArenaMatchesInputs inBufs (sizedInputs #[sb0, sb1]) :=
    arenaMatchesInputs_sized2 qbe3P0 (qbe3P1 sb0.toByteArray) sb0 sb1
  have hscr : ArenaMatchesScratch scrBufs (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi.scratch :=
    ⟨rfl, fun j hj => by
      rcases j with _ | k
      · exact zeroByteArray_data_toList w
      · simp [Qbe3Layout.abi, NativeAbi.ofArgs] at hj⟩
  have hnw := (qbe3_noWrap_splits hfit').1
  have hm := (qbe3_bufs_split_arenaMem hfit').1
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in2Scr1 w #[(0, outLen)]).abi.args.toList =
      qbe3Args sb0.toByteArray sb1.toByteArray (zeroByteArray w) := by
    have hl0 : sb0.toByteArray.data.toList.length = sb0.toByteArray.size := Array.length_toList
    have hl1 : sb1.toByteArray.data.toList.length = sb1.toByteArray.size := Array.length_toList
    have hl2 : (zeroByteArray w).data.toList.length = (zeroByteArray w).size := Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 sb0.toByteArray.data.toList.length,
            qbe3P1 sb0.toByteArray, BitVec.ofNat 64 sb1.toByteArray.data.toList.length,
            qbe3P2 sb0.toByteArray sb1.toByteArray,
            BitVec.ofNat 64 (zeroByteArray w).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  have hret := nativeProc_returns_of_evalQbe3Wp_core (spec := spec)
    (outs := sizedOutputs #[⟨outLen, outNat⟩])
    hext hdom hin hscr hnw.1 hnw.2 hm rfl hargs hwp fun rets m' hread => by
      unfold qbe3ReadOut at hread
      cases h0 : m'.loadBytes qbe3P0 sb0.toByteArray.size <;>
        cases h1 : m'.loadBytes (qbe3P1 sb0.toByteArray) sb1.toByteArray.size <;>
        cases h2 : m'.loadBytes (qbe3P2 sb0.toByteArray sb1.toByteArray) (zeroByteArray w).size <;>
        simp only [h0, h1, h2] at hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · cases hread
      · rename_i r0 r1 r2
        have hb2_eq : (⟨r2.toArray⟩ : ByteArray) = paddedByteArray pfxLen pfxNat w := by
          have heq := Option.some.inj hread
          exact (congrArg (fun x : Qbe3Out => x.2.2.2) heq).trans hb2
        have hr2_eq : r2 = (paddedByteArray pfxLen pfxNat w).data.toList := by
          have h := congrArg (fun ba : ByteArray => ba.data.toList) hb2_eq
          simpa using h
        rw [zeroByteArray_size] at h2
        have hpref := loadBytes_prefix_of_loadBytes hle h2
        rw [hr2_eq, paddedByteArray_take_eq_sizedBytes pfxLen pfxNat w outLen outNat hle hmod]
          at hpref
        have h1 : sizedOutputs #[⟨outLen, outNat⟩] = #[(SizedBytes.mk outLen outNat).toList] := by
          simp [sizedOutputs]
        rw [h1]
        exact ArenaReadsOuts.singleton (by exact hpref)
  rwa [hrc] at hret

/-- Zero-axiom `NativeProc.Returns` bridge for `in1Scr2` (`1` input + `2` scratch, `outs = #[]`,
e.g. `ariscaWasmProc`!). -/
public theorem nativeProc_returns_of_evalQbe3Wp_in1Scr2 {P : NativeProc} {w0 w1 : Nat}
    {sb0 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = (Qbe3Layout.in1Scr2 w0 w1).abi)
    (hdom : P.dom (sizedInputs #[sb0]) = true)
    (hfit : sb0.len + w0 + w1 ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton P.unit.mod P.fn sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1))
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray (zeroByteArray w0)
        (zeroByteArray w1) hwp).1 = rc) :
    P.Returns (sizedInputs #[sb0]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hext habi hdom hwp hrc ⊢
  subst habi
  have hfit' : sb0.toByteArray.size + (zeroByteArray w0).size + (zeroByteArray w1).size ≤
      qbe3MaxBytes := by
    simpa [sizedBytes_toByteArray_size, zeroByteArray_size] using hfit
  let inBufs := [(qbe3P0, sb0.toByteArray.data.toList)]
  let scrBufs := [(qbe3P1 sb0.toByteArray, (zeroByteArray w0).data.toList),
                  (qbe3P2 sb0.toByteArray (zeroByteArray w0), (zeroByteArray w1).data.toList)]
  have hin : ArenaMatchesInputs inBufs (sizedInputs #[sb0]) :=
    arenaMatchesInputs_sized1 qbe3P0 sb0
  have hscr : ArenaMatchesScratch scrBufs (Qbe3Layout.in1Scr2 w0 w1).abi.scratch :=
    ⟨rfl, fun j hj => by
      rcases j with _ | _ | k
      · exact zeroByteArray_data_toList w0
      · exact zeroByteArray_data_toList w1
      · simp [Qbe3Layout.abi, NativeAbi.ofArgs] at hj; omega⟩
  have hnw := (qbe3_noWrap_splits hfit').2.1
  have hm := (qbe3_bufs_split_arenaMem hfit').2.1
  have hargs : nativeArgs inBufs scrBufs (Qbe3Layout.in1Scr2 w0 w1).abi.args.toList =
      qbe3Args sb0.toByteArray (zeroByteArray w0) (zeroByteArray w1) := by
    have hl0 : sb0.toByteArray.data.toList.length = sb0.toByteArray.size := Array.length_toList
    have hl1 : (zeroByteArray w0).data.toList.length = (zeroByteArray w0).size :=
      Array.length_toList
    have hl2 : (zeroByteArray w1).data.toList.length = (zeroByteArray w1).size :=
      Array.length_toList
    change (qbe3P0, BitVec.ofNat 64 sb0.toByteArray.data.toList.length,
            qbe3P1 sb0.toByteArray, BitVec.ofNat 64 (zeroByteArray w0).data.toList.length,
            qbe3P2 sb0.toByteArray (zeroByteArray w0),
            BitVec.ofNat 64 (zeroByteArray w1).data.toList.length, ()) = _
    rw [hl0, hl1, hl2]; rfl
  have hret := nativeProc_returns_of_evalQbe3Wp_core (spec := spec) (outs := sizedOutputs #[])
    hext hdom hin hscr hnw.1 hnw.2 hm rfl hargs hwp
    (fun _ _ _ => by
      have h0 : sizedOutputs #[] = #[] := by simp [sizedOutputs]
      rw [h0]
      exact ArenaReadsOuts.empty)
  rwa [hrc] at hret

/-- Zero-axiom `NativeProc.Returns` bridge for `in3Scr0` (`3` inputs + `0` scratch, `outs = #[]`,
e.g. `trimWitness`, `elabToMiter`, `verilogSpan`, `modWordToMiter`, `mulCutLink`). -/
public theorem nativeProc_returns_of_evalQbe3Wp_in3Scr0 {P : NativeProc}
    {sb0 sb1 sb2 : SizedBytes} {rc : UInt64}
    (hext : P.unit.mod.externs = [])
    (habi : P.abi = Qbe3Layout.in3Scr0.abi)
    (hdom : P.dom (sizedInputs #[sb0, sb1, sb2]) = true)
    (hfit : sb0.len + sb1.len + sb2.len ≤ qbe3MaxBytes)
    (hwp : Qbe3WpSingleton P.unit.mod P.fn sb0.toByteArray sb1.toByteArray sb2.toByteArray)
    (hrc : (evalQbe3Wp P.unit.mod P.fn sb0.toByteArray sb1.toByteArray sb2.toByteArray hwp).1 =
      rc) :
    P.Returns (sizedInputs #[sb0, sb1, sb2]) ⟨rc.toBitVec, sizedOutputs #[]⟩ := by
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hext habi hdom hwp hrc ⊢
  subst habi
  have hfit' : sb0.toByteArray.size + sb1.toByteArray.size + sb2.toByteArray.size ≤
      qbe3MaxBytes := by
    simpa [sizedBytes_toByteArray_size] using hfit
  let inBufs := qbe3Bufs sb0.toByteArray sb1.toByteArray sb2.toByteArray
  have hin : ArenaMatchesInputs inBufs (sizedInputs #[sb0, sb1, sb2]) :=
    arenaMatchesInputs_sized3 qbe3P0 (qbe3P1 sb0.toByteArray)
      (qbe3P2 sb0.toByteArray sb1.toByteArray) sb0 sb1 sb2
  have hscr : ArenaMatchesScratch [] Qbe3Layout.in3Scr0.abi.scratch :=
    ⟨rfl, fun _ hj => by simp [Qbe3Layout.abi, NativeAbi.ofArgs] at hj⟩
  have hnw := (qbe3_noWrap_splits hfit').2.2
  have hm := (qbe3_bufs_split_arenaMem hfit').2.2
  have hargs : nativeArgs inBufs [] Qbe3Layout.in3Scr0.abi.args.toList =
      qbe3Args sb0.toByteArray sb1.toByteArray sb2.toByteArray :=
    nativeArgs_in3Scr0 qbe3P0 (qbe3P1 sb0.toByteArray)
      (qbe3P2 sb0.toByteArray sb1.toByteArray) sb0.toByteArray sb1.toByteArray sb2.toByteArray
  have hret := nativeProc_returns_of_evalQbe3Wp_core (spec := spec) (outs := sizedOutputs #[])
    hext hdom hin hscr hnw.1 hnw.2 hm rfl hargs hwp
    (fun _ _ _ => by
      have h0 : sizedOutputs #[] = #[] := by simp [sizedOutputs]
      rw [h0]
      exact ArenaReadsOuts.empty)
  rwa [hrc] at hret

/-! ## 5. `#assert_std3` Axiom Hygiene Guards -/

#assert_std3 zeroByteArray
#assert_std3 paddedByteArray
#assert_std3 paddedByteArray_take_eq_sizedBytes
#assert_std3 zeroByteArray_take_eq_sizedBytes
#assert_std3 Qbe3Wp
#assert_std3 Qbe3WpAll
#assert_std3 Qbe3WpSingleton
#assert_std3 evalQbe3Wp
#assert_std3 evalQbe3Wp_irrel
#assert_std3 evalQbe3Wp_sound
#assert_std3 evalQbe3Wp_unique
#assert_std3 evalQbe3Wp_eq_of_interpQbe3Call
#assert_std3 evalQbe3Wp_rc_eq_of_realization
#assert_std3 qbe3WpSingleton_of_qbe3Wp_opsDet
#assert_std3 qbe3WpSingleton_of_in2Scr1
#assert_std3 qbe3WpSingleton_of_in1Scr2
#assert_std3 qbe3WpSingleton_of_in3Scr0
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in2Scr1_noOut
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in2Scr1_out1
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in1Scr2
#assert_std3 nativeProc_returns_of_evalQbe3Wp_in3Scr0

end LeanQbe.T.Native
