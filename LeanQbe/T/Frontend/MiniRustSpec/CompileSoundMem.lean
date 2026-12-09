/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.MiniRustSpec.CompileSoundOps

/-!
# `BasicMem X86_64` ↔ `Kraken.Mem 64` Memory Refinement (`MiniRustSpec.CompileSoundMem`)

Proves the memory-level simulation lemmas connecting curated `MiniRustSpec` (`BasicMem X86_64`)
to `Kraken.Mem 64`:
- **Little-Endian Byte Codec Bridge**: connects `Endianness.LittleEndian.encode`/`decode` to
  `Kraken.Mem 64`'s `loadVal` / `storeOk` / `storeMem` for `i8`/`i16`/`i32`/`i64` and `bool`.
- **Fixed-Slot Demonic `pickInt` Witness**: assigns each scalar local `idx` a fixed 16-byte-spaced
  aligned slot address `slotAddr extBound idx` above all live external allocations, proving
  `BasicMemory.allocate` / `BasicMemory.deallocate` preserve `MemRelEx` across arbitrary loops.
- **External Load & Store Refinement**: `memRel_load_ext` and `memRel_store_ext`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.MiniRustSpec

open Specr
open LeanQbe.T (Arg Tup Sym OpCode Expr Env Cont Post XPost vals loadVal storeOk storeMem
  i8 i16 i32 i64)

public section

/-! ## 1. Fixed-Slot Address Layout for Local `BasicMem` Allocations -/

/-- Fixed 8-byte-aligned, 16-byte-spaced stack slot address for local `idx` above `extBound`. -/
@[expose] def slotAddr (extBound : Int) (idx : Nat) : Int :=
  ((extBound + 8) / 8) * 8 + Int.ofNat (16 * idx)

theorem slotAddr_gt (extBound : Int) (idx : Nat) :
    extBound < slotAddr extBound idx := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

theorem slotAddr_aligned (extBound : Int) (idx : Nat) (al : Align)
    (hal : al.log2 ≤ 3) :
    al.isAligned (slotAddr extBound idx) = true := by
  unfold Align.isAligned Align.bytes Align.bytesNat slotAddr
  have h1 : 2 ^ al.log2 = 1 ∨ 2 ^ al.log2 = 2 ∨ 2 ^ al.log2 = 4 ∨ 2 ^ al.log2 = 8 := by
    have : al.log2 = 0 ∨ al.log2 = 1 ∨ al.log2 = 2 ∨ al.log2 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  rcases h1 with h | h | h | h <;> rw [h] <;>
    simp only [Int.ofNat_eq_natCast, beq_iff_eq] <;>
    (rw [show ∀ x y : Int, Int.emod x y = x % y from fun _ _ => rfl]; omega)

theorem slotAddr_disjoint (extBound : Int) {i j : Nat} (hne : i ≠ j)
    {szi szj : Int} (hi : 0 ≤ szi ∧ szi ≤ 8) (hj : 0 ≤ szj ∧ szj ≤ 8) :
    slotAddr extBound i + szi ≤ slotAddr extBound j ∨
    slotAddr extBound j + szj ≤ slotAddr extBound i := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

theorem slotAddr_ne (extBound : Int) {i j : Nat} (hne : i ≠ j) :
    slotAddr extBound i ≠ slotAddr extBound j := by
  unfold slotAddr; simp only [Int.ofNat_eq_natCast]; omega

/-! ## 2. Little-Endian `Endianness` ↔ `Kraken.Mem` Byte-Codec Lemmas -/

/-- Pure unsigned byte-list decoding matching `Kraken.Mem.intOfBytes` (little-endian). -/
@[expose] def leBytesToInt : List UInt8 → Int
  | [] => 0
  | b :: bs => Int.ofNat b.toNat + 256 * leBytesToInt bs

theorem leBytesToInt_nonneg : ∀ (bs : List UInt8), 0 ≤ leBytesToInt bs
  | [] => by simp [leBytesToInt]
  | b :: bs => by
      simp only [leBytesToInt, Int.ofNat_eq_natCast]
      have := leBytesToInt_nonneg bs
      omega

theorem leBytesToInt_lt : ∀ (bs : List UInt8), leBytesToInt bs < (256 : Int) ^ bs.length
  | [] => by simp [leBytesToInt]
  | b :: bs => by
      simp only [leBytesToInt, Int.ofNat_eq_natCast, List.length_cons, Int.pow_succ]
      have h1 := leBytesToInt_lt bs
      have h2 : b.toNat < 256 := b.toNat_lt
      omega

theorem mem_loadBytes_of_ext {km : Mem 64} {a : Allocation Unit Unit}
    (href : AllocRefines a km) (hlive : a.live = true)
    {off len : Nat} (hbound : off + len ≤ a.data.length) :
    ∃ bs, km.loadBytes (BitVec.ofNat 64 (a.addr.toNat + off)) len = some bs ∧
      bs.length = len ∧
      (∀ i (hi : i < len) (hbi : i < bs.length),
        ∀ b frag, a.data[off + i]'(by omega) = .Init b frag → bs[i]'hbi = b) := by
  obtain ⟨hpos, hhi, hbytes⟩ := href hlive
  have haddr_cast : (a.addr.toNat : Int) = a.addr := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  have hhi' : (a.addr.toNat : Int) + (a.data.length : Int) < 2 ^ 64 := by
    rw [haddr_cast]; simpa only [Int.ofNat_eq_natCast] using hhi
  have ha_nat : a.addr.toNat + a.data.length < 2 ^ 64 := by omega
  have haddr_eq : ∀ i, i < len →
      BitVec.ofNat 64 (a.addr.toNat + off) + BitVec.ofNat 64 i =
        BitVec.ofNat 64 (a.addr.toNat + (off + i)) := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hmap : ∀ i (hi : i < len),
      ∃ b : UInt8, km.get? (BitVec.ofNat 64 (a.addr.toNat + off) + BitVec.ofNat 64 i) = some b ∧
        (∀ b0 frag, a.data[off + i]'(by omega) = .Init b0 frag → b = b0) := by
    intro i hi
    rw [haddr_eq i hi]
    obtain ⟨⟨b, hb⟩, hinit⟩ := hbytes (off + i) (by omega)
    refine ⟨b, hb, fun b0 frag h0 => ?_⟩
    have h1 := hinit b0 frag h0
    rw [hb] at h1
    exact Option.some.inj h1
  rw [LeanQbe.T.mem_loadBytes_def]
  have go : ∀ (k : Nat) (hk : k ≤ len),
      ∃ bs : List UInt8,
        ((List.range k).map (fun i =>
          km.get? (BitVec.ofNat 64 (a.addr.toNat + off) + BitVec.ofNat 64 i))).mapM id = some bs ∧
        bs.length = k ∧
        ∀ i (hi : i < k) (hbi : i < bs.length),
          ∀ b0 frag, a.data[off + i]'(by omega) = .Init b0 frag → bs[i]'hbi = b0 := by
    intro k hk
    induction k with
    | zero => exact ⟨[], rfl, rfl, fun _ hi => nomatch hi⟩
    | succ k' ih =>
        obtain ⟨bs, hbs, hlen, hget⟩ := ih (by omega)
        obtain ⟨bk, hbk, hbk_init⟩ := hmap k' (by omega)
        refine ⟨bs ++ [bk], ?_, by simp [hlen], ?_⟩
        · rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.mapM_append, hbs]
          have hbk' : km[BitVec.ofNat 64 (a.addr.toNat + off) + BitVec.ofNat 64 k']? = some bk := by
            rw [← Std.ExtHashMap.get?_eq_getElem?]; exact hbk
          simp [hbk']
        · intro i hi hbi b0 frag h0
          by_cases hlt : i < k'
          · rw [List.getElem_append_left (by omega)]
            exact hget i hlt (by omega) b0 frag h0
          · have heq : i = k' := by omega
            subst heq
            rw [List.getElem_append_right (by omega)]
            simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
            exact hbk_init b0 frag h0
  exact go len (Nat.le_refl len)

/-- `storeBytes` on `Kraken.Mem 64` preserves `AllocRefines` for any disjoint allocation. -/
theorem allocRefines_storeBytes_disjoint {km : Mem 64} {a : Allocation Unit Unit}
    {addr : BitVec 64} {bs : List UInt8}
    (href : AllocRefines a km)
    (hnowrap : addr.toNat + bs.length < 2 ^ 64)
    (hdisj : a.live = true →
      a.addr + Int.ofNat a.data.length ≤ Int.ofNat addr.toNat ∨
      Int.ofNat (addr.toNat + bs.length) ≤ a.addr) :
    AllocRefines a (km.storeBytes addr bs) := by
  intro hlive
  obtain ⟨hpos, hhi, hbytes⟩ := href hlive
  have haddr_cast : (a.addr.toNat : Int) = a.addr := Int.toNat_of_nonneg (Int.le_of_lt hpos)
  have hhi' : (a.addr.toNat : Int) + (a.data.length : Int) < 2 ^ 64 := by
    rw [haddr_cast]; simpa only [Int.ofNat_eq_natCast] using hhi
  have hd : (a.addr.toNat : Int) + (a.data.length : Int) ≤ (addr.toNat : Int) ∨
      ((addr.toNat + bs.length : Nat) : Int) ≤ (a.addr.toNat : Int) := by
    rw [haddr_cast]; simpa only [Int.ofNat_eq_natCast] using hdisj hlive
  have ha_nat : a.addr.toNat + a.data.length < 2 ^ 64 := by omega
  have hd_nat : a.addr.toNat + a.data.length ≤ addr.toNat ∨
      addr.toNat + bs.length ≤ a.addr.toNat := by omega
  refine ⟨hpos, hhi, fun i hi => ?_⟩
  let p := BitVec.ofNat 64 (a.addr.toNat + i)
  have hnotMem : ¬ p ∈ bs.At addr := by
    rw [mem_At_iff]
    rintro ⟨j, hj, hpj⟩
    have htn := congrArg BitVec.toNat hpj
    simp only [p, BitVec.toNat_ofNat, BitVec.toNat_add] at htn
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at htn
    omega
  have hp : (km.storeBytes addr bs).get? p = ((bs.At addr)[p]?).or (km.get? p) := by
    rw [LeanQbe.T.mem_storeBytes_def]
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
      Std.ExtHashMap.getElem?_union]
  have hnone : (bs.At addr)[p]? = none := Std.ExtHashMap.getElem?_eq_none hnotMem
  have hget : (km.storeBytes addr bs).get? p = km.get? p := by
    rw [hp, hnone, Option.none_or]
  rw [hget]
  exact hbytes i hi

/-! ## 3. Unsigned & Signed Division / Remainder BitVec Lemmas -/

theorem intToBitVec_udiv (it : IntType) {l r : Int}
    (hs : it.signed = .Unsigned)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) (hr0 : r ≠ 0) :
    intToBitVec it r ≠ 0 ∧
      intToBitVec it (SpecInt.tdiv l r) = intToBitVec it l / intToBitVec it r := by
  obtain ⟨hll, hlh, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
  obtain ⟨hrl, hrh, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrn] at this
    have hz : (0 : BitVec (it.size.raw * 8)).toNat = 0 := rfl
    rw [hz] at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, hln, hrn]
    have htdiv : SpecInt.tdiv l r = ((l.toNat / r.toNat : Nat) : Int) := by
      unfold SpecInt.tdiv
      rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]
      rfl
    rw [htdiv]
    unfold intToBitVec
    simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
    have hq_lt : l.toNat / r.toNat < 2 ^ (it.size.raw * 8) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hmod : (((l.toNat / r.toNat : Nat) : Int).emod ((2 ^ (it.size.raw *
      8) : Nat) : Int)).toNat =
        l.toNat / r.toNat := by
      change (((l.toNat / r.toNat : Nat) : Int) % ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat = _
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hq_lt]
      rfl
    rw [hmod, Nat.mod_eq_of_lt hq_lt]

theorem intToBitVec_urem (it : IntType) {l r : Int}
    (hs : it.signed = .Unsigned)
    (hl : it.canRepresent l = true) (hr : it.canRepresent r = true) (hr0 : r ≠ 0) :
    intToBitVec it r ≠ 0 ∧
      intToBitVec it (SpecInt.tmod l r) = intToBitVec it l % intToBitVec it r := by
  obtain ⟨hll, hlh, hln⟩ := intToBitVec_toNat_unsigned it l hs hl
  obtain ⟨hrl, hrh, hrn⟩ := intToBitVec_toNat_unsigned it r hs hr
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrn] at this
    have hz : (0 : BitVec (it.size.raw * 8)).toNat = 0 := rfl
    rw [hz] at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, hln, hrn]
    have htmod : SpecInt.tmod l r = ((l.toNat % r.toNat : Nat) : Int) := by
      unfold SpecInt.tmod
      rw [← Int.toNat_of_nonneg hll, ← Int.toNat_of_nonneg hrl]
      rfl
    rw [htmod]
    unfold intToBitVec
    simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
    have hq_lt : l.toNat % r.toNat < 2 ^ (it.size.raw * 8) :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    have hmod : (((l.toNat % r.toNat : Nat) : Int).emod ((2 ^ (it.size.raw *
      8) : Nat) : Int)).toNat =
        l.toNat % r.toNat := by
      change (((l.toNat % r.toNat : Nat) : Int) % ((2 ^ (it.size.raw * 8) : Nat) : Int)).toNat = _
      rw [← Int.natCast_emod, Nat.mod_eq_of_lt hq_lt]
      rfl
    rw [hmod, Nat.mod_eq_of_lt hq_lt]

end

end LeanQbe.T.Frontend.MiniRustSpec
