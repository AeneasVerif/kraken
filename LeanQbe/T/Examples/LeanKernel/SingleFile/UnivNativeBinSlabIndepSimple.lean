/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Reusable `qbe3` Placement Bridge + Universal `NativeBinAlignedSlabIndep` for `LRAT` & `Order`
(`SingleFile/UnivNativeBinSlabIndepSimple`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`):
1. **Reusable 3-Buffer `qbe3` ↔ `ZSReloc` Bridge** (shared across ALL remaining binaries):
   - `zsScalar3Cfg`, `zsQbe3Placement`, `zsCustom3Placement`, `zsQbe3Sig`
   - `zsValidPlacement_qbe3`, `zsValidPlacement_custom3`, `zsMemRel_qbe3_custom3`,
     `zsMemRel_scalar3_to_sep`, `zs_sep_bytes_get?`
2. **Binary #5 (`lratVerifiedBin`):** `lrat_universal_alignedSlabIndep` proved directly from
   `lratUnit.modOk` + `lratCheckBytesExactSpec` (`LeanQbe/T/Examples/LratBytes/Spec/Prog.lean:787`)
   pinning `r = if runLratCheckBytes b0 b1 workCap then 1 else 0` for all non-wrapping placements!
3. **Binary #6 (`orderVerifiedBin`):** `order_universal_alignedSlabIndep` proved via 4-function
   `t_kernel_rfl` `zsFnsRelocChecked` + `ZSFnLockstepGood.to_validPair_mid` +
   `orderCleanUnit.modOk`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "UnivNativeBinSlabIndepSimple leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep

public section

/-! ## 1. Reusable 3-Buffer `qbe3` ↔ `ZSReloc` Placement & Memory Bridge -/

/-- Pure 3-scalar-region `ZSCfg` matching `qbe3` (`b0`, `b1`, 8B-aligned `work`). -/
@[expose] def zsScalar3Cfg : ZSCfg :=
  ⟨[⟨false, none⟩, ⟨false, none⟩, ⟨true, none⟩]⟩

/-- Canonical `qbe3` placement `(qbe3P0, qbe3P1 b0, qbe3P2 b0 b1)`. -/
@[expose] def zsQbe3Placement (b0 b1 : ByteArray) (workCap : Nat) : Placement where
  base
    | 0 => qbe3P0
    | 1 => qbe3P1 b0
    | 2 => qbe3P2 b0 b1
    | _ => 0#64
  size
    | 0 => b0.size
    | 1 => b1.size
    | 2 => workCap
    | _ => 0

/-- Arbitrary 3-buffer placement `(p0, p1, p2)` with sizes `(s0, s1, s2)`. -/
@[expose] def zsCustom3Placement (p0 p1 p2 : BitVec 64) (s0 s1 s2 : Nat) : Placement where
  base
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => 0#64
  size
    | 0 => s0
    | 1 => s1
    | 2 => s2
    | _ => 0

/-- Standard 6-arg `qbe3Sig → [i64]` relocation signature for pure 3-region binaries. -/
@[expose] def zsQbe3Sig : ZSSig :=
  ⟨[.hdr 0 0 0 0, .scal (.regCap 0 0),
    .hdr 1 0 0 0, .scal (.regCap 1 0),
    .hdr 2 0 0 0, .scal (.regCap 2 0)],
   [.scal .any]⟩

private theorem zs_arenaStride_dvd8 (n : Nat) : arenaStride n % 8 = 0 := by
  unfold arenaStride; omega

private theorem zs_arenaStride_ge (n : Nat) : n ≤ arenaStride n := by
  have := arenaStride_gt n; omega

private theorem zs_at_get?_eq {bs : List UInt8} {p : BitVec 64}
    (hnw : p.toNat + bs.length < 2 ^ 64) :
    ∀ (off : Nat) (hoff : off < bs.length),
      (bs.At p).get? (p + BitVec.ofNat 64 off) = some (bs[off]'hoff) := by
  intro off hoff
  have hld : loadVal (bs.At p) i8 (p + BitVec.ofNat 64 off) =
      some (BitVec.ofNat 8 (bs[off]'hoff).toNat) :=
    loadu8_At (R := emp) hoff (by omega) (by rw [Std.ExtHashMap.sep_emp])
  unfold loadVal at hld; dsimp only [Ty.bytes, Ty.size] at hld
  rw [mem_loadInt_def, mem_loadBytes_def] at hld
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil,
    BitVec.add_zero, List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def,
    Option.bind_eq_bind] at hld
  cases hg : (bs.At p).get? (p + BitVec.ofNat 64 off) with
  | none => rw [hg] at hld; cases hld
  | some b =>
    rw [hg] at hld
    simp only [Option.bind_some, Option.map_some, ofBits, Option.some.injEq] at hld
    have hb_eq : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
    rw [hb_eq] at hld
    have hnat := congrArg BitVec.toNat hld
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat] at hnat
    have h1 : (b.toNat : Int) % (2 ^ 8 : Nat) = b.toNat := by have := b.toNat_lt; omega
    have h2 : (bs[off]'hoff).toNat % 2 ^ 8 = (bs[off]'hoff).toNat :=
      Nat.mod_eq_of_lt (bs[off]'hoff).toNat_lt
    have heq : b.toNat = (bs[off]'hoff).toNat := by omega
    exact congrArg some (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))

theorem zs_sep3_get?_iff {p0 p1 p2 : BitVec 64} {b0 b1 b2 : List UInt8} {m : Mem 64}
    (h0 : p0.toNat + b0.length < 2 ^ 64)
    (h1 : p1.toNat + b1.length < 2 ^ 64)
    (h2 : p2.toNat + b2.length < 2 ^ 64)
    (hm : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2) m) :
    (∀ a, (m.get? a).isSome = true →
      (∃ i < b0.length, a = p0 + BitVec.ofNat 64 i) ∨
      (∃ i < b1.length, a = p1 + BitVec.ofNat 64 i) ∨
      (∃ i < b2.length, a = p2 + BitVec.ofNat 64 i)) ∧
    (∀ i (hi : i < b0.length), m.get? (p0 + BitVec.ofNat 64 i) = some (b0[i]'hi)) ∧
    (∀ i (hi : i < b1.length), m.get? (p1 + BitVec.ofNat 64 i) = some (b1[i]'hi)) ∧
    (∀ i (hi : i < b2.length), m.get? (p2 + BitVec.ofNat 64 i) = some (b2[i]'hi)) := by
  rcases sep_iff.mp hm with ⟨m01, m2, hu012, hd012, hm01, hm2⟩
  rcases sep_iff.mp hm01 with ⟨m0, m1, hu01, hd01, hm0, hm1⟩
  subst hu012; subst hu01
  dsimp only [bytes] at hm0 hm1 hm2
  subst hm0; subst hm1; subst hm2
  have hmem_union : ∀ (x y : Mem 64) (a : BitVec 64), a ∈ x.union y ↔ a ∈ x ∨ a ∈ y := by
    intro x y a
    simp only [ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases x[a]? <;> cases y[a]? <;> simp
  have hunion_get : ∀ (x y : Mem 64) (a : BitVec 64),
      x.inter y = ∅ →
      (x.union y).get? a = match x.get? a with | some v => some v | none => y.get? a := by
    intro x y a hxy
    simp only [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hx : x[a]? with
    | none => simp
    | some v =>
      have ha : a ∈ x := ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hx]; rfl)
      have hna : a ∉ y := fun hy => by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hxy
        exact hxy a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, hy⟩)
      have hy : y[a]? = none := ExtHashMap.getElem?_eq_none hna
      simp [hy]
  have hd02 : (b0.At p0).inter (b2.At p2) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd012 ⊢
    intro a ha; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact hd012 a (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hmem_union]
      exact ⟨Or.inl ha.1, ha.2⟩)
  have hd12 : (b1.At p1).inter (b2.At p2) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd012 ⊢
    intro a ha; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact hd012 a (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hmem_union]
      exact ⟨Or.inr ha.1, ha.2⟩)
  refine ⟨fun a ha => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hmem : a ∈ ((b0.At p0).union (b1.At p1)).union (b2.At p2) :=
      ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa [ExtHashMap.get?_eq_getElem?] using ha)
    rw [hmem_union, hmem_union] at hmem
    rcases hmem with (h | h) | h
    · exact Or.inl ((mem_At_iff b0 p0 a).mp h)
    · exact Or.inr (Or.inl ((mem_At_iff b1 p1 a).mp h))
    · exact Or.inr (Or.inr ((mem_At_iff b2 p2 a).mp h))
  · rw [hunion_get _ _ _ hd012, hunion_get _ _ _ hd01, zs_at_get?_eq h0 i hi]
  · have hna : (b0.At p0).get? (p1 + BitVec.ofNat 64 i) = none := by
      rw [ExtHashMap.get?_eq_getElem?]
      apply ExtHashMap.getElem?_eq_none; intro hm0'
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd01
      exact hd01 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨hm0', (mem_At_iff b1 p1 _).mpr ⟨i, hi, rfl⟩⟩)
    rw [hunion_get _ _ _ hd012, hunion_get _ _ _ hd01, hna, zs_at_get?_eq h1 i hi]
  · have hna0 : (b0.At p0).get? (p2 + BitVec.ofNat 64 i) = none := by
      rw [ExtHashMap.get?_eq_getElem?]
      apply ExtHashMap.getElem?_eq_none; intro hm0'
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd02
      exact hd02 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨hm0', (mem_At_iff b2 p2 _).mpr ⟨i, hi, rfl⟩⟩)
    have hna1 : (b1.At p1).get? (p2 + BitVec.ofNat 64 i) = none := by
      rw [ExtHashMap.get?_eq_getElem?]
      apply ExtHashMap.getElem?_eq_none; intro hm1'
      rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd12
      exact hd12 _ (by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
        exact ⟨hm1', (mem_At_iff b2 p2 _).mpr ⟨i, hi, rfl⟩⟩)
    rw [hunion_get _ _ _ hd012, hunion_get _ _ _ hd01, hna0, hna1, zs_at_get?_eq h2 i hi]

theorem zsValidPlacement_qbe3 {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    ZSValidPlacement zsScalar3Cfg (zsQbe3Placement b0 b1 workCap) := by
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hnw := qbe3Bufs_noWrap hfit'
  have hp0 : qbe3P0.toNat = qbe3BaseAddr := qbe3P0_toNat
  have hp1 : (qbe3P1 b0).toNat = qbe3BaseAddr + arenaStride b0.size := qbe3P1_toNat hfit'
  have hp2 : (qbe3P2 b0 b1).toNat =
      qbe3BaseAddr + arenaStride b0.size + arenaStride b1.size := qbe3P2_toNat hfit'
  have hs0 := zs_arenaStride_ge b0.size
  have hs1 := zs_arenaStride_ge b1.size
  have hnw0 : qbe3P0.toNat + b0.size < 2 ^ 64 := by
    have := hnw (qbe3P0, b0.data.toList) (by simp [qbe3Bufs])
    change qbe3P0.toNat + b0.data.toList.length < 2 ^ 64 at this
    rw [Array.length_toList] at this; exact this
  have hnw1 : (qbe3P1 b0).toNat + b1.size < 2 ^ 64 := by
    have := hnw (qbe3P1 b0, b1.data.toList) (by simp [qbe3Bufs])
    change (qbe3P1 b0).toNat + b1.data.toList.length < 2 ^ 64 at this
    rw [Array.length_toList] at this; exact this
  have hnw2 : (qbe3P2 b0 b1).toNat + workCap < 2 ^ 64 := by
    have := hnw (qbe3P2 b0 b1, (zeroByteArray workCap).data.toList) (by simp [qbe3Bufs])
    simpa only [zeroByteArray_data_toList, List.length_replicate] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 =>
      intro h0
      change qbe3P0 = 0#64 at h0
      have := congrArg BitVec.toNat h0; rw [hp0] at this; unfold qbe3BaseAddr at this; simp at this
    | 1 =>
      intro h0
      change qbe3P1 b0 = 0#64 at h0
      have := congrArg BitVec.toNat h0; rw [hp1] at this; unfold qbe3BaseAddr at this; simp at this
    | 2 =>
      intro h0
      change qbe3P2 b0 b1 = 0#64 at h0
      have := congrArg BitVec.toNat h0; rw [hp2] at this; unfold qbe3BaseAddr at this; simp at this
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr hal
    match r with
    | 0 | 1 => cases hal
    | 2 =>
      change (qbe3P2 b0 b1).toNat % 8 = 0; rw [hp2]
      have hd0 := zs_arenaStride_dvd8 b0.size
      have hd1 := zs_arenaStride_dvd8 b1.size
      unfold qbe3BaseAddr; omega
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr
    match r with
    | 0 => exact hnw0
    | 1 => exact hnw1
    | 2 => exact hnw2
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · unfold zsTotalSize
    simp [zsScalar3Cfg, ZSCfg.numRegions, zsQbe3Placement, List.range, List.range.loop]; omega
  · intro r₁ hr₁ r₂ hr₂ hne p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    have hnat : ∀ (b : BitVec 64) (sz o : Nat), b.toNat + sz < 2 ^ 64 → o < sz →
        (b + BitVec.ofNat 64 o).toNat = b.toNat + o := fun b sz o hlt ho => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have heq := congrArg BitVec.toNat (h1.symm.trans h2)
    match r₁, r₂ with
    | 0, 0 | 1, 1 | 2, 2 => exact hne rfl
    | 0, 1 =>
      change o₁ < b0.size at ho₁
      change o₂ < b1.size at ho₂
      change (qbe3P0 + BitVec.ofNat 64 o₁).toNat = (qbe3P1 b0 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hnat _ _ _ hnw0 ho₁, hnat _ _ _ hnw1 ho₂, hp0, hp1] at heq; omega
    | 0, 2 =>
      change o₁ < b0.size at ho₁
      change o₂ < workCap at ho₂
      change (qbe3P0 + BitVec.ofNat 64 o₁).toNat = (qbe3P2 b0 b1 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hnat _ _ _ hnw0 ho₁, hnat _ _ _ hnw2 ho₂, hp0, hp2] at heq; omega
    | 1, 0 =>
      change o₁ < b1.size at ho₁
      change o₂ < b0.size at ho₂
      change (qbe3P1 b0 + BitVec.ofNat 64 o₁).toNat = (qbe3P0 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hnat _ _ _ hnw1 ho₁, hnat _ _ _ hnw0 ho₂, hp1, hp0] at heq; omega
    | 1, 2 =>
      change o₁ < b1.size at ho₁
      change o₂ < workCap at ho₂
      change (qbe3P1 b0 + BitVec.ofNat 64 o₁).toNat =
        (qbe3P2 b0 b1 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hnat _ _ _ hnw1 ho₁, hnat _ _ _ hnw2 ho₂, hp1, hp2] at heq; omega
    | 2, 0 =>
      change o₁ < workCap at ho₁
      change o₂ < b0.size at ho₂
      change (qbe3P2 b0 b1 + BitVec.ofNat 64 o₁).toNat = (qbe3P0 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hnat _ _ _ hnw2 ho₁, hnat _ _ _ hnw0 ho₂, hp2, hp0] at heq; omega
    | 2, 1 =>
      change o₁ < workCap at ho₁
      change o₂ < b1.size at ho₂
      change (qbe3P2 b0 b1 + BitVec.ofNat 64 o₁).toNat =
        (qbe3P1 b0 + BitVec.ofNat 64 o₂).toNat at heq
      rw [hnat _ _ _ hnw2 ho₁, hnat _ _ _ hnw1 ho₂, hp2, hp1] at heq; omega
    | n + 3, _ => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr₁; omega
    | _, n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr₂; omega

theorem zsValidPlacement_custom3 {b0 b1 : ByteArray} {workCap : Nat}
    {p0 p1 p2 : BitVec 64} {m : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hp0 : p0 ≠ 0#64) (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hal2 : p2.toNat % 8 = 0)
    (hnw : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                        (p2, (zeroByteArray workCap).data.toList)])
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
           bytes p2 (zeroByteArray workCap).data.toList) m) :
    ZSValidPlacement zsScalar3Cfg (zsCustom3Placement p0 p1 p2 b0.size b1.size workCap) := by
  have hnw0 : p0.toNat + b0.size < 2 ^ 64 := by
    have := hnw (p0, b0.data.toList) (by simp)
    change p0.toNat + b0.data.toList.length < 2 ^ 64 at this
    rw [Array.length_toList] at this; exact this
  have hnw1 : p1.toNat + b1.size < 2 ^ 64 := by
    have := hnw (p1, b1.data.toList) (by simp)
    change p1.toNat + b1.data.toList.length < 2 ^ 64 at this
    rw [Array.length_toList] at this; exact this
  have hnw2 : p2.toNat + workCap < 2 ^ 64 := by
    have := hnw (p2, (zeroByteArray workCap).data.toList) (by simp)
    simpa only [zeroByteArray_data_toList, List.length_replicate] using this
  have hmem_union : ∀ (x y : Mem 64) (a : BitVec 64), a ∈ x.union y ↔ a ∈ x ∨ a ∈ y := by
    intro x y a
    simp only [ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases x[a]? <;> cases y[a]? <;> simp
  have hdisj_pair : ∀ {q₁ q₂ : BitVec 64} {l₁ l₂ : List UInt8},
      (l₁.At q₁).inter (l₂.At q₂) = ∅ →
      ∀ p, (∃ o < l₁.length, p = q₁ + BitVec.ofNat 64 o) →
        (∃ o < l₂.length, p = q₂ + BitVec.ofNat 64 o) → False := by
    intro q₁ q₂ l₁ l₂ hd p ⟨o₁, ho₁, h1⟩ ⟨o₂, ho₂, h2⟩
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd
    exact hd p (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff]
      exact ⟨⟨o₁, ho₁, h1⟩, ⟨o₂, ho₂, h2⟩⟩)
  rcases sep_iff.mp hm with ⟨m01, m2, hu012, hd012, hm01, hm2⟩
  rcases sep_iff.mp hm01 with ⟨m0, m1, hu01, hd01, hm0, hm1⟩
  subst hu012; subst hu01
  dsimp only [bytes] at hm0 hm1 hm2
  subst hm0; subst hm1; subst hm2
  have hd02 : (b0.data.toList.At p0).inter ((zeroByteArray workCap).data.toList.At p2) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd012 ⊢
    intro a ha; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact hd012 a (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hmem_union]
      exact ⟨Or.inl ha.1, ha.2⟩)
  have hd12 : (b1.data.toList.At p1).inter ((zeroByteArray workCap).data.toList.At p2) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd012 ⊢
    intro a ha; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at ha
    exact hd012 a (by
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hmem_union]
      exact ⟨Or.inr ha.1, ha.2⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    match r with
    | 0 => exact hp0
    | 1 => exact hp1
    | 2 => exact hp2
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr hal
    match r with
    | 0 | 1 => cases hal
    | 2 => exact hal2
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr
    match r with
    | 0 => exact hnw0
    | 1 => exact hnw1
    | 2 => exact hnw2
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · unfold zsTotalSize
    simp [zsScalar3Cfg, ZSCfg.numRegions, zsCustom3Placement, List.range, List.range.loop]; omega
  · intro r₁ hr₁ r₂ hr₂ hne p h1 h2
    unfold inRegion at h1 h2
    have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
    have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
    have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
      simp [zeroByteArray_data_toList]
    match r₁, r₂ with
    | 0, 0 | 1, 1 | 2, 2 => exact hne rfl
    | 0, 1 => exact hdisj_pair hd01 p (by rwa [hlen0]) (by rwa [hlen1])
    | 0, 2 => exact hdisj_pair hd02 p (by rwa [hlen0]) (by rwa [hlen2])
    | 1, 0 => exact hdisj_pair hd01 p (by rwa [hlen0]) (by rwa [hlen1])
    | 1, 2 => exact hdisj_pair hd12 p (by rwa [hlen1]) (by rwa [hlen2])
    | 2, 0 => exact hdisj_pair hd02 p (by rwa [hlen0]) (by rwa [hlen2])
    | 2, 1 => exact hdisj_pair hd12 p (by rwa [hlen1]) (by rwa [hlen2])
    | n + 3, _ => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr₁; omega
    | _, n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr₂; omega

theorem zs_qbe3InitMem_sep {b0 b1 : ByteArray} {workCap : Nat}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    (bytes qbe3P0 b0.data.toList ⋆ bytes (qbe3P1 b0) b1.data.toList ⋆
     bytes (qbe3P2 b0 b1) (zeroByteArray workCap).data.toList)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) := by
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hA := qbe3InitMem_arenaMem hfit'
  dsimp only [arenaMem, qbe3Bufs] at hA
  rw [Std.ExtHashMap.sep_emp, ← sep_assoc] at hA
  exact hA

theorem zsMemRel_qbe3_custom3 {b0 b1 : ByteArray} {workCap : Nat}
    {p0 p1 p2 : BitVec 64} {m : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hnw : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
                        (p2, (zeroByteArray workCap).data.toList)])
    (hm : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
           bytes p2 (zeroByteArray workCap).data.toList) m) :
    ZSMemRel zsScalar3Cfg (zsQbe3Placement b0 b1 workCap)
      (zsCustom3Placement p0 p1 p2 b0.size b1.size workCap)
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) m := by
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hnw1 := qbe3Bufs_noWrap hfit'
  have hm1 := zs_qbe3InitMem_sep hfit
  have hnw1_0 : qbe3P0.toNat + b0.data.toList.length < 2 ^ 64 :=
    hnw1 (qbe3P0, b0.data.toList) (by simp [qbe3Bufs])
  have hnw1_1 : (qbe3P1 b0).toNat + b1.data.toList.length < 2 ^ 64 :=
    hnw1 (qbe3P1 b0, b1.data.toList) (by simp [qbe3Bufs])
  have hnw1_2 : (qbe3P2 b0 b1).toNat + (zeroByteArray workCap).data.toList.length < 2 ^ 64 :=
    hnw1 (qbe3P2 b0 b1, (zeroByteArray workCap).data.toList) (by simp [qbe3Bufs])
  have hnw2_0 : p0.toNat + b0.data.toList.length < 2 ^ 64 :=
    hnw (p0, b0.data.toList) (by simp)
  have hnw2_1 : p1.toNat + b1.data.toList.length < 2 ^ 64 :=
    hnw (p1, b1.data.toList) (by simp)
  have hnw2_2 : p2.toNat + (zeroByteArray workCap).data.toList.length < 2 ^ 64 :=
    hnw (p2, (zeroByteArray workCap).data.toList) (by simp)
  obtain ⟨hd1, hg10, hg11, hg12⟩ := zs_sep3_get?_iff hnw1_0 hnw1_1 hnw1_2 hm1
  obtain ⟨hd2, hg20, hg21, hg22⟩ := zs_sep3_get?_iff hnw2_0 hnw2_1 hnw2_2 hm
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
    simp [zeroByteArray_data_toList]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hd1 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, by decide, i, by change i < b0.size; omega, rfl⟩
    · exact ⟨1, by decide, i, by change i < b1.size; omega, rfl⟩
    · exact ⟨2, by decide, i, by change i < workCap; omega, rfl⟩
  · intro p hp
    rcases hd2 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, by decide, i, by change i < b0.size; omega, rfl⟩
    · exact ⟨1, by decide, i, by change i < b1.size; omega, rfl⟩
    · exact ⟨2, by decide, i, by change i < workCap; omega, rfl⟩
  · intro r hr off hoff
    match r with
    | 0 =>
      change off < b0.size at hoff
      change ((qbe3InitMem _ _ _).get? (qbe3P0 + _)).isSome ↔ (m.get? (p0 + _)).isSome
      rw [hg10 off (by omega), hg20 off (by omega)]
    | 1 =>
      change off < b1.size at hoff
      change ((qbe3InitMem _ _ _).get? (qbe3P1 b0 + _)).isSome ↔ (m.get? (p1 + _)).isSome
      rw [hg11 off (by omega), hg21 off (by omega)]
    | 2 =>
      change off < workCap at hoff
      change ((qbe3InitMem _ _ _).get? (qbe3P2 b0 b1 + _)).isSome ↔ (m.get? (p2 + _)).isSome
      rw [hg12 off (by omega), hg22 off (by omega)]
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr off hoff _
    match r with
    | 0 =>
      change off < b0.size at hoff
      change (qbe3InitMem _ _ _).get? (qbe3P0 + _) = m.get? (p0 + _)
      rw [hg10 off (by omega), hg20 off (by omega)]
    | 1 =>
      change off < b1.size at hoff
      change (qbe3InitMem _ _ _).get? (qbe3P1 b0 + _) = m.get? (p1 + _)
      rw [hg11 off (by omega), hg21 off (by omega)]
    | 2 =>
      change off < workCap at hoff
      change (qbe3InitMem _ _ _).get? (qbe3P2 b0 b1 + _) = m.get? (p2 + _)
      rw [hg12 off (by omega), hg22 off (by omega)]
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
  · intro r hr sd hsd
    match r with
    | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
    | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega

/-- Reconstruct separating conjunction `bytes ⋆ bytes ⋆ bytes` and `ArenaNoWrap` for ANY valid
placement `ρ` related via `ZSMemRel zsScalar3Cfg` to `qbe3InitMem`. -/
theorem zsMemRel_scalar3_to_sep {b0 b1 : ByteArray} {workCap : Nat}
    {ρ : Placement} {m : Mem 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hV : ZSValidPlacement zsScalar3Cfg ρ)
    (hsz : ∀ r < zsScalar3Cfg.numRegions, (zsQbe3Placement b0 b1 workCap).size r = ρ.size r)
    (hm : ZSMemRel zsScalar3Cfg (zsQbe3Placement b0 b1 workCap) ρ
      (qbe3InitMem b0 b1 (zeroByteArray workCap)) m) :
    ArenaNoWrap [(ρ.base 0, b0.data.toList), (ρ.base 1, b1.data.toList),
                 (ρ.base 2, (zeroByteArray workCap).data.toList)] ∧
    (bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList ⋆
     bytes (ρ.base 2) (zeroByteArray workCap).data.toList) m := by
  have hfit' : b0.size + b1.size + (zeroByteArray workCap).size ≤ qbe3MaxBytes := by
    rwa [zeroByteArray_size]
  have hsz0 : ρ.size 0 = b0.size := (hsz 0 (by decide)).symm
  have hsz1 : ρ.size 1 = b1.size := (hsz 1 (by decide)).symm
  have hsz2 : ρ.size 2 = workCap := (hsz 2 (by decide)).symm
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
    simp [zeroByteArray_data_toList]
  have hf0 : (ρ.base 0).toNat + b0.data.toList.length < 2 ^ 64 := by
    have := hV.fits 0 (by decide); omega
  have hf1 : (ρ.base 1).toNat + b1.data.toList.length < 2 ^ 64 := by
    have := hV.fits 1 (by decide); omega
  have hf2 : (ρ.base 2).toNat + (zeroByteArray workCap).data.toList.length < 2 ^ 64 := by
    have := hV.fits 2 (by decide); omega
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · have hnw1 := qbe3Bufs_noWrap hfit'
    have hnw1_0 : qbe3P0.toNat + b0.data.toList.length < 2 ^ 64 :=
      hnw1 (qbe3P0, b0.data.toList) (by simp [qbe3Bufs])
    have hnw1_1 : (qbe3P1 b0).toNat + b1.data.toList.length < 2 ^ 64 :=
      hnw1 (qbe3P1 b0, b1.data.toList) (by simp [qbe3Bufs])
    have hnw1_2 : (qbe3P2 b0 b1).toNat + (zeroByteArray workCap).data.toList.length < 2 ^ 64 :=
      hnw1 (qbe3P2 b0 b1, (zeroByteArray workCap).data.toList) (by simp [qbe3Bufs])
    obtain ⟨_, hg10, hg11, hg12⟩ := zs_sep3_get?_iff hnw1_0 hnw1_1 hnw1_2
      (zs_qbe3InitMem_sep hfit)
    have hmem_union : ∀ (x y : Mem 64) (a : BitVec 64), a ∈ x.union y ↔ a ∈ x ∨ a ∈ y := by
      intro x y a
      simp only [ExtHashMap.mem_iff_isSome_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      cases x[a]? <;> cases y[a]? <;> simp
    have hdisj_at : ∀ (r₁ r₂ : Nat) (hr₁ : r₁ < 3) (hr₂ : r₂ < 3) (hne : r₁ ≠ r₂)
        (l₁ l₂ : List UInt8), l₁.length = ρ.size r₁ → l₂.length = ρ.size r₂ →
        (l₁.At (ρ.base r₁)).inter (l₂.At (ρ.base r₂)) = ∅ := by
      intro r₁ r₂ hr₁ hr₂ hne l₁ l₂ hl1 hl2
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro a ha
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at ha
      rcases ha with ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
      exact hV.disjoint r₁ hr₁ r₂ hr₂ hne a ⟨i, by omega, h1⟩ ⟨j, by omega, h2⟩
    have hd01 : (b0.data.toList.At (ρ.base 0)).inter (b1.data.toList.At (ρ.base 1)) = ∅ :=
      hdisj_at 0 1 (by decide) (by decide) (by decide) _ _ (by omega) (by omega)
    have hd012 : ((b0.data.toList.At (ρ.base 0)).union (b1.data.toList.At (ρ.base 1))).inter
        ((zeroByteArray workCap).data.toList.At (ρ.base 2)) = ∅ := by
      rw [ExtHashMap.eq_empty_iff_forall_not_mem]
      intro a ha
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hmem_union] at ha
      rcases ha with ⟨h0 | h1, h2⟩
      · have hd := hdisj_at 0 2 (by decide) (by decide) (by decide)
          b0.data.toList (zeroByteArray workCap).data.toList (by omega) (by omega)
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd
        exact hd a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h0, h2⟩)
      · have hd := hdisj_at 1 2 (by decide) (by decide) (by decide)
          b1.data.toList (zeroByteArray workCap).data.toList (by omega) (by omega)
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd
        exact hd a (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h1, h2⟩)
    let m' := ((b0.data.toList.At (ρ.base 0)).union (b1.data.toList.At (ρ.base 1))).union
      ((zeroByteArray workCap).data.toList.At (ρ.base 2))
    have hm'_sep : (bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList ⋆
        bytes (ρ.base 2) (zeroByteArray workCap).data.toList) m' :=
      sep_iff.mpr ⟨_, (zeroByteArray workCap).data.toList.At (ρ.base 2), rfl, hd012,
        sep_iff.mpr ⟨b0.data.toList.At (ρ.base 0), b1.data.toList.At (ρ.base 1),
          rfl, hd01, rfl, rfl⟩, rfl⟩
    obtain ⟨hd', hg'0, hg'1, hg'2⟩ := zs_sep3_get?_iff hf0 hf1 hf2 hm'_sep
    have hmeq : m = m' := by
      apply ExtHashMap.ext_getElem?; intro a
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
      cases hg : m.get? a with
      | some b =>
        obtain ⟨r, hr, off, hoff, rfl⟩ := hm.dom₂ a (by rw [hg]; rfl)
        match r with
        | 0 =>
          have hsc := hm.scalarBytes 0 (by decide) off (by change off < b0.size; omega) rfl
          change (qbe3InitMem _ _ _).get? (qbe3P0 + _) = m.get? _ at hsc
          rw [hg10 off (by omega), hg] at hsc; rw [← hsc, hg'0 off (by omega)]
        | 1 =>
          have hsc := hm.scalarBytes 1 (by decide) off (by change off < b1.size; omega) rfl
          change (qbe3InitMem _ _ _).get? (qbe3P1 b0 + _) = m.get? _ at hsc
          rw [hg11 off (by omega), hg] at hsc; rw [← hsc, hg'1 off (by omega)]
        | 2 =>
          have hsc := hm.scalarBytes 2 (by decide) off (by change off < workCap; omega) rfl
          change (qbe3InitMem _ _ _).get? (qbe3P2 b0 b1 + _) = m.get? _ at hsc
          rw [hg12 off (by omega), hg] at hsc; rw [← hsc, hg'2 off (by omega)]
        | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega
      | none =>
        cases hg' : m'.get? a with
        | none => rfl
        | some b' =>
          exfalso
          rcases hd' a (by rw [hg']; rfl) with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
          · have hsc := hm.scalarBytes 0 (by decide) i (by change i < b0.size; omega) rfl
            change (qbe3InitMem _ _ _).get? (qbe3P0 + _) = m.get? _ at hsc
            rw [hg10 i hi, hg] at hsc; cases hsc
          · have hsc := hm.scalarBytes 1 (by decide) i (by change i < b1.size; omega) rfl
            change (qbe3InitMem _ _ _).get? (qbe3P1 b0 + _) = m.get? _ at hsc
            rw [hg11 i hi, hg] at hsc; cases hsc
          · have hsc := hm.scalarBytes 2 (by decide) i (by change i < workCap; omega) rfl
            change (qbe3InitMem _ _ _).get? (qbe3P2 b0 b1 + _) = m.get? _ at hsc
            rw [hg12 i hi, hg] at hsc; cases hsc
    rw [hmeq]; exact hm'_sep

theorem zsTupValRel_qbe3Args {b0 b1 : ByteArray} {workCap : Nat}
    {p0 p1 p2 : BitVec 64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes) :
    ZSTupValRel zsScalar3Cfg (zsQbe3Placement b0 b1 workCap)
      (zsCustom3Placement p0 p1 p2 b0.size b1.size workCap) zsQbe3Sig.argKinds qbe3Sig
      (qbe3Args b0 b1 (zeroByteArray workCap))
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) := by
  have hlt0 : b0.size < 2 ^ 64 := by unfold qbe3MaxBytes at hfit; omega
  have hlt1 : b1.size < 2 ^ 64 := by unfold qbe3MaxBytes at hfit; omega
  have hlt2 : workCap < 2 ^ 64 := by unfold qbe3MaxBytes at hfit; omega
  have hz : BitVec.ofNat 64 0 = 0#64 := rfl
  refine ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl 0, Nat.zero_le _,
      by rw [hz, BitVec.add_zero]; rfl, by rw [hz, BitVec.add_zero]; rfl⟩,
    ⟨rfl, by decide, Nat.zero_le _,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt0]; exact Nat.le_refl _⟩,
    ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl 0, Nat.zero_le _,
      by rw [hz, BitVec.add_zero]; rfl, by rw [hz, BitVec.add_zero]; rfl⟩,
    ⟨rfl, by decide, Nat.zero_le _,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]; exact Nat.le_refl _⟩,
    ⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, Nat.dvd_refl 0, Nat.zero_le _,
      by rw [hz, BitVec.add_zero]; rfl, by rw [hz, BitVec.add_zero]; rfl⟩,
    ⟨by simp [zeroByteArray_size], by decide, Nat.zero_le _,
      by rw [zeroByteArray_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; exact Nat.le_refl _⟩,
    trivial⟩

/-! ## 2. Binary #5: Universal `NativeBinAlignedSlabIndep` for `lratVerifiedBin` -/

/-- **Binary #5 (`lratVerifiedBin`):** `lratCheckBytesExactSpec` ALREADY pins the exact return code
`if runLratCheckBytes b0 b1 workCap then 1 else 0` across all non-wrapping `(p0, p1, p2)`! -/
theorem lrat_universal_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton lratVerifiedBin.unit.mod lratVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep lratVerifiedBin b0 b1 workCap rc := by
  obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn lratCheckBytesFn_mem_unit hwp
  let rcBv : BitVec 64 := if runLratCheckBytes b0.data.toList b1.data.toList workCap then 1 else 0
  refine ⟨UInt64.ofBitVec rcBv,
      nativeBinAlignedSlabIndep_of_wp_const hfit lratBytesExactEnv_moduleOk
    lratCheckBytesFn_mem_unit ?_⟩
  intro p0 p1 p2 m _ _ _ _ hnw hm
  have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
  have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
  have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
    simp [zeroByteArray_data_toList]
  have hnw0 : p0.toNat + b0.data.toList.length < 2 ^ 64 := hnw (p0, b0.data.toList) (by simp)
  have hnw1 : p1.toNat + b1.data.toList.length < 2 ^ 64 := hnw (p1, b1.data.toList) (by simp)
  have hnw2 : p2.toNat + workCap < 2 ^ 64 := by
    have := hnw (p2, (zeroByteArray workCap).data.toList) (by simp)
    simpa only [hlen2] using this
  have hm' : ((Eq (b0.data.toList.At p0) ⋆ Eq (b1.data.toList.At p1) ⋆
      region p2 workCap) ⋆ emp) m := by
    rw [Std.ExtHashMap.sep_emp]
    exact sep_mono_r (fun _ h => ⟨(zeroByteArray workCap).data.toList, hlen2, h.symm⟩) hm
  have hspec : lratBytesExactEnv "lrat_check_bytes" qbe3Sig [i64]
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) m
      (fun rets _ => rets.1 = (UInt64.ofBitVec rcBv).toBitVec) (fun _ _ _ _ => False) := by
    refine ⟨p0, p1, p2, b0.data.toList, b1.data.toList, workCap, emp, ?_, hnw0, hnw1, hnw2, hm',
      fun r _ hr _ => ?_⟩
    · simp [hlen0, hlen1]
    · simpa [rcBv, UInt64.toBitVec_ofBitVec] using hr
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp lratCheckBytesFn_mem_unit
  exact (lratBytesExactEnv_moduleOk.fnsOk pre _ post hsplit).2.2 _ m _ _ hspec

/-! ## 3. Binary #6: Universal `NativeBinAlignedSlabIndep` for `orderVerifiedBin` -/

private def ordZSSigTbl : ZSSigTable :=
  [ ("order_zero", ⟨[.ptr 2 .unbnd, .scal .any], []⟩)
  , ("order_relax_pass", ⟨[.ptr 0 .unbnd, .scal .any, .scal .any, .ptr 2 .unbnd], [.scal .any]⟩)
  , ("order_check_words", ⟨[.ptr 0 .unbnd, .scal .any, .ptr 2 .unbnd, .scal .any], [.scal .any]⟩)
  , ("order_check_unsat_bytes", zsQbe3Sig) ]

private theorem ordC0_zsRelocChecked :
    zsFnsRelocChecked zsScalar3Cfg ordZSSigTbl (fun _ => .empty) orderCleanUnit.mod.fns = true := by
  t_kernel_rfl

private theorem ordC0_calleeSpec :
    ZSCalleeSpec zsScalar3Cfg (zsSigTableLookup ordZSSigTbl) orderCleanUnit.mod false :=
  ZSCalleeSpec.of_fnSubsets (subsets := [orderCleanUnit.mod.fns])
    (fun fn hmem _ => ⟨orderCleanUnit.mod.fns, List.mem_cons_self, hmem⟩)
    (fun s hs => by
      simp only [List.mem_singleton] at hs; subst hs
      exact ⟨fun _ => .empty, ordC0_zsRelocChecked⟩)

private theorem ordC0_lockstepGood :
    ZSFnLockstepGood zsScalar3Cfg orderCleanUnit.mod
      ⟨"order_check_unsat_bytes", qbe3Sig, [i64], order_check_unsat_bytes_body⟩ zsQbe3Sig := by
  have hall := List.all_eq_true.mp ordC0_zsRelocChecked _ orderCheckUnsatBytesFn_mem_unit
  dsimp only [zsFnRelocCheckTbl] at hall
  have hchk := List.all_eq_true.mp hall zsQbe3Sig (by decide)
  exact zsFnRelocCheck_lockstep ordC0_calleeSpec hchk

/-- **Binary #6 (`orderVerifiedBin`):** Universal `NativeBinAlignedSlabIndep` via 4-function
zero-slack `zsFnsRelocChecked` + `V_mid` chaining + `orderCleanUnit.modOk`. -/
theorem order_universal_alignedSlabIndep (b0 b1 : ByteArray) (workCap : Nat)
    (hwp : Qbe3WpSingleton orderVerifiedBin.unit.mod orderVerifiedBin.fn b0 b1
      (zeroByteArray workCap)) :
    ∃ rc : UInt64, NativeBinAlignedSlabIndep orderVerifiedBin b0 b1 workCap rc := by
  obtain ⟨hfit, _, _, _, _⟩ := qbe3WpSingleton_exists_interpFn orderCheckUnsatBytesFn_mem_unit hwp
  refine nativeBinAlignedSlabIndep_of_interp_reloc orderCheckUnsatBytesFn_mem_unit hwp ?_
  intro p0 p1 p2 m hp0 hp1 hp2 hal2 hnw hm fuel₁ rc m₁' hrun₁
  have hV1 := zsValidPlacement_qbe3 hfit
  have hV2 := zsValidPlacement_custom3 hfit hp0 hp1 hp2 hal2 hnw hm
  have hvp : ZSValidPair zsScalar3Cfg (zsQbe3Placement b0 b1 workCap)
      (zsCustom3Placement p0 p1 p2 b0.size b1.size workCap) :=
    ⟨hV1, hV2, fun r hr => by
      match r with | 0 | 1 | 2 => rfl | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega⟩
  have hargs := zsTupValRel_qbe3Args (p0 := p0) (p1 := p1) (p2 := p2) hfit
  have hmrel := zsMemRel_qbe3_custom3 hfit hnw hm
  obtain ⟨r₂, m₂', hrun₂, hret_rel, _⟩ :=
    ordC0_lockstepGood.to_validPair_mid (by decide) rfl rfl
      (fun r hr sd hsd => by
        match r with
        | 0 | 1 | 2 => simp [zsScalar3Cfg, ZSCfg.struct?, ZSCfg.regionSpec, listGet?] at hsd
        | n + 3 => simp [zsScalar3Cfg, ZSCfg.numRegions] at hr; omega)
      (by intro k hk; simp only [zsQbe3Sig, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
      (by intro k hk; simp only [zsQbe3Sig, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
      (by intro k hk; simp only [zsQbe3Sig, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (by intro k hk; simp only [zsQbe3Sig, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl; rfl)
      hvp hargs hmrel hrun₁
      (fun ρ args m_ρ hVρ hszρ hargsρ hmρ => by
        obtain ⟨hnwρ, hsepρ⟩ := zsMemRel_scalar3_to_sep hfit hVρ hszρ hmρ
        rcases args with ⟨q0, l0, q1, l1, q2, l2, ⟨⟩⟩
        rcases hargsρ with ⟨h0, hl0, h1, hl1, h2, hl2, _⟩
        have hq0 : q0 = ρ.base 0 := by
          rcases h0 with ⟨_, off, _, hle0, _, _, _, rfl⟩
          have : off = 0 := by omega
          subst this; simp [BitVec.add_zero]
        have hq1 : q1 = ρ.base 1 := by
          rcases h1 with ⟨_, off, _, hle0, _, _, _, rfl⟩
          have : off = 0 := by omega
          subst this; simp [BitVec.add_zero]
        have hq2 : q2 = ρ.base 2 := by
          rcases h2 with ⟨_, off, _, hle0, _, _, _, rfl⟩
          have : off = 0 := by omega
          subst this; simp [BitVec.add_zero]
        have hl0' : l0 = BitVec.ofNat 64 b0.size := hl0.1.symm
        have hl1' : l1 = BitVec.ofNat 64 b1.size := hl1.1.symm
        have hl2' : l2 = BitVec.ofNat 64 workCap := by
          simpa [zeroByteArray_size] using hl2.1.symm
        subst hq0; subst hq1; subst hq2; subst hl0'; subst hl1'; subst hl2'
        have hspec : orderCleanUnit.env "order_check_unsat_bytes" qbe3Sig [i64]
            (ρ.base 0, BitVec.ofNat 64 b0.size, ρ.base 1, BitVec.ofNat 64 b1.size,
             ρ.base 2, BitVec.ofNat 64 workCap, ()) m_ρ
            (fun _ _ => True) (fun _ _ _ _ => False) := by
          have hlen0 : b0.data.toList.length = b0.size := Array.length_toList
          have hlen1 : b1.data.toList.length = b1.size := Array.length_toList
          have hlen2 : (zeroByteArray workCap).data.toList.length = workCap := by
            simp [zeroByteArray_data_toList]
          have hfit_q : b0.size + b1.size + workCap ≤ 0x1000000000 := hfit
          have hm_emp : (bytes (ρ.base 0) b0.data.toList ⋆ bytes (ρ.base 1) b1.data.toList ⋆
              bytes (ρ.base 2) (zeroByteArray workCap).data.toList ⋆ emp) m_ρ := by
            rwa [Std.ExtHashMap.sep_emp]
          exact ⟨b0.data.toList, b1.data.toList, (zeroByteArray workCap).data.toList, emp, hm_emp,
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen0],
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen1],
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen2],
            by omega, by omega, by omega, fun _ _ _ _ _ _ => trivial⟩
        exact zs_moduleOk_interpFn_not_ub orderCleanUnit.modOk orderCleanUnit_externs
          orderCheckUnsatBytesFn_mem_unit hspec fuel₁)
  have hreq : (rc, ()) = r₂ := ZSTupValRel.eq_of_all_scal (by decide) hret_rel
  rw [← hreq] at hrun₂
  exact ⟨fuel₁, m₂', hrun₂⟩

end

#assert_std3 zsScalar3Cfg
#assert_std3 zsQbe3Placement
#assert_std3 zsCustom3Placement
#assert_std3 zsQbe3Sig
#assert_std3 zs_sep3_get?_iff
#assert_std3 zsValidPlacement_qbe3
#assert_std3 zsValidPlacement_custom3
#assert_std3 zs_qbe3InitMem_sep
#assert_std3 zsMemRel_qbe3_custom3
#assert_std3 zsMemRel_scalar3_to_sep
#assert_std3 zsTupValRel_qbe3Args
#assert_std3 lrat_universal_alignedSlabIndep
#assert_std3 order_universal_alignedSlabIndep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
