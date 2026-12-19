/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastCheck
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
public import LeanQbe.T.Examples.Bitblast.DetReloc.PhaseReloc
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Lemmas
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Bitblast Memory Transfers & Phase Relocations
(`SingleFile/UnivNativeBinSlabIndepBitblastMem`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`):
1. Zero-slack 8B-aligned 3-region `BVHdr` ↔ `ZSMemRel (mkBvZSCfg mc)` bridge:
   - `zsBvValidPlacement`, `ZSBvHdrPtrsValid`, `zs_bv_mk_3region`, `zs_bv_hdr_extract`,
     `zs_bv_3region_transfer`, `zs_bv_blast_transfer`, `zs_bv_coiBytes_transfer`,
     `zs_bv_coi_transfer`, `zs_bv_upgrade_marksPtr`.
2. Zero-slack 8B-aligned phase relocations for all 4 `bbCoreModule` phases:
   - `zs_bv_init_workspace_reloc` (from `bv_init_workspace_sub_bytes`)
   - `zs_bv_eval_program_reloc` (from `zs_bvEvalProgram_lockstep.to_validPair_mid`)
   - `zs_bv_coi_mark_reloc` (from `zs_bvCoiMark_lockstep.to_validPair_mid`)
   - `zs_bv_dimacs_write_reloc` (from `bv_dimacs_write_bytes_at_wp`).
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
    throwError "UnivNativeBinSlabIndepBitblastMem leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastMem

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Det LeanQbe.T.Native
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Spec.Aig LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Proofs.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Tseitin
open LeanQbe.T.Examples.Bitblast.DetReloc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepSimple
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastCheck

@[expose] public section

/-- All `10` pointer fields of `BVHdrState` lie within `ρ`'s regions (`sl = 0`, 8B-aligned). -/
structure ZSBvHdrPtrsValid (mc : ZSCellKind) (ρ : Placement) (s : BVHdrState) : Prop where
  wb : ∃ o ≤ ρ.size 1, s.work_base = ρ.base 1 + BitVec.ofNat 64 o
  we : ∃ o ≤ ρ.size 2, s.work_end = ρ.base 2 + BitVec.ofNat 64 o
  pp : ∃ o ≤ ρ.size 0, s.prog_ptr = ρ.base 0 + BitVec.ofNat 64 o
  aig : ∃ o ≤ ρ.size 2, s.aig_ptr = ρ.base 2 + BitVec.ofNat 64 o
  ht : ∃ o ≤ ρ.size 2, s.ht_ptr = ρ.base 2 + BitVec.ofNat 64 o
  ab : ∃ o ≤ ρ.size 2, s.atom_base_ptr = ρ.base 2 + BitVec.ofNat 64 o
  so : ∃ o ≤ ρ.size 2, s.slice_off_ptr = ρ.base 2 + BitVec.ofNat 64 o
  lp : ∃ o ≤ ρ.size 2, s.lits_ptr = ρ.base 2 + BitVec.ofNat 64 o
  mp : (mc = .optPtr 2 ∧ s.marks_ptr = 0#64) ∨
       (∃ o ≤ ρ.size 2, s.marks_ptr = ρ.base 2 + BitVec.ofNat 64 o)
  ds : s.dimacs_start = 0#64 ∨ ∃ o ≤ ρ.size 2, s.dimacs_start = ρ.base 2 + BitVec.ofNat 64 o

end

public section

/-! ## 1. Zero-Slack 8B-Aligned 3-Region `BVHdr` ↔ `ZSMemRel` Bridge -/

private theorem mkBvZSCfg_lt {mc : ZSCellKind} {r : RegionId} (hr : r < 3) :
    r < (mkBvZSCfg mc).numRegions := hr

private theorem zs_subMem_trans {a b c : Mem 64} (h1 : ZSSubMem a b) (h2 : ZSSubMem b c) :
    ZSSubMem a c := fun p v hv => h2 p v (h1 p v hv)

private theorem zs_subMem_union_l {a b : Mem 64} (hd : a.inter b = ∅) : ZSSubMem a (a.union b) := by
  intro p v hv; rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  have hnb : b[p]? = none := ExtHashMap.getElem?_eq_none fun hbp =>
    ExtHashMap.eq_empty_iff_forall_not_mem.mp hd p
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
          exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hv]; rfl), hbp⟩)
  rw [hnb, Option.none_or, hv]

private theorem zs_subMem_union_r {a b : Mem 64} (_hd : a.inter b = ∅) : ZSSubMem b (a.union b) :=
    by
  intro p v hv; rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hv]; rfl

theorem zsBvValidPlacement {mc : ZSCellKind} {progPtr workPtr : BitVec 64} {progLen workLen : Nat}
    (hb : ZSKissatBufsOk progPtr workPtr progLen workLen) (h128 : 128 ≤ workLen) :
    ZSValidPlacement (mkBvZSCfg mc) (mkBvPlacement progPtr workPtr progLen workLen) where
  nonnull := by
    intro r hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · exact hb.in_ne0
    · exact hb.work_ne0
    · change workPtr + 128#64 ≠ 0#64
      intro h0; have hn := congrArg BitVec.toNat h0
      have h128_tn : (128#64 : BitVec 64).toNat = 128 := rfl
      rw [BitVec.toNat_add, h128_tn, Nat.mod_eq_of_lt (by have := hb.work_fit; omega)] at hn
      simp at hn
  aligned := by
    intro r hr hal
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · cases hal
    · exact hb.work_al8
    · change (workPtr + 128#64).toNat % 8 = 0
      have h128_tn : (128#64 : BitVec 64).toNat = 128 := rfl
      have hwf := hb.work_fit; have hal8 := hb.work_al8
      have htn : (workPtr + 128#64).toNat = workPtr.toNat + 128 := by
        rw [BitVec.toNat_add, h128_tn, Nat.mod_eq_of_lt (by omega)]
      rw [htn]; omega
  structSize := by
    intro r hr sd hsd
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · cases hsd; exact Nat.le_refl 128
    · cases hsd
  fits := by
    intro r hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · exact hb.in_fit
    · change workPtr.toNat + 128 < 2 ^ 64; have := hb.work_fit; omega
    · change (workPtr + 128#64).toNat + (workLen - 128) < 2 ^ 64
      have h128_tn : (128#64 : BitVec 64).toNat = 128 := rfl
      have hwf := hb.work_fit
      rw [BitVec.toNat_add, h128_tn, Nat.mod_eq_of_lt (by omega)]; omega
  totalSize := by
    change progLen + (128 + ((workLen - 128) + 0)) ≤ qbe3MaxBytes
    have := hb.total_le; omega
  disjoint := by
    intro r₁ hr₁ r₂ hr₂ hne p hp1 hp2
    have hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by change r₁ < 3 at hr₁; omega
    have hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by change r₂ < 3 at hr₂; omega
    rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
    have hadd128 : ∀ o, workPtr + 128#64 + BitVec.ofNat 64 o =
        workPtr + BitVec.ofNat 64 (128 + o) := fun o => by
      rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl
    · exact hne rfl
    · exact hb.disj o1 o2 ho1 (by change o2 < 128 at ho2; omega) heq
    · change progPtr + BitVec.ofNat 64 o1 = workPtr + 128#64 + BitVec.ofNat 64 o2 at heq
      rw [hadd128] at heq
      exact hb.disj o1 (128 + o2) ho1 (by change o2 < workLen - 128 at ho2; omega) heq
    · exact hb.disj o2 o1 ho2 (by change o1 < 128 at ho1; omega) heq.symm
    · exact hne rfl
    · change workPtr + BitVec.ofNat 64 o1 = workPtr + 128#64 + BitVec.ofNat 64 o2 at heq
      rw [hadd128] at heq
      have hn := congrArg BitVec.toNat heq; have hwf := hb.work_fit
      change o1 < 128 at ho1; change o2 < workLen - 128 at ho2
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
      omega
    · change workPtr + 128#64 + BitVec.ofNat 64 o1 = progPtr + BitVec.ofNat 64 o2 at heq
      rw [hadd128] at heq
      exact hb.disj o2 (128 + o1) ho2 (by change o1 < workLen - 128 at ho1; omega) heq.symm
    · change workPtr + 128#64 + BitVec.ofNat 64 o1 = workPtr + BitVec.ofNat 64 o2 at heq
      rw [hadd128] at heq
      have hn := congrArg BitVec.toNat heq; have hwf := hb.work_fit
      change o1 < workLen - 128 at ho1; change o2 < 128 at ho2
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn
      omega
    · exact hne rfl

private theorem zs_bvHdr_shMem {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true) :
    ∀ r < (mkBvZSCfg mc).numRegions, ∀ sd, (mkBvZSCfg mc).struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40 := by
  intro r hr sd hsd q hh r' hsk
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · cases hsd
  · cases hsd
    by_cases hq : q < 16
    · have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
             q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
      rcases hmc with rfl | rfl <;>
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hsk
    · have hsc : (zsBvHdrDesc mc).slotKind q = .scal := by
        unfold zsBvHdrDesc ZSStructDesc.slotKind
        simp [show ¬ 8 * q + 8 ≤ 128 by omega]
      rw [hsc] at hsk; cases hsk
  · cases hsd

private theorem zs_bvHdr_slotKind_val {mc : ZSCellKind} (q : Nat) :
    (zsBvHdrDesc mc).slotKind q =
      match q with
      | 0 => .ptr 1 true
      | 1 => .ptr 2 true
      | 2 => .ptr 0 true
      | 3 => .ptr 2 true
      | 4 => .ptr 2 true
      | 5 => .ptr 2 true
      | 6 => .ptr 2 true
      | 7 => .ptr 2 true
      | 8 => mc
      | 9 => .optPtr 2
      | _ => .scal := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | q' + 16 =>
    unfold zsBvHdrDesc ZSStructDesc.slotKind
    simp [show ¬ 8 * (q' + 16) + 8 ≤ 128 by omega]

private theorem zs_bvHdr_isScalarByte {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    (off : Nat) (hoff : off < 128) :
    (mkBvZSCfg mc).isScalarByte 1 off = true ↔ 80 ≤ off := by
  change (zsBvHdrDesc mc).isScalarByte off = true ↔ 80 ≤ off
  unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
  simp only [show off < (zsBvHdrDesc mc).size from hoff, ↓reduceIte, zs_bvHdr_slotKind_val]
  by_cases h80 : 80 ≤ off
  · have : off / 8 = 10 ∨ off / 8 = 11 ∨ off / 8 = 12 ∨ off / 8 = 13 ∨
           off / 8 = 14 ∨ off / 8 = 15 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h, h80]
  · have : off / 8 = 0 ∨ off / 8 = 1 ∨ off / 8 = 2 ∨ off / 8 = 3 ∨ off / 8 = 4 ∨
           off / 8 = 5 ∨ off / 8 = 6 ∨ off / 8 = 7 ∨ off / 8 = 8 ∨ off / 8 = 9 := by omega
    rcases hmc with rfl | rfl <;>
      rcases this with h | h | h | h | h | h | h | h | h | h <;> simp [h, h80]

private theorem zs_bv64_shift_add (ρ₁ ρ₂ : Placement) (r : RegionId) (o : BitVec 64) :
    (ρ₁.base r + o) + ρ₁.delta ρ₂ r = ρ₂.base r + o := by
  unfold Placement.delta
  rw [BitVec.add_comm (ρ₁.base r) o, BitVec.add_assoc, BitVec.add_comm (ρ₁.base r) _,
    BitVec.sub_add_cancel, BitVec.add_comm]

private theorem zs_bvHdr_load_u64 {h : BitVec 64} {s : BVHdrState} {m : Mem 64}
    (hsub : ZSSubMem ((bvHdrBytes s).At h) m) (q : Nat) (hq : q < 10) :
    loadVal m i64 (h + BitVec.ofNat 64 (8 * q)) =
      some (s.u64s[q]'(by simp [BVHdrState.u64s]; exact hq)) := by
  have hbs : m.loadBytes (h + BitVec.ofNat 64 (8 * q)) 8 =
      some (Int.toBytes 8 (s.u64s[q]'(by simp [BVHdrState.u64s]; exact hq)).toInt) := by
    rw [zs_loadBytes_eq_some_iff]
    refine ⟨Int.toBytes_length 8 _, fun j hj => ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hga : ((bvHdrBytes s).At h)[h + BitVec.ofNat 64 (8 * q + j)]? =
        (bvHdrBytes s)[8 * q + j]? := by
      rw [← ExtHashMap.get?_eq_getElem?,
        get?_At_idx (bvHdrBytes s) h (8 * q + j) (by omega) (by rw [bvHdrBytes_length]; decide)]
    rw [bvHdrBytes_getElem?_lt80 s (by omega)] at hga
    simp only [show (8 * q + j) / 8 = q by omega, show (8 * q + j) % 8 = j by omega] at hga
    have hlen8 : (Int.toBytes 8 (s.u64s[q]'(by simp [BVHdrState.u64s]; exact hq)).toInt).length =
        8 :=
      Int.toBytes_length 8 _
    rw [List.getElem?_eq_getElem (by omega)] at hga ⊢
    rw [ExtHashMap.get?_eq_getElem?, hsub _ _ hga]
  rw [zs_loadVal_i64_of_loadBytes hbs, BitVec.ofInt_ofBytes_toBytes 64 8 rfl _]

private theorem zs_bv_mk_3region {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {progBytes outBs : List UInt8} {hdr₁ : BVHdrState} {m₁ m₂ : Mem 64}
    (hp_len : progBytes.length = ρ₁.size 0) (hd_len : outBs.length = ρ₁.size 2)
    (hptrs : ZSBvHdrPtrsValid mc ρ₁ hdr₁)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) outBs) m₁)
    (hm2 : (bytes (ρ₂.base 0) progBytes ⋆
      bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      bytes (ρ₂.base 2) outBs) m₂) :
    ZSMemRel (mkBvZSCfg mc) ρ₁ ρ₂ m₁ m₂ := by
  let hdr₂ := relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (mkBvZSCfg_lt (by decide))).symm
  have hsz1_2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (mkBvZSCfg_lt (by decide)), hsz1]
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (mkBvZSCfg_lt (by decide))).symm
  have hlen1 : (bvHdrBytes hdr₁).length = 128 := bvHdrBytes_length hdr₁
  have hlen2 : (bvHdrBytes hdr₂).length = 128 := bvHdrBytes_length hdr₂
  have hm1_b : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) (bvHdrBytes hdr₁) ⋆
      bytes (ρ₁.base 2) outBs) m₁ := by
    rcases sep_iff.mp hm1 with ⟨m01, m2a, hu, hd, hm01, hm2a⟩
    rcases sep_iff.mp hm01 with ⟨m0a, m1a, hu1, hd1, hm0a, hm1a⟩
    exact sep_iff.mpr ⟨m01, m2a, hu, hd, sep_iff.mpr ⟨m0a, m1a, hu1, hd1, hm0a,
      (bvHdrMem_iff_bytes _ _ _).mp hm1a⟩, hm2a⟩
  have hm2_b : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) (bvHdrBytes hdr₂) ⋆
      bytes (ρ₂.base 2) outBs) m₂ := by
    rcases sep_iff.mp hm2 with ⟨m01, m2a, hu, hd, hm01, hm2a⟩
    rcases sep_iff.mp hm01 with ⟨m0a, m1a, hu1, hd1, hm0a, hm1a⟩
    exact sep_iff.mpr ⟨m01, m2a, hu, hd, sep_iff.mpr ⟨m0a, m1a, hu1, hd1, hm0a,
      (bvHdrMem_iff_bytes _ _ _).mp hm1a⟩, hm2a⟩
  have hf1_0 := hvp.valid₁.fits 0 (mkBvZSCfg_lt (by decide))
  have hf1_1 := hvp.valid₁.fits 1 (mkBvZSCfg_lt (by decide))
  have hf1_2 := hvp.valid₁.fits 2 (mkBvZSCfg_lt (by decide))
  have hf2_0 := hvp.valid₂.fits 0 (mkBvZSCfg_lt (by decide))
  have hf2_1 := hvp.valid₂.fits 1 (mkBvZSCfg_lt (by decide))
  have hf2_2 := hvp.valid₂.fits 2 (mkBvZSCfg_lt (by decide))
  obtain ⟨hdom1, hg1_0, hg1_1, hg1_2⟩ :=
    zs_sep3_get?_iff (by omega) (by omega) (by omega) hm1_b
  obtain ⟨hdom2, hg2_0, hg2_1, hg2_2⟩ :=
    zs_sep3_get?_iff (by omega) (by omega) (by omega) hm2_b
  have hsub_h1 : ZSSubMem ((bvHdrBytes hdr₁).At (ρ₁.base 1)) m₁ := by
    rcases sep_iff.mp hm1_b with ⟨m01, _, hu, hd, hm01, _⟩
    rcases sep_iff.mp hm01 with ⟨_, m1a, hu1, hd1, _, hm1a⟩
    dsimp only [bytes] at hm1a; subst hm1a
    exact zs_subMem_trans (hu1 ▸ zs_subMem_union_r hd1) (hu ▸ zs_subMem_union_l hd)
  have hsub_h2 : ZSSubMem ((bvHdrBytes hdr₂).At (ρ₂.base 1)) m₂ := by
    rcases sep_iff.mp hm2_b with ⟨m01, _, hu, hd, hm01, _⟩
    rcases sep_iff.mp hm01 with ⟨_, m1a, hu1, hd1, _, hm1a⟩
    dsimp only [bytes] at hm1a; subst hm1a
    exact zs_subMem_trans (hu1 ▸ zs_subMem_union_r hd1) (hu ▸ zs_subMem_union_l hd)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hdom1 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, mkBvZSCfg_lt (by decide), i, by omega, rfl⟩
    · exact ⟨1, mkBvZSCfg_lt (by decide), i, by omega, rfl⟩
    · exact ⟨2, mkBvZSCfg_lt (by decide), i, by omega, rfl⟩
  · intro p hp
    rcases hdom2 p hp with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨0, mkBvZSCfg_lt (by decide), i, by omega, rfl⟩
    · exact ⟨1, mkBvZSCfg_lt (by decide), i, by omega, rfl⟩
    · exact ⟨2, mkBvZSCfg_lt (by decide), i, by omega, rfl⟩
  · intro r hr off hoff
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · rw [hg1_0 off (by omega), hg2_0 off (by omega)]
    · rw [hg1_1 off (by omega), hg2_1 off (by omega)]
      simp only [Option.isSome_some]
    · rw [hg1_2 off (by omega), hg2_2 off (by omega)]
  · intro r hr off hoff hsc
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · rw [hg1_0 off (by omega), hg2_0 off (by omega)]
    · have h80 : 80 ≤ off := (zs_bvHdr_isScalarByte hmc off (by omega)).mp hsc
      rw [hg1_1 off (by omega), hg2_1 off (by omega)]
      have h1 := bvHdrBytes_getElem?_ge80 hdr₁ h80 (by omega)
      have h2 := bvHdrBytes_getElem?_ge80 hdr₂ h80 (by omega)
      rw [relocateBVHdr_u32s] at h2
      rw [List.getElem?_eq_getElem (by omega)] at h1 h2
      exact h1.trans h2.symm
    · rw [hg1_2 off (by omega), hg2_2 off (by omega)]
  · intro r hr sd hsd q hqne v₁ v₂ hl1 hl2
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · have hsd_eq : sd = zsBvHdrDesc mc := Option.some.inj hsd.symm
      subst hsd_eq
      have hq10 : q < 10 := match Nat.lt_or_ge q 10 with
        | Or.inl h => h
        | Or.inr hqge => False.elim <| hqne (by
            rw [zs_bvHdr_slotKind_val]
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hqge; rfl)
      have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
          q = 8 ∨ q = 9 := by omega
      have hmk_ptr : ∀ {r : RegionId} (hr : r < (mkBvZSCfg mc).numRegions) {v : BitVec 64},
          (∃ o ≤ ρ₁.size r, v = ρ₁.base r + BitVec.ofNat 64 o) →
          ZSValRel (mkBvZSCfg mc) ρ₁ ρ₂ (.ptr r (.bnd 0)) i64 v (v + ρ₁.delta ρ₂ r) := by
        intro r hr v ⟨o, ho, hv⟩
        exact ⟨hr, o, Nat.zero_le _, ho, hv, by rw [hv, zs_bv64_shift_add]⟩
      have hmk_opt : ∀ {v : BitVec 64},
          (v = 0#64 ∨ ∃ o ≤ ρ₁.size 2, v = ρ₁.base 2 + BitVec.ofNat 64 o) →
          ZSValRel (mkBvZSCfg mc) ρ₁ ρ₂ (.optPtr 2) i64 v
            (if v == 0#64 then 0#64 else v + ρ₁.delta ρ₂ 2) := by
        intro v h
        rcases h with rfl | ⟨o, ho, hv⟩
        · exact ⟨mkBvZSCfg_lt (by decide), Or.inl ⟨rfl, rfl⟩⟩
        · by_cases hv0 : v = 0#64
          · subst hv0; exact ⟨mkBvZSCfg_lt (by decide), Or.inl ⟨rfl, rfl⟩⟩
          · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte]
            exact ⟨mkBvZSCfg_lt (by decide), Or.inr ⟨o, ho, hv, by rw [hv, zs_bv64_shift_add]⟩⟩
      rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hv1 : v₁ = hdr₁.work_base :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 0 (by decide)))
        have hv2 : v₂ = hdr₁.work_base + ρ₁.delta ρ₂ 1 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 0 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.wb
      · have hv1 : v₁ = hdr₁.work_end :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 1 (by decide)))
        have hv2 : v₂ = hdr₁.work_end + ρ₁.delta ρ₂ 2 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 1 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.we
      · have hv1 : v₁ = hdr₁.prog_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 2 (by decide)))
        have hv2 : v₂ = hdr₁.prog_ptr + ρ₁.delta ρ₂ 0 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 2 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.pp
      · have hv1 : v₁ = hdr₁.aig_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 3 (by decide)))
        have hv2 : v₂ = hdr₁.aig_ptr + ρ₁.delta ρ₂ 2 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 3 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.aig
      · have hv1 : v₁ = hdr₁.ht_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 4 (by decide)))
        have hv2 : v₂ = hdr₁.ht_ptr + ρ₁.delta ρ₂ 2 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 4 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.ht
      · have hv1 : v₁ = hdr₁.atom_base_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 5 (by decide)))
        have hv2 : v₂ = hdr₁.atom_base_ptr + ρ₁.delta ρ₂ 2 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 5 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.ab
      · have hv1 : v₁ = hdr₁.slice_off_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 6 (by decide)))
        have hv2 : v₂ = hdr₁.slice_off_ptr + ρ₁.delta ρ₂ 2 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 6 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.so
      · have hv1 : v₁ = hdr₁.lits_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 7 (by decide)))
        have hv2 : v₂ = hdr₁.lits_ptr + ρ₁.delta ρ₂ 2 :=
            Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 7 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_ptr (mkBvZSCfg_lt (by decide)) hptrs.lp
      · have hv1 : v₁ = hdr₁.marks_ptr :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 8 (by decide)))
        have hv2 : v₂ = (if hdr₁.marks_ptr == 0#64 then 0#64 else hdr₁.marks_ptr + ρ₁.delta ρ₂ 2) :=
          Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 8 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]
        rcases hmc with rfl | rfl
        · exact hmk_opt (hptrs.mp.elim (fun h => Or.inl h.2) Or.inr)
        · rcases hptrs.mp with ⟨hc, _⟩ | ⟨o, ho, hmp⟩
          · cases hc
          · have hnz : hdr₁.marks_ptr ≠ 0#64 := by
              intro h0; rw [hmp] at h0
              have hn := congrArg BitVec.toNat h0
              rw [hvp.valid₁.add_ofNat_toNat (mkBvZSCfg_lt (by decide)) ho] at hn
              have hnn := hvp.valid₁.nonnull 2 (mkBvZSCfg_lt (by decide))
              have hpos : 0 < (ρ₁.base 2).toNat := Nat.pos_of_ne_zero fun hz =>
                hnn (BitVec.eq_of_toNat_eq hz)
              change _ = 0 at hn; omega
            simp only [beq_false_of_ne hnz, Bool.false_eq_true, ↓reduceIte]
            exact hmk_ptr (mkBvZSCfg_lt (by decide)) ⟨o, ho, hmp⟩
      · have hv1 : v₁ = hdr₁.dimacs_start :=
          Option.some.inj (hl1.symm.trans (zs_bvHdr_load_u64 hsub_h1 9 (by decide)))
        have hv2 : v₂ =
            (if hdr₁.dimacs_start == 0#64 then 0#64 else hdr₁.dimacs_start + ρ₁.delta ρ₂ 2) :=
          Option.some.inj (hl2.symm.trans (zs_bvHdr_load_u64 hsub_h2 9 (by decide)))
        rw [hv1, hv2, zs_bvHdr_slotKind_val]; exact hmk_opt hptrs.ds
    · cases hsd
  · intro r hr sd hsd fr hfr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl <;> (try cases hsd); cases hfr
  · intro r hr sd hsd fr hfr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl <;> (try cases hsd); cases hfr

theorem zs_bv_hdr_extract {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (mkBvZSCfg mc) ρ₁ ρ₂ m₁ m₂)
    {hdr₁ : BVHdrState} {R₁ : Mem 64 → Prop}
    (h1 : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ R₁) m₁) :
    ZSBvHdrPtrsValid mc ρ₁ hdr₁ ∧
    ∃ r₂ : Mem 64,
      (bvHdrMem (ρ₂.base 1)
        (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆ Eq r₂) m₂ := by
  let hdr₂ := relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)
  have h1_b : (bytes (ρ₁.base 1) (bvHdrBytes hdr₁) ⋆ R₁) m₁ := by
    rcases sep_iff.mp h1 with ⟨mh, mr, hu, hd, hmh, hmr⟩
    exact sep_iff.mpr ⟨mh, mr, hu, hd, (bvHdrMem_iff_bytes _ _ _).mp hmh, hmr⟩
  have hsub1 : ZSSubMem ((bvHdrBytes hdr₁).At (ρ₁.base 1)) m₁ := zs_subMem_of_sep h1_b
  have hlen1 := bvHdrBytes_length hdr₁
  have hlen2 := bvHdrBytes_length hdr₂
  have hm2_map : ∀ i < 128, (m₂.get? (ρ₂.base 1 + BitVec.ofNat 64 i)).isSome = true := by
    intro i hi
    rw [← hm.mappedEq 1 (mkBvZSCfg_lt (by decide)) i (by omega)]
    have hga : ((bvHdrBytes hdr₁).At (ρ₁.base 1))[ρ₁.base 1 + BitVec.ofNat 64 i]? =
        some ((bvHdrBytes hdr₁)[i]'(by omega)) := by
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx _ _ i (by omega) (by omega),
        List.getElem?_eq_getElem (by omega)]
    rw [ExtHashMap.get?_eq_getElem?, hsub1 _ _ hga]; rfl
  have hslot_rel : ∀ (q : Nat) (hq : q < 10),
      let v₁ := hdr₁.u64s[q]'(by simp [BVHdrState.u64s]; exact hq)
      ∃ v₂, loadVal m₂ i64 (ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) = some v₂ ∧
        (∀ j < 8, m₂.get? (ρ₂.base 1 + BitVec.ofNat 64 (8 * q + j)) =
          (Int.toBytes 8 v₂.toInt)[j]?) ∧
        ZSValRel (mkBvZSCfg mc) ρ₁ ρ₂ (.ofCellKind ((zsBvHdrDesc mc).slotKind q)) i64 v₁ v₂ := by
    intro q hq
    have hld1 := zs_bvHdr_load_u64 hsub1 q hq
    obtain ⟨v₂, hld2, hbytes2⟩ := loadVal64_of_bytes_get? (m := m₂)
      (a := ρ₂.base 1 + BitVec.ofNat 64 (8 * q)) (fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm2_map (8 * q + j) (by omega))
    have hqne : (zsBvHdrDesc mc).slotKind q ≠ .scal := by
      rw [zs_bvHdr_slotKind_val]
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 := by
        omega
      rcases hmc with rfl | rfl <;>
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hvr := hm.ptrSlots 1 (mkBvZSCfg_lt (by decide)) (zsBvHdrDesc mc) rfl q hqne _ _ hld1 hld2
    refine ⟨v₂, hld2, fun j hj => ?_, hvr⟩
    have hb := hbytes2 j hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hb; exact hb
  obtain ⟨v0, _, hb0, hr0⟩ := hslot_rel 0 (by decide)
  obtain ⟨v1, _, hb1, hr1⟩ := hslot_rel 1 (by decide)
  obtain ⟨v2, _, hb2, hr2⟩ := hslot_rel 2 (by decide)
  obtain ⟨v3, _, hb3, hr3⟩ := hslot_rel 3 (by decide)
  obtain ⟨v4, _, hb4, hr4⟩ := hslot_rel 4 (by decide)
  obtain ⟨v5, _, hb5, hr5⟩ := hslot_rel 5 (by decide)
  obtain ⟨v6, _, hb6, hr6⟩ := hslot_rel 6 (by decide)
  obtain ⟨v7, _, hb7, hr7⟩ := hslot_rel 7 (by decide)
  obtain ⟨v8, _, hb8, hr8⟩ := hslot_rel 8 (by decide)
  obtain ⟨v9, _, hb9, hr9⟩ := hslot_rel 9 (by decide)
  change ZSValRel _ _ _ _ i64 hdr₁.work_base v0 at hr0
  change ZSValRel _ _ _ _ i64 hdr₁.work_end v1 at hr1
  change ZSValRel _ _ _ _ i64 hdr₁.prog_ptr v2 at hr2
  change ZSValRel _ _ _ _ i64 hdr₁.aig_ptr v3 at hr3
  change ZSValRel _ _ _ _ i64 hdr₁.ht_ptr v4 at hr4
  change ZSValRel _ _ _ _ i64 hdr₁.atom_base_ptr v5 at hr5
  change ZSValRel _ _ _ _ i64 hdr₁.slice_off_ptr v6 at hr6
  change ZSValRel _ _ _ _ i64 hdr₁.lits_ptr v7 at hr7
  change ZSValRel _ _ _ _ i64 hdr₁.marks_ptr v8 at hr8
  change ZSValRel _ _ _ _ i64 hdr₁.dimacs_start v9 at hr9
  have hptr_eq : ∀ {r : RegionId} {a b : BitVec 64},
      ZSValRel (mkBvZSCfg mc) ρ₁ ρ₂ (.ptr r (.bnd 0)) i64 a b →
      (∃ o ≤ ρ₁.size r, a = ρ₁.base r + BitVec.ofNat 64 o) ∧ b = a + ρ₁.delta ρ₂ r := by
    rintro r a b ⟨_, o, _, ho, ha, hb⟩
    exact ⟨⟨o, ho, ha⟩, by rw [hb, ha, zs_bv64_shift_add]⟩
  have hopt_eq : ∀ {a b : BitVec 64},
      ZSValRel (mkBvZSCfg mc) ρ₁ ρ₂ (.optPtr 2) i64 a b →
      (a = 0#64 ∨ ∃ o ≤ ρ₁.size 2, a = ρ₁.base 2 + BitVec.ofNat 64 o) ∧
      b = if a == 0#64 then 0#64 else a + ρ₁.delta ρ₂ 2 := by
    rintro a b ⟨_, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨o, ho, ha, hb⟩
    · exact ⟨Or.inl rfl, rfl⟩
    · by_cases ha0 : a = 0#64
      · subst ha0
        have hn := congrArg BitVec.toNat ha.symm
        rw [hvp.valid₁.add_ofNat_toNat (mkBvZSCfg_lt (by decide)) ho] at hn
        have hnn := hvp.valid₁.nonnull 2 (mkBvZSCfg_lt (by decide))
        have hpos : 0 < (ρ₁.base 2).toNat := Nat.pos_of_ne_zero fun hz =>
          hnn (BitVec.eq_of_toNat_eq hz)
        change _ = 0 at hn; omega
      · simp only [beq_false_of_ne ha0, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr ⟨o, ho, ha⟩, by rw [hb, ha, zs_bv64_shift_add]⟩
  rw [zs_bvHdr_slotKind_val] at hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9
  obtain ⟨p0, e0⟩ := hptr_eq hr0; obtain ⟨p1, e1⟩ := hptr_eq hr1
  obtain ⟨p2, e2⟩ := hptr_eq hr2; obtain ⟨p3, e3⟩ := hptr_eq hr3
  obtain ⟨p4, e4⟩ := hptr_eq hr4; obtain ⟨p5, e5⟩ := hptr_eq hr5
  obtain ⟨p6, e6⟩ := hptr_eq hr6; obtain ⟨p7, e7⟩ := hptr_eq hr7
  obtain ⟨p9, e9⟩ := hopt_eq hr9
  have h8 : ((mc = .optPtr 2 ∧ hdr₁.marks_ptr = 0#64) ∨
      ∃ o ≤ ρ₁.size 2, hdr₁.marks_ptr = ρ₁.base 2 + BitVec.ofNat 64 o) ∧
      v8 = hdr₂.marks_ptr := by
    rcases hmc with rfl | rfl
    · obtain ⟨p8, e8⟩ := hopt_eq hr8
      exact ⟨p8.elim (fun h => Or.inl ⟨rfl, h⟩) Or.inr, e8⟩
    · obtain ⟨⟨o, ho, ha⟩, e8⟩ := hptr_eq hr8
      have hnz : hdr₁.marks_ptr ≠ 0#64 := by
        intro h0; rw [ha] at h0
        have hf2 := hvp.valid₁.fits 2 (mkBvZSCfg_lt (by decide))
        have hn := congrArg BitVec.toNat h0
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : o < 2 ^ 64), Nat.mod_eq_of_lt (by omega)] at hn
        have hnn := hvp.valid₁.nonnull 2 (mkBvZSCfg_lt (by decide))
        have hpos : 0 < (ρ₁.base 2).toNat := Nat.pos_of_ne_zero fun hz =>
          hnn (BitVec.eq_of_toNat_eq hz)
        change _ = 0 at hn; omega
      refine ⟨Or.inr ⟨o, ho, ha⟩, ?_⟩
      dsimp only [hdr₂, relocateBVHdr]; rw [beq_false_of_ne hnz]; exact e8
  have hptrs : ZSBvHdrPtrsValid mc ρ₁ hdr₁ := ⟨p0, p1, p2, p3, p4, p5, p6, p7, h8.1, p9⟩
  have hsub2 : ZSSubMem ((bvHdrBytes hdr₂).At (ρ₂.base 1)) m₂ := by
    intro p b hpb
    have hpm : p ∈ (bvHdrBytes hdr₂).At (ρ₂.base 1) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
    rw [hlen2] at hi
    rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx _ _ i (by omega) (by omega)] at hpb
    by_cases h80 : 80 ≤ i
    · have hsc : (mkBvZSCfg mc).isScalarByte 1 i = true :=
        (zs_bvHdr_isScalarByte hmc i hi).mpr h80
      have hg1 : ((bvHdrBytes hdr₁).At (ρ₁.base 1))[ρ₁.base 1 + BitVec.ofNat 64 i]? =
          (bvHdrBytes hdr₁)[i]? := by
        rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx _ _ i (by omega) (by omega)]
      have heq12 : (bvHdrBytes hdr₁)[i]? = (bvHdrBytes hdr₂)[i]? := by
        rw [bvHdrBytes_getElem?_ge80 hdr₁ h80 hi, bvHdrBytes_getElem?_ge80 hdr₂ h80 hi,
          relocateBVHdr_u32s]
      rw [heq12, hpb] at hg1
      rw [← ExtHashMap.get?_eq_getElem?,
        ← hm.scalarBytes 1 (mkBvZSCfg_lt (by decide)) i (by omega) hsc,
        ExtHashMap.get?_eq_getElem?, hsub1 _ _ hg1]
    · rw [bvHdrBytes_getElem?_lt80 hdr₂ (by omega)] at hpb
      have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨
                i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 ∨ i / 8 = 8 ∨ i / 8 = 9 := by omega
      have hdiv : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
      have hrem : i % 8 < 8 := Nat.mod_lt i (by decide)
      rw [← ExtHashMap.get?_eq_getElem?, ← hdiv]
      rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq <;>
        simp only [hq, hdr₂, relocateBVHdr, BVHdrState.u64s, List.getElem_cons_zero,
          List.getElem_cons_succ] at hpb ⊢
      · rw [hb0 _ hrem, e0]; exact hpb
      · rw [hb1 _ hrem, e1]; exact hpb
      · rw [hb2 _ hrem, e2]; exact hpb
      · rw [hb3 _ hrem, e3]; exact hpb
      · rw [hb4 _ hrem, e4]; exact hpb
      · rw [hb5 _ hrem, e5]; exact hpb
      · rw [hb6 _ hrem, e6]; exact hpb
      · rw [hb7 _ hrem, e7]; exact hpb
      · rw [hb8 _ hrem, h8.2]; exact hpb
      · rw [hb9 _ hrem, e9]; exact hpb
  obtain ⟨r₂, hr₂⟩ := zs_subMem_exists_frame hsub2
  refine ⟨hptrs, r₂, ?_⟩
  rcases sep_iff.mp hr₂ with ⟨mh, mr, hu, hd, rfl, rfl⟩
  exact sep_iff.mpr ⟨_, r₂, hu, hd, (bvHdrMem_iff_bytes _ _ _).mpr rfl, rfl⟩

private theorem zs_bv_memShift_of_shiftRegMem {mc : ZSCellKind} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) {r : RegionId} (hr : r < (mkBvZSCfg mc).numRegions)
    {s : Mem 64} (hdom : ∀ p ∈ s, inRegion ρ₁ r p) :
    MemShift (ρ₁.delta ρ₂ r) s (zsShiftRegMem ρ₁ ρ₂ r s) := by
  intro p
  by_cases hp : inRegion ρ₁ r p
  · obtain ⟨o, ho, rfl⟩ := hp
    have h1 := zsShiftRegMem_getElem?_in hvp hr (s := s) ho
    rw [zs_bv64_shift_add, ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?, h1]
  · have hns1 : s.get? p = none := by
      rw [ExtHashMap.get?_eq_getElem?]; apply ExtHashMap.getElem?_eq_none
      intro hmem; exact hp (hdom p hmem)
    have hns2 : (zsShiftRegMem ρ₁ ρ₂ r s).get? (p + ρ₁.delta ρ₂ r) = none := by
      rw [ExtHashMap.get?_eq_getElem?]; apply ExtHashMap.getElem?_eq_none
      intro hmem
      obtain ⟨o, ho, heq⟩ := zsShiftRegMem_mem_inRegion hvp hr s hmem
      have hsz := hvp.sameSize r hr
      apply hp; refine ⟨o, by omega, ?_⟩
      have h1 := congrArg (· - ρ₁.delta ρ₂ r) heq
      rw [BitVec.add_sub_cancel] at h1
      rw [h1, show ρ₂.base r + BitVec.ofNat 64 o = (ρ₁.base r + BitVec.ofNat 64 o) +
        ρ₁.delta ρ₂ r from (zs_bv64_shift_add ρ₁ ρ₂ r _).symm, BitVec.add_sub_cancel]
    rw [hns1, hns2]

theorem zs_bv_3region_transfer {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (mkBvZSCfg mc) ρ₁ ρ₂ m₁ m₂)
    {progBytes : List UInt8} {hdr₁ : BVHdrState} {D₁ D₂ : Mem 64 → Prop}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hD_dom : ∀ mD, D₁ mD → ∀ p ∈ mD, inRegion ρ₁ 2 p)
    (hD_sh : ∀ b₁ b₂, MemShift (ρ₁.delta ρ₂ 2) b₁ b₂ → D₁ b₁ → D₂ b₂)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D₁) m₁) :
    (bytes (ρ₂.base 0) progBytes ⋆
      bvHdrMem (ρ₂.base 1) (relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)) ⋆
      D₂) m₂ := by
  let hdr₂ := relocateBVHdr hdr₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)
  rcases sep_iff.mp hm1 with ⟨m01, mD, hu_all, hdj_all, hm01, hmD⟩
  rcases sep_iff.mp hm01 with ⟨m0, m1h, hu01, hdj01, hm0, hm1h⟩
  dsimp only [bytes] at hm0; subst hm0
  have h1_hdr : (bvHdrMem (ρ₁.base 1) hdr₁ ⋆ (bytes (ρ₁.base 0) progBytes ⋆ D₁)) m₁ := by
    refine sep_iff.mpr ⟨m1h, (progBytes.At (ρ₁.base 0)).union mD, ?_, ?_, hm1h,
      sep_iff.mpr ⟨_, mD, rfl, ?_, rfl, hmD⟩⟩
    · apply ExtHashMap.ext_getElem?; intro p
      rw [← hu_all, ← hu01]
      simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
      cases h_d : mD[p]? with
      | some v =>
        have hnd1 : m1h[p]? = none := by
          apply ExtHashMap.getElem?_eq_none; intro hp1
          have hp01 : p ∈ m01 := by
            rw [← hu01]; exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by
              rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
              obtain ⟨b, hb⟩ :=
                  Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hp1)
              cases (progBytes.At (ρ₁.base 0))[p]? <;> simp [hb])
          exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_all p
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                exact ⟨hp01, ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h_d]; rfl)⟩)
        cases (progBytes.At (ρ₁.base 0))[p]? <;> simp [hnd1]
      | none =>
        cases h0 : (progBytes.At (ρ₁.base 0))[p]? with
        | some v =>
          have hnd1 : m1h[p]? = none := by
            apply ExtHashMap.getElem?_eq_none; intro hp1
            exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj01 p
              (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                  exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h0]; rfl), hp1⟩)
          simp [hnd1]
        | none => simp
    · rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
      have hm2 := ExtHashMap.mem_iff_isSome_getElem?.mp hp.2
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hm2
      cases hd : mD[p]? with
      | some _ =>
        have hp01 : p ∈ m01 := by
          rw [← hu01]; exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by
            rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
            obtain ⟨b, hb⟩ :=
                Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hp.1)
            cases (progBytes.At (ρ₁.base 0))[p]? <;> simp [hb])
        exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_all p
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨hp01, ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hd]; rfl)⟩)
      | none =>
        rw [hd, Option.none_or] at hm2
        exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj01 p
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr hm2, hp.1⟩)
    · rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
      rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
      have hp01 : p ∈ m01 := by
        rw [← hu01]; exact ExtHashMap.mem_iff_isSome_getElem?.mpr (by
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hp.1)
          cases m1h[p]? <;> simp [hb])
      exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_all p
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hp01, hp.2⟩)
  obtain ⟨_, r_h, hhdr2⟩ := zs_bv_hdr_extract hmc hvp hsz1 hm h1_hdr
  have hsub_h2 : ZSSubMem ((bvHdrBytes hdr₂).At (ρ₂.base 1)) m₂ := by
    rcases sep_iff.mp hhdr2 with ⟨mh, mr, hu, hd, hmh, _⟩
    have := (bvHdrMem_iff_bytes _ _ _).mp hmh
    dsimp only [bytes] at this; subst this
    exact hu ▸ zs_subMem_union_l hd
  have hsub0 : ZSSubMem (progBytes.At (ρ₁.base 0)) m₁ :=
    zs_subMem_trans (hu01 ▸ zs_subMem_union_l hdj01) (hu_all ▸ zs_subMem_union_l hdj_all)
  have hsubD : ZSSubMem mD m₁ := hu_all ▸ zs_subMem_union_r hdj_all
  have hin0 : ∀ p ∈ progBytes.At (ρ₁.base 0), inRegion ρ₁ 0 p := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp; exact ⟨i, by omega, rfl⟩
  let m0_2 := progBytes.At (ρ₂.base 0)
  let m1_2 := (bvHdrBytes hdr₂).At (ρ₂.base 1)
  let mD_2 := zsShiftRegMem ρ₁ ρ₂ 2 mD
  have hsub0_2 : ZSSubMem m0_2 m₂ := by
    have hsh := zsShiftRegMem_subMem (r := 0) hvp hm (mkBvZSCfg_lt (by decide)) hsub0 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hin0 p hp; exact ⟨o, ho, rfl, rfl⟩
    have heq := zsShiftRegMem_bytes (r := 0) hvp (mkBvZSCfg_lt (by decide)) (a := ρ₁.base 0)
      (bs := progBytes) (by have := hvp.valid₁.fits 0 (mkBvZSCfg_lt (by decide)); omega) rfl hin0
    dsimp only [bytes] at heq
    rw [Placement.base_add_delta] at heq
    show ZSSubMem (progBytes.At (ρ₂.base 0)) m₂
    rw [heq]; exact hsh
  have hsubD_2 : ZSSubMem mD_2 m₂ :=
    zsShiftRegMem_subMem (r := 2) hvp hm (mkBvZSCfg_lt (by decide)) hsubD fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hD_dom mD hmD p hp; exact ⟨o, ho, rfl, rfl⟩
  have hD2 : D₂ mD_2 := hD_sh mD mD_2
    (zs_bv_memShift_of_shiftRegMem hvp (mkBvZSCfg_lt (by decide)) (hD_dom mD hmD)) hmD
  have hsz0_2 := (hvp.sameSize 0 (mkBvZSCfg_lt (by decide))).symm
  have hsz1_2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (mkBvZSCfg_lt (by decide)), hsz1]
  have hdj01_2 : m0_2.inter m1_2 = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
    obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp hp.1
    obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp hp.2
    rw [bvHdrBytes_length] at hj
    exact hvp.valid₂.disjoint 0 (mkBvZSCfg_lt (by decide)) 1 (mkBvZSCfg_lt (by decide)) (by decide)
      p
      ⟨i, by omega, hi_eq⟩ ⟨j, by omega, hj_eq⟩
  have hdj01D_2 : (m0_2.union m1_2).inter mD_2 = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hp
    have hin2 := zsShiftRegMem_mem_inRegion hvp (mkBvZSCfg_lt (by decide)) mD hp.2
    have hm12 := ExtHashMap.mem_iff_isSome_getElem?.mp hp.1
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hm12
    cases h1 : m1_2[p]? with
    | some _ =>
      obtain ⟨j, hj, hj_eq⟩ :=
          (mem_At_iff _ _ _).mp (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1]; rfl))
      rw [bvHdrBytes_length] at hj
      exact hvp.valid₂.disjoint 1 (mkBvZSCfg_lt (by decide)) 2 (mkBvZSCfg_lt (by decide)) (by
        decide) p
        ⟨j, by omega, hj_eq⟩ hin2
    | none =>
      rw [h1, Option.none_or] at hm12
      obtain ⟨i, hi, hi_eq⟩ := (mem_At_iff _ _ _).mp (ExtHashMap.mem_iff_isSome_getElem?.mpr hm12)
      exact hvp.valid₂.disjoint 0 (mkBvZSCfg_lt (by decide)) 2 (mkBvZSCfg_lt (by decide)) (by
        decide) p
        ⟨i, by omega, hi_eq⟩ hin2
  have hunion_eq : (m0_2.union m1_2).union mD_2 = m₂ := by
    have hsub_all := zs_subMem_union (zs_subMem_union hsub0_2 hsub_h2) hsubD_2
    apply ExtHashMap.ext_getElem?; intro p
    cases h_lhs : ((m0_2.union m1_2).union mD_2)[p]? with
    | some b => exact (hsub_all p b h_lhs).symm
    | none =>
      cases h_rhs : m₂[p]? with
      | none => rfl
      | some b =>
        exfalso
        obtain ⟨r, hr, o, ho2, rfl⟩ := hm.dom₂ p (by rw [ExtHashMap.get?_eq_getElem?, h_rhs]; rfl)
        have hszr := hvp.sameSize r hr
        have ho1 : o < ρ₁.size r := by omega
        have hm1_is : (m₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = true := by
          rw [hm.mappedEq r hr o ho1, ExtHashMap.get?_eq_getElem?, h_rhs]; rfl
        have hmem1 : ρ₁.base r + BitVec.ofNat 64 o ∈ m₁ :=
          ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa [ExtHashMap.get?_eq_getElem?] using
            hm1_is)
        rw [← hu_all, ← hu01] at hmem1
        have h1m := ExtHashMap.mem_iff_isSome_getElem?.mp hmem1
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.union_eq,
          ExtHashMap.getElem?_union] at h1m
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        rcases hr3 with rfl | rfl | rfl
        · have hm0_is : (progBytes.At (ρ₁.base 0))[ρ₁.base 0 + BitVec.ofNat 64 o]? ≠ none := by
            intro hnone
            rw [hnone] at h1m
            cases h1h : m1h[ρ₁.base 0 + BitVec.ofNat 64 o]? with
            | some _ =>
              have h1b := (bvHdrMem_iff_bytes _ _ _).mp hm1h
              dsimp only [bytes] at h1b; rw [← h1b] at h1h
              obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp
                (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1h]; rfl))
              rw [bvHdrBytes_length] at hj
              exact hvp.valid₁.disjoint 0 (mkBvZSCfg_lt (by decide)) 1 (mkBvZSCfg_lt (by decide))
                (by decide) _ ⟨o, ho1, rfl⟩ ⟨j, by omega, hj_eq⟩
            | none =>
              rw [h1h, Option.none_or, Option.or_none] at h1m
              exact hvp.valid₁.disjoint 0 (mkBvZSCfg_lt (by decide)) 2 (mkBvZSCfg_lt (by decide))
                (by decide) _ ⟨o, ho1,
                  rfl⟩ (hD_dom mD hmD _ (ExtHashMap.mem_iff_isSome_getElem?.mpr h1m))
          obtain ⟨i, hi, hieq⟩ := (mem_At_iff _ _ _).mp
            (ExtHashMap.mem_iff_isSome_getElem?.mpr (Option.isSome_iff_ne_none.mpr hm0_is))
          have hi_o : i = o :=
            (hvp.valid₁.add_ofNat_inj (mkBvZSCfg_lt (by decide)) (by omega) (by omega) hieq).symm
          subst hi_o
          have hmem_02 : ρ₂.base 0 + BitVec.ofNat 64 i ∈ m0_2 :=
            (mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩
          have hsome := ExtHashMap.mem_iff_isSome_getElem?.mp hmem_02
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.union_eq,
            ExtHashMap.getElem?_union, hv] at h_lhs
          cases m1_2[ρ₂.base 0 + BitVec.ofNat 64 i]? <;>
            cases mD_2[ρ₂.base 0 + BitVec.ofNat 64 i]? <;> simp at h_lhs
        · have hmem_12 : ρ₂.base 1 + BitVec.ofNat 64 o ∈ m1_2 :=
            (mem_At_iff _ _ _).mpr ⟨o, by rw [bvHdrBytes_length]; omega, rfl⟩
          obtain ⟨v, hv⟩ :=
              Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp hmem_12)
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.union_eq,
            ExtHashMap.getElem?_union, hv] at h_lhs
          cases m0_2[ρ₂.base 1 + BitVec.ofNat 64 o]? <;>
            cases mD_2[ρ₂.base 1 + BitVec.ofNat 64 o]? <;> simp at h_lhs
        · have hmD_is : (mD[ρ₁.base 2 + BitVec.ofNat 64 o]?).isSome = true := by
            cases hd : mD[ρ₁.base 2 + BitVec.ofNat 64 o]? with
            | some _ => rfl
            | none =>
              rw [hd, Option.none_or] at h1m
              cases h1h : m1h[ρ₁.base 2 + BitVec.ofNat 64 o]? with
              | some _ =>
                have h1b := (bvHdrMem_iff_bytes _ _ _).mp hm1h
                dsimp only [bytes] at h1b; rw [← h1b] at h1h
                obtain ⟨j, hj, hj_eq⟩ := (mem_At_iff _ _ _).mp
                  (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1h]; rfl))
                rw [bvHdrBytes_length] at hj
                exact False.elim (hvp.valid₁.disjoint 1 (mkBvZSCfg_lt (by decide)) 2
                  (mkBvZSCfg_lt (by decide)) (by decide) _ ⟨j, by omega, hj_eq⟩ ⟨o, ho1, rfl⟩)
              | none =>
                rw [h1h, Option.none_or] at h1m
                obtain ⟨i, hi, hi_eq⟩ :=
                    (mem_At_iff _ _ _).mp (ExtHashMap.mem_iff_isSome_getElem?.mpr h1m)
                exact False.elim (hvp.valid₁.disjoint 0 (mkBvZSCfg_lt (by decide)) 2
                  (mkBvZSCfg_lt (by decide)) (by decide) _ ⟨i, by omega, hi_eq⟩ ⟨o, ho1, rfl⟩)
          have hsh := zsShiftRegMem_getElem?_in (r := 2) hvp (mkBvZSCfg_lt (by decide)) (s :=
              mD) ho1
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hmD_is
          rw [hv] at hsh
          rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hsh] at h_lhs
          cases (m0_2.union m1_2)[ρ₂.base 2 + BitVec.ofNat 64 o]? <;> simp at h_lhs
  exact sep_iff.mpr ⟨m0_2.union m1_2, mD_2, hunion_eq, hdj01D_2,
    sep_iff.mpr ⟨m0_2, m1_2, rfl, hdj01_2, rfl, (bvHdrMem_iff_bytes _ _ _).mpr rfl⟩, hD2⟩

theorem zs_bv_blast_transfer {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (mkBvZSCfg mc) ρ₁ ρ₂ m₁ m₂)
    {cfg₁ : BVWorkspaceCfg} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr₁ : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)} {k : Nat}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hc1_wb : cfg₁.work_base + 128#64 = ρ₁.base 2) (hc1_av : 128 ≤ cfg₁.avail)
    (hc1_le : cfg₁.avail - 128 ≤ ρ₁.size 2)
    (hinv1 : BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁ g
      ab so aw ht lp k)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab so aw ht lp) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂ g
      ab so aw ht lp k ∧
    (bytes (ρ₂.base 0) progBytes ⋆ bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂ ab so aw ht lp) m₂ := by
  intro δ₀ δ₁ δ₂ cfg₂ hdr₂
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (mkBvZSCfg_lt (by decide))).symm
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (mkBvZSCfg_lt (by decide))).symm
  have hok1 := hinv1.ws_ok; have htot := hok1.total_eq
  have hfit1_2 := hvp.valid₁.fits 2 (mkBvZSCfg_lt (by decide))
  have hfit2_2 := hvp.valid₂.fits 2 (mkBvZSCfg_lt (by decide))
  have hfit2_0 := hvp.valid₂.fits 0 (mkBvZSCfg_lt (by decide))
  have hc2_wb : cfg₂.work_base + 128#64 = ρ₂.base 2 := by
    dsimp only [cfg₂, relocateBVWorkspaceCfg]
    rw [bv64_add_right_comm, hc1_wb, Placement.base_add_delta]
  have hc2_wb_nat : (cfg₂.work_base + 128#64).toNat = (ρ₂.base 2).toNat :=
    congrArg BitVec.toNat hc2_wb
  have hok2 : BVWorkspaceOkGen false cfg₂ hdr₂ ab so aw ht lp := {
    fit := ⟨hc1_av, by
      rw [show (cfg₂.work_base + 128).toNat = (cfg₂.work_base + 128#64).toNat from rfl, hc2_wb_nat]
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; omega⟩
    hdr_wb := trivial
    hdr_we := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_we, bv64_add_right_comm]
    hdr_ab := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_ab, bv64_add_right_comm]
    hdr_so := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
      rw [hok1.hdr_so, bv64_add_right_comm]
    hdr_aig := by dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_aig]
    hdr_ht := by dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_ht]
    hdr_lits := by
      dsimp only [hdr₂, relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1.hdr_lits]
    hdr_nv := hok1.hdr_nv, hdr_nn := hok1.hdr_nn, hdr_acap := hok1.hdr_acap,
    hdr_htmask := hok1.hdr_htmask, hdr_lcap := hok1.hdr_lcap,
    atom_align := hok1.atom_align, slice_align := hok1.slice_align,
    aig_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.aig_ptr_eq, bv64_add_right_comm]
    ht_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.ht_ptr_eq, bv64_add_right_comm]
    lits_ptr_eq := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1.lits_ptr_eq, bv64_add_right_comm]
    lits_fit := hok1.lits_fit, total_eq := htot,
    nv_lt := hok1.nv_lt, nn_lt := hok1.nn_lt, acap_lt := hok1.acap_lt,
    ht_pos := hok1.ht_pos, ht_lt := hok1.ht_lt, ht_mask_lt := hok1.ht_mask_lt,
    lcap_lt := hok1.lcap_lt, ab_len := hok1.ab_len, so_len := hok1.so_len,
    aig_len_eq := hok1.aig_len_eq, ht_len := hok1.ht_len, lits_len := hok1.lits_len }
  have hinv2 : BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂ g
      ab so aw ht lp k := {
    ws_ok := hok2, parsed := hinv1.parsed,
    prog_ptr_eq := by
      dsimp only [hdr₂, relocateBVHdr]; rw [hinv1.prog_ptr_eq, Placement.base_add_delta]
    prog_fit := by omega
    nv_eq := hinv1.nv_eq, nn_eq := hinv1.nn_eq, nc_eq := hinv1.nc_eq,
    root_eq := hinv1.root_eq, lits_le_cap := hinv1.lits_le_cap,
    aig_inv := { hinv1.aig_inv with },
    atoms_eq := hinv1.atoms_eq, atom_bases_eq := hinv1.atom_bases_eq,
    k_le := hinv1.k_le, prefix_ok := hinv1.prefix_ok }
  refine ⟨hinv2, ?_⟩
  let D : BVWorkspaceCfg → Mem 64 → Prop := fun c =>
    array (t := i32) (c.work_base + 128) ab ⋆
    (region (c.work_base + BitVec.ofNat 64 (128 + 4 * c.n_vars)) (c.atom_bytes - 4 * c.n_vars) ⋆
    (array (t := i32) (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes)) so ⋆
    (region (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes + 4 * c.n_nodes))
      (c.slice_bytes - 4 * c.n_nodes) ⋆
    (array64 c.aig_ptr aw ⋆
    (array (t := i32) c.ht_ptr ht ⋆
    (array (t := i32) c.lits_ptr lp ⋆
    region (c.lits_ptr + BitVec.ofNat 64 (4 * c.lits_cap)) (c.lits_bytes - 4 * c.lits_cap)))))))
  have hm1_d : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D cfg₁) m₁ := by
    unfold bvBlastMemAt at hm1; dsimp only [D]; simp only [sep_assoc] at hm1 ⊢; exact hm1
  have hbytes32 : i32.bytes = 4 := rfl
  have haa := hok1.atom_align; have hsa := hok1.slice_align; have hla := hok1.lits_fit
  have hab_l := hok1.ab_len; have hso_l := hok1.so_len; have haw_l := hok1.aig_len_eq
  have hht_l := hok1.ht_len; have hlp_l := hok1.lits_len
  have htr := zs_bv_3region_transfer hmc hvp hsz1 hm hp_len
    (D₁ := D cfg₁) (D₂ := D cfg₂)
    (fun mD hmD => by
      have hwb1 : cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars) =
          ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg₁.n_vars) := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb2 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes) =
          ρ₁.base 2 + BitVec.ofNat 64 cfg₁.atom_bytes := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb3 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes) =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + 4 * cfg₁.n_nodes) := by
        rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have hwb4 : cfg₁.aig_ptr =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
        rw [hok1.aig_ptr_eq, ← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have hwb5 : cfg₁.ht_ptr =
          ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap) := by
        rw [hok1.ht_ptr_eq, hwb4, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb6 : cfg₁.lits_ptr = ρ₁.base 2 + BitVec.ofNat 64
          (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots) := by
        rw [hok1.lits_ptr_eq, hwb5, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hwb7 : cfg₁.lits_ptr + BitVec.ofNat 64 (4 * cfg₁.lits_cap) = ρ₁.base 2 + BitVec.ofNat 64
          (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
            4 * cfg₁.lits_cap) := by
        rw [hwb6, BitVec.add_assoc, ← BitVec.ofNat_add]
      dsimp only [D] at hmD; simp only [sep_iff] at hmD
      rcases hmD with ⟨m_ab, _, rfl, _, hm_ab, m_ap, _, rfl, _, hm_ap,
        m_so, _, rfl, _, hm_so, m_sp, _, rfl, _, hm_sp,
        m_aw, _, rfl, _, hm_aw, m_ht, _, rfl, _, hm_ht,
        m_lp, m_lpad, rfl, _, hm_lp, hm_lpad⟩
      intro p hp; simp only [union_eq, mem_union_iff] at hp
      rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
      · exact array_subset_inRegion (t := i32) ⟨0, by rw [hbytes32, hab_l]; omega, by simp [hc1_wb]⟩
          (by rw [hbytes32, hab_l]; omega) hm_ab p hp
      · exact region_subset_inRegion ⟨4 * cfg₁.n_vars, by omega, hwb1⟩ hm_ap p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes, by rw [hbytes32, hso_l]; omega, hwb2⟩
          (by rw [hbytes32, hso_l]; omega) hm_so p hp
      · exact region_subset_inRegion ⟨cfg₁.atom_bytes + 4 * cfg₁.n_nodes, by omega, hwb3⟩ hm_sp p hp
      · exact array64_subset_inRegion
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, by rw [haw_l]; omega, hwb4⟩
          (by rw [haw_l]; omega) hm_aw p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap,
            by rw [hbytes32, hht_l]; omega, hwb5⟩
          (by rw [hbytes32, hht_l]; omega) hm_ht p hp
      · exact array_subset_inRegion (t := i32)
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots,
            by rw [hbytes32, hlp_l]; omega, hwb6⟩ (by rw [hbytes32, hlp_l]; omega) hm_lp p hp
      · exact region_subset_inRegion
          ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
            4 * cfg₁.lits_cap, by omega, hwb7⟩ hm_lpad p hp)
    (fun b₁ b₂ hsh hb1 => by
      dsimp only [D] at hb1 ⊢
      have hd1 := MemShift.sep hsh
        (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hab_l]; omega))
        (fun _ _ h => MemShift.sep h
          (fun _ _ h => h.region (by omega))
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hso_l]; omega))
            (fun _ _ h => MemShift.sep h
              (fun _ _ h => h.region (by omega))
              (fun _ _ h => MemShift.sep h
                (fun _ _ h => h.array64 (by rw [haw_l]; omega))
                (fun _ _ h => MemShift.sep h
                  (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hht_l]; omega))
                  (fun _ _ h => MemShift.sep h
                    (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hlp_l]; omega))
                    (fun _ _ h => h.region (by omega)))))))) hb1
      simpa only [cfg₂, relocateBVWorkspaceCfg, bv64_add_right_comm] using hd1)
    hm1_d
  unfold bvBlastMemAt; dsimp only [D] at htr; simp only [sep_assoc] at htr ⊢; exact htr

theorem zs_bv_coiBytes_transfer {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (mkBvZSCfg mc) ρ₁ ρ₂ m₁ m₂)
    {progBytes preBs marks tailBs : List UInt8} {aigUsed : List (BitVec 64)}
    {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hpre_len : preBs.length = aigPtr₁.toNat - (ρ₁.base 2).toNat)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (htail_len : tailBs.length = (ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      bytes (ρ₁.base 2) preBs ⋆ array64 aigPtr₁ aigUsed ⋆
      bytes marksPtr₁ marks ⋆ bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
      bytes (ρ₂.base 2) preBs ⋆ array64 (aigPtr₁ + δ₂) aigUsed ⋆
      bytes (marksPtr₁ + δ₂) marks ⋆
      bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs) m₂ := by
  intro δ₀ δ₁ δ₂ hdr₂
  have hfit1_2 := hvp.valid₁.fits 2 (mkBvZSCfg_lt (by decide))
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have haig1_eq : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  let oM := oA + 8 * aigUsed.length
  have hmptr1_eq : marksPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := by
    rw [hmptr, haig1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hmptr1_toNat : marksPtr₁.toNat = (ρ₁.base 2).toNat + oM := by
    rw [hmptr1_eq]; exact hvp.valid₁.add_ofNat_toNat (mkBvZSCfg_lt (by decide)) (by omega)
  let oT := oM + marks.length
  have htail1_eq : marksPtr₁ + BitVec.ofNat 64 marks.length = ρ₁.base 2 + BitVec.ofNat 64 oT := by
    rw [hmptr1_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  let D : BitVec 64 → Mem 64 → Prop := fun off =>
    bytes (ρ₁.base 2 + off) preBs ⋆
    (array64 (aigPtr₁ + off) aigUsed ⋆
    (bytes (marksPtr₁ + off) marks ⋆
    bytes ((marksPtr₁ + off) + BitVec.ofNat 64 marks.length) tailBs))
  have hm1_d : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ D 0#64) m₁ := by
    dsimp only [D]; simp only [BitVec.add_zero, sep_assoc] at hm1 ⊢; exact hm1
  have htr := zs_bv_3region_transfer hmc hvp hsz1 hm hp_len (D₁ := D 0#64) (D₂ := D δ₂)
    (fun mD hmD => by
      dsimp only [D] at hmD; simp only [BitVec.add_zero, sep_iff] at hmD
      rcases hmD with ⟨_, _, rfl, _, hm_pre, _, _, rfl, _, hm_aig, _, _, rfl, _, hm_mk, hm_tl⟩
      intro p hp; simp only [union_eq, mem_union_iff] at hp
      rcases hp with hp | hp | hp | hp
      · exact bytes_subset_inRegion ⟨0, by omega, by simp⟩ hm_pre p hp
      · exact array64_subset_inRegion ⟨oA, by omega, haig1_eq⟩ (by omega) hm_aig p hp
      · exact bytes_subset_inRegion ⟨oM, by omega, hmptr1_eq⟩ hm_mk p hp
      · exact bytes_subset_inRegion ⟨oT, by omega, htail1_eq⟩ hm_tl p hp)
    (fun b₁ b₂ hsh hb1 => by
      dsimp only [D] at hb1 ⊢; simp only [BitVec.add_zero] at hb1
      have hd1 := MemShift.sep hsh
        (fun _ _ h => h.bytes_shift (by omega))
        (fun _ _ h => MemShift.sep h
          (fun _ _ h => h.array64 (by omega))
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.bytes_shift (by omega))
            (fun _ _ h => h.bytes_shift (by omega)))) hb1
      simpa only [bv64_add_right_comm] using hd1)
    hm1_d
  dsimp only [D] at htr
  rw [Placement.base_add_delta] at htr
  simp only [sep_assoc] at htr ⊢; exact htr

theorem zs_bv_coi_transfer {mc : ZSCellKind} (hmc : mc = .optPtr 2 ∨ mc = .ptr 2 true)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (mkBvZSCfg mc) ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (mkBvZSCfg mc) ρ₁ ρ₂ m₁ m₂)
    {progBytes marks : List UInt8} {aigUsed : List (BitVec 64)}
    {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
        hdr₁ aigUsed marks) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    (bytes (ρ₂.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₂.base 1) (ρ₂.base 2) (aigPtr₁ + δ₂) (marksPtr₁ + δ₂) (ρ₂.size 2)
        hdr₂ aigUsed marks) m₂ := by
  intro δ₀ δ₁ δ₂ hdr₂
  unfold bvCoiMemDataAt at hm1 ⊢
  have hfit1_2 := hvp.valid₁.fits 2 (mkBvZSCfg_lt (by decide))
  have hfit2_2 := hvp.valid₂.fits 2 (mkBvZSCfg_lt (by decide))
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (mkBvZSCfg_lt (by decide))).symm
  have hm1_r1 : (region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆
        bytes marksPtr₁ marks ⋆
        region (marksPtr₁ + BitVec.ofNat 64 marks.length)
          ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)))) m₁ := by
    fperm hm1
  obtain ⟨preBs, hpre_len, hm1_r2⟩ := region_sep_elim hm1_r1
  have hm1_r3 : (region (marksPtr₁ + BitVec.ofNat 64 marks.length)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) preBs ⋆
        array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks)) m₁ := by
    dsimp only [bytes] at hm1_r2 ⊢; fperm hm1_r2
  obtain ⟨tailBs, htail_len, hm1_r4⟩ := region_sep_elim hm1_r3
  have htr := zs_bv_coiBytes_transfer (hdr₁ := hdr₁) hmc hvp hsz1 hm hp_len hpre_len haig_ge
    hmptr htail_len haig_end (by dsimp only [bytes] at hm1_r4 ⊢; fperm hm1_r4)
  dsimp only at htr
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have haig2_tn : (aigPtr₁ + δ₂).toNat = (ρ₂.base 2).toNat + oA := by
    have ha1 : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [ha1, zs_bv64_shift_add]
    exact hvp.valid₂.add_ofNat_toNat (mkBvZSCfg_lt (by decide)) (by omega)
  let oM := oA + 8 * aigUsed.length
  have hmptr1_tn : marksPtr₁.toNat = (ρ₁.base 2).toNat + oM := by
    have ha1 : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmptr, ha1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hvp.valid₁.add_ofNat_toNat (mkBvZSCfg_lt (by decide)) (by omega)
  have hmptr2_tn : (marksPtr₁ + δ₂).toNat = (ρ₂.base 2).toNat + oM := by
    have ha1 : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmptr, ha1, BitVec.add_assoc (ρ₁.base 2), ← BitVec.ofNat_add, zs_bv64_shift_add]
    exact hvp.valid₂.add_ofNat_toNat (mkBvZSCfg_lt (by decide)) (by omega)
  have hpre_eq : preBs.length = (aigPtr₁ + δ₂).toNat - (ρ₂.base 2).toNat := by omega
  have htail_eq : tailBs.length =
      (ρ₂.base 2).toNat + ρ₂.size 2 - ((marksPtr₁ + δ₂).toNat + marks.length) := by omega
  have htr1 : (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
      region (ρ₂.base 2) preBs.length ⋆ array64 (aigPtr₁ + δ₂) aigUsed ⋆
      bytes (marksPtr₁ + δ₂) marks ⋆
      region ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs.length) m₂ := by
    have hA : (bytes (ρ₂.base 2) preBs ⋆ (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
        array64 (aigPtr₁ + δ₂) aigUsed ⋆ bytes (marksPtr₁ + δ₂) marks ⋆
        bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs)) m₂ := by fperm htr
    have hB := sep_mono (P' := region (ρ₂.base 2) preBs.length)
      (fun _ h => ⟨preBs, rfl, h.symm⟩) hA
    have hC : (bytes ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs ⋆
        (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂ ⋆
          region (ρ₂.base 2) preBs.length ⋆ array64 (aigPtr₁ + δ₂) aigUsed ⋆
          bytes (marksPtr₁ + δ₂) marks)) m₂ := by fperm hB
    have hD := sep_mono
      (P' := region ((marksPtr₁ + δ₂) + BitVec.ofNat 64 marks.length) tailBs.length)
      (fun _ h => ⟨tailBs, rfl, h.symm⟩) hC
    fperm hD
  rw [hpre_eq, htail_eq] at htr1; fperm htr1

theorem zs_bv_upgrade_marksPtr {ρ₁ ρ₂ : Placement}
    (hvp_pre : ZSValidPair bvPreMarkZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel bvPreMarkZSCfg ρ₁ ρ₂ m₁ m₂)
    {oM : Nat} (hoM : oM ≤ ρ₁.size 2)
    (hs1 : storeOk m₁ i64 (ρ₁.base 1 + 64#64)) (hs2 : storeOk m₂ i64 (ρ₂.base 1 + 64#64)) :
    ZSMemRel bvPostMarkZSCfg ρ₁ ρ₂
      (storeMem m₁ i64 (ρ₁.base 1 + 64#64) (ρ₁.base 2 + BitVec.ofNat 64 oM))
      (storeMem m₂ i64 (ρ₂.base 1 + 64#64) (ρ₂.base 2 + BitVec.ofNat 64 oM)) := by
  have hchk : zsCheckStoreAddrHdr bvPreMarkZSCfg i64 (.optPtr 2) (.hdr 1 64 64 0) = true := by
    t_kernel_rfl
  have ha_rel : ZSValRel bvPreMarkZSCfg ρ₁ ρ₂ (.hdr 1 64 64 0) i64
      (ρ₁.base 1 + 64#64) (ρ₂.base 1 + 64#64) :=
    ⟨by decide, 64, Nat.le_refl _, Nat.le_refl _, by simp, by omega, rfl, rfl⟩
  have hv_rel : ZSValRel bvPreMarkZSCfg ρ₁ ρ₂ (.optPtr 2) i64
      (ρ₁.base 2 + BitVec.ofNat 64 oM) (ρ₂.base 2 + BitVec.ofNat 64 oM) :=
    ⟨by decide, Or.inr ⟨oM, hoM, rfl, rfl⟩⟩
  obtain ⟨i1, hi1⟩ := hs1; obtain ⟨i2, hi2⟩ := hs2
  have hm_pre' := zs_store_reloc_hdr_sound hvp_pre hm hchk hv_rel ha_rel hi1 hi2
  refine ⟨hm_pre'.dom₁, hm_pre'.dom₂, hm_pre'.mappedEq, ?_, ?_, ?_, ?_⟩
  · intro r hr off hoff hsc
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · exact hm_pre'.scalarBytes 0 (by decide) off hoff rfl
    · have h80 := (zs_bvHdr_isScalarByte (Or.inr rfl) off (by omega)).mp hsc
      exact hm_pre'.scalarBytes 1 (by decide) off hoff
        ((zs_bvHdr_isScalarByte (Or.inl rfl) off (by omega)).mpr h80)
    · exact hm_pre'.scalarBytes 2 (by decide) off hoff rfl
  · intro r hr sd hsd q hqne v₁ v₂ hl1 hl2
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · cases hsd
      by_cases hq8 : q = 8
      · subst hq8
        have hld1 := zs_loadVal_storeMem_self_i64 (m := m₁) (a := ρ₁.base 1 + 64#64)
          (v := ρ₁.base 2 + BitVec.ofNat 64 oM)
        have hld2 := zs_loadVal_storeMem_self_i64 (m := m₂) (a := ρ₂.base 1 + 64#64)
          (v := ρ₂.base 2 + BitVec.ofNat 64 oM)
        have hv1 : v₁ = ρ₁.base 2 + BitVec.ofNat 64 oM := Option.some.inj (hl1.symm.trans hld1)
        have hv2 : v₂ = ρ₂.base 2 + BitVec.ofNat 64 oM := Option.some.inj (hl2.symm.trans hld2)
        subst hv1; subst hv2
        rw [zs_bvHdr_slotKind_val]; exact ⟨by decide, oM, Nat.zero_le _, hoM, rfl, rfl⟩
      · have hsk_eq : (zsBvHdrDesc (.ptr 2 true)).slotKind q =
            (zsBvHdrDesc (.optPtr 2)).slotKind q := by
          rw [zs_bvHdr_slotKind_val, zs_bvHdr_slotKind_val]
          have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 9 ∨
              10 ≤ q := by
            omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hq10
          all_goals try rfl
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq10; rfl
        have hvr := hm_pre'.ptrSlots 1 (by decide) (zsBvHdrDesc (.optPtr 2)) rfl q
          (by rw [← hsk_eq]; exact hqne) v₁ v₂ hl1 hl2
        rw [hsk_eq]; exact hvr
    · cases hsd
  · intro r hr sd hsd fr hfr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl <;> (try cases hsd); cases hfr
  · intro r hr sd hsd fr hfr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl <;> (try cases hsd); cases hfr

/-! ## 2. Zero-Slack Phase Steps
(`bv_init_workspace`, `bv_eval_program`, `bv_coi_mark`, `bv_dimacs_write`) -/

private theorem zs_bv_init_hdr_reloc {ρ₁ ρ₂ : Placement}
    {progBytes : List UInt8} {avail : Nat}
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    (hav1 : avail = 128 + ρ₁.size 2)
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {cfg₁ cfg₂ : BVWorkspaceCfg} {hdr₁ hdr₂ : BVHdrState}
    {ab₁ so₁ ab₂ so₂ : List (BitVec 32)} {aw₁ aw₂ : List (BitVec 64)}
    {ht₁ lp₁ ht₂ lp₂ : List (BitVec 32)}
    (hc1_wb : cfg₁.work_base = ρ₁.base 1) (hc1_av : cfg₁.avail = avail)
    (hhwb1 : hdr₁.work_base = ρ₁.base 1) (hoom1 : hdr₁.oom = 0#32)
    (hinv1 : BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁
      ⟨countAtoms progBytes cfg₁.n_vars - 1, #[]⟩ ab₁ so₁ aw₁ ht₁ lp₁ 0)
    (hex1 : bvInitCfgExact progBytes avail cfg₁ hdr₁)
    (hc2_wb : cfg₂.work_base = ρ₂.base 1) (hc2_av : cfg₂.avail = avail)
    (hhwb2 : hdr₂.work_base = ρ₂.base 1) (hoom2 : hdr₂.oom = 0#32)
    (hinv2 : BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂
      ⟨countAtoms progBytes cfg₂.n_vars - 1, #[]⟩ ab₂ so₂ aw₂ ht₂ lp₂ 0)
    (hex2 : bvInitCfgExact progBytes avail cfg₂ hdr₂) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    hdr₂ = relocateBVHdr hdr₁ δ₀ δ₁ δ₂ ∧
    cfg₂ = relocateBVWorkspaceCfg cfg₁ δ₂ ∧
    ZSBvHdrPtrsValid (.optPtr 2) ρ₁ hdr₁ := by
  intro δ₀ δ₁ δ₂
  have hok1 := hinv1.ws_ok; have hok2 := hinv2.ws_ok
  have hadd128 : ∀ (w : BitVec 64) (n : Nat),
      w + BitVec.ofNat 64 (128 + n) = (w + 128#64) + BitVec.ofNat 64 n := fun w n => by
    rw [show (128#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
  have hnv : cfg₂.n_vars = cfg₁.n_vars := by rw [hinv2.nv_eq, hinv1.nv_eq]
  have hnn : cfg₂.n_nodes = cfg₁.n_nodes := by rw [hinv2.nn_eq, hinv1.nn_eq]
  have ha : cfg₂.atom_bytes = cfg₁.atom_bytes := by rw [hex2.1, hex1.1]
  have hs : cfg₂.slice_bytes = cfg₁.slice_bytes := by rw [hex2.2.1, hex1.2.1]
  have hac : cfg₂.aig_cap = cfg₁.aig_cap := by rw [hex2.2.2.1, hex1.2.2.1]
  have hht : cfg₂.ht_slots = cfg₁.ht_slots := by rw [hex2.2.2.2.1, hex1.2.2.2.1]
  have hlc : cfg₂.lits_cap = cfg₁.lits_cap := by rw [hex2.2.2.2.2.1, hex1.2.2.2.2.1]
  have hlb : cfg₂.lits_bytes = cfg₁.lits_bytes := by rw [hex2.2.2.2.2.2.1, hex1.2.2.2.2.2.1]
  have hδ12 : δ₁ = δ₂ := by
    dsimp only [δ₁, δ₂, Placement.delta]; rw [← hwb1, ← hwb2]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc ρ₂.base 1 + -ρ₁.base 1 = (128#64 + -128#64) + (ρ₂.base 1 + -ρ₁.base 1) := by
          rw [BitVec.add_right_neg, BitVec.zero_add]
      _ = ρ₂.base 1 + 128#64 + (-ρ₁.base 1 + -128#64) := by ac_rfl
  have hcfg : cfg₂ = relocateBVWorkspaceCfg cfg₁ δ₂ := by
    have hwb : ρ₂.base 1 = ρ₁.base 1 + δ₂ := by
      rw [← hδ12]; exact (Placement.base_add_delta ρ₁ ρ₂ 1).symm
    have haig : cfg₂.aig_ptr = cfg₁.aig_ptr + δ₂ := by
      rw [hok2.aig_ptr_eq, hok1.aig_ptr_eq, hc2_wb, hc1_wb, ha, hs, hwb, bv64_add_right_comm]
    have hhtp : cfg₂.ht_ptr = cfg₁.ht_ptr + δ₂ := by
      rw [hok2.ht_ptr_eq, hok1.ht_ptr_eq, haig, hac, bv64_add_right_comm]
    have hlp : cfg₂.lits_ptr = cfg₁.lits_ptr + δ₂ := by
      rw [hok2.lits_ptr_eq, hok1.lits_ptr_eq, hhtp, hht, bv64_add_right_comm]
    cases cfg₁; cases cfg₂; dsimp only [relocateBVWorkspaceCfg] at *
    simp only [hc1_wb, hc2_wb, hc1_av, hc2_av, hnv, hnn, ha, hs, hac, hht, hlc, hlb, hwb,
      haig, hhtp, hlp]
  have hhdr : hdr₂ = relocateBVHdr hdr₁ δ₀ δ₁ δ₂ := by
    obtain ⟨_, _, _, _, _, _, hmp1, hds1, hll1, hdl1⟩ := hex1
    obtain ⟨_, _, _, _, _, _, hmp2, hds2, hll2, hdl2⟩ := hex2
    have hwb : ρ₂.base 1 = ρ₁.base 1 + δ₁ := (Placement.base_add_delta ρ₁ ρ₂ 1).symm
    have hwe : cfg₂.work_base + BitVec.ofNat 64 cfg₂.avail =
        cfg₁.work_base + BitVec.ofNat 64 cfg₁.avail + δ₂ := by
      rw [hcfg]; dsimp only [relocateBVWorkspaceCfg]; rw [bv64_add_right_comm]
    have hpp : ρ₂.base 0 = ρ₁.base 0 + δ₀ := (Placement.base_add_delta ρ₁ ρ₂ 0).symm
    have hab : cfg₂.work_base + 128 = cfg₁.work_base + 128 + δ₂ := by
      rw [hcfg]; dsimp only [relocateBVWorkspaceCfg]; rw [bv64_add_right_comm]
    have hso : cfg₂.work_base + BitVec.ofNat 64 (128 + cfg₂.atom_bytes) =
        cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes) + δ₂ := by
      rw [hcfg]; dsimp only [relocateBVWorkspaceCfg]; rw [bv64_add_right_comm]
    have hna : hdr₂.num_atoms = hdr₁.num_atoms := BitVec.eq_of_toNat_eq (by
      rw [hinv2.aig_inv.num_atoms_eq, hinv1.aig_inv.num_atoms_eq, hnv])
    have hal : hdr₂.aig_len = hdr₁.aig_len := BitVec.eq_of_toNat_eq (by
      rw [hinv2.aig_inv.aig_len_eq, hinv1.aig_inv.aig_len_eq, hnv])
    have hnc : hdr₂.n_cwords = hdr₁.n_cwords := BitVec.eq_of_toNat_eq (by
      rw [hinv2.nc_eq, hinv1.nc_eq])
    have hrt : hdr₂.root_node = hdr₁.root_node := BitVec.eq_of_toNat_eq (by
      rw [hinv2.root_eq, hinv1.root_eq])
    have hnv_h : hdr₂.n_vars = hdr₁.n_vars := BitVec.eq_of_toNat_eq (by
      rw [hok2.hdr_nv, hok1.hdr_nv, hnv])
    have hnn_h : hdr₂.n_nodes = hdr₁.n_nodes := BitVec.eq_of_toNat_eq (by
      rw [hok2.hdr_nn, hok1.hdr_nn, hnn])
    have hac_h : hdr₂.aig_cap = hdr₁.aig_cap := BitVec.eq_of_toNat_eq (by
      rw [hok2.hdr_acap, hok1.hdr_acap, hac])
    have hhm_h : hdr₂.ht_mask = hdr₁.ht_mask := BitVec.eq_of_toNat_eq (by
      rw [hok2.hdr_htmask, hok1.hdr_htmask, hht])
    have hlc_h : hdr₂.lits_cap = hdr₁.lits_cap := BitVec.eq_of_toNat_eq (by
      rw [hok2.hdr_lcap, hok1.hdr_lcap, hlc])
    have haig_h : hdr₂.aig_ptr = hdr₁.aig_ptr + δ₂ := by
      rw [hok2.hdr_aig, hok1.hdr_aig, hcfg]; rfl
    have hht_h : hdr₂.ht_ptr = hdr₁.ht_ptr + δ₂ := by
      rw [hok2.hdr_ht, hok1.hdr_ht, hcfg]; rfl
    have hlp_h : hdr₂.lits_ptr = hdr₁.lits_ptr + δ₂ := by
      rw [hok2.hdr_lits, hok1.hdr_lits, hcfg]; rfl
    have hwe1 := hok1.hdr_we; have hwe2 := hok2.hdr_we
    have hpp1 := hinv1.prog_ptr_eq; have hpp2 := hinv2.prog_ptr_eq
    have hab1 := hok1.hdr_ab; have hab2 := hok2.hdr_ab
    have hso1 := hok1.hdr_so; have hso2 := hok2.hdr_so
    cases hdr₁; cases hdr₂; dsimp only [relocateBVHdr] at *
    simp only [hhwb1, hhwb2, hwb, hwe1, hwe2, hwe, hpp1, hpp2, hpp, haig_h, hht_h,
      hab1, hab2, hab, hso1, hso2, hso, hlp_h, hmp1, hmp2, hds1, hds2, hll1, hll2,
      hdl1, hdl2, hoom1, hoom2, hna, hal, hnc, hrt, hnv_h, hnn_h, hac_h, hhm_h, hlc_h,
      beq_self_eq_true, ↓reduceIte]
  have htot1 := hok1.total_eq
  refine ⟨hhdr, hcfg, ?_⟩
  refine {
    wb := ⟨0, by omega, by rw [hhwb1, BitVec.add_zero]⟩
    we := ⟨ρ₁.size 2, Nat.le_refl _, by
      rw [hok1.hdr_we, hc1_wb, hc1_av, hav1, hadd128, hwb1]⟩
    pp := ⟨0, Nat.zero_le _, by rw [hinv1.prog_ptr_eq, BitVec.add_zero]⟩
    aig := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, by omega, by
      rw [hok1.hdr_aig, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc, hadd128, hwb1]⟩
    ht := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap, by omega, by
      rw [hok1.hdr_ht, hok1.ht_ptr_eq, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc, hadd128, hwb1,
        BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    ab := ⟨0, Nat.zero_le _, by rw [hok1.hdr_ab, hc1_wb, show (128 : BitVec 64) = 128#64 from rfl,
      hwb1, BitVec.add_zero]⟩
    so := ⟨cfg₁.atom_bytes, by omega, by rw [hok1.hdr_so, hc1_wb, hadd128, hwb1]⟩
    lp := ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots, by omega, by
      rw [hok1.hdr_lits, hok1.lits_ptr_eq, hok1.ht_ptr_eq, hok1.aig_ptr_eq, hc1_wb, Nat.add_assoc,
        hadd128, hwb1, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega⟩
    mp := Or.inl ⟨rfl, hex1.2.2.2.2.2.2.1⟩
    ds := Or.inl hex1.2.2.2.2.2.2.2.1 }

theorem zs_bv_init_workspace_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair bvPreMarkZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    (hwb1 : ρ₁.base 1 + 128#64 = ρ₁.base 2) (hwb2 : ρ₂.base 1 + 128#64 = ρ₂.base 2)
    {progBytes workInit : List UInt8}
    (hp_len : progBytes.length = ρ₁.size 0) (hinit_len : workInit.length = 128 + ρ₁.size 2)
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {m₁ m₂ : Mem 64}
    (hm₁ : (bytes (ρ₁.base 0) progBytes ⋆ bytes (ρ₁.base 1) workInit) m₁)
    (hm₂ : (bytes (ρ₂.base 0) progBytes ⋆ bytes (ρ₂.base 1) workInit) m₂) :
    let avail := workInit.length
    ∃ (fuel₁ fuel₂ : Nat) (ret : Bool) (m₁' m₂' : Mem 64),
      interpFn bbCoreModule fuel₁ (Driver.fns[5])
        ⟨ρ₁.base 1, ρ₁.base 1, BitVec.ofNat 64 avail, ρ₁.base 0, ()⟩ m₁ = .ok (ret, ()) m₁' ∧
      interpFn bbCoreModule fuel₂ (Driver.fns[5])
        ⟨ρ₂.base 1, ρ₂.base 1, BitVec.ofNat 64 avail, ρ₂.base 0, ()⟩ m₂ = .ok (ret, ()) m₂' ∧
      (ret = true ↔ bvInitFitsCond progBytes avail) ∧
      (ret = false → m₁' = m₁ ∧ m₂' = m₂) ∧
      (ret = true →
        ZSMemRel bvPreMarkZSCfg ρ₁ ρ₂ m₁' m₂' ∧
        ∃ (cfg₁ : BVWorkspaceCfg) (hdr₁ : BVHdrState)
          (ab₁ so₁ : List (BitVec 32)) (aw₁ : List (BitVec 64)) (ht₁ lp₁ : List (BitVec 32)),
          let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
          let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
          let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
          cfg₁.work_base = ρ₁.base 1 ∧ cfg₁.avail = avail ∧ hdr₁.oom = 0#32 ∧
          cfg₂.work_base = ρ₂.base 1 ∧ cfg₂.avail = avail ∧ hdr₂.oom = 0#32 ∧
          BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁
            ⟨countAtoms progBytes cfg₁.n_vars - 1, #[]⟩ ab₁ so₁ aw₁ ht₁ lp₁ 0 ∧
          BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂
            ⟨countAtoms progBytes cfg₂.n_vars - 1, #[]⟩ ab₁ so₁ aw₁ ht₁ lp₁ 0 ∧
          (bytes (ρ₁.base 0) progBytes ⋆
            bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab₁ so₁ aw₁ ht₁ lp₁) m₁' ∧
          (bytes (ρ₂.base 0) progBytes ⋆
            bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂ ab₁ so₁ aw₁ ht₁ lp₁) m₂') := by
  have hsz0 : ρ₂.size 0 = ρ₁.size 0 := (hvp.sameSize 0 (by decide)).symm
  have hsz1_2 : ρ₂.size 1 = 128 := by rw [← hvp.sameSize 1 (by decide), hsz1]
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (by decide)).symm
  have hfit1_0 := hvp.valid₁.fits 0 (by decide); have hfit1_1 := hvp.valid₁.fits 1 (by decide)
  have hfit1_2 := hvp.valid₁.fits 2 (by decide)
  have hfit2_0 := hvp.valid₂.fits 0 (by decide); have hfit2_1 := hvp.valid₂.fits 1 (by decide)
  have hfit2_2 := hvp.valid₂.fits 2 (by decide)
  obtain ⟨f₁, ret₁, m₁', hr₁, hiff₁, hnf₁, hok₁⟩ := bv_init_workspace_sub_bytes hp (by omega)
    (by
      have hw : (ρ₁.base 2).toNat = (ρ₁.base 1).toNat + 128 := by
        rw [← hwb1, bv64_add_ofNat_toNat_local (by omega)]
      omega)
    hwb1 hinit_len hm₁
  obtain ⟨f₂, ret₂, m₂', hr₂, hiff₂, hnf₂, hok₂⟩ := bv_init_workspace_sub_bytes hp (by omega)
    (by
      have hw : (ρ₂.base 2).toNat = (ρ₂.base 1).toNat + 128 := by
        rw [← hwb2, bv64_add_ofNat_toNat_local (by omega)]
      omega)
    hwb2 hinit_len hm₂
  rw [← hinit_len] at hr₁ hr₂ hiff₁ hok₁ hiff₂ hok₂
  have hret_eq : ret₁ = ret₂ := by
    cases ret₁ <;> cases ret₂
    · rfl
    · exact False.elim (by have := hiff₂.mp rfl; exact absurd this (fun h => by cases hiff₁.mpr h))
    · exact False.elim (by have := hiff₁.mp rfl; exact absurd this (fun h => by cases hiff₂.mpr h))
    · rfl
  subst hret_eq
  refine ⟨f₁, f₂, ret₁, m₁', m₂', hr₁, hr₂, hiff₁, fun hf => ⟨hnf₁ hf, hnf₂ hf⟩, fun ht => ?_⟩
  obtain ⟨cfg₁, hdr₁, ab₁, so₁, aw₁, ht₁, lp₁, hc1_wb, hc1_av, hhwb1, hoom1, hinv1, hbl1,
    h128_1, hex1, hm_out1⟩ := hok₁ ht
  obtain ⟨cfg₂, hdr₂, ab₂, so₂, aw₂, ht₂, lp₂, hc2_wb, hc2_av, hhwb2, hoom2, hinv2, _, _, hex2,
    hm_out2⟩ := hok₂ ht
  obtain ⟨hhdr_eq, hcfg_eq, hptrs⟩ := zs_bv_init_hdr_reloc hwb1 hwb2 hinit_len
    hc1_wb hc1_av hhwb1 hoom1 hinv1 hex1 hc2_wb hc2_av hhwb2 hoom2 hinv2 hex2
  let outBs := bvInitOutDataBytes progBytes workInit.length workInit
  have hout_len : outBs.length = ρ₁.size 2 := by
    rcases hex1 with ⟨ha, hs, hac, hht, hlc, hlb, _⟩
    have hbytes32 : i32.bytes = 4 := rfl
    have hab_l : (bvInitAtomBases progBytes (u32At progBytes 2)).length = u32At progBytes 2 := by
      simp [bvInitAtomBases]
    have hht_l : (List.replicate (bvInitHtSlotsLoop (workInit.length -
        (128 + align8 (4 * u32At progBytes 2) + align8 (4 * u32At progBytes 3))) 1) 0#32).length =
        cfg₁.ht_slots := by rw [List.length_replicate, hht]
    have htot := hinv1.ws_ok.total_eq
    have haa := hinv1.ws_ok.atom_align; have hsa := hinv1.ws_ok.slice_align
    have hlf := hinv1.ws_ok.lits_fit; have hnv := hinv1.nv_eq; have hnn := hinv1.nn_eq
    unfold outBs bvInitOutDataBytes; dsimp only
    simp only [List.length_append, bytesOf_length, List.length_take, List.length_drop, hbytes32,
      hab_l, hht_l]
    rw [ha, hs, hac, hlb, hc1_av] at htot; omega
  have hm_rel : ZSMemRel bvPreMarkZSCfg ρ₁ ρ₂ m₁' m₂' :=
    zs_bv_mk_3region (Or.inl rfl) hvp hsz1 hp_len hout_len hptrs hm_out1 (hhdr_eq ▸ hm_out2)
  have ⟨hinv2_tr, hbl2_tr⟩ := zs_bv_blast_transfer (Or.inl rfl) hvp hsz1 hm_rel (by omega)
    (by rw [hc1_wb, hwb1]) (by rw [hc1_av]; exact h128_1) (by rw [hc1_av]; omega) hinv1 hbl1
  exact ⟨hm_rel, cfg₁, hdr₁, ab₁, so₁, aw₁, ht₁, lp₁, hc1_wb, hc1_av, hoom1,
    by rw [← hcfg_eq]; exact hc2_wb, hc1_av, hoom1, hinv1, hinv2_tr, hbl1, hbl2_tr⟩

theorem zs_bv_eval_program_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair bvPreMarkZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel bvPreMarkZSCfg ρ₁ ρ₂ m₁ m₂)
    {cfg₁ : BVWorkspaceCfg} {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat} {nodes : BinTree ProgNode}
    {prog : BVLogicalExpr} {hdr₁ : BVHdrState} {g : Aig}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hc1_wb : cfg₁.work_base + 128#64 = ρ₁.base 2) (hc1_av : 128 ≤ cfg₁.avail)
    (hc1_le : cfg₁.avail - 128 ≤ ρ₁.size 2) (hoom1 : hdr₁.oom = 0#32)
    (hinv1 : BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁ g
      ab so aw ht lp 0)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁ ab so aw ht lp) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ δ₂
    ∃ (fuel : Nat) (ret : Bool) (m₁' m₂' : Mem 64),
      interpFn bbCoreModule fuel
        ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ ⟨ρ₁.base 1, ()⟩ m₁ =
          .ok (ret, ()) m₁' ∧
      interpFn bbCoreModule fuel
        ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩ ⟨ρ₂.base 1, ()⟩ m₂ =
          .ok (ret, ()) m₂' ∧
      ZSMemRel bvPreMarkZSCfg ρ₁ ρ₂ m₁' m₂' ∧
      ∃ (hdr₁' : BVHdrState) (g' : Aig) (so' : List (BitVec 32))
        (aw' : List (BitVec 64)) (ht' lp' : List (BitVec 32)),
        let hdr₂' := relocateBVHdr hdr₁' δ₀ δ₁ δ₂
        BVWorkspaceOkGen false cfg₁ hdr₁' ab so' aw' ht' lp' ∧
        BVWorkspaceOkGen false cfg₂ hdr₂' ab so' aw' ht' lp' ∧
        AigInv hdr₁' g' aw' ht' ∧ AigInv hdr₂' g' aw' ht' ∧
        g ≤ g' ∧ hdr₁'.root_node = hdr₁.root_node ∧
        (ret = true →
          hdr₁'.oom = 0#32 ∧ hdr₂'.oom = 0#32 ∧
          BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁' g'
            ab so' aw' ht' lp' cfg₁.n_nodes ∧
          BlastEvalInvGen false cfg₂ (ρ₂.base 0) progBytes vars cwords nodes prog hdr₂' g'
            ab so' aw' ht' lp' cfg₂.n_nodes) ∧
        (bytes (ρ₁.base 0) progBytes ⋆
          bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁' ab so' aw' ht' lp') m₁' ∧
        (bytes (ρ₂.base 0) progBytes ⋆
          bvBlastMemAt (ρ₂.base 1) cfg₂ hdr₂' ab so' aw' ht' lp') m₂' := by
  let fnEv : Fn := ⟨"bv_eval_program", [i64], [.bool], Driver.bv_eval_program_body⟩
  have hfn : fnEv ∈ bbCoreModule.fns := mem_bbCore_evalProgram
  let P1 : Post [.bool] := fun r m' =>
    ∃ hdr₁' g' so' aw' ht' lp',
      BVWorkspaceOkGen false cfg₁ hdr₁' ab so' aw' ht' lp' ∧
      AigInv hdr₁' g' aw' ht' ∧ g ≤ g' ∧ hdr₁'.root_node = hdr₁.root_node ∧
      (r.1 = true →
        hdr₁'.oom = 0#32 ∧
        BlastEvalInvGen false cfg₁ (ρ₁.base 0) progBytes vars cwords nodes prog hdr₁' g'
          ab so' aw' ht' lp' cfg₁.n_nodes) ∧
      (bytes (ρ₁.base 0) progBytes ⋆
        bvBlastMemAt (ρ₁.base 1) cfg₁ hdr₁' ab so' aw' ht' lp') m'
  have hQ₁ : bbCoreAtEnv "bv_eval_program" [i64] [.bool] ⟨ρ₁.base 1, ()⟩ m₁ P1
      (fun _ _ _ _ => False) :=
    (env_ofModule_bbCore_has_row
      (e := ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramAtSpec, true⟩)
      (by simp [bbCoreSpecTable, bbDriverAtSpecs]) (fun _ _ _ _ _ h => h)
      ⟨ρ₁.base 1, ()⟩ m₁ P1 _ ⟨cfg₁, ρ₁.base 0, progBytes, vars, cwords, nodes, prog, hdr₁, g,
        ab, so, aw, ht, lp, emp, trivial, hoom1, hinv1, by rwa [sep_emp],
        fun ret hdr' g' so' aw' ht' lp' m' hok haig hg hrt hret _ hm' =>
          ⟨hdr', g', so', aw', ht', lp', hok, haig, hg, hrt, hret, by rwa [sep_emp] at hm'⟩⟩).2
  have hwp1 := bbCoreAt_moduleOk.ofModule.wp_mem hfn
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hQ₁⟩
  obtain ⟨fuel, ⟨ret, ⟨⟩⟩, m₁', hr₁, hP1⟩ :=
    interpFn_terminates_of_wp bbCoreAt_moduleOk rfl hfn hwp1
  have hargs : ZSTupValRel bvPreMarkZSCfg ρ₁ ρ₂ [zsBvHdrPtr] [i64] ⟨ρ₁.base 1, ()⟩ ⟨ρ₂.base 1,
      ()⟩ :=
    ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, by simp, by omega,
      by simp, by simp⟩, trivial⟩
  obtain ⟨⟨ret₂, ⟨⟩⟩, m₂', hr₂, ⟨⟨hreq, _⟩, _⟩, hm'_rel⟩ :=
    zs_bvEvalProgram_lockstep.to_validPair_mid (by decide) rfl (by t_kernel_rfl)
      (zs_bvHdr_shMem (Or.inl rfl))
      (by intro k hk; simp [zsBvHdrScalSig, zsBvHdrPtr] at hk; subst hk; trivial)
      (by intro k hk; simp [zsBvHdrScalSig, zsBvHdrPtr] at hk; subst hk; trivial)
      (by intro k hk; simp [zsBvHdrScalSig, zsBvHdrPtr] at hk; subst hk; rfl)
      (by intro k hk; simp [zsBvHdrScalSig, zsBvScal] at hk; subst hk; rfl) hvp hargs hm hr₁
      (fun ρ_m args_m m_m hV_m hsz_m ha_m hm_m => by
        rcases args_m with ⟨hp_m, ⟨⟩⟩; rcases ha_m with ⟨hhp_m, _⟩
        have hhp_eq : hp_m = ρ_m.base 1 := by
          rcases hhp_m with ⟨_, o, _, ho, _, _, _, rfl⟩
          have : o = 0 := by omega
          subst this; simp
        subst hhp_eq
        obtain ⟨hinv_m, hm_m'⟩ := zs_bv_blast_transfer (Or.inl rfl) ⟨hvp.valid₁, hV_m, hsz_m⟩ hsz1
          hm_m hp_len hc1_wb hc1_av hc1_le hinv1 hm1
        have hspec := (env_ofModule_bbCore_has_row
          (e := ⟨"bv_eval_program", [i64], [.bool], bvEvalProgramAtSpec, true⟩)
          (by simp [bbCoreSpecTable, bbDriverAtSpecs]) (fun _ _ _ _ _ h => h)
          ⟨ρ_m.base 1, ()⟩ m_m (fun _ _ => True) (fun _ _ _ _ => False)
          ⟨relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ_m 2), ρ_m.base 0, progBytes, vars, cwords,
            nodes, prog, relocateBVHdr hdr₁ (ρ₁.delta ρ_m 0) (ρ₁.delta ρ_m 1) (ρ₁.delta ρ_m 2),
            g, ab, so, aw, ht, lp, emp, trivial, hoom1, hinv_m, by rwa [sep_emp],
            fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩).2
        exact zs_moduleOk_interpFn_not_ub bbCoreAt_moduleOk rfl hfn hspec fuel)
  subst hreq
  obtain ⟨hdr₁', g', so', aw', ht', lp', hok1', haig1', hg_le, hrt_eq, hret_t, hm1'⟩ := hP1
  have hok2_tr : BVWorkspaceOkGen false (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
      (relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
      ab so' aw' ht' lp' ∧
      (bytes (ρ₂.base 0) progBytes ⋆
        bvBlastMemAt (ρ₂.base 1) (relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2))
          (relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2))
          ab so' aw' ht' lp') m₂' := by
    let cfg₂ := relocateBVWorkspaceCfg cfg₁ (ρ₁.delta ρ₂ 2)
    let hdr₂' := relocateBVHdr hdr₁' (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 1) (ρ₁.delta ρ₂ 2)
    have hfit2_2 := hvp.valid₂.fits 2 (by decide)
    have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (by decide)).symm
    have hc2_wb : cfg₂.work_base + 128#64 = ρ₂.base 2 := by
      dsimp only [cfg₂, relocateBVWorkspaceCfg]
      rw [bv64_add_right_comm, hc1_wb, Placement.base_add_delta]
    have hc2_wb_nat : (cfg₂.work_base + 128#64).toNat = (ρ₂.base 2).toNat :=
      congrArg BitVec.toNat hc2_wb
    refine ⟨{
      fit := ⟨hc1_av, by
        rw [show (cfg₂.work_base + 128).toNat =
          (cfg₂.work_base + 128#64).toNat from rfl, hc2_wb_nat]
        dsimp only [cfg₂, relocateBVWorkspaceCfg]; omega⟩
      hdr_wb := trivial
      hdr_we := by
        dsimp only [hdr₂', relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
        rw [hok1'.hdr_we, bv64_add_right_comm]
      hdr_ab := by
        dsimp only [hdr₂', relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
        rw [hok1'.hdr_ab, bv64_add_right_comm]
      hdr_so := by
        dsimp only [hdr₂', relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]
        rw [hok1'.hdr_so, bv64_add_right_comm]
      hdr_aig := by
        dsimp only [hdr₂', relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1'.hdr_aig]
      hdr_ht := by
        dsimp only [hdr₂', relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1'.hdr_ht]
      hdr_lits := by
        dsimp only [hdr₂', relocateBVHdr, cfg₂, relocateBVWorkspaceCfg]; rw [hok1'.hdr_lits]
      hdr_nv := hok1'.hdr_nv, hdr_nn := hok1'.hdr_nn, hdr_acap := hok1'.hdr_acap,
      hdr_htmask := hok1'.hdr_htmask, hdr_lcap := hok1'.hdr_lcap,
      atom_align := hok1'.atom_align, slice_align := hok1'.slice_align,
      aig_ptr_eq := by
        dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1'.aig_ptr_eq, bv64_add_right_comm]
      ht_ptr_eq := by
        dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1'.ht_ptr_eq, bv64_add_right_comm]
      lits_ptr_eq := by
        dsimp only [cfg₂, relocateBVWorkspaceCfg]; rw [hok1'.lits_ptr_eq, bv64_add_right_comm]
      lits_fit := hok1'.lits_fit, total_eq := hok1'.total_eq,
      nv_lt := hok1'.nv_lt, nn_lt := hok1'.nn_lt, acap_lt := hok1'.acap_lt,
      ht_pos := hok1'.ht_pos, ht_lt := hok1'.ht_lt, ht_mask_lt := hok1'.ht_mask_lt,
      lcap_lt := hok1'.lcap_lt, ab_len := hok1'.ab_len, so_len := hok1'.so_len,
      aig_len_eq := hok1'.aig_len_eq, ht_len := hok1'.ht_len, lits_len := hok1'.lits_len }, ?_⟩
    let D : BVWorkspaceCfg → Mem 64 → Prop := fun c =>
      array (t := i32) (c.work_base + 128) ab ⋆
      (region (c.work_base + BitVec.ofNat 64 (128 + 4 * c.n_vars)) (c.atom_bytes - 4 * c.n_vars) ⋆
      (array (t := i32) (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes)) so' ⋆
      (region (c.work_base + BitVec.ofNat 64 (128 + c.atom_bytes + 4 * c.n_nodes))
        (c.slice_bytes - 4 * c.n_nodes) ⋆
      (array64 c.aig_ptr aw' ⋆
      (array (t := i32) c.ht_ptr ht' ⋆
      (array (t := i32) c.lits_ptr lp' ⋆
      region (c.lits_ptr + BitVec.ofNat 64 (4 * c.lits_cap)) (c.lits_bytes - 4 * c.lits_cap)))))))
    have hfit1_2 := hvp.valid₁.fits 2 (by decide)
    have hbytes32 : i32.bytes = 4 := rfl
    have haa := hok1'.atom_align; have hsa := hok1'.slice_align; have hla := hok1'.lits_fit
    have hab_l := hok1'.ab_len; have hso_l := hok1'.so_len; have haw_l := hok1'.aig_len_eq
    have hht_l := hok1'.ht_len; have hlp_l := hok1'.lits_len; have htot := hok1'.total_eq
    have htr := zs_bv_3region_transfer (Or.inl rfl) hvp hsz1 hm'_rel hp_len
      (D₁ := D cfg₁) (D₂ := D cfg₂)
      (fun mD hmD => by
        have hwb1 : cfg₁.work_base + BitVec.ofNat 64 (128 + 4 * cfg₁.n_vars) =
            ρ₁.base 2 + BitVec.ofNat 64 (4 * cfg₁.n_vars) := by
          rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hwb2 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes) =
            ρ₁.base 2 + BitVec.ofNat 64 cfg₁.atom_bytes := by
          rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hwb3 : cfg₁.work_base + BitVec.ofNat 64 (128 + cfg₁.atom_bytes + 4 * cfg₁.n_nodes) =
            ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + 4 * cfg₁.n_nodes) := by
          rw [← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        have hwb4 : cfg₁.aig_ptr =
            ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes) := by
          rw [hok1'.aig_ptr_eq, ← hc1_wb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
        have hwb5 : cfg₁.ht_ptr =
            ρ₁.base 2 + BitVec.ofNat 64 (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap) :=
              by
          rw [hok1'.ht_ptr_eq, hwb4, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hwb6 : cfg₁.lits_ptr = ρ₁.base 2 + BitVec.ofNat 64
            (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots) := by
          rw [hok1'.lits_ptr_eq, hwb5, BitVec.add_assoc, ← BitVec.ofNat_add]
        have hwb7 : cfg₁.lits_ptr + BitVec.ofNat 64 (4 * cfg₁.lits_cap) =
            ρ₁.base 2 + BitVec.ofNat 64
            (cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
              4 * cfg₁.lits_cap) := by
          rw [hwb6, BitVec.add_assoc, ← BitVec.ofNat_add]
        dsimp only [D] at hmD; simp only [sep_iff] at hmD
        rcases hmD with ⟨_, _, rfl, _, hm_ab, _, _, rfl, _, hm_ap,
          _, _, rfl, _, hm_so, _, _, rfl, _, hm_sp,
          _, _, rfl, _, hm_aw, _, _, rfl, _, hm_ht,
          _, _, rfl, _, hm_lp, hm_lpad⟩
        intro p hp; simp only [union_eq, mem_union_iff] at hp
        rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
        · exact array_subset_inRegion (t :=
            i32) ⟨0, by rw [hbytes32, hab_l]; omega, by simp [hc1_wb]⟩
            (by rw [hbytes32, hab_l]; omega) hm_ab p hp
        · exact region_subset_inRegion ⟨4 * cfg₁.n_vars, by omega, hwb1⟩ hm_ap p hp
        · exact array_subset_inRegion (t := i32)
            ⟨cfg₁.atom_bytes, by rw [hbytes32, hso_l]; omega, hwb2⟩
            (by rw [hbytes32, hso_l]; omega) hm_so p hp
        · exact region_subset_inRegion ⟨cfg₁.atom_bytes +
            4 * cfg₁.n_nodes, by omega, hwb3⟩ hm_sp p hp
        · exact array64_subset_inRegion
            ⟨cfg₁.atom_bytes + cfg₁.slice_bytes, by rw [haw_l]; omega, hwb4⟩
            (by rw [haw_l]; omega) hm_aw p hp
        · exact array_subset_inRegion (t := i32)
            ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap,
              by rw [hbytes32, hht_l]; omega, hwb5⟩
            (by rw [hbytes32, hht_l]; omega) hm_ht p hp
        · exact array_subset_inRegion (t := i32)
            ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots,
              by rw [hbytes32, hlp_l]; omega, hwb6⟩ (by rw [hbytes32, hlp_l]; omega) hm_lp p hp
        · exact region_subset_inRegion
            ⟨cfg₁.atom_bytes + cfg₁.slice_bytes + 8 * cfg₁.aig_cap + 4 * cfg₁.ht_slots +
              4 * cfg₁.lits_cap, by omega, hwb7⟩ hm_lpad p hp)
      (fun b₁ b₂ hsh hb1 => by
        dsimp only [D] at hb1 ⊢
        have hd1 := MemShift.sep hsh
          (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hab_l]; omega))
          (fun _ _ h => MemShift.sep h
            (fun _ _ h => h.region (by omega))
            (fun _ _ h => MemShift.sep h
              (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hso_l]; omega))
              (fun _ _ h => MemShift.sep h
                (fun _ _ h => h.region (by omega))
                (fun _ _ h => MemShift.sep h
                  (fun _ _ h => h.array64 (by rw [haw_l]; omega))
                  (fun _ _ h => MemShift.sep h
                    (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hht_l]; omega))
                    (fun _ _ h => MemShift.sep h
                      (fun _ _ h => h.array (t := i32) (by rw [hbytes32, hlp_l]; omega))
                      (fun _ _ h => h.region (by omega)))))))) hb1
        simpa only [cfg₂, relocateBVWorkspaceCfg, bv64_add_right_comm] using hd1)
      (by unfold bvBlastMemAt at hm1'; dsimp only [D]; simpa only [sep_assoc] using hm1')
    unfold bvBlastMemAt; dsimp only [D] at htr; simpa only [sep_assoc] using htr
  refine ⟨fuel, ret, m₁', m₂', hr₁, hr₂, hm'_rel, hdr₁', g', so', aw', ht', lp',
    hok1', hok2_tr.1, haig1', { haig1' with }, hg_le, hrt_eq, ?_, hm1', hok2_tr.2⟩
  intro hrt
  obtain ⟨hoom1', hinv1'⟩ := hret_t hrt
  obtain ⟨hinv2', _⟩ := zs_bv_blast_transfer (Or.inl rfl) hvp hsz1 hm'_rel hp_len
    hc1_wb hc1_av hc1_le hinv1' hm1'
  exact ⟨hoom1', hoom1', hinv1', hinv2'⟩

theorem zs_bv_coi_mark_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair bvPostMarkZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel bvPostMarkZSCfg ρ₁ ρ₂ m₁ m₂)
    {progBytes marks0 : List UInt8} {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    {g : Aig} {aigUsed : List (BitVec 64)} {root : BitVec 32}
    (hp_len : progBytes.length ≤ ρ₁.size 0)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks0.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hap : hdr₁.aig_ptr = aigPtr₁) (hmp : hdr₁.marks_ptr = marksPtr₁)
    (hwf : g.Wf) (hnum : hdr₁.num_atoms.toNat = g.A)
    (hlen : hdr₁.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr₁.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr₁.aig_len.toNat)
    (hms_l : marks0.length = hdr₁.aig_len.toNat) (hmptr_ne : marksPtr₁ ≠ 0#64)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
        hdr₁ aigUsed marks0) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
    ∃ (fuel : Nat) (m₁' m₂' : Mem 64) (marks1 : List UInt8),
      interpFn bbCoreModule fuel
        ⟨"bv_coi_mark", [i64, i32], [], Tseitin.bv_coi_mark_body⟩ ⟨ρ₁.base 1, root, ()⟩ m₁ =
          .ok () m₁' ∧
      interpFn bbCoreModule fuel
        ⟨"bv_coi_mark", [i64, i32], [], Tseitin.bv_coi_mark_body⟩ ⟨ρ₂.base 1, root, ()⟩ m₂ =
          .ok () m₂' ∧
      ZSMemRel bvPostMarkZSCfg ρ₁ ρ₂ m₁' m₂' ∧
      marks1.length = hdr₁.aig_len.toNat ∧
      marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) ∧
      (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
          hdr₁ aigUsed marks1) m₁' ∧
      (bytes (ρ₂.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₂.base 1) (ρ₂.base 2) (aigPtr₁ + δ₂) (marksPtr₁ + δ₂) (ρ₂.size 2)
          hdr₂ aigUsed marks1) m₂' := by
  let fnCoi : Fn := ⟨"bv_coi_mark", [i64, i32], [], Tseitin.bv_coi_mark_body⟩
  have hfn : fnCoi ∈ bbCoreModule.fns := mem_bbCore_coiMark
  have hmk_spec : ∀ (ρ : Placement) (hV : ZSValidPlacement bvPostMarkZSCfg ρ)
      (hsz : ρ.size 2 = ρ₁.size 2) (aigP mP : BitVec 64) (hdr : BVHdrState) (m : Mem 64)
      (Q : Post []),
      hdr.aig_ptr = aigP → hdr.marks_ptr = mP →
      hdr.num_atoms = hdr₁.num_atoms → hdr.aig_len = hdr₁.aig_len →
      (ρ.base 2).toNat ≤ aigP.toNat →
      mP = aigP + BitVec.ofNat 64 (8 * aigUsed.length) →
      aigP.toNat + 8 * aigUsed.length + marks0.length ≤ (ρ.base 2).toNat + ρ.size 2 →
      mP ≠ 0#64 →
      (bytes (ρ.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ.base 1) (ρ.base 2) aigP mP (ρ.size 2) hdr aigUsed marks0) m →
      (∀ marks1 m', marks1.length = hdr₁.aig_len.toNat →
        marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) →
        (bytes (ρ.base 0) progBytes ⋆
          bvCoiMemDataAt (ρ.base 1) (ρ.base 2) aigP mP (ρ.size 2) hdr aigUsed marks1) m' →
        Q () m') →
      bbCoreAtEnv "bv_coi_mark" [i64, i32] [] ⟨ρ.base 1, root, ()⟩ m Q (fun _ _ _ _ => False) := by
    intro ρ hV hsz aigP mP hdr m Q hap' hmp' hna' hal' hage hmp_eq haend hne hm' hQ
    have hf2 := hV.fits 2 (by decide)
    have hmP_tn : mP.toNat = aigP.toNat + 8 * aigUsed.length := by
      rw [hmp_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hpack : (bvHdrMem (ρ.base 1) hdr ⋆ array64 aigP aigUsed ⋆ bytes mP marks0 ⋆
        (bytes (ρ.base 0) progBytes ⋆ region (ρ.base 2) (aigP.toNat - (ρ.base 2).toNat) ⋆
          region (mP + BitVec.ofNat 64 marks0.length)
            ((ρ.base 2).toNat + ρ.size 2 - (mP.toNat + marks0.length)))) m := by
      unfold bvCoiMemDataAt at hm'; fperm hm'
    refine (env_ofModule_bbCore_has_row
      (e := ⟨"bv_coi_mark", [i64, i32], [], bvCoiMarkSpec, true⟩)
      (by simp [bbCoreSpecTable, bbTseitinAtSpecs, Bitblast.Spec.Tseitin.specs])
      (fun _ _ _ _ _ h => h)
      ⟨ρ.base 1, root, ()⟩ m Q (fun _ _ _ _ => False) ⟨hdr, g, aigUsed, marks0,
        bytes (ρ.base 0) progBytes ⋆ region (ρ.base 2) (aigP.toNat - (ρ.base 2).toNat) ⋆
          region (mP + BitVec.ofNat 64 marks0.length)
            ((ρ.base 2).toNat + ρ.size 2 - (mP.toNat + marks0.length)),
        hwf, hna' ▸ hnum, hal' ▸ hlen, hal' ▸ hbd, haig_w, hal' ▸ haig_l, hal' ▸ hms_l,
        hmp' ▸ hne, by rw [hmp']; omega,
        by rw [hap', hmp']; exact hpack,
        fun marks1 m' hml1 htb hm_post => hQ marks1 m' (hal' ▸ hml1) htb (by
          rw [hap', hmp'] at hm_post
          unfold bvCoiMemDataAt
          rw [hml1, hal', ← hms_l]; fperm hm_post)⟩).2
  let P1 : Post [] := fun _ m' =>
    ∃ marks1 : List UInt8,
      marks1.length = hdr₁.aig_len.toNat ∧
      marksToBool marks1 = Ref.Tseitin.coiMark g (UInt32.ofBitVec root) ∧
      (bytes (ρ₁.base 0) progBytes ⋆
        bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
          hdr₁ aigUsed marks1) m'
  have hQ₁ := hmk_spec ρ₁ hvp.valid₁ rfl aigPtr₁ marksPtr₁ hdr₁ m₁ P1 hap hmp rfl rfl
    haig_ge hmptr haig_end hmptr_ne hm1 (fun ms m' hl htb hm' => ⟨ms, hl, htb, hm'⟩)
  have hwp1 := bbCoreAt_moduleOk.ofModule.wp_mem hfn
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hQ₁⟩
  obtain ⟨fuel, ⟨⟩, m₁', hr₁, marks1, hms1_l, hms1_tb, hm1'⟩ :=
    interpFn_terminates_of_wp bbCoreAt_moduleOk rfl hfn hwp1
  have hargs : ZSTupValRel bvPostMarkZSCfg ρ₁ ρ₂ [zsBvHdrPtr, zsBvScal] [i64, i32]
      ⟨ρ₁.base 1, root, ()⟩ ⟨ρ₂.base 1, root, ()⟩ :=
    ⟨⟨by decide, 0, Nat.le_refl _, Nat.le_refl _, by simp, by omega, by simp, by simp⟩,
     ⟨rfl, trivial⟩, trivial⟩
  obtain ⟨⟨⟩, m₂', hr₂, _, hm'_rel⟩ :=
    zs_bvCoiMark_lockstep.to_validPair_mid (by decide) rfl (by t_kernel_rfl)
      (zs_bvHdr_shMem (Or.inr rfl))
      (by intro k hk; simp [zsBvHdrScalSig, zsBvHdrPtr,
        zsBvScal] at hk; rcases hk with rfl | rfl <;> trivial)
      (by intro k hk; simp [zsBvHdrScalSig, zsBvHdrPtr,
        zsBvScal] at hk; rcases hk with rfl | rfl <;> trivial)
      (by intro k hk; simp [zsBvHdrScalSig, zsBvHdrPtr,
        zsBvScal] at hk; rcases hk with rfl | rfl <;> rfl)
      (by intro k hk; simp [zsBvHdrScalSig] at hk) hvp hargs hm hr₁
      (fun ρ_m args_m m_m hV_m hsz_m ha_m hm_m => by
        rcases args_m with ⟨hp_m, rt_m, ⟨⟩⟩; rcases ha_m with ⟨hhp_m, ⟨rfl, _⟩, _⟩
        have hhp_eq : hp_m = ρ_m.base 1 := by
          rcases hhp_m with ⟨_, o, _, ho, _, _, _, rfl⟩
          have : o = 0 := by omega
          subst this; simp
        subst hhp_eq
        have hvp_m : ZSValidPair bvPostMarkZSCfg ρ₁ ρ_m := ⟨hvp.valid₁, hV_m, hsz_m⟩
        have hm_m' :=
            zs_bv_coi_transfer (Or.inr rfl) hvp_m hsz1 hm_m hp_len haig_ge hmptr haig_end hm1
        let δ₂_m := ρ₁.delta ρ_m 2
        let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
        have ha1 : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
          have := hvp.valid₁.fits 2 (by decide)
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        have hsz2_m : ρ_m.size 2 = ρ₁.size 2 := (hsz_m 2 (by decide)).symm
        have haig_m_tn : (aigPtr₁ + δ₂_m).toNat = (ρ_m.base 2).toNat + oA := by
          rw [ha1, zs_bv64_shift_add]; exact hV_m.add_ofNat_toNat (by decide) (by omega)
        have hmp_m_eq : marksPtr₁ + δ₂_m =
            (aigPtr₁ + δ₂_m) + BitVec.ofNat 64 (8 * aigUsed.length) := by
          rw [hmptr, bv64_add_right_comm]
        have hmp_m_ne : marksPtr₁ + δ₂_m ≠ 0#64 := by
          intro h0
          have htn := congrArg BitVec.toNat h0
          have hf2m := hV_m.fits 2 (by decide)
          rw [hmp_m_eq, BitVec.toNat_add, haig_m_tn, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
          have hnn := hV_m.nonnull 2 (by decide)
          have hpos : 0 < (ρ_m.base 2).toNat := Nat.pos_of_ne_zero fun hz =>
            hnn (BitVec.eq_of_toNat_eq hz)
          change _ = 0 at htn; omega
        have hspec := hmk_spec ρ_m hV_m hsz2_m (aigPtr₁ + δ₂_m) (marksPtr₁ + δ₂_m)
          (relocateBVHdr hdr₁ (ρ₁.delta ρ_m 0) (ρ₁.delta ρ_m 1) δ₂_m) m_m (fun _ _ => True)
          (by dsimp only [relocateBVHdr]; rw [hap])
          (by dsimp only [relocateBVHdr]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl)
          rfl rfl (by omega) hmp_m_eq (by omega) hmp_m_ne hm_m' (fun _ _ _ _ _ => trivial)
        exact zs_moduleOk_interpFn_not_ub bbCoreAt_moduleOk rfl hfn hspec fuel)
  have hm2' := zs_bv_coi_transfer (Or.inr rfl) hvp hsz1 hm'_rel hp_len haig_ge hmptr
    (by rw [hms1_l, ← hms_l]; exact haig_end) hm1'
  exact ⟨fuel, m₁', m₂', marks1, hr₁, hr₂, hm'_rel, hms1_l, hms1_tb, hm1', hm2'⟩

theorem zs_bv_dimacs_write_reloc {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair bvPostMarkZSCfg ρ₁ ρ₂) (hsz1 : ρ₁.size 1 = 128)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel bvPostMarkZSCfg ρ₁ ρ₂ m₁ m₂)
    {progBytes marks : List UInt8} {aigPtr₁ marksPtr₁ : BitVec 64} {hdr₁ : BVHdrState}
    {g : Aig} {aigUsed : List (BitVec 64)} {root : BitVec 32}
    (hrt0 : root ≠ 0#32) (hp_len : progBytes.length ≤ ρ₁.size 0)
    (hwe : hdr₁.work_end = ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2))
    (hap : hdr₁.aig_ptr = aigPtr₁) (hmp : hdr₁.marks_ptr = marksPtr₁)
    (haig_ge : (ρ₁.base 2).toNat ≤ aigPtr₁.toNat)
    (hmptr : marksPtr₁ = aigPtr₁ + BitVec.ofNat 64 (8 * aigUsed.length))
    (haig_end : aigPtr₁.toNat + 8 * aigUsed.length + marks.length ≤ (ρ₁.base 2).toNat + ρ₁.size 2)
    (hwf : g.Wf) (hnum : hdr₁.num_atoms.toNat = g.A)
    (hlen : hdr₁.aig_len.toNat = g.A + 1 + g.nodes.size)
    (hbd : hdr₁.aig_len.toNat < bvDimacsBound)
    (haig_w : AigWordsMatch g aigUsed) (haig_l : aigUsed.length = hdr₁.aig_len.toNat)
    (hms_l : marks.length = hdr₁.aig_len.toNat)
    (hroot_lt : (root >>> 1).toNat < hdr₁.aig_len.toNat) (hmptr_ne : marksPtr₁ ≠ 0#64)
    (hm1 : (bytes (ρ₁.base 0) progBytes ⋆
      bvCoiMemDataAt (ρ₁.base 1) (ρ₁.base 2) aigPtr₁ marksPtr₁ (ρ₁.size 2)
        hdr₁ aigUsed marks) m₁) :
    let δ₀ := ρ₁.delta ρ₂ 0; let δ₁ := ρ₁.delta ρ₂ 1; let δ₂ := ρ₁.delta ρ₂ 2
    let cnf := Ref.Tseitin.tseitin g (marksToBool marks) (UInt32.ofBitVec root)
    let dbs := encodeDimacs cnf
    ∃ (fuel₁ fuel₂ : Nat) (ret : Bool) (m₁' m₂' : Mem 64) (hdr₁' : BVHdrState),
      let hdr₂' := relocateBVHdr hdr₁' δ₀ δ₁ δ₂
      interpFn bbCoreModule fuel₁ (Tseitin.fns[7]) ⟨ρ₁.base 1, root, ()⟩ m₁ = .ok (ret, ()) m₁' ∧
      interpFn bbCoreModule fuel₂ (Tseitin.fns[7]) ⟨ρ₂.base 1, root, ()⟩ m₂ = .ok (ret, ()) m₂' ∧
      (ret = true →
        ∃ preData : List UInt8,
          ValidDimacsCnf cnf ∧
          hdr₁'.dimacs_start.toNat + dbs.length = (ρ₁.base 2).toNat + ρ₁.size 2 ∧
          hdr₂'.dimacs_start.toNat + dbs.length = (ρ₂.base 2).toNat + ρ₂.size 2 ∧
          hdr₁'.dimacs_len.toNat = dbs.length ∧
          hdr₂'.dimacs_len.toNat = dbs.length ∧
          (ρ₁.base 2).toNat ≤ hdr₁'.dimacs_start.toNat ∧
          (ρ₂.base 2).toNat ≤ hdr₂'.dimacs_start.toNat ∧
          preData.length = hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat ∧
          preData.length = hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat ∧
          (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
            bytes (ρ₁.base 2) preData ⋆ bytes hdr₁'.dimacs_start dbs) m₁' ∧
          (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
            bytes (ρ₂.base 2) preData ⋆ bytes hdr₂'.dimacs_start dbs) m₂') ∧
      (ret = false →
        (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁' ⋆
          region (ρ₁.base 2) (ρ₁.size 2)) m₁' ∧
        (bytes (ρ₂.base 0) progBytes ⋆ bvHdrMem (ρ₂.base 1) hdr₂' ⋆
          region (ρ₂.base 2) (ρ₂.size 2)) m₂') := by
  intro δ₀ δ₁ δ₂ cnf dbs
  have hfit1_2 := hvp.valid₁.fits 2 (mkBvZSCfg_lt (by decide))
  have hfit2_2 := hvp.valid₂.fits 2 (mkBvZSCfg_lt (by decide))
  have hsz2 : ρ₂.size 2 = ρ₁.size 2 := (hvp.sameSize 2 (mkBvZSCfg_lt (by decide))).symm
  have hm1_r1 : (region (ρ₁.base 2) (aigPtr₁.toNat - (ρ₁.base 2).toNat) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆
        bytes marksPtr₁ marks ⋆
        region (marksPtr₁ + BitVec.ofNat 64 marks.length)
          ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)))) m₁ := by
    unfold bvCoiMemDataAt at hm1; fperm hm1
  obtain ⟨preBs, hpre_len, hm1_r2⟩ := region_sep_elim hm1_r1
  have hm1_r2' : (bytes (ρ₁.base 2) preBs ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ array64 aigPtr₁ aigUsed ⋆
        bytes marksPtr₁ marks ⋆
        region (marksPtr₁ + BitVec.ofNat 64 marks.length)
          ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)))) m₁ := hm1_r2
  have hm1_r3 : (region (marksPtr₁ + BitVec.ofNat 64 marks.length)
        ((ρ₁.base 2).toNat + ρ₁.size 2 - (marksPtr₁.toNat + marks.length)) ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) preBs ⋆
        array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks)) m₁ := by fperm hm1_r2'
  obtain ⟨tailBs, htail_len, hm1_r4⟩ := region_sep_elim hm1_r3
  have hm1_r4' : (bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs ⋆
      (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆ bytes (ρ₁.base 2) preBs ⋆
        array64 aigPtr₁ aigUsed ⋆ bytes marksPtr₁ marks)) m₁ := hm1_r4
  have hm1_pack : (bytes (ρ₁.base 0) progBytes ⋆ bvHdrMem (ρ₁.base 1) hdr₁ ⋆
      bytes (ρ₁.base 2) preBs ⋆ array64 aigPtr₁ aigUsed ⋆
      bytes marksPtr₁ marks ⋆ bytes (marksPtr₁ + BitVec.ofNat 64 marks.length) tailBs) m₁ := by
    fperm hm1_r4'
  have hm2_pack := zs_bv_coiBytes_transfer (Or.inr rfl) hvp hsz1 hm hp_len hpre_len haig_ge
    hmptr htail_len haig_end hm1_pack
  let hdr₂ := relocateBVHdr hdr₁ δ₀ δ₁ δ₂
  let aigPtr₂ := aigPtr₁ + δ₂
  let marksPtr₂ := marksPtr₁ + δ₂
  have hDecLen := env_ofModule_bbCore_has_row
    (e := ⟨"bv_dec_len", [i32], [i64], bvDecLenSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs,
      Bitblast.Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hLitBytes := env_ofModule_bbCore_has_row
    (e := ⟨"bv_lit_bytes", [i32], [i64], bvLitBytesSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs,
      Bitblast.Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hWriteLit := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_lit", [i64, i32], [i64], bvWriteLitSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs,
      Bitblast.Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hWriteHdr := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64], bvWriteDimacsHdrSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs,
      Bitblast.Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hWriteEnd := env_ofModule_bbCore_has_row
    (e := ⟨"bv_write_clause_end", [i64], [i64], bvWriteClauseEndSpec, true⟩)
    (by simp [bbCoreSpecTable, bbTseitinAtSpecs,
      Bitblast.Spec.Tseitin.specs]) (fun _ _ _ _ _ h => h)
  have hrun_one : ∀ (ρ : Placement) (hV : ZSValidPlacement bvPostMarkZSCfg ρ)
      (hsz : ρ.size 2 = ρ₁.size 2) (aigP mP : BitVec 64) (hdr : BVHdrState) (m : Mem 64),
      hdr.work_end = ρ.base 2 + BitVec.ofNat 64 (ρ.size 2) →
      hdr.aig_ptr = aigP → hdr.marks_ptr = mP →
      hdr.num_atoms = hdr₁.num_atoms → hdr.aig_len = hdr₁.aig_len →
      (ρ.base 2).toNat ≤ aigP.toNat →
      mP = aigP + BitVec.ofNat 64 (8 * aigUsed.length) →
      aigP.toNat + 8 * aigUsed.length + marks.length ≤ (ρ.base 2).toNat + ρ.size 2 →
      mP ≠ 0#64 →
      preBs.length = aigP.toNat - (ρ.base 2).toNat →
      tailBs.length = (ρ.base 2).toNat + ρ.size 2 - (mP.toNat + marks.length) →
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr ⋆
        bytes (ρ.base 2) preBs ⋆ array64 aigP aigUsed ⋆
        bytes mP marks ⋆ bytes (mP + BitVec.ofNat 64 marks.length) tailBs) m →
      ∃ (f : Nat) (ret : Bool) (hdr' : BVHdrState) (m' : Mem 64),
        interpFn bbCoreModule f Tseitin.fns[7] ⟨ρ.base 1, root, ()⟩ m = .ok (ret, ()) m' ∧
        (ret = true →
          bvDimacsFits g marks root tailBs.length ∧
          ValidDimacsCnf cnf ∧
          hdr'.dimacs_start.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2 ∧
          hdr'.dimacs_len.toNat = dbs.length ∧
          mP.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
          (ρ.base 2).toNat ≤ hdr'.dimacs_start.toNat ∧
          hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
            array64 aigP aigUsed ⋆ bytes mP marks ⋆
            bytes (mP + BitVec.ofNat 64 marks.length)
              (tailBs.take (hdr'.dimacs_start.toNat - (mP.toNat + marks.length))) ⋆
            bytes hdr'.dimacs_start dbs) m') ∧
        (ret = false →
          ¬ bvDimacsFits g marks root tailBs.length ∧
          hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
            array64 aigP aigUsed ⋆ bytes mP marks ⋆
            bytes (mP + BitVec.ofNat 64 marks.length) tailBs) m') := by
    intro ρ hV hsz aigP mP hdr m hwe' hap' hmp' hna' hal' hage hmp_eq haend hne hpl htl hm_p
    have hf2 := hV.fits 2 (by decide)
    have hm_rot : (bvHdrMem (ρ.base 1) hdr ⋆ bytes (ρ.base 2) preBs ⋆ array64 aigP aigUsed ⋆
        bytes mP marks ⋆ bytes (mP + BitVec.ofNat 64 marks.length) tailBs ⋆
        bytes (ρ.base 0) progBytes) m := by fperm hm_p
    let Q : Post [.bool] := fun ret m' =>
      ∃ hdr' : BVHdrState,
        (ret.1 = true →
          bvDimacsFits g marks root tailBs.length ∧ ValidDimacsCnf cnf ∧
          hdr'.dimacs_start.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2 ∧
          hdr'.dimacs_len.toNat = dbs.length ∧
          mP.toNat + marks.length ≤ hdr'.dimacs_start.toNat ∧
          (ρ.base 2).toNat ≤ hdr'.dimacs_start.toNat ∧
          hdr' = { hdr with dimacs_start := hdr'.dimacs_start, dimacs_len := hdr'.dimacs_len } ∧
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
            array64 aigP aigUsed ⋆ bytes mP marks ⋆
            bytes (mP + BitVec.ofNat 64 marks.length)
              (tailBs.take (hdr'.dimacs_start.toNat - (mP.toNat + marks.length))) ⋆
            bytes hdr'.dimacs_start dbs) m') ∧
        (ret.1 = false →
          ¬ bvDimacsFits g marks root tailBs.length ∧
          hdr' = { hdr with oom := 1#32, dimacs_start := 0#64, dimacs_len := 0#32 } ∧
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
            array64 aigP aigUsed ⋆ bytes mP marks ⋆
            bytes (mP + BitVec.ofNat 64 marks.length) tailBs) m')
    have hwp := bv_dimacs_write_bytes_at_wp (Env.ofModule bbCoreModule bbCoreAtEnv)
      hDecLen hLitBytes hWriteLit hWriteHdr hWriteEnd
      (ρ.base 1) (ρ.base 2) aigP mP (ρ.size 2) hdr g aigUsed marks preBs tailBs root
      (bytes (ρ.base 0) progBytes) m Q (fun _ _ _ _ => False)
      hrt0 hf2 hwe' hap' hmp' hage hmp_eq haend hwf (hna' ▸ hnum) (hal' ▸ hlen) (hal' ▸ hbd)
      haig_w (hal' ▸ haig_l) (hal' ▸ hms_l) (hal' ▸ hroot_lt) hne hpl htl hm_rot
      (fun ret hdr' m' =>
        ⟨fun _ hfits ⟨hval, hds, hdl, hmle, hdge, hheq, hm_t⟩ =>
           ⟨hdr', fun _ => ⟨hfits, hval, hds, hdl, hmle, hdge, hheq, by fperm hm_t⟩,
             fun h => by cases h⟩,
         fun _ hnf hheq hm_f =>
           ⟨hdr', (fun h => by cases h), fun _ => ⟨hnf, hheq, by fperm hm_f⟩⟩⟩)
    obtain ⟨f, ⟨ret, ⟨⟩⟩, m', hrun, hdr', ht, hf⟩ :=
      env_ofModule_bbCore_interpFn mem_bbCore_dimacsWrite hwp
    exact ⟨f, ret, hdr', m', hrun, ht, hf⟩
  let oA := aigPtr₁.toNat - (ρ₁.base 2).toNat
  have ha1 : aigPtr₁ = ρ₁.base 2 + BitVec.ofNat 64 oA := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have haig2_tn : aigPtr₂.toNat = (ρ₂.base 2).toNat + oA := by
    dsimp only [aigPtr₂]; rw [ha1, zs_bv64_shift_add]
    exact hvp.valid₂.add_ofNat_toNat (by decide) (by omega)
  have hmptr2_eq : marksPtr₂ = aigPtr₂ + BitVec.ofNat 64 (8 * aigUsed.length) := by
    dsimp only [marksPtr₂, aigPtr₂]; rw [hmptr, bv64_add_right_comm]
  have hmptr1_tn : marksPtr₁.toNat = (ρ₁.base 2).toNat + (oA + 8 * aigUsed.length) := by
    rw [hmptr, ha1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hvp.valid₁.add_ofNat_toNat (by decide) (by omega)
  have hmptr2_tn : marksPtr₂.toNat = (ρ₂.base 2).toNat + (oA + 8 * aigUsed.length) := by
    dsimp only [marksPtr₂]; rw [hmptr, ha1, BitVec.add_assoc (ρ₁.base 2), ← BitVec.ofNat_add]
    rw [zs_bv64_shift_add]
    exact hvp.valid₂.add_ofNat_toNat (by decide) (by omega)
  have hmp2_ne : marksPtr₂ ≠ 0#64 := by
    intro h0; have hn := congrArg BitVec.toNat h0; rw [hmptr2_tn] at hn
    have hnn := hvp.valid₂.nonnull 2 (by decide)
    have hpos : 0 < (ρ₂.base 2).toNat := Nat.pos_of_ne_zero fun hz => hnn (BitVec.eq_of_toNat_eq hz)
    change _ = 0 at hn; omega
  obtain ⟨f₁, ret₁, hdr₁', m₁', hr₁, ht₁, hf₁⟩ :=
    hrun_one ρ₁ hvp.valid₁ rfl aigPtr₁ marksPtr₁ hdr₁ m₁ hwe hap hmp rfl rfl haig_ge hmptr
      haig_end hmptr_ne hpre_len htail_len hm1_pack
  obtain ⟨f₂, ret₂, hdr₂', m₂', hr₂, ht₂, hf₂⟩ :=
    hrun_one ρ₂ hvp.valid₂ hsz2 aigPtr₂ marksPtr₂ hdr₂ m₂
      (by dsimp only [hdr₂, relocateBVHdr]; rw [hwe, hsz2, zs_bv64_shift_add])
      (by dsimp only [hdr₂, relocateBVHdr, aigPtr₂]; rw [hap])
      (by dsimp only [hdr₂, relocateBVHdr, marksPtr₂]; rw [hmp, beq_false_of_ne hmptr_ne]; rfl)
      rfl rfl (by omega) hmptr2_eq (by omega) hmp2_ne (by omega) (by omega) hm2_pack
  have hret_eq : ret₁ = ret₂ := by
    cases ret₁ <;> cases ret₂
    · rfl
    · exact False.elim ((hf₁ rfl).1 (ht₂ rfl).1)
    · exact False.elim ((hf₂ rfl).1 (ht₁ rfl).1)
    · rfl
  subst hret_eq
  have hjoin_pre : ∀ (ρ : Placement) (hV : ZSValidPlacement bvPostMarkZSCfg ρ)
      (hsz : ρ.size 2 = ρ₁.size 2)
      (aigP mP dstart : BitVec 64) (hdr' : BVHdrState) (m' : Mem 64)
      (oA' : Nat) (haig_tn : aigP.toNat = (ρ.base 2).toNat + oA')
      (hm_eq : mP = aigP + BitVec.ofNat 64 (8 * aigUsed.length))
      (hpl : preBs.length = oA')
      (htl : tailBs.length = (ρ.base 2).toNat + ρ.size 2 - (mP.toNat + marks.length))
      (hk : mP.toNat + marks.length ≤ dstart.toNat)
      (hd_end : dstart.toNat + dbs.length = (ρ.base 2).toNat + ρ.size 2)
      (hm_s : (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
        array64 aigP aigUsed ⋆ bytes mP marks ⋆
        bytes (mP + BitVec.ofNat 64 marks.length)
          (tailBs.take (dstart.toNat - (mP.toNat + marks.length))) ⋆
        bytes dstart dbs) m'),
      let k := dstart.toNat - (mP.toNat + marks.length)
      let preData := preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs.take k
      preData.length = dstart.toNat - (ρ.base 2).toNat ∧
      (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) preData ⋆ bytes dstart dbs) m' := by
    intro ρ hV hsz aigP mP dstart hdr' m' oA' haig_tn hm_eq hpl htl hk hd_end hm_s
    have hf2 := hV.fits 2 (by decide)
    have hae : aigP.toNat + 8 * aigUsed.length + marks.length ≤ (ρ.base 2).toNat + ρ.size 2 := by
      have h1 : mP.toNat ≤ (ρ.base 2).toNat + ρ.size 2 := by omega
      have h2 : aigP.toNat + 8 * aigUsed.length < 2 ^ 64 := by
        have hlt_a : oA' + 8 * aigUsed.length ≤ ρ.size 2 := by
          have : aigPtr₁.toNat - (ρ₁.base 2).toNat = oA := rfl
          have : oA' = oA := by omega
          omega
        omega
      have hmp_tn' : mP.toNat = aigP.toNat + 8 * aigUsed.length := by
        rw [hm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 8 * aigUsed.length < 2 ^ 64), Nat.mod_eq_of_lt h2]
      omega
    have h1a : aigP = ρ.base 2 + BitVec.ofNat 64 preBs.length := by
      apply BitVec.eq_of_toNat_eq
      rw [haig_tn, hpl, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h64 : i64.bytes = 8 := rfl
    have hlen_aig : (bytesOf (t := i64) aigUsed).length = 8 * aigUsed.length := by
      rw [bytesOf_length, h64]
    have hmP_tn : mP.toNat = (ρ.base 2).toNat + (oA' + 8 * aigUsed.length) := by
      rw [hm_eq, BitVec.toNat_add, haig_tn, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 8 * aigUsed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    have htake_len : (tailBs.take (dstart.toNat - (mP.toNat + marks.length))).length =
        dstart.toNat - (mP.toNat + marks.length) := by
      rw [List.length_take]; omega
    refine ⟨by simp [List.length_append, hlen_aig, htake_len]; omega, ?_⟩
    have hm_arr : (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
        bytes (ρ.base 2) preBs ⋆ bytes aigP (bytesOf (t := i64) aigUsed) ⋆
        bytes mP marks ⋆
        bytes (mP + BitVec.ofNat 64 marks.length)
          (tailBs.take (dstart.toNat - (mP.toNat + marks.length))) ⋆
        bytes dstart dbs) m' := by
      have hA : (array64 aigP aigUsed ⋆ (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
          bytes (ρ.base 2) preBs ⋆ bytes mP marks ⋆
          bytes (mP + BitVec.ofNat 64 marks.length)
            (tailBs.take (dstart.toNat - (mP.toNat + marks.length))) ⋆
          bytes dstart dbs)) m' := by fperm hm_s
      have hB := sep_mono (fun _ h => show bytes aigP (bytesOf (t := i64) aigUsed) _ from by
        rw [array64_eq_array] at h
        exact (array_eq_bytesOf (t := i64) aigP aigUsed (by rw [h64]; omega) h).symm) hA
      fperm hB
    have h1 : (bytes (ρ.base 2) preBs ⋆ bytes (ρ.base 2 + BitVec.ofNat 64 preBs.length)
          (bytesOf (t := i64) aigUsed) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes mP marks ⋆
          bytes (mP + BitVec.ofNat 64 marks.length)
            (tailBs.take (dstart.toNat - (mP.toNat + marks.length))) ⋆
          bytes dstart dbs)) m' := by rw [← h1a]; fperm hm_arr
    have h2 := bytes_append_join (by rw [hlen_aig]; omega) h1
    have hmP_eq2 : mP = ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed).length :=
        by
      rw [hm_eq, h1a, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append, hlen_aig]
    have h3 : (bytes (ρ.base 2) (preBs ++ bytesOf (t := i64) aigUsed) ⋆
          bytes (ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed).length) marks ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
          bytes (mP + BitVec.ofNat 64 marks.length)
            (tailBs.take (dstart.toNat - (mP.toNat + marks.length))) ⋆
          bytes dstart dbs)) m' := by rw [← hmP_eq2]; fperm h2
    have h4 := bytes_append_join (by simp only [List.length_append, hlen_aig]; omega) h3
    have hmt_eq : mP + BitVec.ofNat 64 marks.length =
        ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed ++ marks).length := by
      rw [hm_eq, h1a, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [List.length_append, hlen_aig]; congr 2; omega
    have h5 : (bytes (ρ.base 2) (preBs ++ bytesOf (t := i64) aigUsed ++ marks) ⋆
          bytes (ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed ++ marks).length)
            (tailBs.take (dstart.toNat - (mP.toNat + marks.length))) ⋆
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes dstart dbs)) m' := by
      rw [← hmt_eq]; fperm h4
    have h6 := bytes_append_join (by simp only [List.length_append, hlen_aig, htake_len]; omega) h5
    fperm h6
  cases ret₁ with
  | false =>
    obtain ⟨_, hh1, hm1_f⟩ := hf₁ rfl
    obtain ⟨_, hh2, hm2_f⟩ := hf₂ rfl
    have hhdr2_eq : hdr₂' = relocateBVHdr hdr₁' δ₀ δ₁ δ₂ := by
      rw [hh1, hh2]; dsimp only [hdr₂, relocateBVHdr]; simp
    rw [hhdr2_eq] at hm2_f
    have hto_reg : ∀ (ρ : Placement) (hV : ZSValidPlacement bvPostMarkZSCfg ρ)
        (aigP mP : BitVec 64) (hdr' : BVHdrState) (m' : Mem 64) (oA' : Nat),
        aigP.toNat = (ρ.base 2).toNat + oA' →
        mP = aigP + BitVec.ofNat 64 (8 * aigUsed.length) →
        preBs.length = oA' →
        tailBs.length = (ρ.base 2).toNat + ρ.size 2 - (mP.toNat + marks.length) →
        aigP.toNat + 8 * aigUsed.length + marks.length ≤ (ρ.base 2).toNat + ρ.size 2 →
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes (ρ.base 2) preBs ⋆
          array64 aigP aigUsed ⋆ bytes mP marks ⋆
          bytes (mP + BitVec.ofNat 64 marks.length) tailBs) m' →
        (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
          region (ρ.base 2) (ρ.size 2)) m' := by
      intro ρ hV aigP mP hdr' m' oA' hatn hmeq hpl htl hae hm_f
      have hf2 := hV.fits 2 (by decide)
      have hmP_tn : mP.toNat = (ρ.base 2).toNat + (oA' + 8 * aigUsed.length) := by
        rw [hmeq, BitVec.toNat_add, hatn, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have h64 : i64.bytes = 8 := rfl
      have hlen_aig : (bytesOf (t := i64) aigUsed).length = 8 * aigUsed.length := by
        rw [bytesOf_length, h64]
      have h1a : aigP = ρ.base 2 + BitVec.ofNat 64 preBs.length := by
        apply BitVec.eq_of_toNat_eq
        rw [hatn, hpl, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmA : (array64 aigP aigUsed ⋆ (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
          bytes (ρ.base 2) preBs ⋆ bytes mP marks ⋆
          bytes (mP + BitVec.ofNat 64 marks.length) tailBs)) m' := by fperm hm_f
      have hmB := sep_mono (fun _ h => show bytes aigP (bytesOf (t := i64) aigUsed) _ from by
        rw [array64_eq_array] at h
        exact (array_eq_bytesOf (t := i64) aigP aigUsed (by rw [h64]; omega) h).symm) hmA
      have h1 : (bytes (ρ.base 2) preBs ⋆ bytes (ρ.base 2 + BitVec.ofNat 64 preBs.length)
            (bytesOf (t := i64) aigUsed) ⋆
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆ bytes mP marks ⋆
            bytes (mP + BitVec.ofNat 64 marks.length) tailBs)) m' := by rw [← h1a]; fperm hmB
      have h2 := bytes_append_join (by rw [hlen_aig]; omega) h1
      have hmP_eq2 : mP = ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed).length :=
          by
        rw [hmeq, h1a, BitVec.add_assoc, ← BitVec.ofNat_add, List.length_append, hlen_aig]
      have h3 : (bytes (ρ.base 2) (preBs ++ bytesOf (t := i64) aigUsed) ⋆
            bytes (ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed).length) marks ⋆
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr' ⋆
            bytes (mP + BitVec.ofNat 64 marks.length) tailBs)) m' := by rw [← hmP_eq2]; fperm h2
      have h4 := bytes_append_join (by simp only [List.length_append, hlen_aig]; omega) h3
      have hmt_eq : mP + BitVec.ofNat 64 marks.length =
          ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed ++ marks).length := by
        rw [hmeq, h1a, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
        simp only [List.length_append, hlen_aig]; congr 2; omega
      have h5 : (bytes (ρ.base 2) (preBs ++ bytesOf (t := i64) aigUsed ++ marks) ⋆
            bytes (ρ.base 2 + BitVec.ofNat 64 (preBs ++ bytesOf (t := i64) aigUsed ++ marks).length)
              tailBs ⋆
          (bytes (ρ.base 0) progBytes ⋆ bvHdrMem (ρ.base 1) hdr')) m' := by rw [← hmt_eq]; fperm h4
      have h6 := bytes_append_join (by simp only [List.length_append, hlen_aig]; omega) h5
      have h7 := sep_mono (P' := region (ρ.base 2) (ρ.size 2))
        (fun _ h => ⟨preBs ++ bytesOf (t := i64) aigUsed ++ marks ++ tailBs,
          by simp only [List.length_append, hlen_aig]; omega, h.symm⟩) h6
      fperm h7
    refine ⟨f₁, f₂, false, m₁', m₂', hdr₁', hr₁, hr₂, (fun h => by cases h), fun _ =>
      ⟨hto_reg ρ₁ hvp.valid₁ aigPtr₁ marksPtr₁ hdr₁' m₁' oA (by omega) hmptr hpre_len htail_len
        haig_end hm1_f,
       hto_reg ρ₂ hvp.valid₂ aigPtr₂ marksPtr₂ (relocateBVHdr hdr₁' δ₀ δ₁ δ₂) m₂' oA haig2_tn
         hmptr2_eq
         hpre_len (by omega) (by omega) hm2_f⟩⟩
  | true =>
    obtain ⟨_, hval, hds1, hdl1, hml1, hd1_ge, hh1, hm1_t⟩ := ht₁ rfl
    obtain ⟨_, _, hds2, hdl2, hml2, hd2_ge, hh2, hm2_t⟩ := ht₂ rfl
    have hds_diff : hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat =
        hdr₂'.dimacs_start.toNat - (ρ₂.base 2).toNat := by omega
    have hds2_eq : hdr₂'.dimacs_start = hdr₁'.dimacs_start + δ₂ := by
      have h1 : hdr₁'.dimacs_start = ρ₁.base 2 + BitVec.ofNat 64
          (hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : hdr₂'.dimacs_start = ρ₂.base 2 + BitVec.ofNat 64
          (hdr₁'.dimacs_start.toNat - (ρ₁.base 2).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
      rw [h1, h2, zs_bv64_shift_add]
    have hds1_nz : hdr₁'.dimacs_start ≠ 0#64 := by
      intro h0; have hn := congrArg BitVec.toNat h0
      have hnn := hvp.valid₁.nonnull 2 (by decide)
      have hpos : 0 < (ρ₁.base 2).toNat :=
          Nat.pos_of_ne_zero fun hz => hnn (BitVec.eq_of_toNat_eq hz)
      change _ = 0 at hn; omega
    have hdl_eq : hdr₂'.dimacs_len = hdr₁'.dimacs_len := BitVec.eq_of_toNat_eq (by omega)
    have hhdr2_eq : hdr₂' = relocateBVHdr hdr₁' δ₀ δ₁ δ₂ := by
      rw [hh1, hh2]; dsimp only [hdr₂, relocateBVHdr]
      rw [beq_false_of_ne hds1_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hds2_eq, hdl_eq]
    have hk_eq : hdr₁'.dimacs_start.toNat - (marksPtr₁.toNat + marks.length) =
        hdr₂'.dimacs_start.toNat - (marksPtr₂.toNat + marks.length) := by omega
    obtain ⟨hpre1_l, hpre1_m⟩ := hjoin_pre ρ₁ hvp.valid₁ rfl aigPtr₁ marksPtr₁ hdr₁'.dimacs_start
      hdr₁' m₁' oA (by omega) hmptr hpre_len htail_len hml1 hds1 hm1_t
    obtain ⟨hpre2_l, hpre2_m⟩ := hjoin_pre ρ₂ hvp.valid₂ hsz2 aigPtr₂ marksPtr₂ hdr₂'.dimacs_start
      hdr₂' m₂' oA haig2_tn hmptr2_eq hpre_len (by omega) hml2 hds2 hm2_t
    rw [← hk_eq, hhdr2_eq] at hpre2_l hpre2_m
    rw [hhdr2_eq] at hds2 hdl2 hd2_ge
    exact ⟨f₁, f₂, true, m₁', m₂', hdr₁', hr₁, hr₂, fun _ =>
      ⟨_, hval, hds1, hds2, hdl1, hdl2, hd1_ge, hd2_ge, hpre1_l, hpre2_l, hpre1_m, hpre2_m⟩,
      fun h => by cases h⟩

end

#assert_std3 ZSBvHdrPtrsValid
#assert_std3 zsBvValidPlacement
#assert_std3 zs_bv_hdr_extract
#assert_std3 zs_bv_3region_transfer
#assert_std3 zs_bv_blast_transfer
#assert_std3 zs_bv_coiBytes_transfer
#assert_std3 zs_bv_coi_transfer
#assert_std3 zs_bv_upgrade_marksPtr
#assert_std3 zs_bv_init_workspace_reloc
#assert_std3 zs_bv_eval_program_reloc
#assert_std3 zs_bv_coi_mark_reloc
#assert_std3 zs_bv_dimacs_write_reloc

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblastMem
