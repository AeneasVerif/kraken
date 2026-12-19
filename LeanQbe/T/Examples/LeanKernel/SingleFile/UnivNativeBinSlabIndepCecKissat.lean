/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatFail
import LeanQbe.T.Det.Frame
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack 6-Region CEC ↔ 3-Region Kissat Bridges (`SingleFile/UnivNativeBinSlabIndepCecKissat`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `ZSCecPreKittenRel`: intermediate memory relation on 6-region CEC (`ZSMemRel` on `R0..R3` +
  `mappedEq`/`scalarBytes` on `R4, R5`, implying `zsKissatWorkScalEq` on `[sub_work..work_end)`).
- `zs_cec_kissat_init_ws_512k_reloc`: runs `kissat_init_workspace` in `cecLinkedMod` on
  `"p cnf 1 0\n"` with `524288 ≤ 3456 + size 5`, unconditionally returning `ρ_i.base 4 + 2304#64`
  and establishing full `ZSMemRel (zsCecRunCfg .withKitten wh)`.
- `zs_cec_kissat_solve_bytes_reloc`: runs `kissat_solve_bytes` in `cecLinkedMod` for BOTH
  `.kissatOnly` (preserving full `ZSMemRel (zsCecRunCfg .kissatOnly wh)`) AND `.withKitten`
  (returning `ZSCecPreKittenRel` ready for the immediately-following `cec_init_kitten`!).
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
    throwError "UnivNativeBinSlabIndepCecKissat leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitWs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatPh
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissatFail

public section

/-! ## 1. `ZSCecPreKittenRel` & `ZSCecKissatSub` Geometry Helpers -/

/-- Intermediate 6-region relation between `kissat_solve_bytes` and `cec_init_kitten` in
`.withKitten` mode: full `ZSMemRel` on `R0..R3` plus `mappedEq` and `scalarBytes` on `R4, R5`
(which directly yields `zsKissatWorkScalEq` for `kissat_init_workspace`). -/
structure ZSCecPreKittenRel (wh : Bool) (ρ₁ ρ₂ : Placement) (m₁ m₂ : Mem 64) : Prop where
  dom₁ : ∀ p, (m₁.get? p).isSome = true → zsInDom (zsCecRunCfg .withKitten wh) ρ₁ p
  dom₂ : ∀ p, (m₂.get? p).isSome = true → zsInDom (zsCecRunCfg .withKitten wh) ρ₂ p
  mappedEq : ∀ r < 6, ∀ off < ρ₁.size r,
    (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome = true ↔
    (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)).isSome = true
  scalarBytes : ∀ r < 6, ∀ off < ρ₁.size r,
    (zsCecRunCfg .withKitten wh).isScalarByte r off = true →
    m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)
  ctxPtrSlots : ∀ q, (zsCecRunCtxDesc .withKitten wh).slotKind q ≠ .scal →
    ∀ v₁ v₂,
      loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ →
      loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ →
      ZSValRel (zsCecRunCfg .withKitten wh) ρ₁ ρ₂
        (.ofCellKind ((zsCecRunCtxDesc .withKitten wh).slotKind q)) i64 v₁ v₂
  ctxFieldRanges₁ : ZSFieldRangeOk ρ₁ 2 (zsCecRunCtxDesc .withKitten wh) m₁
  ctxFieldRanges₂ : ZSFieldRangeOk ρ₂ 2 (zsCecRunCtxDesc .withKitten wh) m₂

theorem ZSCecPreKittenRel.of_memRel {wh : Bool} {ρ₁ ρ₂ : Placement} {m₁ m₂ : Mem 64}
    (hm : ZSMemRel (zsCecRunCfg .withKitten wh) ρ₁ ρ₂ m₁ m₂) :
    ZSCecPreKittenRel wh ρ₁ ρ₂ m₁ m₂ where
  dom₁ := hm.dom₁
  dom₂ := hm.dom₂
  mappedEq := hm.mappedEq
  scalarBytes := hm.scalarBytes
  ctxPtrSlots := fun q hne v₁ v₂ hl1 hl2 =>
    hm.ptrSlots 2 (by cases wh <;> decide) (zsCecRunCtxDesc .withKitten wh) rfl q hne v₁ v₂ hl1 hl2
  ctxFieldRanges₁ := hm.fieldRanges₁ 2 (by cases wh <;> decide) (zsCecRunCtxDesc .withKitten wh) rfl
  ctxFieldRanges₂ := hm.fieldRanges₂ 2 (by cases wh <;> decide) (zsCecRunCtxDesc .withKitten wh) rfl

private theorem zs_cecKissatHdr_isScalarByte (opt : Bool) (off : Nat) :
    (zsCecKissatHdrDesc opt).isScalarByte off = fullM6HdrDesc.isScalarByte off := by
  unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot ZSStructDesc.slotKind
    zsCecKissatHdrDesc
  by_cases hlt : off < fullM6HdrDesc.size <;>
    by_cases h8 : 8 * (off / 8) + 8 ≤ fullM6HdrDesc.size
  · simp only [hlt, h8, ↓reduceIte, zsMapTrie_find?]
    cases fullM6HdrDesc.ptrCells.find? (off / 8) with
    | none => rfl
    | some c => cases opt <;> cases c <;> rfl
  · simp only [hlt, h8, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]

private theorem zs_cecKissatHdr_slotKind (opt : Bool) (q : Nat) :
    (zsCecKissatHdrDesc opt).slotKind q =
      (if opt then zsShiftCellRegOpt 3 5 else zsShiftCellReg 3 5) (fullM6HdrDesc.slotKind q) := by
  unfold ZSStructDesc.slotKind zsCecKissatHdrDesc
  dsimp only
  split
  · rw [zsMapTrie_find?]
    cases fullM6HdrDesc.ptrCells.find? q with
    | none => cases opt <;> rfl
    | some c => rfl
  · cases opt <;> rfl

private theorem zs_cec_to_kissatBufsOk {mode : ZSCecMode} {wh : Bool} {ρ : Placement}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten)
    (hV : ZSValidPlacement (zsCecRunCfg mode wh) ρ)
    (hsz4 : ρ.size 4 = 3456) (hcarve : ρ.base 5 = ρ.base 4 + 3456#64)
    {dimOff cnfLen : Nat} (hdim : dimOff + cnfLen ≤ ρ.size 3) :
    ZSKissatBufsOk (ρ.base 3 + BitVec.ofNat 64 dimOff) (ρ.base 4) cnfLen (3456 + ρ.size 5) := by
  have hnum : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hf3 := hV.fits 3 (by omega)
  have hf4 := hV.fits 4 (by omega)
  rw [hsz4] at hf4
  have hf5 := hV.fits 5 (by omega)
  have hnn3 := hV.nonnull 3 (by omega)
  have hnn4 := hV.nonnull 4 (by omega)
  have hal4 : (ρ.base 4).toNat % 8 = 0 :=
    hV.aligned 4 (by omega) (by rcases hmode with rfl | rfl <;> rfl)
  have htot := hV.totalSize
  have hsum : ρ.size 3 + ρ.size 4 + ρ.size 5 ≤ qbe3MaxBytes := by
    unfold zsTotalSize at htot
    rcases hmode with rfl | rfl <;> (
      simp only [zsCecRunCfg, ZSCfg.numRegions, List.length_cons, List.length_nil,
        List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil] at htot
      omega)
  have hdim_tn : (ρ.base 3 + BitVec.ofNat 64 dimOff).toNat = (ρ.base 3).toNat + dimOff :=
    hV.add_ofNat_toNat (r := 3) (by rw [hnum]; decide) (by omega)
  have hf4_3456 : (ρ.base 4).toNat + 3456 < 2 ^ 64 := hf4
  have hb5_tn : (ρ.base 5).toNat = (ρ.base 4).toNat + 3456 := by
    rw [hcarve, BitVec.toNat_add, show (3456#64 : BitVec 64).toNat = 3456 from rfl,
      Nat.mod_eq_of_lt hf4_3456]
  refine ⟨?_, hnn4, hal4, by omega, by omega, by omega, ?_⟩
  · intro h0; have hn := congrArg BitVec.toNat h0; rw [hdim_tn] at hn
    have hpos : 0 < (ρ.base 3).toNat := Nat.pos_of_ne_zero fun hz => hnn3 (BitVec.eq_of_toNat_eq hz)
    change _ = 0 at hn; omega
  · intro i j hi hj heq
    have hin3 : inRegion ρ 3 (ρ.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 i) :=
      ⟨dimOff + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
    by_cases hj4 : j < 3456
    · exact hV.disjoint 3 (by omega) 4 (by omega) (by decide) _ hin3 ⟨j, by omega, heq⟩
    · exact hV.disjoint 3 (by omega) 5 (by omega) (by decide) _ hin3
        ⟨j - 3456, by omega, by
          rw [heq, hcarve, show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, show 3456 + (j - 3456) = j by omega]⟩

private theorem zs_cec_split_sub {mode : ZSCecMode} {wh : Bool} {ρ : Placement}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten)
    (hV : ZSValidPlacement (zsCecRunCfg mode wh) ρ)
    (hsz4 : ρ.size 4 = 3456) (hcarve : ρ.base 5 = ρ.base 4 + 3456#64)
    {dimOff cnfLen : Nat} (hdim : dimOff + cnfLen ≤ ρ.size 3)
    {m : Mem 64}
    (hc_map : ∀ i < cnfLen, (m.get? (ρ.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true)
    (hw4_map : ∀ o < 3456, (m.get? (ρ.base 4 + BitVec.ofNat 64 o)).isSome = true)
    (hw5_map : ∀ o < ρ.size 5, (m.get? (ρ.base 5 + BitVec.ofNat 64 o)).isSome = true) :
    ∃ (cnfBs wBs : List UInt8) (F : Mem 64),
      let dimPtr := ρ.base 3 + BitVec.ofNat 64 dimOff
      let m_sub := (cnfBs.At dimPtr).union (wBs.At (ρ.base 4))
      cnfBs.length = cnfLen ∧
      wBs.length = 3456 + ρ.size 5 ∧
      (cnfBs.At dimPtr).inter (wBs.At (ρ.base 4)) = ∅ ∧
      m_sub.inter F = ∅ ∧
      m = m_sub.union F ∧
      (∀ i < cnfLen, m.get? (dimPtr + BitVec.ofNat 64 i) = cnfBs[i]?) ∧
      (∀ o < 3456, m.get? (ρ.base 4 + BitVec.ofNat 64 o) = wBs[o]?) ∧
      (∀ o < ρ.size 5, m.get? (ρ.base 5 + BitVec.ofNat 64 o) = wBs[3456 + o]?) ∧
      (∀ p, (m_sub.get? p).isSome = true ↔
        zsInDom kissatZSCfg (zsKissatPlacement dimPtr (ρ.base 4) cnfLen (3456 + ρ.size 5)) p) := by
  have hbuf := zs_cec_to_kissatBufsOk hmode hV hsz4 hcarve hdim
  let dimPtr := ρ.base 3 + BitVec.ofNat 64 dimOff
  have hc_is : (m.loadBytes dimPtr cnfLen).isSome := by
    rw [zs_loadBytes_isSome_iff]; intro i hi
    dsimp only [dimPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hc_map i hi
  obtain ⟨cnfBs, hcnf⟩ := Option.isSome_iff_exists.mp hc_is
  obtain ⟨hcnf_len, hcnf_get⟩ := zs_loadBytes_eq_some_iff.mp hcnf
  have hw_is : (m.loadBytes (ρ.base 4) (3456 + ρ.size 5)).isSome := by
    rw [zs_loadBytes_isSome_iff]; intro j hj
    by_cases hj4 : j < 3456
    · exact hw4_map j hj4
    · have ha : ρ.base 4 + BitVec.ofNat 64 j = ρ.base 5 + BitVec.ofNat 64 (j - 3456) := by
        rw [hcarve, show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, show 3456 + (j - 3456) = j by omega]
      rw [ha]; exact hw5_map (j - 3456) (by omega)
  obtain ⟨wBs, hw⟩ := Option.isSome_iff_exists.mp hw_is
  obtain ⟨hw_len, hw_get⟩ := zs_loadBytes_eq_some_iff.mp hw
  have hdj_cw : (cnfBs.At dimPtr).inter (wBs.At (ρ.base 4)) = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff, mem_At_iff] at hp
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hp
    exact hbuf.disj i j (hcnf_len ▸ hi) (hw_len ▸ hj) (h1.symm.trans h2)
  have hsub : ZSSubMem ((cnfBs.At dimPtr).union (wBs.At (ρ.base 4))) m := by
    intro p b hpb
    rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hpb
    cases hw_p : (wBs.At (ρ.base 4))[p]? with
    | some bw =>
      rw [hw_p, Option.some_or, Option.some.injEq] at hpb; subst hpb
      have hpm : p ∈ wBs.At (ρ.base 4) :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hw_p]; rfl)
      obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hpm
      have hfit := hbuf.work_fit
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx wBs _ j (by omega) (by omega),
        List.getElem?_eq_getElem hj, Option.some.injEq] at hw_p
      subst hw_p; rw [← ExtHashMap.get?_eq_getElem?, hw_get j (hw_len ▸ hj),
        List.getElem?_eq_getElem hj]
    | none =>
      rw [hw_p, Option.none_or] at hpb
      have hpm : p ∈ cnfBs.At dimPtr :=
        ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
      have hfit := hbuf.in_fit
      rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx cnfBs _ i (by omega) (by omega),
        List.getElem?_eq_getElem hi, Option.some.injEq] at hpb
      subst hpb; rw [← ExtHashMap.get?_eq_getElem?, hcnf_get i (hcnf_len ▸ hi),
        List.getElem?_eq_getElem hi]
  obtain ⟨F, hF⟩ := zs_subMem_exists_frame hsub
  rcases sep_iff.mp hF with ⟨a, b, hu, hdjF, rfl, rfl⟩
  refine ⟨cnfBs, wBs, F, hcnf_len, hw_len, hdj_cw, hdjF, hu.symm, ?_, ?_, ?_, ?_⟩
  · intro i hi; exact hcnf_get i hi
  · intro o ho; exact hw_get o (by omega)
  · intro o ho
    have ha : ρ.base 5 + BitVec.ofNat 64 o = ρ.base 4 + BitVec.ofNat 64 (3456 + o) := by
      rw [hcarve, show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]; exact hw_get (3456 + o) (by omega)
  · intro p; rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, mem_At_iff, mem_At_iff]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨0, by decide, i, by change i < cnfLen; omega, rfl⟩
      · by_cases hj4 : j < 3456
        · exact ⟨1, by decide, j, by change j < 3456; exact hj4, rfl⟩
        · refine ⟨2, by decide, j - 3456, by change j - 3456 < 3456 + ρ.size 5 - 3456; omega, ?_⟩
          change ρ.base 4 + BitVec.ofNat 64 j =
            (ρ.base 4 + 3456#64) + BitVec.ofNat 64 (j - 3456)
          rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, show 3456 + (j - 3456) = j by omega]
    · rintro ⟨rk, hrk, ok, hok, rfl⟩
      have hrk3 : rk = 0 ∨ rk = 1 ∨ rk = 2 := by change rk < 3 at hrk; omega
      rcases hrk3 with rfl | rfl | rfl
      · exact Or.inl ⟨ok, by change ok < cnfLen at hok; omega, rfl⟩
      · exact Or.inr ⟨ok, by change ok < 3456 at hok; omega, rfl⟩
      · refine Or.inr ⟨3456 + ok, by change ok < 3456 + ρ.size 5 - 3456 at hok; omega, ?_⟩
        change (ρ.base 4 + 3456#64) + BitVec.ofNat 64 ok = ρ.base 4 + BitVec.ofNat 64 (3456 + ok)
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem zs_storeMem_isSome_mono {m : Mem 64} {t : Ty} {a p : BitVec 64} {v : Val t}
    (hp : (m.get? p).isSome = true) : ((storeMem m t a v).get? p).isSome = true := by
  unfold storeMem
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union]
  cases ((Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt).At a)[p]? with
  | some _ => rfl
  | none => rw [Option.none_or, ← ExtHashMap.get?_eq_getElem?]; exact hp

public theorem zs_interpFlat_isSome_mono {M : Module} :
    ∀ (fuel : Nat) {rs : List Ty} {ls : List (GroupFrame rs)} {vs : List ((t : Ty) × Val t)}
      {tf : TFlat rs} {m m' : Mem 64} {r : Tup Val rs},
      interpFlat M fuel ls vs tf m = .ok r m' →
      ∀ p, (m.get? p).isSome = true → (m'.get? p).isSome = true
  | 0, _, _, _, _, _, _, _, h1, _, _ => by cases h1
  | fuel + 1, rs, ls, vs, tf, m, m', r, h1, p, hp => by
      cases tf with
      | let_ op k =>
        dsimp only [interpFlat] at h1
        cases hop : evalOp vs op with
        | none => rw [hop] at h1; cases h1
        | some opR => rw [hop] at h1; exact zs_interpFlat_isSome_mono fuel h1 p hp
      | roAddr _ _ | fnAddr _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _ =>
        dsimp only [interpFlat] at h1; cases h1
      | load t a k =>
        dsimp only [interpFlat] at h1
        cases ha : evalArg vs a with
        | none => rw [ha] at h1; cases h1
        | some av =>
          rw [ha] at h1; dsimp only at h1
          cases hl : loadVal m t av with
          | none => rw [hl] at h1; cases h1
          | some v => rw [hl] at h1; exact zs_interpFlat_isSome_mono fuel h1 p hp
      | store v a k =>
        dsimp only [interpFlat] at h1
        cases hv : evalArg vs v with
        | none => rw [hv] at h1; cases h1
        | some vv =>
          rw [hv] at h1
          cases ha : evalArg vs a with
          | none => rw [ha] at h1; cases h1
          | some av =>
            rw [ha] at h1; dsimp only at h1
            cases hl : m.loadInt av _ with
            | none => rw [hl] at h1; cases h1
            | some _ =>
              rw [hl] at h1
              exact zs_interpFlat_isSome_mono fuel h1 p (zs_storeMem_isSome_mono hp)
      | call f bs args k =>
        dsimp only [interpFlat] at h1
        cases ha : evalArgs vs args with
        | none => rw [ha] at h1; cases h1
        | some vargs =>
          rw [ha] at h1; dsimp only at h1
          cases hlk : lookupFn M f _ bs with
          | none => rw [hlk] at h1; cases h1
          | some body =>
            rw [hlk] at h1; dsimp only at h1
            cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc body) m with
            | outOfFuel | ub | exit _ _ _ => rw [hc] at h1; cases h1
            | ok rets mm =>
              rw [hc] at h1
              exact zs_interpFlat_isSome_mono fuel h1 p (zs_interpFlat_isSome_mono fuel hc p hp)
      | callTable tbl bs idx args k =>
        dsimp only [interpFlat] at h1
        cases hi : evalArg vs idx with
        | none => rw [hi] at h1; cases h1
        | some iv =>
          rw [hi] at h1
          cases ha : evalArgs vs args with
          | none => rw [ha] at h1; cases h1
          | some vargs =>
            rw [ha] at h1; dsimp only at h1
            cases htgt : tbl.targets[iv.toNat]? with
            | none => rw [htgt] at h1; cases h1
            | some fnm =>
              rw [htgt] at h1; dsimp only at h1
              cases hlk : lookupFn M fnm _ bs with
              | none => rw [hlk] at h1; cases h1
              | some body =>
                rw [hlk] at h1; dsimp only at h1
                cases hc : interpFlat M fuel [] (pushTup vargs []) (reifyFunc body) m with
                | outOfFuel | ub | exit _ _ _ => rw [hc] at h1; cases h1
                | ok rets mm =>
                  rw [hc] at h1
                  exact zs_interpFlat_isSome_mono fuel h1 p (zs_interpFlat_isSome_mono fuel hc p hp)
      | jnz c t e =>
        dsimp only [interpFlat] at h1
        cases hc : evalArg vs c with
        | none => rw [hc] at h1; cases h1
        | some b =>
          rw [hc] at h1; cases b <;> exact zs_interpFlat_isSome_mono fuel h1 p hp
      | jump j args =>
        rename_i ts
        dsimp only [interpFlat] at h1
        cases ha : evalArgs vs args with
        | none => rw [ha] at h1; cases h1
        | some vargs =>
          rw [ha] at h1; dsimp only at h1
          cases hlk : lookupLabel ls j with
          | none => rw [hlk] at h1; cases h1
          | some tgt =>
            rcases tgt with ⟨ts', b, vs_t, ls_t⟩; rw [hlk] at h1; dsimp only at h1
            cases hdec : listTyDecEq ts' ts with
            | isFalse _ => rw [hdec] at h1; cases h1
            | isTrue _ => rw [hdec] at h1; exact zs_interpFlat_isSome_mono fuel h1 p hp
      | ret vs' =>
        dsimp only [interpFlat] at h1
        cases ha : evalArgs vs vs' with
        | none => rw [ha] at h1; cases h1
        | some rets => rw [ha] at h1; cases h1; exact hp
      | group bodies k =>
        dsimp only [interpFlat] at h1
        exact zs_interpFlat_isSome_mono fuel h1 p hp
      | exit _ args =>
        dsimp only [interpFlat] at h1
        cases ha : evalArgs vs args <;> rw [ha] at h1 <;> cases h1
      | hlt => dsimp only [interpFlat] at h1; cases h1

public theorem zs_loadBytes_congr {m₁ m₂ : Mem 64} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, m₁.get? (a + BitVec.ofNat 64 j) = m₂.get? (a + BitVec.ofNat 64 j)) :
    m₁.loadBytes a n = m₂.loadBytes a n := by
  rw [mem_loadBytes_def, mem_loadBytes_def]
  exact congrArg (List.mapM id) (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

private theorem zs_cec_recombine_sub {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (zsCecRunCfg mode wh) ρ₁ ρ₂)
    (hsz4 : ρ₁.size 4 = 3456) (hcarve₁ : ρ₁.base 5 = ρ₁.base 4 + 3456#64)
    (hcarve₂ : ρ₂.base 5 = ρ₂.base 4 + 3456#64)
    {dimOff cnfLen : Nat} (hdim : dimOff + cnfLen ≤ ρ₁.size 3)
    {m₁ m₂ m_sub₁ m_sub₂ m_sub₁' m_sub₂' F₁ F₂ : Mem 64}
    (hm_orig_dom₁ : ∀ p, (m₁.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₁ p)
    (hm_orig_dom₂ : ∀ p, (m₂.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₂ p)
    (hm_orig_map : ∀ r < 6, ∀ o < ρ₁.size r,
      (m₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = true ↔
      (m₂.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = true)
    (hm_orig_scal : ∀ r < 6, ∀ o < ρ₁.size r,
      (zsCecRunCfg mode wh).isScalarByte r o = true →
      m₁.get? (ρ₁.base r + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 o))
    (hdj1 : m_sub₁.inter F₁ = ∅) (hdj2 : m_sub₂.inter F₂ = ∅)
    (hu1 : m₁ = m_sub₁.union F₁) (hu2 : m₂ = m_sub₂.union F₂)
    (hdj1' : m_sub₁'.inter F₁ = ∅) (hdj2' : m_sub₂'.inter F₂ = ∅)
    (hdom_sub₁ : ∀ p, (m_sub₁.get? p).isSome = true ↔
      zsInDom kissatZSCfg
        (zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
          cnfLen (3456 + ρ₁.size 5)) p)
    (hdom_sub₂ : ∀ p, (m_sub₂.get? p).isSome = true ↔
      zsInDom kissatZSCfg
        (zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
          cnfLen (3456 + ρ₁.size 5)) p)
    (hdom_sub₁' : ∀ p, (m_sub₁'.get? p).isSome = true →
      zsInDom kissatZSCfg
        (zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
          cnfLen (3456 + ρ₁.size 5)) p)
    (hdom_sub₂' : ∀ p, (m_sub₂'.get? p).isSome = true →
      zsInDom kissatZSCfg
        (zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
          cnfLen (3456 + ρ₁.size 5)) p)
    (hsub_map : ∀ r < 3, ∀ o <
        (zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
          cnfLen (3456 + ρ₁.size 5)).size r,
      (m_sub₁'.get? ((zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
        cnfLen (3456 + ρ₁.size 5)).base r + BitVec.ofNat 64 o)).isSome = true ↔
      (m_sub₂'.get? ((zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
        cnfLen (3456 + ρ₁.size 5)).base r + BitVec.ofNat 64 o)).isSome = true)
    (hsub_scal : ∀ r < 3, ∀ o <
        (zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
          cnfLen (3456 + ρ₁.size 5)).size r,
      kissatZSCfg.isScalarByte r o = true →
      m_sub₁'.get? ((zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
        cnfLen (3456 + ρ₁.size 5)).base r + BitVec.ofNat 64 o) =
      m_sub₂'.get? ((zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
        cnfLen (3456 + ρ₁.size 5)).base r + BitVec.ofNat 64 o))
    (hsub_mapped_r0 : ∀ o < cnfLen,
      (m_sub₁'.get? (ρ₁.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 o)).isSome = true)
    (hsub_mapped_r4 : ∀ o < 3456, (m_sub₁'.get? (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true)
    (hsub_mapped_r5 : ∀ o < ρ₁.size 5, (m_sub₁'.get? (ρ₁.base 5 + BitVec.ofNat 64 o)).isSome =
      true) :
    let m₁' := m_sub₁'.union F₁
    let m₂' := m_sub₂'.union F₂
    (∀ p, (m₁'.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₁ p) ∧
    (∀ p, (m₂'.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₂ p) ∧
    (∀ r < 6, ∀ o < ρ₁.size r,
      (m₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = true ↔
      (m₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = true) ∧
    (∀ r < 6, ∀ o < ρ₁.size r,
      (zsCecRunCfg mode wh).isScalarByte r o = true →
      m₁'.get? (ρ₁.base r + BitVec.ofNat 64 o) = m₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)) ∧
    (∀ o < ρ₁.size 2,
      m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 o) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 o) ∧
      m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 o)) ∧
    (∀ o < 3456,
      m₁'.get? (ρ₁.base 4 + BitVec.ofNat 64 o) = m_sub₁'.get? (ρ₁.base 4 + BitVec.ofNat 64 o) ∧
      m₂'.get? (ρ₂.base 4 + BitVec.ofNat 64 o) = m_sub₂'.get? (ρ₂.base 4 + BitVec.ofNat 64 o)) := by
  intro m₁' m₂'
  have hnum : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  let ρK₁ := zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
    cnfLen (3456 + ρ₁.size 5)
  let ρK₂ := zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
    cnfLen (3456 + ρ₁.size 5)
  have hsz3_2 := hvp.sameSize 3 (by omega)
  have hsz4_2 : ρ₂.size 4 = 3456 := (hvp.sameSize 4 (by omega)).symm.trans hsz4
  have hsz5_2 := hvp.sameSize 5 (by omega)
  have hget_u : ∀ {a b : Mem 64} (hdj : a.inter b = ∅) (p : BitVec 64),
      (a.union b).get? p = if (a.get? p).isSome then a.get? p else b.get? p := by
    intro a b hdj p
    rw [union_comm_of_disjoint a b hdj, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
      ExtHashMap.getElem?_union]
    cases ha : a[p]? <;> simp [ExtHashMap.get?_eq_getElem?, ha]
  have hinK_to_cec : ∀ (ρ : Placement) (hsz4' : ρ.size 4 = 3456)
      (hcarve : ρ.base 5 = ρ.base 4 + 3456#64) (hdim' : dimOff + cnfLen ≤ ρ.size 3)
      (hsz5' : ρ.size 5 = ρ₁.size 5) (p : BitVec 64),
      zsInDom kissatZSCfg
        (zsKissatPlacement (ρ.base 3 + BitVec.ofNat 64 dimOff) (ρ.base 4)
          cnfLen (3456 + ρ₁.size 5)) p →
      zsInDom (zsCecRunCfg mode wh) ρ p := by
    intro ρ hsz4' hcarve hdim' hsz5' p ⟨r, hr, o, ho, heq⟩
    subst heq
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
      match r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
    rcases hr3 with rfl | rfl | rfl
    · refine ⟨3, by omega, dimOff + o, by change o < cnfLen at ho; omega, ?_⟩
      change ρ.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 o = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · exact ⟨4, by omega, o, by change o < 3456 at ho; omega, rfl⟩
    · refine ⟨5, by omega, o, by change o < 3456 + ρ₁.size 5 - 3456 at ho; omega, ?_⟩
      change (ρ.base 4 + 3456#64) + BitVec.ofNat 64 o = ρ.base 5 + BitVec.ofNat 64 o
      rw [hcarve]
  have hF_in_cec : ∀ {a F m : Mem 64} {ρ : Placement},
      a.inter F = ∅ → m = a.union F →
      (∀ p, (m.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ p) →
      ∀ p, (F.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ p := by
    intro a F m ρ hdj hu hdm p hp
    apply hdm p; rw [hu, hget_u hdj]
    have hna : (a.get? p).isSome = false := by
      cases h : (a.get? p).isSome
      · rfl
      · exfalso
        exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj p
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
              exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [←
                ExtHashMap.get?_eq_getElem?]),
                ExtHashMap.mem_iff_isSome_getElem?.mpr (by rwa [← ExtHashMap.get?_eq_getElem?])⟩)
    rw [hna]; exact hp
  have hdom1' : ∀ p, (m₁'.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₁ p := by
    intro p hp; rw [hget_u hdj1'] at hp; split at hp
    · exact hinK_to_cec ρ₁ hsz4 hcarve₁ hdim rfl p (hdom_sub₁' p hp)
    · exact hF_in_cec hdj1 hu1 hm_orig_dom₁ p hp
  have hdom2' : ∀ p, (m₂'.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₂ p := by
    intro p hp; rw [hget_u hdj2'] at hp; split at hp
    · exact hinK_to_cec ρ₂ hsz4_2 hcarve₂ (by omega) hsz5_2.symm p (hdom_sub₂' p hp)
    · exact hF_in_cec hdj2 hu2 hm_orig_dom₂ p hp
  have hinK_iff : ∀ (r : Nat) (hr : r < 6) (o : Nat) (ho : o < ρ₁.size r),
      (zsInDom kissatZSCfg ρK₁ (ρ₁.base r + BitVec.ofNat 64 o) ↔
        (r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5) ∧
      (zsInDom kissatZSCfg ρK₂ (ρ₂.base r + BitVec.ofNat 64 o) ↔
        (r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5) := by
    have hone : ∀ (ρ : Placement) (hV : ZSValidPlacement (zsCecRunCfg mode wh) ρ)
        (hsz4' : ρ.size 4 = 3456) (hcarve : ρ.base 5 = ρ.base 4 + 3456#64)
        (hdim' : dimOff + cnfLen ≤ ρ.size 3) (hsz5' : ρ.size 5 = ρ₁.size 5)
        (r : Nat) (hr : r < 6) (o : Nat) (ho : o < ρ.size r),
        zsInDom kissatZSCfg
          (zsKissatPlacement (ρ.base 3 + BitVec.ofNat 64 dimOff) (ρ.base 4)
            cnfLen (3456 + ρ₁.size 5))
          (ρ.base r + BitVec.ofNat 64 o) ↔
        (r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5 := by
      intro ρ hV hsz4' hcarve hdim' hsz5' r hr o ho
      constructor
      · rintro ⟨rk, hrk, ok, hok, heq⟩
        have hrk3 : rk = 0 ∨ rk = 1 ∨ rk = 2 := by change rk < 3 at hrk; omega
        rcases hrk3 with rfl | rfl | rfl
        · change ok < cnfLen at hok
          change ρ.base r + BitVec.ofNat 64 o =
            ρ.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 ok at heq
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
          have hr3 : r = 3 := by
            by_cases h : r = 3; · exact h
            · exact False.elim (hV.disjoint r (by omega) 3 (by omega) h _
                ⟨o, ho, rfl⟩ ⟨dimOff + ok, by omega, heq⟩)
          subst hr3
          have hoeq := hV.add_ofNat_inj (r :=
              3) (by rw [hnum]; decide) (Nat.le_of_lt ho) (by omega) heq
          exact Or.inl ⟨rfl, by omega, by omega⟩
        · change ok < 3456 at hok
          change ρ.base r + BitVec.ofNat 64 o = ρ.base 4 + BitVec.ofNat 64 ok at heq
          have hr4 : r = 4 := by
            by_cases h : r = 4; · exact h
            · exact False.elim (hV.disjoint r (by omega) 4 (by omega) h _
                ⟨o, ho, rfl⟩ ⟨ok, by omega, heq⟩)
          exact Or.inr (Or.inl hr4)
        · change ok < 3456 + ρ₁.size 5 - 3456 at hok
          change ρ.base r + BitVec.ofNat 64 o = (ρ.base 4 + 3456#64) + BitVec.ofNat 64 ok at heq
          rw [← hcarve] at heq
          have hr5 : r = 5 := by
            by_cases h : r = 5; · exact h
            · exact False.elim (hV.disjoint r (by omega) 5 (by omega) h _
                ⟨o, ho, rfl⟩ ⟨ok, by omega, heq⟩)
          exact Or.inr (Or.inr hr5)
      · rintro (⟨rfl, h1, h2⟩ | rfl | rfl)
        · refine ⟨0, by decide, o - dimOff, by change o - dimOff < cnfLen; omega, ?_⟩
          change ρ.base 3 + BitVec.ofNat 64 o =
            ρ.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 (o - dimOff)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show dimOff + (o - dimOff) = o by omega]
        · exact ⟨1, by decide, o, by change o < 3456; omega, rfl⟩
        · refine ⟨2, by decide, o, by change o < 3456 + ρ₁.size 5 - 3456; omega, ?_⟩
          change ρ.base 5 + BitVec.ofNat 64 o = (ρ.base 4 + 3456#64) + BitVec.ofNat 64 o
          rw [hcarve]
    intro r hr o ho
    exact ⟨hone ρ₁ hvp.valid₁ hsz4 hcarve₁ hdim rfl r hr o ho,
           hone ρ₂ hvp.valid₂ hsz4_2 hcarve₂ (by omega) hsz5_2.symm r hr o
             ((hvp.sameSize r (by omega)) ▸ ho)⟩
  have hnot_in_sub : ∀ (r : Nat) (hr : r < 6) (o : Nat) (ho : o < ρ₁.size r),
      ¬ ((r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5) →
      m₁'.get? (ρ₁.base r + BitVec.ofNat 64 o) = m₁.get? (ρ₁.base r + BitVec.ofNat 64 o) ∧
      m₂'.get? (ρ₂.base r + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 o) := by
    intro r hr o ho hnot
    have ⟨hk1, hk2⟩ := hinK_iff r hr o ho
    have hna1' : (m_sub₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = false := by
      cases h : (m_sub₁'.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome
      · rfl
      · exact False.elim (hnot (hk1.mp (hdom_sub₁' _ h)))
    have hna1 : (m_sub₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome = false := by
      cases h : (m_sub₁.get? (ρ₁.base r + BitVec.ofNat 64 o)).isSome
      · rfl
      · exact False.elim (hnot (hk1.mp ((hdom_sub₁ _).mp h)))
    have hna2' : (m_sub₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = false := by
      cases h : (m_sub₂'.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome
      · rfl
      · exact False.elim (hnot (hk2.mp (hdom_sub₂' _ h)))
    have hna2 : (m_sub₂.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome = false := by
      cases h : (m_sub₂.get? (ρ₂.base r + BitVec.ofNat 64 o)).isSome
      · rfl
      · exact False.elim (hnot (hk2.mp ((hdom_sub₂ _).mp h)))
    exact ⟨by
      dsimp only [m₁']; rw [hget_u hdj1', hna1', hu1, hget_u hdj1, hna1]
      simp only [Bool.false_eq_true, ↓reduceIte],
      by
        dsimp only [m₂']; rw [hget_u hdj2', hna2', hu2, hget_u hdj2, hna2]
        simp only [Bool.false_eq_true, ↓reduceIte]⟩
  have hin_sub_eq : ∀ (r : Nat) (hr : r < 6) (o : Nat) (ho : o < ρ₁.size r),
      (r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5 →
      (∃ rk ok, rk < 3 ∧ ok < ρK₁.size rk ∧
        ρ₁.base r + BitVec.ofNat 64 o = ρK₁.base rk + BitVec.ofNat 64 ok ∧
        ρ₂.base r + BitVec.ofNat 64 o = ρK₂.base rk + BitVec.ofNat 64 ok ∧
        (m_sub₁'.get? (ρK₁.base rk + BitVec.ofNat 64 ok)).isSome = true ∧
        (m_sub₂'.get? (ρK₂.base rk + BitVec.ofNat 64 ok)).isSome = true ∧
        ((zsCecRunCfg mode wh).isScalarByte r o = true →
          kissatZSCfg.isScalarByte rk ok = true)) := by
    intro r hr o ho hin_s
    rcases hin_s with ⟨rfl, h1, h2⟩ | rfl | rfl
    · refine ⟨0, o - dimOff, by decide, by change o - dimOff < cnfLen; omega, ?_, ?_, ?_, ?_,
        fun _ => rfl⟩
      · change _ = ρ₁.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 (o - dimOff)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show dimOff + (o - dimOff) = o by omega]
      · change _ = ρ₂.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 (o - dimOff)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show dimOff + (o - dimOff) = o by omega]
      · exact hsub_mapped_r0 (o - dimOff) (by omega)
      · exact (hsub_map 0 (by decide) (o - dimOff) (by change o - dimOff < cnfLen; omega)).mp
          (hsub_mapped_r0 (o - dimOff) (by omega))
    · refine ⟨1, o, by decide, by change o < 3456; omega, rfl, rfl,
        hsub_mapped_r4 o (by omega),
        (hsub_map 1 (by decide) o (by change o < 3456; omega)).mp (hsub_mapped_r4 o (by omega)), ?_⟩
      intro hsc
      rcases hmode with rfl | rfl
      · change (zsCecKissatHdrDesc true).isScalarByte o = true at hsc
        rw [zs_cecKissatHdr_isScalarByte] at hsc; exact hsc
      · change (zsCecKissatHdrDesc false).isScalarByte o = true at hsc
        rw [zs_cecKissatHdr_isScalarByte] at hsc; exact hsc
    · refine ⟨2, o, by decide, by change o < 3456 + ρ₁.size 5 - 3456; omega,
        by change _ = (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o; rw [hcarve₁],
        by change _ = (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o; rw [hcarve₂],
        by change (m_sub₁'.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true
           rw [← hcarve₁]; exact hsub_mapped_r5 o ho, ?_, fun _ => rfl⟩
      have h1m : (m_sub₁'.get? (ρK₁.base 2 + BitVec.ofNat 64 o)).isSome = true := by
        change (m_sub₁'.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true
        rw [← hcarve₁]; exact hsub_mapped_r5 o ho
      exact (hsub_map 2 (by decide) o (by change o < 3456 + ρ₁.size 5 - 3456; omega)).mp h1m
  refine ⟨hdom1', hdom2', ?_, ?_, ?_, ?_⟩
  · intro r hr o ho
    by_cases hs : (r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5
    · obtain ⟨rk, ok, hrk, hok, he1, he2, hm1', hm2', _⟩ := hin_sub_eq r hr o ho hs
      dsimp only [m₁', m₂']; rw [hget_u hdj1', hget_u hdj2', he1, he2, hm1', hm2']
      simp only [↓reduceIte, hm1', hm2']
    · have ⟨e1, e2⟩ := hnot_in_sub r hr o ho hs
      rw [e1, e2]; exact hm_orig_map r hr o ho
  · intro r hr o ho hsc
    by_cases hs : (r = 3 ∧ dimOff ≤ o ∧ o < dimOff + cnfLen) ∨ r = 4 ∨ r = 5
    · obtain ⟨rk, ok, hrk, hok, he1, he2, hm1', hm2', hsc_k⟩ := hin_sub_eq r hr o ho hs
      dsimp only [m₁', m₂']; rw [hget_u hdj1', hget_u hdj2', he1, he2, hm1', hm2']
      simp only [↓reduceIte]; exact hsub_scal rk hrk ok hok (hsc_k hsc)
    · have ⟨e1, e2⟩ := hnot_in_sub r hr o ho hs
      rw [e1, e2]; exact hm_orig_scal r hr o ho hsc
  · intro o ho
    exact hnot_in_sub 2 (by decide) o ho (by intro h; rcases h with ⟨h, _⟩ | h | h <;> cases h)
  · intro o ho
    have hm1' := hsub_mapped_r4 o ho
    have hm2' : (m_sub₂'.get? (ρ₂.base 4 + BitVec.ofNat 64 o)).isSome = true :=
      (hsub_map 1 (by decide) o (by change o < 3456; exact ho)).mp hm1'
    dsimp only [m₁', m₂']; rw [hget_u hdj1', hget_u hdj2']
    exact ⟨by rw [hm1']; rfl, by rw [hm2']; rfl⟩

/-- Lifts `fullM6HdrDesc` pointer-slot relations (`ZSMemRel kissatZSCfg` or `ZSKissatOptRel`) into
CEC `R4` (`zsCecKissatHdrDesc false` for `.withKitten` or `zsCecKissatHdrDesc true` for
`.kissatOnly`). -/
private theorem zs_cec_hdr_ptrSlots_of_kissat {mode : ZSCecMode} {wh : Bool}
    {ρ₁ ρ₂ : Placement}
    (hcarve₁ : ρ₁.base 5 = ρ₁.base 4 + 3456#64) (hcarve₂ : ρ₂.base 5 = ρ₂.base 4 + 3456#64)
    {dimOff cnfLen : Nat} (hdim : dimOff + cnfLen ≤ ρ₁.size 3)
    {m₁' m₂' mk1' mk2' : Mem 64}
    (hr4_eq : ∀ o < 3456,
      m₁'.get? (ρ₁.base 4 + BitVec.ofNat 64 o) = mk1'.get? (ρ₁.base 4 + BitVec.ofNat 64 o) ∧
      m₂'.get? (ρ₂.base 4 + BitVec.ofNat 64 o) = mk2'.get? (ρ₂.base 4 + BitVec.ofNat 64 o))
    {q : Nat} (hq_ne : (zsCecKissatHdrDesc (mode == .kissatOnly)).slotKind q ≠ .scal)
    {v₁ v₂ : BitVec 64}
    (hl1 : loadVal m₁' i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * q)) = some v₁)
    (hl2 : loadVal m₂' i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * q)) = some v₂)
    (hsrc :
      let ρK₁ := zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
        cnfLen (3456 + ρ₁.size 5)
      let ρK₂ := zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
        cnfLen (3456 + ρ₁.size 5)
      (mode = .withKitten ∧ ZSMemRel kissatZSCfg ρK₁ ρK₂ mk1' mk2') ∨
      (mode = .kissatOnly ∧ (ZSMemRel kissatZSCfg ρK₁ ρK₂ mk1' mk2' ∨
        ZSKissatOptRel ρK₁ ρK₂ mk1' mk2'))) :
    ZSValRel (zsCecRunCfg mode wh) ρ₁ ρ₂
      (.ofCellKind ((zsCecKissatHdrDesc (mode == .kissatOnly)).slotKind q)) i64 v₁ v₂ := by
  let ρK₁ := zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
    cnfLen (3456 + ρ₁.size 5)
  let ρK₂ := zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
    cnfLen (3456 + ρ₁.size 5)
  have hq432 : q < 432 := by
    by_cases h : q < 432; · exact h
    · exfalso; apply hq_ne; unfold ZSStructDesc.slotKind zsCecKissatHdrDesc
      simp [show ¬ 8 * q + 8 ≤ fullM6HdrDesc.size by change ¬ 8 * q + 8 ≤ 3456; omega]
  have hl1' : loadVal mk1' i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
    rw [← hl1]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr4_eq (8 * q + j) (by omega)).1.symm
  have hl2' : loadVal mk2' i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
    rw [← hl2]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr4_eq (8 * q + j) (by omega)).2.symm
  have hne_k : fullM6HdrDesc.slotKind q ≠ .scal := by
    intro hsc; apply hq_ne; rw [zs_cecKissatHdr_slotKind, hsc]
    cases (mode == .kissatOnly) <;> rfl
  have hsk_kind : fullM6HdrDesc.slotKind q = .ptr 0 true ∨
      fullM6HdrDesc.slotKind q = .ptr 2 true ∨ fullM6HdrDesc.slotKind q = .optPtr 2 := by
    have hq_all : ((List.range 432).all fun k =>
        match fullM6HdrDesc.slotKind k with
        | .scal | .ptr 0 true | .ptr 2 true | .optPtr 2 => true
        | _ => false) = true := by t_kernel_rfl
    have hk_ok := List.all_eq_true.mp hq_all q (List.mem_range.mpr hq432)
    cases hk : fullM6HdrDesc.slotKind q with
    | scal => exact False.elim (hne_k hk)
    | ptr r b =>
      rw [hk] at hk_ok
      match r, b with
      | 0, true => exact Or.inl rfl
      | 2, true => exact Or.inr (Or.inl rfl)
      | 0, false | 1, _ | 2, false | _ + 3, _ => cases hk_ok
    | optPtr r =>
      rw [hk] at hk_ok
      match r with
      | 2 => exact Or.inr (Or.inr rfl)
      | 0 | 1 | _ + 3 => cases hk_ok
    | optPtrOff _ | shiftedBase _ _ | shiftedCap _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
      rw [hk] at hk_ok; cases hk_ok
  have hd0 : ρK₁.delta ρK₂ 0 = ρ₁.delta ρ₂ 3 := by
    change (ρ₂.base 3 + BitVec.ofNat 64 dimOff) - (ρ₁.base 3 + BitVec.ofNat 64 dimOff) =
      ρ₂.base 3 - ρ₁.base 3
    bv_omega
  have hd2 : ρK₁.delta ρK₂ 2 = ρ₁.delta ρ₂ 5 := by
    change (ρ₂.base 4 + 3456#64) - (ρ₁.base 4 + 3456#64) = ρ₂.base 5 - ρ₁.base 5
    rw [hcarve₁, hcarve₂]
  have hnum5 : ∀ (m : ZSCecMode), m = .withKitten ∨ m = .kissatOnly →
      (zsCecRunCfg m wh).numRegions = 6 := fun m hm => by rcases hm with rfl | rfl <;> rfl
  rcases hsrc with ⟨rfl, hzm⟩ | ⟨rfl, hzm | hopt⟩
  · have hr := hzm.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hne_k v₁ v₂ hl1' hl2'
    rw [zs_cecKissatHdr_slotKind]
    have hnum_wk : (zsCecRunCfg .withKitten wh).numRegions = 6 := rfl
    rcases hsk_kind with h0 | h2 | ho2
    · rw [h0] at hr ⊢
      simp only [show (ZSCecMode.withKitten == ZSCecMode.kissatOnly) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, zsShiftCellReg, beq_self_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
      rcases hr with ⟨_, o, _, ho_le, rfl, rfl⟩
      refine ⟨by rw [hnum_wk]; decide, dimOff + o, Nat.zero_le _,
        by change o ≤ cnfLen at ho_le; omega, ?_, ?_⟩
      · change ρ₁.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 o = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      · change ρ₂.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 o = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [h2] at hr ⊢
      simp only [show (ZSCecMode.withKitten == ZSCecMode.kissatOnly) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, zsShiftCellReg, show (2 == 0) = false from rfl,
        beq_self_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
      rcases hr with ⟨_, o, _, ho_le, rfl, rfl⟩
      refine ⟨by rw [hnum_wk]; decide, o, Nat.zero_le _,
        by change o ≤ 3456 + ρ₁.size 5 - 3456 at ho_le; omega, ?_, ?_⟩
      · change (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o = _; rw [hcarve₁]
      · change (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o = _; rw [hcarve₂]
    · rw [ho2] at hr ⊢
      simp only [show (ZSCecMode.withKitten == ZSCecMode.kissatOnly) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, zsShiftCellReg, show (2 == 0) = false from rfl,
        beq_self_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
      refine ⟨by rw [hnum_wk]; decide, ?_⟩
      rcases hr.2 with ⟨hv1, hv2⟩ | ⟨o, ho_le, rfl, rfl⟩
      · exact Or.inl ⟨hv1, hv2⟩
      · refine Or.inr ⟨o, by change o ≤ 3456 + ρ₁.size 5 - 3456 at ho_le; omega, ?_, ?_⟩
        · change (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o = _; rw [hcarve₁]
        · change (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o = _; rw [hcarve₂]
  · have hr := hzm.ptrSlots 1 (by decide) fullM6HdrDesc rfl q hne_k v₁ v₂ hl1' hl2'
    rw [zs_cecKissatHdr_slotKind]
    have hnum_ko : (zsCecRunCfg .kissatOnly wh).numRegions = 6 := rfl
    rcases hsk_kind with h0 | h2 | ho2
    · rw [h0] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, zsShiftCellRegOpt]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
      rcases hr with ⟨_, o, _, _, rfl, rfl⟩
      refine ⟨by rw [hnum_ko]; decide, Or.inr (by
        dsimp only [ρK₁, ρK₂] at hd0; rw [← hd0]; unfold Placement.delta; bv_omega)⟩
    · rw [h2] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
        Bool.false_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
      rcases hr with ⟨_, o, _, _, rfl, rfl⟩
      refine ⟨by rw [hnum_ko]; decide, Or.inr (by
        dsimp only [ρK₁, ρK₂] at hd2; rw [← hd2]; unfold Placement.delta; bv_omega)⟩
    · rw [ho2] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
        Bool.false_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
      refine ⟨by rw [hnum_ko]; decide, ?_⟩
      rcases hr.2 with ⟨hv1, hv2⟩ | ⟨o, _, rfl, rfl⟩
      · exact Or.inl (hv1.trans hv2.symm)
      · exact Or.inr (by
          dsimp only [ρK₁, ρK₂] at hd2; rw [← hd2]; unfold Placement.delta; bv_omega)
  · have hr := hopt.2 q hq432 hne_k v₁ v₂ hl1' hl2'
    rw [zs_cecKissatHdr_slotKind]
    have hnum_ko : (zsCecRunCfg .kissatOnly wh).numRegions = 6 := rfl
    rcases hsk_kind with h0 | h2 | ho2
    · rw [h0] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, zsShiftCellRegOpt]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
      exact ⟨by rw [hnum_ko]; decide, by rwa [hd0] at hr⟩
    · rw [h2] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
        Bool.false_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
      exact ⟨by rw [hnum_ko]; decide, by rwa [hd2] at hr⟩
    · rw [ho2] at hr ⊢
      simp only [beq_self_eq_true, ↓reduceIte, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
        Bool.false_eq_true]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
      exact ⟨by rw [hnum_ko]; decide, by rwa [hd2] at hr⟩

/-! ## 2. Public 6-Region Bridges: `kissat_init_workspace` (`512 KiB`) & `kissat_solve_bytes` -/

/-- Runs `kissat_init_workspace` on `"p cnf 1 0\n"` inside `cecLinkedMod` under `524288 ≤ wlen`,
returning `ρ_i.base 4 + 2304#64` and establishing FULL `ZSMemRel (zsCecRunCfg .withKitten wh)`! -/
theorem zs_cec_kissat_init_ws_512k_reloc {wh : Bool} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecRunCfg .withKitten wh) ρ₁ ρ₂)
    (hsz4 : ρ₁.size 4 = 3456)
    (hcarve₁ : ρ₁.base 5 = ρ₁.base 4 + 3456#64) (hcarve₂ : ρ₂.base 5 = ρ₂.base 4 + 3456#64)
    (h512 : 524288 ≤ 3456 + ρ₁.size 5)
    {dimOff : Nat} (hdim : dimOff + 10 ≤ ρ₁.size 3)
    {m₁ m₂ : Mem 64} (hm : ZSCecPreKittenRel wh ρ₁ ρ₂ m₁ m₂)
    (hdim_bytes : ∀ i (hi : i < 10),
      m₁.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + i)) = some (zsCecKittenDimacs[i]'hi))
    (hw4_map : ∀ o < 3456, (m₁.get? (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true)
    (hw5_map : ∀ o < ρ₁.size 5, (m₁.get? (ρ₁.base 5 + BitVec.ofNat 64 o)).isSome = true) :
    let fnIw : Fn := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
      Src.Internal.kissat_init_workspace_body⟩
    let dimPtr₁ := ρ₁.base 3 + BitVec.ofNat 64 dimOff
    let dimPtr₂ := ρ₂.base 3 + BitVec.ofNat 64 dimOff
    let avail := BitVec.ofNat 64 (3456 + ρ₁.size 5)
    ∃ f₁ f₂ m₁' m₂',
      interpFn cecLinkedMod f₁ fnIw (dimPtr₁, dimPtr₁ +
        10#64, ρ₁.base 4, avail, 1000000#64, ()) m₁ =
        .ok (ρ₁.base 4 + 2304#64, ()) m₁' ∧
      interpFn cecLinkedMod f₂ fnIw (dimPtr₂, dimPtr₂ +
        10#64, ρ₂.base 4, avail, 1000000#64, ()) m₂ =
        .ok (ρ₂.base 4 + 2304#64, ()) m₂' ∧
      (∀ off < ρ₁.size 2,
        m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 off) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 off) ∧
        m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 off)) ∧
      ZSMemRel (zsCecRunCfg .withKitten wh) ρ₁ ρ₂ m₁' m₂' := by
  intro fnIw dimPtr₁ dimPtr₂ avail
  have hnum : (zsCecRunCfg .withKitten wh).numRegions = 6 := rfl
  have hsz3_2 := hvp.sameSize 3 (by omega)
  have hsz4_2 : ρ₂.size 4 = 3456 := (hvp.sameSize 4 (by omega)).symm.trans hsz4
  have hsz5_2 := hvp.sameSize 5 (by omega)
  have hdim_m1 : ∀ i < 10, (m₁.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true :=
    fun i hi => by rw [hdim_bytes i hi]; rfl
  have hdim_m2 : ∀ i < 10, (m₂.get? (ρ₂.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true :=
    fun i hi => (hm.mappedEq 3 (by decide) (dimOff + i) (by omega)).mp (hdim_m1 i hi)
  have hw4_m2 : ∀ o < 3456, (m₂.get? (ρ₂.base 4 + BitVec.ofNat 64 o)).isSome = true :=
    fun o ho => (hm.mappedEq 4 (by decide) o (by omega)).mp (hw4_map o ho)
  have hw5_m2 : ∀ o < ρ₂.size 5, (m₂.get? (ρ₂.base 5 + BitVec.ofNat 64 o)).isSome = true :=
    fun o ho => (hm.mappedEq 5 (by decide) o (by omega)).mp (hw5_map o (by omega))
  obtain ⟨c1, w1, F1, hc1_l, hw1_l, hdj_cw1, hdj1, hu1, hgc1, hgw4_1, hgw5_1, hdom_s1⟩ :=
    zs_cec_split_sub (Or.inr rfl) hvp.valid₁ hsz4 hcarve₁ hdim hdim_m1 hw4_map hw5_map
  obtain ⟨c2, w2, F2, hc2_l, hw2_l, hdj_cw2, hdj2, hu2, hgc2, hgw4_2, hgw5_2, hdom_s2⟩ :=
    zs_cec_split_sub (Or.inr rfl) hvp.valid₂ hsz4_2 hcarve₂ (by omega) hdim_m2 hw4_m2 hw5_m2
  have hc1_eq : c1 = zsCecKittenDimacs := by
    apply List.ext_getElem (by rw [hc1_l]; rfl)
    intro i hi _
    have hi10 : i < 10 := by omega
    have h1 := hgc1 i hi10
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hdim_bytes i hi10,
      List.getElem?_eq_getElem hi] at h1
    exact (Option.some.inj h1).symm
  have hc2_eq : c2 = zsCecKittenDimacs := by
    apply List.ext_getElem (by rw [hc2_l]; rfl)
    intro i hi _
    have hi10 : i < 10 := by omega
    have h2 := hgc2 i hi10
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem?_eq_getElem hi] at h2
    have hsc := hm.scalarBytes 3 (by decide) (dimOff + i) (by omega) rfl
    rw [hdim_bytes i hi10, h2] at hsc; exact (Option.some.inj hsc).symm
  subst hc1_eq; subst hc2_eq
  have hw_eq : zsKissatWorkScalEq w1 w2 := by
    refine ⟨by omega, fun i h1 h2 => ?_, fun i h1 h2 hsc => ?_⟩
    · have hsc5 := hm.scalarBytes 5 (by decide) (i - 3456) (by omega) rfl
      rw [hgw5_1 (i - 3456) (by omega), hgw5_2 (i - 3456) (by omega),
        show 3456 + (i - 3456) = i by omega] at hsc5
      exact hsc5
    · have hsc4 : (zsCecRunCfg .withKitten wh).isScalarByte 4 i = true := by
        change (zsCecKissatHdrDesc false).isScalarByte i = true
        rw [zs_cecKissatHdr_isScalarByte]; exact hsc
      have heq4 := hm.scalarBytes 4 (by decide) i (by omega) hsc4
      rw [hgw4_1 i h2, hgw4_2 i h2] at heq4
      exact heq4
  have hbuf1 := zs_cec_to_kissatBufsOk (Or.inr rfl) hvp.valid₁ hsz4 hcarve₁ hdim
  have hbuf2 := zs_cec_to_kissatBufsOk (Or.inr rfl) hvp.valid₂ hsz4_2 hcarve₂
    (dimOff := dimOff) (cnfLen := 10) (by omega)
  rw [← hsz5_2] at hbuf2
  let ρC := zsKissatCanonPlacement 10 (3456 + ρ₁.size 5)
  let ρK₁ := zsKissatPlacement dimPtr₁ (ρ₁.base 4) 10 (3456 + ρ₁.size 5)
  let ρK₂ := zsKissatPlacement dimPtr₂ (ρ₂.base 4) 10 (3456 + ρ₁.size 5)
  have hV_c := zsValidPlacement_kissatCanon hbuf1.total_le (by omega)
  have hV_k1 := zsValidPlacement_kissat hbuf1 (by omega)
  have hV_k2 := zsValidPlacement_kissat hbuf2 (by omega)
  have hvp_c1 : ZSValidPair kissatZSCfg ρC ρK₁ := ⟨hV_c, hV_k1, fun r hr => by
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
      match r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
    rcases hr3 with rfl | rfl | rfl <;> rfl⟩
  have hvp_c2 : ZSValidPair kissatZSCfg ρC ρK₂ := ⟨hV_c, hV_k2, fun r hr => by
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
      match r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
    rcases hr3 with rfl | rfl | rfl <;> rfl⟩
  have hgap2 := zsKissatCanon_gap2_fwd hbuf1.total_le (by omega)
  obtain ⟨fc1, fk1, ok1, mc1', mk1', hrc1, hrk1, hok1⟩ :=
    kissat_init_workspace_zs_reloc_canon (cnfBytes :=
      zsCecKittenDimacs) hvp_c1 rfl rfl rfl hgap2 rfl
      (by change w1.length = 3456 + (3456 + ρ₁.size 5 - 3456); omega)
      (by change w1.length = 3456 + (3456 + ρ₁.size 5 - 3456); omega)
      (zsKissatWorkScalEq.refl w1) 1000000#64
  obtain ⟨fc2, fk2, ok2, mc2', mk2', hrc2, hrk2, hok2⟩ :=
    kissat_init_workspace_zs_reloc_canon (cnfBytes :=
      zsCecKittenDimacs) hvp_c2 rfl rfl rfl hgap2 rfl
      (by change w1.length = 3456 + (3456 + ρ₁.size 5 - 3456); omega)
      (by change w2.length = 3456 + (3456 + ρ₁.size 5 - 3456); omega)
      hw_eq 1000000#64
  have hsz_add : 3456 + ρC.size 2 = 3456 + ρ₁.size 5 := by
    change 3456 + (3456 + ρ₁.size 5 - 3456) = _; omega
  rw [hsz_add] at hrc1 hrk1 hrc2 hrk2
  have hok1_t : ok1 = true := by
    have hfit1 := hbuf1.work_fit
    have hr := zs_cec_init_ws_512k_ne_zero (by omega) hbuf1.in_fit (by omega) hdj_cw1
      (by rw [← hw1_l] at hrk1; exact hrk1)
    cases ok1
    · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have hn := congrArg BitVec.toNat hr.symm
      rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hn; change _ = 0 at hn; omega
    · rfl
  subst hok1_t
  have hok2_t : ok2 = true := by
    have hfit2 := hbuf2.work_fit
    have hw2_eq : w2.length = 3456 + ρ₁.size 5 := by omega
    have hr := zs_cec_init_ws_512k_ne_zero (by omega) hbuf2.in_fit (by omega) hdj_cw2
      (by rw [← hw2_eq] at hrk2; exact hrk2)
    cases ok2
    · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have hn := congrArg BitVec.toNat hr.symm
      rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hn; change _ = 0 at hn; omega
    · rfl
  subst hok2_t
  simp only [↓reduceIte] at hrc1 hrk1 hrc2 hrk2
  have heq_mc : mc1' = mc2' := (interpFn_ok_eq hrc1 hrc2).2
  subst heq_mc
  have hno_opt_k : kissatZSCfg.noOptPtrOff = true := by t_kernel_rfl
  have hm_k12 : ZSMemRel kissatZSCfg ρK₁ ρK₂ mk1' mk2' :=
    ZSMemRel.trans hV_c (fun r hr => (hvp_c1.sameSize r hr).symm)
      (fun _ hr _ hsd q r' => ZSCfg.noOptPtrOff_sound hno_opt_k hr hsd q r')
      (ZSMemRel.symm hvp_c1.sameSize (hok1 rfl)) (hok2 rfl)
  obtain ⟨hdj1', hfr1⟩ := interpFn_frame (M := kissatModule) (F := F1) hdj1 hrk1
  obtain ⟨hdj2', hfr2⟩ := interpFn_frame (M := kissatModule) (F := F2) hdj2 hrk2
  rw [← hu1] at hfr1; rw [← hu2] at hfr2
  have hmk1'_mapped :
      (∀ o < 10, (mk1'.get? (dimPtr₁ + BitVec.ofNat 64 o)).isSome = true) ∧
      (∀ o < 3456, (mk1'.get? (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true) ∧
      (∀ o < ρ₁.size 5, (mk1'.get? (ρ₁.base 5 + BitVec.ofNat 64 o)).isSome = true) := by
    have hmono := zs_interpFlat_isSome_mono fk1 hrk1
    refine ⟨fun o ho => hmono _ ((hdom_s1 _).mpr ⟨0, by decide, o, by change o < 10; exact ho,
        rfl⟩),
      fun o ho => hmono _ ((hdom_s1 _).mpr ⟨1, by decide, o, by change o < 3456; exact ho, rfl⟩),
      fun o ho => hmono _ ((hdom_s1 _).mpr ⟨2, by decide, o,
        by change o < 3456 + ρ₁.size 5 - 3456; omega,
        by change ρ₁.base 5 + BitVec.ofNat 64 o = (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o
           rw [hcarve₁]⟩)⟩
  rw [← hsz5_2] at hdom_s2
  obtain ⟨hd1', hd2', hmap', hscal', hr2_eq, hr4_eq⟩ :=
    zs_cec_recombine_sub (Or.inr rfl) hvp hsz4 hcarve₁ hcarve₂ hdim
      hm.dom₁ hm.dom₂ hm.mappedEq hm.scalarBytes
      hdj1 hdj2 hu1 hu2 hdj1' hdj2' hdom_s1 hdom_s2
      hm_k12.dom₁ hm_k12.dom₂ hm_k12.mappedEq hm_k12.scalarBytes
      hmk1'_mapped.1 hmk1'_mapped.2.1 hmk1'_mapped.2.2
  refine ⟨fk1, fk2, mk1'.union F1, mk2'.union F2,
    zs_kissat_to_cecLinkedMod hfr1, zs_kissat_to_cecLinkedMod hfr2, hr2_eq,
    ⟨hd1', hd2', hmap', hscal', ?_, ?_, ?_⟩⟩
  · intro r hr sd hsd q hq_ne v₁ v₂ hl1 hl2
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    unfold ZSCfg.struct? zsCecRunCfg at hsd
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hsd
    · cases hsd
    · cases hsd
      have hq30 : q < 30 := by
        by_cases h : q < 30; · exact h
        · exfalso; apply hq_ne; unfold ZSStructDesc.slotKind zsCecRunCtxDesc
          simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      have hl1' : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
        rw [← hl1]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).1.symm
      have hl2' : loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
        rw [← hl2]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).2.symm
      exact hm.ctxPtrSlots q hq_ne v₁ v₂ hl1' hl2'
    · cases hsd
    · cases hsd
      exact zs_cec_hdr_ptrSlots_of_kissat (mode := .withKitten) hcarve₁ hcarve₂ hdim hr4_eq hq_ne
        hl1 hl2 (Or.inl ⟨rfl, hm_k12⟩)
    · cases hsd
  · intro r hr sd hsd fr hfr hle bs hbs
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    unfold ZSCfg.struct? zsCecRunCfg at hsd
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hsd
    · cases hsd
    · cases hsd
      have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
      have hbs' : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).1.symm
      exact hm.ctxFieldRanges₁ fr hfr hle bs hbs'
    · cases hsd
    · cases hsd; cases hfr
    · cases hsd
  · intro r hr sd hsd fr hfr hle bs hbs
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    unfold ZSCfg.struct? zsCecRunCfg at hsd
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hsd
    · cases hsd
    · cases hsd
      have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
      have hbs' : m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
        rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).2.symm
      exact hm.ctxFieldRanges₂ fr hfr hle bs hbs'
    · cases hsd
    · cases hsd; cases hfr
    · cases hsd

/-- Optional pointer-slot relation on `R4` (`FullHdr`, `432` 8-byte slots) sufficient for
`kissat_init_workspace = 0#64` fallback preservation (`ZSKissatOptRel`). -/
@[expose] def ZSCecR4OptSlots (ρ₁ ρ₂ : Placement) (m₁ m₂ : Mem 64) : Prop :=
  ∀ q < 432, fullM6HdrDesc.slotKind q ≠ .scal → ∀ v₁ v₂,
    loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * q)) = some v₁ →
    loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * q)) = some v₂ →
    match fullM6HdrDesc.slotKind q with
    | .ptr 0 _ => v₁ = v₂ ∨ v₂ = v₁ + ρ₁.delta ρ₂ 3
    | .ptr 2 _ | .optPtr 2 => v₁ = v₂ ∨ v₂ = v₁ + ρ₁.delta ρ₂ 5
    | _ => True

private theorem zs_cec_build_optRel_in {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten)
    {ρ₁ ρ₂ : Placement} (hsz4 : ρ₁.size 4 = 3456)
    (hcarve₁ : ρ₁.base 5 = ρ₁.base 4 + 3456#64) (hcarve₂ : ρ₂.base 5 = ρ₂.base 4 + 3456#64)
    {dimOff : Nat} {cnfBs w1 w2 : List UInt8}
    (hdim : dimOff + cnfBs.length ≤ ρ₁.size 3)
    {m₁ m₂ F₁ F₂ : Mem 64}
    (hm_scal : ∀ r < 6, ∀ off < ρ₁.size r, (zsCecRunCfg mode wh).isScalarByte r off = true →
      m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 off))
    (hopt4 : ZSCecR4OptSlots ρ₁ ρ₂ m₁ m₂)
    (hdom_s1 : ∀ p, (((cnfBs.At (ρ₁.base 3 +
      BitVec.ofNat 64 dimOff)).union (w1.At (ρ₁.base 4))).get? p).isSome = true ↔
      zsInDom kissatZSCfg (zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
        cnfBs.length (3456 + ρ₁.size 5)) p)
    (hdom_s2 : ∀ p, (((cnfBs.At (ρ₂.base 3 +
      BitVec.ofNat 64 dimOff)).union (w2.At (ρ₂.base 4))).get? p).isSome = true ↔
      zsInDom kissatZSCfg (zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
        cnfBs.length (3456 + ρ₁.size 5)) p)
    (hdj1 : ((cnfBs.At (ρ₁.base 3 + BitVec.ofNat 64 dimOff)).union (w1.At (ρ₁.base 4))).inter F₁ =
      ∅)
    (hdj2 : ((cnfBs.At (ρ₂.base 3 + BitVec.ofNat 64 dimOff)).union (w2.At (ρ₂.base 4))).inter F₂ =
      ∅)
    (hu1 : m₁ =
      ((cnfBs.At (ρ₁.base 3 + BitVec.ofNat 64 dimOff)).union (w1.At (ρ₁.base 4))).union F₁)
    (hu2 : m₂ =
      ((cnfBs.At (ρ₂.base 3 + BitVec.ofNat 64 dimOff)).union (w2.At (ρ₂.base 4))).union F₂) :
    ZSKissatOptRel
      (zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
        cnfBs.length (3456 + ρ₁.size 5))
      (zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
        cnfBs.length (3456 + ρ₁.size 5))
      ((cnfBs.At (ρ₁.base 3 + BitVec.ofNat 64 dimOff)).union (w1.At (ρ₁.base 4)))
      ((cnfBs.At (ρ₂.base 3 + BitVec.ofNat 64 dimOff)).union (w2.At (ρ₂.base 4))) := by
  have hnum : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  let ρK₁ := zsKissatPlacement (ρ₁.base 3 + BitVec.ofNat 64 dimOff) (ρ₁.base 4)
    cnfBs.length (3456 + ρ₁.size 5)
  let ρK₂ := zsKissatPlacement (ρ₂.base 3 + BitVec.ofNat 64 dimOff) (ρ₂.base 4)
    cnfBs.length (3456 + ρ₁.size 5)
  let m_sub₁ := (cnfBs.At (ρ₁.base 3 + BitVec.ofNat 64 dimOff)).union (w1.At (ρ₁.base 4))
  let m_sub₂ := (cnfBs.At (ρ₂.base 3 + BitVec.ofNat 64 dimOff)).union (w2.At (ρ₂.base 4))
  have hget_sub : ∀ {a F m : Mem 64} (hdj : a.inter F = ∅) (hu : m = a.union F) (p : BitVec 64),
      (a.get? p).isSome = true → a.get? p = m.get? p := by
    intro a F m hdj hu p hp
    rw [hu, union_comm_of_disjoint a F hdj, ExtHashMap.get?_eq_getElem?,
      ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases ha : a[p]? with
    | none => rw [ExtHashMap.get?_eq_getElem?, ha] at hp; cases hp
    | some v => rw [Option.some_or]
  have hsub_eq1 : ∀ (r : Nat), r < 3 → ∀ o < ρK₁.size r,
      m_sub₁.get? (ρK₁.base r + BitVec.ofNat 64 o) = m₁.get? (ρK₁.base r + BitVec.ofNat 64 o) :=
    fun r hr o ho => hget_sub hdj1 hu1 _ ((hdom_s1 _).mpr ⟨r, hr, o, ho, rfl⟩)
  have hsub_eq2 : ∀ (r : Nat), r < 3 → ∀ o < ρK₁.size r,
      m_sub₂.get? (ρK₂.base r + BitVec.ofNat 64 o) = m₂.get? (ρK₂.base r + BitVec.ofNat 64 o) :=
    fun r hr o ho => hget_sub hdj2 hu2 _ ((hdom_s2 _).mpr ⟨r, hr, o, ho, rfl⟩)
  refine ⟨⟨fun p hp => (hdom_s1 p).mp hp, fun p hp => (hdom_s2 p).mp hp, ?_, ?_,
      fun h => by cases h⟩, ?_⟩
  · intro r hr o ho
    rw [(hdom_s1 _).mpr ⟨r, hr, o, ho, rfl⟩, (hdom_s2 _).mpr ⟨r, hr, o, ho, rfl⟩]
  · intro r hr o ho hsc
    rw [hsub_eq1 r hr o ho, hsub_eq2 r hr o ho]
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
      match r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
    rcases hr3 with rfl | rfl | rfl
    · change m₁.get? (ρ₁.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 o) =
        m₂.get? (ρ₂.base 3 + BitVec.ofNat 64 dimOff + BitVec.ofNat 64 o)
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm_scal 3 (by decide) (dimOff + o) (by change o < cnfBs.length at ho; omega)
        (by rcases hmode with rfl | rfl <;> rfl)
    · change m₁.get? (ρ₁.base 4 + BitVec.ofNat 64 o) = m₂.get? (ρ₂.base 4 + BitVec.ofNat 64 o)
      refine hm_scal 4 (by decide) o (by change o < 3456 at ho; omega) ?_
      rcases hmode with rfl | rfl
      · change (zsCecKissatHdrDesc true).isScalarByte o = true
        rw [zs_cecKissatHdr_isScalarByte]; exact hsc
      · change (zsCecKissatHdrDesc false).isScalarByte o = true
        rw [zs_cecKissatHdr_isScalarByte]; exact hsc
    · change m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o) =
        m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o)
      rw [← hcarve₁, ← hcarve₂]
      exact hm_scal 5 (by decide) o (by change o < 3456 + ρ₁.size 5 - 3456 at ho; omega)
        (by rcases hmode with rfl | rfl <;> rfl)
  · intro q hq hne v₁ v₂ hl1 hl2
    have hl1' : loadVal m₁ i64 (ρ₁.base 4 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
      rw [← hl1]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
      change m₁.get? (ρ₁.base 4 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j) =
        m_sub₁.get? (ρ₁.base 4 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hsub_eq1 1 (by decide) (8 * q + j) (by change 8 * q + j < 3456; omega)).symm
    have hl2' : loadVal m₂ i64 (ρ₂.base 4 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
      rw [← hl2]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
      change m₂.get? (ρ₂.base 4 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j) =
        m_sub₂.get? (ρ₂.base 4 + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hsub_eq2 1 (by decide) (8 * q + j) (by change 8 * q + j < 3456; omega)).symm
    have hsk_kind : fullM6HdrDesc.slotKind q = .ptr 0 true ∨
        fullM6HdrDesc.slotKind q = .ptr 2 true ∨ fullM6HdrDesc.slotKind q = .optPtr 2 := by
      have hq_all : ((List.range 432).all fun k =>
          match fullM6HdrDesc.slotKind k with
          | .scal | .ptr 0 true | .ptr 2 true | .optPtr 2 => true
          | _ => false) = true := by t_kernel_rfl
      have hk_ok := List.all_eq_true.mp hq_all q (List.mem_range.mpr hq)
      cases hk : fullM6HdrDesc.slotKind q with
      | scal => exact False.elim (hne hk)
      | ptr r b =>
        rw [hk] at hk_ok
        match r, b with
        | 0, true => exact Or.inl rfl
        | 2, true => exact Or.inr (Or.inl rfl)
        | 0, false | 1, _ | 2, false | _ + 3, _ => cases hk_ok
      | optPtr r =>
        rw [hk] at hk_ok
        match r with
        | 2 => exact Or.inr (Or.inr rfl)
        | 0 | 1 | _ + 3 => cases hk_ok
      | optPtrOff _ | shiftedBase _ _ | shiftedCap _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
        rw [hk] at hk_ok; cases hk_ok
    have hd0 : ρ₁.delta ρ₂ 3 = ρK₁.delta ρK₂ 0 := by
      change ρ₂.base 3 - ρ₁.base 3 =
        (ρ₂.base 3 + BitVec.ofNat 64 dimOff) - (ρ₁.base 3 + BitVec.ofNat 64 dimOff)
      bv_omega
    have hd2 : ρ₁.delta ρ₂ 5 = ρK₁.delta ρK₂ 2 := by
      change ρ₂.base 5 - ρ₁.base 5 = (ρ₂.base 4 + 3456#64) - (ρ₁.base 4 + 3456#64)
      rw [hcarve₁, hcarve₂]
    have hr := hopt4 q hq hne v₁ v₂ hl1' hl2'
    dsimp only [ρK₁, ρK₂] at hd0 hd2
    rcases hsk_kind with h0 | h2 | ho2
    · rw [h0] at hr ⊢; dsimp only at hr ⊢; rw [← hd0]; exact hr
    · rw [h2] at hr ⊢; dsimp only at hr ⊢; rw [← hd2]; exact hr
    · rw [ho2] at hr ⊢; dsimp only at hr ⊢; rw [← hd2]; exact hr

private theorem zs_cec_r4_optSlots_of_kissatOnly {wh : Bool} {ρ₁ ρ₂ : Placement} {m₁ m₂ : Mem 64}
    (hm : ZSMemRel (zsCecRunCfg .kissatOnly wh) ρ₁ ρ₂ m₁ m₂) :
    ZSCecR4OptSlots ρ₁ ρ₂ m₁ m₂ := by
  intro q _ hne_k v₁ v₂ hl1 hl2
  have hne4 : (zsCecKissatHdrDesc true).slotKind q ≠ .scal := by
    rw [zs_cecKissatHdr_slotKind]
    cases hsk : fullM6HdrDesc.slotKind q with
    | scal => exact False.elim (hne_k hsk)
    | _ => intro h; cases h
  have h4lt : 4 < (zsCecRunCfg .kissatOnly wh).numRegions := by cases wh <;> decide
  have hr := hm.ptrSlots 4 h4lt (zsCecKissatHdrDesc true) rfl q hne4 v₁ v₂ hl1 hl2
  rw [zs_cecKissatHdr_slotKind] at hr
  cases hsk : fullM6HdrDesc.slotKind q with
  | ptr r b =>
    match r with
    | 0 =>
      rw [hsk] at hr
      dsimp only [zsShiftCellRegOpt, beq_self_eq_true, ↓reduceIte,
        ZSRKind.ofCellKind, ZSValRel, i64] at hr
      exact hr.2
    | 2 =>
      rw [hsk] at hr
      dsimp only [zsShiftCellRegOpt, show (2 == 0) = false from rfl, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, ZSRKind.ofCellKind, ZSValRel, i64] at hr
      exact hr.2
    | 1 | _ + 3 => trivial
  | optPtr r =>
    match r with
    | 2 =>
      rw [hsk] at hr
      dsimp only [zsShiftCellRegOpt, show (2 == 0) = false from rfl, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, ZSRKind.ofCellKind, ZSValRel, i64] at hr
      exact hr.2
    | 0 | 1 | _ + 3 => trivial
  | _ => trivial

/-- Runs `kissat_solve_bytes` inside `cecLinkedMod` for BOTH `.kissatOnly` (preserving full
`ZSMemRel (zsCecRunCfg .kissatOnly wh)`) AND `.withKitten` (from `ZSCecPreKittenRel ∧
ZSCecR4OptSlots`,
returning `ZSCecPreKittenRel wh` ready for the immediately-following `cec_init_kitten`)! -/
theorem zs_cec_kissat_solve_bytes_reloc {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten)
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair (zsCecRunCfg mode wh) ρ₁ ρ₂)
    (hsz4 : ρ₁.size 4 = 3456)
    (hcarve₁ : ρ₁.base 5 = ρ₁.base 4 + 3456#64) (hcarve₂ : ρ₂.base 5 = ρ₂.base 4 + 3456#64)
    {dimOff cnfLen : Nat} (hdim : dimOff + cnfLen ≤ ρ₁.size 3)
    {m₁ m₂ : Mem 64}
    (hm : match mode with
      | .kissatOnly => ZSMemRel (zsCecRunCfg .kissatOnly wh) ρ₁ ρ₂ m₁ m₂
      | .withKitten => ZSCecPreKittenRel wh ρ₁ ρ₂ m₁ m₂ ∧ ZSCecR4OptSlots ρ₁ ρ₂ m₁ m₂
      | .noKissat => True)
    (hdim_map : ∀ i < cnfLen, (m₁.get? (ρ₁.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true)
    (hw4_map : ∀ o < 3456, (m₁.get? (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true)
    (hw5_map : ∀ o < ρ₁.size 5, (m₁.get? (ρ₁.base 5 + BitVec.ofNat 64 o)).isSome = true)
    (fuel : BitVec 64) :
    let fnSb : Fn := ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
      Src.Search.kissat_solve_bytes_body⟩
    let dimPtr₁ := ρ₁.base 3 + BitVec.ofNat 64 dimOff
    let dimPtr₂ := ρ₂.base 3 + BitVec.ofNat 64 dimOff
    let avail := BitVec.ofNat 64 (3456 + ρ₁.size 5)
    ∃ f₁ f₂ r m₁' m₂',
      interpFn cecLinkedMod f₁ fnSb
        (dimPtr₁, BitVec.ofNat 64 cnfLen, ρ₁.base 4, avail, fuel, ()) m₁ = .ok (r, ()) m₁' ∧
      interpFn cecLinkedMod f₂ fnSb
        (dimPtr₂, BitVec.ofNat 64 cnfLen, ρ₂.base 4, avail, fuel, ()) m₂ = .ok (r, ()) m₂' ∧
      (∀ off < ρ₁.size 2,
        m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 off) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 off) ∧
        m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 off)) ∧
      (match mode with
       | .kissatOnly => ZSMemRel (zsCecRunCfg .kissatOnly wh) ρ₁ ρ₂ m₁' m₂'
       | .withKitten => ZSCecPreKittenRel wh ρ₁ ρ₂ m₁' m₂'
       | .noKissat => True) := by
  intro fnSb dimPtr₁ dimPtr₂ avail
  have hnum : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hm_dom₁ : ∀ p, (m₁.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₁ p := by
    rcases hmode with rfl | rfl
    · exact hm.dom₁
    · exact hm.1.dom₁
  have hm_dom₂ : ∀ p, (m₂.get? p).isSome = true → zsInDom (zsCecRunCfg mode wh) ρ₂ p := by
    rcases hmode with rfl | rfl
    · exact hm.dom₂
    · exact hm.1.dom₂
  have hm_mapEq : ∀ r < 6, ∀ off < ρ₁.size r,
      (m₁.get? (ρ₁.base r + BitVec.ofNat 64 off)).isSome = true ↔
      (m₂.get? (ρ₂.base r + BitVec.ofNat 64 off)).isSome = true := by
    rcases hmode with rfl | rfl
    · exact fun r hr => hm.mappedEq r (by rw [hnum]; exact hr)
    · exact hm.1.mappedEq
  have hm_scal : ∀ r < 6, ∀ off < ρ₁.size r, (zsCecRunCfg mode wh).isScalarByte r off = true →
      m₁.get? (ρ₁.base r + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base r + BitVec.ofNat 64 off) := by
    rcases hmode with rfl | rfl
    · exact fun r hr => hm.scalarBytes r (by rw [hnum]; exact hr)
    · exact hm.1.scalarBytes
  have hm_ctxPtr : ∀ q, (zsCecRunCtxDesc mode wh).slotKind q ≠ .scal → ∀ v₁ v₂,
      loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ →
      loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ →
      ZSValRel (zsCecRunCfg mode wh) ρ₁ ρ₂
        (.ofCellKind ((zsCecRunCtxDesc mode wh).slotKind q)) i64 v₁ v₂ := by
    rcases hmode with rfl | rfl
    · exact hm.ptrSlots 2 (by rw [hnum]; decide) (zsCecRunCtxDesc .kissatOnly wh) rfl
    · exact hm.1.ctxPtrSlots
  have hm_fr₁ : ZSFieldRangeOk ρ₁ 2 (zsCecRunCtxDesc mode wh) m₁ := by
    rcases hmode with rfl | rfl
    · exact hm.fieldRanges₁ 2 (by rw [hnum]; decide) _ rfl
    · exact hm.1.ctxFieldRanges₁
  have hm_fr₂ : ZSFieldRangeOk ρ₂ 2 (zsCecRunCtxDesc mode wh) m₂ := by
    rcases hmode with rfl | rfl
    · exact hm.fieldRanges₂ 2 (by rw [hnum]; decide) _ rfl
    · exact hm.1.ctxFieldRanges₂
  have hopt4 : ZSCecR4OptSlots ρ₁ ρ₂ m₁ m₂ := by
    rcases hmode with rfl | rfl
    · exact zs_cec_r4_optSlots_of_kissatOnly hm
    · exact hm.2
  have hsz3_2 := hvp.sameSize 3 (by omega)
  have hsz4_2 : ρ₂.size 4 = 3456 := (hvp.sameSize 4 (by omega)).symm.trans hsz4
  have hsz5_2 := hvp.sameSize 5 (by omega)
  have hdim_m2 : ∀ i < cnfLen, (m₂.get? (ρ₂.base 3 + BitVec.ofNat 64 (dimOff + i))).isSome = true :=
    fun i hi => (hm_mapEq 3 (by decide) (dimOff + i) (by omega)).mp (hdim_map i hi)
  have hw4_m2 : ∀ o < 3456, (m₂.get? (ρ₂.base 4 + BitVec.ofNat 64 o)).isSome = true :=
    fun o ho => (hm_mapEq 4 (by decide) o (by omega)).mp (hw4_map o ho)
  have hw5_m2 : ∀ o < ρ₂.size 5, (m₂.get? (ρ₂.base 5 + BitVec.ofNat 64 o)).isSome = true :=
    fun o ho => (hm_mapEq 5 (by decide) o (by omega)).mp (hw5_map o (by omega))
  obtain ⟨c1, w1, F1, hc1_l, hw1_l, hdj_cw1, hdj1, hu1, hgc1, hgw4_1, hgw5_1, hdom_s1⟩ :=
    zs_cec_split_sub hmode hvp.valid₁ hsz4 hcarve₁ hdim hdim_map hw4_map hw5_map
  obtain ⟨c2, w2, F2, hc2_l, hw2_l, hdj_cw2, hdj2, hu2, hgc2, hgw4_2, hgw5_2, hdom_s2⟩ :=
    zs_cec_split_sub hmode hvp.valid₂ hsz4_2 hcarve₂ (by omega) hdim_m2 hw4_m2 hw5_m2
  have hc_eq : c2 = c1 := by
    apply List.ext_getElem (by omega)
    intro i hi _
    have hi_c : i < cnfLen := by omega
    have h1 := hgc1 i hi_c; have h2 := hgc2 i hi_c
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem?_eq_getElem (by omega)] at h1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem?_eq_getElem hi] at h2
    have hsc := hm_scal 3 (by decide) (dimOff + i) (by omega)
      (by rcases hmode with rfl | rfl <;> rfl)
    rw [h1, h2] at hsc; exact (Option.some.inj hsc).symm
  subst c2; subst hc1_l
  have hw_eq : zsKissatWorkScalEq w1 w2 := by
    refine ⟨by omega, fun i h1 h2 => ?_, fun i h1 h2 hsc => ?_⟩
    · have hsc5 := hm_scal 5 (by decide) (i - 3456) (by omega)
        (by rcases hmode with rfl | rfl <;> rfl)
      rw [hgw5_1 (i - 3456) (by omega), hgw5_2 (i - 3456) (by omega),
        show 3456 + (i - 3456) = i by omega] at hsc5
      exact hsc5
    · have hsc4 : (zsCecRunCfg mode wh).isScalarByte 4 i = true := by
        rcases hmode with rfl | rfl
        · change (zsCecKissatHdrDesc true).isScalarByte i = true
          rw [zs_cecKissatHdr_isScalarByte]; exact hsc
        · change (zsCecKissatHdrDesc false).isScalarByte i = true
          rw [zs_cecKissatHdr_isScalarByte]; exact hsc
      have heq4 := hm_scal 4 (by decide) i (by omega) hsc4
      rw [hgw4_1 i h2, hgw4_2 i h2] at heq4
      exact heq4
  have hbuf1 := zs_cec_to_kissatBufsOk hmode hvp.valid₁ hsz4 hcarve₁ hdim
  have hbuf2 := zs_cec_to_kissatBufsOk hmode hvp.valid₂ hsz4_2 hcarve₂
    (dimOff := dimOff) (cnfLen := c1.length) (by omega)
  rw [← hsz5_2] at hbuf2
  rw [← hw1_l] at hbuf1 hbuf2
  obtain ⟨fc1, fk1, r1, mc1', mk1', hrc1, hrk1, hrel1⟩ :=
    kissat_solve_bytes_zs_reloc_canon_core rfl (by omega) hbuf1 (zsKissatWorkScalEq.refl w1) fuel
  obtain ⟨fc2, fk2, r2, mc2', mk2', hrc2, hrk2, hrel2⟩ :=
    kissat_solve_bytes_zs_reloc_canon_core (by omega) (by omega) hbuf2 hw_eq fuel
  have heq_c := interpFn_ok_eq hrc1 hrc2
  have hr_eq : r2 = r1 := (congrArg Prod.fst heq_c.1).symm
  have hmc_eq : mc2' = mc1' := heq_c.2.symm
  subst r2; subst mc2'
  rw [hw1_l] at hrc1 hrk1 hrc2 hrk2 hrel1 hrel2
  obtain ⟨hdj1', hfr1⟩ := interpFn_frame (M := kissatModule) (F := F1) hdj1 hrk1
  obtain ⟨hdj2', hfr2⟩ := interpFn_frame (M := kissatModule) (F := F2) hdj2 hrk2
  rw [← hu1] at hfr1; rw [← hu2] at hfr2
  have hmk1'_mapped :
      (∀ o < c1.length, (mk1'.get? (dimPtr₁ + BitVec.ofNat 64 o)).isSome = true) ∧
      (∀ o < 3456, (mk1'.get? (ρ₁.base 4 + BitVec.ofNat 64 o)).isSome = true) ∧
      (∀ o < ρ₁.size 5, (mk1'.get? (ρ₁.base 5 + BitVec.ofNat 64 o)).isSome = true) := by
    have hmono := zs_interpFlat_isSome_mono fk1 hrk1
    refine ⟨fun o ho => hmono _ ((hdom_s1 _).mpr ⟨0, by decide, o,
        by change o < c1.length; exact ho, rfl⟩),
      fun o ho => hmono _ ((hdom_s1 _).mpr ⟨1, by decide, o, by change o < 3456; exact ho, rfl⟩),
      fun o ho => hmono _ ((hdom_s1 _).mpr ⟨2, by decide, o,
        by change o < 3456 + ρ₁.size 5 - 3456; omega,
        by change ρ₁.base 5 + BitVec.ofNat 64 o = (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o
           rw [hcarve₁]⟩)⟩
  let ρC := zsKissatCanonPlacement c1.length (3456 + ρ₁.size 5)
  let ρK₁ := zsKissatPlacement dimPtr₁ (ρ₁.base 4) c1.length (3456 + ρ₁.size 5)
  let ρK₂ := zsKissatPlacement dimPtr₂ (ρ₂.base 4) c1.length (3456 + ρ₁.size 5)
  have hV_c := zsValidPlacement_kissatCanon (hw1_l ▸ hbuf1.total_le) (by omega)
  have hV_k1 := zsValidPlacement_kissat (hw1_l ▸ hbuf1) (by omega)
  have hV_k2 := zsValidPlacement_kissat (hw1_l ▸ hbuf2) (by omega)
  have hvp_k12 : ZSValidPair kissatZSCfg ρK₁ ρK₂ := ⟨hV_k1, hV_k2, fun r hr => by
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
      match r with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr rfl)
      | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
    rcases hr3 with rfl | rfl | rfl <;> rfl⟩
  have hrel_out :
      ZSMemRel kissatZSCfg ρK₁ ρK₂ mk1' mk2' ∨ ZSKissatOptRel ρK₁ ρK₂ mk1' mk2' ∨
      (mk1' = (c1.At dimPtr₁).union (w1.At (ρ₁.base 4)) ∧
       mk2' = (c1.At dimPtr₂).union (w2.At (ρ₂.base 4))) := by
    rcases hrel1 with ⟨hf1, ⟨fi1, mi1, hiw_c1⟩, hzm1⟩ | ⟨_, ⟨hf0, _, hmk1⟩ | ⟨hf1, fi1, fk_i1,
      hiw_c1, hiw_k1⟩⟩
    · rcases hrel2 with ⟨_, _, hzm2⟩ | ⟨_, ⟨hf0, _⟩ | ⟨_, fi2, _, hiw_c2, _⟩⟩
      · have hvp_c1 : ZSValidPair kissatZSCfg ρC ρK₁ := ⟨hV_c, hV_k1, fun r hr => by
          have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by
            match r with
            | 0 => exact Or.inl rfl
            | 1 => exact Or.inr (Or.inl rfl)
            | 2 => exact Or.inr (Or.inr rfl)
            | n + 3 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right hr))
          rcases hr3 with rfl | rfl | rfl <;> rfl⟩
        have hno_opt_k : kissatZSCfg.noOptPtrOff = true := by t_kernel_rfl
        exact Or.inl (ZSMemRel.trans hV_c (fun r hr => (hvp_c1.sameSize r hr).symm)
          (fun _ hr _ hsd q r' => ZSCfg.noOptPtrOff_sound hno_opt_k hr hsd q r')
          (ZSMemRel.symm hvp_c1.sameSize hzm1) hzm2)
      · exact False.elim (hf1 hf0)
      · have heq := congrArg Prod.fst (interpFn_ok_eq hiw_c1 hiw_c2).1
        have hne : ρC.base 1 + 2304#64 ≠ 0#64 := by
          change BitVec.ofNat 64 (2 ^ 41) + 2304#64 ≠ 0#64; decide
        exact False.elim (hne heq)
    · rcases hrel2 with ⟨hf1, _⟩ | ⟨_, ⟨_, _, hmk2⟩ | ⟨hf1, _⟩⟩
      · exact False.elim (hf1 hf0)
      · exact Or.inr (Or.inr ⟨hmk1, hmk2⟩)
      · exact False.elim (hf1 hf0)
    · rcases hrel2 with ⟨_, ⟨fi2, mi2, hiw_c2⟩, _⟩ | ⟨_, ⟨hf0, _⟩ | ⟨_, _, fk_i2, _, hiw_k2⟩⟩
      · have heq := congrArg Prod.fst (interpFn_ok_eq hiw_c2 hiw_c1).1
        have hne : ρC.base 1 + 2304#64 ≠ 0#64 := by
          change BitVec.ofNat 64 (2 ^ 41) + 2304#64 ≠ 0#64; decide
        exact False.elim (hne heq)
      · exact False.elim (hf1 hf0)
      · have hopt_in : ZSKissatOptRel ρK₁ ρK₂ ((c1.At dimPtr₁).union (w1.At (ρ₁.base 4)))
            ((c1.At dimPtr₂).union (w2.At (ρ₂.base 4))) :=
          zs_cec_build_optRel_in hmode hsz4 hcarve₁ hcarve₂ hdim hm_scal hopt4
            hdom_s1 (hsz5_2 ▸ hdom_s2) hdj1 hdj2 hu1 hu2
        have hin1_k : ∀ i (hi : i < c1.length),
            ((c1.At dimPtr₁).union (w1.At (ρ₁.base 4))).get? (dimPtr₁ + BitVec.ofNat 64 i) =
              some (c1[i]'hi) := by
          intro i hi
          rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
          have hnd : (w1.At (ρ₁.base 4))[dimPtr₁ + BitVec.ofNat 64 i]? = none := by
            apply ExtHashMap.getElem?_eq_none; intro hmem
            exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdj_cw1 _
              (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                  exact ⟨(mem_At_iff _ _ _).mpr ⟨i, hi, rfl⟩, hmem⟩)
          have hfit := hbuf1.in_fit
          rw [hnd, Option.none_or, ← ExtHashMap.get?_eq_getElem?,
            get?_At_idx c1 _ i (by omega) (by omega), List.getElem?_eq_getElem hi]
        have hfull1_k : ∀ o, 2304 ≤ o → o < 3456 →
            (((c1.At dimPtr₁).union (w1.At (ρ₁.base 4))).get? (ρ₁.base 4 +
              BitVec.ofNat 64 o)).isSome =
              true := fun o _ ho => (hdom_s1 _).mpr ⟨1, by decide, o, by change o < 3456; exact ho,
                rfl⟩
        have hsz_add : 3456 + ρK₁.size 2 = 3456 + ρ₁.size 5 := by
          change 3456 + (3456 + ρ₁.size 5 - 3456) = _; omega
        have hiw_k1' : interpFn kissatModule fk_i1
            ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
              Src.Internal.kissat_init_workspace_body⟩
            (ρK₁.base 0, ρK₁.base 0 + BitVec.ofNat 64 c1.length, ρK₁.base 1,
              BitVec.ofNat 64 (3456 + ρK₁.size 2), fuel, ())
            ((c1.At dimPtr₁).union (w1.At (ρ₁.base 4))) = .ok (0#64, ()) mk1' := by
          rw [hsz_add]; exact hiw_k1
        have hiw_k2' : interpFn kissatModule fk_i2
            ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
              Src.Internal.kissat_init_workspace_body⟩
            (ρK₂.base 0, ρK₂.base 0 + BitVec.ofNat 64 c1.length, ρK₂.base 1,
              BitVec.ofNat 64 (3456 + ρK₁.size 2), fuel, ())
            ((c1.At dimPtr₂).union (w2.At (ρ₂.base 4))) = .ok (0#64, ()) mk2' := by
          rw [hsz_add]; exact hiw_k2
        exact Or.inr (Or.inl (zs_kissat_init_ws_fail_optRel hvp_k12 rfl rfl rfl rfl
          hopt_in hin1_k hfull1_k fuel hiw_k1' hiw_k2'))
  refine ⟨fk1, fk2, r1, mk1'.union F1, mk2'.union F2,
    zs_kissat_to_cecLinkedMod hfr1, zs_kissat_to_cecLinkedMod hfr2, ?_⟩
  rcases hrel_out with hkr | hkr | ⟨hmk1, hmk2⟩
  · have hdom1_k : ∀ p, (mk1'.get? p).isSome = true → zsInDom kissatZSCfg ρK₁ p := hkr.dom₁
    have hdom2_k : ∀ p, (mk2'.get? p).isSome = true → zsInDom kissatZSCfg ρK₂ p := hkr.dom₂
    have hmap_k : ∀ r < 3, ∀ o < ρK₁.size r,
        (mk1'.get? (ρK₁.base r + BitVec.ofNat 64 o)).isSome = true ↔
        (mk2'.get? (ρK₂.base r + BitVec.ofNat 64 o)).isSome = true := hkr.mappedEq
    have hscal_k : ∀ r < 3, ∀ o < ρK₁.size r, kissatZSCfg.isScalarByte r o = true →
        mk1'.get? (ρK₁.base r + BitVec.ofNat 64 o) = mk2'.get? (ρK₂.base r + BitVec.ofNat 64 o) :=
      hkr.scalarBytes
    rw [← hsz5_2] at hdom_s2
    obtain ⟨hd1', hd2', hmap', hscal', hr2_eq, hr4_eq⟩ :=
      zs_cec_recombine_sub hmode hvp hsz4 hcarve₁ hcarve₂ hdim
        hm_dom₁ hm_dom₂ hm_mapEq hm_scal
        hdj1 hdj2 hu1 hu2 hdj1' hdj2' hdom_s1 hdom_s2
        hdom1_k hdom2_k hmap_k hscal_k
        hmk1'_mapped.1 hmk1'_mapped.2.1 hmk1'_mapped.2.2
    refine ⟨hr2_eq, ?_⟩
    have hctx_slots : ∀ q, (zsCecRunCtxDesc mode wh).slotKind q ≠ .scal →
        ∀ v₁ v₂,
          loadVal (mk1'.union F1) i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ →
          loadVal (mk2'.union F2) i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ →
          ZSValRel (zsCecRunCfg mode wh) ρ₁ ρ₂
            (.ofCellKind ((zsCecRunCtxDesc mode wh).slotKind q)) i64 v₁ v₂ := by
      intro q hq_ne v₁ v₂ hl1 hl2
      have hq30 : q < 30 := by
        by_cases h : q < 30; · exact h
        · exfalso; apply hq_ne; unfold ZSStructDesc.slotKind zsCecRunCtxDesc
          simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      have hsz2 : 240 ≤ ρ₁.size 2 :=
        hvp.valid₁.structSize 2 (by omega) (zsCecRunCtxDesc mode wh)
          (by rcases hmode with rfl | rfl <;> rfl)
      have hl1' : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
        rw [← hl1]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).1.symm
      have hl2' : loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
        rw [← hl2]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).2.symm
      exact hm_ctxPtr q hq_ne v₁ v₂ hl1' hl2'
    rcases hmode with rfl | rfl
    · refine ⟨hd1', hd2', hmap', hscal', ?_, ?_, ?_⟩
      · intro r hr sd hsd q hq_ne v₁ v₂ hl1 hl2
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
        unfold ZSCfg.struct? zsCecRunCfg at hsd
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
        · cases hsd; exact hctx_slots q hq_ne v₁ v₂ hl1 hl2
        · cases hsd
        · cases hsd
          exact zs_cec_hdr_ptrSlots_of_kissat (mode := .kissatOnly) hcarve₁ hcarve₂ hdim hr4_eq
            hq_ne hl1 hl2 (Or.inr ⟨rfl, Or.inl hkr⟩)
        · cases hsd
      · intro r hr sd hsd fr hfr hle bs hbs
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
        unfold ZSCfg.struct? zsCecRunCfg at hsd
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
        · cases hsd
          have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
          have hbs' : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
            rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).1.symm
          exact hm_fr₁ fr hfr hle bs hbs'
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
      · intro r hr sd hsd fr hfr hle bs hbs
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
        unfold ZSCfg.struct? zsCecRunCfg at hsd
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
        · cases hsd
          have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
          have hbs' : m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
            rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).2.symm
          exact hm_fr₂ fr hfr hle bs hbs'
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
    · refine ⟨hd1', hd2', hmap', hscal', hctx_slots, ?_, ?_⟩
      · intro fr hfr hle bs hbs
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
        have hbs' : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
          rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).1.symm
        exact hm_fr₁ fr hfr hle bs hbs'
      · intro fr hfr hle bs hbs
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
        have hbs' : m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
          rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).2.symm
        exact hm_fr₂ fr hfr hle bs hbs'
  · rw [← hsz5_2] at hdom_s2
    obtain ⟨hd1', hd2', hmap', hscal', hr2_eq, hr4_eq⟩ :=
      zs_cec_recombine_sub hmode hvp hsz4 hcarve₁ hcarve₂ hdim
        hm_dom₁ hm_dom₂ hm_mapEq hm_scal
        hdj1 hdj2 hu1 hu2 hdj1' hdj2' hdom_s1 hdom_s2
        hkr.1.dom₁ hkr.1.dom₂ (fun r hr o ho => by rw [hkr.1.mappedEq r hr o ho]) hkr.1.scalarBytes
        hmk1'_mapped.1 hmk1'_mapped.2.1 hmk1'_mapped.2.2
    refine ⟨hr2_eq, ?_⟩
    have hctx_slots : ∀ q, (zsCecRunCtxDesc mode wh).slotKind q ≠ .scal →
        ∀ v₁ v₂,
          loadVal (mk1'.union F1) i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ →
          loadVal (mk2'.union F2) i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ →
          ZSValRel (zsCecRunCfg mode wh) ρ₁ ρ₂
            (.ofCellKind ((zsCecRunCtxDesc mode wh).slotKind q)) i64 v₁ v₂ := by
      intro q hq_ne v₁ v₂ hl1 hl2
      have hq30 : q < 30 := by
        by_cases h : q < 30; · exact h
        · exfalso; apply hq_ne; unfold ZSStructDesc.slotKind zsCecRunCtxDesc
          simp [show ¬ 8 * q + 8 ≤ 240 by omega]
      have hsz2 : 240 ≤ ρ₁.size 2 :=
        hvp.valid₁.structSize 2 (by omega) (zsCecRunCtxDesc mode wh)
          (by rcases hmode with rfl | rfl <;> rfl)
      have hl1' : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁ := by
        rw [← hl1]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).1.symm
      have hl2' : loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂ := by
        rw [← hl2]; apply zs_loadVal_congr; intro j hj; rw [show i64.bytes = 8 from rfl] at hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact (hr2_eq (8 * q + j) (by omega)).2.symm
      exact hm_ctxPtr q hq_ne v₁ v₂ hl1' hl2'
    rcases hmode with rfl | rfl
    · refine ⟨hd1', hd2', hmap', hscal', ?_, ?_, ?_⟩
      · intro r hr sd hsd q hq_ne v₁ v₂ hl1 hl2
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
        unfold ZSCfg.struct? zsCecRunCfg at hsd
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
        · cases hsd; exact hctx_slots q hq_ne v₁ v₂ hl1 hl2
        · cases hsd
        · cases hsd
          exact zs_cec_hdr_ptrSlots_of_kissat (mode := .kissatOnly) hcarve₁ hcarve₂ hdim hr4_eq
            hq_ne hl1 hl2 (Or.inr ⟨rfl, Or.inr hkr⟩)
        · cases hsd
      · intro r hr sd hsd fr hfr hle bs hbs
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
        unfold ZSCfg.struct? zsCecRunCfg at hsd
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
        · cases hsd
          have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
          have hbs' : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
            rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).1.symm
          exact hm_fr₁ fr hfr hle bs hbs'
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
      · intro r hr sd hsd fr hfr hle bs hbs
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
        unfold ZSCfg.struct? zsCecRunCfg at hsd
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · cases hsd
        · cases hsd
        · cases hsd
          have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
          have hbs' : m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
            rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).2.symm
          exact hm_fr₂ fr hfr hle bs hbs'
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
    · refine ⟨hd1', hd2', hmap', hscal', hctx_slots, ?_, ?_⟩
      · intro fr hfr hle bs hbs
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
        have hbs' : m₁.loadBytes (ρ₁.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
          rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).1.symm
        exact hm_fr₁ fr hfr hle bs hbs'
      · intro fr hfr hle bs hbs
        have hsz2 : 240 ≤ ρ₁.size 2 := hvp.valid₁.structSize 2 (by omega) _ rfl
        have hbs' : m₂.loadBytes (ρ₂.base 2 + BitVec.ofNat 64 fr.off) fr.width = some bs := by
          rw [← hbs]; exact zs_loadBytes_congr fun j hj => by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact (hr2_eq (fr.off + j) (by change fr.off + fr.width ≤ 240 at hle; omega)).2.symm
        exact hm_fr₂ fr hfr hle bs hbs'
  · rw [hmk1, hmk2, ← hu1, ← hu2]
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    rcases hmode with rfl | rfl
    · exact hm
    · exact hm.1

end

#assert_std3 ZSCecPreKittenRel
#assert_std3 ZSCecPreKittenRel.of_memRel
#assert_std3 zs_storeMem_isSome_mono
#assert_std3 zs_interpFlat_isSome_mono
#assert_std3 zs_loadBytes_congr
#assert_std3 zs_cec_kissat_init_ws_512k_reloc
#assert_std3 ZSCecR4OptSlots
#assert_std3 zs_cec_kissat_solve_bytes_reloc

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
