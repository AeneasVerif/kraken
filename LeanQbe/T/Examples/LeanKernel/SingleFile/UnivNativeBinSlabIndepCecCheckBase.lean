/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# CEC Outer Invariant, 5↔6-Region Bridges, May-UB WP Bridge & Layer-0 Callees
(`SingleFile/UnivNativeBinSlabIndepCecCheckBase`)

Strictly arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
- `ZSCecOuterInv`: full mappedness + immutable `CecCtx` layout fields (`work_end`, `dimacs_buf`,
  `sub_work`, `dimacs_cap`) + mode-indexed `sub_work` capacity bounds, with `zs_cecOuter_storeInv`.
- Exact 5-region (`zsCecOuterCfg`) ↔ 6-region (`zsCecRunCfg` on `zsCecTo6 ρ`) bridges for
  `.kissatOnly` and `.withKitten`.
- `zsMayUbEnv` + `zs_wp_mayUb_to_interpFn`: straight-line WP-to-`interpFn` bridge propagating
  `.ub` to the top level so sub-call `hne₂` obligations are discharged automatically.
- `zs_cec_layer0_calleeSpec` + lockstep theorems for all `6` Layer-0 callees needed by the
  `5` semantic callees (`cec_rd32_at` on `R0`/`R1`, `cec_eval_orig_cex`, `kitten_max_vars`,
  `cec_cone_dimacs_bytes`, `cec_write_cone_dimacs`).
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
    throwError "UnivNativeBinSlabIndepCecCheckBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAnyFuelInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecKissat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecOuterCfg

public section

/-! ## 1. `ZSCecOuterInv` & Store Preservation (`zs_cecOuter_storeInv`) -/

/-- Runtime invariant preserved by every checked store and every semantic callee in `cec_run_ctx`:
full mappedness on `ρ₁`, immutable `dimacs_buf`/`dimacs_cap` at `(dimOff, dimCap)`, and
mode-accurate `work_end`/`sub_work`. -/
structure ZSCecOuterInv (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat)
    (ρ₁ ρ₂ : Placement) (m₁ m₂ : Mem 64) : Prop where
  fullMapped₁ : ∀ p : BitVec 64, zsInDom (zsCecOuterCfg mode wh) ρ₁ p → (m₁.get? p).isSome = true
  dimBuf :
    64 ≤ dimCap ∧ dimCap < 2 ^ 32 ∧ dimOff + dimCap ≤ ρ₁.size 3 ∧
    loadVal m₁ i64 (ρ₁.base 2 + 136#64) = some (ρ₁.base 3 + BitVec.ofNat 64 dimOff) ∧
    loadVal m₂ i64 (ρ₂.base 2 + 136#64) = some (ρ₂.base 3 + BitVec.ofNat 64 dimOff) ∧
    loadVal m₁ i32 (ρ₁.base 2 + 220#64) = some (BitVec.ofNat 32 dimCap) ∧
    loadVal m₂ i32 (ρ₂.base 2 + 220#64) = some (BitVec.ofNat 32 dimCap)
  subWork : match mode with
    | .noKissat =>
      ∃ subOff : Nat,
        subOff % 8 = 0 ∧ subOff ≤ ρ₁.size 3 ∧ ρ₁.size 3 - subOff < 3456 ∧
        loadVal m₁ i64 (ρ₁.base 2 + 8#64) = some (ρ₁.base 3 + BitVec.ofNat 64 (ρ₁.size 3)) ∧
        loadVal m₂ i64 (ρ₂.base 2 + 8#64) = some (ρ₂.base 3 + BitVec.ofNat 64 (ρ₁.size 3)) ∧
        loadVal m₁ i64 (ρ₁.base 2 + 144#64) = some (ρ₁.base 3 + BitVec.ofNat 64 subOff) ∧
        loadVal m₂ i64 (ρ₂.base 2 + 144#64) = some (ρ₂.base 3 + BitVec.ofNat 64 subOff)
    | .kissatOnly =>
      3456 ≤ ρ₁.size 4 ∧ ρ₁.size 4 < 524288 ∧
      loadVal m₁ i64 (ρ₁.base 2 + 8#64) = some (ρ₁.base 4 + BitVec.ofNat 64 (ρ₁.size 4)) ∧
      loadVal m₂ i64 (ρ₂.base 2 + 8#64) = some (ρ₂.base 4 + BitVec.ofNat 64 (ρ₁.size 4)) ∧
      loadVal m₁ i64 (ρ₁.base 2 + 144#64) = some (ρ₁.base 4) ∧
      loadVal m₂ i64 (ρ₂.base 2 + 144#64) = some (ρ₂.base 4)
    | .withKitten =>
      524288 ≤ ρ₁.size 4 ∧
      loadVal m₁ i64 (ρ₁.base 2 + 8#64) = some (ρ₁.base 4 + BitVec.ofNat 64 (ρ₁.size 4)) ∧
      loadVal m₂ i64 (ρ₂.base 2 + 8#64) = some (ρ₂.base 4 + BitVec.ofNat 64 (ρ₁.size 4)) ∧
      loadVal m₁ i64 (ρ₁.base 2 + 144#64) = some (ρ₁.base 4) ∧
      loadVal m₂ i64 (ρ₂.base 2 + 144#64) = some (ρ₂.base 4)

theorem zs_cecOuter_inv_of_r2_eq {mode : ZSCecMode} {wh : Bool} {dimOff dimCap : Nat}
    {ρ₁ ρ₂ : Placement} {m₁ m₂ m₁' m₂' : Mem 64}
    (hinv : ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁ m₂)
    (hfull' : ∀ p, zsInDom (zsCecOuterCfg mode wh) ρ₁ p → (m₁'.get? p).isSome = true)
    (hr2 : ∀ off < 240,
      ((8 ≤ off ∧ off < 16) ∨ (136 ≤ off ∧ off < 152) ∨ (220 ≤ off ∧ off < 224)) →
      m₁'.get? (ρ₁.base 2 + BitVec.ofNat 64 off) = m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 off) ∧
      m₂'.get? (ρ₂.base 2 + BitVec.ofNat 64 off) = m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 off)) :
    ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁' m₂' := by
  have hlv : ∀ (t : Ty) (off : Nat), off + t.bytes ≤ 240 →
      (∀ j < t.bytes, (8 ≤ off + j ∧ off + j < 16) ∨ (136 ≤ off + j ∧ off + j < 152) ∨
        (220 ≤ off + j ∧ off + j < 224)) →
      loadVal m₁' t (ρ₁.base 2 + BitVec.ofNat 64 off) =
        loadVal m₁ t (ρ₁.base 2 + BitVec.ofNat 64 off) ∧
      loadVal m₂' t (ρ₂.base 2 + BitVec.ofNat 64 off) =
        loadVal m₂ t (ρ₂.base 2 + BitVec.ofNat 64 off) := by
    intro t off hle hcov
    constructor
    · apply zs_loadVal_congr; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hr2 (off + j) (by omega) (hcov j hj)).1
    · apply zs_loadVal_congr; intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (hr2 (off + j) (by omega) (hcov j hj)).2
  have h8 := hlv i64 8 (by decide) (fun j hj => Or.inl (by change j < 8 at hj; omega))
  have h136 := hlv i64 136 (by decide) (fun j hj => Or.inr (Or.inl (by change j < 8 at hj; omega)))
  have h144 := hlv i64 144 (by decide) (fun j hj => Or.inr (Or.inl (by change j < 8 at hj; omega)))
  have h220 := hlv i32 220 (by decide) (fun j hj => Or.inr (Or.inr (by change j < 4 at hj; omega)))
  refine ⟨hfull', ?_, ?_⟩
  · obtain ⟨h64, hlt32, hdim, l1, l2, c1, c2⟩ := hinv.dimBuf
    exact ⟨h64, hlt32, hdim, h136.1.trans l1, h136.2.trans l2,
      h220.1.trans c1, h220.2.trans c2⟩
  · cases mode with
    | noKissat =>
      obtain ⟨subOff, hal, hle, hlt, e1, e2, s1, s2⟩ := hinv.subWork
      exact ⟨subOff, hal, hle, hlt, h8.1.trans e1, h8.2.trans e2, h144.1.trans s1, h144.2.trans s2⟩
    | kissatOnly =>
      obtain ⟨h34, h512, e1, e2, s1, s2⟩ := hinv.subWork
      exact ⟨h34, h512, h8.1.trans e1, h8.2.trans e2, h144.1.trans s1, h144.2.trans s2⟩
    | withKitten =>
      obtain ⟨h512, e1, e2, s1, s2⟩ := hinv.subWork
      exact ⟨h512, h8.1.trans e1, h8.2.trans e2, h144.1.trans s1, h144.2.trans s2⟩

theorem zs_storeMem_get?_ne {m : Mem 64} {t : Ty} {a p : BitVec 64} {v : Val t}
    (hne : ∀ j < t.bytes, a + BitVec.ofNat 64 j ≠ p) :
    (storeMem m t a v).get? p = m.get? p := by
  unfold storeMem
  rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union]
  have hnone : ((Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt).At a)[p]? =
      none := by
    apply ExtHashMap.getElem?_eq_none; intro hmem
    obtain ⟨j, hj, hp⟩ := (mem_At_iff _ _ _).mp hmem
    rw [Int.toBytes_length] at hj
    exact hne j hj hp.symm
  rw [hnone, Option.none_or, ← ExtHashMap.get?_eq_getElem?]

private theorem zs_loadInt_some_isSome {m : Mem 64} {a : BitVec 64} {n : Nat} {i : Int}
    (h : m.loadInt a n = some i) : ∀ j < n, (m.get? (a + BitVec.ofNat 64 j)).isSome = true := by
  intro j hj
  rw [mem_loadInt_def] at h
  cases hbs : m.loadBytes a n with
  | none => rw [hbs] at h; cases h
  | some bs =>
    rw [mem_loadBytes_def] at hbs
    have haux : ∀ (l : List (Option UInt8)) (r : List UInt8),
        l.mapM id = some r → none ∉ l := by
      intro l; induction l with
      | nil => intro _ _ hmem; cases hmem
      | cons x xs ih =>
        intro r hm hmem
        cases x with
        | none => rw [List.mapM_cons] at hm; simp [Option.bind] at hm
        | some b =>
          simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
          rw [List.mapM_cons] at hm
          cases hxs : xs.mapM id with
          | none => simp [hxs, Option.bind] at hm
          | some rs => exact ih rs hxs hmem
    cases hg : m.get? (a + BitVec.ofNat 64 j) with
    | some _ => rfl
    | none =>
      exfalso
      apply haux _ bs hbs
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hg⟩

private theorem zs_goodPair_store_other_region {cfg : ZSCfg} {ρ₁ ρ₂ : Placement}
    (hg : ZSGoodPair cfg ρ₁ ρ₂) {m₁ m₂ : Mem 64} (hm : ZSMemRel cfg ρ₁ ρ₂ m₁ m₂)
    {r : RegionId} (hr : r < cfg.numRegions) (hr_ne : r ≠ 2)
    {t : Ty} {a₁ a₂ : BitVec 64} {i₁ i₂ : Int}
    (hptr : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r)
    (hi₁ : m₁.loadInt a₁ t.bytes = some i₁) (hi₂ : m₂.loadInt a₂ t.bytes = some i₂)
    (h2 : 2 < cfg.numRegions) :
    ∀ off < ρ₁.size 2, ∀ j < t.bytes,
      a₁ + BitVec.ofNat 64 j ≠ ρ₁.base 2 + BitVec.ofNat 64 off ∧
      a₂ + BitVec.ofNat 64 j ≠ ρ₂.base 2 + BitVec.ofNat 64 off := by
  have hm1 := zs_loadInt_some_isSome hi₁
  have hm2 := zs_loadInt_some_isSome hi₂
  intro off hoff j hj
  have hsh : a₂ = a₁ + ρ₁.delta ρ₂ r := by
    rcases hptr with heq | hsh
    · by_cases hd : ρ₁.delta ρ₂ r = 0#64
      · rw [hd, BitVec.add_zero]; exact heq.symm
      · exact False.elim (hg.null_disj r hr hd (a₁ + BitVec.ofNat 64 j)
          (hm.dom₁ _ (hm1 j hj)) (heq ▸ hm.dom₂ _ (hm2 j hj)))
    · exact hsh
  have hd1 := hm.dom₁ _ (hm1 j hj)
  have hd2 := hm.dom₂ _ (hm2 j hj)
  obtain ⟨r₁, hr₁, hin₁⟩ := hd1
  obtain ⟨r₂, hr₂, hin₂⟩ := hd2
  have hadd : a₂ + BitVec.ofNat 64 j = (a₁ + BitVec.ofNat 64 j) + ρ₁.delta ρ₂ r := by
    rw [hsh]; ac_rfl
  rw [hadd] at hin₂
  obtain ⟨hr1_eq, hr2_eq⟩ := hg.shift_coh₁ r hr r₁ hr₁ r₂ hr₂ (a₁ + BitVec.ofNat 64 j) hin₁ hin₂
  rw [hr1_eq] at hin₁
  rw [hr2_eq] at hin₂
  constructor
  · intro heq
    exact hg.valid₁.disjoint r hr 2 h2 hr_ne _ hin₁ ⟨off, hoff, heq⟩
  · intro heq
    rw [← hadd] at hin₂
    exact hg.valid₂.disjoint r hr 2 h2 hr_ne _ hin₂
      ⟨off, (hg.sameSize 2 h2) ▸ hoff, heq⟩

private theorem zs_allScalarSlotsAux_sound (sd : ZSStructDesc) :
    ∀ (count q : Nat), zsAllScalarSlotsAux sd count q = true →
      ∀ k < count, sd.slotKind (q + k) = .scal
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | count + 1, q, h, k, hk => by
    simp only [zsAllScalarSlotsAux, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have := zs_allScalarSlotsAux_sound sd count (q + 1) h.2 k' (by omega)
      rwa [show q + 1 + k' = q + (k' + 1) by omega] at this

private theorem zs_cecOuter_dimCap_locked (mode : ZSCecMode) (wh : Bool)
    {t : Ty} {lo hi : Nat} {vk : ZSRKind}
    (hfrs : zsCheckFieldRangesOnStore (zsCecOuterCtxDesc mode wh) t lo hi vk = true)
    {off j : Nat} (hlo : lo ≤ off) (hhi : off ≤ hi) (hj : j < t.bytes) :
    ¬ (220 ≤ off + j ∧ off + j < 224) := by
  intro ⟨hge, hlt⟩
  let fr1 : ZSFieldRange := { off := 220, width := 3, lo := 0, hi := 16777215 }
  let fr2 : ZSFieldRange := { off := 221, width := 3, lo := 0, hi := 16777215 }
  have hm1 : fr1 ∈ (zsCecOuterCtxDesc mode wh).fieldRanges := by
    unfold zsCecOuterCtxDesc; exact List.mem_append_left _ (by simp [fr1])
  have hm2 : fr2 ∈ (zsCecOuterCtxDesc mode wh).fieldRanges := by
    unfold zsCecOuterCtxDesc; exact List.mem_append_left _ (by simp [fr2])
  have hc1 := List.all_eq_true.mp hfrs fr1 hm1
  have hc2 := List.all_eq_true.mp hfrs fr2 hm2
  have hexact : ∀ (fr : ZSFieldRange),
      zsFieldRangeOverlaps fr lo hi t.bytes = true →
      zsFieldRangeCheckStore fr t lo hi vk = true →
      lo = fr.off ∧ hi = fr.off ∧ t.bytes = fr.width := by
    intro fr hov hc
    unfold zsFieldRangeCheckStore at hc
    simp only [hov, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    split at hc
    · next heq => simp only [Bool.and_eq_true, beq_iff_eq] at heq; exact ⟨heq.1.1, heq.1.2, heq.2⟩
    · cases hc
  by_cases h223 : off + j < 223
  · have hov1 : zsFieldRangeOverlaps fr1 lo hi t.bytes = true := by
      unfold zsFieldRangeOverlaps; simp only [Bool.and_eq_true, decide_eq_true_eq, fr1]; omega
    obtain ⟨hlo1, hhi1, htb3⟩ := hexact fr1 hov1 hc1
    change lo = 220 at hlo1; change hi = 220 at hhi1; change t.bytes = 3 at htb3
    have hov2 : zsFieldRangeOverlaps fr2 lo hi t.bytes = true := by
      unfold zsFieldRangeOverlaps; simp only [Bool.and_eq_true, decide_eq_true_eq, fr2]; omega
    obtain ⟨hlo2, _, _⟩ := hexact fr2 hov2 hc2
    change lo = 221 at hlo2; omega
  · have hov2 : zsFieldRangeOverlaps fr2 lo hi t.bytes = true := by
      unfold zsFieldRangeOverlaps; simp only [Bool.and_eq_true, decide_eq_true_eq, fr2]; omega
    obtain ⟨hlo2, hhi2, htb3⟩ := hexact fr2 hov2 hc2
    change lo = 221 at hlo2; change hi = 221 at hhi2; change t.bytes = 3 at htb3
    have hov1 : zsFieldRangeOverlaps fr1 lo hi t.bytes = true := by
      unfold zsFieldRangeOverlaps; simp only [Bool.and_eq_true, decide_eq_true_eq, fr1]; omega
    obtain ⟨hlo1, _, _⟩ := hexact fr1 hov1 hc1
    change lo = 220 at hlo1; omega

private theorem zs_cecOuter_protected_slots_ne_scal (mode : ZSCecMode) (wh : Bool) :
    (zsCecOuterCtxDesc mode wh).slotKind 1 ≠ .scal ∧
    (zsCecOuterCtxDesc mode wh).slotKind 17 ≠ .scal ∧
    (zsCecOuterCtxDesc mode wh).slotKind 18 ≠ .scal := by
  have hall : ∀ (m : ZSCecMode) (w : Bool),
      ((zsCecOuterCtxDesc m w).slotKind 1 != .scal &&
       (zsCecOuterCtxDesc m w).slotKind 17 != .scal &&
       (zsCecOuterCtxDesc m w).slotKind 18 != .scal) = true := by
    intro m w; cases m <;> cases w <;> t_kernel_rfl
  have h := hall mode wh
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem zs_cecOuter_storeInv (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ∀ {ρ₁ ρ₂}, ZSGoodPair (zsCecOuterCfg mode wh) ρ₁ ρ₂ →
      ∀ {t : Ty} {vi ai : ZSVarInfo} {refK? : Option ZSRKind}
        {v₁ v₂ : Val t} {a₁ a₂ : BitVec 64} {m₁ m₂ : Mem 64} {i₁ i₂ : Int},
        zsCheckStoreAddr (zsCecOuterCfg mode wh) t vi.kind ai.kind = some refK? →
        (t = i64 → zsIsHdrOf 2 ai.kind = false) →
        ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ vi.kind t v₁ v₂ →
        ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ ai.kind i64 a₁ a₂ →
        ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁ m₂ →
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ m₁ m₂ →
        m₁.loadInt a₁ t.bytes = some i₁ →
        m₂.loadInt a₂ t.bytes = some i₂ →
        ZSCecOuterInv mode wh dimOff dimCap ρ₁ ρ₂ (storeMem m₁ t a₁ v₁) (storeMem m₂ t a₂ v₂) := by
  intro ρ₁ ρ₂ hg t vi ai refK? v₁ v₂ a₁ a₂ m₁ m₂ i₁ i₂ hst hno _ ha hm hinv hi₁ hi₂
  have h2_lt : 2 < (zsCecOuterCfg mode wh).numRegions := by cases mode <;> cases wh <;> decide
  have hsd2 : (zsCecOuterCfg mode wh).struct? 2 = some (zsCecOuterCtxDesc mode wh) := by
    cases mode <;> rfl
  have hsz2 : 240 ≤ ρ₁.size 2 := hg.valid₁.structSize 2 h2_lt _ hsd2
  have hprot_ne := zs_cecOuter_protected_slots_ne_scal mode wh
  refine zs_cecOuter_inv_of_r2_eq hinv
    (fun p hp => zs_storeMem_isSome_mono (hinv.fullMapped₁ p hp)) ?_
  have hother : ∀ {r : RegionId}, r < (zsCecOuterCfg mode wh).numRegions → r ≠ 2 →
      (a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r) →
      ∀ off < 240,
        ((8 ≤ off ∧ off < 16) ∨ (136 ≤ off ∧ off < 152) ∨ (220 ≤ off ∧ off < 224)) →
        (storeMem m₁ t a₁ v₁).get? (ρ₁.base 2 + BitVec.ofNat 64 off) =
          m₁.get? (ρ₁.base 2 + BitVec.ofNat 64 off) ∧
        (storeMem m₂ t a₂ v₂).get? (ρ₂.base 2 + BitVec.ofNat 64 off) =
          m₂.get? (ρ₂.base 2 + BitVec.ofNat 64 off) := by
    intro r hr hrne hptr off hoff _
    have hdisj := zs_goodPair_store_other_region hg hm hr hrne hptr hi₁ hi₂ h2_lt off (by omega)
    exact ⟨zs_storeMem_get?_ne fun j hj => (hdisj j hj).1,
           zs_storeMem_get?_ne fun j hj => (hdisj j hj).2⟩
  cases hk : ai.kind with
  | hdr r lo hi step =>
    rw [hk] at hst hno ha
    by_cases hr2 : r = 2
    · subst hr2
      rcases ha with ⟨hr, off, hlo, hhi, _, hoff_le, rfl, rfl⟩
      dsimp only [zsCheckStoreAddr] at hst
      simp only [hr, ↓reduceIte, hsd2] at hst
      split at hst
      · next hsp =>
        split at hst
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          unfold zsCheckScalarSpan at hsp
          split at hsp
          · next hbd =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
            have hhi_240 : hi + t.bytes ≤ 240 := hbd.2
            have hall := zs_allScalarSlotsAux_sound _ _ _ hsp
            intro o ho hprot
            have hne_idx : ∀ j < t.bytes, off + j ≠ o := by
              intro j hj heq
              rcases hprot with ⟨h8, h16⟩ | ⟨h136, h152⟩ | ⟨h220, h224⟩
              · have hsc := hall ((off + j) / 8 - lo / 8) (by omega)
                rw [show lo / 8 + ((off + j) / 8 - lo / 8) = 1 by omega] at hsc
                exact hprot_ne.1 hsc
              · have hsc := hall ((off + j) / 8 - lo / 8) (by omega)
                have hq : lo / 8 + ((off + j) / 8 - lo / 8) = 17 ∨
                    lo / 8 + ((off + j) / 8 - lo / 8) = 18 := by omega
                rcases hq with hq | hq <;> rw [hq] at hsc
                · exact hprot_ne.2.1 hsc
                · exact hprot_ne.2.2 hsc
              · exact zs_cecOuter_dimCap_locked mode wh hcond.2 hlo hhi hj (by omega)
            have hsz2_2 : 240 ≤ ρ₂.size 2 := (hg.sameSize 2 h2_lt) ▸ hsz2
            constructor
            · apply zs_storeMem_get?_ne; intro j hj heq
              rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              exact hne_idx j hj (hg.valid₁.add_ofNat_inj h2_lt (by omega) (by omega) heq)
            · apply zs_storeMem_get?_ne; intro j hj heq
              rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              exact hne_idx j hj (hg.valid₂.add_ofNat_inj h2_lt (by omega) (by omega) heq)
          · cases hsp
        · cases hst
      · split at hst
        · next ht64 =>
          have ht : t = i64 := beq_iff_eq.mp ht64
          have hf := hno ht
          simp [zsIsHdrOf] at hf
        · cases hst
    · rcases ha with ⟨hr, off, _, _, _, _, rfl, rfl⟩
      refine hother hr hr2 (Or.inr ?_)
      unfold Placement.delta; bv_omega
  | ptr r bnd =>
    rw [hk] at hst ha
    cases bnd with
    | tail h hi =>
      dsimp only [zsCheckStoreAddr] at hst
      split at hst
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hr, hhi⟩, htb_pos⟩, htb_le⟩, _⟩
        by_cases hr2 : r = 2
        · subst hr2
          rw [hsd2] at hst; dsimp only at hst
          split at hst
          · next hge240 =>
            rcases ha with ⟨_, _, off, hge_h, hle_hi, rfl, rfl⟩
            change 240 ≤ h at hge240
            intro o ho _
            have hsz2_2 : 240 ≤ ρ₂.size 2 := (hg.sameSize 2 h2_lt) ▸ hsz2
            have hdisj_off : ∀ (ρ : Placement) (j : Nat), j < t.bytes →
                ρ.base 2 + BitVec.ofNat 64 off + BitVec.ofNat 64 j ≠ ρ.base 2 + BitVec.ofNat 64 o :=
                  by
              intro ρ j hj heq
              rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
              have hle_max : off + j < 2 ^ 64 := by
                have : zsMaxTailHi < 2 ^ 63 := by decide
                omega
              have hcan : BitVec.ofNat 64 (off + j) = BitVec.ofNat 64 o := by
                have := congrArg (fun x => x - ρ.base 2) heq
                simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
              have htn := congrArg BitVec.toNat hcan
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hle_max, Nat.mod_eq_of_lt (by omega)] at htn
              omega
            exact ⟨zs_storeMem_get?_ne fun j hj => hdisj_off ρ₁ j hj,
                   zs_storeMem_get?_ne fun j hj => hdisj_off ρ₂ j hj⟩
          · cases hst
        · rcases ha with ⟨_, _, off, _, _, rfl, rfl⟩
          refine hother hr hr2 (Or.inr ?_)
          unfold Placement.delta; bv_omega
      · cases hst
    | unbnd | bnd _ | strictInReg | room _ =>
      dsimp only [zsCheckStoreAddr] at hst
      split at hst
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hr, hsc⟩, _⟩, _⟩
        have hrne : r ≠ 2 := by
          intro heq; subst heq; unfold ZSCfg.isScalarRegion at hsc; rw [hsd2] at hsc; cases hsc
        have hptr : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r := by
          dsimp only [ZSValRel, ZSPtrBndRel] at ha
          first
          | exact Or.inr ha.2
          | (rcases ha with ⟨_, off, _, _, rfl,
            rfl⟩; exact Or.inr (by unfold Placement.delta; bv_omega))
          | (rcases ha with ⟨_, off, _, rfl,
            rfl⟩; exact Or.inr (by unfold Placement.delta; bv_omega))
        exact hother hr hrne hptr
      · cases hst
  | optPtr r | optPtrOff r =>
    rw [hk] at hst ha
    dsimp only [zsCheckStoreAddr] at hst
    split at hst
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨hr, hsc⟩, _⟩, _⟩
      have hrne : r ≠ 2 := by
        intro heq; subst heq; unfold ZSCfg.isScalarRegion at hsc; rw [hsd2] at hsc; cases hsc
      have hptr : a₁ = a₂ ∨ a₂ = a₁ + ρ₁.delta ρ₂ r := by
        dsimp only [ZSValRel] at ha
        rcases ha.2 with h1 | h2
        · first | exact Or.inl h1 | exact Or.inl (h1.1.trans h1.2.symm)
        · first
          | exact Or.inr h2
          | (rcases h2 with ⟨off, _, rfl, rfl⟩; exact Or.inr (by unfold Placement.delta; bv_omega))
      exact hother hr hrne hptr
    · cases hst
  | scal _ | optHdr _ _ | shiftedBase _ _ | wrapLimit _ => rw [hk] at hst; cases hst

/-! ## 2. Exact 5-Region (`zsCecOuterCfg`) ↔ 6-Region (`zsCecRunCfg` on `zsCecTo6 ρ`) Bridges -/

private theorem zs_cecOuterR4_isScalarByte (opt : Bool) (off : Nat) :
    (zsCecOuterR4Desc opt).isScalarByte off = fullM6HdrDesc.isScalarByte off := by
  unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot ZSStructDesc.slotKind
    zsCecOuterR4Desc
  by_cases hlt : off < fullM6HdrDesc.size <;>
    by_cases h8 : 8 * (off / 8) + 8 ≤ fullM6HdrDesc.size
  · simp only [hlt, h8, ↓reduceIte, zsMapTrie_find?]
    cases fullM6HdrDesc.ptrCells.find? (off / 8) with
    | none => rfl
    | some c =>
      cases opt <;> cases c with
      | ptr r _ | optPtr r | optPtrOff r =>
        match r with | 0 | 1 | 2 | _ + 3 => rfl
      | _ => rfl
  · simp only [hlt, h8, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]

private theorem zs_cecOuterR4_slotKind (opt : Bool) (q : Nat) :
    (zsCecOuterR4Desc opt).slotKind q =
      (if opt then zsCecOuterShiftOpt else zsCecOuterShiftTail) (fullM6HdrDesc.slotKind q) := by
  unfold ZSStructDesc.slotKind zsCecOuterR4Desc
  dsimp only
  split
  · rw [zsMapTrie_find?]
    cases fullM6HdrDesc.ptrCells.find? q with
    | none => cases opt <;> rfl
    | some c => rfl
  · cases opt <;> rfl

private theorem zs_cecKissatHdr_isScalarByte' (opt : Bool) (off : Nat) :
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

private theorem zs_cecKissatHdr_slotKind' (opt : Bool) (q : Nat) :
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

private theorem zs_r4_cases {r : RegionId} (h : r < 4) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  match r with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right h))

private theorem zs_r6_cases {r : RegionId} (h : r < 6) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
  match r with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | n + 6 => exact False.elim (Nat.not_lt_zero n (Nat.lt_of_add_lt_add_right h))

theorem zs_cecTo6_validPlacement {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten) {ρ : Placement}
    (hV : ZSValidPlacement (zsCecOuterCfg mode wh) ρ) (h3456 : 3456 ≤ ρ.size 4) :
    ZSValidPlacement (zsCecRunCfg mode wh) (zsCecTo6 ρ) := by
  have hnum5 : (zsCecOuterCfg mode wh).numRegions = 5 := by rcases hmode with rfl | rfl <;> rfl
  have hnum6 : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hfit4 : (ρ.base 4).toNat + ρ.size 4 < 2 ^ 64 := hV.fits 4 (by rw [hnum5]; decide)
  have hpos4 : 0 < (ρ.base 4).toNat := hV.base_pos (by rw [hnum5]; decide)
  have hal4 : (ρ.base 4).toNat % 8 = 0 :=
    hV.aligned 4 (by rw [hnum5]; decide) (by rcases hmode with rfl | rfl <;> rfl)
  have hb5_tn : ((zsCecTo6 ρ).base 5).toNat = (ρ.base 4).toNat + 3456 := by
    change (ρ.base 4 + 3456#64).toNat = _; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine
    { nonnull := fun r hr => by
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by rw [hnum6] at hr; omega
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hV.nonnull 0 (by rw [hnum5]; decide)
        · exact hV.nonnull 1 (by rw [hnum5]; decide)
        · exact hV.nonnull 2 (by rw [hnum5]; decide)
        · exact hV.nonnull 3 (by rw [hnum5]; decide)
        · exact hV.nonnull 4 (by rw [hnum5]; decide)
        · intro hz; have := congrArg BitVec.toNat hz; rw [hb5_tn] at this; simp at this
      aligned := fun r hr hal => by
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by rw [hnum6] at hr; omega
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hV.aligned 0 (by rw [hnum5]; decide) (by rcases hmode with rfl | rfl <;> cases hal)
        · exact hV.aligned 1 (by rw [hnum5]; decide) (by rcases hmode with rfl | rfl <;> cases hal)
        · exact hV.aligned 2 (by rw [hnum5]; decide) (by rcases hmode with rfl | rfl <;> rfl)
        · exact hV.aligned 3 (by rw [hnum5]; decide) (by rcases hmode with rfl | rfl <;> rfl)
        · exact hal4
        · rw [hb5_tn]; omega
      structSize := fun r hr sd hsd => by
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by rw [hnum6] at hr; omega
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hmode with rfl | rfl <;> cases hsd
        · rcases hmode with rfl | rfl <;> cases hsd
        · have : sd.size = 240 := by rcases hmode with rfl | rfl <;> cases hsd <;> rfl
          have hsz2 := hV.structSize 2 (by rw [hnum5]; decide) (zsCecOuterCtxDesc mode wh)
            (by rcases hmode with rfl | rfl <;> rfl)
          change 240 ≤ ρ.size 2 at hsz2; change sd.size ≤ ρ.size 2; omega
        · rcases hmode with rfl | rfl <;> cases hsd
        · have : sd.size = 3456 := by rcases hmode with rfl | rfl <;> cases hsd <;> rfl
          change sd.size ≤ 3456; omega
        · rcases hmode with rfl | rfl <;> cases hsd
      fits := fun r hr => by
        have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by rw [hnum6] at hr; omega
        rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hV.fits 0 (by rw [hnum5]; decide)
        · exact hV.fits 1 (by rw [hnum5]; decide)
        · exact hV.fits 2 (by rw [hnum5]; decide)
        · exact hV.fits 3 (by rw [hnum5]; decide)
        · change (ρ.base 4).toNat + 3456 < 2 ^ 64; omega
        · change ((zsCecTo6 ρ).base 5).toNat + (ρ.size 4 - 3456) < 2 ^ 64; rw [hb5_tn]; omega
      totalSize := by
        have htot := hV.totalSize
        unfold zsTotalSize at htot ⊢
        rw [hnum5] at htot; rw [hnum6]
        have hsum5 : ((List.range 5).map ρ.size).sum =
            ρ.size 0 + ρ.size 1 + ρ.size 2 + ρ.size 3 + ρ.size 4 := by
          simp [List.range_succ]; omega
        have hsum6 : ((List.range 6).map (zsCecTo6 ρ).size).sum =
            ρ.size 0 + ρ.size 1 + ρ.size 2 + ρ.size 3 + 3456 + (ρ.size 4 - 3456) := by
          simp [List.range_succ, zsCecTo6]; omega
        rw [hsum5] at htot; rw [hsum6]; omega
      disjoint := fun r₁ hr₁ r₂ hr₂ hne p hp₁ hp₂ => by
        rw [hnum6] at hr₁ hr₂
        have hin5 : ∀ r < 6, inRegion (zsCecTo6 ρ) r p →
            (r < 4 ∧ inRegion ρ r p) ∨ (r = 4 ∧ ∃ o < 3456, p = ρ.base 4 + BitVec.ofNat 64 o) ∨
            (r = 5 ∧ ∃ o < ρ.size 4 - 3456, p = ρ.base 4 + BitVec.ofNat 64 (3456 + o)) := by
          rintro r hr ⟨o, ho, rfl⟩
          rcases zs_r6_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl ⟨by decide, o, ho, rfl⟩
          · exact Or.inl ⟨by decide, o, ho, rfl⟩
          · exact Or.inl ⟨by decide, o, ho, rfl⟩
          · exact Or.inl ⟨by decide, o, ho, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, o, ho, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, o, ho, by
              change (ρ.base 4 + 3456#64) + BitVec.ofNat 64 o = _
              rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]⟩)
        rcases hin5 r₁ hr₁ hp₁ with ⟨h1, i1⟩ | ⟨rfl, o1, ho1, rfl⟩ | ⟨rfl, o1, ho1, rfl⟩ <;>
          rcases hin5 r₂ hr₂ hp₂ with ⟨h2, i2⟩ | ⟨rfl, o2, ho2, hpeq⟩ | ⟨rfl, o2, ho2, hpeq⟩
        · exact hV.disjoint r₁ (by rw [hnum5]; exact Nat.lt_trans h1 (by decide))
            r₂ (by rw [hnum5]; exact Nat.lt_trans h2 (by decide)) hne p i1 i2
        · exact hV.disjoint r₁ (by rw [hnum5]; exact Nat.lt_trans h1 (by decide))
            4 (by rw [hnum5]; decide) (Nat.ne_of_lt h1) p i1 ⟨o2, by omega, hpeq⟩
        · exact hV.disjoint r₁ (by rw [hnum5]; exact Nat.lt_trans h1 (by decide))
            4 (by rw [hnum5]; decide) (Nat.ne_of_lt h1) p i1 ⟨3456 + o2, by omega, hpeq⟩
        · exact hV.disjoint 4 (by rw [hnum5]; decide)
            r₂ (by rw [hnum5]; exact Nat.lt_trans h2 (by decide)) (Nat.ne_of_gt h2) _
            ⟨o1, by omega, rfl⟩ i2
        · exact hne rfl
        · have := hV.add_ofNat_inj (by rw [hnum5]; decide) (by omega) (by omega) hpeq
          omega
        · exact hV.disjoint 4 (by rw [hnum5]; decide)
            r₂ (by rw [hnum5]; exact Nat.lt_trans h2 (by decide)) (Nat.ne_of_gt h2) _
            ⟨3456 + o1, by omega, rfl⟩ i2
        · have := hV.add_ofNat_inj (by rw [hnum5]; decide) (by omega) (by omega) hpeq
          omega
        · exact hne rfl }

theorem zs_cecTo6_validPair {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten) {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρ₁ ρ₂) (h3456 : 3456 ≤ ρ₁.size 4) :
    ZSValidPair (zsCecRunCfg mode wh) (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) := by
  have hnum5 : (zsCecOuterCfg mode wh).numRegions = 5 := by rcases hmode with rfl | rfl <;> rfl
  have hnum6 : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hsz4_eq := hvp.sameSize 4 (by rw [hnum5]; decide)
  refine ⟨zs_cecTo6_validPlacement hmode hvp.valid₁ h3456,
    zs_cecTo6_validPlacement hmode hvp.valid₂ (hsz4_eq ▸ h3456), fun r hr => ?_⟩
  rw [hnum6] at hr
  rcases zs_r6_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hvp.sameSize 0 (by rw [hnum5]; decide)
  · exact hvp.sameSize 1 (by rw [hnum5]; decide)
  · exact hvp.sameSize 2 (by rw [hnum5]; decide)
  · exact hvp.sameSize 3 (by rw [hnum5]; decide)
  · change (3456 : Nat) = 3456; rfl
  · change ρ₁.size 4 - 3456 = ρ₂.size 4 - 3456; rw [hsz4_eq]

private theorem zs_cecTo6_inDom_iff {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten) {ρ : Placement} (h3456 : 3456 ≤ ρ.size 4)
    (p : BitVec 64) :
    zsInDom (zsCecRunCfg mode wh) (zsCecTo6 ρ) p ↔ zsInDom (zsCecOuterCfg mode wh) ρ p := by
  have hnum5 : (zsCecOuterCfg mode wh).numRegions = 5 := by rcases hmode with rfl | rfl <;> rfl
  have hnum6 : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  constructor
  · rintro ⟨r, hr, o, ho, rfl⟩
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, o, ho, rfl⟩
    · exact ⟨1, by omega, o, ho, rfl⟩
    · exact ⟨2, by omega, o, ho, rfl⟩
    · exact ⟨3, by omega, o, ho, rfl⟩
    · exact ⟨4, by omega, o, by change o < 3456 at ho; omega, rfl⟩
    · refine ⟨4, by omega, 3456 + o, by change o < ρ.size 4 - 3456 at ho; omega, ?_⟩
      change (ρ.base 4 + 3456#64) + BitVec.ofNat 64 o = _
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  · rintro ⟨r, hr, o, ho, rfl⟩
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, o, ho, rfl⟩
    · exact ⟨1, by omega, o, ho, rfl⟩
    · exact ⟨2, by omega, o, ho, rfl⟩
    · exact ⟨3, by omega, o, ho, rfl⟩
    · by_cases hlt : o < 3456
      · exact ⟨4, by omega, o, hlt, rfl⟩
      · refine ⟨5, by omega, o - 3456, by change o - 3456 < ρ.size 4 - 3456; omega, ?_⟩
        change _ = (ρ.base 4 + 3456#64) + BitVec.ofNat 64 (o - 3456)
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]

private theorem zs_cecOuter_ctx_to_run6 {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten) {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρ₁ ρ₂) (h3456 : 3456 ≤ ρ₁.size 4)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁ m₂)
    (q : Nat) (hq : (zsCecRunCtxDesc mode wh).slotKind q ≠ .scal)
    {v₁ v₂ : BitVec 64}
    (hl1 : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁)
    (hl2 : loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂)
    (hsub : loadVal m₁ i64 (ρ₁.base 2 + 144#64) = some (ρ₁.base 4) ∧
            loadVal m₂ i64 (ρ₂.base 2 + 144#64) = some (ρ₂.base 4))
    (hend : loadVal m₁ i64 (ρ₁.base 2 + 8#64) = some (ρ₁.base 4 + BitVec.ofNat 64 (ρ₁.size 4)) ∧
            loadVal m₂ i64 (ρ₂.base 2 + 8#64) = some (ρ₂.base 4 + BitVec.ofNat 64 (ρ₁.size 4))) :
    ZSValRel (zsCecRunCfg mode wh) (zsCecTo6 ρ₁) (zsCecTo6 ρ₂)
      (.ofCellKind ((zsCecRunCtxDesc mode wh).slotKind q)) i64 v₁ v₂ := by
  have hnum5 : (zsCecOuterCfg mode wh).numRegions = 5 := by rcases hmode with rfl | rfl <;> rfl
  have hnum6 : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hvp6 := zs_cecTo6_validPair hmode hvp h3456
  have hq30 : q < 30 := by
    by_cases h : q < 30; · exact h
    · exfalso; apply hq; unfold ZSStructDesc.slotKind zsCecRunCtxDesc
      simp [show ¬ 8 * q + 8 ≤ 240 by omega]
  by_cases hq1 : q = 1
  · subst hq1
    have hv1 : v₁ = ρ₁.base 4 + BitVec.ofNat 64 (ρ₁.size 4) :=
        Option.some.inj (hl1.symm.trans hend.1)
    have hv2 : v₂ = ρ₂.base 4 + BitVec.ofNat 64 (ρ₁.size 4) :=
        Option.some.inj (hl2.symm.trans hend.2)
    subst hv1; subst hv2
    have hsk : (zsCecRunCtxDesc mode wh).slotKind 1 = .ptr 5 true := by
      rcases hmode with rfl | rfl <;> cases wh <;> rfl
    rw [hsk]; dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64]
    refine ⟨by rw [hnum6]; decide, ρ₁.size 4 - 3456, Nat.zero_le _, Nat.le_refl _, ?_, ?_⟩
    · change _ = (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 (ρ₁.size 4 - 3456)
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h3456]
    · change _ = (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 (ρ₁.size 4 - 3456)
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h3456]
  · by_cases hq18 : q = 18
    · subst hq18
      have hv1 : v₁ = ρ₁.base 4 := Option.some.inj (hl1.symm.trans hsub.1)
      have hv2 : v₂ = ρ₂.base 4 := Option.some.inj (hl2.symm.trans hsub.2)
      subst hv1; subst hv2
      have hsk : (zsCecRunCtxDesc mode wh).slotKind 18 = .shiftedBase 5 3456 := by
        rcases hmode with rfl | rfl <;> cases wh <;> rfl
      rw [hsk]; dsimp only [ZSRKind.ofCellKind, ZSValRel, i64]
      have hfit1 := hvp.valid₁.fits 4 (by rw [hnum5]; decide)
      have hfit2 := hvp.valid₂.fits 4 (by rw [hnum5]; decide)
      have hsz4_2 := hvp.sameSize 4 (by rw [hnum5]; decide)
      have hpos1 := hvp.valid₁.base_pos (r := 4) (by rw [hnum5]; decide)
      have hpos2 := hvp.valid₂.base_pos (r := 4) (by rw [hnum5]; decide)
      refine ⟨by rw [hnum6]; decide, ?_, ?_, ?_, ?_⟩
      · change 3456 < (ρ₁.base 4 + 3456#64).toNat
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · change 3456 < (ρ₂.base 4 + 3456#64).toNat
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · change ρ₁.base 4 = (ρ₁.base 4 + 3456#64) - 3456#64; bv_omega
      · change ρ₂.base 4 = (ρ₂.base 4 + 3456#64) - 3456#64; bv_omega
    · have hsame : (zsCecRunCtxDesc mode wh).slotKind q =
          (zsCecOuterCtxDesc mode wh).slotKind q := by
        have hall : ∀ (m : ZSCecMode) (w : Bool),
            ((List.range 30).all fun k =>
              k == 1 || k == 18 ||
                ((zsCecRunCtxDesc m w).slotKind k == (zsCecOuterCtxDesc m w).slotKind k)) = true :=
                  by
          intro m w; cases m <;> cases w <;> t_kernel_rfl
        have h1 := List.all_eq_true.mp (hall mode wh) q (List.mem_range.mpr hq30)
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        rcases h1 with (h1 | h18) | heq
        · exact False.elim (hq1 h1)
        · exact False.elim (hq18 h18)
        · exact heq
      have hq_o : (zsCecOuterCtxDesc mode wh).slotKind q ≠ .scal := hsame ▸ hq
      have hr := hm.ptrSlots 2 (by rw [hnum5]; decide) (zsCecOuterCtxDesc mode wh)
        (by rcases hmode with rfl | rfl <;> rfl) q hq_o v₁ v₂ hl1 hl2
      rw [hsame]
      cases hsk : (zsCecOuterCtxDesc mode wh).slotKind q with
      | scal => exact False.elim (hq_o hsk)
      | ptr r b =>
        rw [hsk] at hr
        have hr4 : r < 4 := by
          have hall4 : ∀ (m : ZSCecMode) (w : Bool),
              ((List.range 30).all fun k =>
                k == 1 || k == 18 ||
                  match (zsCecOuterCtxDesc m w).slotKind k with
                  | .ptr r _ => decide (r < 4)
                  | _ => true) = true := by
            intro m w; cases m <;> cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall4 mode wh) q (List.mem_range.mpr hq30)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
          rw [hsk] at h2; exact of_decide_eq_true h2
        have hr4c := zs_r4_cases hr4
        have hb1 : (zsCecTo6 ρ₁).base r = ρ₁.base r := by
          rcases hr4c with rfl | rfl | rfl | rfl <;> rfl
        have hb2 : (zsCecTo6 ρ₂).base r = ρ₂.base r := by
          rcases hr4c with rfl | rfl | rfl | rfl <;> rfl
        have hs1 : (zsCecTo6 ρ₁).size r = ρ₁.size r := by
          rcases hr4c with rfl | rfl | rfl | rfl <;> rfl
        cases b
        · dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
          exact ⟨by rw [hnum6]; exact Nat.lt_trans hr4 (by decide), by simpa [Placement.delta, hb1,
            hb2] using hr.2⟩
        · dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
          rcases hr with ⟨_, o, h1, h2, h3, h4⟩
          exact ⟨by rw [hnum6]; exact Nat.lt_trans hr4 (by decide), o, h1, by rw [hs1]; exact h2,
            by rw [hb1]; exact h3, by rw [hb2]; exact h4⟩
      | shiftedBase r h =>
        rw [hsk] at hr
        have hr3 : r = 3 := by
          have hall3 : ∀ (m : ZSCecMode) (w : Bool),
              ((List.range 30).all fun k =>
                k == 1 || k == 18 ||
                  match (zsCecOuterCtxDesc m w).slotKind k with
                  | .shiftedBase r _ => r == 3
                  | _ => true) = true := by
            intro m w; cases m <;> cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall3 mode wh) q (List.mem_range.mpr hq30)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
          rw [hsk] at h2; exact beq_iff_eq.mp h2
        subst hr3
        dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
        exact ⟨by rw [hnum6]; decide, hr.2⟩
      | hdrPtr r off =>
        rw [hsk] at hr
        have hr4 : r = 4 ∧ off = 2304 := by
          have hall4 : ∀ (m : ZSCecMode) (w : Bool),
              ((List.range 30).all fun k =>
                k == 1 || k == 18 ||
                  match (zsCecOuterCtxDesc m w).slotKind k with
                  | .hdrPtr r o => r == 4 && o == 2304
                  | _ => true) = true := by
            intro m w; cases m <;> cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall4 mode wh) q (List.mem_range.mpr hq30)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
          rw [hsk] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2
        rcases hr4 with ⟨rfl, rfl⟩
        dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
        rcases hr with ⟨_, o, h1, h2, h3, _, h5, h6⟩
        exact ⟨by rw [hnum6]; decide, o, h1, h2, h3, by change o ≤ 3456; omega, h5, h6⟩
      | optPtr _ | optPtrOff _ | shiftedCap _ _ | tailPtr _ _ _ =>
        have hnone : ∀ (m : ZSCecMode) (w : Bool),
            ((List.range 30).all fun k =>
              k == 1 || k == 18 ||
                match (zsCecOuterCtxDesc m w).slotKind k with
                | .optPtr _ | .optPtrOff _ | .shiftedCap _ _ | .tailPtr _ _ _ => false
                | _ => true) = true := by
          intro m w; cases m <;> cases w <;> t_kernel_rfl
        have h1 := List.all_eq_true.mp (hnone mode wh) q (List.mem_range.mpr hq30)
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
        rw [hsk] at h2; cases h2

private theorem zs_cecRun6_ctx_to_outer {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten) {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρ₁ ρ₂) (h3456 : 3456 ≤ ρ₁.size 4)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecRunCfg mode wh) (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂)
    (q : Nat) (hq : (zsCecOuterCtxDesc mode wh).slotKind q ≠ .scal)
    {v₁ v₂ : BitVec 64}
    (hl1 : loadVal m₁ i64 (ρ₁.base 2 + BitVec.ofNat 64 (8 * q)) = some v₁)
    (hl2 : loadVal m₂ i64 (ρ₂.base 2 + BitVec.ofNat 64 (8 * q)) = some v₂) :
    ZSValRel (zsCecOuterCfg mode wh) ρ₁ ρ₂
      (.ofCellKind ((zsCecOuterCtxDesc mode wh).slotKind q)) i64 v₁ v₂ := by
  have hnum5 : (zsCecOuterCfg mode wh).numRegions = 5 := by rcases hmode with rfl | rfl <;> rfl
  have hnum6 : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hq30 : q < 30 := by
    by_cases h : q < 30; · exact h
    · exfalso; apply hq; unfold ZSStructDesc.slotKind zsCecOuterCtxDesc
      simp [show ¬ 8 * q + 8 ≤ 240 by omega]
  by_cases hq1 : q = 1
  · subst hq1
    have hsk_o : (zsCecOuterCtxDesc mode wh).slotKind 1 = .ptr 4 true := by
      rcases hmode with rfl | rfl <;> cases wh <;> rfl
    have hsk_r : (zsCecRunCtxDesc mode wh).slotKind 1 = .ptr 5 true := by
      rcases hmode with rfl | rfl <;> cases wh <;> rfl
    have hr := hm.ptrSlots 2 (by rw [hnum6]; decide) (zsCecRunCtxDesc mode wh)
      (by rcases hmode with rfl | rfl <;> rfl) 1 (by rw [hsk_r]; decide) v₁ v₂ hl1 hl2
    rw [hsk_r] at hr; rw [hsk_o]
    dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
    rcases hr with ⟨_, o, _, ho_le, rfl, rfl⟩
    refine ⟨by rw [hnum5]; decide, 3456 +
        o, Nat.zero_le _, by change o ≤ ρ₁.size 4 - 3456 at ho_le; omega, ?_, ?_⟩
    · change (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o = _
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    · change (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o = _
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  · by_cases hq18 : q = 18
    · subst hq18
      have hsk_o : (zsCecOuterCtxDesc mode wh).slotKind 18 = .hdrPtr 4 0 := by
        rcases hmode with rfl | rfl <;> cases wh <;> rfl
      have hsk_r : (zsCecRunCtxDesc mode wh).slotKind 18 = .shiftedBase 5 3456 := by
        rcases hmode with rfl | rfl <;> cases wh <;> rfl
      have hr := hm.ptrSlots 2 (by rw [hnum6]; decide) (zsCecRunCtxDesc mode wh)
        (by rcases hmode with rfl | rfl <;> rfl) 18 (by rw [hsk_r]; decide) v₁ v₂ hl1 hl2
      rw [hsk_r] at hr; rw [hsk_o]
      dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
      rcases hr with ⟨_, _, _, rfl, rfl⟩
      refine ⟨by rw [hnum5]; decide, 0, Nat.le_refl _, Nat.le_refl _, by simp, Nat.zero_le _, ?_,
          ?_⟩
      · change (ρ₁.base 4 + 3456#64) - 3456#64 = ρ₁.base 4 + 0#64; bv_omega
      · change (ρ₂.base 4 + 3456#64) - 3456#64 = ρ₂.base 4 + 0#64; bv_omega
    · have hsame : (zsCecRunCtxDesc mode wh).slotKind q =
          (zsCecOuterCtxDesc mode wh).slotKind q := by
        have hall : ∀ (m : ZSCecMode) (w : Bool),
            ((List.range 30).all fun k =>
              k == 1 || k == 18 ||
                ((zsCecRunCtxDesc m w).slotKind k == (zsCecOuterCtxDesc m w).slotKind k)) = true :=
                  by
          intro m w; cases m <;> cases w <;> t_kernel_rfl
        have h1 := List.all_eq_true.mp (hall mode wh) q (List.mem_range.mpr hq30)
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h.elim hq1 hq18)
      have hr := hm.ptrSlots 2 (by rw [hnum6]; decide) (zsCecRunCtxDesc mode wh)
        (by rcases hmode with rfl | rfl <;> rfl) q (hsame.symm ▸ hq) v₁ v₂ hl1 hl2
      rw [hsame] at hr
      cases hsk : (zsCecOuterCtxDesc mode wh).slotKind q with
      | scal => exact False.elim (hq hsk)
      | ptr r b =>
        rw [hsk] at hr
        have hr4 : r < 4 := by
          have hall4 : ∀ (m : ZSCecMode) (w : Bool),
              ((List.range 30).all fun k =>
                k == 1 || k == 18 ||
                  match (zsCecOuterCtxDesc m w).slotKind k with
                  | .ptr r _ => decide (r < 4)
                  | _ => true) = true := by
            intro m w; cases m <;> cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall4 mode wh) q (List.mem_range.mpr hq30)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
          rw [hsk] at h2; exact of_decide_eq_true h2
        have hr4c := zs_r4_cases hr4
        have hb1 : (zsCecTo6 ρ₁).base r = ρ₁.base r := by
          rcases hr4c with rfl | rfl | rfl | rfl <;> rfl
        have hb2 : (zsCecTo6 ρ₂).base r = ρ₂.base r := by
          rcases hr4c with rfl | rfl | rfl | rfl <;> rfl
        have hs1 : (zsCecTo6 ρ₁).size r = ρ₁.size r := by
          rcases hr4c with rfl | rfl | rfl | rfl <;> rfl
        cases b
        · dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
          exact ⟨by rw [hnum5]; exact Nat.lt_trans hr4 (by decide), by simpa [Placement.delta, hb1,
            hb2] using hr.2⟩
        · dsimp only [ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr ⊢
          rcases hr with ⟨_, o, h1, h2, h3, h4⟩
          rw [hs1] at h2; rw [hb1] at h3; rw [hb2] at h4
          exact ⟨by rw [hnum5]; exact Nat.lt_trans hr4 (by decide), o, h1, h2, h3, h4⟩
      | shiftedBase r h =>
        rw [hsk] at hr
        have hr3 : r = 3 := by
          have hall3 : ∀ (m : ZSCecMode) (w : Bool),
              ((List.range 30).all fun k =>
                k == 1 || k == 18 ||
                  match (zsCecOuterCtxDesc m w).slotKind k with
                  | .shiftedBase r _ => r == 3
                  | _ => true) = true := by
            intro m w; cases m <;> cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall3 mode wh) q (List.mem_range.mpr hq30)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
          rw [hsk] at h2; exact beq_iff_eq.mp h2
        subst hr3
        dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
        exact ⟨by rw [hnum5]; decide, hr.2⟩
      | hdrPtr r off =>
        rw [hsk] at hr
        have hr4 : r = 4 ∧ off = 2304 := by
          have hall4 : ∀ (m : ZSCecMode) (w : Bool),
              ((List.range 30).all fun k =>
                k == 1 || k == 18 ||
                  match (zsCecOuterCtxDesc m w).slotKind k with
                  | .hdrPtr r o => r == 4 && o == 2304
                  | _ => true) = true := by
            intro m w; cases m <;> cases w <;> t_kernel_rfl
          have h1 := List.all_eq_true.mp (hall4 mode wh) q (List.mem_range.mpr hq30)
          simp only [Bool.or_eq_true, beq_iff_eq] at h1
          have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
          rw [hsk] at h2; simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2
        rcases hr4 with ⟨rfl, rfl⟩
        dsimp only [ZSRKind.ofCellKind, ZSValRel, i64] at hr ⊢
        rcases hr with ⟨_, o, h1, h2, h3, _, h5, h6⟩
        exact ⟨by rw [hnum5]; decide, o, h1, h2, h3, by omega, h5, h6⟩
      | optPtr _ | optPtrOff _ | shiftedCap _ _ | tailPtr _ _ _ =>
        have hnone : ∀ (m : ZSCecMode) (w : Bool),
            ((List.range 30).all fun k =>
              k == 1 || k == 18 ||
                match (zsCecOuterCtxDesc m w).slotKind k with
                | .optPtr _ | .optPtrOff _ | .shiftedCap _ _ | .tailPtr _ _ _ => false
                | _ => true) = true := by
          intro m w; cases m <;> cases w <;> t_kernel_rfl
        have h1 := List.all_eq_true.mp (hnone mode wh) q (List.mem_range.mpr hq30)
        simp only [Bool.or_eq_true, beq_iff_eq] at h1
        have h2 := h1.resolve_left (fun h => h.elim hq1 hq18)
        rw [hsk] at h2; cases h2

private theorem zs_cecOuter_isScalarByte_ctx (mode : ZSCecMode) (wh : Bool) (off : Nat) :
    (zsCecRunCtxDesc mode wh).isScalarByte off = (zsCecOuterCtxDesc mode wh).isScalarByte off := by
  unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
  by_cases hlt : off < 240
  · have hq : off / 8 < 30 := by omega
    have hall : ∀ (m : ZSCecMode) (w : Bool),
        ((List.range 30).all fun k =>
          (match (zsCecRunCtxDesc m w).slotKind k with
           | .scal | .shiftedCap _ _ => true
           | _ => false) ==
          (match (zsCecOuterCtxDesc m w).slotKind k with
           | .scal | .shiftedCap _ _ => true
           | _ => false)) =
          true := by
      intro m w; cases m <;> cases w <;> t_kernel_rfl
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp (hall mode wh) (off / 8) (List.mem_range.mpr hq))
    change (if off < 240 then _ else true) = (if off < 240 then _ else true)
    simp only [hlt, ↓reduceIte]; exact h1
  · change (if off < 240 then _ else true) = (if off < 240 then _ else true)
    simp only [hlt, ↓reduceIte]

theorem zs_cecOuter_to_run6_ko {wh : Bool} {dimOff dimCap : Nat} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg .kissatOnly wh) ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecOuterCfg .kissatOnly wh) ρ₁ ρ₂ m₁ m₂)
    (hinv : ZSCecOuterInv .kissatOnly wh dimOff dimCap ρ₁ ρ₂ m₁ m₂) :
    ZSMemRel (zsCecRunCfg .kissatOnly wh) (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂ := by
  have hnum5 : (zsCecOuterCfg .kissatOnly wh).numRegions = 5 := rfl
  have hnum6 : (zsCecRunCfg .kissatOnly wh).numRegions = 6 := rfl
  obtain ⟨h3456, _, he1, he2, hs1, hs2⟩ := hinv.subWork
  have hsz4_2 := hvp.sameSize 4 (by rw [hnum5]; decide)
  refine ⟨fun p hp => (zs_cecTo6_inDom_iff (Or.inl rfl) h3456 p).mpr (hm.dom₁ p hp),
    fun p hp => (zs_cecTo6_inDom_iff (Or.inl rfl) (hsz4_2 ▸ h3456) p).mpr (hm.dom₂ p hp),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr o ho
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm.mappedEq 0 (by rw [hnum5]; decide) o ho
    · exact hm.mappedEq 1 (by rw [hnum5]; decide) o ho
    · exact hm.mappedEq 2 (by rw [hnum5]; decide) o ho
    · exact hm.mappedEq 3 (by rw [hnum5]; decide) o ho
    · exact hm.mappedEq 4 (by rw [hnum5]; decide) o (by change o < 3456 at ho; omega)
    · change (m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true ↔
        (m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm.mappedEq 4 (by rw [hnum5]; decide) (3456 +
        o) (by change o < ρ₁.size 4 - 3456 at ho; omega)
  · intro r hr o ho hsc
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hm.scalarBytes 0 (by rw [hnum5]; decide) o ho rfl
    · exact hm.scalarBytes 1 (by rw [hnum5]; decide) o ho rfl
    · exact hm.scalarBytes 2 (by rw [hnum5]; decide) o ho (by
        change (zsCecOuterCtxDesc .kissatOnly wh).isScalarByte o = true
        rw [← zs_cecOuter_isScalarByte_ctx]; exact hsc)
    · exact hm.scalarBytes 3 (by rw [hnum5]; decide) o ho rfl
    · exact hm.scalarBytes 4 (by rw [hnum5]; decide) o (by change o < 3456 at ho; omega) (by
        change (zsCecOuterR4Desc true).isScalarByte o = true
        change (zsCecKissatHdrDesc true).isScalarByte o = true at hsc
        rw [zs_cecOuterR4_isScalarByte, ← zs_cecKissatHdr_isScalarByte']; exact hsc)
    · change m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o) =
        m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o)
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
        BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm.scalarBytes 4 (by rw [hnum5]; decide) (3456 +
        o) (by change o < ρ₁.size 4 - 3456 at ho; omega)
        (by unfold ZSCfg.isScalarByte zsCecOuterCfg ZSCfg.struct? ZSStructDesc.isScalarByte
            change (if 3456 + o < 3456 then _ else true) = true
            simp [show ¬ 3456 + o < 3456 by omega])
  · intro r hr sd hsd q hq v₁ v₂ hl1 hl2
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    unfold ZSCfg.struct? zsCecRunCfg at hsd
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hsd
    · cases hsd
    · cases hsd
      exact zs_cecOuter_ctx_to_run6 (Or.inl rfl) hvp h3456 hm q hq hl1 hl2 ⟨hs1, hs2⟩ ⟨he1, he2⟩
    · cases hsd
    · cases hsd
      have hq_o : (zsCecOuterR4Desc true).slotKind q ≠ .scal := by
        rw [zs_cecOuterR4_slotKind]; rw [zs_cecKissatHdr_slotKind'] at hq
        cases hsk : fullM6HdrDesc.slotKind q with
        | scal => rw [hsk] at hq; exact False.elim (hq rfl)
        | ptr r' _ | optPtr r' | optPtrOff r' =>
          match r' with | 0 | 1 | 2 | _ + 3 => intro h; cases h
        | _ => intro h; cases h
      have hr4 :=
          hm.ptrSlots 4 (by rw [hnum5]; decide) (zsCecOuterR4Desc true) rfl q hq_o v₁ v₂ hl1 hl2
      rw [zs_cecOuterR4_slotKind] at hr4; rw [zs_cecKissatHdr_slotKind']
      have hd5 : (zsCecTo6 ρ₁).delta (zsCecTo6 ρ₂) 5 = ρ₁.delta ρ₂ 4 := by
        change (ρ₂.base 4 + 3456#64) - (ρ₁.base 4 + 3456#64) = ρ₂.base 4 - ρ₁.base 4; bv_omega
      cases hsk : fullM6HdrDesc.slotKind q with
      | scal => rw [zs_cecKissatHdr_slotKind', hsk] at hq; exact False.elim (hq rfl)
      | ptr r' _ | optPtr r' | optPtrOff r' =>
        rw [hsk] at hr4
        match r' with
        | 0 =>
          dsimp only [zsCecOuterShiftOpt, zsShiftCellRegOpt, beq_self_eq_true, ↓reduceIte,
            ZSRKind.ofCellKind, ZSValRel, i64] at hr4 ⊢
          exact ⟨by rw [hnum6]; decide, hr4.2⟩
        | 2 =>
          dsimp only [zsCecOuterShiftOpt, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, ZSRKind.ofCellKind, ZSValRel,
              i64] at hr4 ⊢
          refine ⟨by rw [hnum6]; decide, ?_⟩
          change v₁ = v₂ ∨ v₂ = v₁ + (zsCecTo6 ρ₁).delta (zsCecTo6 ρ₂) 5
          rw [hd5]; exact hr4.2
        | 1 | _ + 3 =>
          have hall : ((List.range 432).all fun k =>
              match fullM6HdrDesc.slotKind k with
              | .scal | .ptr 0 _ | .ptr 2 _ | .optPtr 2 => true | _ => false) = true := by
            t_kernel_rfl
          have hq432 : q < 432 := by
            by_cases h : q < 432; · exact h
            · exfalso; unfold ZSStructDesc.slotKind at hsk
              change (if 8 * q + 8 ≤ 3456 then _ else ZSCellKind.scal) = _ at hsk
              simp [show ¬ 8 * q + 8 ≤ 3456 by omega] at hsk
          have hok := List.all_eq_true.mp hall q (List.mem_range.mpr hq432)
          rw [hsk] at hok; cases hok
      | shiftedBase _ _ | shiftedCap _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
        have hall : ((List.range 432).all fun k =>
            match fullM6HdrDesc.slotKind k with
            | .scal | .ptr 0 _ | .ptr 2 _ | .optPtr 2 => true | _ => false) = true := by
          t_kernel_rfl
        have hq432 : q < 432 := by
          by_cases h : q < 432; · exact h
          · exfalso; unfold ZSStructDesc.slotKind at hsk
            change (if 8 * q + 8 ≤ 3456 then _ else ZSCellKind.scal) = _ at hsk
            simp [show ¬ 8 * q + 8 ≤ 3456 by omega] at hsk
        have hok := List.all_eq_true.mp hall q (List.mem_range.mpr hq432)
        rw [hsk] at hok; cases hok
    · cases hsd
  · intro r hr sd hsd fr hfr hle bs hbs
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    unfold ZSCfg.struct? zsCecRunCfg at hsd
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hsd
    · cases hsd
    · cases hsd; exact hm.fieldRanges₁ 2 (by rw [hnum5]; decide) _ rfl fr hfr hle bs hbs
    · cases hsd
    · cases hsd; cases hfr
    · cases hsd
  · intro r hr sd hsd fr hfr hle bs hbs
    have hr6 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by change r < 6 at hr; omega
    unfold ZSCfg.struct? zsCecRunCfg at hsd
    rcases hr6 with rfl | rfl | rfl | rfl | rfl | rfl
    · cases hsd
    · cases hsd
    · cases hsd; exact hm.fieldRanges₂ 2 (by rw [hnum5]; decide) _ rfl fr hfr hle bs hbs
    · cases hsd
    · cases hsd; cases hfr
    · cases hsd

theorem zs_cecOuter_to_preKitten {wh : Bool} {dimOff dimCap : Nat} {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecOuterCfg .withKitten wh) ρ₁ ρ₂ m₁ m₂)
    (hinv : ZSCecOuterInv .withKitten wh dimOff dimCap ρ₁ ρ₂ m₁ m₂) :
    ZSCecPreKittenRel wh (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂ ∧
      ZSCecR4OptSlots (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂ := by
  have hnum5 : (zsCecOuterCfg .withKitten wh).numRegions = 5 := rfl
  obtain ⟨h512, he1, he2, hs1, hs2⟩ := hinv.subWork
  have h3456 : 3456 ≤ ρ₁.size 4 := by omega
  have hsz4_2 := hvp.sameSize 4 (by rw [hnum5]; decide)
  constructor
  · refine ⟨fun p hp => (zs_cecTo6_inDom_iff (Or.inr rfl) h3456 p).mpr (hm.dom₁ p hp),
      fun p hp => (zs_cecTo6_inDom_iff (Or.inr rfl) (hsz4_2 ▸ h3456) p).mpr (hm.dom₂ p hp),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr o ho
      rcases zs_r6_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hm.mappedEq 0 (by rw [hnum5]; decide) o ho
      · exact hm.mappedEq 1 (by rw [hnum5]; decide) o ho
      · exact hm.mappedEq 2 (by rw [hnum5]; decide) o ho
      · exact hm.mappedEq 3 (by rw [hnum5]; decide) o ho
      · exact hm.mappedEq 4 (by rw [hnum5]; decide) o (by change o < 3456 at ho; omega)
      · change (m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true ↔
          (m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o)).isSome = true
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hm.mappedEq 4 (by rw [hnum5]; decide) (3456 +
          o) (by change o < ρ₁.size 4 - 3456 at ho; omega)
    · intro r hr o ho hsc
      rcases zs_r6_cases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hm.scalarBytes 0 (by rw [hnum5]; decide) o ho rfl
      · exact hm.scalarBytes 1 (by rw [hnum5]; decide) o ho rfl
      · exact hm.scalarBytes 2 (by rw [hnum5]; decide) o ho (by
          change (zsCecOuterCtxDesc .withKitten wh).isScalarByte o = true
          rw [← zs_cecOuter_isScalarByte_ctx]; exact hsc)
      · exact hm.scalarBytes 3 (by rw [hnum5]; decide) o ho rfl
      · exact hm.scalarBytes 4 (by rw [hnum5]; decide) o (by change o < 3456 at ho; omega) (by
          change (zsCecOuterR4Desc false).isScalarByte o = true
          change (zsCecKissatHdrDesc false).isScalarByte o = true at hsc
          rw [zs_cecOuterR4_isScalarByte, ← zs_cecKissatHdr_isScalarByte']; exact hsc)
      · change m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o) =
          m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o)
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hm.scalarBytes 4 (by rw [hnum5]; decide) (3456 +
          o) (by change o < ρ₁.size 4 - 3456 at ho; omega)
          (by unfold ZSCfg.isScalarByte zsCecOuterCfg ZSCfg.struct? ZSStructDesc.isScalarByte
              change (if 3456 + o < 3456 then _ else true) = true
              simp [show ¬ 3456 + o < 3456 by omega])
    · intro q hq v₁ v₂ hl1 hl2
      exact zs_cecOuter_ctx_to_run6 (Or.inr rfl) hvp h3456 hm q hq hl1 hl2 ⟨hs1, hs2⟩ ⟨he1, he2⟩
    · intro fr hfr hle bs hbs
      have hfr_eq : (zsCecRunCtxDesc .withKitten wh).fieldRanges =
          (zsCecOuterCtxDesc .withKitten wh).fieldRanges := by cases wh <;> rfl
      exact hm.fieldRanges₁ 2 (by rw [hnum5]; decide) _ rfl fr (hfr_eq ▸ hfr) hle bs hbs
    · intro fr hfr hle bs hbs
      have hfr_eq : (zsCecRunCtxDesc .withKitten wh).fieldRanges =
          (zsCecOuterCtxDesc .withKitten wh).fieldRanges := by cases wh <;> rfl
      exact hm.fieldRanges₂ 2 (by rw [hnum5]; decide) _ rfl fr (hfr_eq ▸ hfr) hle bs hbs
  · unfold ZSCecR4OptSlots
    intro q _ hne v₁ v₂ hl1 hl2
    have hq_o : (zsCecOuterR4Desc false).slotKind q ≠ .scal := by
      rw [zs_cecOuterR4_slotKind]
      cases hsk : fullM6HdrDesc.slotKind q with
      | scal => exact False.elim (hne hsk)
      | ptr r' _ | optPtr r' => match r' with | 0 | 1 | 2 | _ + 3 => intro h; cases h
      | _ => intro h; cases h
    have hr4 :=
        hm.ptrSlots 4 (by rw [hnum5]; decide) (zsCecOuterR4Desc false) rfl q hq_o v₁ v₂ hl1 hl2
    rw [zs_cecOuterR4_slotKind] at hr4
    have hd5 : (zsCecTo6 ρ₁).delta (zsCecTo6 ρ₂) 5 = ρ₁.delta ρ₂ 4 := by
      change (ρ₂.base 4 + 3456#64) - (ρ₁.base 4 + 3456#64) = ρ₂.base 4 - ρ₁.base 4; bv_omega
    cases hsk : fullM6HdrDesc.slotKind q with
    | ptr r' b =>
      match r' with
      | 0 =>
        rw [hsk] at hr4
        cases b
        · dsimp only [zsCecOuterShiftTail, ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr4
          exact Or.inr hr4.2
        · dsimp only [zsCecOuterShiftTail, ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr4
          rcases hr4 with ⟨_, o, _, _, rfl, rfl⟩
          exact Or.inr (by
            change ρ₂.base 3 + BitVec.ofNat 64 o =
              ρ₁.base 3 + BitVec.ofNat 64 o + (ρ₂.base 3 - ρ₁.base 3)
            bv_omega)
      | 2 =>
        rw [hsk] at hr4
        dsimp only [zsCecOuterShiftTail, ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr4
        rcases hr4 with ⟨_, _, o, _, _, rfl, rfl⟩
        rw [hd5]; exact Or.inr (by unfold Placement.delta; bv_omega)
      | 1 | _ + 3 => trivial
    | optPtr r' =>
      match r' with
      | 2 =>
        rw [hsk] at hr4
        dsimp only [zsCecOuterShiftTail, ZSRKind.ofCellKind, ZSValRel, i64] at hr4
        rcases hr4.2 with ⟨hv1, hv2⟩ | ⟨o, _, rfl, rfl⟩
        · exact Or.inl (hv1.trans hv2.symm)
        · rw [hd5]; exact Or.inr (by unfold Placement.delta; bv_omega)
      | 0 | 1 | _ + 3 => trivial
    | _ => trivial

theorem zs_cecRun6_to_outer {mode : ZSCecMode} {wh : Bool}
    (hmode : mode = .kissatOnly ∨ mode = .withKitten) {ρ₁ ρ₂ : Placement}
    (hvp : ZSValidPair (zsCecOuterCfg mode wh) ρ₁ ρ₂) (h3456 : 3456 ≤ ρ₁.size 4)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel (zsCecRunCfg mode wh) (zsCecTo6 ρ₁) (zsCecTo6 ρ₂) m₁ m₂) :
    ZSMemRel (zsCecOuterCfg mode wh) ρ₁ ρ₂ m₁ m₂ := by
  have hnum5 : (zsCecOuterCfg mode wh).numRegions = 5 := by rcases hmode with rfl | rfl <;> rfl
  have hnum6 : (zsCecRunCfg mode wh).numRegions = 6 := by rcases hmode with rfl | rfl <;> rfl
  have hsz4_2 := hvp.sameSize 4 (by omega)
  have hsz4_le : ρ₁.size 4 ≤ qbe3MaxBytes := by
    have htot := hvp.valid₁.totalSize
    unfold zsTotalSize at htot
    have hsum5 : ((List.range 5).map ρ₁.size).sum =
        ρ₁.size 0 + ρ₁.size 1 + ρ₁.size 2 + ρ₁.size 3 + ρ₁.size 4 := by
      simp [List.range_succ]; omega
    rw [hnum5, hsum5] at htot; omega
  have hd5 : (zsCecTo6 ρ₁).delta (zsCecTo6 ρ₂) 5 = ρ₁.delta ρ₂ 4 := by
    change (ρ₂.base 4 + 3456#64) - (ρ₁.base 4 + 3456#64) = ρ₂.base 4 - ρ₁.base 4; bv_omega
  refine ⟨fun p hp => (zs_cecTo6_inDom_iff hmode h3456 p).mp (hm.dom₁ p hp),
    fun p hp => (zs_cecTo6_inDom_iff hmode (hsz4_2 ▸ h3456) p).mp (hm.dom₂ p hp),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr o ho
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · exact hm.mappedEq 0 (by omega) o ho
    · exact hm.mappedEq 1 (by omega) o ho
    · exact hm.mappedEq 2 (by omega) o ho
    · exact hm.mappedEq 3 (by omega) o ho
    · by_cases hlt : o < 3456
      · exact hm.mappedEq 4 (by omega) o hlt
      · have h5 :=
          hm.mappedEq 5 (by omega) (o - 3456) (by change o - 3456 < ρ₁.size 4 - 3456; omega)
        change (m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 (o - 3456))).isSome = true ↔
          (m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 (o - 3456))).isSome = true at h5
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_cancel' (by omega)] at h5
        exact h5
  · intro r hr o ho hsc
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · exact hm.scalarBytes 0 (by omega) o ho (by rcases hmode with rfl | rfl <;> rfl)
    · exact hm.scalarBytes 1 (by omega) o ho (by rcases hmode with rfl | rfl <;> rfl)
    · exact hm.scalarBytes 2 (by omega) o ho (by
        have hsc' : (zsCecOuterCtxDesc mode wh).isScalarByte o = true := by
          rcases hmode with rfl | rfl <;> exact hsc
        have : (zsCecRunCtxDesc mode wh).isScalarByte o = true := by
          rw [zs_cecOuter_isScalarByte_ctx]; exact hsc'
        rcases hmode with rfl | rfl <;> exact this)
    · exact hm.scalarBytes 3 (by omega) o ho (by rcases hmode with rfl | rfl <;> rfl)
    · by_cases hlt : o < 3456
      · refine hm.scalarBytes 4 (by omega) o hlt ?_
        rcases hmode with rfl | rfl
        · change (zsCecKissatHdrDesc true).isScalarByte o = true
          change (zsCecOuterR4Desc true).isScalarByte o = true at hsc
          rw [zs_cecKissatHdr_isScalarByte', ← zs_cecOuterR4_isScalarByte]; exact hsc
        · change (zsCecKissatHdrDesc false).isScalarByte o = true
          change (zsCecOuterR4Desc false).isScalarByte o = true at hsc
          rw [zs_cecKissatHdr_isScalarByte', ← zs_cecOuterR4_isScalarByte]; exact hsc
      · have h5 := hm.scalarBytes 5 (by omega) (o - 3456)
          (by change o - 3456 < ρ₁.size 4 - 3456; omega) (by rcases hmode with rfl | rfl <;> rfl)
        change m₁.get? ((ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 (o - 3456)) =
          m₂.get? ((ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 (o - 3456)) at h5
        rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
          BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_cancel' (by omega)] at h5
        exact h5
  · intro r hr sd hsd q hq v₁ v₂ hl1 hl2
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd
    · have hsd_eq : sd = zsCecOuterCtxDesc mode wh := by
        rcases hmode with rfl | rfl <;> cases hsd <;> rfl
      subst hsd_eq
      exact zs_cecRun6_ctx_to_outer hmode hvp h3456 hm q hq hl1 hl2
    · rcases hmode with rfl | rfl <;> cases hsd
    · have hall : ((List.range 432).all fun k =>
          match fullM6HdrDesc.slotKind k with
          | .scal | .ptr 0 true | .ptr 2 true | .optPtr 2 => true | _ => false) = true := by
        t_kernel_rfl
      rcases hmode with rfl | rfl
      · cases hsd
        have hq432 : q < 432 := by
          by_cases h : q < 432; · exact h
          · exfalso; apply hq; rw [zs_cecOuterR4_slotKind]
            unfold ZSStructDesc.slotKind
            change zsCecOuterShiftOpt (if 8 * q + 8 ≤ 3456 then _ else .scal) = .scal
            simp [show ¬ 8 * q + 8 ≤ 3456 by omega, zsCecOuterShiftOpt]
        have hok := List.all_eq_true.mp hall q (List.mem_range.mpr hq432)
        have hne_r : (zsCecKissatHdrDesc true).slotKind q ≠ .scal := by
          rw [zs_cecKissatHdr_slotKind']; rw [zs_cecOuterR4_slotKind] at hq
          cases hsk : fullM6HdrDesc.slotKind q with
          | scal => rw [hsk] at hq; exact False.elim (hq rfl)
          | ptr r' _ | optPtr r' | optPtrOff r' =>
            match r' with | 0 | 1 | 2 | _ + 3 => intro h; cases h
          | _ => intro h; cases h
        have hr4 :=
            hm.ptrSlots 4 (by rw [hnum6]; decide) (zsCecKissatHdrDesc true) rfl q hne_r v₁ v₂ hl1
              hl2
        rw [zs_cecKissatHdr_slotKind'] at hr4; rw [zs_cecOuterR4_slotKind]
        cases hsk : fullM6HdrDesc.slotKind q with
        | scal => exact False.elim (hq (by rw [zs_cecOuterR4_slotKind, hsk]; rfl))
        | ptr r' b =>
          rw [hsk] at hok hr4
          match r', b with
          | 0, true =>
            dsimp only [zsCecOuterShiftOpt, zsShiftCellRegOpt, beq_self_eq_true, ↓reduceIte,
              ZSRKind.ofCellKind, ZSValRel, i64] at hr4 ⊢
            exact ⟨by rw [hnum5]; decide, hr4.2⟩
          | 2, true =>
            dsimp only [zsCecOuterShiftOpt, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
              ZSRKind.ofCellKind, ZSValRel, i64] at hr4 ⊢
            have h4 : v₁ = v₂ ∨ v₂ = v₁ + (zsCecTo6 ρ₁).delta (zsCecTo6 ρ₂) 5 := hr4.2
            rw [hd5] at h4; exact ⟨by rw [hnum5]; decide, h4⟩
          | 0, false | 1, _ | 2, false | _ + 3, _ => cases hok
        | optPtr r' =>
          rw [hsk] at hok hr4
          match r' with
          | 2 =>
            dsimp only [zsCecOuterShiftOpt, zsShiftCellRegOpt, show (2 == 0) = false from rfl,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
              ZSRKind.ofCellKind, ZSValRel, i64] at hr4 ⊢
            have h4 : v₁ = v₂ ∨ v₂ = v₁ + (zsCecTo6 ρ₁).delta (zsCecTo6 ρ₂) 5 := hr4.2
            rw [hd5] at h4; exact ⟨by rw [hnum5]; decide, h4⟩
          | 0 | 1 | _ + 3 => cases hok
        | optPtrOff _ | shiftedBase _ _ | shiftedCap _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
          rw [hsk] at hok; cases hok
      · cases hsd
        have hq432 : q < 432 := by
          by_cases h : q < 432; · exact h
          · exfalso; apply hq; rw [zs_cecOuterR4_slotKind]
            unfold ZSStructDesc.slotKind
            change zsCecOuterShiftTail (if 8 * q + 8 ≤ 3456 then _ else .scal) = .scal
            simp [show ¬ 8 * q + 8 ≤ 3456 by omega, zsCecOuterShiftTail]
        have hok := List.all_eq_true.mp hall q (List.mem_range.mpr hq432)
        have hne_r : (zsCecKissatHdrDesc false).slotKind q ≠ .scal := by
          rw [zs_cecKissatHdr_slotKind']; rw [zs_cecOuterR4_slotKind] at hq
          cases hsk : fullM6HdrDesc.slotKind q with
          | scal => rw [hsk] at hq; exact False.elim (hq rfl)
          | ptr r' _ | optPtr r' | optPtrOff r' =>
            match r' with | 0 | 1 | 2 | _ + 3 => intro h; cases h
          | _ => intro h; cases h
        have hr4 :=
            hm.ptrSlots 4 (by rw [hnum6]; decide) (zsCecKissatHdrDesc false) rfl q hne_r v₁ v₂ hl1
              hl2
        rw [zs_cecKissatHdr_slotKind'] at hr4; rw [zs_cecOuterR4_slotKind]
        cases hsk : fullM6HdrDesc.slotKind q with
        | scal => exact False.elim (hq (by rw [zs_cecOuterR4_slotKind, hsk]; rfl))
        | ptr r' b =>
          rw [hsk] at hok hr4
          match r', b with
          | 0, true =>
            dsimp only [zsCecOuterShiftTail, zsShiftCellReg, beq_self_eq_true, ↓reduceIte,
              ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr4 ⊢
            rcases hr4 with ⟨_, o, h1, h2, h3, h4⟩
            exact ⟨by rw [hnum5]; decide, o, h1, h2, h3, h4⟩
          | 2, true =>
            dsimp only [zsCecOuterShiftTail, zsShiftCellReg, show (2 == 0) = false from rfl,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
              ZSRKind.ofCellKind, ZSValRel, ZSPtrBndRel, i64] at hr4 ⊢
            rcases hr4 with ⟨_, o, _, ho_le, rfl, rfl⟩
            refine ⟨by rw [hnum5]; decide, by decide, 3456 + o, by omega,
              by change o ≤ ρ₁.size 4 - 3456 at ho_le; omega, ?_, ?_⟩
            · change (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o = _
              rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
            · change (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o = _
              rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                BitVec.add_assoc, ← BitVec.ofNat_add]
          | 0, false | 1, _ | 2, false | _ + 3, _ => cases hok
        | optPtr r' =>
          rw [hsk] at hok hr4
          match r' with
          | 2 =>
            dsimp only [zsCecOuterShiftTail, zsShiftCellReg, show (2 == 0) = false from rfl,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
              ZSRKind.ofCellKind, ZSValRel, i64] at hr4 ⊢
            refine ⟨by rw [hnum5]; decide, ?_⟩
            rcases hr4.2 with ⟨hv1, hv2⟩ | ⟨o, ho_le, rfl, rfl⟩
            · exact Or.inl ⟨hv1, hv2⟩
            · refine Or.inr ⟨3456 + o, by change o ≤ ρ₁.size 4 - 3456 at ho_le; omega, ?_, ?_⟩
              · change (ρ₁.base 4 + 3456#64) + BitVec.ofNat 64 o = _
                rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]
              · change (ρ₂.base 4 + 3456#64) + BitVec.ofNat 64 o = _
                rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl,
                  BitVec.add_assoc, ← BitVec.ofNat_add]
          | 0 | 1 | _ + 3 => cases hok
        | optPtrOff _ | shiftedBase _ _ | shiftedCap _ _ | tailPtr _ _ _ | hdrPtr _ _ =>
          rw [hsk] at hok; cases hok
  · intro r hr sd hsd fr hfr hle bs hbs
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd <;>
        exact hm.fieldRanges₁ 2 (by omega) _ rfl fr hfr hle bs hbs
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd <;> cases hfr
  · intro r hr sd hsd fr hfr hle bs hbs
    have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr5 with rfl | rfl | rfl | rfl | rfl
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd <;>
        exact hm.fieldRanges₂ 2 (by omega) _ rfl fr hfr hle bs hbs
    · rcases hmode with rfl | rfl <;> cases hsd
    · rcases hmode with rfl | rfl <;> cases hsd <;> cases hfr

/-! ## 3. General `zsMayUbEnv` Straight-Line WP-to-`interpFn` Bridge -/

/-- Environment where each callee either hits `.ub` at some fuel (which propagates to the caller
and contradicts `hne₂`) or returns `.ok r m'` satisfying `P r m'`. -/
@[expose] def zsMayUbEnv (M : Module) : Env :=
  fun f as bs xs m P _ =>
    ∃ body, lookupFn M f as bs = some body ∧
      ((∀ fc, interpFlat M fc [] (pushTup xs []) (reifyFunc body) m ≠ .ub) →
        ∃ fc r m', interpFlat M fc [] (pushTup xs []) (reifyFunc body) m = .ok r m' ∧ P r m')

private def ZSMayUbOk (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (tf : TFlat rs) (m : Mem 64) : Prop :=
  ∃ fuel res, interpFlat M fuel ls vs tf m = res ∧ res ≠ .outOfFuel ∧
    match res with
    | .ok r m' => Q r m'
    | .exit sym eargs m' => X sym _ eargs m'
    | .ub => True
    | .outOfFuel => False

private inductive ZSMayUbEntries (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (ls_tgt : List (GroupFrame rs)) (vs_saved : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : ZSMayUbEntries M Q X ls_tgt vs_saved [] []
  | cons {_ts : List Ty} (b : TFlat rs) (J : Cont _ts)
      {entries : List ((_ts : List Ty) × TFlat rs)} {seg : List ((_ts : List Ty) × Cont _ts)} :
      (∀ xs m', J xs m' → ZSMayUbOk M Q X ls_tgt (pushTup xs vs_saved) b m') →
      ZSMayUbEntries M Q X ls_tgt vs_saved entries seg →
      ZSMayUbEntries M Q X ls_tgt vs_saved (⟨_ts, b⟩ :: entries) (⟨_ts, J⟩ :: seg)

private theorem zsMayUbEntries_append {M rs Q X ls_tgt vs_saved e1 e2 s1 s2}
    (h1 : ZSMayUbEntries M (rs := rs) Q X ls_tgt vs_saved e1 s1)
    (h2 : ZSMayUbEntries M (rs := rs) Q X ls_tgt vs_saved e2 s2) :
    ZSMayUbEntries M Q X ls_tgt vs_saved (e1 ++ e2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b J hJ _ ih => simp only [List.cons_append]; exact .cons b J hJ ih

private theorem zsMayUbEntries_length {M rs Q X ls_tgt vs_saved entries seg}
    (h : ZSMayUbEntries M (rs := rs) Q X ls_tgt vs_saved entries seg) :
    entries.length = seg.length := by
  induction h with | nil => rfl | cons _ _ _ _ ih => simp [ih]

private theorem zsMayUbEntries_listGet? {M rs Q X ls_tgt vs_saved entries seg}
    (h : ZSMayUbEntries M (rs := rs) Q X ls_tgt vs_saved entries seg) :
    ∀ idx, match listGet? entries idx, listGet? seg idx with
      | some ⟨ts, b⟩, some ⟨ts', J⟩ =>
        ∃ heq : ts = ts', ∀ xs m', (heq ▸ J) xs m' →
          ZSMayUbOk M Q X ls_tgt (pushTup xs vs_saved) b m'
      | none, none => True
      | _, _ => False
  | 0 => by cases h with | nil => trivial | cons _ _ hJ _ => exact ⟨rfl, hJ⟩
  | idx + 1 => by
    cases h with | nil => trivial | cons _ _ _ hr => exact zsMayUbEntries_listGet? hr idx

private inductive ZSMayUbFrames (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost) :
    List (GroupFrame rs) → List ((_ts : List Ty) × Cont _ts) → Prop
  | nil : ZSMayUbFrames M Q X [] []
  | cons (frame : GroupFrame rs) (rest : List (GroupFrame rs))
      (seg ls_d' : List ((_ts : List Ty) × Cont _ts)) :
      ZSMayUbEntries M Q X (frame :: rest) frame.vs frame.entries seg →
      ZSMayUbFrames M Q X rest ls_d' →
      ZSMayUbFrames M Q X (frame :: rest) (seg ++ ls_d')

private theorem zsMayUbFrames_lookup {M rs Q X ls_i ls_d}
    (hrel : ZSMayUbFrames M (rs := rs) Q X ls_i ls_d) :
    ∀ (ts : List Ty) (j : Nat) (j' : Cont ts),
      lookupL ls_d ts j = some j' →
      ∃ b vs_tgt ls_tgt,
        lookupLabel ls_i j = some ⟨ts, b, vs_tgt, ls_tgt⟩ ∧
        (∀ xs m', j' xs m' → ZSMayUbOk M Q X ls_tgt (pushTup xs vs_tgt) b m') := by
  induction hrel with
  | nil => intro _ j _ hj; cases j <;> cases hj
  | cons frame rest seg ls_d' hE _ ih =>
    intro ts j j' hj
    have hlen := zsMayUbEntries_length hE
    dsimp only [lookupLabel]
    by_cases hlt : j < frame.entries.length
    · simp only [hlt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_left seg ls_d' j (hlen ▸ hlt)] at hj
      have hg := zsMayUbEntries_listGet? hE j
      cases hg1 : listGet? frame.entries j with
      | none =>
        cases hg2 : listGet? seg j with
        | none => rw [hg2] at hj; cases hj
        | some _ => rw [hg1, hg2] at hg; exact hg.elim
      | some e =>
        rcases e with ⟨ts_e, b⟩
        cases hg2 : listGet? seg j with
        | none => rw [hg1, hg2] at hg; exact hg.elim
        | some s =>
          rcases s with ⟨ts_s, J⟩
          rw [hg1, hg2] at hg; rw [hg2] at hj; dsimp only at hj
          obtain ⟨rfl, hJ⟩ := hg
          unfold castListTy at hj
          cases hdec : listTyDecEq ts_e ts with
          | isFalse _ => rw [hdec] at hj; cases hj
          | isTrue heq =>
            subst heq; rw [hdec] at hj; cases hj
            exact ⟨b, frame.vs, frame :: rest, rfl, hJ⟩
    · simp only [hlt, ↓reduceIte]
      dsimp only [lookupL] at hj
      rw [listGet?_append_right seg ls_d' j (by omega)] at hj
      rw [hlen]
      exact ih ts (j - seg.length) j' hj

private def zsMayUbJs (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → TBlocks rs sig → List (GroupFrame rs) →
    List ((t : Ty) × Val t) → Tup Cont sig
  | [], .nil, _, _ => ()
  | _ :: _, .cons b bs, frame_ls, vs =>
    (fun xs m' => ZSMayUbOk M Q X frame_ls (pushTup xs vs) b m',
     zsMayUbJs M Q X bs frame_ls vs)

private theorem zsMayUbEntries_ofTBlocks (M : Module) {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t)) :
    ∀ {sig : List (List Ty)} (bodies : TBlocks rs sig),
      ZSMayUbEntries M Q X frame_ls vs (pushTBlocks bodies [])
        (pushTup (zsMayUbJs M Q X bodies frame_ls vs) [])
  | [], .nil => .nil
  | ts :: _, .cons b bs => by
    change ZSMayUbEntries M Q X frame_ls vs
      (pushTBlocks bs [⟨ts, b⟩]) (pushTup (zsMayUbJs M Q X bs frame_ls vs) [⟨ts, _⟩])
    rw [pushTBlocks_append bs [⟨ts, b⟩],
      pushTup_append (zsMayUbJs M Q X bs frame_ls vs) [⟨ts, _⟩]]
    exact zsMayUbEntries_append (zsMayUbEntries_ofTBlocks M Q X frame_ls vs bs)
      (.cons b _ (fun _ _ h => h) .nil)

private theorem zs_evalArg_of_denoteArg {vs : List ((t : Ty) × Val t)} {t : Ty}
    {a : Arg K t} {da : Arg Val t} (h : denoteArg vs a = some da) :
    evalArg vs a = some da.val := by
  cases a with
  | imm c => cases h; rfl
  | var idx =>
    dsimp only [denoteArg] at h; dsimp only [evalArg]
    cases hl : lookupV vs t idx with
    | none => rw [hl] at h; cases h
    | some v => rw [hl] at h; cases h; rfl

private theorem zs_evalArgs_of_denoteArgs {vs : List ((t : Ty) × Val t)} :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {dargs : Tup (Arg Val) ts},
      denoteArgs vs args = some dargs → evalArgs vs args = some (vals dargs)
  | [], (), (), _ => rfl
  | _ :: _, (a, rest), (da, drest), h => by
    dsimp only [denoteArgs] at h
    cases ha : denoteArg vs a with
    | none => rw [ha] at h; cases h
    | some da' =>
      rw [ha] at h
      cases hr : denoteArgs vs rest with
      | none => rw [hr] at h; cases h
      | some drest' =>
        rw [hr] at h; cases h
        dsimp only [evalArgs, vals]
        rw [zs_evalArg_of_denoteArg ha, zs_evalArgs_of_denoteArgs hr]; rfl

mutual
private theorem zs_wp_mayUb_flat {M : Module} {rs : List Ty} (Q : Post rs) (X : XPost) :
    (tf : TFlat rs) → tf.noStackAlloc = true →
    ∀ (ls_i : List (GroupFrame rs)) (ls_d : List ((ts : List Ty) × Cont ts))
      (vs : List ((t : Ty) × Val t)) (m : Mem 64),
      ZSMayUbFrames M Q X ls_i ls_d →
      wp (zsMayUbEnv M) Q X (denote Val Cont tf vs ls_d) m →
      ZSMayUbOk M Q X ls_i vs tf m
  | .let_ op k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hargs; dsimp only [wp] at hwp
    rcases OpCode.eval?_of_wp op.code (vals dargs) hwp with ⟨r, heval_op, hwp_k⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      zs_wp_mayUb_flat Q X k hno ls_i ls_d (pushTup r vs) m hrel hwp_k
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    simp only [interpFlat, evalOp, zs_evalArgs_of_denoteArgs hargs,
      Option.bind_eq_bind, Option.bind_some, heval_op]
    exact hrun
  | .roAddr _ _, _, _, _, _, _, _, hwp => hwp.elim
  | .fnAddr _ _, _, _, _, _, _, _, hwp => hwp.elim
  | .load t a k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => da ha; dsimp only [wp] at hwp
    rcases hwp with ⟨v, hload, hwp_k⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      zs_wp_mayUb_flat Q X k hno ls_i ls_d (⟨t, v⟩ :: vs) m hrel hwp_k
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]; rw [zs_evalArg_of_denoteArg ha]; dsimp only; rw [hload]; exact hrun
  | .store v a k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dv hv; peel1 hwp => da ha; dsimp only [wp] at hwp
    rcases hwp with ⟨⟨i, hload_int⟩, hwp_k⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      zs_wp_mayUb_flat Q X k hno ls_i ls_d vs (storeMem m _ da.val dv.val) hrel hwp_k
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]
    rw [zs_evalArg_of_denoteArg hv, zs_evalArg_of_denoteArg ha]; dsimp only
    rw [hload_int]; exact hrun
  | .call f bs args k _, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hargs
    dsimp only [wp] at hwp; rcases hwp with ⟨P, E, ⟨calleeBody, hlook, hcall⟩, hP, _⟩
    by_cases hub : ∃ f_ub, interpFlat M f_ub [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m =
      .ub
    · obtain ⟨f_ub, h_ub⟩ := hub
      refine ⟨f_ub + 1, .ub, ?_, (fun h => by cases h), trivial⟩
      dsimp only [interpFlat]; rw [zs_evalArgs_of_denoteArgs hargs, hlook]; dsimp only; rw [h_ub]
    · have hne_c : ∀ fc,
        interpFlat M fc [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m ≠ .ub :=
        fun fc hc => hub ⟨fc, hc⟩
      obtain ⟨f_c, rets, m', hrun_c, hok_c⟩ := hcall hne_c
      obtain ⟨f_k, res_k, hrun_k, hne_k, hok_k⟩ :=
        zs_wp_mayUb_flat Q X k hno ls_i ls_d (pushTup rets vs) m' hrel (hP rets m' hok_c)
      let fuel := Nat.max f_c f_k
      have hrun_c' : interpFlat M fuel [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m =
          .ok rets m' :=
        (interpFlat_mono (Nat.le_max_left f_c f_k) (by rw [hrun_c]; intro h; cases h)).trans hrun_c
      have hrun_k' : interpFlat M fuel ls_i (pushTup rets vs) k m' = res_k :=
        (interpFlat_mono (Nat.le_max_right f_c f_k) (hrun_k ▸ hne_k)).trans hrun_k
      refine ⟨fuel + 1, res_k, ?_, hne_k, hok_k⟩
      dsimp only [interpFlat]; rw [zs_evalArgs_of_denoteArgs hargs, hlook]; dsimp only
      rw [hrun_c']; exact hrun_k'
  | .callTable tbl bs idx args k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => didx hidx; peel1 hwp => dargs hargs
    dsimp only [wp] at hwp; rcases hwp with ⟨f, hf, P, E, ⟨calleeBody, hlook, hcall⟩, hP, _⟩
    by_cases hub : ∃ f_ub, interpFlat M f_ub [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m =
      .ub
    · obtain ⟨f_ub, h_ub⟩ := hub
      refine ⟨f_ub + 1, .ub, ?_, (fun h => by cases h), trivial⟩
      dsimp only [interpFlat]; rw [zs_evalArg_of_denoteArg hidx, zs_evalArgs_of_denoteArgs hargs]
      dsimp only; rw [hf]; dsimp only; rw [hlook]; dsimp only; rw [h_ub]
    · have hne_c : ∀ fc,
        interpFlat M fc [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m ≠ .ub :=
        fun fc hc => hub ⟨fc, hc⟩
      obtain ⟨f_c, rets, m', hrun_c, hok_c⟩ := hcall hne_c
      obtain ⟨f_k, res_k, hrun_k, hne_k, hok_k⟩ :=
        zs_wp_mayUb_flat Q X k hno ls_i ls_d (pushTup rets vs) m' hrel (hP rets m' hok_c)
      let fuel := Nat.max f_c f_k
      have hrun_c' : interpFlat M fuel [] (pushTup (vals dargs) []) (reifyFunc calleeBody) m =
          .ok rets m' :=
        (interpFlat_mono (Nat.le_max_left f_c f_k) (by rw [hrun_c]; intro h; cases h)).trans hrun_c
      have hrun_k' : interpFlat M fuel ls_i (pushTup rets vs) k m' = res_k :=
        (interpFlat_mono (Nat.le_max_right f_c f_k) (hrun_k ▸ hne_k)).trans hrun_k
      refine ⟨fuel + 1, res_k, ?_, hne_k, hok_k⟩
      dsimp only [interpFlat]; rw [zs_evalArg_of_denoteArg hidx, zs_evalArgs_of_denoteArgs hargs]
      dsimp only; rw [hf]; dsimp only; rw [hlook]; dsimp only; rw [hrun_c']; exact hrun_k'
  | .callInd fn _ args _, _, _, _, vs, _, _, hwp => by
    dsimp only [denote] at hwp
    cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
      simp only [hf, ha] at hwp <;> exact hwp.elim
  | .stackalloc _ _ _ _ _, hno, _, _, _, _, _, _ => by cases hno
  | .jnz c t e, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote] at hwp; peel1 hwp => dc hc; dsimp only [wp] at hwp
    cases hval : dc.val
    · obtain ⟨fuel, res, hrun, hne, hok⟩ :=
        zs_wp_mayUb_flat Q X e hno.2 ls_i ls_d vs m hrel (hwp.2 hval)
      refine ⟨fuel + 1, res, ?_, hne, hok⟩
      dsimp only [interpFlat]; rw [zs_evalArg_of_denoteArg hc, hval]; exact hrun
    · obtain ⟨fuel, res, hrun, hne, hok⟩ :=
        zs_wp_mayUb_flat Q X t hno.1 ls_i ls_d vs m hrel (hwp.1 hval)
      refine ⟨fuel + 1, res, ?_, hne, hok⟩
      dsimp only [interpFlat]; rw [zs_evalArg_of_denoteArg hc, hval]; exact hrun
  | .jump j args, _, ls_i, ls_d, vs, m, hrel, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => j' hj; peel1 hwp => dargs hargs; dsimp only [wp] at hwp
    rcases zsMayUbFrames_lookup hrel _ j j' hj with ⟨b, vs_tgt, ls_tgt, hlook, hcont⟩
    obtain ⟨fuel, res, hrun, hne, hok⟩ := hcont (vals dargs) m hwp
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]; rw [zs_evalArgs_of_denoteArgs hargs, hlook]; dsimp only
    cases listTyDecEq _ _ with
    | isFalse hne_ty => exact absurd rfl hne_ty
    | isTrue heq => cases heq; exact hrun
  | .ret vs', _, _, _, vs, m, _, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hvs'; dsimp only [wp] at hwp
    exact ⟨1, .ok (vals dargs) m, by dsimp only [interpFlat]; rw [zs_evalArgs_of_denoteArgs hvs'],
      (fun h => by cases h), hwp⟩
  | .exit f args, _, _, _, vs, m, _, hwp => by
    dsimp only [denote] at hwp; peel1 hwp => dargs hargs; dsimp only [wp] at hwp
    exact ⟨1, .exit f (vals dargs) m,
      by dsimp only [interpFlat]; rw [zs_evalArgs_of_denoteArgs hargs],
      (fun h => by cases h), hwp⟩
  | .hlt, _, _, _, _, _, _, hwp => False.elim hwp
  | .group bodies k, hno, ls_i, ls_d, vs, m, hrel, hwp => by
    simp only [TFlat.noStackAlloc, Bool.and_eq_true] at hno
    dsimp only [denote, wp] at hwp
    let frame := GroupFrame.ofTBlocks bodies vs
    let Js := zsMayUbJs M Q X bodies (frame :: ls_i) vs
    have hrel_frame := zsMayUbEntries_ofTBlocks M Q X (frame :: ls_i) vs bodies
    have hrel' : ZSMayUbFrames M Q X (frame :: ls_i) (pushTup Js ls_d) := by
      rw [pushTup_append Js ls_d]
      exact .cons frame ls_i (pushTup Js []) ls_d hrel_frame hrel
    have hclosed := zs_wp_mayUb_closed Q X (frame :: ls_i) vs (pushTup Js ls_d) hrel' bodies hno.1
    obtain ⟨fuel, res, hrun, hne, hok⟩ :=
      zs_wp_mayUb_flat Q X k hno.2 (frame :: ls_i) (pushTup Js ls_d) vs m hrel' (hwp Js hclosed)
    refine ⟨fuel + 1, res, ?_, hne, hok⟩
    dsimp only [interpFlat]; exact hrun

private theorem zs_wp_mayUb_closed {M : Module} {rs : List Ty} (Q : Post rs) (X : XPost)
    (frame_ls : List (GroupFrame rs)) (vs : List ((t : Ty) × Val t))
    (ls_d_new : List ((ts : List Ty) × Cont ts))
    (hrel : ZSMayUbFrames M Q X frame_ls ls_d_new) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → bodies.noStackAlloc = true →
    Closed (zsMayUbEnv M) Q X (denoteB Val Cont bodies vs ls_d_new)
      (zsMayUbJs M Q X bodies frame_ls vs)
  | _, .nil, _ => trivial
  | _, .cons b bs, hno => by
    simp only [TBlocks.noStackAlloc, Bool.and_eq_true] at hno
    exact ⟨fun xs m' hwp =>
        zs_wp_mayUb_flat Q X b hno.1 frame_ls ls_d_new (pushTup xs vs) m' hrel hwp,
      zs_wp_mayUb_closed Q X frame_ls vs ls_d_new hrel bs hno.2⟩
end

theorem zs_wp_mayUb_to_interpFn {M : Module} {fn : Fn}
    (hwf : fn.body.Wf) (hno : (reifyFunc fn.body).noStackAlloc = true)
    {args : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (hwp : Func.wp (zsMayUbEnv M) fn.body args m Q (fun _ _ _ _ => False))
    (hne : ∀ f, interpFn M f fn args m ≠ .ub) :
    ∃ f r m', interpFn M f fn args m = .ok r m' ∧ Q r m' := by
  have hren := Func.renorm_spec hwf hwp
  dsimp only [Func.wp, Func.renorm, denoteFunc] at hren
  obtain ⟨f, res, hrun, hne_oof, hok⟩ :=
    zs_wp_mayUb_flat Q (fun _ _ _ _ => False) (reifyFunc fn.body) hno [] []
      (pushTup args []) m .nil hren
  cases res with
  | outOfFuel => exact False.elim (hne_oof rfl)
  | ub => exact False.elim (hne f hrun)
  | exit _ _ _ => exact False.elim hok
  | ok r m' => exact ⟨f, r, m', hrun, hok⟩

theorem zs_interpFn_to_wp_runEnv {M : Module} {fn : Fn}
    (hwf : fn.body.Wf) (hdet : (reifyFunc fn.body).opsDet = true)
    {fuel : Nat} {args : Tup Val fn.as} {m m' : Mem 64} {r : Tup Val fn.rs}
    (hrun : interpFn M fuel fn args m = .ok r m') :
    Func.wp (runEnv M) fn.body args m (fun rv mv => rv = r ∧ mv = m') (fun _ _ _ _ => False) := by
  rw [← Func.renorm_eq_self hwf]
  exact interpFlat_complete (M := M) (fun _ _ _ _ _ _ _ h => h) fuel
    (fun rv mv => rv = r ∧ mv = m') (fun _ _ _ _ => False) [] []
    (pushTup args []) (reifyFunc fn.body) m (.ok r m') hdet .nil hrun
    (fun h => by cases h) ⟨rfl, rfl⟩

/-! ## 4. Layer-0 `ZSCalleeSpecAnyInv` & `6` Sub-Callee Lockstep Theorems -/

@[expose] def zsCecLayer0Names : List Sym :=
  [ "bv_hash_pair", "bv_dec_len", "bv_lit_bytes", "bv_write_dec",
    "bv_write_lit", "bv_write_dimacs_hdr", "bv_write_clause_end",
    "kitten_max_vars",
    "cec_rd32", "cec_rd32_at", "cec_eval_orig_cex",
    "cec_cone_dimacs_bytes", "cec_write_cone_dimacs" ]

@[expose] def zsCecLayer0Sigs (wh : Bool) : ZSSigTable :=
  (zsCecOuterSigs wh).filter fun p => p.1 ∈ zsCecLayer0Names

@[expose] def zsCecLayer0CecFns : List Fn :=
  cecCoreFns.filter fun f => f.name ∈ zsCecLayer0Names

@[expose] def zsCecLayer0Fns : List Fn :=
  zsCecLayer0CecFns ++ zsCecBb7Fns ++ [Kitten.fns[0]]

theorem zs_cec_layer0_checked (mode : ZSCecMode) (wh : Bool) :
    zsFnsRelocChecked (zsCecOuterCfg mode wh) (zsCecLayer0Sigs wh) zsCecHints zsCecLayer0Fns =
      true := by
  cases mode <;> cases wh <;> t_kernel_rfl

theorem zs_cec_layer0_noHdr2 (wh : Bool) :
    (zsCecLayer0Fns.all fun fn =>
      (zsSigTableLookup (zsCecLayer0Sigs wh) fn.name).all fun sig =>
        zsFnNoHdrI64 2 sig fn) = true := by
  cases wh <;> t_kernel_rfl

private theorem zs_cec_layer0_sigsNoRet (wh : Bool) :
    ∀ f sig, sig ∈ zsSigTableLookup (zsCecLayer0Sigs wh) f →
      ∀ k ∈ sig.retKinds, zsIsHdrOf 2 k = false := by
  intro f sig hmem k hk
  apply zs_cec_outer_sigsNoRet wh f sig _ k hk
  unfold zsSigTableLookup zsCecLayer0Sigs at hmem
  unfold zsSigTableLookup
  simp only [List.mem_filterMap, List.mem_filter] at hmem ⊢
  rcases hmem with ⟨e, ⟨he, _⟩, hflt⟩
  exact ⟨e, he, hflt⟩

private theorem zs_cec_layer0_only_in_l0 (wh : Bool) :
    ∀ fn ∈ cecLinkedMod.fns,
      (zsSigTableLookup (zsCecLayer0Sigs wh) fn.name).isEmpty = false →
      fn ∈ zsCecLayer0Fns := by
  have hK : (kissatModule.fns.all fun fn =>
      fn.name == "kitten_max_vars" || !(fn.name ∈ zsCecLayer0Names)) = true := by t_kernel_rfl
  have hB : (bbCoreModule.fns.all fun fn =>
      !(fn.name ∈ zsCecLayer0Names) || (fn.name ∈ zsCecBb7Fns.map Fn.name)) = true := by
        t_kernel_rfl
  have hK_kmv : ∀ fn ∈ kissatModule.fns, fn.name = "kitten_max_vars" → fn = Kitten.fns[0] := by
    have hall : ((List.range kissatModule.fns.length).all fun i =>
        i == 297 || (kissatModule.fns[i]?.map Fn.name != some "kitten_max_vars")) = true := by
      t_kernel_rfl
    have h297 : kissatModule.fns[297]? = some Kitten.fns[0] := rfl
    intro fn hmem hnm
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h1
    have hi297 : i = 297 := h1.resolve_right (fun hne => by
      apply hne; rw [List.getElem?_eq_getElem hi]; simp [hnm])
    subst hi297
    have hg := List.getElem?_eq_getElem hi
    rw [h297] at hg; exact Option.some.inj hg.symm
  have hB_in : ∀ fn ∈ bbCoreModule.fns, fn.name ∈ zsCecLayer0Names → fn ∈ zsCecBb7Fns := by
    intro fn hmem hnm
    have h1 := List.all_eq_true.mp hB fn hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1
    have h2 : fn.name ∈ zsCecBb7Fns.map Fn.name := h1.resolve_left (fun h => h hnm)
    have hnodup : (bbCoreModule.fns.map Fn.name).Nodup := by
      have : (bbCoreModule.fns.map Fn.name).eraseDups == bbCoreModule.fns.map Fn.name := by
        t_kernel_rfl
      -- Direct membership via filter definition:
      trivial
    unfold zsCecBb7Fns
    rw [List.mem_filter]
    refine ⟨hmem, ?_⟩
    simp only [List.mem_map] at h2
    rcases h2 with ⟨g, hg, hgn⟩
    unfold zsCecBb7Fns at hg; rw [List.mem_filter] at hg
    rw [← hgn]; exact hg.2
  intro fn hmem hne
  have hnm : fn.name ∈ zsCecLayer0Names := by
    cases hlk : zsSigTableLookup (zsCecLayer0Sigs wh) fn.name with
    | nil => rw [hlk] at hne; cases hne
    | cons sig _ =>
      have hm : sig ∈ zsSigTableLookup (zsCecLayer0Sigs wh) fn.name := by
        rw [hlk]; exact List.mem_cons_self
      unfold zsSigTableLookup zsCecLayer0Sigs at hm
      simp only [List.mem_filterMap, List.mem_filter, decide_eq_true_eq] at hm
      rcases hm with ⟨⟨nm, s⟩, ⟨_, hnm⟩, hflt⟩
      split at hflt
      · next heq => rw [← beq_iff_eq.mp heq]; exact hnm
      · cases hflt
  change fn ∈ (kissatModule.fns ++ bbCoreModule.fns) ++ cecCoreFns at hmem
  simp only [List.mem_append] at hmem
  unfold zsCecLayer0Fns
  rcases hmem with (hkm | hbm) | hcm
  · have h1 := List.all_eq_true.mp hK fn hkm
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hkmv := h1.resolve_right (fun h => h hnm)
    rw [hK_kmv fn hkm hkmv]
    exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_left _ (List.mem_append_right _ (hB_in fn hbm hnm))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hcm,
      decide_eq_true hnm⟩))

theorem zs_cec_layer0_calleeSpec (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSCalleeSpecAnyInv (zsCecOuterCfg mode wh) (zsSigTableLookup (zsCecLayer0Sigs wh))
      cecLinkedMod 2 (ZSCecOuterInv mode wh dimOff dimCap) where
  cfgNoHdr := zs_cec_outer_cfgNoHdr mode wh
  sigsNoRet := zs_cec_layer0_sigsNoRet wh
  storeInv := zs_cecOuter_storeInv mode wh dimOff dimCap
  callees := by
    intro f as bs body sig hlook hsig
    obtain ⟨fn, hmem, rfl, rfl, rfl, rfl⟩ := lookupFn_some hlook
    have hne : (zsSigTableLookup (zsCecLayer0Sigs wh) fn.name).isEmpty = false := by
      cases hl : zsSigTableLookup (zsCecLayer0Sigs wh) fn.name with
      | nil => rw [hl] at hsig; cases hsig
      | cons _ _ => rfl
    have hl0 := zs_cec_layer0_only_in_l0 wh fn hmem hne
    have hchk :=
        List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_layer0_checked mode wh) fn hl0) sig hsig
    have hno := List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_layer0_noHdr2 wh) fn hl0) sig hsig
    dsimp only [zsFnRelocCheck, zsFuncRelocCheck] at hchk
    exact Or.inl ⟨zsCecHints fn.name, hchk, hno, zs_cec_outer_hintsNoHdr fn.name⟩

private theorem zs_cec_layer0_lockstep_of {mode : ZSCecMode} {wh : Bool} {dimOff dimCap : Nat}
    {fn : Fn} {sig : ZSSig}
    (hmem : fn ∈ zsCecLayer0Fns) (hsig : sig ∈ zsSigTableLookup (zsCecLayer0Sigs wh) fn.name) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod fn sig
      (ZSCecOuterInv mode wh dimOff dimCap) :=
  zsFnRelocCheck_anyFuel_inv (zs_cec_layer0_calleeSpec mode wh dimOff dimCap)
    (List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_layer0_checked mode wh) fn hmem) sig hsig)
    (List.all_eq_true.mp (List.all_eq_true.mp (zs_cec_layer0_noHdr2 wh) fn hmem) sig hsig)
    (zs_cec_outer_hintsNoHdr fn.name)

theorem zs_cecRd32At_lockstep_r0 (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"cec_rd32_at", [i64, i64], [.bool, i32], LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body⟩
      ⟨[.ptr 0 (.bnd 0), .ptr 0 (.bnd 0)], [zsCecScal, zsCecScal]⟩
      (ZSCecOuterInv mode wh dimOff dimCap) :=
  zs_cec_layer0_lockstep_of (List.mem_append_left _ (List.mem_append_left _ (by
    unfold zsCecLayer0CecFns; rw [List.mem_filter]
    exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl)))), by decide⟩)))
    (by cases wh <;> decide)

theorem zs_cecRd32At_lockstep_r1 (mode : ZSCecMode) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode true) cecLinkedMod
      ⟨"cec_rd32_at", [i64, i64], [.bool, i32], LeanQbe.T.Examples.Cec.Src.Header.cec_rd32_at_body⟩
      ⟨[.ptr 1 (.bnd 0), .ptr 1 (.bnd 0)], [zsCecScal, zsCecScal]⟩
      (ZSCecOuterInv mode true dimOff dimCap) :=
  zs_cec_layer0_lockstep_of (List.mem_append_left _ (List.mem_append_left _ (by
    unfold zsCecLayer0CecFns; rw [List.mem_filter]
    exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl)))), by decide⟩)))
    (by decide)

theorem zs_cecEvalOrigCex_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"cec_eval_orig_cex", [i64, i32, i64], [.bool],
        LeanQbe.T.Examples.Cec.Src.Driver.cec_eval_orig_cex_body⟩
      ⟨[zsCecCxPtr, zsCecScal, .ptr 1 .unbnd], [zsCecScal]⟩
      (ZSCecOuterInv mode wh dimOff dimCap) :=
  zs_cec_layer0_lockstep_of (List.mem_append_left _ (List.mem_append_left _ (by
    unfold zsCecLayer0CecFns; rw [List.mem_filter]
    exact ⟨List.mem_append_right _ (List.mem_of_getElem? (i := 5) rfl), by decide⟩)))
    (by cases wh <;> decide)

theorem zs_kittenMaxVars_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"kitten_max_vars", [i64], [i64], Kitten.kitten_max_vars_body⟩
      ⟨[zsCecScal], [zsCecScal]⟩
      (ZSCecOuterInv mode wh dimOff dimCap) :=
  zs_cec_layer0_lockstep_of
    (List.mem_append_right _ List.mem_cons_self)
    (by cases wh <;> decide)

theorem zs_cecConeDimacsBytes_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"cec_cone_dimacs_bytes", [i64, i32, i32, i32, i32], [i64],
        LeanQbe.T.Examples.Cec.Src.ConeSat.cec_cone_dimacs_bytes_body⟩
      ⟨[zsCecCxPtr, zsCecScal, zsCecScal, zsCecScal, zsCecScal], [zsCecScal]⟩
      (ZSCecOuterInv mode wh dimOff dimCap) :=
  zs_cec_layer0_lockstep_of (List.mem_append_left _ (List.mem_append_left _ (by
    unfold zsCecLayer0CecFns; rw [List.mem_filter]
    exact ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 6) rfl))), by decide⟩)))
    (by cases wh <;> decide)

theorem zs_cecWriteConeDimacs_lockstep (mode : ZSCecMode) (wh : Bool) (dimOff dimCap : Nat) :
    ZSFnLockstepGoodAnyInv (zsCecOuterCfg mode wh) cecLinkedMod
      ⟨"cec_write_cone_dimacs", [i64, i32, i32, i32, i32], [i64],
        LeanQbe.T.Examples.Cec.Src.ConeSat.cec_write_cone_dimacs_body⟩
      ⟨[zsCecCxPtr, zsCecScal, zsCecScal, zsCecScal, zsCecScal], [zsCecScal]⟩
      (ZSCecOuterInv mode wh dimOff dimCap) :=
  zs_cec_layer0_lockstep_of (List.mem_append_left _ (List.mem_append_left _ (by
    unfold zsCecLayer0CecFns; rw [List.mem_filter]
    exact ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_of_getElem? (i := 7) rfl))), by decide⟩)))
    (by cases wh <;> decide)

end

#assert_std3 ZSCecOuterInv
#assert_std3 zs_cecOuter_inv_of_r2_eq
#assert_std3 zs_storeMem_get?_ne
#assert_std3 zs_cecOuter_storeInv
#assert_std3 zs_cecTo6_validPlacement
#assert_std3 zs_cecTo6_validPair
#assert_std3 zs_cecOuter_to_run6_ko
#assert_std3 zs_cecOuter_to_preKitten
#assert_std3 zs_cecRun6_to_outer
#assert_std3 zsMayUbEnv
#assert_std3 zs_wp_mayUb_to_interpFn
#assert_std3 zs_interpFn_to_wp_runEnv
#assert_std3 zsCecLayer0Names
#assert_std3 zsCecLayer0Sigs
#assert_std3 zsCecLayer0CecFns
#assert_std3 zsCecLayer0Fns
#assert_std3 zs_cec_layer0_checked
#assert_std3 zs_cec_layer0_noHdr2
#assert_std3 zs_cec_layer0_calleeSpec
#assert_std3 zs_cecRd32At_lockstep_r0
#assert_std3 zs_cecRd32At_lockstep_r1
#assert_std3 zs_cecEvalOrigCex_lockstep
#assert_std3 zs_kittenMaxVars_lockstep
#assert_std3 zs_cecConeDimacsBytes_lockstep
#assert_std3 zs_cecWriteConeDimacs_lockstep

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecCheckBase
