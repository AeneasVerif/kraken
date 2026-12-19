/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.Det.BoundaryKit
import LeanQbe.T.Det.BoundaryTactics
import LeanQbe.T.Det.Frame
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Kissat `init_state_impl` / `init_workspace` Lock-Step & Same-Placement Equivalence
(`SingleFile/UnivNativeBinSlabIndepKissatInitExec`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. Pre-`init_arenas` `load`/`store`/`parse_header`/`init_arenas` step soundness upgrading
   `ZSKissatPreInitRel` directly to `ZSMemRel kissatZSCfg` (`.ptr 2 true` bounded!) via
   `zs_postArenas_preserves_41ptrs` + `zs_initStateHdrOk_ptrs_bounded`.
2. `kissat_init_state_impl_zs_reloc` & `kissat_init_workspace_zs_reloc` for BOTH cross-placement
   (`ρ_canon → ρ₂`, yielding `ZSMemRel kissatZSCfg`) AND same-placement (`ρ → ρ`, yielding literal
   equality `m₁' = m₂'` on success and `0#64 = 0#64` on failure) from raw `zsKissatWorkScalEq`
   workspaces (incl. `zeroByteArray`, Bitblast's `[0..128)` `BVHdr` overlay, and CEC's `sat_buf`).
3. `kissat_solve_bytes_samePlace_eq`: at any zero-slack 8B-aligned placement `ρ`, any two
   `zsKissatWorkScalEq` workspaces yield identical `kissat_solve_bytes` return code!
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
    throwError "UnivNativeBinSlabIndepKissatInitExec leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Det
open LeanQbe.T.Native
open LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepMem
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCmp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepOp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInit

public section

/-! ## 1. Pre-Init Scalar `load`/`store` & `ZSMemRel` Upgrade Helpers -/

theorem zs_preInit_load_scalar {ρ₁ ρ₂ : Placement} {curSet : Bool} {m₁ m₂ : Mem 64}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hm : ZSKissatPreInitRel ρ₁ ρ₂ curSet m₁ m₂)
    {t : Ty} {k : ZSRKind} {a₁ a₂ : BitVec 64} {v₁ : Val t}
    (hhl : zsIsHdrScalarLoad t k = true)
    (ha : ZSValRel kissatZSCfg ρ₁ ρ₂ k i64 a₁ a₂)
    (hl₁ : loadVal m₁ t a₁ = some v₁) :
    loadVal m₂ t a₂ = some v₁ := by
  cases k with
  | hdr r lo hi step =>
    cases r with
    | zero => cases hhl
    | succ r' =>
      cases r' with
      | succ _ => cases hhl
      | zero =>
        dsimp only [zsIsHdrScalarLoad] at hhl
        rcases ha with ⟨_, off, hlo, hhi, _, _, rfl, rfl⟩
        obtain ⟨_, _, hhi_sz, hspan⟩ := zsCheckScalarSpan_sound hhl
        have hsd_sz : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
        have hspan_lt : off + t.bytes ≤ 3456 := by
          have : fullM6HdrDesc.size = 3456 := rfl; omega
        unfold loadVal at hl₁ ⊢
        cases hli : m₁.loadInt (ρ₁.base 1 + BitVec.ofNat 64 off) t.bytes with
        | none => rw [hli] at hl₁; cases hl₁
        | some iv =>
          rw [hli] at hl₁
          have hli2 : m₂.loadInt (ρ₂.base 1 + BitVec.ofNat 64 off) t.bytes = some iv := by
            rw [mem_loadInt_def] at hli ⊢
            cases hbs : m₁.loadBytes (ρ₁.base 1 + BitVec.ofNat 64 off) t.bytes with
            | none => rw [hbs] at hli; cases hli
            | some bs =>
              rw [hbs] at hli
              have hbs2 : m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 off) t.bytes = some bs := by
                obtain ⟨hlen, hget⟩ := zs_loadBytes_eq_some_iff.mp hbs
                rw [zs_loadBytes_eq_some_iff]
                refine ⟨hlen, fun i hi => ?_⟩
                have hsc : kissatZSCfg.isScalarByte 1 (off + i) = true :=
                  (hspan (off + i) (by omega) (by omega)).2
                have hgi := hget i hi
                rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hgi ⊢
                rw [← hm.scalarBytes 1 (by decide) (off + i) (by omega) hsc, hgi]
              rw [hbs2]; exact hli
          rw [hli2]; exact hl₁
  | _ => cases hhl

private theorem zs_preInit_store_scalar {ρ₁ ρ₂ : Placement} {curSet : Bool} {m₁ m₂ : Mem 64}
    (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hm : ZSKissatPreInitRel ρ₁ ρ₂ curSet m₁ m₂)
    {t : Ty} {k : ZSRKind} {a₁ a₂ : BitVec 64} {v : Val t}
    (hhl : zsIsHdrScalarLoad t k = true)
    (ha : ZSValRel kissatZSCfg ρ₁ ρ₂ k i64 a₁ a₂)
    (hs₁ : storeOk m₁ t a₁) :
    storeOk m₂ t a₂ ∧
    ZSKissatPreInitRel ρ₁ ρ₂ curSet (storeMem m₁ t a₁ v) (storeMem m₂ t a₂ v) := by
  cases k with
  | hdr r lo hi step =>
    cases r with
    | zero => cases hhl
    | succ r' =>
      cases r' with
      | succ _ => cases hhl
      | zero =>
        dsimp only [zsIsHdrScalarLoad] at hhl
        rcases ha with ⟨_, off, hlo, hhi, _, _, rfl, rfl⟩
        obtain ⟨_, _, hhi_sz, hspan⟩ := zsCheckScalarSpan_sound hhl
        have hsd_sz : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
        have hspan_lt : off + t.bytes ≤ 3456 := by
          have : fullM6HdrDesc.size = 3456 := rfl; omega
        let bs := Int.toBytes t.bytes ((toBits t v).setWidth (8 * t.bytes)).toInt
        have hbs_len : bs.length = t.bytes := Int.toBytes_length _ _
        have hs₂ : storeOk m₂ t (ρ₂.base 1 + BitVec.ofNat 64 off) := by
          obtain ⟨iv, hiv⟩ := hs₁
          rw [mem_loadInt_def, Option.map_eq_some_iff] at hiv
          obtain ⟨bs1, hbs1, _⟩ := hiv
          have his : (m₂.loadBytes (ρ₂.base 1 + BitVec.ofNat 64 off) t.bytes).isSome = true := by
            rw [zs_loadBytes_isSome_iff]; intro i hi
            rw [BitVec.add_assoc, ← BitVec.ofNat_add,
              ← hm.mappedEq 1 (by decide) (off + i) (by omega)]
            have h1 := (zs_loadBytes_eq_some_iff.mp hbs1).2 i hi
            have hlen1 := (zs_loadBytes_eq_some_iff.mp hbs1).1
            rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
            rw [h1, List.getElem?_eq_getElem (by omega)]; rfl
          obtain ⟨bs2, hbs2⟩ := Option.isSome_iff_exists.mp his
          exact ⟨Int.ofBytes bs2, by rw [mem_loadInt_def, hbs2]; rfl⟩
        refine ⟨hs₂, ?_⟩
        have hget_st : ∀ (m : Mem 64) (base : BitVec 64) (p : BitVec 64),
            (storeMem m t base v).get? p =
              if p ∈ bs.At base then (bs.At base).get? p else m.get? p := by
          intro m base p
          unfold storeMem
          rw [mem_storeInt_def, mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, union_eq,
            getElem?_union]
          change (bs.At base)[p]?.or m[p]? = _
          by_cases hp : p ∈ bs.At base
          · obtain ⟨b, hb⟩ :=
              Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hp)
            simp only [hp, ↓reduceIte, hb, Option.some_or, ExtHashMap.get?_eq_getElem?]
          · simp only [hp, ↓reduceIte, Std.ExtHashMap.getElem?_eq_none hp, Option.none_or,
              ExtHashMap.get?_eq_getElem?]
        refine
          { dom₁ := fun p hp => by
              rw [hget_st] at hp; split at hp
              · next hmem =>
                obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem
                rw [hbs_len] at hi
                exact ⟨1, by decide, off +
                  i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
              · exact hm.dom₁ p hp
            dom₂ := fun p hp => by
              rw [hget_st] at hp; split at hp
              · next hmem =>
                obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hmem
                rw [hbs_len] at hi
                exact ⟨1, by decide, off + i, by rw [← hvp.sameSize 1 (by decide)]; omega,
                  by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
              · exact hm.dom₂ p hp
            mappedEq := fun r hr o ho => by
              rw [hget_st, hget_st]
              have hiff : ρ₁.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₁.base 1 + BitVec.ofNat 64 off) ↔
                  ρ₂.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₂.base 1 + BitVec.ofNat 64 off) := by
                rw [mem_At_iff, mem_At_iff, hbs_len]
                constructor <;> rintro ⟨i, hi, heq⟩
                · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
                  have hr1 : r = 1 := by
                    by_cases h : r = 1; · exact h
                    · exfalso; exact hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
                        ⟨off + i, by omega, heq⟩
                  subst hr1
                  have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
                  exact ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hoo]⟩
                · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
                  have hr1 : r = 1 := by
                    by_cases h : r = 1; · exact h
                    · exfalso; exact hvp.valid₂.disjoint r hr 1 (by decide) h _
                        ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
                        ⟨off + i, by rw [← hvp.sameSize 1 (by decide)]; omega, heq⟩
                  subst hr1
                  have hoo := hvp.valid₂.add_ofNat_inj (by decide)
                    (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho))
                    (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
                  exact ⟨i, hi, by rw [BitVec.add_assoc, ← BitVec.ofNat_add, hoo]⟩
              by_cases h1 : ρ₁.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₁.base 1 + BitVec.ofNat 64 off)
              · have h2 := hiff.mp h1
                simp only [h1, h2, ↓reduceIte, ExtHashMap.get?_eq_getElem?,
                  Std.ExtHashMap.mem_iff_isSome_getElem?.mp h1,
                  Std.ExtHashMap.mem_iff_isSome_getElem?.mp h2]
              · have h2 : ¬ ρ₂.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₂.base 1 +
                  BitVec.ofNat 64 off) :=
                  fun h => h1 (hiff.mpr h)
                simp only [h1, h2, ↓reduceIte]; exact hm.mappedEq r hr o ho
            scalarBytes := fun r hr o ho hsc => by
              rw [hget_st, hget_st]
              by_cases h1 : ρ₁.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₁.base 1 + BitVec.ofNat 64 off)
              · obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp h1
                rw [hbs_len] at hi; rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
                have hr1 : r = 1 := by
                  by_cases h : r = 1; · exact h
                  · exfalso; exact hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
                      ⟨off + i, by omega, heq⟩
                subst hr1
                have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
                subst hoo
                have h2 : ρ₂.base 1 + BitVec.ofNat 64 (off + i) ∈ bs.At (ρ₂.base 1 +
                    BitVec.ofNat 64 off) :=
                  (mem_At_iff _ _ _).mpr ⟨i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
                simp only [h1, h2, ↓reduceIte]
                have ha1 : ρ₁.base 1 + BitVec.ofNat 64 (off + i) =
                    ρ₁.base 1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                have ha2 : ρ₂.base 1 + BitVec.ofNat 64 (off + i) =
                    ρ₂.base 1 + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
                  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
                have hbs64 : bs.length ≤ 2 ^ 64 := by rw [hbs_len]; omega
                rw [ha1, ha2, get?_At_idx bs _ i (by omega) hbs64,
                  get?_At_idx bs _ i (by omega) hbs64]
              · have h2 : ¬ ρ₂.base r + BitVec.ofNat 64 o ∈ bs.At (ρ₂.base 1 +
                  BitVec.ofNat 64 off) := by
                  intro h2; apply h1
                  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp h2
                  rw [hbs_len] at hi; rw [BitVec.add_assoc, ← BitVec.ofNat_add] at heq
                  have hr1 : r = 1 := by
                    by_cases h : r = 1; · exact h
                    · exfalso; exact hvp.valid₂.disjoint r hr 1 (by decide) h _
                        ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
                        ⟨off + i, by rw [← hvp.sameSize 1 (by decide)]; omega, heq⟩
                  subst hr1
                  have hoo := hvp.valid₂.add_ofNat_inj (by decide)
                    (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho))
                    (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
                  exact (mem_At_iff _ _ _).mpr ⟨i, by omega, by rw [BitVec.add_assoc,
                    ← BitVec.ofNat_add, hoo]⟩
                simp only [h1, h2, ↓reduceIte]; exact hm.scalarBytes r hr o ho hsc
            curOk := fun hcs => by
              obtain ⟨oc, hoc, hl1, hl2⟩ := hm.curOk hcs
              have hnot290 : ∀ k < 8, fullM6HdrDesc.isScalarByte (2320 + k) = false := by
                intro k hk
                have hdiv : (2320 + k) / 8 = 290 := by omega
                unfold ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
                have hlt : 2320 + k < fullM6HdrDesc.size := by dsimp [fullM6HdrDesc]; omega
                simp only [hlt, ↓reduceIte, hdiv]
                have hsk290 : fullM6HdrDesc.slotKind 290 = .ptr 0 true := by decide
                rw [hsk290]
              refine ⟨oc, hoc, ?_, ?_⟩
              · have hdisj1 : ∀ k < 8,
                    ρ₁.base 1 + 2320#64 + BitVec.ofNat 64 k ∉ bs.At (ρ₁.base 1 +
                      BitVec.ofNat 64 off) := by
                  intro k hk hmem
                  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hmem
                  rw [hbs_len] at hi
                  rw [show (2320#64 : BitVec 64) = BitVec.ofNat 64 2320 from rfl,
                    BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
                      ← BitVec.ofNat_add] at heq
                  have heq_o := hvp.valid₁.add_ofNat_inj (by decide) (by omega) (by omega) heq
                  have hsc_i := (hspan (off + i) (by omega) (by omega)).2
                  rw [← heq_o, hnot290 k hk] at hsc_i; cases hsc_i
                unfold loadVal at hl1 ⊢
                rw [mem_loadInt_def, show i64.bytes = 8 from rfl] at hl1 ⊢
                cases hbs1 : m₁.loadBytes (ρ₁.base 1 + 2320#64) 8 with
                | none => rw [hbs1] at hl1; cases hl1
                | some bs1 =>
                  rw [hbs1] at hl1
                  have hbs1' : (storeMem m₁ t (ρ₁.base 1 + BitVec.ofNat 64 off) v).loadBytes
                      (ρ₁.base 1 + 2320#64) 8 = some bs1 := by
                    obtain ⟨hlb, hgb⟩ := zs_loadBytes_eq_some_iff.mp hbs1
                    rw [zs_loadBytes_eq_some_iff]; refine ⟨hlb, fun k hk => ?_⟩
                    rw [hget_st, ite_eq_right (fun hc => absurd hc (hdisj1 k hk))]; exact hgb k hk
                  rw [hbs1']; exact hl1
              · have hdisj2 : ∀ k < 8,
                    ρ₂.base 1 + 2320#64 + BitVec.ofNat 64 k ∉ bs.At (ρ₂.base 1 +
                      BitVec.ofNat 64 off) := by
                  intro k hk hmem
                  obtain ⟨i, hi, heq⟩ := (mem_At_iff _ _ _).mp hmem
                  rw [hbs_len] at hi
                  rw [show (2320#64 : BitVec 64) = BitVec.ofNat 64 2320 from rfl,
                    BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
                      ← BitVec.ofNat_add] at heq
                  have heq_o := hvp.valid₂.add_ofNat_inj (by decide)
                    (by rw [← hvp.sameSize 1 (by decide)]; omega)
                    (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
                  have hsc_i := (hspan (off + i) (by omega) (by omega)).2
                  rw [← heq_o, hnot290 k hk] at hsc_i; cases hsc_i
                unfold loadVal at hl2 ⊢
                rw [mem_loadInt_def, show i64.bytes = 8 from rfl] at hl2 ⊢
                cases hbs2 : m₂.loadBytes (ρ₂.base 1 + 2320#64) 8 with
                | none => rw [hbs2] at hl2; cases hl2
                | some bs2 =>
                  rw [hbs2] at hl2
                  have hbs2' : (storeMem m₂ t (ρ₂.base 1 + BitVec.ofNat 64 off) v).loadBytes
                      (ρ₂.base 1 + 2320#64) 8 = some bs2 := by
                    obtain ⟨hlb, hgb⟩ := zs_loadBytes_eq_some_iff.mp hbs2
                    rw [zs_loadBytes_eq_some_iff]; refine ⟨hlb, fun k hk => ?_⟩
                    rw [hget_st, ite_eq_right (fun hc => absurd hc (hdisj2 k hk))]; exact hgb k hk
                  rw [hbs2']; exact hl2 }
  | _ => cases hhl

theorem zs_mem_extract_fullHdr {ρ : Placement} {m : Mem 64}
    (hfull : ∀ o, 2304 ≤ o → o < 3456 → (m.get? (ρ.base 1 + BitVec.ofNat 64 o)).isSome = true) :
    ∃ (hd : FullHdr) (r : Mem 64), (Eq (hd.At (ρ.base 1 + 2304#64)) ⋆ Eq r) m := by
  have hbs : (m.loadBytes (ρ.base 1 + 2304#64) 1152).isSome = true := by
    rw [zs_loadBytes_isSome_iff]; intro i hi
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
    exact hfull (2304 + i) (by omega) (by omega)
  obtain ⟨bs, hbs_eq⟩ := Option.isSome_iff_exists.mp hbs
  obtain ⟨hlen, hget⟩ := zs_loadBytes_eq_some_iff.mp hbs_eq
  have hsub : ZSSubMem (bs.At (ρ.base 1 + 2304#64)) m := by
    intro p b hpb
    have hpm : p ∈ bs.At (ρ.base 1 + 2304#64) :=
      Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hpb]; rfl)
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hpm
    have hg := hget i (by omega)
    rw [← ExtHashMap.get?_eq_getElem?, get?_At_idx bs _ i (by omega) (by omega),
      List.getElem?_eq_getElem hi] at hpb
    cases hpb; rw [← ExtHashMap.get?_eq_getElem?, hg, List.getElem?_eq_getElem hi]
  obtain ⟨r, hr⟩ := zs_subMem_exists_frame hsub
  obtain ⟨hd, hhd⟩ := FullHdr.of_region ⟨bs, hlen, rfl⟩
  refine ⟨hd, r, ?_⟩
  rw [hhd.symm] at hr; exact hr

private theorem zs_memRel_of_preInit_after_arenas
    {ρ₁ ρ₂ : Placement} (_hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂) {m₁ m₂ : Mem 64}
    (hpre : ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂)
    {hd₁ hd₂ : FullHdr} {R₁ R₂ : Mem 64 → Prop}
    (hm1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁) m₁)
    (hm2 : (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ R₂) m₂)
    (h41_bnd : ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
      ArrayFieldTag.ptr hd₁ a = ρ₁.base 2 + BitVec.ofNat 64 off)
    (h41_rel : ∀ a : ArrayFieldTag,
      ArrayFieldTag.ptr hd₂ a = ArrayFieldTag.ptr hd₁ a + ρ₁.delta ρ₂ 2) :
    ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂ := by
  have hbase_delta : ∀ (r : RegionId) (off : Nat),
      (ρ₁.base r + BitVec.ofNat 64 off) + ρ₁.delta ρ₂ r = ρ₂.base r + BitVec.ofNat 64 off := by
    intro r off
    simp only [Placement.delta, BitVec.sub_eq_add_neg]
    have hz : ρ₁.base r + -(ρ₁.base r) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
    calc (ρ₁.base r + BitVec.ofNat 64 off) + (ρ₂.base r + -(ρ₁.base r))
        = (ρ₁.base r + -(ρ₁.base r)) + (ρ₂.base r + BitVec.ofNat 64 off) := by ac_rfl
      _ = ρ₂.base r + BitVec.ofNat 64 off := by rw [hz, BitVec.zero_add]
  refine
    { dom₁ := hpre.dom₁, dom₂ := hpre.dom₂,
      mappedEq := fun r hr o ho => by rw [hpre.mappedEq r hr o ho],
      scalarBytes := hpre.scalarBytes,
      fieldRanges₁ := fun r hr sd hsd fr hfr => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        unfold ZSCfg.struct? kissatZSCfg at hsd
        rcases hr3 with rfl | rfl | rfl
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
      fieldRanges₂ := fun r hr sd hsd fr hfr => by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        unfold ZSCfg.struct? kissatZSCfg at hsd
        rcases hr3 with rfl | rfl | rfl
        · cases hsd
        · cases hsd; cases hfr
        · cases hsd
      ptrSlots := fun r hr sd hsd q hne v₁ v₂ hl₁ hl₂ => ?_ }
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · cases hsd
  · cases hsd
    have hq_in : 288 ≤ q ∧ q < 432 := by
      have hq8 : 8 * q + 8 ≤ 3456 := by
        by_cases h : 8 * q + 8 ≤ 3456; · exact h
        · exfalso; apply hne; unfold fullM6HdrDesc ZSStructDesc.slotKind; simp [h]
      by_cases hlt : q < 288
      · exfalso; apply hne
        unfold fullM6HdrDesc ZSStructDesc.slotKind; simp only [hq8, ↓reduceIte]
        have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat), k < 288 →
            t.find? k = none →
            (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k = none := by
          intro qs; induction qs with
          | nil => intro t k _ ht; exact ht
          | cons x xs ih =>
            intro t k hk ht; simp only [List.foldl_cons]
            exact ih _ k hk (by rw [Trie.find?_insert_ne _ _ (by omega)]; exact ht)
        unfold fullM6HdrPtrCells
        rw [hfind zsFullHdrDataPtrQs (Trie.empty.insert 290 (.ptr 0 true)) q hlt
          (by rw [Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty])]; rfl
      · omega
    by_cases hq290 : q = 290
    · subst hq290
      have hsk : fullM6HdrDesc.slotKind 290 = .ptr 0 true := by decide
      rw [hsk]
      obtain ⟨oc, hoc, h1c, h2c⟩ := hpre.curOk rfl
      have haddr1 : ρ₁.base 1 + BitVec.ofNat 64 (8 * 290) = ρ₁.base 1 + 2320#64 := rfl
      have haddr2 : ρ₂.base 1 + BitVec.ofNat 64 (8 * 290) = ρ₂.base 1 + 2320#64 := rfl
      rw [haddr1] at hl₁; rw [haddr2] at hl₂
      rw [h1c] at hl₁; rw [h2c] at hl₂; cases hl₁; cases hl₂
      exact ⟨by decide, oc, Nat.zero_le _, hoc, rfl, rfl⟩
    · have hmem41 : ∃ a : ArrayFieldTag, q = 288 + zsArrayFieldSlot a := by
        have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat),
            (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k =
              if qs.any (fun q => 288 + q == k) then some (.ptr 2 true) else t.find? k := by
          intro qs; induction qs with
          | nil => intro t k; rfl
          | cons x xs ih =>
            intro t k; simp only [List.foldl_cons, List.any_cons]; rw [ih]
            by_cases h1 : xs.any (fun q' => 288 + q' == k) = true
            · simp [h1]
            · simp only [Bool.not_eq_true] at h1
              simp only [h1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hx : 288 + x = k
              · subst hx; simp [Trie.find?_insert_self]
              · simp only [beq_false_of_ne hx, Bool.false_eq_true, ↓reduceIte]
                exact Trie.find?_insert_ne t (.ptr 2 true) (Ne.symm hx)
        have hq_any : zsFullHdrDataPtrQs.any (fun x => 288 + x == q) = true := by
          by_cases h : zsFullHdrDataPtrQs.any (fun x => 288 + x == q) = true
          · exact h
          · exfalso; apply hne
            unfold fullM6HdrDesc ZSStructDesc.slotKind
            have hq8 : 8 * q + 8 ≤ 3456 := by omega
            simp only [hq8, ↓reduceIte]
            unfold fullM6HdrPtrCells; rw [hfind, ite_eq_right (fun hc => absurd hc h),
              Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty]; rfl
        obtain ⟨x, hx_mem, hx_eq⟩ := List.any_eq_true.mp hq_any
        have hqx : q = 288 + x := (beq_iff_eq.mp hx_eq).symm
        let allTags : List ArrayFieldTag :=
          [.values, .mark, .level, .reason, .trail, .watch_vec, .arena, .watch_stk, .delayed,
           .tmp_lits, .heap, .pos, .score, .phases, .min_stk, .min_clr, .trail_pos, .q_prev,
           .q_next, .q_stamp, .phases_target, .phases_best, .wsort, .shrink_stk, .red_refs,
           .glue_used, .flags, .lit_mark, .repr, .sim_sig, .frame_trail, .frame_dec, .work_stk1,
           .work_stk2, .tarjan_mark, .tarjan_reach, .walk_vals, .walk_best, .extend_stk,
           .scratch_buf, .last_learned]
        have hall : zsFullHdrDataPtrQs.all (fun y => allTags.any (fun a =>
            zsArrayFieldSlot a == y)) = true := by
          decide
        have hx_any := List.all_eq_true.mp hall x hx_mem
        obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hx_any
        exact ⟨a, by rw [hqx, beq_iff_eq.mp ha]⟩
      obtain ⟨a, rfl⟩ := hmem41
      rw [zs_arrayFieldSlot_kind a]
      have ha1 : ρ₁.base 1 + BitVec.ofNat 64 (8 * (288 + zsArrayFieldSlot a)) =
          ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a) := by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]; congr 2; omega
      have ha2 : ρ₂.base 1 + BitVec.ofNat 64 (8 * (288 + zsArrayFieldSlot a)) =
          ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a) := by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]; congr 2; omega
      rw [ha1, zs_fullHdr_loadVal_arrSlot hm1 a] at hl₁
      rw [ha2, zs_fullHdr_loadVal_arrSlot hm2 a] at hl₂
      cases hl₁; cases hl₂
      obtain ⟨off, hoff, h1p⟩ := h41_bnd a
      refine ⟨by decide, off, Nat.zero_le _, hoff, h1p, ?_⟩
      rw [h41_rel a, h1p, hbase_delta 2 off]
  · cases hsd

/-! ## 2. `FullHdr` Replace, `parse_header`, & `init_arenas` Steps -/

theorem zs_fullHdr_replace_preInit
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {curSet curSet' : Bool} {m₁ m₂ m₁' m₂' : Mem 64}
    (hm : ZSKissatPreInitRel ρ₁ ρ₂ curSet m₁ m₂)
    {hd₁ hd₂ hd₁' hd₂' : FullHdr} {r₁ r₂ : Mem 64}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m₁)
    (h2 : (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂)
    (h1' : (Eq (hd₁'.At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m₁')
    (h2' : (Eq (hd₂'.At (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂')
    (hscal_hdr : ∀ (j : Nat) (hj : j < 144), fullM6HdrDesc.slotKind (288 + j) = .scal →
      (zsFullHdrWords hd₁')[j]'(by rw [zsFullHdrWords_length]; exact hj) =
      (zsFullHdrWords hd₂')[j]'(by rw [zsFullHdrWords_length]; exact hj))
    (hcur' : curSet' = true →
      ∃ off ≤ ρ₁.size 0,
        loadVal m₁' i64 (ρ₁.base 1 + 2320#64) = some (ρ₁.base 0 + BitVec.ofNat 64 off) ∧
        loadVal m₂' i64 (ρ₂.base 1 + 2320#64) = some (ρ₂.base 0 + BitVec.ofNat 64 off)) :
    ZSKissatPreInitRel ρ₁ ρ₂ curSet' m₁' m₂' := by
  have hmem_hdr_iff : ∀ (hd : FullHdr) (ρ : Placement) (p : BitVec 64),
      p ∈ hd.At (ρ.base 1 + 2304#64) ↔
        ∃ i < 1152, p = ρ.base 1 + BitVec.ofNat 64 (2304 + i) := by
    intro hd ρ p
    change p ∈ hd.toBytes.At (ρ.base 1 + 2304#64) ↔ _
    rw [mem_At_iff, zs_fullHdr_toBytes_len hd]
    constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨i, hi, ?_⟩
    · rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    · rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
  have hout_eq : ∀ (hd hd' : FullHdr) (ρ : Placement) (r m m' : Mem 64) (p : BitVec 64),
      (Eq (hd.At (ρ.base 1 + 2304#64)) ⋆ Eq r) m →
      (Eq (hd'.At (ρ.base 1 + 2304#64)) ⋆ Eq r) m' →
      (¬ ∃ i < 1152, p = ρ.base 1 + BitVec.ofNat 64 (2304 + i)) →
      m'.get? p = m.get? p := by
    intro hd hd' ρ r m m' p ha hb hnot
    rcases sep_iff.mp ha with ⟨_, _, hu1, hdj1, rfl, rfl⟩
    rcases sep_iff.mp hb with ⟨_, _, hu2, hdj2, rfl, rfl⟩
    have hn1 : p ∉ hd.At (ρ.base 1 + 2304#64) := fun h => hnot ((hmem_hdr_iff hd ρ p).mp h)
    have hn2 : p ∉ hd'.At (ρ.base 1 + 2304#64) := fun h => hnot ((hmem_hdr_iff hd' ρ p).mp h)
    rw [← hu1, ← hu2, union_comm_of_disjoint _ _ hdj1, union_comm_of_disjoint _ _ hdj2,
      ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?, union_eq, union_eq,
      getElem?_union, getElem?_union, Std.ExtHashMap.getElem?_eq_none hn1,
      Std.ExtHashMap.getElem?_eq_none hn2]
  have hin_get : ∀ (hd' : FullHdr) (ρ : Placement) (r m' : Mem 64) (i : Nat) (hi : i < 1152),
      (Eq (hd'.At (ρ.base 1 + 2304#64)) ⋆ Eq r) m' →
      m'.get? (ρ.base 1 + BitVec.ofNat 64 (2304 + i)) =
        some ((Int.toBytes 8 ((zsFullHdrWords hd')[i / 8]'(by
          rw [zsFullHdrWords_length]
          omega)).toInt)[i % 8]'(by rw [Int.toBytes_length]; omega)) := by
    intro hd' ρ r m' i hi hb
    rcases sep_iff.mp hb with ⟨_, _, hu2, hdj2, rfl, rfl⟩
    have hsub := zs_subMem_of_sep (sep_iff.mpr ⟨_, _, hu2, hdj2, rfl, rfl⟩)
    have hlen := zs_fullHdr_toBytes_len hd'
    have hwl : ∀ ws : List (BitVec 64), (zsWordsToBytes ws).length = 8 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [zsWordsToBytes, List.flatMap_cons, List.length_append,
          Int.toBytes_length, List.length_cons] at ih ⊢; omega
    have hga : (hd'.At (ρ.base 1 + 2304#64))[ρ.base 1 + BitVec.ofNat 64 (2304 + i)]? =
        some ((Int.toBytes 8 ((zsFullHdrWords hd')[i / 8]'(by
          rw [zsFullHdrWords_length]
          omega)).toInt)[i % 8]'(by rw [Int.toBytes_length]; omega)) := by
      have ha : ρ.base 1 + BitVec.ofNat 64 (2304 + i) = ρ.base 1 + 2304#64 + BitVec.ofNat 64 i := by
        rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
          ← BitVec.ofNat_add]
      rw [ha, ← ExtHashMap.get?_eq_getElem?]
      change (hd'.toBytes.At (ρ.base 1 + 2304#64)).get? _ = _
      rw [get?_At_idx hd'.toBytes _ i (by omega) (by omega), List.getElem?_eq_getElem (by omega)]
      apply congrArg some
      have hwb := zsFullHdrToBytes_eq_wordsToBytes hd'
      have hget : hd'.toBytes[i]'(by omega) =
          (zsWordsToBytes (zsFullHdrWords hd'))[i]'(by
            rw [hwl, zsFullHdrWords_length]; omega) := by simp only [hwb]
      rw [hget]
      have hge : ∀ (ws : List (BitVec 64)) (k : Nat) (hk : k < 8 * ws.length),
          (zsWordsToBytes ws)[k]'(by rw [hwl]; exact hk) =
            (Int.toBytes 8 (ws[k / 8]'(by omega)).toInt)[k % 8]'(by
              rw [Int.toBytes_length]; omega) := by
        intro ws; induction ws with
        | nil => intro k hk; simp at hk
        | cons w ws ih =>
          intro k hk; simp only [zsWordsToBytes, List.flatMap_cons]
          by_cases hlt : k < 8
          · rw [List.getElem_append_left (by rw [Int.toBytes_length]; exact hlt)]
            simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, List.getElem_cons_zero]
          · rw [List.getElem_append_right (by rw [Int.toBytes_length]; omega)]
            simp only [Int.toBytes_length]
            have hrec := ih (k - 8) (by simp only [List.length_cons] at hk; omega)
            have hd1 : k / 8 = (k - 8) / 8 + 1 := by omega
            have hm1 : (k - 8) % 8 = k % 8 := by omega
            simp only [hd1, hm1, List.getElem_cons_succ] at hrec ⊢; exact hrec
      exact hge (zsFullHdrWords hd') i (by rw [zsFullHdrWords_length]; omega)
    rw [ExtHashMap.get?_eq_getElem?]; exact hsub _ _ hga
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  refine
    { dom₁ := fun p hp => by
        by_cases hin : ∃ i < 1152, p = ρ₁.base 1 + BitVec.ofNat 64 (2304 + i)
        · obtain ⟨i, hi, rfl⟩ := hin; exact ⟨1, by decide, 2304 + i, by omega, rfl⟩
        · rw [hout_eq hd₁ hd₁' ρ₁ r₁ m₁ m₁' p h1 h1' hin] at hp; exact hm.dom₁ p hp
      dom₂ := fun p hp => by
        by_cases hin : ∃ i < 1152, p = ρ₂.base 1 + BitVec.ofNat 64 (2304 + i)
        · obtain ⟨i, hi, rfl⟩ := hin
          exact ⟨1, by decide, 2304 + i, by rw [← hvp.sameSize 1 (by decide)]; omega, rfl⟩
        · rw [hout_eq hd₂ hd₂' ρ₂ r₂ m₂ m₂' p h2 h2' hin] at hp; exact hm.dom₂ p hp
      mappedEq := fun r hr o ho => by
        by_cases h1in : r = 1 ∧ 2304 ≤ o ∧ o < 3456
        · rcases h1in with ⟨rfl, ho1, ho2⟩
          have h1g := hin_get hd₁' ρ₁ r₁ m₁' (o - 2304) (by omega) h1'
          have h2g := hin_get hd₂' ρ₂ r₂ m₂' (o - 2304) (by omega) h2'
          rw [show 2304 + (o - 2304) = o by omega] at h1g h2g
          rw [h1g, h2g]; simp only [Option.isSome_some]
        · have hn1 : ¬ ∃ i < 1152, ρ₁.base r + BitVec.ofNat 64 o =
            ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) := by
            rintro ⟨i, hi, heq⟩
            have hr1 : r = 1 := by
              by_cases h : r = 1; · exact h
              · exfalso; exact hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
                  ⟨2304 + i, by omega, heq⟩
            subst hr1
            have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
            exact h1in ⟨rfl, by omega, by omega⟩
          have hn2 : ¬ ∃ i < 1152, ρ₂.base r + BitVec.ofNat 64 o =
              ρ₂.base 1 + BitVec.ofNat 64 (2304 + i) := by
            rintro ⟨i, hi, heq⟩
            have hr1 : r = 1 := by
              by_cases h : r = 1; · exact h
              · exfalso; exact hvp.valid₂.disjoint r hr 1 (by decide) h _
                  ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
                  ⟨2304 + i, by rw [← hvp.sameSize 1 (by decide)]; omega, heq⟩
            subst hr1
            have hoo := hvp.valid₂.add_ofNat_inj (by decide)
              (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho))
              (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
            exact h1in ⟨rfl, by omega, by omega⟩
          rw [hout_eq hd₁ hd₁' ρ₁ r₁ m₁ m₁' _ h1 h1' hn1,
            hout_eq hd₂ hd₂' ρ₂ r₂ m₂ m₂' _ h2 h2' hn2]
          exact hm.mappedEq r hr o ho
      scalarBytes := fun r hr o ho hsc => by
        by_cases h1in : r = 1 ∧ 2304 ≤ o ∧ o < 3456
        · rcases h1in with ⟨rfl, ho1, ho2⟩
          have h1g := hin_get hd₁' ρ₁ r₁ m₁' (o - 2304) (by omega) h1'
          have h2g := hin_get hd₂' ρ₂ r₂ m₂' (o - 2304) (by omega) h2'
          rw [show 2304 + (o - 2304) = o by omega] at h1g h2g
          rw [h1g, h2g]
          have hsk : fullM6HdrDesc.slotKind (288 + (o - 2304) / 8) = .scal := by
            change fullM6HdrDesc.isScalarByte o = true at hsc
            unfold ZSStructDesc.isScalarByte at hsc
            have hlt : o < fullM6HdrDesc.size := ho2
            simp only [hlt, ↓reduceIte] at hsc
            have hq : o / 8 = 288 + (o - 2304) / 8 := by omega
            rw [hq] at hsc
            have hall : (List.range 144).all (fun k =>
                !fullM6HdrDesc.isPureScalarSlot (288 + k) ||
                  (fullM6HdrDesc.slotKind (288 + k) == .scal)) = true := by
              t_kernel_rfl
            have hmem := List.all_eq_true.mp hall ((o - 2304) / 8)
              (List.mem_range.mpr (by omega))
            simp only [hsc, Bool.not_true, Bool.false_or, beq_iff_eq] at hmem
            exact hmem
          rw [hscal_hdr ((o - 2304) / 8) (by omega) hsk]
        · have hn1 : ¬ ∃ i < 1152, ρ₁.base r + BitVec.ofNat 64 o =
            ρ₁.base 1 + BitVec.ofNat 64 (2304 + i) := by
            rintro ⟨i, hi, heq⟩
            have hr1 : r = 1 := by
              by_cases h : r = 1; · exact h
              · exfalso; exact hvp.valid₁.disjoint r hr 1 (by decide) h _ ⟨o, ho, rfl⟩
                  ⟨2304 + i, by omega, heq⟩
            subst hr1
            have hoo := hvp.valid₁.add_ofNat_inj (by decide) (Nat.le_of_lt ho) (by omega) heq
            exact h1in ⟨rfl, by omega, by omega⟩
          have hn2 : ¬ ∃ i < 1152, ρ₂.base r + BitVec.ofNat 64 o =
              ρ₂.base 1 + BitVec.ofNat 64 (2304 + i) := by
            rintro ⟨i, hi, heq⟩
            have hr1 : r = 1 := by
              by_cases h : r = 1; · exact h
              · exfalso; exact hvp.valid₂.disjoint r hr 1 (by decide) h _
                  ⟨o, (hvp.sameSize r hr) ▸ ho, rfl⟩
                  ⟨2304 + i, by rw [← hvp.sameSize 1 (by decide)]; omega, heq⟩
            subst hr1
            have hoo := hvp.valid₂.add_ofNat_inj (by decide)
              (Nat.le_of_lt ((hvp.sameSize 1 (by decide)) ▸ ho))
              (by rw [← hvp.sameSize 1 (by decide)]; omega) heq
            exact h1in ⟨rfl, by omega, by omega⟩
          rw [hout_eq hd₁ hd₁' ρ₁ r₁ m₁ m₁' _ h1 h1' hn1,
            hout_eq hd₂ hd₂' ρ₂ r₂ m₂ m₂' _ h2 h2' hn2]
          exact hm.scalarBytes r hr o ho hsc
      curOk := hcur' }

private def zsZeroPtrsHdr (hd : FullHdr) : FullHdr :=
  { hd with
    d := { hd.d with cur := 0#64 }
    values := 0#64, mark := 0#64, level := 0#64, reason := 0#64, trail := 0#64,
    watch_vec := 0#64, arena := 0#64, watch_stk := 0#64, delayed := 0#64, tmp_lits := 0#64,
    heap := 0#64, pos := 0#64, score := 0#64, phases := 0#64, min_stk := 0#64, min_clr := 0#64,
    trail_pos := 0#64, q_prev := 0#64, q_next := 0#64, q_stamp := 0#64, phases_target := 0#64,
    phases_best := 0#64, wsort := 0#64, shrink_stk := 0#64, red_refs := 0#64, glue_used := 0#64,
    flags := 0#64, lit_mark := 0#64, repr := 0#64, sim_sig := 0#64, frame_trail := 0#64,
    frame_dec := 0#64, work_stk1 := 0#64, work_stk2 := 0#64, tarjan_mark := 0#64,
    tarjan_reach := 0#64, walk_vals := 0#64, walk_best := 0#64, extend_stk := 0#64,
    scratch_buf := 0#64, last_learned := 0#64 }

private def zsSet4Scal (hd : FullHdr) (mx ad : Nat) : FullHdr :=
  { hd with
    min_depth := BitVec.ofNat 64 (Spec.Internal.fullMinDepthOf mx)
    arena_cap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitAp ad)
    wcap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitWp ad)
    red_cap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitRp ad) }

private theorem zs_zeroPtrs_initPtrsUpd (x : FullHdr) (p : BitVec 64) (mx : Nat) :
    zsZeroPtrsHdr (initPtrsUpd x p mx) =
      { zsZeroPtrsHdr x with min_depth := BitVec.ofNat 64 (Spec.Internal.fullMinDepthOf mx) } := by
  simp only [initPtrsUpd, zsZeroPtrsHdr]

private theorem zs_zeroPtrs_initArenasUpd (x : FullHdr) (p : BitVec 64) (mx ad : Nat) :
    zsZeroPtrsHdr (initArenasUpd x p mx ad) = zsSet4Scal (zsZeroPtrsHdr x) mx ad := by
  have h1 := zs_zeroPtrs_initPtrsUpd x p mx
  dsimp only [initArenasUpd, zsSet4Scal]
  have h2 : zsZeroPtrsHdr { initPtrsUpd x p mx with
      watch_stk := (initPtrsUpd x p mx).arena + BitVec.ofNat 64 (8 * Spec.Internal.fullInitAp ad),
      delayed := (initPtrsUpd x p mx).arena + BitVec.ofNat 64 (8 * Spec.Internal.fullInitAp ad) +
        BitVec.ofNat 64 (8 * Spec.Internal.fullInitWp ad),
      red_refs := (initPtrsUpd x p mx).arena + BitVec.ofNat 64 (8 * Spec.Internal.fullInitAp ad) +
        BitVec.ofNat 64 (8 * Spec.Internal.fullInitWp ad) + x.delayed_cap * 12#64,
      extend_stk := (initPtrsUpd x p mx).arena + BitVec.ofNat 64 (8 * Spec.Internal.fullInitAp ad) +
        BitVec.ofNat 64 (8 * Spec.Internal.fullInitWp ad) + x.delayed_cap * 12#64 +
        BitVec.ofNat 64 (8 * Spec.Internal.fullInitRp ad),
      scratch_buf :=
        (initPtrsUpd x p mx).arena + BitVec.ofNat 64 (8 * Spec.Internal.fullInitAp ad) +
        BitVec.ofNat 64 (8 * Spec.Internal.fullInitWp ad) + x.delayed_cap * 12#64 +
        BitVec.ofNat 64 (8 * Spec.Internal.fullInitRp ad) + (x.extend_cap <<< (2 : Nat)),
      arena_cap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitAp ad),
      wcap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitWp ad),
      red_cap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitRp ad) } =
    { zsZeroPtrsHdr (initPtrsUpd x p mx) with
      arena_cap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitAp ad),
      wcap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitWp ad),
      red_cap := BitVec.ofNat 64 (2 * Spec.Internal.fullInitRp ad) } := by
    simp only [zsZeroPtrsHdr]
  rw [h2, h1]

private theorem zsFullHdrWords_zeroPtrs (hd : FullHdr) :
    zsFullHdrWords (zsZeroPtrsHdr hd) =
      (zsFullHdrWords hd).mapIdx (fun j w =>
        if fullM6HdrDesc.slotKind (288 + j) == .scal then w else 0#64) := by
  t_kernel_rfl

private theorem zsFullHdrWords_set4Scal (hd : FullHdr) (mx ad : Nat) :
    zsFullHdrWords (zsSet4Scal hd mx ad) =
      (zsFullHdrWords hd).mapIdx (fun j w =>
        if j == 4 then BitVec.ofNat 64 (2 * Spec.Internal.fullInitAp ad)
        else if j == 5 then BitVec.ofNat 64 (2 * Spec.Internal.fullInitWp ad)
        else if j == 33 then BitVec.ofNat 64 (Spec.Internal.fullMinDepthOf mx)
        else if j == 55 then BitVec.ofNat 64 (2 * Spec.Internal.fullInitRp ad)
        else w) := by
  t_kernel_rfl

private theorem zs_initArenasUpd_scal_eq (x y : FullHdr) (p₁ p₂ : BitVec 64) (mx ad : Nat)
    (hxy : ∀ (j : Nat) (hj : j < 144), fullM6HdrDesc.slotKind (288 + j) = .scal →
      (zsFullHdrWords x)[j]'(by rw [zsFullHdrWords_length]; exact hj) =
      (zsFullHdrWords y)[j]'(by rw [zsFullHdrWords_length]; exact hj))
    (j : Nat) (hj : j < 144) (hsk : fullM6HdrDesc.slotKind (288 + j) = .scal) :
    (zsFullHdrWords (initArenasUpd x p₁ mx ad))[j]'(by rw [zsFullHdrWords_length]; exact hj) =
    (zsFullHdrWords (initArenasUpd y p₂ mx ad))[j]'(by rw [zsFullHdrWords_length]; exact hj) := by
  have hzp_eq : zsFullHdrWords (zsZeroPtrsHdr x) = zsFullHdrWords (zsZeroPtrsHdr y) := by
    rw [zsFullHdrWords_zeroPtrs, zsFullHdrWords_zeroPtrs]
    apply List.ext_getElem (by simp [zsFullHdrWords_length])
    intro k hk1 hk2
    have hk : k < 144 := by simp [zsFullHdrWords_length] at hk1; exact hk1
    simp only [List.getElem_mapIdx]
    cases hskk : fullM6HdrDesc.slotKind (288 + k) with
    | scal => simp only [beq_self_eq_true, ↓reduceIte]; exact hxy k hk hskk
    | _ => rfl
  have hout : zsFullHdrWords (zsZeroPtrsHdr (initArenasUpd x p₁ mx ad)) =
      zsFullHdrWords (zsZeroPtrsHdr (initArenasUpd y p₂ mx ad)) := by
    rw [zs_zeroPtrs_initArenasUpd, zs_zeroPtrs_initArenasUpd,
      zsFullHdrWords_set4Scal, zsFullHdrWords_set4Scal, hzp_eq]
  have h1 := congrArg (·[j]?) hout
  rw [zsFullHdrWords_zeroPtrs, zsFullHdrWords_zeroPtrs,
    List.getElem?_mapIdx, List.getElem?_mapIdx,
    List.getElem?_eq_getElem (by rw [zsFullHdrWords_length]; exact hj),
    List.getElem?_eq_getElem (by rw [zsFullHdrWords_length]; exact hj)] at h1
  simp only [Option.map_some, hsk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h1
  exact h1

private theorem zs_fullHdrWords_56 (hd : FullHdr) :
    (zsFullHdrWords hd)[56]'(by rw [zsFullHdrWords_length]; decide) = hd.delayed_cap := by
  have hl0 : (zsFullHdrWords0 hd).length = 36 := rfl
  have hl1 : (zsFullHdrWords1 hd).length = 36 := rfl
  have hl2 : (zsFullHdrWords2 hd).length = 36 := rfl
  unfold zsFullHdrWords
  rw [List.getElem_append_left (by simp [hl0, hl1, hl2]),
    List.getElem_append_left (by simp [hl0, hl1]),
    List.getElem_append_right (by omega)]
  simp only [hl0]; rfl

private theorem zs_fullHdrWords_113 (hd : FullHdr) :
    (zsFullHdrWords hd)[113]'(by rw [zsFullHdrWords_length]; decide) = hd.extend_cap := by
  have hl0 : (zsFullHdrWords0 hd).length = 36 := rfl
  have hl1 : (zsFullHdrWords1 hd).length = 36 := rfl
  have hl2 : (zsFullHdrWords2 hd).length = 36 := rfl
  unfold zsFullHdrWords
  rw [List.getElem_append_right (by simp [hl0, hl1, hl2])]
  simp only [List.length_append, hl0, hl1, hl2]; rfl

private theorem zs_slotKind_344 : fullM6HdrDesc.slotKind (288 + 56) = .scal := by decide
private theorem zs_slotKind_401 : fullM6HdrDesc.slotKind (288 + 113) = .scal := by decide

private theorem zs_initPtrsUpd_arena_eq (x y : FullHdr) (p : BitVec 64) (mx : Nat) :
    (initPtrsUpd x p mx).arena = (initPtrsUpd y p mx).arena := rfl

private theorem zs_initArenasUpd_ptr_congr (x y : FullHdr) (p : BitVec 64) (mx ad : Nat)
    (hdc : x.delayed_cap = y.delayed_cap) (hec : x.extend_cap = y.extend_cap)
    (a : ArrayFieldTag) :
    ArrayFieldTag.ptr (initArenasUpd x p mx ad) a =
      ArrayFieldTag.ptr (initArenasUpd y p mx ad) a := by
  cases a with
  | watch_stk | delayed | red_refs | extend_stk | scratch_buf =>
    dsimp only [ArrayFieldTag.ptr, initArenasUpd]
    simp only [zs_initPtrsUpd_arena_eq x y p mx, hdc, hec]
  | _ => rfl

private theorem zs_initArenasUpd_d_cur (x : FullHdr) (p : BitVec 64) (mx ad : Nat) :
    (initArenasUpd x p mx ad).d.cur = x.d.cur := rfl

private theorem zs_fnInitArenas_mem_lit :
    (⟨"kissat_init_arenas", [i64, i64, i64, i64], [],
      Src.Internal.kissat_init_arenas_body⟩ : Fn) ∈ kissatModule.fns := by
  have h : (⟨"kissat_init_arenas", [i64, i64, i64, i64], [],
      Src.Internal.kissat_init_arenas_body⟩ : Fn) ∈ Internal.fns :=
    List.mem_of_getElem? (i := 8) rfl
  change _ ∈ kissatFns; unfold kissatFns; simp [h]

private theorem zs_initArenasSpec_mem :
    ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩ ∈
      Proofs.Full.fullSpecs :=
  zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])

private theorem zs_hhp_shift {ρ₁ ρ₂ : Placement}
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    ρ₂.base 1 + 2304#64 = (ρ₁.base 1 + 2304#64) + ρ₁.delta ρ₂ 2 := by
  simp only [Placement.delta, hcarve₁, hcarve₂]
  have hsub : (ρ₂.base 1 + 3456#64) - (ρ₁.base 1 + 3456#64) = ρ₂.base 1 - ρ₁.base 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hsub, BitVec.sub_eq_add_neg]
  have hz : ρ₁.base 1 + -(ρ₁.base 1) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
  calc ρ₂.base 1 + 2304#64
      = 0#64 + (ρ₂.base 1 + 2304#64) := by simp
    _ = (ρ₁.base 1 + -(ρ₁.base 1)) + (ρ₂.base 1 + 2304#64) := by rw [hz]
    _ = (ρ₁.base 1 + 2304#64) + (ρ₂.base 1 + -(ρ₁.base 1)) := by ac_rfl

private theorem zs_preInit_hdr_scal_eq {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    {m₁ m₂ : Mem 64} (hm : ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂)
    {hd₁ hd₂ : FullHdr} {r₁ r₂ : Mem 64}
    (hhd1_eq : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m₁)
    (hhd2_eq : (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂) :
    ∀ (j : Nat) (hj : j < 144), fullM6HdrDesc.slotKind (288 + j) = .scal →
      (zsFullHdrWords hd₁)[j]'(by rw [zsFullHdrWords_length]; exact hj) =
      (zsFullHdrWords hd₂)[j]'(by rw [zsFullHdrWords_length]; exact hj) := by
  intro j hj hsk
  have hl1 := zs_fullHdr_loadVal_slot_sep hhd1_eq hj
  have hl2 := zs_fullHdr_loadVal_slot_sep hhd2_eq hj
  have hsc_slot : zsIsHdrScalarLoad i64 (.hdr 1 (2304 + 8 * j) (2304 + 8 * j) 0) = true := by
    unfold zsIsHdrScalarLoad zsCheckScalarSpan
    have hbd1 : 2304 + 8 * j + i64.bytes ≤ fullM6HdrDesc.size := by
      change 2304 + 8 * j + 8 ≤ 3456; omega
    have hq0 : (2304 + 8 * j) / 8 = 288 + j := by omega
    have hcnt0 : (2304 + 8 * j + i64.bytes - 1) / 8 - (288 + j) = 0 := by
      change (2304 + 8 * j + 8 - 1) / 8 - (288 + j) = 0; omega
    simp only [decide_eq_true (Nat.le_refl _), decide_eq_true (show 0 < i64.bytes by decide),
      decide_eq_true hbd1, Bool.true_and, ↓reduceIte, hq0, zsAllScalarSlotsAux, hsk,
      beq_self_eq_true, hcnt0]
  have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
  have ha1 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * j) =
      ρ₁.base 1 + BitVec.ofNat 64 (2304 + 8 * j) := by
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
  have ha2 : ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 (8 * j) =
      ρ₂.base 1 + BitVec.ofNat 64 (2304 + 8 * j) := by
    rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
  rw [ha1] at hl1; rw [ha2] at hl2
  have hrel := zs_preInit_load_scalar hvp hm hsc_slot
    ⟨by decide, 2304 + 8 * j, Nat.le_refl _, Nat.le_refl _,
      by rw [Nat.sub_self]; exact Nat.dvd_zero 0, by omega, rfl, rfl⟩
    hl1
  rw [hrel] at hl2; exact Option.some.inj hl2

private theorem zs_preInit_init_arenas_post
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {m₁ m₂ m₁' m₂' : Mem 64} (hm : ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂)
    {hd₁ hd₂ : FullHdr} {r₁ r₂ : Mem 64} {mx ad : Nat}
    (hhd1_eq : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m₁)
    (hhd2_eq : (Eq (hd₂.At (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂)
    (hscal_pre : ∀ (j : Nat) (hj : j < 144), fullM6HdrDesc.slotKind (288 + j) = .scal →
      (zsFullHdrWords hd₁)[j]'(by rw [zsFullHdrWords_length]; exact hj) =
      (zsFullHdrWords hd₂)[j]'(by rw [zsFullHdrWords_length]; exact hj))
    (hdc_eq : hd₁.delayed_cap = hd₂.delayed_cap)
    (hec_eq : hd₁.extend_cap = hd₂.extend_cap)
    (hm1'_hd : (Eq ((initArenasUpd hd₁ (ρ₁.base 1 + 2304#64) mx ad).At (ρ₁.base 1 + 2304#64)) ⋆
      Eq r₁) m₁')
    (hm2'_hd : (Eq ((initArenasUpd hd₂ (ρ₂.base 1 + 2304#64) mx ad).At (ρ₂.base 1 + 2304#64)) ⋆
      Eq r₂) m₂') :
    (∀ a : ArrayFieldTag,
      ArrayFieldTag.ptr (initArenasUpd hd₂ (ρ₂.base 1 + 2304#64) mx ad) a =
        ArrayFieldTag.ptr (initArenasUpd hd₁ (ρ₁.base 1 + 2304#64) mx ad) a + ρ₁.delta ρ₂ 2) ∧
    ZSKissatPreInitRel ρ₁ ρ₂ true m₁' m₂' := by
  refine ⟨fun a => ?_, zs_fullHdr_replace_preInit hvp hm hhd1_eq hhd2_eq hm1'_hd hm2'_hd
    (zs_initArenasUpd_scal_eq hd₁ hd₂ (ρ₁.base 1 + 2304#64) (ρ₂.base 1 + 2304#64) mx ad hscal_pre)
    ?_⟩
  · have hrel_eq : ArrayFieldTag.ptr (initArenasUpd hd₂ (ρ₂.base 1 + 2304#64) mx ad) a =
        ArrayFieldTag.ptr (initArenasUpd (zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2))
          ((ρ₁.base 1 + 2304#64) + ρ₁.delta ρ₂ 2) mx ad) a := by
      rw [zs_hhp_shift hcarve₁ hcarve₂]
      exact zs_initArenasUpd_ptr_congr hd₂ _ _ _ _ hdc_eq.symm hec_eq.symm a
    rw [hrel_eq, zs_initArenasUpd_reloc, zs_arrayFieldTag_ptr_reloc]
  · intro _
    obtain ⟨oc, hoc, h1c, h2c⟩ := hm.curOk rfl
    have hcur_w : ∀ hd : FullHdr,
        (zsFullHdrWords hd)[2]'(by rw [zsFullHdrWords_length]; decide) = hd.d.cur := fun _ => rfl
    have ha1_2 : ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * 2) = ρ₁.base 1 + 2320#64 := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    have ha2_2 : ρ₂.base 1 + 2304#64 + BitVec.ofNat 64 (8 * 2) = ρ₂.base 1 + 2320#64 := by
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    have h1_hd : hd₁.d.cur = ρ₁.base 0 + BitVec.ofNat 64 oc := by
      have hl1 := zs_fullHdr_loadVal_slot_sep hhd1_eq (j := 2) (by decide)
      rw [hcur_w, ha1_2] at hl1; rw [hl1] at h1c; exact Option.some.inj h1c
    have h2_hd : hd₂.d.cur = ρ₂.base 0 + BitVec.ofNat 64 oc := by
      have hl2 := zs_fullHdr_loadVal_slot_sep hhd2_eq (j := 2) (by decide)
      rw [hcur_w, ha2_2] at hl2; rw [hl2] at h2c; exact Option.some.inj h2c
    refine ⟨oc, hoc, ?_, ?_⟩
    · have hl1' := zs_fullHdr_loadVal_slot_sep hm1'_hd (j := 2) (by decide)
      rw [hcur_w, ha1_2] at hl1'
      rw [zs_initArenasUpd_d_cur, h1_hd] at hl1'; exact hl1'
    · have hl2' := zs_fullHdr_loadVal_slot_sep hm2'_hd (j := 2) (by decide)
      rw [hcur_w, ha2_2] at hl2'
      rw [zs_initArenasUpd_d_cur, h2_hd] at hl2'; exact hl2'

private theorem zs_preInit_init_arenas_step
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {m₁ m₂ : Mem 64} (hm : ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂)
    {hp₁ hp₁' max_v₁ adyn₁ hp₂ hp₂' max_v₂ adyn₂ : BitVec 64} {Q₁ : Post []}
    (hargs : ZSTupValRel kissatZSCfg ρ₁ ρ₂ [zsKHdr, zsKHdr, zsKScal, zsKScal]
      [i64, i64, i64, i64] (hp₁, hp₁', max_v₁, adyn₁, ()) (hp₂, hp₂', max_v₂, adyn₂, ()))
    (hΓ : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (hp₁, hp₁', max_v₁, adyn₁, ()) m₁ Q₁ (fun _ _ _ _ => False)) :
    let fnIa : Fn := ⟨"kissat_init_arenas", [i64, i64, i64, i64], [],
      Src.Internal.kissat_init_arenas_body⟩
    ∃ f₁ f₂ m₁' m₂' hd₁' hd₂' r₁ r₂,
      interpFn kissatModule f₁ fnIa (hp₁, hp₁', max_v₁, adyn₁, ()) m₁ = .ok () m₁' ∧
      interpFn kissatModule f₂ fnIa (hp₂, hp₂', max_v₂, adyn₂, ()) m₂ = .ok () m₂' ∧
      Q₁ () m₁' ∧
      (Eq (hd₁'.At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m₁' ∧
      (Eq (hd₂'.At (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m₂' ∧
      (∀ a : ArrayFieldTag, ArrayFieldTag.ptr hd₂' a = ArrayFieldTag.ptr hd₁' a + ρ₁.delta ρ₂ 2) ∧
      ZSKissatPreInitRel ρ₁ ρ₂ true m₁' m₂' := by
  intro fnIa
  have hfn : fnIa ∈ kissatModule.fns := zs_fnInitArenas_mem_lit
  rcases hargs with ⟨hhp1, hhp2, ⟨rfl, _⟩, ⟨rfl, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := zs_kHdr_eq hhp1
  obtain ⟨rfl, rfl⟩ := zs_kHdr_eq hhp2
  have hsp := zs_fullEnv_extract (nm := "kissat_init_arenas") (as := [i64, i64, i64, i64])
    (rs := []) (S := kissatInitArenasSpec) zs_initArenasSpec_mem hΓ
  rcases hsp with ⟨hd₁, R₁, hmx_lt, hdc_lt, hec_lt, hm1_sep, _⟩
  rcases sep_iff.mp hm1_sep with ⟨_, r₁, hu1, hdj1, rfl, _⟩
  have hhd1_eq : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m₁ :=
    sep_iff.mpr ⟨_, r₁, hu1, hdj1, rfl, rfl⟩
  have hfull1 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true := by
    intro o ho1 ho2
    have hsub := zs_subMem_of_sep hhd1_eq
    have hmem : ρ₁.base 1 + BitVec.ofNat 64 o ∈ hd₁.toBytes.At (ρ₁.base 1 + 2304#64) := by
      rw [mem_At_iff, zs_fullHdr_toBytes_len hd₁]
      refine ⟨o - 2304, by omega, ?_⟩
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact congrArg (ρ₁.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem)
    rw [ExtHashMap.get?_eq_getElem?, hsub _ b hb]; rfl
  have hfull2 : ∀ o, 2304 ≤ o → o < 3456 →
      (m₂.get? (ρ₂.base 1 + BitVec.ofNat 64 o)).isSome = true := by
    intro o ho1 ho2
    have hsz1 : 3456 ≤ ρ₁.size 1 := hvp.valid₁.structSize 1 (by decide) fullM6HdrDesc rfl
    rw [← hm.mappedEq 1 (by decide) o (by omega)]; exact hfull1 o ho1 ho2
  obtain ⟨hd₂, r₂, hhd2_eq⟩ := zs_mem_extract_fullHdr hfull2
  have hscal_pre := zs_preInit_hdr_scal_eq hvp hm hhd1_eq hhd2_eq
  have hdc_eq : hd₁.delayed_cap = hd₂.delayed_cap := by
    have h := hscal_pre 56 (by decide) zs_slotKind_344
    rwa [zs_fullHdrWords_56, zs_fullHdrWords_56] at h
  have hec_eq : hd₁.extend_cap = hd₂.extend_cap := by
    have h := hscal_pre 113 (by decide) zs_slotKind_401
    rwa [zs_fullHdrWords_113, zs_fullHdrWords_113] at h
  have hwp1 : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (ρ₁.base 1 + 2304#64, ρ₁.base 1 + 2304#64, max_v₁, adyn₁, ()) m₁
      (fun _ m' => (Eq ((initArenasUpd hd₁ (ρ₁.base 1 + 2304#64) max_v₁.toNat adyn₁.toNat).At
        (ρ₁.base 1 + 2304#64)) ⋆ Eq r₁) m') (fun _ _ _ _ => False) :=
    zs_fullEnv_has_init_arenas _ _ _ _ ⟨hd₁, Eq r₁, hmx_lt, hdc_lt, hec_lt, hhd1_eq, fun _ h => h⟩
  have hwp2 : fullEnv "kissat_init_arenas" [i64, i64, i64, i64] []
      (ρ₂.base 1 + 2304#64, ρ₂.base 1 + 2304#64, max_v₁, adyn₁, ()) m₂
      (fun _ m' => (Eq ((initArenasUpd hd₂ (ρ₂.base 1 + 2304#64) max_v₁.toNat adyn₁.toNat).At
        (ρ₂.base 1 + 2304#64)) ⋆ Eq r₂) m') (fun _ _ _ _ => False) :=
    zs_fullEnv_has_init_arenas _ _ _ _
      ⟨hd₂, Eq r₂, hmx_lt, hdc_eq ▸ hdc_lt, hec_eq ▸ hec_lt, hhd2_eq, fun _ h => h⟩
  have hwp1_m :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp1⟩
  have hwp1_q :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hΓ⟩
  have hwp2_m :=
      full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), hwp2⟩
  obtain ⟨f₁, _, m₁', hrun1, hm1'_hd⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hwp1_m
  obtain ⟨f₁q, _, m₁q, hrun1q, hq1⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hwp1_q
  obtain ⟨f₂, _, m₂', hrun2, hm2'_hd⟩ := interpFn_terminates_of_wp full_moduleOk rfl hfn hwp2_m
  have hm_eq_q : m₁' = m₁q :=
    (Prod.mk.inj (by rw [← detOutcome_eq_of_interpFn hrun1, detOutcome_eq_of_interpFn hrun1q])).2
  subst hm_eq_q
  obtain ⟨h41_rel, hpre'⟩ := zs_preInit_init_arenas_post hvp hcarve₁ hcarve₂ hm hhd1_eq hhd2_eq
    hscal_pre hdc_eq hec_eq hm1'_hd hm2'_hd
  exact ⟨f₁, f₂, m₁', m₂', _, _, r₁, r₂, hrun1, hrun2, hq1, hm1'_hd, hm2'_hd, h41_rel, hpre'⟩

/-! ## 3. Post-`parse_header` Lock-Step (`zs_afterPh_lockstep`) -/

-- No `kissat_parse_header` calls occur inside `k_true` after the initial `kissat_parse_header`.
mutual
/-- Checks that no `kissat_parse_header` call appears in `tf`. -/
@[expose] def zsNoParseHdr : {rs : List Ty} → TFlat rs → Bool
  | _, .let_ _ k | _, .load _ _ k | _, .store _ _ k => zsNoParseHdr k
  | _, .call f _ _ k _ => (f != "kissat_parse_header") && zsNoParseHdr k
  | _, .jnz _ t e => zsNoParseHdr t && zsNoParseHdr e
  | _, .group bodies k => zsNoParseHdrBlocks bodies && zsNoParseHdr k
  | _, _ => true

@[expose] def zsNoParseHdrBlocks : {rs : List Ty} → {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, [], .nil => true
  | _, _ :: _, .cons b bs => zsNoParseHdr b && zsNoParseHdrBlocks bs
end

@[expose] def ZSPreRelocOk (_ρ₁ _ρ₂ : Placement) (Q_top : Post [.bool])
    (PostRel : Mem 64 → Mem 64 → Prop)
    (ls₁ ls₂ : List (GroupFrame [.bool])) (vs₁ vs₂ : List ((t : Ty) × Val t))
    (tf : TFlat [.bool]) (m₁ m₂ : Mem 64) : Prop :=
  ∃ f₁ f₂, ∃ r : Bool, ∃ m₁' m₂',
    interpFlat kissatModule f₁ ls₁ vs₁ tf m₁ = .ok (r, ()) m₁' ∧
    interpFlat kissatModule f₂ ls₂ vs₂ tf m₂ = .ok (r, ()) m₂' ∧
    Q_top (r, ()) m₁' ∧
    (r = true → PostRel m₁' m₂')

@[expose] def zsPreCont (ρ₁ ρ₂ : Placement)
    (Q_top : Post [.bool]) (PostRel : Mem 64 → Mem 64 → Prop)
    (ls₁ ls₂ : List (GroupFrame [.bool])) (vs₁ vs₂ : List ((t : Ty) × Val t))
    {ts : List Ty} (b : TFlat [.bool]) (xs₁ : Tup Val ts) (m₁ : Mem 64) : Prop :=
  ∀ xs₂ m₂,
    ZSTupValRel kissatZSCfg ρ₁ ρ₂ (ts.map fun _ => .scal .any) ts xs₁ xs₂ →
    ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂ →
    ZSPreRelocOk ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂

@[expose] def zsPreJs (ρ₁ ρ₂ : Placement)
    (Q_top : Post [.bool]) (PostRel : Mem 64 → Mem 64 → Prop)
    (ls₁ ls₂ : List (GroupFrame [.bool])) (vs₁ vs₂ : List ((t : Ty) × Val t)) :
    {sig : List (List Ty)} → TBlocks [.bool] sig →
      Tup (fun ts => Tup Val ts → Mem 64 → Prop) sig
  | [], .nil => ()
  | _ :: _, .cons b bs =>
      (zsPreCont ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ b,
       zsPreJs ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ bs)

inductive ZSPreEntriesRel (ρ₁ ρ₂ : Placement)
    (Q_top : Post [.bool]) (PostRel : Mem 64 → Mem 64 → Prop)
    (ls₁ ls₂ : List (GroupFrame [.bool])) (vs₁ vs₂ : List ((t : Ty) × Val t)) :
    List ((_ts : List Ty) × TFlat [.bool]) → List ((ts : List Ty) × Cont ts) →
    List ZSLabelSpec → Prop where
  | nil : ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ [] [] []
  | cons {ts : List Ty} (b : TFlat [.bool]) (j : Cont ts) (ks : List ZSRKind) {es ds ss} :
      (∀ xs₁ xs₂ m₁ m₂, j xs₁ m₁ →
        ZSTupValRel kissatZSCfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
        ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂ →
        ZSPreRelocOk ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂) →
      ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ es ds ss →
      ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂
        (⟨ts, b⟩ :: es) (⟨ts, j⟩ :: ds) ((ts, ks) :: ss)

inductive ZSPreFramesRel (ρ₁ ρ₂ : Placement)
    (Q_top : Post [.bool]) (PostRel : Mem 64 → Mem 64 → Prop) :
    List (GroupFrame [.bool]) → List (GroupFrame [.bool]) →
    List ((ts : List Ty) × Cont ts) → List (List ZSLabelSpec) → Prop where
  | nil : ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel [] [] [] []
  | cons {entries vs₁ vs₂ rest₁ rest₂ ds_head ds_tail specs rest_chk} :
      ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂) vs₁ vs₂ entries ds_head specs →
      ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel rest₁ rest₂ ds_tail rest_chk →
      ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel
        (⟨entries, vs₁⟩ :: rest₁) (⟨entries, vs₂⟩ :: rest₂)
        (ds_head ++ ds_tail) (specs :: rest_chk)

private theorem ZSPreEntriesRel.lengths {ρ₁ ρ₂ : Placement}
    {Q_top : Post [.bool]} {PostRel : Mem 64 → Mem 64 → Prop}
    {ls₁ ls₂ : List (GroupFrame [.bool])} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {es : List ((_ts : List Ty) × TFlat [.bool])} {ds : List ((ts : List Ty) × Cont ts)}
    {ss : List ZSLabelSpec}
    (h : ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ es ds ss) :
    es.length = ss.length ∧ ds.length = ss.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ ih => exact ⟨Nat.succ_inj.mpr ih.1, Nat.succ_inj.mpr ih.2⟩

private theorem ZSPreEntriesRel.append {ρ₁ ρ₂ : Placement}
    {Q_top : Post [.bool]} {PostRel : Mem 64 → Mem 64 → Prop}
    {ls₁ ls₂ : List (GroupFrame [.bool])} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {e1 e2 : List ((_ts : List Ty) × TFlat [.bool])} {d1 d2 : List ((ts : List Ty) × Cont ts)}
    {s1 s2 : List ZSLabelSpec}
    (h1 : ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ e1 d1 s1)
    (h2 : ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ e2 d2 s2) :
    ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ (e1 ++ e2) (d1 ++ d2) (s1 ++ s2) := by
  induction h1 with
  | nil => exact h2
  | cons b j ks hstep _ ih => exact .cons b j ks hstep ih

private theorem ZSPreEntriesRel.listGet? {ρ₁ ρ₂ : Placement}
    {Q_top : Post [.bool]} {PostRel : Mem 64 → Mem 64 → Prop}
    {ls₁ ls₂ : List (GroupFrame [.bool])} {vs₁ vs₂ : List ((t : Ty) × Val t)}
    {es : List ((_ts : List Ty) × TFlat [.bool])} {ds : List ((ts : List Ty) × Cont ts)}
    {ss : List ZSLabelSpec}
    (h : ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ es ds ss) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List ZSRKind} {j' : Cont ts},
      listGet? ss idx = some (ts, ks) → lookupL ds ts idx = some j' →
      ∃ b : TFlat [.bool], listGet? es idx = some ⟨ts, b⟩ ∧
        ∀ xs₁ xs₂ m₁ m₂, j' xs₁ m₁ →
          ZSTupValRel kissatZSCfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
          ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂ →
          ZSPreRelocOk ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ (pushTup xs₁ vs₁) (pushTup xs₂ vs₂) b m₁ m₂ := by
  induction h with
  | nil => intro idx _ _ _ hg _; cases idx <;> cases hg
  | cons b j ks hstep _ ih =>
    intro idx ts' ks' j' hg hlk
    cases idx with
    | zero =>
      dsimp only [LeanQbe.T.listGet?, Option.some.injEq, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      dsimp only [lookupL, LeanQbe.T.listGet?, castListTy] at hlk
      cases hdec : listTyDecEq _ _ with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq => rw [hdec] at hlk; cases heq; cases hlk; exact ⟨b, rfl, hstep⟩
    | succ k => exact ih hg hlk

private theorem zs_lookupL_app_l :
    ∀ (ds₁ ds₂ : List ((ts : List Ty) × Cont ts)) (ts : List Ty) (idx : Nat),
      idx < ds₁.length → lookupL (ds₁ ++ ds₂) ts idx = lookupL ds₁ ts idx
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: ds₁, ds₂, ts, idx + 1, h => zs_lookupL_app_l ds₁ ds₂ ts idx (Nat.lt_of_succ_lt_succ h)

private theorem zs_lookupL_app_r :
    ∀ (ds₁ ds₂ : List ((ts : List Ty) × Cont ts)) (ts : List Ty) (idx : Nat),
      ds₁.length ≤ idx → lookupL (ds₁ ++ ds₂) ts idx = lookupL ds₂ ts (idx - ds₁.length)
  | [], _, _, _, _ => rfl
  | _ :: ds₁, ds₂, ts, idx + 1, h => by
      dsimp only [List.cons_append, lookupL, List.length_cons]
      rw [show idx + 1 - (ds₁.length + 1) = idx - ds₁.length by omega]
      exact zs_lookupL_app_r ds₁ ds₂ ts idx (Nat.le_of_succ_le_succ h)

private theorem ZSPreFramesRel.lookup {ρ₁ ρ₂ : Placement}
    {Q_top : Post [.bool]} {PostRel : Mem 64 → Mem 64 → Prop}
    {ls₁ ls₂ : List (GroupFrame [.bool])} {ls_d : List ((ts : List Ty) × Cont ts)}
    {ls_chk : List (List ZSLabelSpec)}
    (hfr : ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ ls_d ls_chk) :
    ∀ {idx : Nat} {ts : List Ty} {ks : List ZSRKind} {j' : Cont ts},
      zsLookupLabelSpec ls_chk idx = some (ts, ks) → lookupL ls_d ts idx = some j' →
      ∃ (b : TFlat [.bool]) (vs_t₁ vs_t₂ : List ((t : Ty) × Val t))
        (ls_t₁ ls_t₂ : List (GroupFrame [.bool])),
        lookupLabel ls₁ idx = some ⟨ts, b, vs_t₁, ls_t₁⟩ ∧
        lookupLabel ls₂ idx = some ⟨ts, b, vs_t₂, ls_t₂⟩ ∧
        ∀ xs₁ xs₂ m₁ m₂, j' xs₁ m₁ →
          ZSTupValRel kissatZSCfg ρ₁ ρ₂ ks ts xs₁ xs₂ →
          ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂ →
          ZSPreRelocOk ρ₁ ρ₂ Q_top PostRel ls_t₁ ls_t₂
            (pushTup xs₁ vs_t₁) (pushTup xs₂ vs_t₂) b m₁ m₂ := by
  induction hfr with
  | nil => intro _ _ _ _ hlk _; cases hlk
  | @cons entries vs₁ vs₂ rest₁ rest₂ ds_head ds_tail specs rest_chk hent _ ih =>
    intro idx ts ks j' hlk hld
    obtain ⟨helen, hdlen⟩ := hent.lengths
    dsimp only [zsLookupLabelSpec] at hlk; dsimp only [lookupLabel]; rw [helen]
    by_cases hlt : idx < specs.length
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      rw [zs_lookupL_app_l ds_head ds_tail ts idx (by omega)] at hld
      obtain ⟨b, hget, hstep⟩ := hent.listGet? hlk hld
      rw [hget]
      exact ⟨b, vs₁, vs₂, ⟨entries, vs₁⟩ :: rest₁, ⟨entries, vs₂⟩ :: rest₂, rfl, rfl, hstep⟩
    · simp only [hlt, ↓reduceIte] at hlk ⊢
      rw [zs_lookupL_app_r ds_head ds_tail ts idx (by omega), hdlen] at hld
      exact ih hlk hld

private theorem zsPushLabelSpecs_empty_acc :
    ∀ (sig : List (List Ty)) (hid : Nat) (acc : List ZSLabelSpec),
      zsPushLabelSpecs .empty sig hid acc = (zsPushLabelSpecs .empty sig hid []).map (· ++ acc)
  | [], _, _ => rfl
  | ts :: rest, hid, acc => by
      simp only [zsPushLabelSpecs, Trie.find?_empty, List.length_map, beq_self_eq_true, ↓reduceIte]
      rw [zsPushLabelSpecs_empty_acc rest (hid + 1) ((ts, ts.map fun _ => .scal .any) :: acc),
        zsPushLabelSpecs_empty_acc rest (hid + 1) [(ts, ts.map fun _ => .scal .any)]]
      cases zsPushLabelSpecs .empty rest (hid + 1) [] <;> simp [List.append_assoc]

private theorem zsPreEntriesRel_ofTBlocks {ρ₁ ρ₂ : Placement}
    {Q_top : Post [.bool]} {PostRel : Mem 64 → Mem 64 → Prop}
    (ls₁ ls₂ : List (GroupFrame [.bool])) (vs₁ vs₂ : List ((t : Ty) × Val t)) :
    ∀ {sig : List (List Ty)} (bodies : TBlocks [.bool] sig) {hid : Nat} {frame : List ZSLabelSpec},
      zsPushLabelSpecs .empty sig hid [] = some frame →
      ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂
        (pushTBlocks bodies [])
        (pushTup (zsPreJs ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ bodies) [])
        frame
  | [], .nil, _, _, hps => by dsimp only [zsPushLabelSpecs] at hps; cases hps; exact .nil
  | ts :: rest, .cons b bs, hid, frame, hps => by
      simp only [zsPushLabelSpecs, Trie.find?_empty, List.length_map, beq_self_eq_true,
        ↓reduceIte] at hps
      rw [zsPushLabelSpecs_empty_acc rest (hid + 1) [(ts, ts.map fun _ => .scal .any)]] at hps
      peel1 hps => frame0 hps0; rcases hps with ⟨rfl⟩
      have hih := zsPreEntriesRel_ofTBlocks (ρ₁ := ρ₁) (ρ₂ := ρ₂)
        (Q_top := Q_top) (PostRel := PostRel) ls₁ ls₂ vs₁ vs₂ bs hps0
      change ZSPreEntriesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂
        (pushTBlocks bs [⟨ts, b⟩])
        (pushTup (zsPreJs ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ bs)
          [⟨ts, zsPreCont ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ b⟩])
        (frame0 ++ [(ts, ts.map fun _ => .scal .any)])
      rw [pushTBlocks_append bs [⟨ts, b⟩],
        pushTup_append (zsPreJs ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ bs)
          [⟨ts, zsPreCont ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ b⟩]]
      exact hih.append (.cons b _ _ (fun xs₁ xs₂ m₁ m₂ hj ha hm => hj xs₂ m₂ ha hm) .nil)

mutual
theorem zs_afterPh_lockstep
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {Q_top : Post [.bool]}
    (hQ_ptrs : ∀ m', Q_top (true, ()) m' → ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
      loadVal m' i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a)) =
        some (ρ₁.base 2 + BitVec.ofNat 64 off))
    {PostRel : Mem 64 → Mem 64 → Prop}
    (hpost_run : ∀ {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)} {m₁ m₂ : Mem 64},
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂ →
      (∀ o, 2304 ≤ o → o < 3456 → (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true) →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁ →
      ∃ f₁ f₂ m₁' m₂',
        interpFlat kissatModule f₁ ls₁ vs₁ tf m₁ = .ok (true, ()) m₁' ∧
        interpFlat kissatModule f₂ ls₂ vs₂ tf m₂ = .ok (true, ()) m₂' ∧
        Q_top (true, ()) m₁' ∧
        PostRel m₁' m₂') :
    ∀ (tf : TFlat [.bool])
      {ls_chk : List (List ZSLabelSpec)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)}
      {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)}
      {m₁ m₂ : Mem 64},
      ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ ls_d ls_chk →
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSKissatPreInitRel ρ₁ ρ₂ true m₁ m₂ →
      zsCheckPreArenas true ls_chk nv env tf = true →
      zsNoParseHdr tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁ →
      ZSPreRelocOk ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ tf m₁ m₂
  | .let_ op k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, hno, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dargs hargs
      obtain ⟨r₁, hev1, hwp_k⟩ := OpCode.eval?_of_wp op.code (vals dargs) hwp
      have hop1 : evalOp vs₁ op = some r₁ := by
        dsimp only [evalOp]; rw [evalArgs_of_denoteArgs hargs]; exact hev1
      dsimp only [zsCheckPreArenas] at hchk; peel1 hchk => vis hcop
      split at hchk
      · obtain ⟨r₂, hop2⟩ := zs_evalOp_some_i henv op hcop hop1
        obtain ⟨_, henv'⟩ := zsCheckOp_sound hvp henv op hcop hop1 hop2
        obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
          zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
            k hfr henv' hm hchk (by simp only [zsNoParseHdr] at hno; exact hno) hwp_k
        exact ⟨f1 + 1, f2 + 1, r, m1', m2', by dsimp only [interpFlat]; rw [hop1]; exact hr1,
          by dsimp only [interpFlat]; rw [hop2]; exact hr2, hq1, hpr⟩
      · cases hchk
  | .load t a k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, hno, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => da ha; rcases hwp with ⟨v₁, hl1, hwp_k⟩
      have ha1 := evalArg_of_denoteArg ha
      dsimp only [zsCheckPreArenas] at hchk; peel1 hchk => ai hai
      split at hchk
      · next hhl =>
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        obtain ⟨hav, _, _⟩ := zsArgInfo_sound henv hai ha1 ha2
        have hl2 := zs_preInit_load_scalar hvp hm hhl hav hl1
        have hrel : ZSValRel kissatZSCfg ρ₁ ρ₂ (.scal (zsLoadScalInfo t)) t v₁ v₁ := by
          refine ⟨rfl, ?_⟩
          cases t with
          | bits n =>
            by_cases h8 : n = 8
            · subst h8; exact ⟨Nat.zero_le _, by have := v₁.isLt; omega, Nat.one_dvd _⟩
            · by_cases h16 : n = 16
              · subst h16; exact ⟨Nat.zero_le _, by have := v₁.isLt; omega, Nat.one_dvd _⟩
              · by_cases h32 : n = 32
                · subst h32; exact ⟨Nat.zero_le _, by have := v₁.isLt; omega, Nat.one_dvd _⟩
                · unfold zsLoadScalInfo
                  split
                  · next heq => cases heq; exact absurd rfl h8
                  · next heq => cases heq; exact absurd rfl h16
                  · next heq => cases heq; exact absurd rfl h32
                  · trivial
          | bool | float _ | pair _ _ => trivial
        obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
          zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
            k hfr (ZSEnvRel.push_ofKind henv hrel) hm hchk
            (by simp only [zsNoParseHdr] at hno; exact hno) hwp_k
        exact ⟨f1 + 1, f2 + 1, r, m1', m2',
          by dsimp only [interpFlat]; rw [ha1]; dsimp only; rw [hl1]; exact hr1,
          by dsimp only [interpFlat]; rw [ha2]; dsimp only; rw [hl2]; exact hr2, hq1, hpr⟩
      · cases hchk
  | .store (t := t) v a k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, hno, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dv hv; peel1 hwp => da ha
      rcases hwp with ⟨hs1, hwp_k⟩
      have hv1 := evalArg_of_denoteArg hv; have ha1 := evalArg_of_denoteArg ha
      dsimp only [zsCheckPreArenas] at hchk; peel1 hchk => vi hvi; peel1 hchk => ai hai
      split at hchk
      · next hboth =>
        have hsc := (Bool.and_eq_true_iff.mp hboth).1
        have hhl := (Bool.and_eq_true_iff.mp hboth).2
        obtain ⟨v₂, hv2⟩ := zs_evalArg_some_i henv hvi hv1
        obtain ⟨a₂, ha2⟩ := zs_evalArg_some_i henv hai ha1
        obtain ⟨hvv, _, _⟩ := zsArgInfo_sound henv hvi hv1 hv2
        obtain ⟨hav, _, _⟩ := zsArgInfo_sound henv hai ha1 ha2
        have hveq : dv.val = v₂ := by
          cases hk : vi.kind <;> rw [hk] at hsc hvv
          · exact hvv.1
          all_goals cases hsc
        subst hveq
        obtain ⟨hs2, hm'⟩ := zs_preInit_store_scalar hvp hm hhl hav hs1
        obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
          zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
            k hfr henv hm' hchk (by simp only [zsNoParseHdr] at hno; exact hno) hwp_k
        obtain ⟨iv1, hiv1⟩ := hs1
        obtain ⟨iv2, hiv2⟩ := hs2
        exact ⟨f1 + 1, f2 + 1, r, m1', m2',
          by dsimp only [interpFlat]; rw [hv1, ha1]; dsimp only; rw [hiv1]; exact hr1,
          by dsimp only [interpFlat]; rw [hv2, ha2]; dsimp only; rw [hiv2]; exact hr2,
          hq1, hpr⟩
      · cases hchk
  | .call f bs args k hint, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, hno, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dargs hargs
      dsimp only [wp] at hwp; obtain ⟨P, E, hΓ, hP, hE⟩ := hwp
      have hΓ0 := zs_env_ofModule_zero_exit_i hΓ hE
      have ha1 := evalArgs_of_denoteArgs hargs
      simp only [zsNoParseHdr] at hno
      have hne_ph : f ≠ "kissat_parse_header" := by
        have h1 := (Bool.and_eq_true_iff.mp hno).1
        simpa [bne_iff_ne] using h1
      have hno_k : zsNoParseHdr k = true := (Bool.and_eq_true_iff.mp hno).2
      dsimp only [zsCheckPreArenas] at hchk
      cases hfd : (zsSigTableLookup zsInitSigs f).find? _ with
      | none => rw [hfd] at hchk; cases hchk
      | some sig =>
        rw [hfd] at hchk
        have hpred := List.find?_some hfd
        have hsub := (Bool.and_eq_true_iff.mp hpred).2
        obtain ⟨vargs2, ha2⟩ := zs_evalArgs_some_sub_i henv hsub ha1
        have hargs_rel := zsCheckArgSubtypes_sound hvp henv hsub ha1 ha2
        have hsig_eq : ∀ {fn : Fn} (hfn : fn ∈ kissatModule.fns) {as' bs' : List Ty},
            (fn.name, as', bs') ∈ kissatModule.sigs → as' = fn.as ∧ bs' = fn.rs := by
          intro fn hfn as' bs' hmem
          have hnd := (List.nodup_append.mp full_moduleOk.nodup).1
          have hfn_eq_name : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
              ∀ {f₁ f₂ : Fn}, f₁ ∈ fns → f₂ ∈ fns → f₁.name = f₂.name → f₁ = f₂ := by
            intro fns; induction fns with
            | nil => intro _ _ _ h1; cases h1
            | cons f0 rest ih =>
              intro hnd0 f₁ f₂ h1 h2 hnm
              rw [List.map_cons, List.nodup_cons] at hnd0
              rcases List.mem_cons.mp h1 with rfl | h1' <;>
                rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact False.elim (hnd0.1 (hnm ▸ List.mem_map_of_mem h2'))
              · exact False.elim (hnd0.1 (hnm.symm ▸ List.mem_map_of_mem h1'))
              · exact ih hnd0.2 h1' h2' hnm
          simp only [Module.sigs, List.mem_append, List.mem_map] at hmem
          rcases hmem with ⟨fn', hfn', hfe⟩ | ⟨_, hme, _⟩
          · have heq := hfn_eq_name hnd hfn' hfn (Prod.mk.inj hfe).1
            subst heq; exact ⟨(Prod.mk.inj (Prod.mk.inj hfe).2).1.symm,
              (Prod.mk.inj (Prod.mk.inj hfe).2).2.symm⟩
          · cases hme
        by_cases hia : f = "kissat_init_arenas"
        · subst hia
          simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true] at hchk
          rcases hchk with ⟨_, hk_post⟩
          let fnIa : Fn := ⟨"kissat_init_arenas", [i64, i64, i64, i64], [],
            Src.Internal.kissat_init_arenas_body⟩
          have hfnIa : fnIa ∈ kissatModule.fns := zs_fnInitArenas_mem_lit
          obtain ⟨has_eq, hrs_eq⟩ := hsig_eq hfnIa hΓ0.1
          subst has_eq; subst hrs_eq
          have hsig_ia : sig = zsKmkSig [zsKHdr, zsKHdr, zsKScal, zsKScal] [] := by
            have hm_in := List.mem_of_find?_eq_some hfd
            have hlu : zsSigTableLookup zsInitSigs "kissat_init_arenas" =
                [zsKmkSig [zsKHdr, zsKHdr, zsKScal, zsKScal] []] := by decide
            rw [hlu, List.mem_singleton] at hm_in; exact hm_in
          subst hsig_ia
          rcases h1d : vals dargs with ⟨hp₁, hp₁', max_v₁, adyn₁, ⟨⟩⟩
          rcases h2d : vargs2 with ⟨hp₂, hp₂', max_v₂, adyn₂, ⟨⟩⟩
          rw [h1d, h2d] at hargs_rel; rw [h1d] at hΓ0 ha1
          rw [h2d] at ha2
          obtain ⟨fc1, fc2, m₁a, m₂a, hd₁', hd₂', r₁, r₂, hrun1, hrun2, hp_a, hm1a, hm2a, h41_rel,
              hpre_a⟩ :=
            zs_preInit_init_arenas_step hvp hcarve₁ hcarve₂ hm hargs_rel hΓ0.2
          have hwp_k := hP () m₁a hp_a
          obtain ⟨m_fin, hq_fin, h41_pres⟩ := zs_postArenas_preserves_41ptrs hvp henv hk_post hwp_k
          have h41_bnd : ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
              ArrayFieldTag.ptr hd₁' a = ρ₁.base 2 + BitVec.ofNat 64 off := by
            intro a
            obtain ⟨off, hoff, hl_fin⟩ := hQ_ptrs m_fin hq_fin a
            rw [h41_pres a, zs_fullHdr_loadVal_arrSlot hm1a a] at hl_fin
            exact ⟨off, hoff, Option.some.inj hl_fin⟩
          have hm_rel_a : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁a m₂a :=
            zs_memRel_of_preInit_after_arenas hvp hpre_a hm1a hm2a h41_bnd h41_rel
          have hfull_a : ∀ o, 2304 ≤ o → o < 3456 →
              (m₁a.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true := by
            intro o ho1 ho2
            have hsub := zs_subMem_of_sep hm1a
            have hmem : ρ₁.base 1 + BitVec.ofNat 64 o ∈ hd₁'.toBytes.At (ρ₁.base 1 + 2304#64) := by
              rw [mem_At_iff, zs_fullHdr_toBytes_len hd₁']
              refine ⟨o - 2304, by omega, ?_⟩
              rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
                ← BitVec.ofNat_add]
              exact congrArg (ρ₁.base 1 + ·) (congrArg (BitVec.ofNat 64) (by omega))
            obtain ⟨b, hb⟩ :=
                Option.isSome_iff_exists.mp (Std.ExtHashMap.mem_iff_isSome_getElem?.mp hmem)
            rw [ExtHashMap.get?_eq_getElem?, hsub _ b hb]; rfl
          obtain ⟨fk1, fk2, m₁', m₂', hk1, hk2, hq_f, hpr_f⟩ :=
            hpost_run henv hm_rel_a hfull_a hk_post hwp_k
          have hlook : lookupFn kissatModule "kissat_init_arenas" [i64, i64, i64, i64] [] =
              some fnIa.body := lookupFn_of_mem full_moduleOk.nodup hfnIa
          let F1 := Nat.max fc1 fk1; let F2 := Nat.max fc2 fk2
          have hc1' : interpFlat kissatModule F1 []
              (pushTup (as := [i64, i64, i64, i64]) (hp₁, hp₁', max_v₁, adyn₁, ()) [])
              (reifyFunc fnIa.body) m₁ = .ok () m₁a := by
            dsimp only [interpFn, interpFunc] at hrun1; rw [← hrun1]
            exact interpFlat_mono (Nat.le_max_left fc1 fk1) (by rw [hrun1]; intro h; cases h)
          have hc2' : interpFlat kissatModule F2 []
              (pushTup (as := [i64, i64, i64, i64]) (hp₂, hp₂', max_v₂, adyn₂, ()) [])
              (reifyFunc fnIa.body) m₂ = .ok () m₂a := by
            dsimp only [interpFn, interpFunc] at hrun2; rw [← hrun2]
            exact interpFlat_mono (Nat.le_max_left fc2 fk2) (by rw [hrun2]; intro h; cases h)
          have hk1' : interpFlat kissatModule F1 ls₁ vs₁ k m₁a = .ok (true, ()) m₁' := by
            rw [← hk1]
            exact interpFlat_mono (Nat.le_max_right fc1 fk1) (by rw [hk1]; intro h; cases h)
          have hk2' : interpFlat kissatModule F2 ls₂ vs₂ k m₂a = .ok (true, ()) m₂' := by
            rw [← hk2]
            exact interpFlat_mono (Nat.le_max_right fc2 fk2) (by rw [hk2]; intro h; cases h)
          refine ⟨F1 + 1, F2 + 1, true, m₁', m₂', ?_, ?_, hq_f, fun _ => hpr_f⟩
          · dsimp only [interpFlat]; rw [ha1, hlook]; dsimp only; rw [hc1']; exact hk1'
          · dsimp only [interpFlat]; rw [ha2, hlook]; dsimp only; rw [hc2']; exact hk2'
        · -- One of the 4 pure scalar callees!
          simp only [beq_false_of_ne hia, beq_false_of_ne hne_ph, Bool.false_eq_true,
            ↓reduceIte] at hchk
          split at hchk
          · next hpur =>
            simp only [Bool.and_eq_true] at hchk
            rcases hchk with ⟨hbs_eq, hk_chk⟩
            obtain rfl : bs = [i64] := beq_iff_eq.mp hbs_eq
            have hpur_step : ∀ (as_fn : List Ty) (body : Func as_fn [i64])
                (hfn : (⟨f, as_fn, [i64], body⟩ : Fn) ∈ kissatModule.fns),
                sig = zsKpureScalSig as_fn.length 1 →
                (∀ xs, fullEnv f as_fn [i64] xs m₁ P (fun _ _ _ _ => False) →
                  fullEnv f as_fn [i64] xs ∅ (fun _ m' => m' = ∅) (fun _ _ _ _ => False)) →
                ZSPreRelocOk ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂
                  (.call f [i64] args k hint) m₁ m₂ := by
              intro as_fn body hfn hsig_p h0_of
              obtain ⟨has_eq, _⟩ := hsig_eq hfn hΓ0.1
              subst has_eq
              have hargs_eq : vals dargs = vargs2 := by
                subst hsig_p
                have hgen : ∀ (ts : List Ty) (xs₁ xs₂ : Tup Val ts),
                    ZSTupValRel kissatZSCfg ρ₁ ρ₂ (List.replicate ts.length zsKScal) ts xs₁ xs₂ →
                    xs₁ = xs₂ := by
                  intro ts; induction ts with
                  | nil => intro () () _; rfl
                  | cons t ts ih =>
                    intro ⟨a1, r1⟩ ⟨a2, r2⟩ ⟨ha, hr⟩
                    exact Prod.ext ha.1 (ih r1 r2 hr)
                exact hgen _ (vals dargs) vargs2 hargs_rel
              obtain ⟨fc1, fc2, ret, hrun1, hrun2, hp_r⟩ :=
                zs_pure_fn_reloc hfn (h0_of (vals dargs) hΓ0.2) hΓ0.2
              have hret_rel : ZSTupValRel kissatZSCfg ρ₁ ρ₂ sig.retKinds [i64] ret ret := by
                rw [hsig_p]; rcases ret with ⟨rv, ⟨⟩⟩; exact ⟨⟨rfl, trivial⟩, trivial⟩
              obtain ⟨fk1, fk2, r, m₁', m₂', hk1, hk2, hq_f, hpr_f⟩ :=
                zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
                  k hfr (ZSEnvRel.pushRKinds henv hret_rel) hm hk_chk hno_k (hP ret m₁ hp_r)
              have hlook : lookupFn kissatModule f _ [i64] = some body :=
                lookupFn_of_mem full_moduleOk.nodup hfn
              let F1 := Nat.max fc1 fk1; let F2 := Nat.max fc2 fk2
              have hc1' : interpFlat kissatModule F1 [] (pushTup (vals dargs) [])
                  (reifyFunc body) m₁ = .ok ret m₁ := by
                dsimp only [interpFn, interpFunc] at hrun1; rw [← hrun1]
                exact interpFlat_mono (Nat.le_max_left fc1 fk1) (by rw [hrun1]; intro h; cases h)
              have hc2' : interpFlat kissatModule F2 [] (pushTup vargs2 [])
                  (reifyFunc body) m₂ = .ok ret m₂ := by
                rw [← hargs_eq]; dsimp only [interpFn, interpFunc] at hrun2; rw [← hrun2]
                exact interpFlat_mono (Nat.le_max_left fc2 fk2) (by rw [hrun2]; intro h; cases h)
              have hk1' : interpFlat kissatModule F1 ls₁ (pushTup ret vs₁) k m₁ = .ok (r, ()) m₁' :=
                  by
                rw [← hk1]
                exact interpFlat_mono (Nat.le_max_right fc1 fk1) (by rw [hk1]; intro h; cases h)
              have hk2' : interpFlat kissatModule F2 ls₂ (pushTup ret vs₂) k m₂ = .ok (r, ()) m₂' :=
                  by
                rw [← hk2]
                exact interpFlat_mono (Nat.le_max_right fc2 fk2) (by rw [hk2]; intro h; cases h)
              refine ⟨F1 + 1, F2 + 1, r, m₁', m₂', ?_, ?_, hq_f, hpr_f⟩
              · dsimp only [interpFlat]; rw [ha1, hlook]; dsimp only; rw [hc1']; exact hk1'
              · dsimp only [interpFlat]; rw [ha2, hlook]; dsimp only; rw [hc2']; exact hk2'
            simp only [Bool.or_eq_true, beq_iff_eq] at hpur
            rcases hpur with ((rfl | rfl) | rfl) | rfl
            · have hfn : (⟨"kissat_fixed_bytes", [i64], [i64],
                  Src.Internal.kissat_fixed_bytes_body⟩ : Fn) ∈ kissatModule.fns := by
                have h : (⟨"kissat_fixed_bytes", [i64], [i64],
                    Src.Internal.kissat_fixed_bytes_body⟩ : Fn) ∈ Internal.fns :=
                  List.mem_of_getElem? (i := 2) rfl
                change _ ∈ kissatFns; unfold kissatFns; simp [h]
              have hsig_p : sig = zsKpureScalSig 1 1 := by
                have hm_in := List.mem_of_find?_eq_some hfd
                have hlu : zsSigTableLookup zsInitSigs "kissat_fixed_bytes" =
                    [zsKpureScalSig 1 1] := by decide
                rw [hlu, List.mem_singleton] at hm_in; exact hm_in
              exact hpur_step [i64] Src.Internal.kissat_fixed_bytes_body hfn hsig_p fun xs h1 =>
                zs_fullEnv_has_fixed_bytes _ _ _ _ ⟨(zs_fullEnv_extract (nm := "kissat_fixed_bytes")
                  (as := [i64]) (rs := [i64]) (S := kissatFixedBytesSpec)
                  (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) h1).1, rfl⟩
            · have hfn : (⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64],
                  Src.Internal.kissat_calc_max_vars_body⟩ : Fn) ∈ kissatModule.fns := by
                have h : (⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64],
                    Src.Internal.kissat_calc_max_vars_body⟩ : Fn) ∈ Internal.fns :=
                  List.mem_of_getElem? (i := 5) rfl
                change _ ∈ kissatFns; unfold kissatFns; simp [h]
              have hsig_p : sig = zsKpureScalSig 4 1 := by
                have hm_in := List.mem_of_find?_eq_some hfd
                have hlu : zsSigTableLookup zsInitSigs "kissat_calc_max_vars" =
                    [zsKpureScalSig 4 1] := by decide
                rw [hlu, List.mem_singleton] at hm_in; exact hm_in
              exact hpur_step [i64, i64, i64,
                i64] Src.Internal.kissat_calc_max_vars_body hfn hsig_p fun xs h1 => by
                have hsp := zs_fullEnv_extract (nm := "kissat_calc_max_vars")
                  (as := [i64, i64, i64, i64]) (rs := [i64]) (S := kissatCalcMaxVarsSpec)
                  (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) h1
                exact zs_fullEnv_has_calc_max_vars _ _ _ _
                  ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, fun _ _ _ _ => rfl⟩
            · have hfn : (⟨"kissat_calc_extend_cap", [i64], [i64],
                  Src.Internal.kissat_calc_extend_cap_body⟩ : Fn) ∈ kissatModule.fns := by
                have h : (⟨"kissat_calc_extend_cap", [i64], [i64],
                    Src.Internal.kissat_calc_extend_cap_body⟩ : Fn) ∈ Internal.fns :=
                  List.mem_of_getElem? (i := 6) rfl
                change _ ∈ kissatFns; unfold kissatFns; simp [h]
              have hsig_p : sig = zsKpureScalSig 1 1 := by
                have hm_in := List.mem_of_find?_eq_some hfd
                have hlu : zsSigTableLookup zsInitSigs "kissat_calc_extend_cap" =
                    [zsKpureScalSig 1 1] := by decide
                rw [hlu, List.mem_singleton] at hm_in; exact hm_in
              exact hpur_step [i64] Src.Internal.kissat_calc_extend_cap_body hfn hsig_p fun xs _ =>
                zs_fullEnv_has_calc_extend_cap _ _ _ _ fun _ _ _ _ => rfl
            · have hfn : (⟨"kissat_calc_scratch_cap", [i64], [i64],
                  Src.Internal.kissat_calc_scratch_cap_body⟩ : Fn) ∈ kissatModule.fns := by
                have h : (⟨"kissat_calc_scratch_cap", [i64], [i64],
                    Src.Internal.kissat_calc_scratch_cap_body⟩ : Fn) ∈ Internal.fns :=
                  List.mem_of_getElem? (i := 7) rfl
                change _ ∈ kissatFns; unfold kissatFns; simp [h]
              have hsig_p : sig = zsKpureScalSig 1 1 := by
                have hm_in := List.mem_of_find?_eq_some hfd
                have hlu : zsSigTableLookup zsInitSigs "kissat_calc_scratch_cap" =
                    [zsKpureScalSig 1 1] := by decide
                rw [hlu, List.mem_singleton] at hm_in; exact hm_in
              exact hpur_step [i64] Src.Internal.kissat_calc_scratch_cap_body hfn hsig_p fun xs _ =>
                zs_fullEnv_has_calc_scratch_cap _ _ _ _ fun _ _ _ _ => rfl
          · cases hchk
  | .jnz c t e, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, hno, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => dc hc; dsimp only [wp] at hwp
      have hc1 := evalArg_of_denoteArg hc
      dsimp only [zsCheckPreArenas] at hchk; peel1 hchk => ci hci
      simp only [Bool.and_eq_true] at hchk; rcases hchk with ⟨⟨hsc, hct⟩, hce⟩
      simp only [zsNoParseHdr, Bool.and_eq_true] at hno
      obtain ⟨b₂, hc2⟩ := zs_evalArg_some_i henv hci hc1
      obtain ⟨hcv, hcb, _⟩ := zsArgInfo_sound henv hci hc1 hc2
      have hb_eq : dc.val = b₂ := by
        cases hk : ci.kind <;> rw [hk] at hsc hcv
        · exact hcv.1
        all_goals cases hsc
      subst hb_eq
      obtain ⟨ht_refs, hf_refs, _⟩ := hcb rfl
      simp only [cast_eq] at ht_refs hf_refs
      cases hb_b : dc.val with
      | true =>
        obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
          zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
            t hfr (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.trueRefs env henv (ht_refs hb_b))
            hm hct hno.1 (hwp.1 hb_b)
        exact ⟨f1 + 1, f2 + 1, r, m1', m2',
          by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
          by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hpr⟩
      | false =>
        obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
          zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
            e hfr (ZSEnvRel.applyBranchRefs hvp.valid₁ ci.falseRefs env henv (hf_refs hb_b))
            hm hce hno.2 (hwp.2 hb_b)
        exact ⟨f1 + 1, f2 + 1, r, m1', m2',
          by dsimp only [interpFlat]; rw [hc1, hb_b]; exact hr1,
          by dsimp only [interpFlat]; rw [hc2, hb_b]; exact hr2, hq1, hpr⟩
  | .jump (ts := ts) j args, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, _, hwp => by
      dsimp only [denote] at hwp; peel1 hwp => j' hj'; peel1 hwp => dargs hargs
      have ha1 := evalArgs_of_denoteArgs hargs
      dsimp only [zsCheckPreArenas] at hchk; peel1 hchk => p hlk
      rcases p with ⟨ts', ks⟩; simp only [Bool.and_eq_true] at hchk
      obtain rfl : ts = ts' := Ty.listBeq_iff_eq.mp hchk.1
      obtain ⟨b, vs_t₁, vs_t₂, ls_t₁, ls_t₂, hlb1, hlb2, hstep⟩ := hfr.lookup hlk hj'
      obtain ⟨vargs2, ha2⟩ := zs_evalArgs_some_sub_i henv hchk.2 ha1
      have hrel := zsCheckArgSubtypes_sound hvp henv hchk.2 ha1 ha2
      obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
          hstep (vals dargs) vargs2 m₁ m₂ hwp hrel hm
      exact ⟨f1 + 1, f2 + 1, r, m1', m2',
        by dsimp only [interpFlat]; rw [ha1, hlb1]; dsimp only
           cases hdec : listTyDecEq ts ts with
           | isFalse hne => exact absurd rfl hne
           | isTrue _ => exact hr1,
        by dsimp only [interpFlat]; rw [ha2, hlb2]; dsimp only
           cases hdec : listTyDecEq ts ts with
           | isFalse hne => exact absurd rfl hne
           | isTrue _ => exact hr2, hq1, hpr⟩
  | .ret vs, _, _, _, _, _, _, _, _, m₁, m₂, _, _, _, hchk, _, hwp => by
      dsimp only [zsCheckPreArenas] at hchk
      rcases vs with ⟨v, ⟨⟩⟩
      cases v with
      | var _ => cases hchk
      | imm b =>
        cases b with
        | true => cases hchk
        | false => exact ⟨1, 1, false, m₁, m₂, rfl, rfl, hwp, fun h => by cases h⟩
  | .group (sig := bsig) bodies k, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, m₁, m₂,
      hfr, henv, hm, hchk, hno, hwp => by
      dsimp only [zsCheckPreArenas] at hchk; peel1 hchk => frame hpush
      simp only [Bool.and_eq_true] at hchk; rcases hchk with ⟨hb_chk, hk_chk⟩
      simp only [zsNoParseHdr, Bool.and_eq_true] at hno
      dsimp only [denote, wp] at hwp
      let ls₁' : List (GroupFrame [.bool]) := ⟨pushTBlocks bodies [], vs₁⟩ :: ls₁
      let ls₂' : List (GroupFrame [.bool]) := ⟨pushTBlocks bodies [], vs₂⟩ :: ls₂
      let js := zsPreJs ρ₁ ρ₂ Q_top PostRel ls₁' ls₂' vs₁ vs₂ bodies
      let ls_d' := pushTup js ls_d
      have hfr' : ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel ls₁' ls₂' ls_d' (frame :: ls_chk) := by
        have hpush_app : ls_d' = pushTup js [] ++ ls_d := pushTup_append js ls_d
        rw [hpush_app]
        exact .cons (zsPreEntriesRel_ofTBlocks ls₁' ls₂' vs₁ vs₂ bodies hpush) hfr
      have hcl := zs_afterPh_blocks_closed hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
        bodies hfr' henv hb_chk hno.1
      obtain ⟨f1, f2, r, m1', m2', hr1, hr2, hq1, hpr⟩ :=
        zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
          k hfr' henv hm hk_chk hno.2 (hwp js hcl)
      exact ⟨f1 + 1, f2 + 1, r, m1', m2',
        by dsimp only [interpFlat]; exact hr1,
        by dsimp only [interpFlat]; exact hr2, hq1, hpr⟩
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _
  | .exit _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _
  | .roAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _
  | .callTable _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _
  | .callInd _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _
  | .stackalloc _ _ _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _ => by cases hchk

theorem zs_afterPh_blocks_closed
    {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64) (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64)
    {Q_top : Post [.bool]}
    (hQ_ptrs : ∀ m', Q_top (true, ()) m' → ∀ a : ArrayFieldTag, ∃ off ≤ ρ₁.size 2,
      loadVal m' i64 (ρ₁.base 1 + 2304#64 + BitVec.ofNat 64 (8 * zsArrayFieldSlot a)) =
        some (ρ₁.base 2 + BitVec.ofNat 64 off))
    {PostRel : Mem 64 → Mem 64 → Prop}
    (hpost_run : ∀ {tf : TFlat [.bool]} {nv : Nat} {env : Trie ZSVarInfo}
      {vs₁ vs₂ : List ((t : Ty) × Val t)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)} {m₁ m₂ : Mem 64},
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂ →
      (∀ o, 2304 ≤ o → o < 3456 → (m₁.get? (ρ₁.base 1 + BitVec.ofNat 64 o)).isSome = true) →
      zsCheckPostArenas nv env tf = true →
      wp (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denote Val Cont tf vs₁ ls_d) m₁ →
      ∃ f₁ f₂ m₁' m₂',
        interpFlat kissatModule f₁ ls₁ vs₁ tf m₁ = .ok (true, ()) m₁' ∧
        interpFlat kissatModule f₂ ls₂ vs₂ tf m₂ = .ok (true, ()) m₂' ∧
        Q_top (true, ()) m₁' ∧
        PostRel m₁' m₂') :
    ∀ {bsig : List (List Ty)} (bodies : TBlocks [.bool] bsig)
      {ls_chk : List (List ZSLabelSpec)} {ls₁ ls₂ : List (GroupFrame [.bool])}
      {ls_d : List ((ts : List Ty) × Cont ts)}
      {nv : Nat} {env : Trie ZSVarInfo} {vs₁ vs₂ : List ((t : Ty) × Val t)},
      ZSPreFramesRel ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ ls_d ls_chk →
      ZSEnvRel kissatZSCfg ρ₁ ρ₂ nv env vs₁ vs₂ →
      zsCheckPreBlocks true ls_chk nv env bodies = true →
      zsNoParseHdrBlocks bodies = true →
      Closed (Env.ofModule kissatModule fullEnv) Q_top (fun _ _ _ _ => False)
        (denoteB Val Cont bodies vs₁ ls_d)
        (zsPreJs ρ₁ ρ₂ Q_top PostRel ls₁ ls₂ vs₁ vs₂ bodies)
  | [], .nil, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | ts :: _, .cons b bs, ls_chk, ls₁, ls₂, ls_d, nv, env, vs₁, vs₂, hfr, henv, hb, hno => by
      simp only [zsCheckPreBlocks, Bool.and_eq_true] at hb
      simp only [zsNoParseHdrBlocks, Bool.and_eq_true] at hno
      dsimp only [Closed, denoteB, zsPreJs]
      refine ⟨fun xs₁ m₁ hwp_b xs₂ m₂ hargs hm => ?_,
        zs_afterPh_blocks_closed hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run bs hfr henv hb.2 hno.2⟩
      exact zs_afterPh_lockstep hvp hcarve₁ hcarve₂ hQ_ptrs hpost_run
        b hfr (ZSEnvRel.pushRKinds henv hargs) hm hb.1 hno.1 hwp_b
end

end

#assert_std3 zs_preInit_load_scalar
#assert_std3 zs_mem_extract_fullHdr
#assert_std3 zs_fullHdr_replace_preInit
#assert_std3 zsNoParseHdr
#assert_std3 zsNoParseHdrBlocks
#assert_std3 ZSPreRelocOk
#assert_std3 zsPreCont
#assert_std3 zsPreJs
#assert_std3 ZSPreEntriesRel
#assert_std3 ZSPreFramesRel
#assert_std3 zs_afterPh_lockstep
#assert_std3 zs_afterPh_blocks_closed

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitExec
