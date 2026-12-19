/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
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
# Zero-Slack Kissat Placements, `ArrSet` Relocation & `InitStateHdrOk` Bounds
(`SingleFile/UnivNativeBinSlabIndepKissatInitBase`)

100% arch-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0` `maxHeartbeats`):
1. `kissatModule_opsDet`, `kissatModule_noStackAlloc`, `zsKissatPlacement`,
   `zsKissatCanonPlacement`, `zsKissatWorkScalEq`, `zs_memRel_kissat_self_eq`.
2. `kissat_solve_bytes_lt3456_eq`: zero-slack 8B-aligned short-buffer early return (`wlen < 3456`).
3. `fullEnv` extractors, `zs_reloc_hdr_arrSet` (universal `FullHdr ⋆ ArrSet` relocation via
   `zsShiftRegMem` + topological barrier), `zs_pure_fn_reloc`, `zs_initStateHdrOk_ptrs_bounded`.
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
    throwError "UnivNativeBinSlabIndepKissatInitBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase

open _root_.Std _root_.Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepLockstep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBoundary
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCfg
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck01
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatCheck12
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatAll

public section

/-! ## 1. `kissatModule` Determinism, Placements, & `zsKissatWorkScalEq` -/

theorem kissatModule_opsDet : kissatModule.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun fn hfn => full_moduleOk.wf_mem hfn) (by t_kernel_rfl)

instance kissatModule_noStackAlloc : ModuleNoStackAlloc kissatModule :=
  ModuleNoStackAlloc.of_opsDet kissatModule_opsDet

/-- Zero-slack 3-region Kissat placement for contiguous `(inPtr, inLen)` and `(workPtr, wlen)`
(`3456 ≤ wlen`). -/
@[expose] def zsKissatPlacement (inPtr workPtr : BitVec 64) (inLen wlen : Nat) : Placement where
  base := fun r => if r == 0 then inPtr else if r == 1 then workPtr else workPtr + 3456#64
  size := fun r => if r == 0 then inLen else if r == 1 then 3456 else wlen - 3456

/-- Fixed canonical anchor placement (`R0 = 2^40`, `R1 = 2^41`, `R2 = 2^41 + 3456`) with `2^40`
unmapped guard bands around `R0` and above `R2`. -/
@[expose] def zsKissatCanonPlacement (inLen wlen : Nat) : Placement :=
  zsKissatPlacement (BitVec.ofNat 64 (2 ^ 40)) (BitVec.ofNat 64 (2 ^ 41)) inLen wlen

/-- Zero-slack buffer fit + pairwise disjointness for Kissat (`inPtr`, `workPtr`). -/
structure ZSKissatBufsOk (inPtr workPtr : BitVec 64) (inLen wlen : Nat) : Prop where
  in_ne0 : inPtr ≠ 0#64
  work_ne0 : workPtr ≠ 0#64
  work_al8 : workPtr.toNat % 8 = 0
  in_fit : inPtr.toNat + inLen < 2 ^ 64
  work_fit : workPtr.toNat + wlen < 2 ^ 64
  total_le : inLen + wlen ≤ qbe3MaxBytes
  disj : ∀ (i j : Nat), i < inLen → j < wlen →
    inPtr + BitVec.ofNat 64 i ≠ workPtr + BitVec.ofNat 64 j

theorem zsValidPlacement_kissat {inPtr workPtr : BitVec 64} {inLen wlen : Nat}
    (hb : ZSKissatBufsOk inPtr workPtr inLen wlen) (hw : 3456 ≤ wlen) :
    ZSValidPlacement kissatZSCfg (zsKissatPlacement inPtr workPtr inLen wlen) where
  nonnull := by
    intro r hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · exact hb.in_ne0
    · exact hb.work_ne0
    · change workPtr + 3456#64 ≠ 0#64
      intro h0
      have hnat := congrArg BitVec.toNat h0
      have h3456 : (3456#64 : BitVec 64).toNat = 3456 := rfl
      rw [BitVec.toNat_add, h3456, Nat.mod_eq_of_lt (by have := hb.work_fit; omega)] at hnat
      simp at hnat
  aligned := by
    intro r hr hal
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · cases hal
    · exact hb.work_al8
    · change (workPtr + 3456#64).toNat % 8 = 0
      have h3456 : (3456#64 : BitVec 64).toNat = 3456 := rfl
      have hwf := hb.work_fit
      have hal8 := hb.work_al8
      have hlt : workPtr.toNat + 3456 < 2 ^ 64 := by omega
      have hnat : (workPtr + 3456#64).toNat = workPtr.toNat + 3456 := by
        rw [BitVec.toNat_add, h3456, Nat.mod_eq_of_lt hlt]
      rw [hnat]; omega
  structSize := by
    intro r hr sd hsd
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · cases hsd
    · cases hsd; exact Nat.le_refl 3456
    · cases hsd
  fits := by
    intro r hr
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
    rcases hr3 with rfl | rfl | rfl
    · exact hb.in_fit
    · change workPtr.toNat + 3456 < 2 ^ 64; have := hb.work_fit; omega
    · change (workPtr + 3456#64).toNat + (wlen - 3456) < 2 ^ 64
      have h3456 : (3456#64 : BitVec 64).toNat = 3456 := rfl
      rw [BitVec.toNat_add, h3456, Nat.mod_eq_of_lt (by have := hb.work_fit; omega)]
      have := hb.work_fit; omega
  totalSize := by
    change inLen + (3456 + ((wlen - 3456) + 0)) ≤ qbe3MaxBytes
    have := hb.total_le; omega
  disjoint := by
    intro r₁ hr₁ r₂ hr₂ hne p hp1 hp2
    have hr1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by change r₁ < 3 at hr₁; omega
    have hr2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by change r₂ < 3 at hr₂; omega
    rcases hp1 with ⟨o1, ho1, rfl⟩; rcases hp2 with ⟨o2, ho2, heq⟩
    have hadd3456 : ∀ o, workPtr + 3456#64 + BitVec.ofNat 64 o =
        workPtr + BitVec.ofNat 64 (3456 + o) := fun o => by
      rw [show (3456#64 : BitVec 64) = BitVec.ofNat 64 3456 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl
    · exact hne rfl
    · exact hb.disj o1 o2 ho1 (by change o2 < 3456 at ho2; omega) heq
    · change inPtr + BitVec.ofNat 64 o1 = workPtr + 3456#64 + BitVec.ofNat 64 o2 at heq
      rw [hadd3456] at heq
      exact hb.disj o1 (3456 + o2) ho1 (by change o2 < wlen - 3456 at ho2; omega) heq
    · exact hb.disj o2 o1 ho2 (by change o1 < 3456 at ho1; omega) heq.symm
    · exact hne rfl
    · change workPtr + BitVec.ofNat 64 o1 = workPtr + 3456#64 + BitVec.ofNat 64 o2 at heq
      rw [hadd3456] at heq
      have hnat := congrArg BitVec.toNat heq; have hwf := hb.work_fit
      change o1 < 3456 at ho1; change o2 < wlen - 3456 at ho2
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    · change workPtr + 3456#64 + BitVec.ofNat 64 o1 = inPtr + BitVec.ofNat 64 o2 at heq
      rw [hadd3456] at heq
      exact hb.disj o2 (3456 + o1) ho2 (by change o1 < wlen - 3456 at ho1; omega) heq.symm
    · change workPtr + 3456#64 + BitVec.ofNat 64 o1 = workPtr + BitVec.ofNat 64 o2 at heq
      rw [hadd3456] at heq
      have hnat := congrArg BitVec.toNat heq; have hwf := hb.work_fit
      change o1 < wlen - 3456 at ho1; change o2 < 3456 at ho2
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    · exact hne rfl

theorem zsKissatCanon_bufsOk {inLen wlen : Nat} (htot : inLen + wlen ≤ qbe3MaxBytes) :
    ZSKissatBufsOk (BitVec.ofNat 64 (2 ^ 40)) (BitVec.ofNat 64 (2 ^ 41)) inLen wlen where
  in_ne0 := by decide
  work_ne0 := by decide
  work_al8 := by decide
  in_fit := by
    have h40 : (BitVec.ofNat 64 (2 ^ 40)).toNat = 2 ^ 40 := by decide
    dsimp only [qbe3MaxBytes] at htot; rw [h40]; omega
  work_fit := by
    have h41 : (BitVec.ofNat 64 (2 ^ 41)).toNat = 2 ^ 41 := by decide
    dsimp only [qbe3MaxBytes] at htot; rw [h41]; omega
  total_le := htot
  disj := by
    intro i j hi hj heq
    have hnat := congrArg BitVec.toNat heq
    have h40 : (BitVec.ofNat 64 (2 ^ 40)).toNat = 2 ^ 40 := by decide
    have h41 : (BitVec.ofNat 64 (2 ^ 41)).toNat = 2 ^ 41 := by decide
    dsimp only [qbe3MaxBytes] at htot
    rw [BitVec.toNat_add, BitVec.toNat_add, h40, h41, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega

theorem zsValidPlacement_kissatCanon {inLen wlen : Nat}
    (htot : inLen + wlen ≤ qbe3MaxBytes) (hw : 3456 ≤ wlen) :
    ZSValidPlacement kissatZSCfg (zsKissatCanonPlacement inLen wlen) :=
  zsValidPlacement_kissat (zsKissatCanon_bufsOk htot) hw

theorem zsKissatCanon_gap0_fwd {inLen wlen : Nat}
    (htot : inLen + wlen ≤ qbe3MaxBytes) (hw : 3456 ≤ wlen) :
    let ρ := zsKissatCanonPlacement inLen wlen
    ¬ zsInDom kissatZSCfg ρ (ρ.base 0 + BitVec.ofNat 64 (ρ.size 0)) := by
  intro ρ ⟨r, hr, o, ho, heq⟩
  have hnat := congrArg BitVec.toNat heq
  have hV := zsValidPlacement_kissatCanon htot hw
  rw [hV.add_ofNat_toNat (by decide) (Nat.le_refl _),
    hV.add_ofNat_toNat hr (Nat.le_of_lt ho)] at hnat
  have h40 : (BitVec.ofNat 64 (2 ^ 40)).toNat = 2 ^ 40 := by decide
  have h41 : (BitVec.ofNat 64 (2 ^ 41)).toNat = 2 ^ 41 := by decide
  have h41b : (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat = 2 ^ 41 + 3456 := by decide
  dsimp only [qbe3MaxBytes] at htot
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · change (BitVec.ofNat 64 (2 ^ 40)).toNat + inLen = (BitVec.ofNat 64 (2 ^ 40)).toNat + o at hnat
    change o < inLen at ho; rw [h40] at hnat; omega
  · change (BitVec.ofNat 64 (2 ^ 40)).toNat + inLen = (BitVec.ofNat 64 (2 ^ 41)).toNat + o at hnat
    rw [h40, h41] at hnat; omega
  · change (BitVec.ofNat 64 (2 ^ 40)).toNat + inLen =
      (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat + o at hnat
    rw [h40, h41b] at hnat; omega

theorem zsKissatCanon_gap0_bwd {inLen wlen : Nat}
    (htot : inLen + wlen ≤ qbe3MaxBytes) (hw : 3456 ≤ wlen) :
    let ρ := zsKissatCanonPlacement inLen wlen
    ¬ zsInDom kissatZSCfg ρ (ρ.base 0 - 1#64) := by
  intro ρ ⟨r, hr, o, ho, heq⟩
  have hnat := congrArg BitVec.toNat heq
  have hV := zsValidPlacement_kissatCanon htot hw
  rw [hV.add_ofNat_toNat hr (Nat.le_of_lt ho)] at hnat
  have hL : (BitVec.ofNat 64 (2 ^ 40) - 1#64).toNat = 2 ^ 40 - 1 := by decide
  change (BitVec.ofNat 64 (2 ^ 40) - 1#64).toNat = _ at hnat
  rw [hL] at hnat
  have h40 : (BitVec.ofNat 64 (2 ^ 40)).toNat = 2 ^ 40 := by decide
  have h41 : (BitVec.ofNat 64 (2 ^ 41)).toNat = 2 ^ 41 := by decide
  have h41b : (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat = 2 ^ 41 + 3456 := by decide
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · change 2 ^ 40 - 1 = (BitVec.ofNat 64 (2 ^ 40)).toNat + o at hnat; rw [h40] at hnat; omega
  · change 2 ^ 40 - 1 = (BitVec.ofNat 64 (2 ^ 41)).toNat + o at hnat; rw [h41] at hnat; omega
  · change 2 ^ 40 - 1 = (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat + o at hnat
    rw [h41b] at hnat; omega

theorem zsKissatCanon_gap2_fwd {inLen wlen : Nat}
    (htot : inLen + wlen ≤ qbe3MaxBytes) (hw : 3456 ≤ wlen) :
    let ρ := zsKissatCanonPlacement inLen wlen
    ¬ zsInDom kissatZSCfg ρ (ρ.base 2 + BitVec.ofNat 64 (ρ.size 2)) := by
  intro ρ ⟨r, hr, o, ho, heq⟩
  have hnat := congrArg BitVec.toNat heq
  have hV := zsValidPlacement_kissatCanon htot hw
  rw [hV.add_ofNat_toNat (by decide) (Nat.le_refl _),
    hV.add_ofNat_toNat hr (Nat.le_of_lt ho)] at hnat
  have h40 : (BitVec.ofNat 64 (2 ^ 40)).toNat = 2 ^ 40 := by decide
  have h41 : (BitVec.ofNat 64 (2 ^ 41)).toNat = 2 ^ 41 := by decide
  have h41b : (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat = 2 ^ 41 + 3456 := by decide
  dsimp only [qbe3MaxBytes] at htot
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · change (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat + (wlen - 3456) =
      (BitVec.ofNat 64 (2 ^ 40)).toNat + o at hnat
    change o < inLen at ho; rw [h41b, h40] at hnat; omega
  · change (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat + (wlen - 3456) =
      (BitVec.ofNat 64 (2 ^ 41)).toNat + o at hnat
    change o < 3456 at ho; rw [h41b, h41] at hnat; omega
  · change (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat + (wlen - 3456) =
      (BitVec.ofNat 64 (2 ^ 41) + 3456#64).toNat + o at hnat
    change o < wlen - 3456 at ho; rw [h41b] at hnat; omega

/-- Scalar agreement on Kissat workspaces (`[3456..wlen)` and the `102` scalar `FullHdr` slots
in `[2304..3456)`), ignoring `[0..2304)` (Bitblast's `BVHdr` overlay) and the `42` pointer slots
of `FullHdr` (CEC's Kitten-reused `sat_buf`). -/
@[expose] def zsKissatWorkScalEq (w₁ w₂ : List UInt8) : Prop :=
  w₁.length = w₂.length ∧
  (∀ i, 3456 ≤ i → i < w₁.length → w₁[i]? = w₂[i]?) ∧
  (∀ i, 2304 ≤ i → i < 3456 → kissatZSCfg.isScalarByte 1 i = true → w₁[i]? = w₂[i]?)

theorem zsKissatWorkScalEq.refl (w : List UInt8) : zsKissatWorkScalEq w w :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem zsKissatWorkScalEq.symm {w₁ w₂ : List UInt8} (h : zsKissatWorkScalEq w₁ w₂) :
    zsKissatWorkScalEq w₂ w₁ :=
  ⟨h.1.symm, fun i h1 h2 => (h.2.1 i h1 (h.1.symm ▸ h2)).symm,
    fun i h1 h2 hs => (h.2.2 i h1 h2 hs).symm⟩

theorem zsKissatWorkScalEq.trans {w₁ w₂ w₃ : List UInt8}
    (h1 : zsKissatWorkScalEq w₁ w₂) (h2 : zsKissatWorkScalEq w₂ w₃) :
    zsKissatWorkScalEq w₁ w₃ :=
  ⟨h1.1.trans h2.1, fun i ha hb => (h1.2.1 i ha hb).trans (h2.2.1 i ha (h1.1 ▸ hb)),
    fun i ha hb hs => (h1.2.2 i ha hb hs).trans (h2.2.2 i ha hb hs)⟩

theorem zsValRel_self_eq {cfg : ZSCfg} {ρ : Placement} {k : ZSRKind} {t : Ty} {v₁ v₂ : Val t}
    (h : ZSValRel cfg ρ ρ k t v₁ v₂) : v₁ = v₂ := by
  have hd0 : ∀ r, ρ.delta ρ r = 0#64 := fun r => by simp [Placement.delta]
  cases k with
  | scal _ => exact h.1
  | ptr r bnd =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64
        cases bnd with
        | unbnd => rcases h with ⟨_, heq⟩; rw [hd0, BitVec.add_zero] at heq; exact heq.symm
        | bnd _ => rcases h with ⟨_, _, _, _, rfl, rfl⟩; rfl
        | strictInReg => rcases h with ⟨_, _, _, rfl, rfl⟩; rfl
        | room _ => rcases h with ⟨_, _, _, rfl, rfl⟩; rfl
        | tail _ _ => rcases h with ⟨_, _, _, _, _, rfl, rfl⟩; rfl
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h
  | hdr r _ _ _ =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨_, _, _, _, _, _, rfl, rfl⟩; rfl
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h
  | optPtr r =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩⟩ <;> rfl
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h
  | optHdr r _ =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨_, ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ <;> rfl
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h
  | optPtrOff r =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64
        rcases h with ⟨_, heq | heq⟩
        · exact heq
        · rw [hd0, BitVec.add_zero] at heq; exact heq.symm
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h
  | shiftedBase r _ =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨_, _, _, rfl, rfl⟩; rfl
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h
  | wrapLimit r =>
    cases t with
    | bits n =>
      by_cases h64 : n = 64
      · subst h64; rcases h with ⟨_, rfl, rfl⟩; rfl
      · unfold ZSValRel at h; simp [h64] at h
    | bool | float _ | pair _ _ => exact False.elim h

theorem zsTupValRel_self_eq {cfg : ZSCfg} {ρ : Placement} :
    ∀ {ks : List ZSRKind} {ts : List Ty} {xs₁ xs₂ : Tup Val ts},
      ZSTupValRel cfg ρ ρ ks ts xs₁ xs₂ → xs₁ = xs₂
  | [], [], (), (), _ => rfl
  | _ :: _, _ :: _, (_, _), (_, _), ⟨h1, h2⟩ =>
      Prod.ext (zsValRel_self_eq h1) (zsTupValRel_self_eq h2)
  | [], _ :: _, _, _, h => False.elim h
  | _ :: _, [], _, _, h => False.elim h

/-- `ZSMemRel kissatZSCfg ρ ρ m₁ m₂` at the SAME placement `ρ` implies literal equality `m₁ = m₂`
whenever `FullHdr` (`[2304..3456)`) is mapped in `m₁`. -/
theorem zs_memRel_kissat_self_eq {ρ : Placement} (hV : ZSValidPlacement kissatZSCfg ρ)
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ ρ m₁ m₂)
    (hfull : ∀ o, 2304 ≤ o → o < 3456 →
      (m₁.get? (ρ.base 1 + BitVec.ofNat 64 o)).isSome = true) :
    m₁ = m₂ := by
  apply Std.ExtHashMap.ext_getElem?; intro p
  rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]
  by_cases hdom : zsInDom kissatZSCfg ρ p
  · obtain ⟨r, hr, off, hoff, rfl⟩ := hdom
    by_cases hsc : kissatZSCfg.isScalarByte r off = true
    · exact hm.scalarBytes r hr off hoff hsc
    · have hr1 : r = 1 := by
        have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
        rcases hr3 with rfl | rfl | rfl
        · exfalso; exact hsc rfl
        · rfl
        · exfalso; exact hsc rfl
      subst hr1
      have hsd : kissatZSCfg.struct? 1 = some fullM6HdrDesc := rfl
      have hq : off < 3456 := by
        by_cases hlt : off < 3456
        · exact hlt
        · exfalso; apply hsc
          unfold ZSCfg.isScalarByte ZSStructDesc.isScalarByte
          rw [hsd]; dsimp only [fullM6HdrDesc]; simp [hlt]
      have hq_ne : fullM6HdrDesc.slotKind (off / 8) ≠ .scal := by
        intro heq; apply hsc
        unfold ZSCfg.isScalarByte ZSStructDesc.isScalarByte ZSStructDesc.isPureScalarSlot
        rw [hsd]; simp only [show off < fullM6HdrDesc.size from hq, ↓reduceIte, heq]
      have hge2304 : 2304 ≤ off := by
        by_cases hlt : off < 2304
        · exfalso; apply hq_ne
          have hqlt : off / 8 < 288 := by omega
          unfold fullM6HdrDesc ZSStructDesc.slotKind
          have hbd : 8 * (off / 8) + 8 ≤ 3456 := by omega
          simp only [hbd, ↓reduceIte]
          have hnone : fullM6HdrPtrCells.find? (off / 8) = none := by
            have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat), k < 288 →
                t.find? k = none →
                (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k = none := by
              intro qs; induction qs with
              | nil => intro t k _ ht; exact ht
              | cons q qs ih =>
                intro t k hk ht; simp only [List.foldl_cons]
                exact ih _ k hk (by rw [Trie.find?_insert_ne _ _ (by omega)]; exact ht)
            exact hfind zsFullHdrDataPtrQs (Trie.empty.insert 290 (.ptr 0 true)) (off / 8) hqlt
              (by rw [Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty])
          rw [hnone]; rfl
        · omega
      have hsz1 : 3456 ≤ ρ.size 1 := hV.structSize 1 (by decide) fullM6HdrDesc hsd
      have hall1 : (m₁.loadBytes (ρ.base 1 + BitVec.ofNat 64 (8 * (off / 8))) 8).isSome = true := by
        rw [zs_loadBytes_isSome_iff]; intro k hk
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hfull (8 * (off / 8) + k) (by omega) (by omega)
      have hall2 : (m₂.loadBytes (ρ.base 1 + BitVec.ofNat 64 (8 * (off / 8))) 8).isSome = true := by
        rw [zs_loadBytes_isSome_iff]; intro k hk
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hm.mappedEq 1 (by decide) _ (by omega)]
        exact hfull (8 * (off / 8) + k) (by omega) (by omega)
      obtain ⟨bs₁, hbs₁⟩ := Option.isSome_iff_exists.mp hall1
      obtain ⟨bs₂, hbs₂⟩ := Option.isSome_iff_exists.mp hall2
      have hl1 : loadVal m₁ i64 (ρ.base 1 + BitVec.ofNat 64 (8 * (off / 8))) =
          some (BitVec.ofInt 64 (Int.ofBytes bs₁)) := by
        unfold loadVal; dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs₁]; rfl
      have hl2 : loadVal m₂ i64 (ρ.base 1 + BitVec.ofNat 64 (8 * (off / 8))) =
          some (BitVec.ofInt 64 (Int.ofBytes bs₂)) := by
        unfold loadVal; dsimp only [Ty.bytes, Ty.size]; rw [mem_loadInt_def, hbs₂]; rfl
      have hveq : BitVec.ofInt 64 (Int.ofBytes bs₁) = BitVec.ofInt 64 (Int.ofBytes bs₂) :=
        zsValRel_self_eq (hm.ptrSlots 1 (by decide) fullM6HdrDesc hsd (off / 8) hq_ne _ _ hl1 hl2)
      obtain ⟨hl_bs1, hg_bs1⟩ := zs_loadBytes_eq_some_iff.mp hbs₁
      obtain ⟨hl_bs2, hg_bs2⟩ := zs_loadBytes_eq_some_iff.mp hbs₂
      have hbe : bs₁ = bs₂ := by
        have h1 := toBytes_toNat_ofInt_ofBytes (w := 64) (bs := bs₁) (by rw [hl_bs1]; decide)
        have h2 := toBytes_toNat_ofInt_ofBytes (w := 64) (bs := bs₂) (by rw [hl_bs2]; decide)
        rw [hl_bs1] at h1; rw [hl_bs2] at h2; rw [← h1, ← h2, hveq]
      have hrem : off % 8 < 8 := Nat.mod_lt off (by decide)
      have ha_eq : ρ.base 1 + BitVec.ofNat 64 (8 * (off / 8)) + BitVec.ofNat 64 (off % 8) =
          ρ.base 1 + BitVec.ofNat 64 off := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      have h1 := hg_bs1 (off % 8) hrem
      have h2 := hg_bs2 (off % 8) hrem
      rw [ha_eq] at h1 h2; rw [h1, h2, hbe]
  · have h1 : m₁.get? p = none := by
      cases hg : m₁.get? p with
      | none => rfl
      | some _ => exfalso; exact hdom (hm.dom₁ p (by rw [hg]; rfl))
    have h2 : m₂.get? p = none := by
      cases hg : m₂.get? p with
      | none => rfl
      | some _ => exfalso; exact hdom (hm.dom₂ p (by rw [hg]; rfl))
    rw [h1, h2]

/-! ## 2. Zero-Slack 8B-Aligned Short-Buffer Early Return (`wlen < 3456`) -/

private def zsLtSeededSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (_, _, w, wl, _, _, ()) m Q _ =>
    w.toNat % 8 = 0 ∧ wl.toNat < 3456 ∧ Q (0#64, ()) m

private def zsLtSeededEnv : Env :=
  Env.ofTable
    [⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64], zsLtSeededSpec, true⟩]

private theorem zsLtSeededEnv_has :
    zsLtSeededEnv.Has "kissat_solve_bytes_seeded" zsLtSeededSpec :=
  (Env.Sat.ofTable_self (by decide)).has List.mem_cons_self
    (by unfold zsLtSeededSpec; xfree)

private theorem zs_fn_eq_of_name_eq {fns : List Fn} (hnd : (fns.map Fn.name).Nodup)
    {f₁ f₂ : Fn} (h1 : f₁ ∈ fns) (h2 : f₂ ∈ fns) (hnm : f₁.name = f₂.name) : f₁ = f₂ := by
  induction fns with
  | nil => cases h1
  | cons f rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem h2'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem h1'))
    · exact ih hnd.2 h1' h2'

theorem zs_ofTable_extract {tbl : List SpecEntry} {e : SpecEntry}
    (hmem : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {args : Tup Val e.as} {m : Mem 64} {Q : Post e.rs}
    (h : Env.ofTable tbl e.name e.as e.rs args m Q (fun _ _ _ _ => False)) :
    e.spec args m Q (fun _ _ _ _ => False) := by
  induction tbl with
  | nil => cases hmem
  | cons e0 rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rcases h with ⟨⟨_, _, _⟩, hs⟩ | hrest
      · dsimp only [SpecEntry.cast, SpecEntry.eff] at hs
        simp only [ite_self] at hs; exact hs
      · exact False.elim (hrest.1 ⟨rfl, rfl, rfl⟩)
    · rcases h with ⟨⟨hnm, _, _⟩, _⟩ | hrest
      · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hmem'))
      · exact ih hmem' hnd.2 hrest.2

private theorem zsLtSeeded_moduleOk : ModuleOk zsLtSeededEnv kissatModule := by
  refine ⟨full_moduleOk.nodup, fun pre fn post hsplit => ?_⟩
  obtain ⟨hwf, hcalls, _⟩ := full_moduleOk.fnsOk pre fn post hsplit
  refine ⟨hwf, hcalls, fun xs m Q X hspec => ?_⟩
  rcases hspec with ⟨⟨hnm, has, hrs⟩, hc⟩ | hfalse
  · have hfnd : (kissatModule.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp full_moduleOk.nodup).1
    have hfn : fn ∈ kissatModule.fns := by rw [hsplit]; simp
    have heq : fn = fnSolveBytesSeeded :=
      zs_fn_eq_of_name_eq hfnd hfn zsFnSolveBytesSeeded_mem hnm.symm
    subst heq
    have hlt := zs_ofTable_extract
      (tbl := [⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
        zsLtSeededSpec, true⟩])
      (e := ⟨"kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64],
        zsLtSeededSpec, true⟩)
      List.mem_cons_self (by decide)
      (Or.inl ⟨⟨hnm, has, hrs⟩, by
        dsimp only [SpecEntry.cast, SpecEntry.eff] at hc ⊢; exact hc⟩)
    rcases xs with ⟨c, cl, w, wl, fl, _, ⟨⟩⟩
    rcases hlt with ⟨hmod8, hwlt, hQ⟩
    rw [show fnSolveBytesSeeded.body = Src.Search.kissat_solve_bytes_seeded_body from rfl]
    unfold Func.wp Src.Search.kissat_solve_bytes_seeded_body
    have hlt' : wl.ult ((0 : BitVec 64) + 3456#64) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hwlt
    have hmod := bv64_mod8_0 hmod8
    sym =>
      fsteps_nogrp
      all_goals tactic =>
        first
        | exact hQ
        | (exfalso
           have h0 : ((8#64 - (w &&& 7#64)) &&& 7#64) = 0#64 := hmod
           have h1 : (wl.ult (((8#64 - (w &&& 7#64)) &&& 7#64) + 3456#64)) = true := by
             rw [h0]; exact hlt'
           have h2 : ¬ wl.ult (((8#64 - (w &&& 7#64)) &&& 7#64) + 3456#64) = true := by
             simp only [BitVec.ult, decide_eq_true_eq, Nat.not_lt]; omega
           exact h2 h1)
  · exact False.elim hfalse.2

/-- When `wlen < 3456` and `workPtr` is `8`-aligned, `kissat_solve_bytes` returns `0#64`
immediately with untouched memory `m` (zero slack required). -/
theorem kissat_solve_bytes_lt3456_eq
    {cnfPtr workPtr fuel : BitVec 64} {cnfLen wlen : Nat} {m : Mem 64}
    (hal : workPtr.toNat % 8 = 0) (hwlt : wlen < 3456) :
    detOutcome kissatModule fnSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
      ((0#64, ()), m) := by
  have hw_bv : (BitVec.ofNat 64 wlen).toNat < 3456 := by
    rw [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hwlt
  have hsig_mem : ("kissat_solve_bytes_seeded", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      kissatModule.sigs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨fnSolveBytesSeeded, zsFnSolveBytesSeeded_mem, rfl⟩)
  have hCall : (Env.ofModule kissatModule zsLtSeededEnv).Has "kissat_solve_bytes_seeded"
      zsLtSeededSpec := fun xs m Q X hspec =>
    ⟨hsig_mem, zsLtSeededEnv_has xs m Q X hspec⟩
  have hwp : Func.wp (Env.ofModule kissatModule zsLtSeededEnv)
      fnSolveBytes.body
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m
      (fun r m' => r = (0#64, ()) ∧ m' = m) (fun _ _ _ _ => False) := by
    rw [show fnSolveBytes.body = Src.Search.kissat_solve_bytes_body from rfl]
    unfold Func.wp Src.Search.kissat_solve_bytes_body
    refine wp_call_of_spec _ _ (hCall _ _ _ _ ⟨hal, hw_bv, ?_⟩)
    det_early_ret_wp
  exact detOutcome_eq_of_wp zsLtSeeded_moduleOk rfl zsFnSolveBytes_mem hwp

/-! ## 3. Universal `FullHdr ⋆ ArrSet` Relocation & `fullEnv` Extractors -/

theorem zs_fullSpecs_mem_dimacs {e : SpecEntry} (he : e ∈ Spec.Dimacs.specs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.prePropLeafSpecs
  simp [he]

theorem zs_fullSpecs_mem_internal {e : SpecEntry} (he : e ∈ Spec.Internal.fullSpecs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.prePropLeafSpecs
  simp [he]

theorem zs_fullSpecs_mem_tiers {e : SpecEntry} (he : e ∈ Spec.Tiers.specs) :
    e ∈ Proofs.Full.fullSpecs := by
  unfold Proofs.Full.fullSpecs Proofs.Full.fullLeafSpecs Proofs.FullLeaf.prePropLeafSpecs
  simp [he]

theorem zs_fullEnv_extract {nm : Sym} {as rs : List Ty} {S : Spec as rs}
    (hmem : (⟨nm, as, rs, S, true⟩ : SpecEntry) ∈ Proofs.Full.fullSpecs)
    {args : Tup Val as} {m : Mem 64} {Q : Post rs}
    (h : fullEnv nm as rs args m Q (fun _ _ _ _ => False)) :
    S args m Q (fun _ _ _ _ => False) :=
  zs_ofTable_extract hmem fullSpecs_nodup h

theorem zs_fullEnv_has_parse_header :
    fullEnv.Has "kissat_parse_header" kissatParseHeaderSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_parse_header", [i64, i64, i64], [.bool], kissatParseHeaderSpec, true⟩)
    (zs_fullSpecs_mem_dimacs (by simp [Spec.Dimacs.specs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_init_arenas :
    fullEnv.Has "kissat_init_arenas" kissatInitArenasSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_init_arenas", [i64, i64, i64, i64], [], kissatInitArenasSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_init_header :
    fullEnv.Has "kissat_init_header" kissatInitHeaderSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_init_header", [i64, i64, i64, i64], [], kissatInitHeaderSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_zt1 :
    fullEnv.Has "kissat_zero_tables_part1" kissatZeroTables1Spec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_zero_tables_part1", [i64], [], kissatZeroTables1Spec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_zt2 :
    fullEnv.Has "kissat_zero_tables_part2" kissatZeroTables2Spec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_zero_tables_part2", [i64], [], kissatZeroTables2Spec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_init_state_impl :
    fullEnv.Has "kissat_init_state_impl" kissatInitStateImplSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_init_state_impl", [i64, i64, i64, i64, i64], [.bool], kissatInitStateImplSpec,
      true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_init_state :
    fullEnv.Has "kissat_init_state" kissatInitStateSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_init_state", [i64, i64, i64, i64, i64], [.bool], kissatInitStateSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_init_workspace :
    fullEnv.Has "kissat_init_workspace" kissatInitWorkspaceFullSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64], kissatInitWorkspaceFullSpec,
      true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_tiers_init :
    fullEnv.Has "kissat_tiers_init" tiersInitSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_tiers_init", [i64], [], tiersInitSpec, true⟩)
    (zs_fullSpecs_mem_tiers (by simp [Spec.Tiers.specs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_fixed_bytes :
    fullEnv.Has "kissat_fixed_bytes" kissatFixedBytesSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_fixed_bytes", [i64], [i64], kissatFixedBytesSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_calc_max_vars :
    fullEnv.Has "kissat_calc_max_vars" kissatCalcMaxVarsSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_calc_max_vars", [i64, i64, i64, i64], [i64], kissatCalcMaxVarsSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_calc_extend_cap :
    fullEnv.Has "kissat_calc_extend_cap" kissatCalcExtendCapSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_calc_extend_cap", [i64], [i64], kissatCalcExtendCapSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_fullEnv_has_calc_scratch_cap :
    fullEnv.Has "kissat_calc_scratch_cap" kissatCalcScratchCapSpec :=
  (Env.Sat.ofTable_self fullSpecs_nodup).has
    (e := ⟨"kissat_calc_scratch_cap", [i64], [i64], kissatCalcScratchCapSpec, true⟩)
    (zs_fullSpecs_mem_internal (by simp [Spec.Internal.fullSpecs])) (fun _ _ _ _ _ h => h)

theorem zs_kissat_find?_eq_some {fn : Fn} (hfn : fn ∈ kissatModule.fns) :
    kissatModule.fns.find? (·.name == fn.name) = some fn := by
  refine List.find?_eq_some_iff_append.mpr ⟨by simp, ?_⟩
  obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hfn
  refine ⟨l1, l2, hsp, fun x hx => ?_⟩
  have hnd := (List.nodup_append.mp full_moduleOk.nodup).1
  rw [hsp, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hne : x.name ≠ fn.name := fun heq =>
    hnd.2.2 x.name (List.mem_map_of_mem hx) fn.name List.mem_cons_self heq
  simp [beq_false_of_ne hne]

theorem zs_kissat_shOk :
    ∀ r < kissatZSCfg.numRegions, ∀ sd, kissatZSCfg.struct? r = some sd →
      ∀ q hh r', sd.slotKind q = .shiftedBase r' hh → hh < 2 ^ 40 := by
  intro r hr sd hsd q hh r' hsk
  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by change r < 3 at hr; omega
  rcases hr3 with rfl | rfl | rfl
  · cases hsd
  · cases hsd
    by_cases hq : 8 * q + 8 ≤ 3456
    · by_cases hq288 : q < 288
      · have hnone : fullM6HdrPtrCells.find? q = none := by
          have hfind : ∀ (qs : List Nat) (t : Trie ZSCellKind) (k : Nat), k < 288 →
              t.find? k = none →
              (qs.foldl (fun acc q => acc.insert (288 + q) (.ptr 2 true)) t).find? k = none := by
            intro qs; induction qs with
            | nil => intro t k _ ht; exact ht
            | cons x xs ih =>
              intro t k hk ht; simp only [List.foldl_cons]
              exact ih _ k hk (by rw [Trie.find?_insert_ne _ _ (by omega)]; exact ht)
          exact hfind zsFullHdrDataPtrQs (Trie.empty.insert 290 (.ptr 0 true)) q hq288
            (by rw [Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty])
        unfold fullM6HdrDesc ZSStructDesc.slotKind at hsk; simp [hq, hnone] at hsk
      · have hqeq : q = 288 + (q - 288) := by omega
        rw [hqeq] at hsk
        have h1 : fullM6HdrDesc.slotKind (288 + (q - 288)) = .ptr 0 true ∨
            fullM6HdrDesc.slotKind (288 + (q - 288)) = .ptr 2 true ∨
            fullM6HdrDesc.slotKind (288 + (q - 288)) = .scal := by
          unfold fullM6HdrDesc ZSStructDesc.slotKind
          have hbd : 8 * (288 + (q - 288)) + 8 ≤ 3456 := by omega
          simp only [hbd, ↓reduceIte]
          cases hf : fullM6HdrPtrCells.find? (288 + (q - 288)) with
          | none => exact Or.inr (Or.inr rfl)
          | some ck =>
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
            unfold fullM6HdrPtrCells at hf; rw [hfind] at hf
            split at hf
            · cases hf; exact Or.inr (Or.inl rfl)
            · by_cases h2 : 288 + (q - 288) = 290
              · rw [h2, Trie.find?_insert_self] at hf; cases hf; exact Or.inl rfl
              · rw [Trie.find?_insert_ne _ _ (by omega), Trie.find?_empty] at hf; cases hf
        rcases h1 with h | h | h <;> (rw [h] at hsk; cases hsk)
    · unfold fullM6HdrDesc ZSStructDesc.slotKind at hsk; simp [hq] at hsk
  · cases hsd

/-- Universal `FullHdr ⋆ ArrSet` relocation across ANY `ZSValidPair` when `R2(ρ₁)` has an unmapped
top boundary (`hgap2`)! -/
theorem zs_reloc_hdr_arrSet {ρ₁ ρ₂ : Placement} (hvp : ZSValidPair kissatZSCfg ρ₁ ρ₂)
    (hgap2 : ¬ zsInDom kissatZSCfg ρ₁ (ρ₁.base 2 + BitVec.ofNat 64 (ρ₁.size 2)))
    {m₁ m₂ : Mem 64} (hm : ZSMemRel kissatZSCfg ρ₁ ρ₂ m₁ m₂)
    {hd₁ : FullHdr} {as : List ArrayFieldTag} {vs : ArrVals} {R₁ : Mem 64 → Prop}
    (h1 : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ ArrSet hd₁ as vs ⋆ R₁) m₁) :
    ∃ r₂ : Mem 64,
      (Eq ((zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)).At
        (ρ₂.base 1 + 2304#64)) ⋆
        ArrSet (zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)) as vs ⋆ Eq r₂) m₂ := by
  have h1' : (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ (ArrSet hd₁ as vs ⋆ R₁)) m₁ := by
    rw [← sep_assoc]; exact h1
  obtain ⟨_, harrs, _, hhdr2⟩ := zs_memRel_fullHdr_extract hvp hm h1'
  let hd₂ := zsRelocFullHdr hd₁ (ρ₁.delta ρ₂ 0) (ρ₁.delta ρ₂ 2)
  have hsub_hdr : ZSSubMem (hd₂.At (ρ₂.base 1 + 2304#64)) m₂ := zs_subMem_of_sep hhdr2
  have h1_arr : (ArrSet hd₁ as vs ⋆ (Eq (hd₁.At (ρ₁.base 1 + 2304#64)) ⋆ R₁)) m₁ := by
    rw [sep_comm (Eq _), sep_assoc, sep_comm R₁] at h1'; exact h1'
  rcases sep_iff.mp h1_arr with ⟨s_arr, s_rest, hu_arr, hdj_arr, hs_arr, _⟩
  have hsub_arr1 : ZSSubMem s_arr m₁ :=
    zs_subMem_of_sep (R :=
      fun _ => True) (sep_iff.mpr ⟨s_arr, s_rest, hu_arr, hdj_arr, rfl, trivial⟩)
  have hdom_arr : ∀ p ∈ s_arr, inRegion ρ₁ 2 p :=
    zs_arrSet_in_R2 hgap2 hm.dom₁ harrs hsub_arr1 hs_arr
  let m_arr2 := zsShiftRegMem ρ₁ ρ₂ 2 s_arr
  have hsub_arr2 : ZSSubMem m_arr2 m₂ :=
    zsShiftRegMem_subMem hvp hm (by decide) hsub_arr1 fun p hp => by
      obtain ⟨o, ho, rfl⟩ := hdom_arr p hp; exact ⟨o, ho, rfl, rfl⟩
  have harr2 : ArrSet hd₂ as vs m_arr2 :=
    zsShiftRegMem_arrSet hvp (by decide) hd₁ as vs hs_arr hdom_arr
  have hdj2 : (hd₂.At (ρ₂.base 1 + 2304#64)).inter m_arr2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp
    have hin2 : inRegion ρ₂ 2 p := zsShiftRegMem_mem_inRegion hvp (by decide) s_arr hp.2
    have hwl : ∀ ws : List (BitVec 64), (zsWordsToBytes ws).length = 8 * ws.length := fun ws => by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        simp only [zsWordsToBytes, List.flatMap_cons, List.length_append,
          Int.toBytes_length, List.length_cons] at ih ⊢; omega
    have hhd_len : hd₂.toBytes.length = 1152 := by
      rw [zsFullHdrToBytes_eq_wordsToBytes, hwl, zsFullHdrWords_length]
    have hin1 : inRegion ρ₂ 1 p := by
      have hp1 : p ∈ hd₂.toBytes.At (ρ₂.base 1 + 2304#64) := hp.1
      obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ _ _).mp hp1
      rw [hhd_len] at hi
      have hsz1 : 3456 ≤ ρ₂.size 1 := hvp.valid₂.structSize 1 (by decide) fullM6HdrDesc rfl
      refine ⟨2304 + i, by omega, ?_⟩
      rw [show (2304#64 : BitVec 64) = BitVec.ofNat 64 2304 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    exact hvp.valid₂.disjoint 1 (by decide) 2 (by decide) (by decide) p hin1 hin2
  obtain ⟨r₂, hr₂⟩ := zs_subMem_exists_frame (zs_subMem_union hsub_hdr hsub_arr2)
  refine ⟨r₂, ?_⟩
  rcases sep_iff.mp hr₂ with ⟨_, _, hu2, hdj_r2, rfl, rfl⟩
  exact sep_iff.mpr ⟨(hd₂.At (ρ₂.base 1 + 2304#64)).union m_arr2, r₂, hu2, hdj_r2,
    sep_iff.mpr ⟨_, _, rfl, hdj2, rfl, harr2⟩, rfl⟩

/-- Any pure memory-independent function whose spec holds on `∅` executes identically on any
`m₁, m₂` leaving both memories untouched! -/
theorem zs_pure_fn_reloc {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {m₁ m₂ : Mem 64} {Q₁ : Post fn.rs}
    (h0 : fullEnv fn.name fn.as fn.rs args ∅ (fun _ m' => m' = ∅) (fun _ _ _ _ => False))
    (h1 : fullEnv fn.name fn.as fn.rs args m₁ Q₁ (fun _ _ _ _ => False)) :
    ∃ f₁ f₂ r,
      interpFn kissatModule f₁ fn args m₁ = .ok r m₁ ∧
      interpFn kissatModule f₂ fn args m₂ = .ok r m₂ ∧
      Q₁ r m₁ := by
  have hwp0 : Func.wp (Env.ofModule kissatModule fullEnv) fn.body args ∅
      (fun _ m' => m' = ∅) (fun _ _ _ _ => False) :=
    full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h0⟩
  have hwp1 : Func.wp (Env.ofModule kissatModule fullEnv) fn.body args m₁
      Q₁ (fun _ _ _ _ => False) :=
    full_moduleOk.ofModule.wp_mem hfn ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h1⟩
  obtain ⟨f0, r0, m0', hr0, hm0_eq⟩ :=
    interpFn_terminates_of_wp full_moduleOk rfl hfn hwp0
  subst hm0_eq
  have h_emp_inter : ∀ m : Mem 64, (∅ : Mem 64).inter m = ∅ := fun m => by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro p hp
    rw [inter_eq, mem_inter_iff] at hp; exact Std.ExtHashMap.not_mem_empty hp.1
  have h_emp_union : ∀ m : Mem 64, (∅ : Mem 64).union m = m := fun m => by
    apply Std.ExtHashMap.ext_getElem?; intro p
    simp [union_eq, getElem?_union]
  have hr1 : interpFn kissatModule f0 fn args m₁ = .ok r0 m₁ := by
    have hf := (interpFn_frame (M := kissatModule) (m := ∅) (F := m₁) (h_emp_inter m₁) hr0).2
    simpa only [h_emp_union] using hf
  have hr2 : interpFn kissatModule f0 fn args m₂ = .ok r0 m₂ := by
    have hf := (interpFn_frame (M := kissatModule) (m := ∅) (F := m₂) (h_emp_inter m₂) hr0).2
    simpa only [h_emp_union] using hf
  obtain ⟨f1', r1', m1', hr1', hq1⟩ :=
    interpFn_terminates_of_wp full_moduleOk rfl hfn hwp1
  have heq : (r0, m₁) = (r1', m1') := by
    rw [← detOutcome_eq_of_interpFn hr1, detOutcome_eq_of_interpFn hr1']
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact ⟨f0, f0, r0, hr1, hr2, hq1⟩

/-- Every one of the `41` `ArrayFieldTag` pointers initialized by `InitStateHdrOk` lies in
`[ρ.base 2, ρ.base 2 + ρ.size 2]` (`avail = 1152 + ρ.size 2`)! -/
theorem zs_initStateHdrOk_ptrs_bounded {ρ : Placement}
    (hcarve : ρ.base 2 = ρ.base 1 + 3456#64)
    {hd : FullHdr} {cnfPtr fuel : BitVec 64} {cnfBytes rest : List UInt8} {j : Nat}
    (hok : InitStateHdrOk hd (ρ.base 1 + 2304#64) (1152 + ρ.size 2) cnfPtr cnfBytes j rest fuel) :
    ∀ a : ArrayFieldTag, ∃ off ≤ ρ.size 2,
      ArrayFieldTag.ptr hd a = ρ.base 2 + BitVec.ofNat 64 off := by
  have hgeom := Proofs.Internal.initGeom_of_hdrOk hok
  have hsz := hgeom.hsize
  have hpeq : hd = initPtrsUpd hd (ρ.base 1 + 2304#64) hd.max_vars.toNat := hgeom.ptrs_eq.symm
  have hbase2 : ρ.base 1 + 2304#64 + 1152#64 = ρ.base 2 := by
    rw [hcarve, BitVec.add_assoc]; rfl
  have hadd : ∀ (x : BitVec 64) (a b : Nat),
      x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := fun x a b => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  generalize hd.max_vars.toNat = mx at hsz hpeq
  let vb := Spec.Internal.valsBytes mx
  let mb := Spec.Internal.markBytes mx
  let ub := Spec.Internal.u32FullBytes mx
  let md := Spec.Internal.fullMinDepthOf mx
  have hfb : Spec.Internal.fullFixedBytes mx =
      1472 + 3 * vb + 5 * mb + 16 * ub + 80 * mx + 8 * md := rfl
  have hdyn_le : Spec.Internal.fullFixedBytes mx + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
      12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat ≤
      1152 + ρ.size 2 := by omega
  have hptrs_fixed :
      hd.values = ρ.base 2 + BitVec.ofNat 64 0 ∧
      hd.walk_vals = ρ.base 2 + BitVec.ofNat 64 vb ∧
      hd.lit_mark = ρ.base 2 + BitVec.ofNat 64 (2 * vb) ∧
      hd.mark = ρ.base 2 + BitVec.ofNat 64 (3 * vb) ∧
      hd.phases = ρ.base 2 + BitVec.ofNat 64 (3 * vb + mb) ∧
      hd.phases_target = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 2 * mb) ∧
      hd.phases_best = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 3 * mb) ∧
      hd.walk_best = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 4 * mb) ∧
      hd.flags = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb) ∧
      hd.level = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + ub) ∧
      hd.reason = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 2 * ub) ∧
      hd.trail = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 3 * ub) ∧
      hd.trail_pos = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 4 * ub) ∧
      hd.tmp_lits = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 5 * ub) ∧
      hd.heap = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 6 * ub) ∧
      hd.pos = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 7 * ub) ∧
      hd.min_clr = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 8 * ub) ∧
      hd.shrink_stk = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 9 * ub) ∧
      hd.q_prev = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 10 * ub) ∧
      hd.q_next = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 11 * ub) ∧
      hd.q_stamp = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 12 * ub) ∧
      hd.frame_trail = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 13 * ub) ∧
      hd.frame_dec = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 14 * ub) ∧
      hd.watch_vec = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub) ∧
      hd.repr = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 16 * mx) ∧
      hd.wsort = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 24 * mx) ∧
      hd.work_stk1 = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 32 * mx) ∧
      hd.work_stk2 = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 40 * mx) ∧
      hd.tarjan_mark = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 48 * mx) ∧
      hd.tarjan_reach = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 56 * mx) ∧
      hd.score = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 64 * mx) ∧
      hd.sim_sig = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 72 * mx) ∧
      hd.min_stk = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 80 * mx) ∧
      hd.glue_used = ρ.base 2 + BitVec.ofNat 64 (3 * vb + 5 * mb + 15 * ub + 80 * mx + 8 * md) ∧
      hd.last_learned = ρ.base 2 + BitVec.ofNat 64
        (3 * vb + 5 * mb + 15 * ub + 80 * mx + 8 * md + 256) ∧
      hd.arena = ρ.base 2 + BitVec.ofNat 64
        (3 * vb + 5 * mb + 16 * ub + 80 * mx + 8 * md + 320) := by
    have h0 : hd.values = ρ.base 2 + BitVec.ofNat 64 0 := by
      conv => lhs; rw [hpeq]; dsimp only [initPtrsUpd]
      rw [hbase2]; simp
    have h1 : hd.walk_vals = ρ.base 2 + BitVec.ofNat 64 vb := by
      conv => lhs; rw [hpeq]; dsimp only [initPtrsUpd]
      rw [hbase2]
    have h2 : hd.lit_mark = ρ.base 2 + BitVec.ofNat 64 (2 * vb) := by
      conv => lhs; rw [hpeq]; dsimp only [initPtrsUpd]
      rw [hbase2, hadd]; congr 2; omega
    have h3 : hd.mark = ρ.base 2 + BitVec.ofNat 64 (3 * vb) := by
      conv => lhs; rw [hpeq]; dsimp only [initPtrsUpd]
      rw [hbase2, hadd, hadd]; congr 2; omega
    refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      (conv => lhs; rw [hpeq]; dsimp only [initPtrsUpd])
      try rw [show (256#64 : BitVec 64) = BitVec.ofNat 64 256 from rfl]
      try rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl]
      simp only [hbase2, hadd]
      exact congrArg (ρ.base 2 + ·) (congrArg (BitVec.ofNat 64) (by omega))
  rcases hptrs_fixed with ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
    p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34,
    p35⟩
  have har_off : 3 * vb + 5 * mb + 16 * ub + 80 * mx + 8 * md + 320 =
      Spec.Internal.fullFixedBytes mx - 1152 := by
    rw [hfb]; omega
  have hws : hd.watch_stk = ρ.base 2 + BitVec.ofNat 64
      (Spec.Internal.fullFixedBytes mx - 1152 + 4 * hd.arena_cap.toNat) := by
    rw [hgeom.watch_stk_eq, p35, har_off, hadd]
  have hdl : hd.delayed = ρ.base 2 + BitVec.ofNat 64
      (Spec.Internal.fullFixedBytes mx - 1152 + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat) := by
    rw [hgeom.delayed_eq, hws, hadd]
  have hrr : hd.red_refs = ρ.base 2 + BitVec.ofNat 64
      (Spec.Internal.fullFixedBytes mx - 1152 + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
        12 * hd.delayed_cap.toNat) := by
    rw [hgeom.red_refs_eq, hdl, hadd]
  have hex : hd.extend_stk = ρ.base 2 + BitVec.ofNat 64
      (Spec.Internal.fullFixedBytes mx - 1152 + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
        12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat) := by
    rw [hgeom.extend_stk_eq, hrr, hadd]
  have hsc : hd.scratch_buf = ρ.base 2 + BitVec.ofNat 64
      (Spec.Internal.fullFixedBytes mx - 1152 + 4 * hd.arena_cap.toNat + 4 * hd.wcap.toNat +
        12 * hd.delayed_cap.toNat + 4 * hd.red_cap.toNat + 4 * hd.extend_cap.toNat) := by
    rw [hgeom.scratch_buf_eq, hex, hadd]
  intro a
  cases a with
  | values => exact ⟨0, by omega, p0⟩
  | walk_vals => exact ⟨vb, by omega, p1⟩
  | lit_mark => exact ⟨2 * vb, by omega, p2⟩
  | mark => exact ⟨3 * vb, by omega, p3⟩
  | phases => exact ⟨3 * vb + mb, by omega, p4⟩
  | phases_target => exact ⟨3 * vb + 2 * mb, by omega, p5⟩
  | phases_best => exact ⟨3 * vb + 3 * mb, by omega, p6⟩
  | walk_best => exact ⟨3 * vb + 4 * mb, by omega, p7⟩
  | flags => exact ⟨3 * vb + 5 * mb, by omega, p8⟩
  | level => exact ⟨3 * vb + 5 * mb + ub, by omega, p9⟩
  | reason => exact ⟨3 * vb + 5 * mb + 2 * ub, by omega, p10⟩
  | trail => exact ⟨3 * vb + 5 * mb + 3 * ub, by omega, p11⟩
  | trail_pos => exact ⟨3 * vb + 5 * mb + 4 * ub, by omega, p12⟩
  | tmp_lits => exact ⟨3 * vb + 5 * mb + 5 * ub, by omega, p13⟩
  | heap => exact ⟨3 * vb + 5 * mb + 6 * ub, by omega, p14⟩
  | pos => exact ⟨3 * vb + 5 * mb + 7 * ub, by omega, p15⟩
  | min_clr => exact ⟨3 * vb + 5 * mb + 8 * ub, by omega, p16⟩
  | shrink_stk => exact ⟨3 * vb + 5 * mb + 9 * ub, by omega, p17⟩
  | q_prev => exact ⟨3 * vb + 5 * mb + 10 * ub, by omega, p18⟩
  | q_next => exact ⟨3 * vb + 5 * mb + 11 * ub, by omega, p19⟩
  | q_stamp => exact ⟨3 * vb + 5 * mb + 12 * ub, by omega, p20⟩
  | frame_trail => exact ⟨3 * vb + 5 * mb + 13 * ub, by omega, p21⟩
  | frame_dec => exact ⟨3 * vb + 5 * mb + 14 * ub, by omega, p22⟩
  | watch_vec => exact ⟨3 * vb + 5 * mb + 15 * ub, by omega, p23⟩
  | repr => exact ⟨3 * vb + 5 * mb + 15 * ub + 16 * mx, by omega, p24⟩
  | wsort => exact ⟨3 * vb + 5 * mb + 15 * ub + 24 * mx, by omega, p25⟩
  | work_stk1 => exact ⟨3 * vb + 5 * mb + 15 * ub + 32 * mx, by omega, p26⟩
  | work_stk2 => exact ⟨3 * vb + 5 * mb + 15 * ub + 40 * mx, by omega, p27⟩
  | tarjan_mark => exact ⟨3 * vb + 5 * mb + 15 * ub + 48 * mx, by omega, p28⟩
  | tarjan_reach => exact ⟨3 * vb + 5 * mb + 15 * ub + 56 * mx, by omega, p29⟩
  | score => exact ⟨3 * vb + 5 * mb + 15 * ub + 64 * mx, by omega, p30⟩
  | sim_sig => exact ⟨3 * vb + 5 * mb + 15 * ub + 72 * mx, by omega, p31⟩
  | min_stk => exact ⟨3 * vb + 5 * mb + 15 * ub + 80 * mx, by omega, p32⟩
  | glue_used => exact ⟨3 * vb + 5 * mb + 15 * ub + 80 * mx + 8 * md, by omega, p33⟩
  | last_learned => exact ⟨3 * vb + 5 * mb + 15 * ub + 80 * mx + 8 * md + 256, by omega, p34⟩
  | arena => exact ⟨3 * vb + 5 * mb + 16 * ub + 80 * mx + 8 * md + 320, by omega, p35⟩
  | watch_stk => exact ⟨_, by omega, hws⟩
  | delayed => exact ⟨_, by omega, hdl⟩
  | red_refs => exact ⟨_, by omega, hrr⟩
  | extend_stk => exact ⟨_, by omega, hex⟩
  | scratch_buf => exact ⟨_, by omega, hsc⟩

end

#assert_std3 kissatModule_opsDet
#assert_std3 kissatModule_noStackAlloc
#assert_std3 zsKissatPlacement
#assert_std3 zsKissatCanonPlacement
#assert_std3 ZSKissatBufsOk
#assert_std3 zsValidPlacement_kissat
#assert_std3 zsKissatCanon_bufsOk
#assert_std3 zsValidPlacement_kissatCanon
#assert_std3 zsKissatCanon_gap0_fwd
#assert_std3 zsKissatCanon_gap0_bwd
#assert_std3 zsKissatCanon_gap2_fwd
#assert_std3 zsKissatWorkScalEq
#assert_std3 zsKissatWorkScalEq.refl
#assert_std3 zsKissatWorkScalEq.symm
#assert_std3 zsKissatWorkScalEq.trans
#assert_std3 zsValRel_self_eq
#assert_std3 zsTupValRel_self_eq
#assert_std3 zs_memRel_kissat_self_eq
#assert_std3 zs_ofTable_extract
#assert_std3 kissat_solve_bytes_lt3456_eq
#assert_std3 zs_fullSpecs_mem_dimacs
#assert_std3 zs_fullSpecs_mem_internal
#assert_std3 zs_fullSpecs_mem_tiers
#assert_std3 zs_fullEnv_extract
#assert_std3 zs_fullEnv_has_parse_header
#assert_std3 zs_fullEnv_has_init_arenas
#assert_std3 zs_fullEnv_has_init_header
#assert_std3 zs_fullEnv_has_zt1
#assert_std3 zs_fullEnv_has_zt2
#assert_std3 zs_fullEnv_has_init_state_impl
#assert_std3 zs_fullEnv_has_init_state
#assert_std3 zs_fullEnv_has_init_workspace
#assert_std3 zs_fullEnv_has_tiers_init
#assert_std3 zs_fullEnv_has_fixed_bytes
#assert_std3 zs_fullEnv_has_calc_max_vars
#assert_std3 zs_fullEnv_has_calc_extend_cap
#assert_std3 zs_fullEnv_has_calc_scratch_cap
#assert_std3 zs_kissat_find?_eq_some
#assert_std3 zs_kissat_shOk
#assert_std3 zs_reloc_hdr_arrSet
#assert_std3 zs_pure_fn_reloc
#assert_std3 zs_initStateHdrOk_ptrs_bounded

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepKissatInitBase
