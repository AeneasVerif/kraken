/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.Logic.Ops
public import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 V3-HighFuel Multi-Binary DAG Extern Plumbing & Nodup Witnesses (`Lk4fSfV3HighFuelX64Link`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
provides all compact DAG extern-lookup tables, acyclicity/legality proofs, `Nodup` witnesses,
`17`-segment `IsInfixAt` decomposition, and `LinkedSegCert` -> `FnSpecRo` bridge lemmas consumed
by `Lk4fSfV3HighFuelX64Emit`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64Link

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbeTest.T.Lk3cFullKernelMeta LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan LeanQbeTest.T.Lk4fSingleFileX64RtFlat
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcAbi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64Link"

public section

/-! ## 1. Flat-Fn Identities, Signature Literals, & Bound Maps -/

theorem v3hfRt_fns_eq_flat : lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq
theorem v3hfAcc_fns_eq_flat : lkSfAccHookMod.fns = lkSfV2AccX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AccX64MatMod_fns_eq.symm.trans lkSfV2AccX64MatMod_fns_flat_eq
theorem v3hfNb_fns_eq_flat : lkSfV2NbHelperMod.fns = lkSfV2NbHelperX64AllFlat.map TFlatFn.toFn :=
  lkSfV2NbHelperX64MatMod_fns_eq.symm.trans lkSfV2NbHelperX64MatMod_fns_flat_eq
theorem v3hfPre12_fns_eq_flat :
    lkSfV3AdPre12Mod.fns = lkSfV3AdPre12X64AllFlat.map TFlatFn.toFn :=
  lkSfV3AdPre12X64MatMod_fns_eq.symm.trans lkSfV3AdPre12X64MatMod_fns_flat_eq
theorem v3hfMid23_fns_eq_flat :
    lkSfV3AdMid23Mod.fns = lkSfV3AdMid23X64AllFlat.map TFlatFn.toFn :=
  lkSfV3AdMid23X64MatMod_fns_eq.symm.trans lkSfV3AdMid23X64MatMod_fns_flat_eq
theorem v3hfNested_fns_eq_flat :
    lkSfV3NestedMod.fns = lkSfV3NestedX64AllFlat.map TFlatFn.toFn :=
  lkSfV3NestedX64MatMod_fns_eq.symm.trans lkSfV3NestedX64MatMod_fns_flat_eq
theorem v3hfCb_fns_eq_flat :
    lkSfV3HfCbMod.fns = lkSfV3HfCbX64AllFlat.map TFlatFn.toFn :=
  lkSfV3HfCbX64MatMod_fns_eq.symm.trans lkSfV3HfCbX64MatMod_fns_flat_eq
theorem v3hfPost68_fns_eq_flat :
    lkSfV3AdPost68Mod.fns = lkSfV3AdPost68X64AllFlat.map TFlatFn.toFn :=
  lkSfV3AdPost68X64MatMod_fns_eq.symm.trans lkSfV3AdPost68X64MatMod_fns_flat_eq
theorem v3hfOwnEntry10_fns_eq_flat :
    lkSfV3OwnEntry10Mod.fns = lkSfV3OwnEntry10X64AllFlat.map TFlatFn.toFn :=
  lkSfV3OwnEntry10X64MatMod_fns_eq.symm.trans lkSfV3OwnEntry10X64MatMod_fns_flat_eq
theorem v3hfDriver_fns_eq_flat :
    lkSfV3HfDriverMod.fns = lkSfV3HfDriverX64AllFlat.map TFlatFn.toFn :=
  lkSfV3HfDriverX64MatMod_fns_eq.symm.trans lkSfV3HfDriverX64MatMod_fns_flat_eq

@[expose] def v3hfDecSigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3DecMod.fns.map Fn.sig)
@[expose] def v3hfIndTcWrapSigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3IndTcWrapMod.fns.map Fn.sig)
@[expose] def v3hfIndEntrySigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3IndEntryMod.fns.map Fn.sig)
@[expose] def v3hfGuardCbSigsLit : List SigEntry := by_elab
  return Lean.toExpr (lkSfV3GuardCbMod.fns.map Fn.sig)

theorem v3hfDec_sigs_eq : lkSfV3DecMod.fns.map Fn.sig = v3hfDecSigsLit := by t_kernel_rfl
theorem v3hfIndTcWrap_sigs_eq :
    lkSfV3IndTcWrapMod.fns.map Fn.sig = v3hfIndTcWrapSigsLit := by t_kernel_rfl
theorem v3hfIndEntry_sigs_eq :
    lkSfV3IndEntryMod.fns.map Fn.sig = v3hfIndEntrySigsLit := by t_kernel_rfl
theorem v3hfGuardCb_sigs_eq :
    lkSfV3GuardCbMod.fns.map Fn.sig = v3hfGuardCbSigsLit := by t_kernel_rfl

@[expose] def v3hfPre12BndsLit : List (Sym × Nat) := lkSfV2AdX64AllBnds.take 12
@[expose] def v3hfMid23BndsLit : List (Sym × Nat) := (lkSfV2AdX64AllBnds.drop 17).take 23
@[expose] def v3hfPost68BndsLit : List (Sym × Nat) := lkSfV2AdX64AllBnds.drop 40
@[expose] def v3hfOwnEntry10BndsLit : List (Sym × Nat) := lkSfV3EntryX64AllBnds.take 10

theorem v3hfPre12Bnds_eq : lkSfV3AdPre12X64AllBnds = v3hfPre12BndsLit := by t_kernel_rfl
theorem v3hfMid23Bnds_eq : lkSfV3AdMid23X64AllBnds = v3hfMid23BndsLit := by t_kernel_rfl
theorem v3hfPost68Bnds_eq : lkSfV3AdPost68X64AllBnds = v3hfPost68BndsLit := by t_kernel_rfl
theorem v3hfOwnEntry10Bnds_eq :
    lkSfV3OwnEntry10X64AllBnds = v3hfOwnEntry10BndsLit := by t_kernel_rfl

@[expose] def v3hfIndTcWrapBndLit (nm : Sym) : Nat :=
  if nm == "lk_v2_ind_tc_whnf" then lkSfV2AdX64_b12
  else if nm == "lk_v2_ind_tc_infer" then lkSfV2AdX64_b13
  else if nm == "lk_v2_ind_tc_check" then lkSfV2AdX64_b14
  else if nm == "lk_v2_ind_tc_ensure_sort" then lkSfV2AdX64_b15
  else if nm == "lk_v2_ind_tc_is_def_eq" then lkSfV2AdX64_b16
  else if nm == "lk_sf_v3_alloc_tc_budget" then 8192000
  else 8257536

theorem v3hfIndTcWrap_bound_le_lit (nm : Sym) :
    lkSfV3IndTcWrapX64Cert.bound nm ≤ v3hfIndTcWrapBndLit nm := by
  unfold v3hfIndTcWrapBndLit
  by_cases h1 : (nm == "lk_v2_ind_tc_whnf") = true
  · simp only [h1, ↓reduceIte]; rw [beq_iff_eq.mp h1]; exact lkSfV3IndTcWrap_le_v2_bounds.1
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (nm == "lk_v2_ind_tc_infer") = true
    · simp only [h2, ↓reduceIte]; rw [beq_iff_eq.mp h2]; exact lkSfV3IndTcWrap_le_v2_bounds.2.1
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (nm == "lk_v2_ind_tc_check") = true
      · simp only [h3, ↓reduceIte]; rw [beq_iff_eq.mp h3]; exact lkSfV3IndTcWrap_le_v2_bounds.2.2.1
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (nm == "lk_v2_ind_tc_ensure_sort") = true
        · simp only [h4, ↓reduceIte]; rw [beq_iff_eq.mp h4]
          exact lkSfV3IndTcWrap_le_v2_bounds.2.2.2.1
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (nm == "lk_v2_ind_tc_is_def_eq") = true
          · simp only [h5, ↓reduceIte]; rw [beq_iff_eq.mp h5]
            exact lkSfV3IndTcWrap_le_v2_bounds.2.2.2.2
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : (nm == "lk_sf_v3_alloc_tc_budget") = true
            · simp only [h6, ↓reduceIte]; rw [beq_iff_eq.mp h6]
              exact lkSfV3IndTcAlloc_bound_le_8192000
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              exact lkSfV3IndTcWrapX64Cert.bound_le_max nm

@[expose] def v3hfGuardNamesLit : List String := by_elab
  return Lean.toExpr (lkSfV3GuardSrc_fns.map Fn.name)

@[expose] def v3hfGuardCbBndLit (nm : Sym) : Nat :=
  if v3hfGuardNamesLit.contains nm then 2048 else 8257536

theorem v3hfGuardCb_bound_le_lit (g : Fn) :
    lkSfV3GuardCbX64Cert.bound g.name ≤ v3hfGuardCbBndLit g.name := by
  unfold v3hfGuardCbBndLit
  by_cases h : v3hfGuardNamesLit.contains g.name = true
  · simp only [h, ↓reduceIte]
    have hmem : g.name ∈ lkSfV3GuardSrc_fns.map Fn.name := by
      have heq : lkSfV3GuardSrc_fns.map Fn.name = v3hfGuardNamesLit := by t_kernel_rfl
      rw [heq]; exact List.contains_iff_mem.mp h
    obtain ⟨g', hg', hnm⟩ := List.mem_map.mp hmem
    rw [← hnm]; exact lkSfV3Guard_bound_le g' hg'
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact lkSfV3GuardCbX64Cert.bound_le_max g.name

theorem v3hf_map_name_of_sigs {fns : List Fn} {sigs : List SigEntry}
    (h : fns.map Fn.sig = sigs) : fns.map Fn.name = sigs.map Prod.fst := by
  rw [← h, List.map_map]; rfl

/-! ## 2. Compact Extern Checkers, `IsInfixAt`, & `LinkedSegCert` Bridge -/

private def v3hfFlatAt? : List TFlatFn → Nat → Option TFlatFn
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => v3hfFlatAt? xs n

private theorem v3hfFlatAt?_mem : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    v3hfFlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, y, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, y, h => List.Mem.tail _ (v3hfFlatAt?_mem h)

private def v3hfSigAt? : List SigEntry → Nat → Option SigEntry
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => v3hfSigAt? xs n

private theorem v3hfSigAt?_mem : ∀ {xs : List SigEntry} {n : Nat} {x : SigEntry},
    v3hfSigAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, y, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, y, h => List.Mem.tail _ (v3hfSigAt?_mem h)

private def v3hfCheckZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && v3hfCheckZip f xs ys
  | _, _ => false

private theorem v3hfCheckZip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, v3hfCheckZip f xs ys = true →
      ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | _ :: _, [], h, _, _ => by cases h
  | [], _ :: _, h, _, _ => by cases h
  | x :: xs, y :: ys, h, a, ha => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    cases ha with | head => exact ⟨y, h1⟩ | tail _ hm => exact v3hfCheckZip_mem h2 a hm

private def v3hfCheckFlat (tfs : List TFlatFn) (b : Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble b p.2 && Nat.ble p.2 8388608) &&
  (match v3hfFlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem v3hfCheckFlat_sound {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : v3hfCheckFlat tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v3hfCheckFlat] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v3hfFlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨tf.toFn, hflat ▸ List.mem_map_of_mem (v3hfFlatAt?_mem hget), rfl, rfl, rfl,
        Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle
      change bd + 8 ≤ 2 ^ 64; omega

private def v3hfCheckFlatBy (tfs : List TFlatFn) (bOf : Sym → Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble (bOf p.1.1) p.2 && Nat.ble p.2 8388608) &&
  (match v3hfFlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem v3hfCheckFlatBy_sound {fns : List Fn} {tfs : List TFlatFn} {bOf : Sym → Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : v3hfCheckFlatBy tfs bOf p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bOf p.1.1 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v3hfCheckFlatBy] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v3hfFlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨tf.toFn, hflat ▸ List.mem_map_of_mem (v3hfFlatAt?_mem hget), rfl, rfl, rfl,
        Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle
      change bd + 8 ≤ 2 ^ 64; omega

private def v3hfCheckSigBy (sigs : List SigEntry) (bOf : Sym → Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble (bOf p.1.1) p.2 && Nat.ble p.2 8388608) &&
  (match v3hfSigAt? sigs idx with
   | some s => SigEntry.beq s p.1
   | none => false)

private theorem v3hfCheckSigBy_sound {fns : List Fn} {sigs : List SigEntry} {bOf : Sym → Nat}
    (hsigEq : fns.map Fn.sig = sigs) {p : SigEntry × Nat} {idx : Nat}
    (h : v3hfCheckSigBy sigs bOf p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bOf p.1.1 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v3hfCheckSigBy] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v3hfSigAt? sigs idx with
  | none => rw [hget] at hsig; cases hsig
  | some s =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    have hmem : s ∈ fns.map Fn.sig := hsigEq ▸ v3hfSigAt?_mem hget
    obtain ⟨fn, hfn, hfsig⟩ := List.mem_map.mp hmem
    cases p with | mk sp bd => cases sp with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      have h1 : fn.name = nm := congrArg Prod.fst hfsig
      have h2 : fn.as = as := congrArg (fun x => x.2.1) hfsig
      have h3 : fn.rs = rs := congrArg (fun x => x.2.2) hfsig
      refine ⟨⟨fn, hfn, h1, h2, h3, Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle
      change bd + 8 ≤ 2 ^ 64; omega

theorem v3hf_extEq {ext : List (SigEntry × Nat)} (h : (ext.map (·.1.1)).Nodup) :
    ∀ p ∈ ext, ∀ q ∈ ext, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq hnm
  induction ext with
  | nil => nomatch hp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    cases hp with
    | head =>
      cases hq with
      | head => rfl
      | tail _ hqm => exact absurd (hnm ▸ List.mem_map_of_mem hqm) h.1
    | tail _ hpm =>
      cases hq with
      | head => exact absurd (hnm.symm ▸ List.mem_map_of_mem hpm) h.1
      | tail _ hqm => exact ih h.2 hpm hqm

theorem v3hf_extDisj {ext : List (SigEntry × Nat)} {fns : List Fn}
    (h : (ext.map (·.1.1) ++ fns.map Fn.name).Nodup) :
    ∀ p ∈ ext, p.1.1 ∉ fns.map Fn.name := fun p hp hf =>
  (List.nodup_append.mp h).2.2 p.1.1 (List.mem_map_of_mem hp) p.1.1 hf rfl

theorem v3hf_isInfixAt_17 {α : Type _}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 tail p : List α}
    (h : p = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++
             c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ tail) :
    (∃ k, c0.IsInfixAt p k) ∧ (∃ k, c1.IsInfixAt p k) ∧ (∃ k, c2.IsInfixAt p k) ∧
    (∃ k, c3.IsInfixAt p k) ∧ (∃ k, c4.IsInfixAt p k) ∧ (∃ k, c5.IsInfixAt p k) ∧
    (∃ k, c6.IsInfixAt p k) ∧ (∃ k, c7.IsInfixAt p k) ∧ (∃ k, c8.IsInfixAt p k) ∧
    (∃ k, c9.IsInfixAt p k) ∧ (∃ k, c10.IsInfixAt p k) ∧ (∃ k, c11.IsInfixAt p k) ∧
    (∃ k, c12.IsInfixAt p k) ∧ (∃ k, c13.IsInfixAt p k) ∧ (∃ k, c14.IsInfixAt p k) ∧
    (∃ k, c15.IsInfixAt p k) ∧ (∃ k, c16.IsInfixAt p k) := by
  have hL : ∀ (pre mid suf : List α), p = pre ++ mid ++ suf → ∃ k, mid.IsInfixAt p k :=
    fun pre mid suf heq => ⟨pre.length, suf, by rw [heq, List.append_assoc, List.drop_left]⟩
  refine ⟨hL [] c0 _ (by simpa [List.append_assoc] using h),
    hL c0 c1 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1) c2 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2) c3 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3) c4 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4) c5 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5) c6 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6) c7 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7) c8 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8) c9 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9) c10 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10) c11 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11) c12 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12) c13 _
      (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13)
      c14 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
        c14) c15 _ (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
        c14 ++ c15) c16 _ (by simpa [List.append_assoc] using h)⟩

theorem v3hf_isInfixAt_sub {α : Type _} {a b p : List α} {k : Nat}
    (hab : ∃ pre suf, a = pre ++ b ++ suf) (ha : a.IsInfixAt p k) :
    ∃ k', b.IsInfixAt p k' := by
  obtain ⟨pre, suf, rfl⟩ := hab
  obtain ⟨tail, htail⟩ := ha
  refine ⟨k + pre.length, suf ++ tail, ?_⟩
  rw [← List.drop_drop, ← htail, List.append_assoc, List.append_assoc, List.drop_left]

private theorem v3hf_mem_union_comm {a b : Mem 64} (hd : a.inter b = ∅) :
    a.union b = b.union a := by
  apply ExtHashMap.ext_getElem?; intro k
  simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
  by_cases h1 : k ∈ b
  · have h2 : k ∉ a := fun ha =>
      ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨ha, h1⟩)
    rw [ExtHashMap.getElem?_eq_none h2, Option.none_or]
    cases hget : b[k]? with
    | none => rw [ExtHashMap.mem_iff_isSome_getElem?, hget] at h1; cases h1
    | some _ => simp
  · rw [ExtHashMap.getElem?_eq_none h1, Option.or_none, Option.none_or]

theorem v3hf_env_le_unframe_frameRo (ro : RoState) {Γ : Env}
    (hnoex : ∀ g as bs xs m Q X, Γ g as bs xs m Q X → Γ g as bs xs m Q (fun _ _ _ _ => False)) :
    Env.le Γ (unframeEnv ro.mem (frameRoEnv ro Γ)) := by
  intro g as bs xs m Q X hΓ hdisj
  refine ⟨m, Q, sep_cast (sep_iff.mpr ⟨m, ro.mem, rfl, hdisj, rfl, rfl⟩) (sep_comm _ _),
    hnoex g as bs xs m Q X hΓ, fun _ _ hm' => sep_cast hm' (sep_comm _ _)⟩

theorem v3hf_linkedCert_fnSpecRo {mod : LeanQbe.T.Module} {ext₀ : List (SigEntry × Nat)}
    {maxBound : Nat}
    (cert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean mod ext₀ [] 0 maxBound)
    {h : x64Target.mach.Host} {ro : RoState} {Γ : RoState → Env} {k₀ : Nat}
    (hnoex : ∀ g as bs xs m Q X,
      Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
    (hc : cert.code.IsInfixAt (x64Target.mach.prog h) k₀) (hu : x64Target.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hlegMod : ∀ f ∈ mod.fns,
      x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ ro f.name f.as f.rs xs m Q X →
      Func.wp (Γ ro) f.body xs m Q X)
    (hext : ∀ p ∈ ext₀,
      x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ mod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2))
    (hext_uniq : (∀ p ∈ ext₀, ∀ q ∈ ext₀, p.1.1 = q.1.1 → p.2 = q.2) ∧
      ∀ p ∈ ext₀, p.1.1 ∉ mod.fns.map Fn.name) :
    ∀ g ∈ mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) (cert.bound g.name) 0 := by
  have hwpFr : ∀ f ∈ mod.fns, ∀ xs m Q X,
      frameRoEnv ro (Γ ro) f.name f.as f.rs xs m Q X →
      Func.wp (frameRoEnv ro (Γ ro)) f.body xs m Q X := by
    intro f hf xs m Q X ⟨m_mut, Q_mut, hsep, hS, hQ⟩
    rcases sep_iff.mp hsep with ⟨_, _, rfl, hdisj, rfl, rfl⟩
    have hdisjS : m_mut.inter ro.mem = ∅ := by
      apply ExtHashMap.eq_empty_iff_forall_not_mem.mpr
      intro k hk
      exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj k
        (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk ⊢; exact ⟨hk.2, hk.1⟩)
    rw [v3hf_mem_union_comm hdisj]
    have hfr := Func.wp_frame (r := ro.mem) (Γ₁ := Γ ro) (Γ₂ := frameRoEnv ro (Γ ro))
      (fun g as' bs' args m₁ P E hd hG =>
        v3hf_env_le_unframe_frameRo ro hnoex g as' bs' args m₁ P E hG hd)
      (hwf f hf) hdisjS (hwp f hf xs m_mut Q_mut _ hS)
    unfold Func.wp at hfr ⊢
    exact wp_mono (fun vs m' hm => hQ vs m' (sep_cast hm (sep_comm _ _)))
      (fun g cs ys m' hm => by
        rcases sep_iff.mp hm with ⟨_, _, _, _, hF, _⟩; exact False.elim hF) _ _ hfr
  have hExtFr : ∀ p ∈ ext₀,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule mod (frameRoEnv ro (Γ ro)))
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hspec, has, hrs, huniq⟩ := hext p hp
    have hnotmem := hext_uniq.2 p hp
    refine fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) ?_ has hrs
      (fnSpec_frameRoSpec_of_fnSpecRo hspec)
    intro e he hnm
    rcases List.mem_append.mp he with hf | hex
    · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hf
      exact absurd (hnm ▸ List.mem_map_of_mem hfn) hnotmem
    · obtain ⟨ex, hexm, rfl⟩ := List.mem_map.mp hex
      exact huniq ex hexm hnm
  intro g hg
  have hraw := (cert.fnSpec h (frameRoEnv ro (Γ ro)) k₀ hc hu hacyc hwf hwpFr hExtFr hext_uniq
    (fun _ hx => nomatch hx) hg).2
  obtain ⟨has, hrs⟩ := hlegMod g hg
  have hfnSpec : x64Target.FnSpec h g.name (frameRoEnv ro (Γ ro) g.name g.as g.rs)
      (cert.bound g.name) 0 := by
    intro args m Q X hG s ra R hargs hra hsp hm
    let args' : Tup Val (x64LegalTarget.legalSig g.as) := cast (congrArg (Tup Val) has.symm) args
    let Q' : Post (x64LegalTarget.legalSig g.rs) :=
      fun ys m' => Q (cast (congrArg (Tup Val) hrs) ys) m'
    have hmemSig : g.sig ∈ mod.sigs := List.mem_append_left _ (List.mem_map_of_mem hg)
    have hle : legalEnv x64LegalTarget (Env.ofModule mod (frameRoEnv ro (Γ ro)))
        g.name (x64LegalTarget.legalSig g.as) (x64LegalTarget.legalSig g.rs)
        args' m Q' (fun _ _ _ _ => False) := by
      refine ⟨g.as, g.rs, rfl, rfl, args, Q, (fun _ _ _ _ => False), ?_, ?_, ?_, hmemSig, ?_⟩
      · rw [cast_eq]; exact encodeTup_eq_cast_of_legalSig_eq has args
      · rintro r m₁ ⟨xs, rfl, hq⟩
        dsimp only [Q']
        rw [cast_eq, encodeTup_eq_cast_of_legalSig_eq hrs xs]
        simpa [cast_cast] using hq
      · rintro _ _ _ _ ⟨_, _, _, _, hF⟩; exact False.elim hF
      · rcases hG with ⟨m_mut, Q_mut, hsep, hS, hQ⟩
        exact ⟨m_mut, Q_mut, hsep, hS, hQ⟩
    have hargs' : x64Target.ArgsIn args' s := (x64Target.argsIn_cast has.symm args s).mpr hargs
    refine eventually_weaken _ _ _ _ ?_ (hraw args' m Q' _ hle s ra R hargs' hra hsp hm)
    rintro st (⟨hpc, rets', m1, hP, hrets', hrest, hm1⟩ | ⟨_, _, _, _, hF, _⟩)
    · exact Or.inl ⟨hpc, cast (congrArg (Tup Val) hrs) rets', m1, hP,
        (x64Target.retsIn_cast hrs rets' (x64Target.mach.data st)).mpr hrets', hrest, hm1⟩
    · exact False.elim hF
  refine fnSpecRo_of_fnSpec_framed hfnSpec ?_
  intro args m_mut Q X hdisj hG
  refine ⟨m_mut, Q, sep_cast (sep_iff.mpr ⟨m_mut, ro.mem, rfl, hdisj, rfl, rfl⟩) (sep_comm _ _),
    hnoex _ _ _ _ _ _ _ hG, fun _ _ hm => sep_cast hm (sep_comm _ _)⟩

/-! ## 3. Extern Lookup Tables, Acyclicity, & Nodup Witnesses -/

private meta def findIdxOf (names : List String) (s : String) : Option Nat :=
  let rec go : List String → Nat → Option Nat
    | [], _ => none | x :: xs, i => if x == s then some i else go xs (i + 1)
  go names 0

private meta def mkTaggedSrc (ext : List (SigEntry × Nat)) (pools : List (List String)) :
    Lean.MetaM Lean.Expr := do
  let mut out : List (Nat × Nat) := []
  for p in ext do
    let mut found : Option (Nat × Nat) := none
    for (pool, tid) in pools.zipIdx do
      if found.isNone then
        if let some idx := findIdxOf pool p.1.1 then
          found := some (tid, idx)
    match found with
    | some ti => out := out ++ [ti]
    | none => throwError "v3hf mkTaggedSrc: unresolved extern {p.1.1}"
  return Lean.toExpr out

private meta def mkTaggedNamesSrc (extNames : List String) (pools : List (List String)) :
    Lean.MetaM Lean.Expr := do
  let mut out : List (Nat × Nat) := []
  for nm in extNames do
    let mut found : Option (Nat × Nat) := none
    for (pool, tid) in pools.zipIdx do
      if found.isNone then
        if let some idx := findIdxOf pool nm then
          found := some (tid, idx)
    match found with
    | some ti => out := out ++ [ti]
    | none => throwError "v3hf mkTaggedNamesSrc: unresolved extern {nm}"
  return Lean.toExpr out

private def v3hfL2AndExtBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst)
private def v3hfExt1bAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AccX64Ext0.map (·.1.1) ++ lkSfAccHookMod.fns.map Fn.name)
private def v3hfExt2nbAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2NbHelperX64Ext0.map (·.1.1) ++ lkSfV2NbHelperMod.fns.map Fn.name)
private def v3hfExtCbCoreAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2CbCoreX64Ext0.map (·.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name)
private def v3hfExtPre12AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AdX64Ext0.map (·.1.1) ++ lkSfV3AdPre12Mod.fns.map Fn.name)
private def v3hfExtMid23AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (((lkSfV2AdLayer_fns.take 17).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1) ++
     lkSfV3AdMid23Mod.fns.map Fn.name)
private def v3hfExtNestedAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV3NestedX64Ext0.map (·.1.1) ++ lkSfV3NestedMod.fns.map Fn.name)
private def v3hfExtHfCbAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV3HfCbX64Ext0.map (·.1.1) ++ lkSfV3HfCbMod.fns.map Fn.name)
private def v3hfExtPost68AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (((lkSfV2AdLayer_fns.take 40).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1) ++
     lkSfV3AdPost68Mod.fns.map Fn.name)
private def v3hfExtOwnEntry10AndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfV3EntryX64Ext0.map (·.1.1) ++ lkSfV3OwnEntry10Mod.fns.map Fn.name)
private def v3hfExtHfDriverAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfV3HfDriverX64Ext0.map (·.1.1) ++ lkSfV3HfDriverMod.fns.map Fn.name)

theorem v3hfL2AndExt_nodup :
    (lkSfV2TcX64FlatFns.map TFlatFn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst).Nodup :=
  nodup_of_left_inv (fun s => v3hfL2AndExtBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExt1b_nodup :
    (lkSfV2AccX64Ext0.map (·.1.1) ++ lkSfAccHookMod.fns.map Fn.name).Nodup := by
  rw [v3hfAcc_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExt1bAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExt2nb_nodup :
    (lkSfV2NbHelperX64Ext0.map (·.1.1) ++ lkSfV2NbHelperMod.fns.map Fn.name).Nodup := by
  rw [v3hfNb_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExt2nbAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtSync_nodup :
    (lkSfV2SyncX64PlainExt0.map (·.1.1) ++ lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV2SyncX64PlainExt0.map (·.1.1) ++ lkSfV2SyncMod.fns.map Fn.name) = true)
theorem v3hfExtCbCore_nodup :
    (lkSfV2CbCoreX64Ext0.map (·.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name).Nodup := by
  rw [lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtCbCoreAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtAccelCb_nodup :
    (lkSfV2AccelCbX64Ext0.map (·.1.1) ++ lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV2AccelCbX64Ext0.map (·.1.1) ++ lkSfV2AccelCbMod.fns.map Fn.name) = true)
theorem v3hfExtDec_nodup :
    (lkSfV3DecX64Ext0.map (·.1.1) ++ lkSfV3DecMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3DecX64Ext0.map (·.1.1) ++ lkSfV3DecMod.fns.map Fn.name) = true)
theorem v3hfExtPre12_nodup :
    (lkSfV2AdX64Ext0.map (·.1.1) ++ lkSfV3AdPre12Mod.fns.map Fn.name).Nodup := by
  rw [v3hfPre12_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtPre12AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtMid23_nodup :
    (lkSfV2AdX64_ext17.map (·.1.1) ++ lkSfV3AdMid23Mod.fns.map Fn.name).Nodup := by
  rw [v3hfMid23_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtMid23AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtNested_nodup :
    (lkSfV3NestedX64Ext0.map (·.1.1) ++ lkSfV3NestedMod.fns.map Fn.name).Nodup := by
  rw [v3hfNested_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtNestedAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtHfCb_nodup :
    (lkSfV3HfCbX64Ext0.map (·.1.1) ++ lkSfV3HfCbMod.fns.map Fn.name).Nodup := by
  rw [v3hfCb_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtHfCbAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtPost68_nodup :
    (lkSfV2AdX64_ext40.map (·.1.1) ++ lkSfV3AdPost68Mod.fns.map Fn.name).Nodup := by
  rw [v3hfPost68_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtPost68AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtOwnEntry10_nodup :
    (lkSfV3EntryX64Ext0.map (·.1.1) ++ lkSfV3OwnEntry10Mod.fns.map Fn.name).Nodup := by
  rw [v3hfOwnEntry10_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtOwnEntry10AndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtHfDriver_nodup :
    (lkSfV3HfDriverX64Ext0.map (·.1.1) ++ lkSfV3HfDriverMod.fns.map Fn.name).Nodup := by
  rw [v3hfDriver_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v3hfExtHfDriverAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
theorem v3hfExtIndTcWrap_nodup :
    (lkSfV3IndTcWrapX64Ext0.map (·.1.1) ++ lkSfV3IndTcWrapMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3IndTcWrapX64Ext0.map (·.1.1) ++ lkSfV3IndTcWrapMod.fns.map Fn.name) = true)
theorem v3hfExtIndEntry_nodup :
    (lkSfV3IndEntryX64Ext0.map (·.1.1) ++ lkSfV3IndEntryMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3IndEntryX64Ext0.map (·.1.1) ++ lkSfV3IndEntryMod.fns.map Fn.name) = true)
theorem v3hfExtGuardCb_nodup :
    (lkSfV3GuardCbX64Ext0.map (·.1.1) ++ lkSfV3GuardCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl :
    listNodup (lkSfV3GuardCbX64Ext0.map (·.1.1) ++ lkSfV3GuardCbMod.fns.map Fn.name) = true)

theorem v3hfNb_fns_nodup : (lkSfV2NbHelperMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExt2nb_nodup).2.1
theorem v3hfSync_fns_nodup : (lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtSync_nodup).2.1
theorem v3hfCbCore_fns_nodup : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtCbCore_nodup).2.1
theorem v3hfAccelCb_fns_nodup : (lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtAccelCb_nodup).2.1
theorem v3hfPre12_fns_nodup : (lkSfV3AdPre12Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtPre12_nodup).2.1
theorem v3hfMid23_fns_nodup : (lkSfV3AdMid23Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtMid23_nodup).2.1
theorem v3hfNested_fns_nodup : (lkSfV3NestedMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtNested_nodup).2.1
theorem v3hfHfCb_fns_nodup : (lkSfV3HfCbMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtHfCb_nodup).2.1
theorem v3hfPost68_fns_nodup : (lkSfV3AdPost68Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtPost68_nodup).2.1
theorem v3hfOwnEntry10_fns_nodup : (lkSfV3OwnEntry10Mod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtOwnEntry10_nodup).2.1
theorem v3hfHfDriver_fns_nodup : (lkSfV3HfDriverMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v3hfExtHfDriver_nodup).2.1

theorem v3hfDec_acyc : lkSfV3DecMod.checkAcyclic = true := by t_kernel_rfl
theorem v3hfIndTcWrap_acyc : lkSfV3IndTcWrapMod.checkAcyclic = true := by t_kernel_rfl
theorem v3hfIndEntry_acyc : lkSfV3IndEntryMod.checkAcyclic = true := by t_kernel_rfl
theorem v3hfGuardCb_acyc : lkSfV3GuardCbMod.checkAcyclic = true := by t_kernel_rfl

private theorem v3hf_legalSig_of_all {fns : List Fn}
    (h : fns.all (fun f =>
      (x64LegalTarget.legalSig f.as == f.as) && (x64LegalTarget.legalSig f.rs == f.rs)) = true) :
    ∀ f ∈ fns, x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  intro f hf
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp h f hf)
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩

theorem v3hfDec_leg : ∀ f ∈ lkSfV3DecMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3hf_legalSig_of_all (by t_kernel_rfl)
theorem v3hfIndTcWrap_leg : ∀ f ∈ lkSfV3IndTcWrapMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3hf_legalSig_of_all (by t_kernel_rfl)
theorem v3hfIndEntry_leg : ∀ f ∈ lkSfV3IndEntryMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3hf_legalSig_of_all (by t_kernel_rfl)
theorem v3hfGuardCb_leg : ∀ f ∈ lkSfV3GuardCbMod.fns,
    x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs :=
  v3hf_legalSig_of_all (by t_kernel_rfl)

theorem v3hf_tcWf {M : List Fn}
    (hflat : ∀ f ∈ M, f ∈ lkSfV2TcX64FlatFns.map TFlatFn.toFn) :
    ∀ f ∈ M, f.Wf := fun f hf => by
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp (hflat f hf); exact Func.wf_of_denote tf.body rfl

theorem v3hf_tcLeg {M : List Fn}
    (hflat : ∀ f ∈ M, f ∈ lkSfV2TcX64FlatFns.map TFlatFn.toFn) :
    ∀ f ∈ M, x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  have hc : lkSfV2TcX64FlatFns.all (fun tf =>
      (x64LegalTarget.legalSig tf.as == tf.as) &&
      (x64LegalTarget.legalSig tf.rs == tf.rs)) = true := by t_kernel_rfl
  intro f hf; obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp (hflat f hf)
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc tf htf)
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩

private theorem v3hf_checkExtLegalUniq {ext : List (SigEntry × Nat)} {exts : List Extern}
    (h : ext.all (fun p =>
      (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2) &&
      exts.all (fun e =>
        if e.name == p.1.1 then (e.as == p.1.2.1) && (e.rs == p.1.2.2) else true)) = true) :
    ∀ p ∈ ext,
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ exts, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) := by
  intro p hp
  have hc := List.all_eq_true.mp h p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp hc
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp h1
  refine ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hr, fun e he hnm => ?_⟩
  have h2 := List.all_eq_true.mp hall e he
  rw [hnm] at h2
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
  exact h2

theorem v3hfDec_extLegalUniq : ∀ p ∈ lkSfV3DecX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3DecMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3hf_checkExtLegalUniq (ext := lkSfV3DecX64Ext0) (exts := lkSfV3DecMod.externs) (by t_kernel_rfl)

theorem v3hfIndTcWrap_extLegalUniq : ∀ p ∈ lkSfV3IndTcWrapX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3IndTcWrapMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3hf_checkExtLegalUniq (ext := lkSfV3IndTcWrapX64Ext0) (exts := lkSfV3IndTcWrapMod.externs)
    (by t_kernel_rfl)

theorem v3hfIndEntry_extLegalUniq : ∀ p ∈ lkSfV3IndEntryX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3IndEntryMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3hf_checkExtLegalUniq (ext := lkSfV3IndEntryX64Ext0) (exts := lkSfV3IndEntryMod.externs)
    (by t_kernel_rfl)

theorem v3hfGuardCb_extLegalUniq : ∀ p ∈ lkSfV3GuardCbX64Ext0,
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV3GuardCbMod.externs, e.name = p.1.1 → e.as = p.1.2.1 ∧ e.rs = p.1.2.2) :=
  v3hf_checkExtLegalUniq (ext := lkSfV3GuardCbX64Ext0) (exts := lkSfV3GuardCbMod.externs)
    (by t_kernel_rfl)

theorem v3hf_mid23_fns_decomp :
    lkSfV3AdMid23Mod.fns =
      (lkSfV2IndHelperSrc_fns.drop 13 ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
       lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns := by
  have h1 : lkSfV2AdLayer_fns =
      (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 13) ++
      ((lkSfV2IndHelperSrc_fns.drop 13 ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns) ++
      lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2SimpleInd_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
    rw [← List.append_assoc (lkSfV2IndHelperSrc_fns.take 13), List.take_append_drop]
  have hlen17 : (lkSfV2SyncSrc_fns ++ lkSfV2IndHelperSrc_fns.take 13).length = 17 := by
    simp only [List.length_append, List.length_take]
    have h4 : lkSfV2SyncSrc_fns.length = 4 := rfl
    have h17 : lkSfV2IndHelperSrc_fns.length = 17 := rfl
    omega
  have hlen23 :
      ((lkSfV2IndHelperSrc_fns.drop 13 ++ lkSfV2IndCheckSrc_fns ++ lkSfV2IndBuildSrc_fns ++
        lkSfV2IndEntrySrc_fns ++ lkSfV2GuardSrc_fns) ++ lkSfV2AdCbSrc_fns).length = 23 := by
    simp only [List.length_append, List.length_drop]
    have h17 : lkSfV2IndHelperSrc_fns.length = 17 := rfl
    have h6 : lkSfV2IndCheckSrc_fns.length = 6 := rfl
    have h2 : lkSfV2IndBuildSrc_fns.length = 2 := rfl
    have h3 : lkSfV2IndEntrySrc_fns.length = 3 := rfl
    have h4a : lkSfV2GuardSrc_fns.length = 4 := rfl
    have h4b : lkSfV2AdCbSrc_fns.length = 4 := rfl
    omega
  change (lkSfV2AdLayer_fns.drop 17).take 23 = _
  rw [h1, List.append_assoc, ← hlen17, List.drop_left, ← hlen23, List.take_left]

/-! ## 4. Tagged Extern Membership Witnesses (All `18` Segment Boundaries) -/

private def v3hfExt1bSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2AccX64Ext0 [lkSfRtLiveMod.fns.map Fn.name]
private def v3hfExt2PlainSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2TcX64PlainExtBounds
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name]
private def v3hfExt2Src : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2TcX64ExtBounds [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name]
private def v3hfExt2nbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2NbHelperX64Ext0 [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name]
private def v3hfExtSyncSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2SyncX64PlainExt0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name]
private def v3hfExtCbCoreSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2CbCoreX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name,
     lkSfV2SyncMod.fns.map Fn.name]
private def v3hfExtAccelCbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2AccelCbX64Ext0 [lkSfV2CbCoreMod.fns.map Fn.name]
private def v3hfExtDecSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3DecX64Ext0 [lkSfRtLiveMod.fns.map Fn.name]
private def v3hfExtPre12Src : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV2AdX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name]
private def v3hfExtIndTcWrapSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3IndTcWrapX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name]
private def v3hfExtMid23Src : List (Nat × Nat) := by_elab
  mkTaggedNamesSrc
    (((lkSfV2AdLayer_fns.take 17).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1))
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3IndTcWrapMod.fns.map Fn.name]
private def v3hfExtIndEntrySrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3IndEntryX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3IndTcWrapMod.fns.map Fn.name,
     lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3hfExtNestedSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3NestedX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV3AdPre12Mod.fns.map Fn.name,
     lkSfV3IndTcWrapMod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name,
     lkSfV3IndEntryMod.fns.map Fn.name]
private def v3hfExtGuardCbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3GuardCbX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3hfExtHfCbSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3HfCbX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3hfExtPost68Src : List (Nat × Nat) := by_elab
  mkTaggedNamesSrc
    (((lkSfV2AdLayer_fns.take 40).map Fn.name).reverse ++ lkSfV2AdX64Ext0.map (·.1.1))
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelperMod.fns.map Fn.name,
     lkSfV3AdPre12Mod.fns.map Fn.name, lkSfV3IndTcWrapMod.fns.map Fn.name,
     lkSfV3AdMid23Mod.fns.map Fn.name]
private def v3hfExtOwnEntry10Src : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3EntryX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfV3DecMod.fns.map Fn.name,
     lkSfAccHookMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV2NbHelperMod.fns.map Fn.name, lkSfV3AdPre12Mod.fns.map Fn.name,
     lkSfV3IndTcWrapMod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name,
     lkSfV3IndEntryMod.fns.map Fn.name, lkSfV3GuardCbMod.fns.map Fn.name,
     lkSfV3AdPost68Mod.fns.map Fn.name]
private def v3hfExtHfDriverSrc : List (Nat × Nat) := by_elab
  mkTaggedSrc lkSfV3HfDriverX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfV3DecMod.fns.map Fn.name,
     lkSfAccHookMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV2NbHelperMod.fns.map Fn.name, lkSfV3AdPre12Mod.fns.map Fn.name,
     lkSfV3IndTcWrapMod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name,
     lkSfV3IndEntryMod.fns.map Fn.name, lkSfV3NestedMod.fns.map Fn.name,
     lkSfV3GuardCbMod.fns.map Fn.name, lkSfV3HfCbMod.fns.map Fn.name,
     lkSfV3AdPost68Mod.fns.map Fn.name, lkSfV3OwnEntry10Mod.fns.map Fn.name]

theorem v3hf_hExt1bMem : ∀ p ∈ lkSfV2AccX64Ext0,
    (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p t => v3hfCheckFlat lkSfRtX64AllFlat 1280 p t.2)
      lkSfV2AccX64Ext0 v3hfExt1bSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  exact v3hfCheckFlat_sound v3hfRt_fns_eq_flat h

private theorem v3hf_hExt2Aux {ext : List (SigEntry × Nat)} {src : List (Nat × Nat)} {b1b : Nat}
    (hc : v3hfCheckZip (fun p tag =>
      (match tag.1 with
       | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
       | _ => v3hfCheckFlat lkSfV2AccX64AllFlat b1b p tag.2) &&
      (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2) &&
      lkSfV2TcX64ExtSigs.all (fun s =>
        if s.1 == p.1.1 then (s.2.1 == p.1.2.1) && (s.2.2 == p.1.2.2) else true))
      ext src = true) :
    ∀ p ∈ ext,
      ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1b ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h2, hrs⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨hsrc, has⟩ := Bool.and_eq_true _ _ |>.mp h2
  have huniq : ∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e hm heq; have hs := List.all_eq_true.mp hall e hm; rw [heq] at hs
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs; exact hs
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat hsrc
    exact ⟨Or.inl hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩
  | succ _ =>
    obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat hsrc
    exact ⟨Or.inr hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩

theorem v3hf_hExt2PlainMem : ∀ p ∈ lkSfV2TcX64PlainExtBounds,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2)) ∧
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 :=
  v3hf_hExt2Aux (b1b := 1536) (ext := lkSfV2TcX64PlainExtBounds)
    (src := v3hfExt2PlainSrc) (by t_kernel_rfl)

theorem v3hf_hExt2Mem : ∀ p ∈ lkSfV2TcX64ExtBounds,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2)) ∧
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 :=
  v3hf_hExt2Aux (b1b := 4063232) (ext := lkSfV2TcX64ExtBounds)
    (src := v3hfExt2Src) (by t_kernel_rfl)

theorem v3hf_hExt2nbMem : ∀ p ∈ lkSfV2NbHelperX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        1536 ≤ p.2 ∧ lkSfV2AccX64Cert.bound f.name ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | _ => v3hfCheckFlat lkSfV2AccX64AllFlat 1536 p tag.2 &&
             Nat.ble ((lookupFnBound lkSfV2AccX64AllBnds p.1.1).getD 0) p.2)
      lkSfV2NbHelperX64Ext0 v3hfExt2nbSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ _ =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨⟨f, hf, hnm, ha, hr, hb1⟩, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h1
    have hb2 : lkSfV2AccX64Cert.bound f.name ≤ p.2 := by
      rw [hnm]; change (lookupFnBound (lkSfV2AccX64AllBnds ++ []) p.1.1).getD 0 ≤ p.2
      rw [List.append_nil]; exact Nat.le_of_ble_eq_true h2
    exact ⟨Or.inr ⟨f, hf, hnm, ha, hr, hb1, hb2⟩, hfit⟩

theorem v3hf_hExtSyncMem : ∀ p ∈ lkSfV2SyncX64PlainExt0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | _ => v3hfCheckFlat lkSfV2TcX64FlatFns 3932160 p tag.2)
      lkSfV2SyncX64PlainExt0 v3hfExtSyncSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ _ =>
    obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
    exact ⟨Or.inr hf, hfit⟩

theorem v3hf_hExtCbCoreMem : ∀ p ∈ lkSfV2CbCoreX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV2SyncMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3936256 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2AccX64AllFlat 1536 p tag.2
      | 2 => v3hfCheckFlat lkSfV2TcX64FlatFns 3932160 p tag.2
      | 3 => v3hfCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | _ => v3hfCheckFlat lkSfV2SyncX64PlainAllFlat 3936256 p tag.2)
      lkSfV2CbCoreX64Ext0 v3hfExtCbCoreSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNb_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ _ =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound
            (lkSfV2SyncX64PlainMatMod_fns_eq.symm.trans lkSfV2SyncX64PlainMatMod_fns_flat_eq) h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hf))), hfit⟩

theorem v3hf_hExtAccelCbMem : ∀ p ∈ lkSfV2AccelCbX64Ext0,
    (∃ f ∈ lkSfV2CbCoreMod.fns,
      f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4000000 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p t => v3hfCheckFlat lkSfV2CbCoreX64AllFlat 4000000 p t.2)
      lkSfV2AccelCbX64Ext0 v3hfExtAccelCbSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  exact v3hfCheckFlat_sound
    (lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq) h

theorem v3hf_hExtDecMem : ∀ p ∈ lkSfV3DecX64Ext0,
    (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p t => v3hfCheckFlat lkSfRtX64AllFlat 1280 p t.2)
      lkSfV3DecX64Ext0 v3hfExtDecSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  exact v3hfCheckFlat_sound v3hfRt_fns_eq_flat h

theorem v3hf_hExtPre12Mem : ∀ p ∈ lkSfV2AdX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | _ => v3hfCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2)
      lkSfV2AdX64Ext0 v3hfExtPre12Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ _ =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNb_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

theorem v3hf_hExtIndTcWrapMem : ∀ p ∈ lkSfV3IndTcWrapX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | _ => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2)
      lkSfV3IndTcWrapX64Ext0 v3hfExtIndTcWrapSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ _ =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
      exact ⟨Or.inr (Or.inr hf), hfit⟩

theorem v3hf_hExtMid23Mem : ∀ p ∈ lkSfV2AdX64_ext17,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 3 => v3hfCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 4 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | _ => v3hfCheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p tag.2)
      lkSfV2AdX64_ext17 v3hfExtMid23Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNb_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ _ =>
            obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndTcWrap_sigs_eq h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf)))), hfit⟩

theorem v3hf_hExtIndEntryMem : ∀ p ∈ lkSfV3IndEntryX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 2 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | 3 => v3hfCheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p tag.2
      | _ => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2)
      lkSfV3IndEntryX64Ext0 v3hfExtIndEntrySrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndTcWrap_sigs_eq h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ _ =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hf))), hfit⟩

theorem v3hf_hExtNestedMem : ∀ p ∈ lkSfV3NestedX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndEntryMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192000 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 3 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | 4 => v3hfCheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p tag.2
      | 5 => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2
      | _ => v3hfCheckSigBy v3hfIndEntrySigsLit (fun _ => 8192000) p tag.2)
      lkSfV3NestedX64Ext0 v3hfExtNestedSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndTcWrap_sigs_eq h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ _ =>
              obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndEntry_sigs_eq h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))), hfit⟩

theorem v3hf_hExtGuardCbMem : ∀ p ∈ lkSfV3GuardCbX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 2 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | _ => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2)
      lkSfV3GuardCbX64Ext0 v3hfExtGuardCbSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ _ =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

theorem v3hf_hExtHfCbMem : ∀ p ∈ lkSfV3HfCbX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 2 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | _ => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2)
      lkSfV3HfCbX64Ext0 v3hfExtHfCbSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ _ =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

theorem v3hf_hExtPost68Mem : ∀ p ∈ lkSfV2AdX64_ext40,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 3 => v3hfCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 4 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | 5 => v3hfCheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p tag.2
      | _ => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2)
      lkSfV2AdX64_ext40 v3hfExtPost68Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNb_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndTcWrap_sigs_eq h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ _ =>
              obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf))))), hfit⟩

theorem v3hf_hExtOwnEntry10Mem : ∀ p ∈ lkSfV3EntryX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV3DecMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndEntryMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8257536 ≤ p.2) ∨
     (∃ f ∈ lkSfV3GuardCbMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfGuardCbBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPost68Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPost68BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckSigBy v3hfDecSigsLit (fun _ => 2048) p tag.2
      | 2 => v3hfCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 3 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 4 => v3hfCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 5 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | 6 => v3hfCheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p tag.2
      | 7 => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2
      | 8 => v3hfCheckSigBy v3hfIndEntrySigsLit (fun _ => 8257536) p tag.2
      | 9 => v3hfCheckSigBy v3hfGuardCbSigsLit v3hfGuardCbBndLit p tag.2
      | _ => v3hfCheckFlatBy lkSfV3AdPost68X64AllFlat
               (fun nm => (lookupFnBound v3hfPost68BndsLit nm).getD 0) p tag.2)
      lkSfV3EntryX64Ext0 v3hfExtOwnEntry10Src = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfDec_sigs_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNb_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ t => cases t with
              | zero =>
                obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndTcWrap_sigs_eq h
                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))), hfit⟩
              | succ t => cases t with
                | zero =>
                  obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
                  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl hf))))))), hfit⟩
                | succ t => cases t with
                  | zero =>
                    obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndEntry_sigs_eq h
                    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl hf)))))))), hfit⟩
                  | succ t => cases t with
                    | zero =>
                      obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfGuardCb_sigs_eq h
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hf))))))))), hfit⟩
                    | succ _ =>
                      obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPost68_fns_eq_flat h
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr hf))))))))), hfit⟩

theorem v3hf_hExtHfDriverMem : ∀ p ∈ lkSfV3HfDriverX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfV3DecMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPre12Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndTcWrapMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdMid23Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3IndEntryMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192000 ≤ p.2) ∨
     (∃ f ∈ lkSfV3NestedMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8257536 ≤ p.2) ∨
     (∃ f ∈ lkSfV3GuardCbMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        v3hfGuardCbBndLit p.1.1 ≤ p.2) ∨
     (∃ f ∈ lkSfV3HfCbMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8257536 ≤ p.2) ∨
     (∃ f ∈ lkSfV3AdPost68Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPost68BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ f ∈ lkSfV3OwnEntry10Mod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧
        (lookupFnBound v3hfOwnEntry10BndsLit p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : v3hfCheckZip (fun p tag => match tag.1 with
      | 0 => v3hfCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => v3hfCheckSigBy v3hfDecSigsLit (fun _ => 2048) p tag.2
      | 2 => v3hfCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 3 => v3hfCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | 4 => v3hfCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | 5 => v3hfCheckFlatBy lkSfV3AdPre12X64AllFlat
               (fun nm => (lookupFnBound v3hfPre12BndsLit nm).getD 0) p tag.2
      | 6 => v3hfCheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p tag.2
      | 7 => v3hfCheckFlatBy lkSfV3AdMid23X64AllFlat
               (fun nm => (lookupFnBound v3hfMid23BndsLit nm).getD 0) p tag.2
      | 8 => v3hfCheckSigBy v3hfIndEntrySigsLit (fun _ => 8192000) p tag.2
      | 9 => v3hfCheckFlat lkSfV3NestedX64AllFlat 8257536 p tag.2
      | 10 => v3hfCheckSigBy v3hfGuardCbSigsLit v3hfGuardCbBndLit p tag.2
      | 11 => v3hfCheckFlat lkSfV3HfCbX64AllFlat 8257536 p tag.2
      | 12 => v3hfCheckFlatBy lkSfV3AdPost68X64AllFlat
                (fun nm => (lookupFnBound v3hfPost68BndsLit nm).getD 0) p tag.2
      | _ => v3hfCheckFlatBy lkSfV3OwnEntry10X64AllFlat
               (fun nm => (lookupFnBound v3hfOwnEntry10BndsLit nm).getD 0) p tag.2)
      lkSfV3HfDriverX64Ext0 v3hfExtHfDriverSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := v3hfCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfDec_sigs_eq h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfAcc_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNb_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPre12_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ t => cases t with
              | zero =>
                obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndTcWrap_sigs_eq h
                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))), hfit⟩
              | succ t => cases t with
                | zero =>
                  obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfMid23_fns_eq_flat h
                  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl hf))))))), hfit⟩
                | succ t => cases t with
                  | zero =>
                    obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfIndEntry_sigs_eq h
                    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl hf)))))))), hfit⟩
                  | succ t => cases t with
                    | zero =>
                      obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfNested_fns_eq_flat h
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hf))))))))), hfit⟩
                    | succ t => cases t with
                      | zero =>
                        obtain ⟨hf, hfit⟩ := v3hfCheckSigBy_sound v3hfGuardCb_sigs_eq h
                        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inr (Or.inr (Or.inl hf)))))))))), hfit⟩
                      | succ t => cases t with
                        | zero =>
                          obtain ⟨hf, hfit⟩ := v3hfCheckFlat_sound v3hfCb_fns_eq_flat h
                          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))), hfit⟩
                        | succ t => cases t with
                          | zero =>
                            obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfPost68_fns_eq_flat h
                            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))), hfit⟩
                          | succ _ =>
                            obtain ⟨hf, hfit⟩ := v3hfCheckFlatBy_sound v3hfOwnEntry10_fns_eq_flat h
                            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf)))))))))))), hfit⟩

theorem v3hf_codeSpecOk_singleton {h : x64Target.mach.Host} {ro : RoState} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs} {b : Nat}
    (hca : x64Target.CodeAddrOk h ro) (hfn : x64Target.FnSpecRo h ro nm S b 0)
    {p : BitVec 64} (hp : ro.codeAddr nm = some p) :
    x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p) S b 0 := by
  have haddr : x64Target.mach.ofBits p = x64Target.mach.labelAddr h nm := by
    rw [← hca nm p hp, x64Target.mach.ofBits_addrBits (x64Target.mach.addrValid_labelAddr h nm)]
  rw [haddr]; exact hfn

end

/-! ## 5. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 v3hfRt_fns_eq_flat
#assert_std3 v3hfAcc_fns_eq_flat
#assert_std3 v3hfNb_fns_eq_flat
#assert_std3 v3hfPre12_fns_eq_flat
#assert_std3 v3hfMid23_fns_eq_flat
#assert_std3 v3hfNested_fns_eq_flat
#assert_std3 v3hfCb_fns_eq_flat
#assert_std3 v3hfPost68_fns_eq_flat
#assert_std3 v3hfOwnEntry10_fns_eq_flat
#assert_std3 v3hfDriver_fns_eq_flat
#assert_std3 v3hfDecSigsLit
#assert_std3 v3hfIndTcWrapSigsLit
#assert_std3 v3hfIndEntrySigsLit
#assert_std3 v3hfGuardCbSigsLit
#assert_std3 v3hfDec_sigs_eq
#assert_std3 v3hfIndTcWrap_sigs_eq
#assert_std3 v3hfIndEntry_sigs_eq
#assert_std3 v3hfGuardCb_sigs_eq
#assert_std3 v3hfPre12BndsLit
#assert_std3 v3hfMid23BndsLit
#assert_std3 v3hfPost68BndsLit
#assert_std3 v3hfOwnEntry10BndsLit
#assert_std3 v3hfPre12Bnds_eq
#assert_std3 v3hfMid23Bnds_eq
#assert_std3 v3hfPost68Bnds_eq
#assert_std3 v3hfOwnEntry10Bnds_eq
#assert_std3 v3hfIndTcWrapBndLit
#assert_std3 v3hfIndTcWrap_bound_le_lit
#assert_std3 v3hfGuardNamesLit
#assert_std3 v3hfGuardCbBndLit
#assert_std3 v3hfGuardCb_bound_le_lit
#assert_std3 v3hf_map_name_of_sigs
#assert_std3 v3hf_extEq
#assert_std3 v3hf_extDisj
#assert_std3 v3hf_isInfixAt_17
#assert_std3 v3hf_isInfixAt_sub
#assert_std3 v3hf_env_le_unframe_frameRo
#assert_std3 v3hf_linkedCert_fnSpecRo
#assert_std3 v3hfL2AndExt_nodup
#assert_std3 v3hfExt1b_nodup
#assert_std3 v3hfExt2nb_nodup
#assert_std3 v3hfExtSync_nodup
#assert_std3 v3hfExtCbCore_nodup
#assert_std3 v3hfExtAccelCb_nodup
#assert_std3 v3hfExtDec_nodup
#assert_std3 v3hfExtPre12_nodup
#assert_std3 v3hfExtMid23_nodup
#assert_std3 v3hfExtNested_nodup
#assert_std3 v3hfExtHfCb_nodup
#assert_std3 v3hfExtPost68_nodup
#assert_std3 v3hfExtOwnEntry10_nodup
#assert_std3 v3hfExtHfDriver_nodup
#assert_std3 v3hfExtIndTcWrap_nodup
#assert_std3 v3hfExtIndEntry_nodup
#assert_std3 v3hfExtGuardCb_nodup
#assert_std3 v3hfNb_fns_nodup
#assert_std3 v3hfSync_fns_nodup
#assert_std3 v3hfCbCore_fns_nodup
#assert_std3 v3hfAccelCb_fns_nodup
#assert_std3 v3hfPre12_fns_nodup
#assert_std3 v3hfMid23_fns_nodup
#assert_std3 v3hfNested_fns_nodup
#assert_std3 v3hfHfCb_fns_nodup
#assert_std3 v3hfPost68_fns_nodup
#assert_std3 v3hfOwnEntry10_fns_nodup
#assert_std3 v3hfHfDriver_fns_nodup
#assert_std3 v3hfDec_acyc
#assert_std3 v3hfIndTcWrap_acyc
#assert_std3 v3hfIndEntry_acyc
#assert_std3 v3hfGuardCb_acyc
#assert_std3 v3hfDec_leg
#assert_std3 v3hfIndTcWrap_leg
#assert_std3 v3hfIndEntry_leg
#assert_std3 v3hfGuardCb_leg
#assert_std3 v3hf_tcWf
#assert_std3 v3hf_tcLeg
#assert_std3 v3hfDec_extLegalUniq
#assert_std3 v3hfIndTcWrap_extLegalUniq
#assert_std3 v3hfIndEntry_extLegalUniq
#assert_std3 v3hfGuardCb_extLegalUniq
#assert_std3 v3hf_mid23_fns_decomp
#assert_std3 v3hf_hExt1bMem
#assert_std3 v3hf_hExt2PlainMem
#assert_std3 v3hf_hExt2Mem
#assert_std3 v3hf_hExt2nbMem
#assert_std3 v3hf_hExtSyncMem
#assert_std3 v3hf_hExtCbCoreMem
#assert_std3 v3hf_hExtAccelCbMem
#assert_std3 v3hf_hExtDecMem
#assert_std3 v3hf_hExtPre12Mem
#assert_std3 v3hf_hExtIndTcWrapMem
#assert_std3 v3hf_hExtMid23Mem
#assert_std3 v3hf_hExtIndEntryMem
#assert_std3 v3hf_hExtNestedMem
#assert_std3 v3hf_hExtGuardCbMem
#assert_std3 v3hf_hExtHfCbMem
#assert_std3 v3hf_hExtPost68Mem
#assert_std3 v3hf_hExtOwnEntry10Mem
#assert_std3 v3hf_hExtHfDriverMem
#assert_std3 v3hf_codeSpecOk_singleton

end LeanQbeTest.T.Lk4fSfV3HighFuelX64Link
