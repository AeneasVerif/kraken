/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Link
public import LeanQbeTest.T.Lk4fSfV4X64IndPlan
public import LeanQbeTest.T.Lk4fSfV4X64Cert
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
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Link
meta import LeanQbeTest.T.Lk4fSfV4X64IndPlan
meta import LeanQbeTest.T.Lk4fSfV4X64Cert
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Stage-4 Multi-Binary Linking Helpers (`Lk4fSfV4X64Link`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
reuses ALL `18` earlier segment-boundary witnesses from `Lk4fSfV3HighFuelX64Link` and proves ONLY
the `2` new Stage-4 delta segment boundaries (`lkSfV4IndMod` `25` fns + `lkSfV4OwnMod` `9` fns)
plus the `19`-segment `v4_isInfixAt_19` lemma for `Lk4fSfV4X64Emit`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4X64Link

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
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
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Link
open LeanQbeTest.T.Lk4fSfV4X64IndPlan LeanQbeTest.T.Lk4fSfV4X64Cert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4X64Link"

public section

/-! ## 1. Stage-4 Delta Flat-Fn Identities & `19`-Segment `IsInfixAt` -/

theorem v4Ind_fns_eq_flat :
    Lk4fSfV4X64IndPlan.lkSfV4IndMod.fns = lkSfV4IndX64AllFlat.map TFlatFn.toFn :=
  lkSfV4IndX64MatMod_fns_eq.symm.trans lkSfV4IndX64MatMod_fns_flat_eq

theorem v4Own_fns_eq_flat : lkSfV4OwnMod.fns = lkSfV4OwnX64AllFlat.map TFlatFn.toFn :=
  lkSfV4OwnX64MatMod_fns_eq.symm.trans lkSfV4OwnX64MatMod_fns_flat_eq

theorem v4_isInfixAt_19 {α : Type _}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 tail p : List α}
    (h : p = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++
             c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ tail) :
    (∃ k, c0.IsInfixAt p k) ∧ (∃ k, c1.IsInfixAt p k) ∧ (∃ k, c2.IsInfixAt p k) ∧
    (∃ k, c3.IsInfixAt p k) ∧ (∃ k, c4.IsInfixAt p k) ∧ (∃ k, c5.IsInfixAt p k) ∧
    (∃ k, c6.IsInfixAt p k) ∧ (∃ k, c7.IsInfixAt p k) ∧ (∃ k, c8.IsInfixAt p k) ∧
    (∃ k, c9.IsInfixAt p k) ∧ (∃ k, c10.IsInfixAt p k) ∧ (∃ k, c11.IsInfixAt p k) ∧
    (∃ k, c12.IsInfixAt p k) ∧ (∃ k, c13.IsInfixAt p k) ∧ (∃ k, c14.IsInfixAt p k) ∧
    (∃ k, c15.IsInfixAt p k) ∧ (∃ k, c16.IsInfixAt p k) ∧ (∃ k, c17.IsInfixAt p k) ∧
    (∃ k, c18.IsInfixAt p k) := by
  have hL : ∀ (pre mid suf : List α), p = pre ++ mid ++ suf → ∃ k, mid.IsInfixAt p k :=
    fun pre mid suf heq => ⟨pre.length, suf, by rw [heq, List.append_assoc, List.drop_left]⟩
  have h17 := v3hf_isInfixAt_17 (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (c4 := c4)
    (c5 := c5) (c6 := c6) (c7 := c7) (c8 := c8) (c9 := c9) (c10 := c10) (c11 := c11)
    (c12 := c12) (c13 := c13) (c14 := c14) (c15 := c15) (c16 := c16)
    (tail := c17 ++ c18 ++ tail) (by simpa [List.append_assoc] using h)
  rcases h17 with ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16⟩
  exact ⟨i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16,
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
        c14 ++ c15 ++ c16) c17 (c18 ++ tail) (by simpa [List.append_assoc] using h),
    hL (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
        c14 ++ c15 ++ c16 ++ c17) c18 tail (by simpa [List.append_assoc] using h)⟩

/-! ## 2. Compact Extern Checkers & Nodup Witnesses (`lkSfV4IndMod`, `lkSfV4OwnMod`) -/

private def v4FlatAt? : List TFlatFn → Nat → Option TFlatFn
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => v4FlatAt? xs n

private theorem v4FlatAt?_mem : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    v4FlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, y, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, y, h => List.Mem.tail _ (v4FlatAt?_mem h)

private def v4SigAt? : List SigEntry → Nat → Option SigEntry
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => v4SigAt? xs n

private theorem v4SigAt?_mem : ∀ {xs : List SigEntry} {n : Nat} {x : SigEntry},
    v4SigAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | x :: _, 0, y, h => by cases h; exact List.Mem.head _
  | _ :: xs, n + 1, y, h => List.Mem.tail _ (v4SigAt?_mem h)

private def v4CheckZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && v4CheckZip f xs ys
  | _, _ => false

private theorem v4CheckZip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, v4CheckZip f xs ys = true →
      ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | _ :: _, [], h, _, _ => by cases h
  | [], _ :: _, h, _, _ => by cases h
  | x :: xs, y :: ys, h, a, ha => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    cases ha with | head => exact ⟨y, h1⟩ | tail _ hm => exact v4CheckZip_mem h2 a hm

private def v4CheckFlat (tfs : List TFlatFn) (b : Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble b p.2 && Nat.ble p.2 8388608) &&
  (match v4FlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem v4CheckFlat_sound {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : v4CheckFlat tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v4CheckFlat] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v4FlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨tf.toFn, hflat ▸ List.mem_map_of_mem (v4FlatAt?_mem hget), rfl, rfl, rfl,
        Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle; change bd + 8 ≤ 2 ^ 64; omega

private def v4CheckFlatBy (tfs : List TFlatFn) (bOf : Sym → Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble (bOf p.1.1) p.2 && Nat.ble p.2 8388608) &&
  (match v4FlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem v4CheckFlatBy_sound {fns : List Fn} {tfs : List TFlatFn} {bOf : Sym → Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : v4CheckFlatBy tfs bOf p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bOf p.1.1 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v4CheckFlatBy] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v4FlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨tf.toFn, hflat ▸ List.mem_map_of_mem (v4FlatAt?_mem hget), rfl, rfl, rfl,
        Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle; change bd + 8 ≤ 2 ^ 64; omega

private def v4CheckSigBy (sigs : List SigEntry) (bOf : Sym → Nat) (p : SigEntry × Nat)
    (idx : Nat) : Bool :=
  (Nat.ble (bOf p.1.1) p.2 && Nat.ble p.2 8388608) &&
  (match v4SigAt? sigs idx with
   | some s => SigEntry.beq s p.1
   | none => false)

private theorem v4CheckSigBy_sound {fns : List Fn} {sigs : List SigEntry} {bOf : Sym → Nat}
    (hsigEq : fns.map Fn.sig = sigs) {p : SigEntry × Nat} {idx : Nat}
    (h : v4CheckSigBy sigs bOf p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ bOf p.1.1 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [v4CheckSigBy] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : v4SigAt? sigs idx with
  | none => rw [hget] at hsig; cases hsig
  | some s =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    have hmem : s ∈ fns.map Fn.sig := hsigEq ▸ v4SigAt?_mem hget
    obtain ⟨fn, hfn, hfsig⟩ := List.mem_map.mp hmem
    cases p with | mk sp bd => cases sp with | mk nm ar => cases ar with | mk as rs =>
      cases heq
      refine ⟨⟨fn, hfn, congrArg Prod.fst hfsig, congrArg (fun x => x.2.1) hfsig,
        congrArg (fun x => x.2.2) hfsig, Nat.le_of_ble_eq_true hge⟩, ?_⟩
      have hleN := Nat.le_of_ble_eq_true hle; change bd + 8 ≤ 2 ^ 64; omega

private meta def findIdxOfV4 (names : List String) (s : String) : Option Nat :=
  let rec go : List String → Nat → Option Nat
    | [], _ => none | x :: xs, i => if x == s then some i else go xs (i + 1)
  go names 0

private meta def mkTaggedSrcV4 (ext : List (SigEntry × Nat)) (pools : List (List String)) :
    Lean.MetaM Lean.Expr := do
  let mut out : List (Nat × Nat) := []
  for p in ext do
    let mut found : Option (Nat × Nat) := none
    for (pool, tid) in pools.zipIdx do
      if found.isNone then
        if let some idx := findIdxOfV4 pool p.1.1 then
          found := some (tid, idx)
    match found with
    | some ti => out := out ++ [ti]
    | none => throwError "v4 mkTaggedSrcV4: unresolved extern {p.1.1}"
  return Lean.toExpr out

private def v4ExtIndAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfV4IndX64Ext0.map (·.1.1) ++ Lk4fSfV4X64IndPlan.lkSfV4IndMod.fns.map Fn.name)
private def v4ExtOwnAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV4OwnX64Ext0.map (·.1.1) ++ lkSfV4OwnMod.fns.map Fn.name)

theorem v4ExtInd_nodup :
    (lkSfV4IndX64Ext0.map (·.1.1) ++ Lk4fSfV4X64IndPlan.lkSfV4IndMod.fns.map Fn.name).Nodup := by
  rw [v4Ind_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v4ExtIndAndFnBst.lookup s) _ 0 (by t_kernel_rfl)

theorem v4ExtOwn_nodup :
    (lkSfV4OwnX64Ext0.map (·.1.1) ++ lkSfV4OwnMod.fns.map Fn.name).Nodup := by
  rw [v4Own_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => v4ExtOwnAndFnBst.lookup s) _ 0 (by t_kernel_rfl)

theorem v4Ind_fns_nodup : (Lk4fSfV4X64IndPlan.lkSfV4IndMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v4ExtInd_nodup).2.1

theorem v4Own_fns_nodup : (lkSfV4OwnMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp v4ExtOwn_nodup).2.1

/-! ## 3. Tagged Extern Membership Witnesses (Stage-4 Delta Segment Boundaries) -/

private def v4ExtIndSrc : List (Nat × Nat) := by_elab
  mkTaggedSrcV4 lkSfV4IndX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfAccHookMod.fns.map Fn.name,
     (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV3AdPre12Mod.fns.map Fn.name,
     lkSfV3IndTcWrapMod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name,
     lkSfV3IndEntryMod.fns.map Fn.name, lkSfV3NestedMod.fns.map Fn.name]

private def v4ExtOwnSrc : List (Nat × Nat) := by_elab
  mkTaggedSrcV4 lkSfV4OwnX64Ext0
    [lkSfRtLiveMod.fns.map Fn.name, lkSfV3DecMod.fns.map Fn.name,
     lkSfAccHookMod.fns.map Fn.name, (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
     lkSfV2NbHelperMod.fns.map Fn.name, lkSfV3AdPre12Mod.fns.map Fn.name,
     lkSfV3IndTcWrapMod.fns.map Fn.name, lkSfV3AdMid23Mod.fns.map Fn.name,
     lkSfV3IndEntryMod.fns.map Fn.name, lkSfV3NestedMod.fns.map Fn.name,
     lkSfV3GuardCbMod.fns.map Fn.name, lkSfV3HfCbMod.fns.map Fn.name,
     lkSfV3AdPost68Mod.fns.map Fn.name, lkSfV3OwnEntry10Mod.fns.map Fn.name,
     lkSfV3HfDriverMod.fns.map Fn.name, Lk4fSfV4X64IndPlan.lkSfV4IndMod.fns.map Fn.name]

private noncomputable def v4ChkInd (p : SigEntry × Nat) (ti : Nat × Nat) : Bool :=
  match ti.1 with
  | 0 => v4CheckFlat lkSfRtX64AllFlat 1280 p ti.2
  | 1 => v4CheckFlat lkSfV2AccX64AllFlat 4063232 p ti.2
  | 2 => v4CheckFlat lkSfV2TcX64FlatFns 8126464 p ti.2
  | 3 => v4CheckFlatBy lkSfV3AdPre12X64AllFlat
           (fun s => (lookupFnBound v3hfPre12BndsLit s).getD 0) p ti.2
  | 4 => v4CheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p ti.2
  | 5 => v4CheckFlatBy lkSfV3AdMid23X64AllFlat
           (fun s => (lookupFnBound v3hfMid23BndsLit s).getD 0) p ti.2
  | 6 => v4CheckSigBy v3hfIndEntrySigsLit (fun _ => 8192000) p ti.2
  | _ => v4CheckFlatBy lkSfV3NestedX64AllFlat
           (fun s => (lookupFnBound lkSfV3NestedX64AllBnds s).getD 0) p ti.2

theorem v4_hExtIndMem : ∀ p ∈ lkSfV4IndX64Ext0,
    ((∃ g ∈ lkSfRtLiveMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ g ∈ lkSfAccHookMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ g ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ g ∈ lkSfV3AdPre12Mod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ lkSfV3IndTcWrapMod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ g ∈ lkSfV3AdMid23Mod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ lkSfV3IndEntryMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8192000 ≤ p.2) ∨
     (∃ g ∈ lkSfV3NestedMod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound lkSfV3NestedX64AllBnds p.1.1).getD 0 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hok : v4CheckZip v4ChkInd lkSfV4IndX64Ext0 v4ExtIndSrc = true := by t_kernel_rfl
  intro p hp; obtain ⟨⟨tag, idx⟩, h⟩ := v4CheckZip_mem hok p hp
  dsimp only [v4ChkInd] at h
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfAcc_fns_eq_flat h
      exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v4CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfPre12_fns_eq_flat h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v4CheckSigBy_sound v3hfIndTcWrap_sigs_eq h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfMid23_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ t => cases t with
              | zero =>
                obtain ⟨hf, hfit⟩ := v4CheckSigBy_sound v3hfIndEntry_sigs_eq h
                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))), hfit⟩
              | succ _ =>
                obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfNested_fns_eq_flat h
                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hf)))))), hfit⟩

private noncomputable def v4ChkOwn (p : SigEntry × Nat) (ti : Nat × Nat) : Bool :=
  match ti.1 with
  | 0 => v4CheckFlat lkSfRtX64AllFlat 1280 p ti.2
  | 1 => v4CheckSigBy v3hfDecSigsLit (fun _ => 2048) p ti.2
  | 2 => v4CheckFlat lkSfV2AccX64AllFlat 4063232 p ti.2
  | 3 => v4CheckFlat lkSfV2TcX64FlatFns 8126464 p ti.2
  | 4 => v4CheckFlat lkSfV2NbHelperX64AllFlat 8192 p ti.2
  | 5 => v4CheckFlatBy lkSfV3AdPre12X64AllFlat
           (fun s => (lookupFnBound v3hfPre12BndsLit s).getD 0) p ti.2
  | 6 => v4CheckSigBy v3hfIndTcWrapSigsLit v3hfIndTcWrapBndLit p ti.2
  | 7 => v4CheckFlatBy lkSfV3AdMid23X64AllFlat
           (fun s => (lookupFnBound v3hfMid23BndsLit s).getD 0) p ti.2
  | 8 => v4CheckSigBy v3hfIndEntrySigsLit (fun _ => 8257536) p ti.2
  | 9 => v4CheckFlat lkSfV3NestedX64AllFlat 8257536 p ti.2
  | 10 => v4CheckSigBy v3hfGuardCbSigsLit v3hfGuardCbBndLit p ti.2
  | 11 => v4CheckFlat lkSfV3HfCbX64AllFlat 8257536 p ti.2
  | 12 => v4CheckFlatBy lkSfV3AdPost68X64AllFlat
            (fun s => (lookupFnBound v3hfPost68BndsLit s).getD 0) p ti.2
  | 13 => v4CheckFlatBy lkSfV3OwnEntry10X64AllFlat
            (fun s => (lookupFnBound v3hfOwnEntry10BndsLit s).getD 0) p ti.2
  | 14 => v4CheckFlatBy lkSfV3HfDriverX64AllFlat
            (fun s => (lookupFnBound lkSfV3HfDriverX64AllBnds s).getD 0) p ti.2
  | _ => v4CheckFlat lkSfV4IndX64AllFlat 8257536 p ti.2

theorem v4_hExtOwnMem : ∀ p ∈ lkSfV4OwnX64Ext0,
    ((∃ g ∈ lkSfRtLiveMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ g ∈ lkSfV3DecMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
     (∃ g ∈ lkSfAccHookMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ g ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ g ∈ lkSfV2NbHelperMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ g ∈ lkSfV3AdPre12Mod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPre12BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ lkSfV3IndTcWrapMod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        v3hfIndTcWrapBndLit p.1.1 ≤ p.2) ∨
     (∃ g ∈ lkSfV3AdMid23Mod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound v3hfMid23BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ lkSfV3IndEntryMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8257536 ≤ p.2) ∨
     (∃ g ∈ lkSfV3NestedMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8257536 ≤ p.2) ∨
     (∃ g ∈ lkSfV3GuardCbMod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        v3hfGuardCbBndLit p.1.1 ≤ p.2) ∨
     (∃ g ∈ lkSfV3HfCbMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8257536 ≤ p.2) ∨
     (∃ g ∈ lkSfV3AdPost68Mod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound v3hfPost68BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ lkSfV3OwnEntry10Mod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound v3hfOwnEntry10BndsLit p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ lkSfV3HfDriverMod.fns, g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧
        (lookupFnBound lkSfV3HfDriverX64AllBnds p.1.1).getD 0 ≤ p.2) ∨
     (∃ g ∈ Lk4fSfV4X64IndPlan.lkSfV4IndMod.fns,
        g.name = p.1.1 ∧ g.as = p.1.2.1 ∧ g.rs = p.1.2.2 ∧ 8257536 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hok : v4CheckZip v4ChkOwn lkSfV4OwnX64Ext0 v4ExtOwnSrc = true := by t_kernel_rfl
  intro p hp; obtain ⟨⟨tag, idx⟩, h⟩ := v4CheckZip_mem hok p hp
  dsimp only [v4ChkOwn] at h
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ t => cases t with
    | zero =>
      obtain ⟨hf, hfit⟩ := v4CheckSigBy_sound v3hfDec_sigs_eq h; exact ⟨Or.inr (Or.inl hf), hfit⟩
    | succ t => cases t with
      | zero =>
        obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfAcc_fns_eq_flat h
        exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
      | succ t => cases t with
        | zero =>
          obtain ⟨hf, hfit⟩ := v4CheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
          exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
        | succ t => cases t with
          | zero =>
            obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfNb_fns_eq_flat h
            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))), hfit⟩
          | succ t => cases t with
            | zero =>
              obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfPre12_fns_eq_flat h
              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))), hfit⟩
            | succ t => cases t with
              | zero =>
                obtain ⟨hf, hfit⟩ := v4CheckSigBy_sound v3hfIndTcWrap_sigs_eq h
                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))), hfit⟩
              | succ t => cases t with
                | zero =>
                  obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfMid23_fns_eq_flat h
                  exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    (Or.inl hf))))))), hfit⟩
                | succ t => cases t with
                  | zero =>
                    obtain ⟨hf, hfit⟩ := v4CheckSigBy_sound v3hfIndEntry_sigs_eq h
                    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      (Or.inl hf)))))))), hfit⟩
                  | succ t => cases t with
                    | zero =>
                      obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfNested_fns_eq_flat h
                      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inl hf))))))))), hfit⟩
                    | succ t => cases t with
                      | zero =>
                        obtain ⟨hf, hfit⟩ := v4CheckSigBy_sound v3hfGuardCb_sigs_eq h
                        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                          (Or.inr (Or.inr (Or.inl hf)))))))))), hfit⟩
                      | succ t => cases t with
                        | zero =>
                          obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v3hfCb_fns_eq_flat h
                          exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))), hfit⟩
                        | succ t => cases t with
                          | zero =>
                            obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfPost68_fns_eq_flat h
                            exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf)))))))))))), hfit⟩
                          | succ t => cases t with
                            | zero =>
                              obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfOwnEntry10_fns_eq_flat h
                              exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hf))))))))))))),
                                hfit⟩
                            | succ t => cases t with
                              | zero =>
                                obtain ⟨hf, hfit⟩ := v4CheckFlatBy_sound v3hfDriver_fns_eq_flat h
                                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                    (Or.inl hf)))))))))))))), hfit⟩
                              | succ _ =>
                                obtain ⟨hf, hfit⟩ := v4CheckFlat_sound v4Ind_fns_eq_flat h
                                exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                                    (Or.inr hf)))))))))))))), hfit⟩

end

/-! ## 4. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 v4Ind_fns_eq_flat
#assert_std3 v4Own_fns_eq_flat
#assert_std3 v4_isInfixAt_19
#assert_std3 v4ExtInd_nodup
#assert_std3 v4ExtOwn_nodup
#assert_std3 v4Ind_fns_nodup
#assert_std3 v4Own_fns_nodup
#assert_std3 v4_hExtIndMem
#assert_std3 v4_hExtOwnMem

end LeanQbeTest.T.Lk4fSfV4X64Link
