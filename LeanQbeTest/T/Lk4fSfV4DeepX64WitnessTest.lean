/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
import LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Zero-Hyp (`isForall = false`) `8 MiB` X64 Stage-4 Deep-DAG Witness (`Lk4fSfV4DeepX64WitnessTest`)

Strictly X64-isolated (`checkEnvNoArm`), zero `public import`s, `<= std3`, zero `sorry`, zero
`unsafe`, zero `maxHeartbeats`: proves the zero-hypothesis (`isForall = false` raw & `Meta.whnf`)
master theorem `lkSfV4DeepMultiBinX64_zero_hyp_witness` certifying ALL 4 pillars of the closed
`1,589`-fn `KernelV4Deep` + 6-solver `8 MiB` x86-64 image (`990` `KernelV4Deep` fns + `599`
deduplicated 6-solver fns, `135` exports, `26` `.fnAddr` callbacks, `6`-entry `.data.rel.ro`
table, baked-in `2,018 B` `mv_kissat`): Pillar 3's `5/6` universal slab-independence is
unconditional, while the `6/6` universal clause and Pillar 4's live `Amd64.Native.byteSemRoRel8M`
`img.Spec` instantiation on `lk_sf_v4d_check_single_file_std3_budget` are explicitly conditional
on `CecFdPairTailRelocHyp`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4DeepX64WitnessTest

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit
open LeanQbeTest.T.Lk4fSfV4X64IndPlan
open LeanQbeTest.T.Lk4fSfV4X64Cert
open LeanQbeTest.T.Lk4fSfV4X64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Cert
open LeanQbeTest.T.Lk4fSfV4DeepX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4DeepX64WitnessTest"

/-! ## 1. Concrete `RoConformsAt` + `CodeAddrsNonNull` Witness (`witRo`) -/

private def witRoSlots : List (Sym × BitVec 64) :=
  (lkSfV4DeepMultiBinMod.rodata.zipIdx).map fun (d, i) =>
    (d.name, BitVec.ofNat 64 (0x100000 + i * 4096))

private def witCodeSlots : List (Sym × BitVec 64) :=
  ((lkSfV4DeepAllFnAddrSyms ++ lkSfV2MultiBinExtraCodeSyms).zipIdx).map fun (s, i) =>
    (s, BitVec.ofNat 64 (0x200000 + i * 256))

private def witRoAddr (s : Sym) : Option (BitVec 64) := witRoSlots.lookup s
private def witCodeAddr (s : Sym) : Option (BitVec 64) := witCodeSlots.lookup s

private def witPackMem (base : Nat) : List RodataDef → Mem 64
  | [] => ∅
  | d :: ds =>
    (((d.evalBytesAt witRoAddr witCodeAddr).getD []).At (BitVec.ofNat 64 base)).union
      (witPackMem (base + 4096) ds)

private def witRo : RoState where
  addr := witRoAddr
  codeAddr := witCodeAddr
  mem := witPackMem 0x100000 lkSfV4DeepMultiBinMod.rodata

private def checkWitDefs (base : Nat) : List RodataDef → Bool
  | [] => true
  | d :: ds =>
    (witRoAddr d.name == some (BitVec.ofNat 64 base)) &&
    (d.evalBytesAt witRoAddr witCodeAddr).isSome &&
    (0 < d.align) && (4096 % d.align == 0) && (d.byteSize < 4096) &&
    checkWitDefs (base + 4096) ds

private theorem witPackMem_bounds :
    ∀ (ds : List RodataDef) (base : Nat),
      checkWitDefs base ds = true →
      base + ds.length * 4096 < 2 ^ 64 →
      ∀ k ∈ witPackMem base ds, base ≤ k.toNat ∧ k.toNat < base + ds.length * 4096
  | [], _, _, _, k, hk => by simp [witPackMem] at hk
  | d :: ds, base, hchk, hfit, k, hk => by
    dsimp only [checkWitDefs] at hchk
    obtain ⟨h1234, hrest⟩ := Bool.and_eq_true _ _ |>.mp hchk
    obtain ⟨h123, hsz⟩ := Bool.and_eq_true _ _ |>.mp h1234
    obtain ⟨h12, _⟩ := Bool.and_eq_true _ _ |>.mp h123
    obtain ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp h12
    obtain ⟨_, hevS⟩ := Bool.and_eq_true _ _ |>.mp h1
    cases hev : d.evalBytesAt witRoAddr witCodeAddr with
    | none => rw [hev] at hevS; cases hevS
    | some bs =>
      have hlen : bs.length = d.byteSize := RodataDef.evalBytesAt_length hev
      have hszLt : d.byteSize < 4096 := of_decide_eq_true hsz
      dsimp only [witPackMem] at hk; rw [hev, Option.getD_some] at hk
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk
      rcases hk with hL | hR
      · obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs (BitVec.ofNat 64 base) k).mp hL
        have hb : base % 2 ^ 64 = base := Nat.mod_eq_of_lt (by simp at hfit; omega)
        have hi' : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
        have hsum : (base + i) % 2 ^ 64 = base + i := Nat.mod_eq_of_lt (by simp at hfit; omega)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hb, hi', hsum]
        simp only [List.length_cons]; omega
      · have ih := witPackMem_bounds ds (base + 4096) hrest
          (by simp only [List.length_cons] at hfit; omega) k hR
        simp only [List.length_cons]; omega

private theorem witPackMem_rodataMemAt :
    ∀ (ds : List RodataDef) (base : Nat),
      checkWitDefs base ds = true → 4096 ∣ base → base + ds.length * 4096 < 2 ^ 64 →
      rodataMemAt witRoAddr witCodeAddr ds (witPackMem base ds)
  | [], _, _, _, _ => by
    have h : (emp ⋆ Eq (∅ : Mem 64)) ∅ := by rw [emp_sep]
    rcases sep_iff.mp h with ⟨a, _, hu, _, ha, rfl⟩
    have ha0 : a = ∅ := by
      rw [← hu]; apply Std.ExtHashMap.ext_getElem?; intro k
      rw [Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union_of_not_mem_right Std.ExtHashMap.not_mem_empty]
    simpa [witPackMem, rodataMemAt, ha0] using ha
  | d :: ds, base, hchk, hdiv, hfit => by
    dsimp only [checkWitDefs] at hchk
    obtain ⟨h1234, hrest⟩ := Bool.and_eq_true _ _ |>.mp hchk
    obtain ⟨h123, hsz⟩ := Bool.and_eq_true _ _ |>.mp h1234
    obtain ⟨h12, hdivA⟩ := Bool.and_eq_true _ _ |>.mp h123
    obtain ⟨h1, hposA⟩ := Bool.and_eq_true _ _ |>.mp h12
    obtain ⟨haEq, hevS⟩ := Bool.and_eq_true _ _ |>.mp h1
    cases hev : d.evalBytesAt witRoAddr witCodeAddr with
    | none => rw [hev] at hevS; cases hevS
    | some bs =>
      have hlen : bs.length = d.byteSize := RodataDef.evalBytesAt_length hev
      have hszLt : d.byteSize < 4096 := of_decide_eq_true hsz
      have hbaseLt : base < 2 ^ 64 := by simp at hfit; omega
      have hdivBase : d.align ∣ (BitVec.ofNat 64 base).toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt]
        exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hdivA)) hdiv
      have hfitNext : (base + 4096) + ds.length * 4096 < 2 ^ 64 := by
        simp only [List.length_cons] at hfit; omega
      have hdisj : (bs.At (BitVec.ofNat 64 base)).inter (witPackMem (base + 4096) ds) = ∅ := by
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]
        intro k hk
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
        obtain ⟨i, hi, rfl⟩ := (mem_At_iff bs (BitVec.ofNat 64 base) k).mp hk.1
        have hbM : base % 2 ^ 64 = base := Nat.mod_eq_of_lt hbaseLt
        have hiM : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
        have hsumM : (base + i) % 2 ^ 64 = base + i := Nat.mod_eq_of_lt (by omega)
        have hkLt : (BitVec.ofNat 64 base + BitVec.ofNat 64 i).toNat < base + 4096 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hbM, hiM, hsumM]
          omega
        have hb := witPackMem_bounds ds (base + 4096) hrest hfitNext _ hk.2
        omega
      refine ⟨BitVec.ofNat 64 base, bs, beq_iff_eq.mp haEq, hev, of_decide_eq_true hposA, hdivBase,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbaseLt]; omega, ?_⟩
      refine sep_iff.mpr ⟨bs.At (BitVec.ofNat 64 base), witPackMem (base + 4096) ds, ?_, hdisj, rfl,
        witPackMem_rodataMemAt ds (base + 4096) hrest (Nat.dvd_add hdiv (Nat.dvd_refl 4096))
          hfitNext⟩
      dsimp only [witPackMem]; rw [hev, Option.getD_some]

private theorem witRo_roConforms : RoConformsAt lkSfV4DeepMultiBinMod witRo := by
  have hro : lkSfV4DeepMultiBinMod.rodata = lkSfV2MultiBinMod.rodata := by
    dsimp only [lkSfV4DeepMultiBinMod, lkSfV4DeepFullModWithRodata,
      lkSfV2MultiBinMod, lkSfV2FullModWithRodata]
  refine ⟨listNodup_nodup (by
      change listNodup (lkSfV4DeepMultiBinMod.rodata.map RodataDef.name) = true
      rw [hro]; t_kernel_rfl), emp, ?_⟩
  rw [sep_emp]
  have hlen : lkSfV4DeepMultiBinMod.rodata.length = 10 := by rw [hro]; t_kernel_rfl
  exact witPackMem_rodataMemAt lkSfV4DeepMultiBinMod.rodata 0x100000
    (by rw [hro]; t_kernel_rfl) (by decide) (by rw [hlen]; omega)

private theorem witRo_codeAddrsNonNull : LkSfV4DeepMultiBinCodeAddrsNonNull witRo := by
  have hall : (lkSfV4DeepAllFnAddrSyms ++ lkSfV2MultiBinExtraCodeSyms).all (fun s =>
      match witCodeAddr s with | some p => p != 0#64 | none => false) = true := by t_kernel_rfl
  have hmem : ∀ s ∈ lkSfV4DeepAllFnAddrSyms ++ lkSfV2MultiBinExtraCodeSyms,
      ∃ p, witRo.codeAddr s = some p ∧ p ≠ 0#64 := by
    intro s hs
    have h1 := List.all_eq_true.mp hall s hs
    cases hw : witCodeAddr s with
    | none => rw [hw] at h1; cases h1
    | some p => rw [hw] at h1; exact ⟨p, hw, by simpa [bne_iff_ne] using h1⟩
  have hSubE : ∀ s ∈ lkSfV2ExtraCodeSyms, s ∈ lkSfV2MultiBinExtraCodeSyms := by
    have hc : lkSfV2ExtraCodeSyms.all
        (fun s => lkSfV2MultiBinExtraCodeSyms.contains s) = true := by t_kernel_rfl
    intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs)
  exact ⟨⟨⟨⟨⟨fun s hs => hmem s (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))),
          fun s hs => hmem s (List.mem_append_right _ (hSubE s hs))⟩,
         fun s hs => hmem s (List.mem_append_right _ (List.mem_append_right _ hs))⟩,
        fun s hs => hmem s (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))))⟩,
       fun s hs => hmem s (List.mem_append_left _
         (List.mem_append_left _ (List.mem_append_right _ hs)))⟩,
     fun s hs => hmem s (List.mem_append_left _ (List.mem_append_right _ hs))⟩

/-! ## 2. Live `Amd64.Native.byteSemRoRel8M` (`lk_sf_v4d_check_single_file_std3_budget`) -/

private def v4dStd3BudgetAbi0 : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .scratchPtr 1, .imm 0]
    #[0, 8] #[(1, 8)]

private theorem v4dStd3BudgetAbi0_scratchWellFormed :
    v4dStd3BudgetAbi0.scratchWellFormed = true := by
  simp [v4dStd3BudgetAbi0, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]

private theorem v4d_shortSlab_arena_reads_zero {m : Mem 64}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs v4dStd3BudgetAbi0.scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    let outPtr := (scrBufs.getD 1 (0#64, [])).1
    (outPtr ≠ 0#64 → ∃ R, (cell64 outPtr 0#64 ⋆ R) m ∧
      ArenaReadsOuts (storeMem m i64 outPtr 0#64) scrBufs v4dStd3BudgetAbi0.outs
        #[encodeU64LE 0]) ∧
    ArenaReadsOuts m scrBufs v4dStd3BudgetAbi0.outs #[encodeU64LE 0] := by
  rcases hscr with ⟨hlen, hget⟩
  have hlen2 : scrBufs.length = 2 := by
    simpa [v4dStd3BudgetAbi0, NativeAbi.ofArgs] using hlen
  rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
  have hb1 : b1.2 = List.replicate 8 0 := by
    simpa [v4dStd3BudgetAbi0, NativeAbi.ofArgs] using hget 1 (by decide)
  have hb1Eq : b1.2 = encodeU64LE 0 := by rw [hb1]; rfl
  dsimp only [arenaMem] at hm; rw [hb1Eq] at hm
  have hOutMem : (bytes b1.1 (encodeU64LE 0) ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := by
    framecalc
  have hCellEq : bytes b1.1 (encodeU64LE 0) = cell64 b1.1 0#64 := by
    dsimp only [cell64, cell, bytes, encodeU64LE]; rfl
  have hCell0 : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := hCellEq ▸ hOutMem
  have hReads0 : ArenaReadsOuts m [b0, b1] v4dStd3BudgetAbi0.outs #[encodeU64LE 0] :=
    ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) hOutMem)
  refine ⟨fun _ => ⟨arenaMem inBufs ⋆ bytes b0.1 b0.2, hCell0, ?_⟩, hReads0⟩
  have hPost : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2))
      (storeMem m i64 b1.1 0#64) :=
    (store_cell64 0#64 hCell0).2
  exact ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) (hCellEq.symm ▸ hPost))

private def v4dShortFns : List Fn :=
  [lk_sf_v4d_check_single_file_std3_budget]

private def v4dShortEnv (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False) v4dShortFns

private theorem v4dShortEnv_of_not_mem (ro : RoState) {fn : Sym}
    (hnot : fn ≠ "lk_sf_v4d_check_single_file_std3_budget") {as bs : List Ty} {xs m Q X} :
    v4dShortEnv ro fn as bs xs m Q X → False := by
  dsimp only [v4dShortEnv]
  have hnm : fn ∉ v4dShortFns.map Fn.name := by
    simpa [v4dShortFns, lk_sf_v4d_check_single_file_std3_budget] using hnot
  rw [foldFnEnv_eq_of_not_mem hnm]; exact id

private theorem v4d_eq_of_map_nodup {α : Type _} {β : Type _} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, hnd, a, ha, b, hb, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases ha with
    | head =>
      cases hb with
      | head => rfl
      | tail _ hb' => exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hb'))
    | tail _ ha' =>
      cases hb with
      | head => exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem ha'))
      | tail _ hb' => exact v4d_eq_of_map_nodup hnd.2 a ha' b hb' heq

private theorem v4d_shortSlab_spec_byteSemRoRel8M
    (img : RoCodeImage) (hbuilt : lkSfV4DeepMultiBinX64Built img)
    (hfd : CecFdPairTailRelocHyp) :
    img.Spec Amd64.Native.byteSemRoRel8M (nativeArenaDom v4dStd3BudgetAbi0 4096)
      "lk_sf_v4d_check_single_file_std3_budget" v4dStd3BudgetAbi0
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  have hSyncWf : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf := lkSfV2Sync_fns_wf
  have hCbCoreWf : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf := lkSfV2CbCore_fns_wf
  have hAccelCbWf : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf := lkSfV2AccelCb_fns_wf
  have hMemV4d : (⟨"lk_sf_v4d_check_single_file_std3_budget",
      nativeSig v4dStd3BudgetAbi0.args.toList, [i64],
      lk_sf_v4d_check_single_file_std3_budget_body⟩ : Fn) ∈ lkSfV4DeepDrvMod.fns := by
    change lk_sf_v4d_check_single_file_std3_budget ∈ lkSfV4DeepSrc_fns.drop 13
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  have hNotFlat : ∀ {fns : List Fn} {tfs : List TFlatFn},
      fns = tfs.map TFlatFn.toFn →
      (tfs.map TFlatFn.name).all
        (fun s => s != "lk_sf_v4d_check_single_file_std3_budget") = true →
      ∀ f ∈ fns, f.name ≠ "lk_sf_v4d_check_single_file_std3_budget" := by
    intro fns tfs hfl hc f hf
    rw [hfl] at hf; obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp hf
    change tf.name ≠ "lk_sf_v4d_check_single_file_std3_budget"
    simpa [bne_iff_ne] using List.all_eq_true.mp hc tf.name (List.mem_map_of_mem htf)
  have hNotSmall : ∀ {fns : List Fn},
      (fns.map Fn.name).all (fun s => s != "lk_sf_v4d_check_single_file_std3_budget") = true →
      ∀ f ∈ fns, f.name ≠ "lk_sf_v4d_check_single_file_std3_budget" := by
    intro fns hc f hf
    simpa [bne_iff_ne] using List.all_eq_true.mp hc f.name (List.mem_map_of_mem hf)
  have hNotL1 := hNotFlat (lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotDec := hNotSmall (fns := lkSfV3DecMod.fns) (by t_kernel_rfl)
  have hNotL1b := hNotFlat (lkSfV2AccX64MatMod_fns_eq.symm.trans lkSfV2AccX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotL2 := hNotFlat lkSfV2TcX64BudgetMod_fns_flat_eq (by t_kernel_rfl)
  have hNotL2nb := hNotFlat
    (lkSfV2NbHelperX64MatMod_fns_eq.symm.trans lkSfV2NbHelperX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotPre12 := hNotFlat
    (lkSfV3AdPre12X64MatMod_fns_eq.symm.trans lkSfV3AdPre12X64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotIndTc := hNotSmall (fns := lkSfV3IndTcWrapMod.fns) (by t_kernel_rfl)
  have hNotMid23 := hNotFlat
    (lkSfV3AdMid23X64MatMod_fns_eq.symm.trans lkSfV3AdMid23X64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotIndEnt := hNotSmall (fns := lkSfV3IndEntryMod.fns) (by t_kernel_rfl)
  have hNotNested := hNotFlat
    (lkSfV3NestedX64MatMod_fns_eq.symm.trans lkSfV3NestedX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotV4Ind := hNotFlat
    (lkSfV4IndX64MatMod_fns_eq.symm.trans lkSfV4IndX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotGuardCb := hNotSmall (fns := lkSfV3GuardCbMod.fns) (by t_kernel_rfl)
  have hNotHfCb := hNotFlat
    (lkSfV3HfCbX64MatMod_fns_eq.symm.trans lkSfV3HfCbX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotV4dPre := hNotFlat
    (lkSfV4DeepPreX64MatMod_fns_eq.symm.trans lkSfV4DeepPreX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotPost68 := hNotFlat
    (lkSfV3AdPost68X64MatMod_fns_eq.symm.trans lkSfV3AdPost68X64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotEntry10 := hNotFlat
    (lkSfV3OwnEntry10X64MatMod_fns_eq.symm.trans lkSfV3OwnEntry10X64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotHfDriver := hNotFlat
    (lkSfV3HfDriverX64MatMod_fns_eq.symm.trans lkSfV3HfDriverX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hNotV4Own := hNotFlat
    (lkSfV4OwnX64MatMod_fns_eq.symm.trans lkSfV4OwnX64MatMod_fns_flat_eq)
    (by t_kernel_rfl)
  have hFnExp : "lk_sf_v4d_check_single_file_std3_budget" ∈ lkSfV4DeepMultiBinRoExports := by
    have hc : lkSfV4DeepMultiBinRoExports.contains
        "lk_sf_v4d_check_single_file_std3_budget" = true := by t_kernel_rfl
    exact List.contains_iff_mem.mp hc
  have hDomMono : ∀ ins, nativeArenaDom v4dStd3BudgetAbi0 4096 ins = true →
      nativeArenaDom v4dStd3BudgetAbi0 maxNativeArenaBytes ins = true := fun ins hd => by
    dsimp only [nativeArenaDom] at hd ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hd
    have hle : (ins.toList.map List.length).sum + v4dStd3BudgetAbi0.scratch.toList.sum ≤ 4096 :=
      of_decide_eq_true h2
    have hbig : 4096 ≤ maxNativeArenaBytes := by decide
    exact Bool.and_eq_true _ _ |>.mpr ⟨h1, decide_eq_true (Nat.le_trans hle hbig)⟩
  have hNoex : ∀ ro g as bs xs m Q X, v4dShortEnv ro g as bs xs m Q X →
      v4dShortEnv ro g as bs xs m Q (fun _ _ _ _ => False) := fun ro g as bs xs m Q X h =>
    foldFnEnv_xFree ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False) v4dShortFns
      g as bs xs m Q X (fun _ _ _ _ => False) h
  refine lkSfV4DeepMultiBinX64_spec_byteSemRoRel8M img hbuilt
    (fun _ _ _ _ _ _ _ _ => False) v4dShortEnv (fun _ _ _ _ _ _ _ _ h => h.elim) hNoex
    (fun _ _ _ f hf => ⟨lkSfRtLive_fns_wf f hf, fun _ _ _ _ h => h.elim⟩)
    (fun _ _ _ f hf => ⟨lkSfAccHook_fns_wf f hf, fun _ _ _ _ h => h.elim⟩)
    (fun _ _ _ _ _ _ _ _ _ h => h.elim)
    (fun _ _ _ f hf => ⟨lkSfV2NbHelper_fns_wf f hf, fun _ _ _ _ h => h.elim⟩)
    (fun _ _ _ f hf => ⟨hSyncWf f hf, fun _ _ _ _ h => h.elim⟩)
    (fun _ _ _ f hf => ⟨hAccelCbWf f hf, fun _ _ _ _ h => h.elim⟩)
    (fun ro _ _ f hf => ⟨lkSfRtLive_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotL1 f hf) h).elim⟩)
    (fun ro _ _ f hf _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotDec f hf) h).elim)
    (fun ro _ _ f hf => ⟨lkSfAccHook_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotL1b f hf) h).elim⟩)
    (fun ro _ _ f hf _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotL2 f hf) h).elim)
    (fun ro _ _ f hf => ⟨lkSfV2NbHelper_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotL2nb f hf) h).elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV3AdPre12Mod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotPre12 f hf) h).elim⟩)
    (fun ro _ _ f hf _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotIndTc f hf) h).elim)
    (fun ro _ _ f hf => ⟨lkSfV3AdMid23Mod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotMid23 f hf) h).elim⟩)
    (fun ro _ _ f hf _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotIndEnt f hf) h).elim)
    (fun ro _ _ f hf => ⟨lkSfV3NestedMod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotNested f hf) h).elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV4IndMod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotV4Ind f hf) h).elim⟩)
    (fun ro _ _ f hf _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotGuardCb f hf) h).elim)
    (fun ro _ _ f hf => ⟨lkSfV3HfCbMod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotHfCb f hf) h).elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV4DeepPreMod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotV4dPre f hf) h).elim⟩)
    (multi6_universal_alignedSlabIndep_of_fdPairHyp hfd)
    (fun _ _ _ f hf => ⟨hCbCoreWf f hf, fun _ _ _ _ h => h.elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV3AdPost68Mod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotPost68 f hf) h).elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV3OwnEntry10Mod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotEntry10 f hf) h).elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV3HfDriverMod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotHfDriver f hf) h).elim⟩)
    (fun ro _ _ f hf => ⟨lkSfV4OwnMod_fns_wf f hf,
      fun _ _ _ _ h => (v4dShortEnv_of_not_mem ro (hNotV4Own f hf) h).elim⟩)
    (fun ro _ _ f hf => ?_) hFnExp lk_sf_v4d_check_single_file_std3_budget_body hMemV4d
    v4dStd3BudgetAbi0_scratchWellFormed hDomMono
    (fun ro _ _ ins _ inBufs scrBufs _ hscr _ _ m hm _ => ?_)
  · refine ⟨lkSfV4DeepDrvMod_fns_wf f hf, fun xs0 m0 Q0 E0 hΓ => ?_⟩
    by_cases hnm : f.name = "lk_sf_v4d_check_single_file_std3_budget"
    · have hnd : (lkSfV4DeepDrvMod.fns.map Fn.name).Nodup := by
        have hfl := lkSfV4DeepDrvX64MatMod_fns_eq.symm.trans lkSfV4DeepDrvX64MatMod_fns_flat_eq
        rw [hfl, List.map_map]
        exact listNodup_nodup (by t_kernel_rfl :
          listNodup (lkSfV4DeepDrvX64AllFlat.map (Fn.name ∘ TFlatFn.toFn)) = true)
      have heq := v4d_eq_of_map_nodup hnd f hf _ hMemV4d hnm
      subst heq
      have hxBot : EnvXFree (fun _ _ _ _ _ _ _ => False : Env) :=
        fun _ _ _ _ _ _ _ _ h => h.elim
      have hwp0 := foldFnEnv_wp (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := v4dShortFns)
        (Γ₀ := fun _ _ _ _ _ _ _ => False) (dom := []) hxBot (fun _ _ _ _ _ _ _ hF => hF.elim)
        (listNodup_nodup (by t_kernel_rfl : listNodup (v4dShortFns.map Fn.name) = true))
        (fun _ _ h => nomatch h) lk_sf_v4d_check_single_file_std3_budget (List.Mem.head _)
        xs0 m0 Q0 E0 hΓ
      dsimp only [Func.wpRoInd] at hwp0 ⊢
      exact wpRoInd_conseq (RoState.CodeExtends.refl ro)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp0
    · exact (v4dShortEnv_of_not_mem ro hnm hΓ).elim
  · have hxBot : EnvXFree (fun _ _ _ _ _ _ _ => False : Env) := fun _ _ _ _ _ _ _ _ h => h.elim
    have hOut := v4d_shortSlab_arena_reads_zero hscr hm
    have hLenZero : (scrBufs.getD 0 (0#64, [])).2.length = 0 := by
      rcases hscr with ⟨hlen, hget⟩
      have hlen2 : scrBufs.length = 2 := by
        simpa [v4dStd3BudgetAbi0, NativeAbi.ofArgs] using hlen
      rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
      have hb0 := hget 0 (by decide)
      have hb0' : b0.2 = [] := by
        simpa [v4dStd3BudgetAbi0, NativeAbi.ofArgs] using hb0
      simp [hb0']
    dsimp only [v4dShortEnv, v4dShortFns]
    have hFin : [lk_sf_v4d_check_single_file_std3_budget] =
        [] ++ lk_sf_v4d_check_single_file_std3_budget :: [] := rfl
    rw [hFin]
    refine foldFnEnv_intro_split (f := lk_sf_v4d_check_single_file_std3_budget) hxBot
      (by simp) ?_
    dsimp only [v4dStd3BudgetAbi0, NativeAbi.ofArgs, nativeArgs, evalNativeArg]
    rw [hLenZero]
    unfold Func.wpRoInd lk_sf_v4d_check_single_file_std3_budget
      lk_sf_v4d_check_single_file_std3_budget_body
    rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
    have hAfter : ∀ m0, ArenaReadsOuts m0 scrBufs v4dStd3BudgetAbi0.outs #[encodeU64LE 0] →
        _J0 () m0 := by
      intro m0 h0; apply hJ0
      by_cases hsp : (scrBufs.getD 0 (0#64, [])).1 = 0#64
      · rw [hsp]; sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
      · sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
    clear hJ0
    by_cases hoh : (scrBufs.getD 1 (0#64, [])).1 = 0#64
    · have hgo := hAfter m hOut.2; clear hAfter; rw [hoh]; sym => fsteps
    · obtain ⟨Roh, hCell, hreads⟩ := hOut.1 hoh
      have hgo := hAfter (storeMem m i64 (scrBufs.getD 1 (0#64, [])).1 0#64) hreads
      clear hAfter; sym => fsteps

/-! ## 3. Compile-Time `#eval`-Verified Zero-Hyp (`isForall = false`) Master Witness -/

/-- **Compile-Time `#eval`-Verified Zero-Hypothesis (`isForall = false` raw & `Meta.whnf`)
Stage-4 Deep-DAG Multi-Binary `8 MiB` X64 Master Witness (`<= std3`, `0` Arm64 imports, `0`
`public import`s):** jointly certifies all 4 pillars across the `1,589`-fn `KernelV4Deep` +
6-solver x86-64 stream (`990` `KernelV4Deep` + `599` 6-solver fns, `135` exports, `26` `.fnAddr`
callbacks, `6`-entry `.data.rel.ro` table, baked-in `2,018 B` `mv_kissat`). Pillar 3's `5/6`
universal slab-independence is unconditional; the `6/6` universal clause and Pillar 4's live
`byteSemRoRel8M` `img.Spec` clause on `lk_sf_v4d_check_single_file_std3_budget` are explicitly
conditional on `CecFdPairTailRelocHyp`. -/
theorem lkSfV4DeepMultiBinX64_zero_hyp_witness :
    -- 1. `1,589`-fn stream (`990` `KernelV4Deep` + `599` 6-solver), `135` exports, `6`-entry table:
    (lkSfV4DeepMultiBinRoExports.length = 135 ∧ lkSfV4DeepMultiBinRoExports.Nodup ∧
     (lkSfV4DeepMultiBinAllFns.map Fn.name).Nodup ∧
     lkSfV4DeepMultiBinAllFns.length = 1589 ∧
     lkSfV2MultiSolverFns.length = 599 ∧
     abiClean lkSfV4DeepMultiBinAllX64Code = true ∧
     noBareRelLabelProg lkSfV4DeepMultiBinAllX64Code = true ∧
     multi6VerifiedBins.length = 6 ∧ lkSfV4DeepMultiBinRoDefs.length = 10 ∧
     mv_kissat.length = 2018) ∧
    -- 2. Concrete `RoConformsAt lkSfV4DeepMultiBinMod witRo` + `CodeAddrsNonNull`
    --    + live `rodataMemAt_extract_v2MultiBinTable_and_builtinMv` extraction:
    (RoConformsAt lkSfV4DeepMultiBinMod witRo ∧ LkSfV4DeepMultiBinCodeAddrsNonNull witRo ∧
     ∃ (tblPtr cntPtr mvPtr mvLenPtr : BitVec 64)
       (vals : List NativeBinEntryVal) (hlen : vals.length = 6) (R : Mem 64 → Prop),
       witRo.addr "lk_sf_native_bin_table" = some tblPtr ∧
       witRo.addr "lk_sf_native_bin_count" = some cntPtr ∧
       witRo.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
       witRo.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
       ((SfNativeBinTableMem witRo multi6VerifiedBins tblPtr ⋆ cell64 cntPtr 6#64) ⋆
        (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) witRo.mem ∧
       ∀ i (hi : i < 6), witRo.codeAddr (multi6TableEntries[i]'hi).fnSym =
         some (vals[i]'(hlen ▸ hi)).fnPtr) ∧
    -- 3. All `6/6` concrete non-vacuity + `5/6` unconditional + `6/6` universal slab-independence:
    (NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
     NativeBinAlignedSlabIndep cecVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
     NativeBinAlignedSlabIndep cecFdVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
     NativeBinAlignedSlabIndep ariscaVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
     NativeBinAlignedSlabIndep lratVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
     NativeBinAlignedSlabIndep orderVerifiedBin (ByteArray.mk #[0]) ByteArray.empty 0 0 ∧
     (∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
       Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
       ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
     (CecFdPairTailRelocHyp → ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
       Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
       ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)) ∧
    -- 4. Live `Amd64.Native.byteSemRoRel8M` (`8 MiB`) on
    --    `lk_sf_v4d_check_single_file_std3_budget`: short-slab `rc = 15#64` witness.
    (Amd64.Native.byteSemRoRel8M.arch = .x86_64 ∧ maxNativeStack8M = 8388608 ∧
     ∀ (img : RoCodeImage), lkSfV4DeepMultiBinX64Built img → CecFdPairTailRelocHyp →
       img.Spec Amd64.Native.byteSemRoRel8M (nativeArenaDom v4dStd3BudgetAbi0 4096)
         "lk_sf_v4d_check_single_file_std3_budget" v4dStd3BudgetAbi0
         (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) := by
  have hro : lkSfV4DeepMultiBinMod.rodata = lkSfV2MultiBinMod.rodata := by
    dsimp only [lkSfV4DeepMultiBinMod, lkSfV4DeepFullModWithRodata,
      lkSfV2MultiBinMod, lkSfV2FullModWithRodata]
  have hconfV2 : RoConformsAt lkSfV2MultiBinMod witRo := by
    have hc := witRo_roConforms
    dsimp only [RoConformsAt, Module.roNames] at hc ⊢
    rw [← hro]; exact hc
  obtain ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R, haTbl, haCnt, haMv, haMvL, _,
      hmem, hall⟩ := rodataMemAt_extract_v2MultiBinTable_and_builtinMv hconfV2
  exact ⟨⟨by t_kernel_rfl, lkSfV4DeepMultiBinRoExports_nodup,
      lkSfV4DeepMultiBinAllX64_namesNodup, lkSfV4DeepMultiBinAllX64_total_fns,
      lkSfV2MultiSolverFns_length, lkSfV4DeepMultiBinAllX64Code_abiClean,
      lkSfV4DeepMultiBinAllX64Code_noBareRel, by t_kernel_rfl,
      by t_kernel_rfl, by t_kernel_rfl⟩,
    ⟨witRo_roConforms, witRo_codeAddrsNonNull, tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
      haTbl, haCnt, haMv, haMvL, hmem, fun i hi => (hall i hi).2.2.1⟩,
    ⟨bvSolve_nonvacuous_empty.1, cec_nonvacuous_empty.1, cecFd_nonvacuous_empty.1,
     arisca_nonvacuous_empty.1, lrat_nonvacuous_empty.1, order_nonvacuous_unaligned1.1,
     multi5_universal_alignedSlabIndep, multi6_universal_alignedSlabIndep_of_fdPairHyp⟩,
    ⟨byteSemRoRel8M_arch, rfl, fun img hb hfd => v4d_shortSlab_spec_byteSemRoRel8M img hb hfd⟩⟩

#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV4DeepMultiBinX64_zero_hyp_witness
  let some ci := env.find? nm | throwError "missing {nm}"
  if ci.type.isForall then
    throwError "{nm} must be 0-hyp raw (isForall = false), got: {ci.type}"
  let wty ← Lean.Meta.whnf ci.type
  if wty.isForall then
    throwError "{nm} must be 0-hyp under Meta.whnf (isForall = false), got: {wty}"
  IO.println s!"0-hyp verified (raw & Meta.whnf): {nm} \
    (isForall = false, 1589 fns, 135 exports, 26 fnAddr, 6 solvers, 8 MiB)"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lkSfV4DeepMultiBinX64_zero_hyp_witness]

#assert_std3 lkSfV4DeepMultiBinX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV4DeepX64WitnessTest
