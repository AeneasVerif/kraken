/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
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
# Zero-Hypothesis (`isForall = false`) Leaf Audit of V2 Multi-Binary `8 MiB` X64 Emitter
(`Lk4fSfV2MultiBinX64Test`)

Strictly X64-isolated (`checkEnvNoArm`), leaf test (`0` `public import`s per `[M6]`), `<= std3`,
`100%` direct `#assert_std3` + `checkAllowedAxioms`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
ZERO new `structure` / `inductive` / `class` / `abbrev .*Hyp` declarations.

Exercises ALL four pillars of `Lk4fSfV2MultiBinX64Emit` via a compile-time `#eval`-verified
**`0`-hypothesis (`isForall = false`)** witness theorem `lkSfV2MultiBinX64_zero_hyp_witness`:
1. **`1,461`-fn X64 Stream, `38` Exports, `6`-Entry Table + `2018 B` `mv_kissat`, & Hygiene:**
   `lkSfV2MultiBinAllX64_namesNodup`, `lkSfV2MultiBinAllX64_total_fns` (`= 1461` = `862` V2 + `599`
   multi6 solvers), `abiClean`, `noBareRelLabelProg`, `lkSfV2MultiBinRoExports.Nodup` (`38` syms),
   `multi6Table_meta_ok`.
2. **Concrete Non-Vacuous `RoConformsAt lkSfV2MultiBinMod witRo` & Live Rodata Extraction:**
   constructs a concrete `witRo : RoState` with all `10` `.rodata`/`.data.rel.ro` definitions
   (all `6` trigger strings + `240 B` `lk_sf_native_bin_table` + `lk_sf_native_bin_count = 6` +
   `2018 B` `mv_kissat` + `lk_sf_v2_builtin_mv_len_val = 2018`) and all `16` non-null code
   addresses, then directly instantiates `rodataMemAt_extract_v2MultiBinTable_and_builtinMv`!
3. **All `6/6` Verified Static 3-`ByteArray` Deterministic Solver Non-Vacuity & Slab-Independence:**
   concrete witnesses for `bv_solve_bytes_buf`, `cec_check_bytes`, `cec_fd_check_bytes`,
   `arisca_check_bytes`, `lrat_check_bytes`, `order_check_unsat_bytes` + unconditional `5/6`
   `multi5_universal_alignedSlabIndep` + `6/6` `multi6_universal_alignedSlabIndep_of_fdPairHyp`.
4. **Live `Amd64.Native.byteSemRoRel8M` (`8 MiB`) Instantiation:**
   discharges ALL 2-pass hypotheses on `lkSfV2MultiBinX64_spec_byteSemRoRel8M` for
   `lk_sf_v2_check_single_file_std3` (`mbV2Std3Abi0`, `slabLen = 0`, `rc = 15#64`,
   `outs = #[encodeU64LE 0]`) for any `lkSfV2MultiBinX64Built img` modulo `CecFdPairTailRelocHyp`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2MultiBinX64Test

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCecFd
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64Emit
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2MultiBinX64Test"

/-! ## 1. Concrete `witRo : RoState` Witness for `RoConformsAt lkSfV2MultiBinMod` -/

private def witRoSlots : List (Sym × BitVec 64) :=
  (lkSfV2MultiBinMod.rodata.zipIdx).map fun (d, i) =>
    (d.name, BitVec.ofNat 64 (0x100000 + i * 4096))

private def witCodeSlots : List (Sym × BitVec 64) :=
  ((lkSfV2AllFnAddrSyms ++ lkSfV2MultiBinExtraCodeSyms).zipIdx).map fun (s, i) =>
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
  mem := witPackMem 0x100000 lkSfV2MultiBinMod.rodata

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

private theorem witRo_roConforms : RoConformsAt lkSfV2MultiBinMod witRo := by
  refine ⟨listNodup_nodup (by t_kernel_rfl : listNodup lkSfV2MultiBinMod.roNames = true), emp, ?_⟩
  rw [sep_emp]
  have hlen : lkSfV2MultiBinMod.rodata.length = 10 := by t_kernel_rfl
  exact witPackMem_rodataMemAt lkSfV2MultiBinMod.rodata 0x100000
    (by t_kernel_rfl) (by decide) (by rw [hlen]; decide)

private theorem witRo_codeAddrsNonNull : LkSfV2MultiBinCodeAddrsNonNull witRo := by
  have hc : ∀ syms : List Sym,
      syms.all (fun s => match witCodeAddr s with | some p => p != 0#64 | none => false) = true →
      ∀ s ∈ syms, ∃ p : BitVec 64, witRo.codeAddr s = some p ∧ p ≠ 0#64 := by
    intro syms h s hs
    have h1 := List.all_eq_true.mp h s hs
    cases hlu : witCodeAddr s with
    | none => rw [hlu] at h1; cases h1
    | some p => rw [hlu] at h1; exact ⟨p, hlu, bne_iff_ne.mp h1⟩
  exact ⟨⟨hc lkSfV2AllFnAddrSyms (by t_kernel_rfl), hc lkSfV2ExtraCodeSyms (by t_kernel_rfl)⟩,
    hc multi6EntrySyms (by t_kernel_rfl)⟩

/-! ## 2. Live `Amd64.Native.byteSemRoRel8M` Instantiation (`mbV2Std3Abi0`, `slabLen = 0`) -/

private def mbV2Std3Abi0 : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .scratchLen 0, .ptr 0, .len 0, .scratchPtr 1]
    #[0, 8] #[(1, 8)]

private theorem mbV2Std3Abi0_scratchWellFormed : mbV2Std3Abi0.scratchWellFormed = true := by
  simp [mbV2Std3Abi0, NativeAbi.ofArgs, NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed]

private theorem mb_loadVal_ro_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64}
    {R : Mem 64 → Prop} (hcell : (cell64 p v ⋆ R) ro.mem) (hdisj : ro.mem.inter m = ∅) :
    loadVal (roLoadMem ro.mem m) i64 p = some v := by
  have h2 : ((cell64 p v ⋆ R) ⋆ Eq m) (roLoadMem ro.mem m) :=
    sep_iff.mpr ⟨ro.mem, m, rfl, hdisj, hcell, rfl⟩
  exact loadVal_cell64 (sep_cast h2 (sep_assoc _ _ _))

private theorem mb_shortSlab_arena_reads_zero {m : Mem 64}
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs mbV2Std3Abi0.scratch)
    (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) :
    let outPtr := (scrBufs.getD 1 (0#64, [])).1
    (outPtr ≠ 0#64 → ∃ R, (cell64 outPtr 0#64 ⋆ R) m ∧
      ArenaReadsOuts (storeMem m i64 outPtr 0#64) scrBufs mbV2Std3Abi0.outs #[encodeU64LE 0]) ∧
    ArenaReadsOuts m scrBufs mbV2Std3Abi0.outs #[encodeU64LE 0] := by
  rcases hscr with ⟨hlen, hget⟩
  have hlen2 : scrBufs.length = 2 := by simpa [mbV2Std3Abi0, NativeAbi.ofArgs] using hlen
  rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
  have hb1 : b1.2 = List.replicate 8 0 := by
    simpa [mbV2Std3Abi0, NativeAbi.ofArgs] using hget 1 (by decide)
  have hb1Eq : b1.2 = encodeU64LE 0 := by rw [hb1]; rfl
  dsimp only [arenaMem] at hm; rw [hb1Eq] at hm
  have hOutMem : (bytes b1.1 (encodeU64LE 0) ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := by
    framecalc
  have hCellEq : bytes b1.1 (encodeU64LE 0) = cell64 b1.1 0#64 := by
    dsimp only [cell64, cell, bytes, encodeU64LE]; rfl
  have hCell0 : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2)) m := hCellEq ▸ hOutMem
  have hReads0 : ArenaReadsOuts m [b0, b1] mbV2Std3Abi0.outs #[encodeU64LE 0] :=
    ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) hOutMem)
  refine ⟨fun _ => ⟨arenaMem inBufs ⋆ bytes b0.1 b0.2, hCell0, ?_⟩, hReads0⟩
  have hPost : (cell64 b1.1 0#64 ⋆ (arenaMem inBufs ⋆ bytes b0.1 b0.2))
      (storeMem m i64 b1.1 0#64) :=
    (store_cell64 0#64 hCell0).2
  exact ArenaReadsOuts.singleton (loadBytes_sep_At (by decide) (hCellEq.symm ▸ hPost))

private def mbShortFns : List Fn :=
  [ lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len
  , lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3 ]

private def mbShortEnv (ro : RoState) : Env :=
  foldFnEnv ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False) mbShortFns

private theorem mbShortEnv_of_not_mem (ro : RoState) {fn : Sym}
    (hnot : fn ∉ mbShortFns.map Fn.name) {as bs : List Ty} {xs m Q X} :
    mbShortEnv ro fn as bs xs m Q X → False := by
  dsimp only [mbShortEnv]
  rw [foldFnEnv_eq_of_not_mem hnot]; exact id

private theorem mb_eq_of_map_nodup {α : Type _} {β : Type _} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b
  | [], _, _, ha, _, _, _ => nomatch ha
  | x :: xs, hnd, a, ha, b, hb, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem ha'))
    · exact mb_eq_of_map_nodup hnd.2 a ha' b hb' heq

private theorem mb_v2Std3_shortSlab_spec_byteSemRoRel8M
    (img : RoCodeImage) (hbuilt : lkSfV2MultiBinX64Built img) (hfd : CecFdPairTailRelocHyp) :
    img.Spec Amd64.Native.byteSemRoRel8M (nativeArenaDom mbV2Std3Abi0 4096)
      "lk_sf_v2_check_single_file_std3" mbV2Std3Abi0
      (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0]) := by
  have hAdWf : ∀ f ∈ lkSfV2AdLayer_fns, f.Wf := lkSfV2AdLayer_fns_wf
  have hSplit3b : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]; simp only [List.append_assoc]
  have hPreWf : ∀ f ∈ lkSfV2AdPre_fns, f.Wf :=
    fun f hf => hAdWf f (hSplit3b ▸ List.mem_append_left _ hf)
  have hPostWf : ∀ f ∈ lkSfV2AdPost_fns, f.Wf :=
    fun f hf => hAdWf f (hSplit3b ▸ List.mem_append_right _ hf)
  have hSyncWf : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf := fun f hf =>
    hAdWf f (by
      dsimp only [lkSfV2SyncMod, lkSfV2AdLayer_fns, lkSfV2SimpleInd_fns, lkSfV2SyncSrc_fns] at hf ⊢
      simp only [List.mem_append, List.mem_cons] at hf ⊢; simp_all)
  have hCbCoreWf : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf := lkSfV2CbCore_fns_wf
  have hAccCbWf : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf := fun f hf =>
    hAdWf f (by
      dsimp only [lkSfV2AccelCbMod, lkSfV2AdLayer_fns, lkSfV2EntrySrc_fns] at hf ⊢
      rcases List.mem_singleton.mp hf with rfl
      simp only [List.mem_append, List.mem_cons, true_or, or_true])
  have hShortSub : ∀ g ∈ mbShortFns, g ∈ lkSfV2AdPost_fns := fun g hg => by
    dsimp only [mbShortFns] at hg
    dsimp only [lkSfV2AdPost_fns, lkSfV2NbRoAccessor_fns, lkSfV2EntrySrc_fns]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [List.mem_append, List.mem_cons, true_or, or_true]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [List.mem_append, List.mem_cons, true_or, or_true]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [List.mem_append, List.mem_cons, true_or, or_true]
    rcases List.mem_singleton.mp hg with rfl
    simp only [List.mem_append, List.mem_cons, true_or, or_true]
  have hFullNd : (lkSfV2FullMod.fns.map Fn.name).Nodup := by
    have h := lkSfV2KissatAllX64_namesNodup
    rw [List.map_append, List.nodup_append] at h; exact h.1
  have hPrePostSplit : lkSfV2FullMod.fns =
      (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
       lkSfV2NbHelperMod.fns ++ lkSfV2AdPre_fns) ++ lkSfV2AdPost_fns := by
    change lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ lkSfV2AdLayer_fns = _
    rw [hSplit3b]; simp only [List.append_assoc]
  have hDisjPost : ∀ nm ∈ (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ lkSfV2AdPre_fns).map Fn.name, nm ∉ mbShortFns.map Fn.name := by
    rw [hPrePostSplit, List.map_append, List.nodup_append] at hFullNd
    intro nm hnm hm
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    exact hFullNd.2.2 g.name hnm g.name (List.mem_map_of_mem (hShortSub g hg)) rfl
  have hNoShortRt : ∀ f ∈ lkSfRtLiveMod.fns, f.name ∉ mbShortFns.map Fn.name := fun f hf =>
    hDisjPost f.name (List.mem_map_of_mem (by simp [hf]))
  have hNoShortAcc : ∀ f ∈ lkSfAccHookMod.fns, f.name ∉ mbShortFns.map Fn.name := fun f hf =>
    hDisjPost f.name (List.mem_map_of_mem (by simp [hf]))
  have hNoShortL2 : ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, f.name ∉ mbShortFns.map Fn.name := by
    have hchk : lkSfV2TcX64FlatFns.all
        (fun tf => !(mbShortFns.map Fn.name).contains tf.name) = true := by t_kernel_rfl
    intro f hf hm
    rw [lkSfV2TcX64BudgetMod_fns_flat_eq] at hf
    obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp hf
    have h1 := List.all_eq_true.mp hchk tf htf
    change tf.name ∈ mbShortFns.map Fn.name at hm
    rw [List.contains_iff_mem.mpr hm] at h1; cases h1
  have hNoShortNb : ∀ f ∈ lkSfV2NbHelperMod.fns, f.name ∉ mbShortFns.map Fn.name := fun f hf =>
    hDisjPost f.name (List.mem_map_of_mem (by simp [hf]))
  have hNoShortPre : ∀ f ∈ lkSfV2AdPre_fns, f.name ∉ mbShortFns.map Fn.name := fun f hf =>
    hDisjPost f.name (List.mem_map_of_mem (by simp [hf]))
  have hMemStd3 : (⟨"lk_sf_v2_check_single_file_std3", nativeSig mbV2Std3Abi0.args.toList, [i64],
      lk_sf_v2_check_single_file_std3_body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns := by
    change lk_sf_v2_check_single_file_std3 ∈ lkSfV2AdLayer_fns
    dsimp only [lkSfV2AdLayer_fns, lkSfV2EntrySrc_fns]
    simp only [List.mem_append, List.mem_cons, true_or, or_true]
  have hNoexShort : ∀ ro g as bs xs m Q X,
      mbShortEnv ro g as bs xs m Q X → mbShortEnv ro g as bs xs m Q (fun _ _ _ _ => False) :=
    fun ro g as bs xs m Q X h =>
      foldFnEnv_xFree ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False) mbShortFns
        g as bs xs m Q X (fun _ _ _ _ => False) h
  have hDomMono : ∀ ins, nativeArenaDom mbV2Std3Abi0 4096 ins = true →
      nativeArenaDom mbV2Std3Abi0 maxNativeArenaBytes ins = true := by
    intro ins hd
    dsimp only [nativeArenaDom] at hd ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hd
    have hle : (ins.toList.map List.length).sum + mbV2Std3Abi0.scratch.toList.sum ≤ 4096 :=
      of_decide_eq_true h2
    have hbig : 4096 ≤ maxNativeArenaBytes := by decide
    exact Bool.and_eq_true _ _ |>.mpr ⟨h1, decide_eq_true (Nat.le_trans hle hbig)⟩
  refine lkSfV2MultiBinX64_spec_byteSemRoRel8M img hbuilt
    (fun _ _ _ _ _ _ _ _ => False) mbShortEnv
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hNoexShort
    (fun _ _ _ f hf => ⟨lkSfRtLive_fns_wf f hf, fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ f hf => ⟨lkSfAccHook_fns_wf f hf, fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
    (fun _ _ _ f hf => ⟨lkSfV2NbHelper_fns_wf f hf, fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ f hf => ⟨hSyncWf f hf, fun _ _ _ _ h => False.elim h⟩)
    (fun _ _ _ f hf => ⟨hAccCbWf f hf, fun _ _ _ _ h => False.elim h⟩)
    (fun ro _ _ f hf => ⟨lkSfRtLive_fns_wf f hf,
      fun _ _ _ _ h => False.elim (mbShortEnv_of_not_mem ro (hNoShortRt f hf) h)⟩)
    (fun ro _ _ f hf => ⟨lkSfAccHook_fns_wf f hf,
      fun _ _ _ _ h => False.elim (mbShortEnv_of_not_mem ro (hNoShortAcc f hf) h)⟩)
    (fun ro _ _ f hf _ _ _ _ h => False.elim (mbShortEnv_of_not_mem ro (hNoShortL2 f hf) h))
    (fun ro _ _ f hf => ⟨lkSfV2NbHelper_fns_wf f hf,
      fun _ _ _ _ h => False.elim (mbShortEnv_of_not_mem ro (hNoShortNb f hf) h)⟩)
    (fun ro _ _ f hf => ⟨hPreWf f hf,
      fun _ _ _ _ h => False.elim (mbShortEnv_of_not_mem ro (hNoShortPre f hf) h)⟩)
    (multi6_universal_alignedSlabIndep_of_fdPairHyp hfd)
    (fun _ _ _ f hf => ⟨hCbCoreWf f hf, fun _ _ _ _ h => False.elim h⟩)
    (fun ro _ _ f hf => ⟨hPostWf f hf, fun xs m P E hΓ => ?_⟩)
    (by decide : "lk_sf_v2_check_single_file_std3" ∈ lkSfV2MultiBinRoExports)
    lk_sf_v2_check_single_file_std3_body hMemStd3 mbV2Std3Abi0_scratchWellFormed
    hDomMono
    (fun ro hconf _ ins _ inBufs scrBufs _ hscr _ _ m hm hdisj => ?_)
  · -- `hL3bPost`: every `f ∈ lkSfV2AdPost_fns` refines `mbShortEnv ro`!
    have hxBot : EnvXFree (fun _ _ _ _ _ _ _ => False : Env) := fun _ _ _ _ _ _ _ _ h => h.elim
    have hPostNd : (lkSfV2AdPost_fns.map Fn.name).Nodup := by
      have hnd := lkSfV2AdLayer_names_nodup
      rw [hSplit3b, List.map_append, List.nodup_append] at hnd; exact hnd.2.1
    have hEnvMono : ∀ {g : Fn} {xs0 m0 Q0 E0}, g ∈ mbShortFns →
        mbShortEnv ro g.name g.as g.rs xs0 m0 Q0 E0 →
        Func.wpRoInd ro (mbShortEnv ro)
          (lkSfV2MultiBinAdCodeSpec (fun _ _ _ _ _ _ _ _ => False) mbShortEnv
            (lkSfCoreVmCodeSpec (fun _ _ _ _ _ _ _ _ => False)) ro)
          g.body xs0 m0 Q0 E0 := by
      intro g xs0 m0 Q0 E0 hg hΓg
      have hwp0 := foldFnEnv_wp (ro := ro) (Ψ := lkSfBotCodeSpec) (fns := mbShortFns)
        (Γ₀ := fun _ _ _ _ _ _ _ => False) (dom := []) hxBot (fun _ _ _ _ _ _ _ hF => hF.elim)
        (listNodup_nodup (by t_kernel_rfl : listNodup (mbShortFns.map Fn.name) = true))
        (fun _ _ h => nomatch h) g hg xs0 m0 Q0 E0 hΓg
      dsimp only [Func.wpRoInd] at hwp0 ⊢
      exact wpRoInd_conseq (RoState.CodeExtends.refl ro)
        (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp0
    by_cases hmem : f.name ∈ mbShortFns.map Fn.name
    · obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
      have hfg : f = g := mb_eq_of_map_nodup hPostNd f hf g (hShortSub g hg) hgnm.symm
      subst hfg; exact hEnvMono hg hΓ
    · exact False.elim (mbShortEnv_of_not_mem ro hmem hΓ)
  · -- `hbodySpec`: short-slab (`slabLen = 0`) WP via `rodataMemAt_extract_v2MultiBinBuiltinMv`!
    obtain ⟨mvPtr, mvLenPtr, Rro, haMv, haMvL, _, hRoMem⟩ :=
      rodataMemAt_extract_v2MultiBinBuiltinMv hconf
    have hRoCell : (cell64 mvLenPtr 2018#64 ⋆ (bytes mvPtr mv_kissat ⋆ Rro)) ro.mem := by
      framecalc using hRoMem
    have hxBot : EnvXFree (fun _ _ _ _ _ _ _ => False : Env) := fun _ _ _ _ _ _ _ _ h => h.elim
    have hLenZero : BitVec.ofNat 64 (scrBufs.getD 0 (0#64, [])).2.length = 0#64 := by
      rcases hscr with ⟨hlen, hget⟩
      have hlen2 : scrBufs.length = 2 := by simpa [mbV2Std3Abi0, NativeAbi.ofArgs] using hlen
      rcases scrBufs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlen2
      have hb0 : b0.2 = List.replicate 0 0 := by
        simpa [mbV2Std3Abi0, NativeAbi.ofArgs] using hget 0 (by decide)
      simp [hb0]
    have hMvPtr : ∀ (Q0 : LeanQbe.T.Post [i64]), Q0 (mvPtr, ()) m →
        foldFnEnv ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False)
          [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native]
          "lk_sf_v2_builtin_mv_ptr" [] [i64] () m Q0 (fun _ _ _ _ => False) := fun Q0 hQ0 => by
      have hSp : [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native] =
          [] ++ lk_sf_v2_builtin_mv_ptr :: [lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native] :=
        rfl
      rw [hSp]
      refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_ptr) hxBot (by decide) ?_
      exact ⟨mvPtr, haMv, hQ0⟩
    have hMvLen : ∀ (Q0 : LeanQbe.T.Post [i64]), Q0 (2018#64, ()) m →
        foldFnEnv ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False)
          [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native]
          "lk_sf_v2_builtin_mv_len" [] [i64] () m Q0 (fun _ _ _ _ => False) := fun Q0 hQ0 => by
      have hSp : [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native] =
          [lk_sf_v2_builtin_mv_ptr] ++ lk_sf_v2_builtin_mv_len :: [lk_sf_v2_check_arena_native] :=
        rfl
      rw [hSp]
      refine foldFnEnv_intro_split (f := lk_sf_v2_builtin_mv_len) hxBot (by decide) ?_
      exact ⟨mvLenPtr, haMvL, 2018#64, mb_loadVal_ro_cell64 hRoCell hdisj, hQ0⟩
    have hArena : ∀ (slabPtr filePtr fileLen : BitVec 64),
        let outPtr := (scrBufs.getD 1 (0#64, [])).1
        foldFnEnv ro lkSfBotCodeSpec (fun _ _ _ _ _ _ _ => False)
          [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native]
          "lk_sf_v2_check_arena_native" [i64, i64, i64, i64, i64, i64] [i64]
          (slabPtr, 0#64, filePtr, fileLen, mvPtr, outPtr, ()) m
          (fun rets m' => ∃ outs : NativeOutputs,
            ArenaReadsOuts m' scrBufs mbV2Std3Abi0.outs outs ∧
            rets.1 = 15#64 ∧ outs = #[encodeU64LE 0])
          (fun _ _ _ _ => False) := by
      intro slabPtr filePtr fileLen
      have hOut := mb_shortSlab_arena_reads_zero hscr hm
      have hSp : [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native] =
          [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len] ++
            lk_sf_v2_check_arena_native :: [] := rfl
      rw [hSp]
      refine foldFnEnv_intro_split (f := lk_sf_v2_check_arena_native) hxBot (by simp) ?_
      unfold Func.wpRoInd lk_sf_v2_check_arena_native lk_sf_v2_check_arena_native_body
      rintro ⟨_J0, ⟨⟩⟩ ⟨hJ0, _⟩; dsimp only [Blocks.get] at hJ0
      have hAfter : ∀ m0, ArenaReadsOuts m0 scrBufs mbV2Std3Abi0.outs #[encodeU64LE 0] →
          _J0 () m0 := by
        intro m0 h0; apply hJ0
        by_cases hsp : slabPtr = 0#64
        · subst hsp; sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
        · sym => fsteps; ftactic => exact ⟨#[encodeU64LE 0], h0, rfl, rfl⟩
      clear hJ0
      by_cases hoh : (scrBufs.getD 1 (0#64, [])).1 = 0#64
      · have hgo := hAfter m hOut.2; clear hAfter; rw [hoh]; sym => fsteps
      · obtain ⟨Roh, hCell, hreads⟩ := hOut.1 hoh
        have hgo := hAfter (storeMem m i64 (scrBufs.getD 1 (0#64, [])).1 0#64) hreads
        clear hAfter; sym => fsteps
    dsimp only [mbShortEnv, mbShortFns]
    have hFin : [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len,
        lk_sf_v2_check_arena_native, lk_sf_v2_check_single_file_std3] =
        [lk_sf_v2_builtin_mv_ptr, lk_sf_v2_builtin_mv_len, lk_sf_v2_check_arena_native] ++
          lk_sf_v2_check_single_file_std3 :: [] := rfl
    rw [hFin]
    refine foldFnEnv_intro_split (f := lk_sf_v2_check_single_file_std3) hxBot (by simp) ?_
    have hMvLen2 := hMvLen (fun r m' => r = (2018#64, ()) ∧ m' = m) ⟨rfl, rfl⟩
    have hMvPtr2 := hMvPtr (fun r m' => r = (mvPtr, ()) ∧ m' = m) ⟨rfl, rfl⟩
    dsimp only [mbV2Std3Abi0, NativeAbi.ofArgs, nativeArgs, evalNativeArg]
    rw [hLenZero]
    unfold Func.wpRoInd lk_sf_v2_check_single_file_std3 lk_sf_v2_check_single_file_std3_body
    sym => fsteps; ftactic =>
      refine ⟨_, _, hMvLen2, ?_, fun _ _ _ _ h => h.elim⟩
      rintro ⟨mvL, ⟨⟩⟩ m1 ⟨heqL, rfl⟩; cases heqL
      sym => fsteps; ftactic =>
        refine ⟨_, _, hMvPtr2, ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨mvP, ⟨⟩⟩ m2 ⟨heqP, rfl⟩; cases heqP
        sym => fsteps; ftactic =>
          refine ⟨_, _, hArena _ _ _, ?_, fun _ _ _ _ h => h.elim⟩
          intro rets m' hret; exact hret

/-! ## 3. Compile-Time `#eval`-Verified `0`-Hyp (`isForall = false`) Master Witness -/

/-- **Compile-Time `#eval`-Verified `0`-Hypothesis (`isForall = false`) V2 Multi-Binary `8 MiB`
X64 Master Witness (`<= std3`, `0` Arm64 imports, `0` `public import`s):**
jointly certifies all 4 pillars across the `1,461`-fn V2 + 6-solver x86-64 stream! -/
theorem lkSfV2MultiBinX64_zero_hyp_witness :
    -- 1. `1,461`-fn stream, `38` exports, `6`-entry table + `2018 B` `mv_kissat`, & hygiene:
    (lkSfV2MultiBinRoExports.length = 38 ∧ lkSfV2MultiBinRoExports.Nodup ∧
     (lkSfV2MultiBinAllFns.map Fn.name).Nodup ∧ lkSfV2MultiBinAllFns.length = 1461 ∧
     lkSfV2MultiSolverFns.length = 599 ∧
     abiClean lkSfV2MultiBinAllX64Code = true ∧
     noBareRelLabelProg lkSfV2MultiBinAllX64Code = true ∧
     multi6VerifiedBins.length = 6 ∧ multi6TableEntries.length = 6 ∧
     multi6TableRoDefs.length = 7 ∧ multi6EntrySyms.Nodup ∧
     lkSfV2MultiBinRoDefs.length = 10 ∧ mv_kissat.length = 2018) ∧
    -- 2. Concrete `RoConformsAt lkSfV2MultiBinMod witRo` + `LkSfV2MultiBinCodeAddrsNonNull`
    --    + live `rodataMemAt_extract_v2MultiBinTable_and_builtinMv` extraction:
    (RoConformsAt lkSfV2MultiBinMod witRo ∧ LkSfV2MultiBinCodeAddrsNonNull witRo ∧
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
    -- 4. Live `Amd64.Native.byteSemRoRel8M` (`8 MiB`) on `lk_sf_v2_check_single_file_std3`:
    (Amd64.Native.byteSemRoRel8M.arch = .x86_64 ∧ maxNativeStack8M = 8388608 ∧
     ∀ (img : RoCodeImage), lkSfV2MultiBinX64Built img → CecFdPairTailRelocHyp →
       img.Spec Amd64.Native.byteSemRoRel8M (nativeArenaDom mbV2Std3Abi0 4096)
         "lk_sf_v2_check_single_file_std3" mbV2Std3Abi0
         (fun _ obs => obs.rc = 15#64 ∧ obs.outs = #[encodeU64LE 0])) := by
  obtain ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
      haTbl, haCnt, haMv, haMvL, hmvLen, hMem, hAll⟩ :=
    rodataMemAt_extract_v2MultiBinTable_and_builtinMv witRo_roConforms
  exact ⟨⟨by decide, lkSfV2MultiBinRoExports_nodup, lkSfV2MultiBinAllX64_namesNodup,
      lkSfV2MultiBinAllX64_total_fns, lkSfV2MultiSolverFns_length,
      lkSfV2MultiBinAllX64Code_abiClean, lkSfV2MultiBinAllX64Code_noBareRel,
      multi6Table_meta_ok.1, multi6Table_meta_ok.2.1, multi6Table_meta_ok.2.2.1,
      multi6Table_meta_ok.2.2.2.2, by decide, hmvLen⟩,
    ⟨witRo_roConforms, witRo_codeAddrsNonNull, tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
      haTbl, haCnt, haMv, haMvL, hMem, fun i hi => (hAll i hi).2.2.1⟩,
    ⟨bvSolve_nonvacuous_empty.1, cec_nonvacuous_empty.1, cecFd_nonvacuous_empty.1,
      arisca_nonvacuous_empty.1, lrat_nonvacuous_empty.1, order_nonvacuous_unaligned1.1,
      multi5_universal_alignedSlabIndep, multi6_universal_alignedSlabIndep_of_fdPairHyp⟩,
    ⟨byteSemRoRel8M_arch, rfl, mb_v2Std3_shortSlab_spec_byteSemRoRel8M⟩⟩

-- Compile-time zero-hypothesis (`isForall = false`) guard on the master witness.
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``lkSfV2MultiBinX64_zero_hyp_witness
  let some info := env.find? nm | throwError "missing headline theorem {nm}"
  if info.type.isForall then
    throwError "headline theorem {nm} must have 0 hypotheses (isForall = false), got {info.type}"
  Lean.logInfo "Lk4fSfV2MultiBinX64Test OK: 0-hyp (isForall = false) verified!"

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [``lkSfV2MultiBinX64_zero_hyp_witness]

#assert_std3 lkSfV2MultiBinX64_zero_hyp_witness

end LeanQbeTest.T.Lk4fSfV2MultiBinX64Test
