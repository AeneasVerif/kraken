/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.LinkBudgetLfp
public import LeanQbe.T.LinkLfp
public import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Examples.Native.AriscaCheck
public import LeanQbe.T.Examples.Native.LratBytes
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnessesCodec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
import LeanQbe.T.Examples.Cec.Build.HybHelpers
import LeanQbe.T.Det.InlineDet
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Multi-Binary Registry, Non-Vacuity Witnesses, Frame Bridge & `.data.rel.ro` Streams
(`SingleFile.NativeBinMulti`)

Strictly architecture-free (`0` X64 / Amd64 / Arm64 / AArch64 imports, `<= std3`, `#assert_std3`,
`0` `sorry`, `0` `maxHeartbeats`, `0` edits to `SingleFile/Kernel.lean`) registry of ALL SIX
already-verified static 3-`ByteArray` (`qbe3Sig → [i64]`, `outLen = 0`, `externs = []`,
`exits = []`, `opsDet = true`, stack bound `≤ 4096 B`) native binaries on `main`:

1. `bvSolveVerifiedBin` (`bvSolveBufUnit` → `"bv_solve_bytes_buf"`, `483` fns, `≤ 2048 B`)
2. `cecVerifiedBin` (`cecUnit` → `"cec_check_bytes"`, `+39` unique fns sharing `481` `kbCore`,
   `2072 ≤ 4096 B`)
3. `cecFdVerifiedBin` (`cecFdUnit` → `"cec_fd_check_bytes"`, `+21` unique fns sharing `520`
   `kbCore ++ cecCore`, `≤ 4096 B`)
4. `ariscaVerifiedBin` (`ariscaUnit` → `"arisca_check_bytes"`, `+44` unique fns sharing `1`
   `u64_mul128`, `784 ≤ 2048 B`)
5. `lratVerifiedBin` (`lratUnit` → `"lrat_check_bytes"`, `+8` unique fns, `≤ 2048 B`)
6. `orderVerifiedBin` (`orderCleanUnit` → `"order_check_unsat_bytes"`, `+4` unique fns, `≤ 2048 B`)

Also provides:
- `multi6VerifiedBins`, `multi6TableEntries`, `multi6TableRoDefs` (`6` entries × `40` B = `240` B
  `.data.rel.ro` dispatch table, `12` relocations: `6` `.roPtr` + `6` `.fnPtr`), and
  `lkSfNbModWithMulti6`.
- Concrete arch-free `NativeBinAlignedSlabIndep` + `Qbe3WpSingleton` non-vacuity witnesses for
  EVERY SINGLE ONE of the 6 binaries (`0` `Qbe3WpAll` vacuity!).
- Target-polymorphic non-empty `.data.rel.ro` Layer-2 frame bridge (`frameRoSpec`,
  `fnSpec_frameRoSpec_of_fnSpecRo`, `fnSpecRo_of_fnSpec_framed`, `semChunksTables_frame_ro`) and
  compositional `LinkedCert` → `Target.FnSpecRo` lifters (`fnSpec_legalEnv_ofModule_sub`,
  `fnSpecRo_nativeBin_of_legalFnSpec`, `standalone_bin_fnSpecRo_of_infix`).
- Exact `u64_mul128` WP-equivalence theorem (`kissat_u64_mul128_wp_iff_arisca`).
- Concrete `<= std3` 4-arg `.data.rel.ro` `LKSF` witness stream builders & adversarial streams
  exercising `lk_sf_native_bin_cb` directly against `.data.rel.ro` `lk_sf_native_bin_table`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Exec
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.NativeBinMulti leaked arch imports: {arch.toList}"

public section

/-! ## 1. `opsDet`, Zero-Exit `orderCleanUnit`, & Entry Membership Across All 6 Binaries -/

theorem bvSolveBufFn_mem_unit : bvSolveBufFn ∈ bvSolveBufUnit.mod.fns := by
  change bvSolveBufFn ∈ bvSolveUnit.mod.fns ++ [bvSolveBufFn]
  exact List.mem_append_right _ List.mem_cons_self

theorem cecUnit_opsDet : cecUnit.mod.opsDet = true := by
  have hKwf : ∀ fn ∈ kissatModule.fns, fn.Wf := fun fn hfn =>
    cecLinked_uninl_moduleOk.wf_mem (List.mem_append_left _ (List.mem_append_left _ hfn))
  have hKDet : kissatModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet hKwf (by t_kernel_rfl)
  have hKPlan : (kissatModule.inlinePlan fullPlan).opsDet = true :=
    Module.inlinePlan_opsDet fullPlan hKwf hKDet
  have hBb : LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecPlanLinked_moduleOk.wf_mem
        (List.mem_append_left _ (List.mem_append_right _ hfn))) (by t_kernel_rfl)
  have hCec : LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => cecPlanLinked_moduleOk.wf_mem (List.mem_append_right _ hfn))
      (by t_kernel_rfl)
  simp only [cecUnit, cecPlanLinkedMod, cecLinkedModOf, cecKbCoreModOf, Module.link,
    Module.opsDet, List.all_append, Bool.and_eq_true] at hKPlan hBb hCec ⊢
  exact ⟨⟨hKPlan, hBb⟩, hCec⟩

theorem cecCheckBytesFn_mem_unit :
    (⟨"cec_check_bytes", qbe3Sig, [i64], cec_check_bytes_body⟩ : Fn) ∈ cecUnit.mod.fns :=
  cecCheckBytesFn_mem_linked (kissatModule.inlinePlan fullPlan)

theorem cecFdUnit_opsDet : cecFdUnit.mod.opsDet = true := by
  have hPlan : cecPlanLinkedMod.opsDet = true := cecUnit_opsDet
  have hPair : cecFrontDoorPairModule.opsDet = true :=
    Module.opsDet_of_exprOpsDet
      (fun fn hfn => LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full.cecFrontDoorPair_moduleOk.wf_mem
        hfn) (by t_kernel_rfl)
  have hWrap : cecFdWrapMod.opsDet = true :=
    Module.opsDet_of_exprOpsDet (fun fn hfn => cecFdWrap_moduleOk.wf_mem hfn) (by t_kernel_rfl)
  simp only [cecFdUnit, cecFdMod, cecFrontDoorLinkedMod, Module.link,
    Module.opsDet, List.all_append, Bool.and_eq_true] at hPlan hPair hWrap ⊢
  exact ⟨⟨hPlan, hPair⟩, hWrap⟩

theorem cecFdCheckBytesFn_mem_unit : cecFdCheckBytesFn ∈ cecFdUnit.mod.fns := by
  change cecFdCheckBytesFn ∈ cecFrontDoorLinkedMod.fns ++ [cecFdCheckBytesFn]
  exact List.mem_append_right _ List.mem_cons_self

theorem ariscaUnit_externs : ariscaUnit.mod.externs = [] := rfl
theorem ariscaUnit_exits : ariscaUnit.mod.exits = [] := rfl

theorem ariscaUnit_opsDet : ariscaUnit.mod.opsDet = true :=
  Module.opsDet_of_exprOpsDet ariscaModule_wf (by t_kernel_rfl)

theorem ariscaCheckBytesFn_mem_unit :
    (⟨"arisca_check_bytes", qbe3Sig, [i64], arisca_check_bytes_body⟩ : Fn) ∈
      ariscaUnit.mod.fns :=
  LeanQbe.T.Examples.Arisca.Build.CertCommon.ariscaCheckBytesFn_mem

/-- Deduplicated `ariscaModule` functions (`44` fns, excluding `u64_mul128` which is shared from
Kissat's `kbCoreCert` chunk #10). -/
@[expose] def ariscaDedupFns : List Fn :=
  ariscaModule.fns.filter (fun f => f.name != "u64_mul128")

/-- Deduplicated `44`-fn ARiSCA module with sole extern `u64_mul128`. -/
@[expose] def ariscaDedupMod : Module where
  fns := ariscaDedupFns
  externs := [⟨"u64_mul128", [i64, i64], [i64, i64]⟩]
  exits := []

theorem arisca_filter_u64_mul128 :
    ariscaDedupFns = ariscaModule.fns.take 3 ++ ariscaModule.fns.drop 4 :=
  LeanQbe.T.Examples.Cec.Build.HybHelpers.filter_map_eq_take_drop Fn.name (· != "u64_mul128")
    ariscaModule.fns 3 "u64_mul128" (by t_kernel_rfl) (by decide) (by t_kernel_rfl)
    (by t_kernel_rfl)

/-- Zero-`inlinePlan`-reduction signature equality for `cecKbCoreModOf (kissatModule.inlinePlan
fullPlan)` (`= KLinked.kbCoreMod`). -/
theorem kbCorePlanMod_fns_sigs :
    (cecKbCoreModOf (kissatModule.inlinePlan fullPlan)).fns.map Fn.sig =
      kissatModule.fns.map Fn.sig ++
        LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.map Fn.sig := by
  have hs := Module.inlinePlan_sigs kissatModule fullPlan
  have hks : (kissatModule.inlinePlan fullPlan).fns.map Fn.sig = kissatModule.fns.map Fn.sig := by
    simpa only [Module.sigs, Module.inlinePlan, kissatModule_noExterns, List.map_nil,
      List.append_nil] using hs
  change ((kissatModule.inlinePlan fullPlan).fns ++
    LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns).map Fn.sig = _
  rw [List.map_append, hks]

private theorem moduleOk_link_left {Γ : Env} {M1 M2 : Module}
    (hM : ModuleOk Γ (M1.link M2)) (hext1 : M1.externs = []) (hex1 : M1.exits = []) :
    ModuleOk Γ M1 := by
  refine ⟨?_, ?_⟩
  · have hnd := hM.nodup
    unfold Module.namesNodup Module.names at hnd ⊢
    simp only [Module.link, hext1, List.map_append, List.map_nil, List.append_nil] at hnd ⊢
    exact (List.nodup_append.mp hnd).1
  · intro pre fn post hsplit
    have hfull : (M1.link M2).fns = pre ++ fn :: (post ++ M2.fns) := by
      dsimp only [Module.link]; rw [hsplit, List.append_assoc, List.cons_append]
    have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre fn (post ++ M2.fns) hfull
    refine ⟨hwf, ?_, hwp⟩
    have hcalls' : fn.callsOk (pre.map Fn.sig ++ M1.externs.map Extern.sig) M1.exits := by
      simpa only [Module.link, hext1, hex1, List.map_nil, List.append_nil] using hcalls
    exact hcalls'

/-- Zero-`inlinePlan`-reduction acyclicity for `cecKbCoreModOf (kissatModule.inlinePlan fullPlan)`,
derived directly from `cecUnit.modOk`! -/
theorem kbCorePlanMod_checkAcyclic :
    (cecKbCoreModOf (kissatModule.inlinePlan fullPlan)).checkAcyclic = true :=
  (moduleOk_parts (moduleOk_link_left (M1 := cecKbCoreModOf (kissatModule.inlinePlan fullPlan))
    (M2 := LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule) cecUnit.modOk rfl rfl)).1

mutual
private theorem expr_callsOk_mono_mb {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) → e.callsOk s₁ ex → e.callsOk s₂ ex
  | .let_ _ k, hc => expr_callsOk_mono_mb hsub (k (Tup.units _)) hc
  | .roAddr _ k, hc | .fnAddr _ k, hc | .load _ _ k, hc => expr_callsOk_mono_mb hsub (k ()) hc
  | .store _ _ k, hc => expr_callsOk_mono_mb hsub k hc
  | .call _ _ k _, hc => ⟨hsub _ hc.1, expr_callsOk_mono_mb hsub (k (Tup.units _)) hc.2⟩
  | .callTable _ _ _ k, hc =>
      ⟨fun f hf => hsub _ (hc.1 f hf), expr_callsOk_mono_mb hsub (k (Tup.units _)) hc.2⟩
  | .callInd _ _ k, hc => expr_callsOk_mono_mb hsub (k (Tup.units _)) hc
  | .stackalloc _ _ body k, hc =>
      ⟨expr_callsOk_mono_mb hsub (body () ()) hc.1,
       expr_callsOk_mono_mb hsub (k (Tup.units _)) hc.2⟩
  | .jnz _ t e, hc => ⟨expr_callsOk_mono_mb hsub t hc.1, expr_callsOk_mono_mb hsub e hc.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, hc => hc
  | .group bodies k, hc =>
    ⟨blocks_callsOk_mono_mb hsub (bodies (Tup.units _)) hc.1,
     expr_callsOk_mono_mb hsub (k (Tup.units _)) hc.2⟩

private theorem blocks_callsOk_mono_mb {s₁ s₂ : List SigEntry} {ex : List Sym}
    (hsub : ∀ x ∈ s₁, x ∈ s₂) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk s₁ ex → bs.callsOk s₂ ex
  | _, .nil, _ => trivial
  | _, .cons b bs, hc =>
    ⟨expr_callsOk_mono_mb hsub (b (Tup.units _)) hc.1, blocks_callsOk_mono_mb hsub bs hc.2⟩
end

private theorem list_filter_prefix_mem {α : Type _} :
    ∀ (xs : List α), xs.Nodup → ∀ (a b : α), (∃ p1 p2, xs = p1 ++ a :: p2 ∧ b ∈ p1) →
      ∀ (q : α → Bool) (r1 r2 : List α), xs.filter q = r1 ++ a :: r2 → q b = true → b ∈ r1 := by
  intro xs hndX a b ⟨p1, p2, hxs, hb⟩ q r1 r2 hflt hqb
  have hfb : b ∈ p1.filter q := List.mem_filter.mpr ⟨hb, hqb⟩
  have hfa : q a = true :=
    (List.mem_filter.mp (hflt ▸ List.mem_append_right _ List.mem_cons_self)).2
  have hndF : (p1.filter q ++ a :: p2.filter q).Nodup := by
    have h := hndX.filter q
    rw [hxs, List.filter_append, List.filter_cons, ite_eq_left hfa] at h
    exact h
  rw [hxs, List.filter_append, List.filter_cons, ite_eq_left hfa] at hflt
  have huniq : ∀ {l1 l2 r1' r2' : List α},
      (l1 ++ a :: l2).Nodup → l1 ++ a :: l2 = r1' ++ a :: r2' → l1 = r1' := by
    intro l1 l2 r1' r2' hndL heq
    induction l1 generalizing r1' with
    | nil =>
      cases r1' with
      | nil => rfl
      | cons y ys =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, h2⟩
        rw [List.nil_append, List.nodup_cons] at hndL
        exact absurd (h2 ▸ List.mem_append_right _ List.mem_cons_self) hndL.1
    | cons x xs' ih =>
      cases r1' with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        rw [List.cons_append, List.nodup_cons] at hndL
        exact absurd (List.mem_append_right _ List.mem_cons_self) hndL.1
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, h2⟩
        rw [List.cons_append, List.nodup_cons] at hndL
        exact congrArg (x :: ·) (ih hndL.2 h2)
  rw [← huniq hndF hflt]; exact hfb

/-- Zero-PHOAS-reduction acyclicity for `ariscaDedupMod` (`44` fns, sole extern `u64_mul128`),
derived directly from `ariscaUnit.modOk`! -/
theorem ariscaDedupMod_checkAcyclic : ariscaDedupMod.checkAcyclic = true := by
  have hM := ariscaUnit.modOk
  have hndA : (ariscaModule.fns.map Fn.name).Nodup := by
    have h := hM.nodup
    unfold Module.namesNodup Module.names at h
    simpa only [ariscaUnit, ariscaModule, List.map_nil, List.append_nil] using h
  have hOk : ModuleOk ariscaUnit.env ariscaDedupMod := by
    refine ⟨?_, ?_⟩
    · unfold Module.namesNodup Module.names
      exact listNodup_nodup (by t_kernel_rfl : listNodup (ariscaDedupMod.fns.map Fn.name ++
        ariscaDedupMod.externs.map Extern.name) = true)
    · intro pre fn post hsplit
      have hsplitF : ariscaModule.fns.filter (fun f => f.name != "u64_mul128") =
          pre ++ fn :: post := hsplit
      have hmemFilt : fn ∈ ariscaModule.fns.filter (fun f => f.name != "u64_mul128") :=
        hsplitF ▸ List.mem_append_right _ List.mem_cons_self
      have hmemFn : fn ∈ ariscaModule.fns := (List.mem_filter.mp hmemFilt).1
      obtain ⟨pre', post', hsplit'⟩ := List.mem_iff_append.mp hmemFn
      have ⟨hwf, hcalls, hwp⟩ := hM.fnsOk pre' fn post' hsplit'
      refine ⟨hwf, ?_, hwp⟩
      have hcalls' : (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk
          (pre'.map Fn.sig) [] := by
        simpa only [Fn.callsOk, ariscaUnit, ariscaModule, List.map_nil, List.append_nil] using
          hcalls
      change (fn.body (fun _ => Unit) (fun _ => Unit) (Tup.units fn.as)).callsOk _ _
      refine expr_callsOk_mono_mb (fun s hs => ?_) _ hcalls'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
      by_cases hnm : g.name = "u64_mul128"
      · apply List.mem_append_right
        have hsigU : ("u64_mul128", [i64, i64], [i64, i64]) ∈ ariscaModule.fns.map Fn.sig := by
          have hm : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128 ∈ ariscaModule.fns := by
            dsimp only [ariscaModule, ariscaFns, LeanQbe.T.Examples.Arisca.Src.Header.fns]
            repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
          exact List.mem_map.mpr ⟨_, hm, rfl⟩
        have hgMem : g ∈ ariscaModule.fns := hsplit' ▸ List.mem_append_left _ hg
        obtain ⟨u, hu, husig⟩ := List.mem_map.mp hsigU
        have hgu : g = u := by
          have hfeq : ∀ {xs : List Fn}, (xs.map Fn.name).Nodup →
              ∀ p ∈ xs, ∀ q ∈ xs, p.name = q.name → p = q := by
            intro xs hnd; exact fun p hp q hq heq => by
              induction xs with
              | nil => nomatch hp
              | cons x xs ih =>
                simp only [List.map_cons, List.nodup_cons] at hnd
                rcases List.mem_cons.mp hp with rfl | hp' <;>
                  rcases List.mem_cons.mp hq with rfl | hq'
                · rfl
                · exact absurd (by rw [heq]; exact List.mem_map_of_mem hq') hnd.1
                · exact absurd (by rw [← heq]; exact List.mem_map_of_mem hp') hnd.1
                · exact ih hnd.2 hp' hq'
          exact hfeq hndA g hgMem u hu (hnm.trans (congrArg Prod.fst husig).symm)
        simp only [ariscaDedupMod, List.map_cons, List.map_nil, List.mem_singleton]
        rw [hgu]; exact husig
      · apply List.mem_append_left
        have hndFn : ariscaModule.fns.Nodup :=
          List.Pairwise.of_map Fn.name (fun _ _ h heq => h (congrArg Fn.name heq)) hndA
        exact List.mem_map_of_mem (list_filter_prefix_mem ariscaModule.fns
          hndFn fn g ⟨pre', post', hsplit', hg⟩
          (fun f => f.name != "u64_mul128") pre post hsplitF (bne_iff_ne.mpr hnm))
  exact (moduleOk_parts hOk).1

theorem lratUnit_externs : lratUnit.mod.externs = [] := rfl
theorem lratUnit_exits : lratUnit.mod.exits = [] := rfl

theorem lratUnit_opsDet : lratUnit.mod.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun f hf => lratUnit.modOk.wf_mem hf) (by t_kernel_rfl)

theorem lratCheckBytesFn_mem_unit :
    (⟨"lrat_check_bytes", qbe3Sig, [i64], lratCheckBytes⟩ : Fn) ∈ lratUnit.mod.fns := by
  dsimp only [lratUnit, lratBytesModule, lratBytesFns, qbe3Sig]
  repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)

/-- Zero-exit packaging of `ordC0_fns` (identical `fns` & `externs = []`, dropping unused
`"c0_abort"` exit entry so `ordC0CleanMod.exits = []` definitionally). -/
@[expose] def ordC0CleanMod : Module where
  fns := ordC0_fns
  externs := []
  exits := []

theorem ordC0CleanMod_acyclic : ordC0CleanMod.checkAcyclic = true := by t_kernel_rfl

theorem ordC0CleanMod_ok : ModuleOk orderEnv ordC0CleanMod := by
  refine Module.moduleOk_of_checkAcyclic ordC0CleanMod_acyclic
    (fun fn hfn => orderModule_ok.wf_mem hfn) fun fn hfn => ?_
  rcases List.mem_iff_append.mp hfn with ⟨pre, post, hsplit⟩
  exact (orderModule_ok.fnsOk pre fn post hsplit).2.2

/-- Closed zero-exit `QbeUnit` for `order_check_unsat_bytes` (`4` fns, `0` externs, `0` exits). -/
@[expose] def orderCleanUnit : QbeUnit := ⟨ordC0CleanMod, orderEnv, ordC0CleanMod_ok⟩

theorem orderCleanUnit_externs : orderCleanUnit.mod.externs = [] := rfl
theorem orderCleanUnit_exits : orderCleanUnit.mod.exits = [] := rfl

theorem orderCleanUnit_opsDet : orderCleanUnit.mod.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun f hf => orderCleanUnit.modOk.wf_mem hf) (by t_kernel_rfl)

theorem orderCheckUnsatBytesFn_mem_unit :
    (⟨"order_check_unsat_bytes", qbe3Sig, [i64], order_check_unsat_bytes_body⟩ : Fn) ∈
      orderCleanUnit.mod.fns := by
  dsimp only [orderCleanUnit, ordC0CleanMod, ordC0_fns, qbe3Sig]
  repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)

/-! ## 2. Exact `u64_mul128` WP Equivalence (`Kissat` Chunk #10 ↔ `Arisca` Chunk #3) -/

/-- Kissat's `u64_mul128` (`Src.Float64.u64_mul128_body`) has the exact same reified QBE IR
(`TFlat`) as `Arisca.Src.Header.u64_mul128_body`, so their `Func.wp` semantics are provably
equivalent in every `Γ : Env`! -/
theorem kissat_u64_mul128_wp_iff_arisca (Γ : Env) (xs : Tup Val [i64, i64])
    (m : Mem 64) (Q : Post [i64, i64]) (X : XPost) :
    Func.wp Γ LeanQbe.T.Examples.Kissat.Src.Float64.u64_mul128_body xs m Q X ↔
      Func.wp Γ LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128_body xs m Q X := by
  have hwfK : LeanQbe.T.Examples.Kissat.Src.Float64.u64_mul128_body.Wf := by
    have hmem : LeanQbe.T.Examples.Kissat.Src.Float64.u64_mul128 ∈ kissatModule.fns := by
      dsimp only [kissatModule, kissatFns, LeanQbe.T.Examples.Kissat.Src.Float64.fns]
      repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
    exact cecLinked_uninl_moduleOk.wf_mem (List.mem_append_left _ (List.mem_append_left _ hmem))
  have hwfA : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128_body.Wf := by
    have hmem : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128 ∈ ariscaModule.fns := by
      dsimp only [ariscaModule, ariscaFns, LeanQbe.T.Examples.Arisca.Src.Header.fns]
      repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
    exact ariscaModule_wf _ hmem
  have hreify :
      reifyFunc LeanQbe.T.Examples.Kissat.Src.Float64.u64_mul128_body =
        reifyFunc LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128_body := by
    t_kernel_rfl
  rw [Func.wp_iff_wpRo_empty, Func.wp_iff_wpRo_empty,
    ← Func.renorm_wpRo_iff hwfK, ← Func.renorm_wpRo_iff hwfA]
  dsimp only [Func.renorm]
  rw [hreify]

/-! ## 3. All 6 `VerifiedNativeBin` Descriptors & Unified `.data.rel.ro` Dispatch Table -/

/-- Verified Binary 1: Bitblast + Kissat SAT/BV solver (`483` fns, `≤ 2048 B`). -/
@[expose] def bvSolveVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
  unit := bvSolveBufUnit
  fn := "bv_solve_bytes_buf"
  maxWorkCap := 262144
  outLen := 0
  externs_nil := bvSolveBufUnit_externs
  exits_nil := bvSolveBufUnit_exits
  opsDet := bvSolveBufUnit_opsDet
  fn_mem := ⟨bvSolveBufFn.body, bvSolveBufFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Verified Binary 2: Combinational CEC v2 checker (`+39` unique fns, `2072 ≤ 4096 B`). -/
@[expose] def cecVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.cec_check_bytes"
  unit := cecUnit
  fn := "cec_check_bytes"
  maxWorkCap := 16777216
  outLen := 0
  externs_nil := cecUnit_externs
  exits_nil := cecUnit_exits
  opsDet := cecUnit_opsDet
  fn_mem := ⟨cec_check_bytes_body, cecCheckBytesFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Verified Binary 3: AIGER-Pair Front-Door CEC checker (`+21` unique fns, `≤ 4096 B`). -/
@[expose] def cecFdVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.cec_fd_check_bytes"
  unit := cecFdUnit
  fn := "cec_fd_check_bytes"
  maxWorkCap := 16777216
  outLen := 0
  externs_nil := cecFdUnit_externs
  exits_nil := cecFdUnit_exits
  opsDet := cecFdUnit_opsDet
  fn_mem := ⟨cecFdCheckBytesFn.body, cecFdCheckBytesFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Verified Binary 4: ARiSCA ART v1.5 multiplier checker (`+44` unique fns, `784 ≤ 2048 B`). -/
@[expose] def ariscaVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.arisca_check_bytes"
  unit := ariscaUnit
  fn := "arisca_check_bytes"
  maxWorkCap := 16777216
  outLen := 0
  externs_nil := ariscaUnit_externs
  exits_nil := ariscaUnit_exits
  opsDet := ariscaUnit_opsDet
  fn_mem := ⟨arisca_check_bytes_body, ariscaCheckBytesFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Verified Binary 5: Full-RAT Binary LRAT UNSAT checker (`+8` unique fns, `≤ 2048 B`). -/
@[expose] def lratVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.lrat_check_bytes"
  unit := lratUnit
  fn := "lrat_check_bytes"
  maxWorkCap := 16777216
  outLen := 0
  externs_nil := lratUnit_externs
  exits_nil := lratUnit_exits
  opsDet := lratUnit_opsDet
  fn_mem := ⟨lratCheckBytes, lratCheckBytesFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Verified Binary 6: Grind Linarith `ORD1` negative-cycle checker (`+4` unique fns, `≤ 2048 B`).
-/
@[expose] def orderVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.order_check_unsat_bytes"
  unit := orderCleanUnit
  fn := "order_check_unsat_bytes"
  maxWorkCap := 16777216
  outLen := 0
  externs_nil := orderCleanUnit_externs
  exits_nil := orderCleanUnit_exits
  opsDet := orderCleanUnit_opsDet
  fn_mem := ⟨order_check_unsat_bytes_body, orderCheckUnsatBytesFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

/-- Ordered list of ALL 6 statically-linked verified native binaries (`≤ 4096 B` stack budget). -/
@[expose] def multi6VerifiedBins : List VerifiedNativeBin :=
  [ bvSolveVerifiedBin
  , cecVerifiedBin
  , cecFdVerifiedBin
  , ariscaVerifiedBin
  , lratVerifiedBin
  , orderVerifiedBin ]

/-- All 6 `.data.rel.ro` dispatch-table entries (`6 × 40 B = 240 B`, `12` relocs). -/
@[expose] def multi6TableEntries : List NativeBinTableEntry :=
  [ bvSolveVerifiedBin.toTableEntry "lk_sf_nb_trig_bv_solve"
  , cecVerifiedBin.toTableEntry "lk_sf_nb_trig_cec"
  , cecFdVerifiedBin.toTableEntry "lk_sf_nb_trig_cec_fd"
  , ariscaVerifiedBin.toTableEntry "lk_sf_nb_trig_arisca"
  , lratVerifiedBin.toTableEntry "lk_sf_nb_trig_lrat"
  , orderVerifiedBin.toTableEntry "lk_sf_nb_trig_order" ]

/-- `.rodata` trigger strings + `.data.rel.ro` 6-entry dispatch table (`lk_sf_native_bin_table`). -/
@[expose] def multi6TableRoDefs : List RodataDef :=
  mkNativeBinRodataDefs "lk_sf_native_bin_table" multi6TableEntries

/-- Parametric `lkSfNativeBinMod` instantiated with the 6-binary `.data.rel.ro` dispatch table. -/
@[expose] def lkSfNbModWithMulti6 : Module :=
  lkSfNativeBinModWithRodata "lk_sf_native_bin_table" multi6TableEntries

/-- All 6 exported native binary entry symbols. -/
@[expose] def multi6EntrySyms : List Sym :=
  [ "bv_solve_bytes_buf"
  , "cec_check_bytes"
  , "cec_fd_check_bytes"
  , "arisca_check_bytes"
  , "lrat_check_bytes"
  , "order_check_unsat_bytes" ]

theorem multi6Table_meta_ok :
    multi6VerifiedBins.length = 6 ∧
    multi6TableEntries.length = 6 ∧
    multi6TableRoDefs.length = 7 ∧
    (multi6TableRoDefs.getLast?.map RodataDef.byteSize) = some (6 * lkSfNativeBinEntryStride) ∧
    multi6EntrySyms.Nodup := by
  refine ⟨rfl, rfl, rfl, by decide, listNodup_nodup (by decide)⟩

/-! ## 4. Concrete Non-Vacuity Witnesses (`NativeBinAlignedSlabIndep` + `Qbe3WpSingleton`, 6/6!) -/

/-- Generic arch-free non-vacuity bridge: any `NativeProc` with `NativeAbi.buf2Work workCap` whose
postcondition pins `obs.rc = rc.toBitVec` on `(b0, b1)` immediately yields BOTH
`NativeBinAlignedSlabIndep` AND `Qbe3WpSingleton`! -/
theorem alignedSlabIndep_of_buf2Work_proc (bin : VerifiedNativeBin) {P : NativeProc}
    (hunit : P.unit = bin.unit) (hfn : P.fn = bin.fn) {workCap : Nat}
    (habi : P.abi = NativeAbi.buf2Work workCap) {b0 b1 : ByteArray} {rc : UInt64}
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hdom : P.dom #[b0.data.toList, b1.data.toList] = true)
    (hpost : ∀ obs, P.post #[b0.data.toList, b1.data.toList] obs → obs.rc = rc.toBitVec) :
    NativeBinAlignedSlabIndep bin b0 b1 workCap rc ∧
    Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) := by
  have hsing : Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) :=
    SingleFile.NativeBinSpec.qbe3WpSingleton_of_nativeBin_proc_ba
      (b := bin.toSpecBin 4096) hunit hfn habi b0 b1 hdom hfit
  rcases P with ⟨U, fn, abi, dom, post, spec⟩
  dsimp only at hunit hfn habi hdom hpost
  subst hunit; subst hfn; subst habi
  rcases spec with ⟨body, hmem, _, _, hwpAll⟩
  refine ⟨⟨hfit, bin.unit.env, body, bin.unit.modOk, hmem, ?_⟩, hsing⟩
  intro p0 p1 p2 m _ _ _ _ hnw hm
  have hin : ArenaMatchesInputs [(p0, b0.data.toList), (p1, b1.data.toList)]
      #[b0.data.toList, b1.data.toList] := by
    refine ⟨rfl, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ k => simp at hi; omega
  have hscr : ArenaMatchesScratch [(p2, (zeroByteArray workCap).data.toList)] #[workCap] := by
    refine ⟨rfl, fun j hj => ?_⟩
    cases j with
    | zero => exact zeroByteArray_data_toList workCap
    | succ k => simp at hj
  have hnwIn : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList)] := by
    intro x hx; apply hnw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hnwScr : ArenaNoWrap [(p2, (zeroByteArray workCap).data.toList)] := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact hnw _ (by simp)
  have hmA : (arenaMem [(p0, b0.data.toList), (p1, b1.data.toList)] ⋆
      arenaMem [(p2, (zeroByteArray workCap).data.toList)]) m := by
    simp only [arenaMem, sep_emp]; dsimp only [bytes] at hm; exact hm
  have hcall := hwpAll #[b0.data.toList, b1.data.toList] hdom
    [(p0, b0.data.toList), (p1, b1.data.toList)]
    [(p2, (zeroByteArray workCap).data.toList)] hin hscr hnwIn hnwScr m hmA
  have hargs : nativeArgs [(p0, b0.data.toList), (p1, b1.data.toList)]
      [(p2, (zeroByteArray workCap).data.toList)] (NativeAbi.buf2Work workCap).args.toList =
      (p0, BitVec.ofNat 64 b0.size, p1, BitVec.ofNat 64 b1.size,
       p2, BitVec.ofNat 64 workCap, ()) := by
    change (p0, BitVec.ofNat 64 b0.data.toList.length,
            p1, BitVec.ofNat 64 b1.data.toList.length,
            p2, BitVec.ofNat 64 (zeroByteArray workCap).data.toList.length, ()) = _
    rw [Array.length_toList, Array.length_toList, zeroByteArray_data_toList, List.length_replicate]
    rfl
  rw [hargs] at hcall
  exact wp_mono (fun rets _ ⟨outs, _, hp⟩ => hpost ⟨rets.1, outs⟩ hp)
    (fun _ _ _ _ h => h) _ m hcall

/-- Non-vacuity witness 1 (`bvSolveVerifiedBin`): empty inputs `(#[], #[], 0)` → `rc = 0`. -/
theorem bvSolve_nonvacuous_empty :
    NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 0) := by
  have hsi : NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 0 := by
    refine ⟨by unfold qbe3MaxBytes; decide, bvSolveBufUnit.env, bvSolveBufFn.body,
      bvSolveBufUnit.modOk, bvSolveBufFn_mem_unit, ?_⟩
    intro p0 p1 p2 m _ _ _ _ _ _
    simp only [Func.wp, bvSolveBufFn, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
      Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
    refine ⟨fun _ => rfl, fun hnot => ?_⟩
    have hlt : (BitVec.ofNat 64 ByteArray.empty.size).ult 8 = true := by decide
    rw [hlt] at hnot; cases hnot
  refine ⟨hsi, ?_⟩
  refine ⟨((0 : UInt64), ByteArray.empty, ByteArray.empty, ByteArray.empty),
    bvSolveBufUnit_externs, bvSolveVerifiedBin.noStackAlloc,
    by unfold qbe3MaxBytes; decide, bvSolveBufUnit.env, bvSolveBufFn.body,
    bvSolveBufUnit.modOk, bvSolveBufFn_mem_unit, ?_⟩
  simp only [Func.wp, bvSolveBufFn, qbe3Args, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
  refine ⟨fun _ => ?_, fun hnot => ?_⟩
  · refine ⟨((0 : UInt64), ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    unfold qbe3ReadOut
    have h0 : (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 0)).loadBytes
        qbe3P0 0 = some [] := by rw [mem_loadBytes_def]; rfl
    have h1 : (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 0)).loadBytes
        (qbe3P1 ByteArray.empty) 0 = some [] := by rw [mem_loadBytes_def]; rfl
    have h2 : (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 0)).loadBytes
        (qbe3P2 ByteArray.empty ByteArray.empty) 0 = some [] := by rw [mem_loadBytes_def]; rfl
    have hs0 : ByteArray.empty.size = 0 := rfl
    have hs2 : (zeroByteArray 0).size = 0 := zeroByteArray_size 0
    rw [hs0, hs2, h0, h1, h2]; rfl
  · have hlt : (BitVec.ofNat 64 ByteArray.empty.size).ult 8 = true := by decide
    rw [hlt] at hnot; cases hnot

/-- Non-vacuity witness 2 (`cecVerifiedBin`): empty inputs `(#[], #[], 0)` → `rc = 0`. -/
theorem cec_nonvacuous_empty :
    NativeBinAlignedSlabIndep cecVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
    Qbe3WpSingleton cecVerifiedBin.unit.mod cecVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 0) :=
  alignedSlabIndep_of_buf2Work_proc cecVerifiedBin (P := cecProc 0) rfl rfl rfl
    (by unfold qbe3MaxBytes; decide) (by decide) fun obs ⟨hrc, h20, h10⟩ => by
      rcases hrc with h | h | h
      · obtain ⟨p, hp, _⟩ := h20 h (by decide)
        change LeanQbe.T.Examples.Cec.Ref.parseCecProb [] = some p at hp; cases hp
      · obtain ⟨p, hp, _⟩ := h10 h (by decide)
        change LeanQbe.T.Examples.Cec.Ref.parseCecProb [] = some p at hp; cases hp
      · exact h

/-- Non-vacuity witness 3 (`cecFdVerifiedBin`): empty inputs `(#[], #[], 0)` → `rc = 0`. -/
theorem cecFd_nonvacuous_empty :
    NativeBinAlignedSlabIndep cecFdVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
    Qbe3WpSingleton cecFdVerifiedBin.unit.mod cecFdVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 0) :=
  alignedSlabIndep_of_buf2Work_proc cecFdVerifiedBin (P := cecFdProc 0) rfl rfl rfl
    (by unfold qbe3MaxBytes; decide) (by decide) fun obs ⟨hrc, h20, h10⟩ => by
      rcases hrc with h | h | h
      · obtain ⟨_, _, _, hp, _⟩ := h20 h (by decide)
        change parseFdPairPack [] = some _ at hp; cases hp
      · obtain ⟨_, _, _, hp, _⟩ := h10 h (by decide)
        change parseFdPairPack [] = some _ at hp; cases hp
      · exact h

/-- Non-vacuity witness 4 (`ariscaVerifiedBin`): empty inputs `(#[], #[], 0)` → `rc = 0`. -/
theorem arisca_nonvacuous_empty :
    NativeBinAlignedSlabIndep ariscaVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
    Qbe3WpSingleton ariscaVerifiedBin.unit.mod ariscaVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 0) :=
  alignedSlabIndep_of_buf2Work_proc ariscaVerifiedBin (P := ariscaProc 0) rfl rfl rfl
    (by unfold qbe3MaxBytes; decide) (by decide) fun obs ⟨hrc, h20⟩ => by
      rcases hrc with h | h
      · exact h
      · obtain ⟨_, hp, _⟩ := h20 h (by decide)
        cases hp

/-- Non-vacuity witness 5 (`lratVerifiedBin`): empty inputs `(#[], #[], 0)` → `rc = 0`. -/
theorem lrat_nonvacuous_empty :
    NativeBinAlignedSlabIndep lratVerifiedBin ByteArray.empty ByteArray.empty 0 0 ∧
    Qbe3WpSingleton lratVerifiedBin.unit.mod lratVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 0) :=
  alignedSlabIndep_of_buf2Work_proc lratVerifiedBin (P := lratProc 0) rfl rfl rfl
    (by unfold qbe3MaxBytes; decide) (by decide) fun obs ⟨hrc, h1⟩ => by
      rcases hrc with h | h
      · exact h
      · obtain ⟨_, hp, _⟩ := h1 h (by decide)
        change parseDimacs [] = some _ at hp; cases hp

/-- Non-vacuity witness 6 (`orderVerifiedBin`): 1-byte non-multiple-of-8 input `(#[0], #[], 0)`
short-circuits immediately at `(prob_len & 7) != 0` → `rc = 0`! -/
theorem order_nonvacuous_unaligned1 :
    let b0 := ByteArray.mk #[0]
    NativeBinAlignedSlabIndep orderVerifiedBin b0 ByteArray.empty 0 0 ∧
    Qbe3WpSingleton orderVerifiedBin.unit.mod orderVerifiedBin.fn
      b0 ByteArray.empty (zeroByteArray 0) := by
  intro b0
  have hne :
      (Arg.var (liftCmp (fun {n} => CmpOp.ne.evalBits) CmpOp.ne.evalBool i64
        (Arg.var (lift2 (fun {n} x1 x2 => x1 &&& x2) (fun x1 x2 => x1 && x2) i64
          (Arg.var (BitVec.ofNat 64 b0.size)).val (Arg.imm 7).val, ()).fst).val
        (Arg.imm 0).val, ()).fst).val = true := by decide
  have hsi : NativeBinAlignedSlabIndep orderVerifiedBin b0 ByteArray.empty 0 0 := by
    refine ⟨by unfold qbe3MaxBytes; decide, orderCleanUnit.env, order_check_unsat_bytes_body,
      orderCleanUnit.modOk, orderCheckUnsatBytesFn_mem_unit, ?_⟩
    intro p0 p1 p2 m _ _ _ _ _ _
    simp only [Func.wp, order_check_unsat_bytes_body, wp_let, wp_jnz, wp_ret]
    refine ⟨fun _ => rfl, fun hnot => ?_⟩
    rw [hne] at hnot; cases hnot
  refine ⟨hsi, ?_⟩
  refine ⟨((0 : UInt64), b0, ByteArray.empty, ByteArray.empty),
    orderCleanUnit_externs, orderVerifiedBin.noStackAlloc,
    by unfold qbe3MaxBytes; decide, orderCleanUnit.env, order_check_unsat_bytes_body,
    orderCleanUnit.modOk, orderCheckUnsatBytesFn_mem_unit, ?_⟩
  simp only [Func.wp, order_check_unsat_bytes_body, qbe3Args, wp_let, wp_jnz, wp_ret]
  refine ⟨fun _ => ?_, fun hnot => ?_⟩
  · refine ⟨((0 : UInt64), b0, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    unfold qbe3ReadOut
    have h0 : (qbe3InitMem b0 ByteArray.empty (zeroByteArray 0)).loadBytes qbe3P0 1 = some [0] := by
      have hfit' : b0.size + ByteArray.empty.size + (zeroByteArray 0).size ≤ qbe3MaxBytes := by
        rw [zeroByteArray_size]; unfold qbe3MaxBytes; decide
      have hm0 := qbe3InitMem_arenaMem hfit'
      dsimp only [qbe3Bufs, arenaMem] at hm0
      rw [sep_emp] at hm0
      rcases sep_iff.mp hm0 with ⟨m0, m12, hu, hdisj, hm0Eq, _⟩
      have hget : (qbe3InitMem b0 ByteArray.empty (zeroByteArray 0)).get? qbe3P0 = some 0 := by
        rw [← hu, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        have h1 : m0[qbe3P0]? = some 0 := by
          rw [← hm0Eq]
          have hg := get?_At_idx b0.data.toList qbe3P0 0 (by decide) (by decide)
          simpa [b0, ExtHashMap.get?_eq_getElem?] using hg
        have hnone : m12[qbe3P0]? = none := by
          apply ExtHashMap.getElem?_eq_none
          intro hm12
          exact ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj qbe3P0
            (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                exact ⟨ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1]; rfl), hm12⟩)
        rw [hnone, h1]; rfl
      rw [mem_loadBytes_def]
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, BitVec.add_zero,
        List.mapM_cons, List.mapM_nil, id_eq, hget, Option.pure_def]
      rfl
    have h1 : (qbe3InitMem b0 ByteArray.empty (zeroByteArray 0)).loadBytes
        (qbe3P1 b0) 0 = some [] := by rw [mem_loadBytes_def]; rfl
    have h2 : (qbe3InitMem b0 ByteArray.empty (zeroByteArray 0)).loadBytes
        (qbe3P2 b0 ByteArray.empty) 0 = some [] := by rw [mem_loadBytes_def]; rfl
    have hs0 : b0.size = 1 := rfl
    have hs1 : ByteArray.empty.size = 0 := rfl
    have hs2 : (zeroByteArray 0).size = 0 := zeroByteArray_size 0
    rw [hs0, hs1, hs2, h0, h1, h2]; rfl
  · rw [hne] at hnot; cases hnot

/-! ## 5. Target-Polymorphic Non-Empty `.data.rel.ro` Frame Bridge & `LinkedCert` Lifters -/

/-- Frame `Eq ro.mem` into a plain `Spec` so `Target.FnSpecRo` transfers losslessly to
`Target.FnSpec` even when `ro.mem ≠ ∅` (non-empty `.data.rel.ro` dispatch table!). -/
@[expose] def frameRoSpec (ro : RoState) {as bs : List Ty} (S : Spec as bs) : Spec as bs :=
  fun args m Q _ =>
    ∃ (m_mut : Mem 64) (Q_mut : Post bs),
      (Eq ro.mem ⋆ Eq m_mut) m ∧
      S args m_mut Q_mut (fun _ _ _ _ => False) ∧
      (∀ rets m', (Eq ro.mem ⋆ Q_mut rets) m' → Q rets m')

@[expose] def frameRoEnv (ro : RoState) (Γ : Env) : Env :=
  fun f as bs => frameRoSpec ro (Γ f as bs)

@[expose] def unframeEnv (r : Mem 64) (Γ₂ : Env) : Env :=
  fun f as bs xs m Q X =>
    m.inter r = ∅ →
      Γ₂ f as bs xs (m.union r)
        (fun vs m' => (Q vs ⋆ Eq r) m')
        (fun g cs ys m' => (X g cs ys ⋆ Eq r) m')

private theorem sep_eq_union_reassoc {a b : Mem 64} {P Q : Mem 64 → Prop} {m : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m) :
    ∀ {M : Mem 64}, (Eq m ⋆ P ⋆ Q) M → (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) M := by
  intro M hM
  rcases sep_iff.mp h1 with ⟨_, _, rfl, hab, rfl, rfl⟩
  have hM1 : ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) M := by
    have heq : Eq (a.union b) = (Eq a ⋆ Eq b) := by
      funext x; apply propext; constructor
      · rintro rfl; exact sep_iff.mpr ⟨a, b, rfl, hab, rfl, rfl⟩
      · intro h; rcases sep_iff.mp h with ⟨_, _, rfl, _, rfl, rfl⟩; rfl
    rw [← heq]; exact sep_cast hM (sep_assoc _ _ _)
  have hassoc : ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) = (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) := by
    rw [sep_comm (Eq a) (Eq b), sep_assoc (Eq b) (Eq a) (P ⋆ Q),
      ← sep_assoc (Eq a) P Q, sep_comm (Eq a) P, sep_assoc P (Eq a) Q,
      ← sep_assoc (Eq b) P (Eq a ⋆ Q)]
  exact sep_cast hM1 hassoc

private theorem sep_unreassoc_eq {a b : Mem 64} {P Q : Mem 64 → Prop} {M : Mem 64}
    (hM : (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) M) :
    a.inter b = ∅ ∧ (Eq (a.union b) ⋆ P ⋆ Q) M := by
  have hassoc : (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) = ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) := by
    rw [sep_assoc (Eq b) P (Eq a ⋆ Q), ← sep_assoc P (Eq a) Q, sep_comm P (Eq a),
      sep_assoc (Eq a) P Q, ← sep_assoc (Eq b) (Eq a) (P ⋆ Q), sep_comm (Eq b) (Eq a)]
  have hM1 : ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) M := sep_cast hM hassoc
  rcases sep_iff.mp hM1 with ⟨mab, mpq, rfl, hd1, hab, hpq⟩
  rcases sep_iff.mp hab with ⟨_, _, rfl, hdab, rfl, rfl⟩
  refine ⟨hdab, ?_⟩
  have h2 : (Eq (a.union b) ⋆ (P ⋆ Q)) ((a.union b).union mpq) :=
    sep_iff.mpr ⟨a.union b, mpq, rfl, hd1, rfl, hpq⟩
  exact sep_cast h2 (sep_assoc _ _ _).symm

private theorem mem_inter_symm {a b : Mem 64} (hd : a.inter b = ∅) : b.inter a = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd ⊢
  intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  exact hd k (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)

private theorem mem_union_comm_of_disj {a b : Mem 64} (hd : a.inter b = ∅) :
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
  · rw [ExtHashMap.getElem?_eq_none h1, Option.none_or]
    cases a[k]? <;> simp

theorem fnSpec_frameRoSpec_of_fnSpecRo {T : Target} {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {S : Spec as bs} {n : Nat}
    (hf : T.FnSpecRo h ro sym S n 0) :
    T.FnSpec h sym (frameRoSpec ro S) n 0 := by
  intro args m Q X ⟨m_mut, Q_mut, hsplit, hS, hQimp⟩ s ra R hargs hra hsp hm
  have hm' := sep_eq_union_reassoc hsplit hm
  refine eventually_weaken _ _ _ _ ?_ (hf args m_mut Q_mut (fun _ _ _ _ => False) hS s ra R
    hargs hra hsp hm')
  rintro st (⟨hpc, rets, m_mut', hQm, hrets, hrest, hms⟩ | ⟨_, _, _, _, hF, _⟩)
  · obtain ⟨hd, hms'⟩ := sep_unreassoc_eq hms
    refine Or.inl ⟨hpc, rets, ro.mem.union m_mut', ?_, hrets, hrest, hms'⟩
    exact hQimp rets (ro.mem.union m_mut') (sep_iff.mpr ⟨ro.mem, m_mut', rfl, hd, rfl, hQm⟩)
  · exact False.elim hF

theorem fnSpecRo_of_fnSpec_framed {T : Target} {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {S_mut S_full : Spec as bs} {n : Nat}
    (hf : T.FnSpec h sym S_full n 0)
    (himp : ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ → S_mut args m_mut Q X →
      S_full args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False)) :
    T.FnSpecRo h ro sym S_mut n 0 := by
  intro args m_mut Q X hS s ra R hargs hra hsp hm
  obtain ⟨hd, hm'⟩ := sep_unreassoc_eq hm
  rw [mem_union_comm_of_disj hd] at hm'
  refine eventually_weaken _ _ _ _ ?_
    (hf args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
      (fun _ _ _ _ => False) (himp args m_mut Q X (mem_inter_symm hd) hS) s ra R hargs hra hsp hm')
  rintro st (⟨hpc, rets, m_full', hQfull, hrets, hrest, hms⟩ | ⟨_, _, _, _, hF, _⟩)
  · rcases sep_iff.mp hQfull with ⟨m_mut', _, rfl, hd', hQm', rfl⟩
    have hsplit : (Eq ro.mem ⋆ Eq m_mut') (m_mut'.union ro.mem) := by
      rw [mem_union_comm_of_disj hd']
      exact sep_iff.mpr ⟨ro.mem, m_mut', rfl, mem_inter_symm hd', rfl, rfl⟩
    exact Or.inl ⟨hpc, rets, m_mut', hQm', hrets, hrest, sep_eq_union_reassoc hsplit hms⟩
  · exact False.elim hF

theorem env_le_unframe_frameRo (ro : RoState) {Γ : Env}
    (hnoex : ∀ g a b xs m P E E', Γ g a b xs m P E → Γ g a b xs m P E') :
    Env.le Γ (unframeEnv ro.mem (frameRoEnv ro Γ)) := by
  intro f as bs xs m Q X hΓ hdisj
  refine ⟨m, Q, ?_, hnoex f as bs xs m Q X _ hΓ, fun _ _ hm' => sep_cast hm' (sep_comm _ _)⟩
  rw [mem_union_comm_of_disj hdisj]
  exact sep_iff.mpr ⟨ro.mem, m, rfl, mem_inter_symm hdisj, rfl, rfl⟩

private theorem env_semScc_frame_ro (r : Mem 64) (M : Module) (hwf : ∀ f ∈ M.fns, f.Wf)
    {Γext₁ Γext₂ : Env} (hext : Env.le Γext₁ (unframeEnv r Γext₂)) :
    Env.le (Env.semScc M Γext₁) (unframeEnv r (Env.semScc M Γext₂)) := by
  refine Env.lfp_le (Φ := Env.sccOp M Γext₁) (G := unframeEnv r (Env.semScc M Γext₂)) ?_
  rintro f as bs xs m Q X ⟨hsig, fn, hfn, hnm, ha, hr, hwp⟩ hdisj
  have hfix : Env.semScc M Γext₂ = Env.sccOp M Γext₂ (Env.semScc M Γext₂) :=
    Env.lfp_fix (sccOp_mono M Γext₂)
  rw [hfix]
  refine ⟨hsig, fn, hfn, hnm, ha, hr, ?_⟩
  have hwpF := Func.wp_frame (r := r)
    (Γ₁ := Env.sccStep M (unframeEnv r (Env.semScc M Γext₂)) Γext₁)
    (Γ₂ := Env.sccStep M (Env.semScc M Γext₂) Γext₂)
    (fun g as' bs' args m₁ P E hd hc => by
      rcases hc with ⟨h1, hrec⟩ | ⟨h2, he⟩
      · exact Or.inl ⟨h1, hrec hd⟩
      · exact Or.inr ⟨h2, hext g as' bs' args m₁ P E he hd⟩)
    (hwf fn hfn) hdisj hwp
  cases ha; cases hr; exact hwpF

private theorem budgetEnv_semScc_frame_ro (r : Mem 64) (M : BudgetModule)
    (hwf : ∀ bfn ∈ M.fns, bfn.toFn.Wf)
    {Γext₁ Γext₂ : Env} (hext : Env.le Γext₁ (unframeEnv r Γext₂)) :
    BudgetEnv.le (BudgetEnv.semScc M Γext₁)
      (fun sb => unframeEnv r (BudgetEnv.semScc M Γext₂ sb)) := by
  refine BudgetEnv.lfp_le (Φ := BudgetEnv.sccOp M Γext₁)
    (G := fun sb => unframeEnv r (BudgetEnv.semScc M Γext₂ sb)) ?_
  rintro sb f as bs xs m Q X ⟨bfn, hbfn, hnm, ha, hr, hmax, hmin, hwp⟩ hdisj
  rw [BudgetEnv.semScc_fix M Γext₂]
  refine ⟨bfn, hbfn, hnm, ha, hr, hmax, hmin, ?_⟩
  have hwpF := Func.wp_frame (r := r)
    (Γ₁ := BudgetEnv.callSlot M bfn (BudgetEnv.const Γext₁)
      (fun sb' => unframeEnv r (BudgetEnv.semScc M Γext₂ sb')) sb)
    (Γ₂ := BudgetEnv.callSlot M bfn (BudgetEnv.const Γext₂) (BudgetEnv.semScc M Γext₂) sb)
    (fun g as' bs' args m₁ P E hd hc => by
      rcases hc with ⟨h1, hrec⟩ | ⟨h2, he⟩
      · exact Or.inl ⟨h1, hrec hd⟩
      · exact Or.inr ⟨h2, hext g as' bs' args m₁ P E he hd⟩)
    (hwf bfn hbfn) hdisj hwp
  cases ha; cases hr; exact hwpF

private theorem chunk_frame_ro {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (r : Mem 64) (c : Chunk T lt exits nX) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env}
    (hwfC : ∀ f ∈ c.fns, f.Wf) (hle : Env.le Γ₁ (unframeEnv r Γ₂)) :
    Env.le (c.sem extSigs Γ₁) (unframeEnv r (c.sem extSigs Γ₂)) := by
  cases c with
  | acyc m =>
    rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
    · exact Or.inl ⟨h1, env_semScc_frame_ro r _ hwfC hle f as bs xs m0 Q X hrec hdisj⟩
    · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩
  | recBudgetSCC _ bfs _ _ _ _ =>
    have hwfB : ∀ bfn ∈ bfs, bfn.toFn.Wf := fun bfn hb => hwfC bfn.toFn (List.mem_map_of_mem hb)
    rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
    · exact Or.inl ⟨h1, budgetEnv_semScc_frame_ro r _ hwfB hle _ f as bs xs m0 Q X hrec hdisj⟩
    · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩

theorem semChunksTables_frame_ro {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (r : Mem 64) :
    ∀ (chunks : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env},
      (∀ f ∈ sccChunksFnsTables chunks, f.Wf) →
      Env.le Γ₁ (unframeEnv r Γ₂) →
      Env.le (semChunksTables extSigs Γ₁ chunks) (unframeEnv r (semChunksTables extSigs Γ₂ chunks))
  | [], _, _, _, _, hle => hle
  | c :: cs, extSigs, _, _, hwf, hle => by
    have hwfC : ∀ f ∈ c.fns, f.Wf := fun f hf => hwf f (List.mem_append_left _ hf)
    have hwfCs : ∀ f ∈ sccChunksFnsTables cs, f.Wf := fun f hf =>
      hwf f (List.mem_append_right _ hf)
    refine semChunksTables_frame_ro r cs (c.fns.map Fn.sig ++ extSigs) hwfCs ?_
    cases c with
    | legacy lc _ => exact chunk_frame_ro r lc extSigs hwfC hle
    | acyc m =>
      rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
      · exact Or.inl ⟨h1, env_semScc_frame_ro r _ hwfC hle f as bs xs m0 Q X hrec hdisj⟩
      · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩
    | recBudgetSCC _ bfs _ _ _ _ =>
      have hwfB : ∀ bfn ∈ bfs, bfn.toFn.Wf := fun bfn hb => hwfC bfn.toFn (List.mem_map_of_mem hb)
      rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
      · exact Or.inl ⟨h1, budgetEnv_semScc_frame_ro r _ hwfB hle _ f as bs xs m0 Q X hrec hdisj⟩
      · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩

theorem xpost_false_sep_eq (r : Mem 64) :
    (fun (g : Sym) (cs : List Ty) (ys : Tup Val cs) (m' : Mem 64) =>
      ((fun _ _ _ _ => False) g cs ys ⋆ Eq r) m') = (fun _ _ _ _ => False) := by
  funext _ _ _ _; apply propext
  exact ⟨fun h => by rcases sep_iff.mp h with ⟨_, _, _, _, hF, _⟩; exact hF, False.elim⟩

theorem eq_of_map_nodup_multi {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ p ∈ xs, ∀ q ∈ xs, f p = f q → p = q
  | [], _, _, hp, _, _, _ => nomatch hp
  | _ :: _, hnd, p, hp, q, hq, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (by rw [heq]; exact List.mem_map_of_mem hq') hnd.1
    · exact absurd (by rw [← heq]; exact List.mem_map_of_mem hp') hnd.1
    · exact eq_of_map_nodup_multi hnd.2 p hp' q hq' heq

theorem disj_of_append_nodup_multi {α : Type _} {a b : List α} (h : (a ++ b).Nodup) :
    ∀ s ∈ b, s ∉ a := fun s hb ha =>
  (List.nodup_append.mp h).2.2 s ha s hb rfl

/-- Compositional `Env.ofModule` transfer for `legalEnv`: transfers any `T.FnSpec` across modules
`M1` and `M2` whenever every signature of `nm` in `M2.sigs` also lies in `M1.sigs`! -/
theorem fnSpec_legalEnv_ofModule_sub {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {M1 M2 : Module} {Γ : Env} {nm : Sym} {as bs : List Ty} {b : Nat}
    (hf : T.FnSpec h nm (legalEnv lt (Env.ofModule M1 Γ) nm as bs) b 0)
    (hsub : ∀ as' bs', (nm, as', bs') ∈ M2.sigs → (nm, as', bs') ∈ M1.sigs) :
    T.FnSpec h nm (legalEnv lt (Env.ofModule M2 Γ) nm as bs) b 0 := by
  refine Target.FnSpec.of_spec T hf fun xs m Q X hl => ?_
  rcases hl with ⟨as', bs', has, hbs, xs', P, E, hxs, hP, hE, ⟨hsig, hΓ⟩⟩
  exact ⟨as', bs', has, hbs, xs', P, E, hxs, hP, hE, hsub as' bs' hsig, hΓ⟩

/-- Target-polymorphic `nativeBinRcSpec` finisher converting a `T.FnSpec` on
`legalEnv lt (Env.ofModule M U'.bodyEnv)` into `T.FnSpecRo h ro bin.fn (nativeBinRcSpec bin) 4096`.
-/
theorem fnSpecRo_nativeBin_of_legalFnSpec {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {ro : RoState} (bin : VerifiedNativeBin) {M : Module} {body : Func qbe3Sig [i64]} {b : Nat}
    (hlegAs : lt.legalSig qbe3Sig = qbe3Sig) (hlegRs : lt.legalSig [i64] = [i64])
    (hfitRa : 4096 + T.frame.raBytes ≤ 2 ^ 64)
    (hmemU : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns)
    (hmemM : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ M.fns)
    {Γ : Env} (hmodOk : ModuleOk Γ bin.unit.mod)
    (hcoreWp : ∀ xs m Q X, nativeBinRcSpecCore bin xs m Q X → Func.wp Γ body xs m Q X)
    (hbLe : b ≤ 4096)
    (hfn : T.FnSpec h bin.fn
      (legalEnv lt (Env.ofModule M (QbeUnit.mk bin.unit.mod Γ hmodOk).bodyEnv)
        bin.fn (lt.legalSig qbe3Sig) (lt.legalSig [i64])) b 0) :
    T.FnSpecRo h ro bin.fn (nativeBinRcSpec bin) 4096 0 := by
  let U' : QbeUnit := ⟨bin.unit.mod, Γ, hmodOk⟩
  have hsig : (bin.fn, qbe3Sig, [i64]) ∈ M.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmemM)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq hlegAs hlegRs hsig hfn
  have hcoreSpec : T.FnSpec h bin.fn (nativeBinRcSpecCore bin) b 0 := by
    refine Target.FnSpec.of_spec T hsrc fun xs m Q X hcore => ?_
    have hwp : Func.wp U'.env body xs m Q (fun _ _ _ _ => False) :=
      hcoreWp xs m Q (fun _ _ _ _ => False) hcore
    have hns : U'.nativeSpec bin.fn
        [.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] xs m Q X :=
      ⟨body, hmemU, hwp⟩
    obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hns
      (fun g cs ys m' => X g (lt.legalSig cs) (encodeTup lt cs ys) m')
    exact hΓ
  have hroCore : T.FnSpecRo h ro bin.fn (nativeBinRcSpecCore bin) 4096 0 :=
    (Target.FnSpecRo.of_fnSpec T hcoreSpec).mono_bound hbLe hfitRa
  exact fnSpecRo_nativeBinRcSpec_of_core hroCore

/-- Target-polymorphic standalone `LinkedCert` lifter covering any closed binary (`externs = []`,
`maxBound ≤ 4096`) via `NativeBinAlignedSlabIndep`. -/
theorem standalone_bin_fnSpecRo_of_infix {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {h : T.mach.Host} {ro : RoState}
    {k₀ maxB : Nat}
    (bin : VerifiedNativeBin) {body : Func qbe3Sig [i64]}
    (hlegAs : lt.legalSig qbe3Sig = qbe3Sig) (hlegRs : lt.legalSig [i64] = [i64])
    (hfitRa : 4096 + T.frame.raBytes ≤ 2 ^ 64)
    (hmem : (⟨bin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bin.unit.mod.fns)
    (cert : LinkedCert T L lt hcl bin.unit.mod [] [] 0 maxB)
    (hmaxLe : maxB ≤ 4096)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) :
    T.FnSpecRo h ro bin.fn (nativeBinRcSpec bin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ := nativeBinRcSpecCore_of_alignedSlabIndep bin hpoly hmem
  let U' : QbeUnit := ⟨bin.unit.mod, Γ, hmodOk⟩
  have hfn := (cert.fnSpec h U'.bodyEnv k₀ hc hu
    (moduleOk_parts hmodOk).1 (fun f hf => U'.fn_wf hf) (fun f hf => U'.bodyEnv_wp hf)
    (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) hmem).2
  exact fnSpecRo_nativeBin_of_legalFnSpec bin hlegAs hlegRs hfitRa hmem hmem hmodOk hcoreWp
    (Nat.le_trans (cert.bound_le_max bin.fn) hmaxLe) hfn

/-! ## 6. Concrete Multi-Binary Test Payloads & 4-Arg `.data.rel.ro` `LKSF` Streams -/

/-- Concrete `FDP1` combinational-equivalence payload for `cec_fd_check_bytes` (`rc = 20`). -/
@[expose] def cecFdCombPackBytes : List UInt8 :=
  encodeFdPairPack combGoldBs combImplBs []

/-- Concrete `FDP1` sequential-equivalence payload for `cec_fd_check_bytes` (`rc = 20`). -/
@[expose] def cecFdSeqPackBytes : List UInt8 :=
  encodeFdPairPack seqGoldBs seqImplBs seqRmapBs

/-- Concrete `FDP1` combinational non-equivalence payload for `cec_fd_check_bytes` (`rc = 10`). -/
@[expose] def cecFdNePackBytes : List UInt8 :=
  encodeFdPairPack combGoldBs neImplBs []

@[expose] def nbU64LE (v : UInt64) : List UInt8 :=
  [ v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8
  , (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8 ]

/-- Concrete `ORD1` 2-variable negative-cycle UNSAT payload (`x0 ≤ x1 - 1, x1 ≤ x0 - 1`, `48` B)
for `order_check_unsat_bytes` (`rc = 1`). -/
@[expose] def orderNegCycleBytes : List UInt8 :=
  nbU64LE ((0x3144524F : UInt64) ||| ((2 : UInt64) <<< 32)) ++
  nbU64LE (2 : UInt64) ++
  nbU64LE ((0 : UInt64) ||| ((1 : UInt64) <<< 32)) ++ nbU64LE (0xFFFFFFFFFFFFFFFF : UInt64) ++
  nbU64LE ((1 : UInt64) ||| ((0 : UInt64) <<< 32)) ++ nbU64LE (0xFFFFFFFFFFFFFFFF : UInt64)

/-- Concrete `ORD1` 2-variable satisfiable (non-negative cycle, `k = +1`) payload (`48` B)
for `order_check_unsat_bytes` (`rc = 0`). -/
@[expose] def orderSatBytes : List UInt8 :=
  nbU64LE ((0x3144524F : UInt64) ||| ((2 : UInt64) <<< 32)) ++
  nbU64LE (2 : UInt64) ++
  nbU64LE ((0 : UInt64) ||| ((1 : UInt64) <<< 32)) ++ nbU64LE (1 : UInt64) ++
  nbU64LE ((1 : UInt64) ||| ((0 : UInt64) <<< 32)) ++ nbU64LE (1 : UInt64)

/-- Shared 29-entry name table for 4-arg `.data.rel.ro` `lk_sf_native_bin_cb` `LKSF` streams
with dotted trigger name `LeanQbe.Native.evalNativeBinRc.<fnSym>`. -/
@[expose] def nb4Names (fnSym thmNm : String) : List SfNameEnc :=
  [ .anon                       -- 0
  , .str 0 "False"              -- 1
  , .str 0 "Nat"                -- 2
  , .str 2 "zero"               -- 3
  , .str 2 "succ"               -- 4
  , .str 0 "ByteArray"          -- 5
  , .str 5 "mk"                 -- 6
  , .str 0 "UInt64"             -- 7
  , .str 7 "ofNat"              -- 8
  , .str 0 "sizedToBa"          -- 9
  , .str 0 "zeroBa"             -- 10
  , .str 0 "Eq"                 -- 11
  , .str 11 "refl"              -- 12
  , .str 0 "Qbe3WpSing"         -- 13
  , .str 13 "mk_ok"             -- 14
  , .str 0 "LeanQbe"            -- 15
  , .str 15 "Native"            -- 16
  , .str 16 "evalNativeBinRc"   -- 17
  , .str 17 fnSym               -- 18: LeanQbe.Native.evalNativeBinRc.<fnSym>
  , .str 0 thmNm                -- 19
  , .str 0 "a"                  -- 20
  , .str 0 "b"                  -- 21
  , .str 0 "b0"                 -- 22
  , .str 0 "b1"                 -- 23
  , .str 0 "w"                  -- 24
  , .str 0 "h"                  -- 25
  , .str 0 "u"                  -- 26
  , .str 0 "α"                  -- 27
  , .str 0 "n"                  -- 28
  ]

/-- Shared 3-entry universe-level table (`0`, `1`, `u`). -/
@[expose] def nb4Levels : List SfLevelEnc :=
  [.zero, .succ 0, .param 26]

/-- Shared expression table for a 4-arg `.data.rel.ro` `lk_sf_native_bin_cb` witness stream. -/
@[expose] def nb4Exprs (b0Nat b1Nat workCap stubRet claimRet : Nat) : List SfExprEnc :=
  [ .sort 0, .sort 1, .const 2 [], .forallE 20 2 2
  , .const 5 [], .forallE 28 2 4, .const 6 [], .const 7 []
  , .forallE 28 2 7, .const 8 [], .bvar 0, .bvar 1
  , .bvar 2, .bvar 3, .app 6 10, .lam 28 2 14
  , .const 9 [], .const 10 [], .sort 2, .forallE 21 11 0
  , .forallE 20 10 19, .forallE 27 18 20, .const 11 [2], .app 22 11
  , .app 23 10, .app 24 10, .forallE 20 10 25, .forallE 27 18 26
  , .forallE 24 4 0, .forallE 23 4 28, .forallE 22 4 29, .const 13 []
  , .litNatBig b0Nat, .app 16 32, .litNatBig b1Nat, .app 16 34
  , .litNat workCap, .app 17 36, .app 31 33, .app 38 35
  , .app 39 37, .app 16 12, .app 16 11, .app 17 10
  , .app 31 41, .app 44 42, .app 45 43, .forallE 25 46 7
  , .forallE 24 2 47, .forallE 23 2 48, .forallE 22 2 49, .litNat stubRet
  , .app 9 51, .lam 25 46 52, .lam 24 2 53, .lam 23 2 54
  , .lam 22 2 55, .const 18 [], .const 14 [], .app 57 32
  , .app 59 34, .app 60 36, .app 61 58, .litNat claimRet
  , .app 9 63, .const 11 [1], .app 65 7, .app 66 62
  , .app 67 64, .const 12 [1], .app 69 7, .app 70 64
  ]

/-- Shared 9 prelude declarations for 4-arg `.data.rel.ro` `lk_sf_native_bin_cb` streams. -/
@[expose] def nb4PreludeDecls : List SfDeclEnc :=
  [ .inductDecl [] 0 0 [(1, 0, [])]
  , .inductDecl [] 0 0 [(2, 1, [(3, 2), (4, 3)])]
  , .inductDecl [] 0 0 [(5, 1, [(6, 5)])]
  , .inductDecl [] 0 0 [(7, 1, [(8, 8)])]
  , .defnDecl 9 [] 5 15 2 1 1
  , .defnDecl 10 [] 5 15 2 1 1
  , .inductDecl [26] 2 0 [(11, 21, [(12, 27)])]
  , .inductDecl [] 0 0 [(13, 30, [(14, 40)])]
  , .defnDecl 18 [] 50 56 2 2 1
  ]

/-- Build a self-contained `LKSF` stream matching `lk_sf_native_bin_cb`'s exact 4-arg
`.data.rel.ro` trigger ABI (`LeanQbe.Native.evalNativeBinRc.<fnSym>`). -/
@[expose] def mkNb4LksfStream (fnSym thmNm : String) (b0Bs b1Bs : List UInt8)
    (workCap stubRet claimRet : Nat) : List UInt8 :=
  kwEncLksfStream (nb4Names fnSym thmNm) nb4Levels
    ((nb4Exprs (encodeBytes b0Bs) (encodeBytes b1Bs) workCap stubRet claimRet).map KwExprEnc.base)
    (nb4PreludeDecls ++ [.thmDecl 19 [] 68 71])

/-- Build the companion adversarial `sorryAx` 4-arg `.data.rel.ro` `LKSF` stream where `hwp` is
proved by non-`std3` `axiom sorryAx : Qbe3WpSing ...` (blocked by `lk_sf_check_expr_std3`). -/
@[expose] def mkNb4SorryStream (fnSym thmNm : String) (b0Bs b1Bs : List UInt8)
    (workCap claimRet : Nat) : List UInt8 :=
  let extraExprs : List SfExprEnc :=
    [.const 29 [], .app 61 72, .app 66 73, .app 74 64]
  kwEncLksfStream (nb4Names fnSym thmNm ++ [.str 0 "sorryAx"]) nb4Levels
    ((nb4Exprs (encodeBytes b0Bs) (encodeBytes b1Bs) workCap 0 claimRet ++ extraExprs).map
      KwExprEnc.base)
    (nb4PreludeDecls ++ [.axDecl 29 [] 40 0, .thmDecl 19 [] 75 71])

/-- Build a trusted `LKMV` pin blob pinning all `11` prelude constants of `mkNb4LksfStream` and
exposing `sizedToBa`, `zeroBa`, `UInt64.ofNat`, and `Qbe3WpSing` in the 4 head slots of
`LkSfModeVSpec`. -/
@[expose] def mkNb4TrustedPinsBlob (fnSym : String) (b0Bs b1Bs : List UInt8)
    (workCap : Nat) : List UInt8 :=
  let pins : List SfPinEnc :=
    [ .induct 2 [] 1 0 0 [2] [3, 4] 0 1
    , .ctor 3 [] 2 2 0 0 0 0
    , .ctor 4 [] 3 2 1 0 1 0
    , .induct 5 [] 1 0 0 [5] [6] 0 0
    , .ctor 6 [] 5 5 0 0 1 0
    , .induct 7 [] 1 0 0 [7] [8] 0 0
    , .ctor 8 [] 8 7 0 0 1 0
    , .defn 9 [] 5 15 2 1 1
    , .defn 10 [] 5 15 2 1 1
    , .induct 13 [] 30 0 3 [13] [14] 0 0
    , .defn 18 [] 50 56 2 2 1
    ]
  kwEncLkmvBlob (nb4Names fnSym "pins") nb4Levels
    ((nb4Exprs (encodeBytes b0Bs) (encodeBytes b1Bs) workCap 0 0).map KwExprEnc.base)
    { rslWpName := 18, evalWpName := 18
    , resOkHead := 16, prodMkHead := 17, csWithinHead := 9, csHead := 31
    , pins := pins }

end

/-! ## 7. `#assert_std3` Audit -/

private theorem lkSfNativeBinMulti_std3_bundle : True := by
  let _ := @bvSolveBufFn_mem_unit
  let _ := @cecUnit_opsDet
  let _ := @cecCheckBytesFn_mem_unit
  let _ := @cecFdUnit_opsDet
  let _ := @cecFdCheckBytesFn_mem_unit
  let _ := @ariscaUnit_externs
  let _ := @ariscaUnit_exits
  let _ := @ariscaUnit_opsDet
  let _ := @ariscaCheckBytesFn_mem_unit
  let _ := @ariscaDedupFns
  let _ := @ariscaDedupMod
  let _ := @arisca_filter_u64_mul128
  let _ := @kbCorePlanMod_fns_sigs
  let _ := @kbCorePlanMod_checkAcyclic
  let _ := @ariscaDedupMod_checkAcyclic
  let _ := @lratUnit_externs
  let _ := @lratUnit_exits
  let _ := @lratUnit_opsDet
  let _ := @lratCheckBytesFn_mem_unit
  let _ := @ordC0CleanMod_acyclic
  let _ := @ordC0CleanMod_ok
  let _ := @orderCleanUnit_externs
  let _ := @orderCleanUnit_exits
  let _ := @orderCleanUnit_opsDet
  let _ := @orderCheckUnsatBytesFn_mem_unit
  let _ := @kissat_u64_mul128_wp_iff_arisca
  let _ := @bvSolveVerifiedBin
  let _ := @cecVerifiedBin
  let _ := @cecFdVerifiedBin
  let _ := @ariscaVerifiedBin
  let _ := @lratVerifiedBin
  let _ := @orderVerifiedBin
  let _ := @multi6VerifiedBins
  let _ := @multi6TableEntries
  let _ := @multi6TableRoDefs
  let _ := @lkSfNbModWithMulti6
  let _ := @multi6Table_meta_ok
  let _ := @alignedSlabIndep_of_buf2Work_proc
  let _ := @bvSolve_nonvacuous_empty
  let _ := @cec_nonvacuous_empty
  let _ := @cecFd_nonvacuous_empty
  let _ := @arisca_nonvacuous_empty
  let _ := @lrat_nonvacuous_empty
  let _ := @order_nonvacuous_unaligned1
  let _ := @fnSpec_frameRoSpec_of_fnSpecRo
  let _ := @fnSpecRo_of_fnSpec_framed
  let _ := @env_le_unframe_frameRo
  let _ := @semChunksTables_frame_ro
  let _ := @xpost_false_sep_eq
  let _ := @eq_of_map_nodup_multi
  let _ := @disj_of_append_nodup_multi.{0}
  let _ := @fnSpec_legalEnv_ofModule_sub
  let _ := @fnSpecRo_nativeBin_of_legalFnSpec
  let _ := @standalone_bin_fnSpecRo_of_infix
  let _ := @cecFdCombPackBytes
  let _ := @cecFdSeqPackBytes
  let _ := @cecFdNePackBytes
  let _ := @orderNegCycleBytes
  let _ := @orderSatBytes
  let _ := @mkNb4LksfStream
  let _ := @mkNb4SorryStream
  let _ := @mkNb4TrustedPinsBlob
  trivial

#assert_std3 lkSfNativeBinMulti_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
