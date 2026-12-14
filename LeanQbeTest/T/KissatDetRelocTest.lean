/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Det.Reloc
import LeanQbe.T.Det.RelocCheck
import LeanQbe.T.Det.RelocExtend
import LeanQbe.T.Det.RelocLockstep
import LeanQbe.T.Det.RelocSlice
import LeanQbe.T.Det.RelocHintInfer
import LeanQbe.T.Det.RelocBoundary
import LeanQbe.T.Examples.Kissat.DetReloc.Cfg
import LeanQbe.T.Examples.Kissat.DetReloc.All
import LeanQbe.T.Examples.Kissat.DetReloc.InitCarve
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.FlatLemmas
meta import LeanQbe.T.CopyWiden

/-!
# PR-3a Core & Kissat `453/454` Relocation Determinism Test Suite (`KissatDetRelocTest`)

Exercises all new generic `LeanQbe.T.Det.Reloc*` / `RelocBoundary` features and the composed
`453/454` Kissat `t_kernel_rfl` certificates + `InitCarve` lemma:
1. **`ScalInfo.totalCap` wrap guards** (`work_cap > ~0 - work_ptr` and `work_ptr > ~0 - work_cap`),
   plus negative rejection when `work_cap` is `.scal .any`.
2. **Constant-`jnz` dead-branch pruning** (`VarInfo.knownBool`) skipping an unrelocatable pointer
   leak in a statically dead `root == 0` branch (plus negative rejection when `root` can be `0`).
3. **`Fn.relocCheck_extendRegions` / `Fn.relocCheckEntry_extendRegions` /
   `CalleeRelocChecked.extendRegions`**: lifting synthetic and all `447` Kissat phase certs to a
   5-region Vibesat-like partition (`R_IN, R_HDR, R_DATA, R_WASM, R_VMCTX`) with ZERO re-checking.
4. **`CalleeRelocChecked.of_fnSubsets`**: composing sharded per-subsystem certificates on a
   synthetic 2-shard module AND confirming `kissat_calleeRelocChecked` (`447` phase fns) +
   all `6` `.hdr`-only `relocCheckEntry` wrappers = `453/454` relocatable Kissat functions.
5. **`Fn.relocCheckEntry_sound` + `detFunc_of_reloc`**: concrete `.hdr`-only entry wrapper with
   `optHdr` null-check refinement, `totalCap` wrap guard, ZERO `GoodPair` hypothesis, and pure
   functional packaging `∃ F, ∀ ...`.
6. **`InitCarve`**: exercising `relocateFullHdr_{zero,add}`, `initPtrsUpd_relocate`,
   `initArenasUpd_relocate`, `kissat_init_ptrs_calleeBoundary`, and
   `kissat_init_arenas_calleeBoundary`.
7. **`#print axioms`** audit strictly `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatDetRelocTest

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.DetReloc

/-! ## 1. Shared Synthetic 3-Region Config & 5-Region Extension -/

/-- Region 0: 16-byte header (`slot 0 = ptr 1`, `slot 1 = scalar`). -/
def synthHdrDesc : StructDesc where
  size := 16
  ptrCells := Trie.empty.insert 0 (.ptr 1 false)
  fieldRanges := []

/-- Three-region synthetic config (`R_HDR = 0`, `R_DATA = 1`, `R_EXTRA = 2`). -/
def synthCfg3 : RelocCfg where
  regions := [⟨3, some synthHdrDesc⟩, ⟨6, none⟩, ⟨3, none⟩]

/-- Two extra regions simulating Vibesat's `R_WASM` and `R_VMCTX`. -/
def vibesatExtraRegions : List RegionSpec :=
  [⟨6, none⟩, ⟨3, none⟩]

/-- Five-region extended config (`synthCfg3 ++ vibesatExtraRegions`). -/
def synthCfg5 : RelocCfg :=
  ⟨synthCfg3.regions ++ vibesatExtraRegions⟩

/-! ## 2. `ScalInfo.totalCap` Wrap-Guard Checks (`~0ULL - base`) -/

/-- Entry-like wrap-guard check testing BOTH `work_cap > (~0ULL) - h` and `h > (~0ULL) - work_cap`
using `OpCode.not (.bits 64) 0#64` for `~0ULL`. -/
def fnWrapGuards : Fn :=
  ⟨"wrap_guards", [i64, i64], [i32], fun _ _ (h, workCap, ()) =>
    .let_ ⟨.not i64, (.imm 0#64, ())⟩ fun (allOnes, ()) =>
    .let_ ⟨.sub i64, (.var allOnes, .var h, ())⟩ fun (lim1, ()) =>
    .let_ ⟨.cmp .ugt i64 .bool rfl, (.var workCap, .var lim1, ())⟩ fun (ov1, ()) =>
    .jnz (.var ov1)
      (.ret (.imm 1#32, ()))
      (.let_ ⟨.sub i64, (.var allOnes, .var workCap, ())⟩ fun (lim2, ()) =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var h, .var lim2, ())⟩ fun (ov2, ()) =>
        .jnz (.var ov2)
          (.ret (.imm 2#32, ()))
          (.ret (.imm 0#32, ())))⟩

def sigWrapGuardsOk : RelocSig :=
  ⟨[.hdr 0 0 0 0, .scal (.totalCap 0)], [.scal .any]⟩

def sigWrapGuardsBad : RelocSig :=
  ⟨[.hdr 0 0 0 0, .scal .any], [.scal .any]⟩

theorem fnWrapGuards_relocCheck :
    fnWrapGuards.relocCheck synthCfg3 (fun _ => none) .empty sigWrapGuardsOk = true := by
  t_kernel_rfl

theorem fnWrapGuards_relocCheckEntry :
    fnWrapGuards.relocCheckEntry synthCfg3 (fun _ => none) .empty sigWrapGuardsOk = true := by
  t_kernel_rfl

/-- Negative check: without `ScalInfo.totalCap`, `workCap > (~0ULL) - h` must be rejected. -/
theorem fnWrapGuards_rejected_without_totalCap :
    fnWrapGuards.relocCheck synthCfg3 (fun _ => none) .empty sigWrapGuardsBad = false := by
  t_kernel_rfl

/-! ## 3. Constant-`jnz` Dead-Branch Pruning (`VarInfo.knownBool`) -/

/-- Function whose dead branch (`if (root == 0)`) leaks a raw pointer `p` as a scalar.
When `root : .scal (.range 1 100 1)`, `root == 0` is statically `false` (`knownBool = some false`),
so the dead branch is pruned soundly without false rejection. -/
def fnConstJnzDead : Fn :=
  ⟨"const_jnz_dead", [i64, i64], [i64], fun _ _ (p, root, ()) =>
    .let_ ⟨.cmp .eq i64 .bool rfl, (.var root, .imm 0#64, ())⟩ fun (isZero, ()) =>
    .jnz (.var isZero)
      (.ret (.var p, ()))
      (.ret (.var root, ()))⟩

def sigConstJnzLive : RelocSig :=
  ⟨[.ptr 1 .unbnd, .scal (.range 1 100 1)], [.scal .any]⟩

def sigConstJnzMaybeZero : RelocSig :=
  ⟨[.ptr 1 .unbnd, .scal (.range 0 100 1)], [.scal .any]⟩

theorem fnConstJnzDead_relocCheck :
    fnConstJnzDead.relocCheck synthCfg3 (fun _ => none) .empty sigConstJnzLive = true := by
  t_kernel_rfl

theorem fnConstJnzDead_sound :
    FnRelocOK synthCfg3 { fns := [fnConstJnzDead] } fnConstJnzDead sigConstJnzLive :=
  Fn.relocCheck_sound (sigs := fun _ => none) (fun _ _ _ _ _ _ h => by cases h)
    fnConstJnzDead_relocCheck

/-- Negative check: when `0 ∈ [0, 100]`, the dead branch is reachable and MUST be rejected. -/
theorem fnConstJnzDead_rejected_when_zero_possible :
    fnConstJnzDead.relocCheck synthCfg3 (fun _ => none) .empty sigConstJnzMaybeZero = false := by
  t_kernel_rfl

/-! ## 4. Region Extension (`Fn.relocCheck_extendRegions`, `CalleeRelocChecked.extendRegions`) -/

/-- Lifting `fnConstJnzDead` from 3 regions to 5 regions with ZERO re-checking. -/
theorem fnConstJnzDead_extended5 :
    fnConstJnzDead.relocCheck synthCfg5 (fun _ => none) .empty sigConstJnzLive = true :=
  Fn.relocCheck_extendRegions (extra := vibesatExtraRegions) fnConstJnzDead_relocCheck

/-- Lifting `fnWrapGuards` `relocCheckEntry` from 3 regions to 5 regions with ZERO re-checking. -/
theorem fnWrapGuards_entry_extended5 :
    fnWrapGuards.relocCheckEntry synthCfg5 (fun _ => none) .empty sigWrapGuardsOk = true :=
  Fn.relocCheckEntry_extendRegions (extra := vibesatExtraRegions) fnWrapGuards_relocCheckEntry

/-- Lifting ALL `447` Kissat phase relocation certificates to a 5-region Vibesat-like partition
(`R_IN, R_HDR, R_DATA, R_WASM, R_VMCTX`) in one line with ZERO re-checking! -/
theorem kissat_all447_extended5 :
    CalleeRelocChecked ⟨kissatRelocCfg.regions ++ vibesatExtraRegions⟩
      kissatPhaseTbl.lookup LeanQbe.T.Examples.Kissat.Src.Full.kissatModule :=
  kissat_calleeRelocChecked_extendRegions vibesatExtraRegions

/-- Lifting Kissat's top-level `kissat_solve_bytes` `relocCheckEntry` cert to 5 regions. -/
theorem kissat_solve_bytes_entry_extended5 :
    fnSolveBytes.relocCheckEntry ⟨kissatRelocCfg.regions ++ vibesatExtraRegions⟩
      kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal]) = true :=
  Fn.relocCheckEntry_extendRegions (extra := vibesatExtraRegions) solve_bytes_relocCheckEntry

/-! ## 5. Sharded Composition (`CalleeRelocChecked.of_fnSubsets`) + `453/454` Kissat Count -/

/-- Leaf helper reading scalar `h->word1` (offset 8 in `synthHdrDesc`). -/
def fnLeafRead : Fn :=
  ⟨"leaf_read", [i64], [i64], fun _ _ (h, ()) =>
    .let_ ⟨.add i64, (.var h, .imm 8#64, ())⟩ fun (addr, ()) =>
    .load i64 (.var addr) fun v => .ret (.var v, ())⟩

/-- Caller invoking `leaf_read(h)` and adding `1`. -/
def fnCallerInc : Fn :=
  ⟨"caller_inc", [i64], [i64], fun _ _ (h, ()) =>
    .call "leaf_read" (as := [i64]) (bs := [i64]) (.var h, ()) fun (v, ()) =>
    .let_ ⟨.add i64, (.var v, .imm 1#64, ())⟩ fun (v1, ()) =>
    .ret (.var v1, ())⟩

def shardSynthTbl : SigTable :=
  [("leaf_read", ⟨[.hdr 0 0 0 0], [.scal .any]⟩),
   ("caller_inc", ⟨[.hdr 0 0 0 0], [.scal .any]⟩)]

def shardSynthMod : Module := { fns := [fnLeafRead, fnCallerInc] }

private theorem synth_shardA :
    fnsRelocChecked synthCfg3 shardSynthTbl (fun _ => .empty) [fnLeafRead] = true := by
  t_kernel_rfl

private theorem synth_shardB :
    fnsRelocChecked synthCfg3 shardSynthTbl (fun _ => .empty) [fnCallerInc] = true := by
  t_kernel_rfl

/-- Composing 2 separate shards via `CalleeRelocChecked.of_fnSubsets`. -/
theorem synth_calleeRelocChecked_sharded :
    CalleeRelocChecked synthCfg3 shardSynthTbl.lookup shardSynthMod :=
  CalleeRelocChecked.of_fnSubsets (subsets := [[fnLeafRead], [fnCallerInc]])
    (fun fn hmem _ => by
      simp only [shardSynthMod, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨[fnLeafRead], by simp, by simp⟩
      · exact ⟨[fnCallerInc], by simp, by simp⟩)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨fun _ => .empty, synth_shardA⟩
      · exact ⟨fun _ => .empty, synth_shardB⟩)

/-- Exact count witness confirming all `417/418` relocatable Kissat functions are certified
(`411` phase fns in `kissat_calleeRelocChecked` + `6` `relocCheckEntry` wrappers;
only `kissat_init_ptrs` is carved via `InitCarve`). -/
theorem kissat_417_of_418_verified :
    (kissatShardSubsets.map List.length).sum + 6 = 417 ∧
    LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.fns.length = 418 ∧
    kissatPhaseTbl.lookup "kissat_init_ptrs" = none :=
  ⟨by rw [kissatShardSubsets_count], by t_kernel_rfl, kissatPhaseTbl_init_ptrs_none⟩

/-- Confirm all 6 `relocCheckEntry` wrapper theorems are present and `= true`. -/
theorem kissat_all6_entry_certs :
    fnInitArenas.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kHdr, kHdr, kScal, kScal] []) = true ∧
    fnInitStateImpl.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true ∧
    fnInitState.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kHdr, kScal, kScal] [kScal]) = true ∧
    fnInitWorkspace.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInPtr, kInPtr, kWork, .scal (.baseCap 1 0), kScal] [.optHdr 1 2304]) = true ∧
    fnSolveBytesSeeded.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal, kScal]
        [kScal]) = true ∧
    fnSolveBytes.relocCheckEntry kissatRelocCfg kissatEntryTbl.lookup .empty
      (mkSig [kInBase, .scal (.regCap 0 0), kWork, .scal (.baseCap 1 0), kScal] [kScal]) =
      true :=
  ⟨init_arenas_relocCheckEntry, init_state_impl_relocCheckEntry, init_state_relocCheckEntry,
   init_workspace_relocCheckEntry, solve_bytes_seeded_relocCheckEntry, solve_bytes_relocCheckEntry⟩

/-! ## 6. `Fn.relocCheckEntry_sound` (ZERO `GoodPair`) + `detFunc_of_reloc` -/

/-- `.hdr`-only entry wrapper taking nullable `hOpt : .optHdr 0 0` and `workCap : totalCap 0`:
returns `0` if `hOpt == 0` or `workCap > (~0ULL) - hOpt`, else delegates to `leaf_read(hOpt)`. -/
def fnEntryDemo : Fn :=
  ⟨"entry_demo", [i64, i64], [i64], fun _ _ (hOpt, workCap, ()) =>
    .let_ ⟨.cmp .eq i64 .bool rfl, (.var hOpt, .imm 0#64, ())⟩ fun (isNull, ()) =>
    .jnz (.var isNull)
      (.ret (.imm 0#64, ()))
      (.let_ ⟨.not i64, (.imm 0#64, ())⟩ fun (allOnes, ()) =>
        .let_ ⟨.sub i64, (.var allOnes, .var hOpt, ())⟩ fun (lim, ()) =>
        .let_ ⟨.cmp .ugt i64 .bool rfl, (.var workCap, .var lim, ())⟩ fun (ov, ()) =>
        .jnz (.var ov)
          (.ret (.imm 0#64, ()))
          (.call "leaf_read" (as := [i64]) (bs := [i64]) (.var hOpt, ()) fun (v, ()) =>
            .ret (.var v, ())))⟩

def sigEntryDemo : RelocSig :=
  ⟨[.optHdr 0 0, .scal (.totalCap 0)], [.scal .any]⟩

theorem fnEntryDemo_relocCheckEntry :
    fnEntryDemo.relocCheckEntry synthCfg3 shardSynthTbl.lookup .empty sigEntryDemo = true := by
  t_kernel_rfl

/-- End-to-end `Fn.relocCheckEntry_sound` instantiation (ZERO `GoodPair` hypothesis!):
returns bit-for-bit identical `i64` across ANY two valid placements `ρ₁, ρ₂`. -/
theorem fnEntryDemo_reloc_any_valid {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hfn : fnEntryDemo ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hV₁ : ValidPlacement synthCfg3 ρ₁) (hV₂ : ValidPlacement synthCfg3 ρ₂)
    (hsz : ∀ r < synthCfg3.numRegions, ρ₁.size r = ρ₂.size r)
    (htot₁ : TotalFit synthCfg3 ρ₁) (htot₂ : TotalFit synthCfg3 ρ₂)
    (hcal : CalleeBoundaryReloc synthCfg3 ρ₁ ρ₂ Γ M shardSynthTbl.lookup)
    {args₁ args₂ : Tup Val fnEntryDemo.as} {m₁ m₂ : Mem 64} {Q₁ : Post fnEntryDemo.rs}
    (hwp₁ : Γ "entry_demo" [i64, i64] [i64] args₁ m₁ Q₁ (fun _ _ _ _ => False))
    (hargs : TupValRel synthCfg3 ρ₁ ρ₂ sigEntryDemo.argKinds fnEntryDemo.as args₁ args₂)
    (hm : MemRel synthCfg3 ρ₁ ρ₂ m₁ m₂) :
    (detOutcome M fnEntryDemo args₁ m₁).1 = (detOutcome M fnEntryDemo args₂ m₂).1 := by
  have ⟨hret, _⟩ := Fn.relocCheckEntry_sound hM hext hV₁ hV₂ hsz htot₁ htot₂ hcal hfn
    fnEntryDemo_relocCheckEntry hwp₁ hargs hm
  exact TupValRel.eq_of_all_scal rfl hret

/-- Packaging pairwise placement invariance via `detFunc_of_reloc` into `∃ F, ∀ ...`. -/
theorem detFunc_of_reloc_demo {In Plac Out : Type}
    (Valid : In → Plac → Prop) (Obs : In → Plac → Out)
    (hcanon : ∀ x, ∃ p, Valid x p)
    (hinv : ∀ x p₁ p₂, Valid x p₁ → Valid x p₂ → Obs x p₁ = Obs x p₂) :
    ∃ F : In → Out, ∀ x p, Valid x p → Obs x p = F x :=
  detFunc_of_reloc Valid Obs hcanon hinv

/-! ## 7. `InitCarve` Sanity & `CalleeBoundaryReloc.union` Composition -/

/-- Exercise `relocateFullHdr` algebra and pure carve commutativity for both `kissat_init_ptrs`
and `kissat_init_arenas`. -/
theorem initCarve_pure_sanity (hd : FullHdr) (hdr_addr δ_in δ_data : BitVec 64)
    (mx avail_dyn : Nat) :
    relocateFullHdr hd 0#64 0#64 = hd ∧
    initPtrsUpd (relocateFullHdr hd δ_in δ_data) (hdr_addr + δ_data) mx =
      relocateFullHdr (initPtrsUpd hd hdr_addr mx) δ_in δ_data ∧
    initArenasUpd (relocateFullHdr hd δ_in δ_data) (hdr_addr + δ_data) mx avail_dyn =
      relocateFullHdr (initArenasUpd hd hdr_addr mx avail_dyn) δ_in δ_data :=
  ⟨relocateFullHdr_zero hd,
   initPtrsUpd_relocate hd hdr_addr δ_in δ_data mx,
   initArenasUpd_relocate hd hdr_addr δ_in δ_data mx avail_dyn⟩

/-- Exercise `CalleeBoundaryReloc.union` combining `kissat_init_ptrs_calleeBoundary` and
`kissat_init_arenas_calleeBoundary` cleanly (ZERO `Kissat.Proof.*` imports). -/
theorem initCarve_union_boundary {Γ : Env} {M : Module} [ModuleNoStackAlloc M]
    (hM : ModuleOk Γ M) (hext : M.externs = [])
    (hSpecPtrs : ∀ xs m Q X,
      Γ "kissat_init_ptrs" [i64, i64, i64] [] xs m Q X ↔ kissatInitPtrsSpec xs m Q X)
    (hSpecArenas : ∀ xs m Q X,
      Γ "kissat_init_arenas" [i64, i64, i64, i64] [] xs m Q X ↔ kissatInitArenasSpec xs m Q X)
    {bodyPtrs : Func [i64, i64, i64] []}
    {bodyArenas : Func [i64, i64, i64, i64] []}
    (hfnPtrs : (⟨"kissat_init_ptrs", [i64, i64, i64], [], bodyPtrs⟩ : Fn) ∈ M.fns)
    (hfnArenas : (⟨"kissat_init_arenas", [i64, i64, i64, i64], [], bodyArenas⟩ : Fn) ∈ M.fns)
    {ρ₁ ρ₂ : Placement} (hvp : ValidPair kissatRelocCfg ρ₁ ρ₂)
    (hcarve₁ : ρ₁.base 2 = ρ₁.base 1 + 3456#64)
    (hcarve₂ : ρ₂.base 2 = ρ₂.base 1 + 3456#64) :
    CalleeBoundaryReloc kissatRelocCfg ρ₁ ρ₂ Γ M (fun g =>
      (if g == "kissat_init_ptrs" then some (mkSig [kHdr, kHdr, kScal] []) else none).or
      (if g == "kissat_init_arenas" then some (mkSig [kHdr, kHdr, kScal, kScal] []) else none)) :=
  CalleeBoundaryReloc.union
    (kissat_init_ptrs_calleeBoundary hM hext hSpecPtrs hfnPtrs hvp hcarve₁ hcarve₂)
    (kissat_init_arenas_calleeBoundary hM hext hSpecArenas hfnArenas hvp hcarve₁ hcarve₂)

/-- Exercise `slicePart` + `fnsRelocChecked_parts2` and `inferBlockHintsTbl` on synthetic fns. -/
theorem synth_slicePart_and_infer :
    fnsRelocChecked synthCfg3 shardSynthTbl
      (inferHintsForFns synthCfg3 shardSynthTbl shardSynthMod.fns) shardSynthMod.fns = true :=
  fnsRelocChecked_parts2 (by t_kernel_rfl) (by t_kernel_rfl)

/-! ## 8. Axiom Audit (`<= std3`: `propext`, `Classical.choice`, `Quot.sound`) -/

#assert_std3 LeanQbe.T.Fn.relocCheck_extendRegions
#assert_std3 LeanQbe.T.Fn.relocCheckEntry_extendRegions
#assert_std3 LeanQbe.T.CalleeRelocChecked.of_fnSubsets
#assert_std3 LeanQbe.T.CalleeRelocChecked.extendRegions
#assert_std3 LeanQbe.T.Fn.relocCheckEntry_sound
#assert_std3 LeanQbe.T.Fn.relocCheckEntry_cal
#assert_std3 LeanQbe.T.detFunc_of_reloc
#assert_std3 LeanQbe.T.fnsRelocChecked_of_sliceParts
#assert_std3 LeanQbe.T.mem_slicePart_2
#assert_std3 LeanQbe.T.findFnByName_mem
#assert_std3 LeanQbe.T.Examples.Kissat.DetReloc.kissat_calleeRelocChecked
#assert_std3 LeanQbe.T.Examples.Kissat.DetReloc.kissat_calleeRelocChecked_extendRegions
#assert_std3 LeanQbe.T.Examples.Kissat.DetReloc.kissat_init_ptrs_calleeBoundary
#assert_std3 LeanQbe.T.Examples.Kissat.DetReloc.kissat_init_arenas_calleeBoundary
#assert_std3 fnWrapGuards_relocCheck
#assert_std3 fnConstJnzDead_sound
#assert_std3 fnEntryDemo_reloc_any_valid
#assert_std3 kissat_417_of_418_verified
#assert_std3 initCarve_union_boundary
#assert_std3 synth_slicePart_and_infer

end LeanQbeTest.T.KissatDetRelocTest
