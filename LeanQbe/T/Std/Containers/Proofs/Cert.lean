/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Containers.Src.Arena
public import LeanQbe.T.Std.Containers.Src.Vec
public import LeanQbe.T.Std.Containers.Src.HashMap
public import LeanQbe.T.Std.Containers.Spec.Arena
public import LeanQbe.T.Std.Containers.Spec.Vec
public import LeanQbe.T.Std.Containers.Spec.HashMap
public import LeanQbe.T.Std.Alloc.Proofs.AllocCert
public import LeanQbe.T.Std.Containers.Proofs.Arena
public import LeanQbe.T.Std.Containers.Proofs.Vec
public import LeanQbe.T.Std.Containers.Proofs.HashMap
import LeanQbe.T.Std.Alloc.Proofs.BuddyCert
import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Lib.SlabSlots
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Closed `Std/Containers` Whole-Module Certificates & Non-Vacuity (`Proofs/Cert.lean`)

Assembles closed whole-module certificates (`<= std3`, `XPost := fun _ _ _ _ => False`) linking
`c0AllocMod` (`27` fns) cleanly with `Std/Containers/{Arena,Vec,HashMap}` (`5 + 7 + 8 = 20` fns):
- Per-container `ModuleOk`: `c0ArenaMod_moduleOk`, `c0VecMod_moduleOk`, `c0HashMapMod_moduleOk`
- Combined 47-function `c0ContainersMod`: `c0ContainersCert`, `c0ContainersMod_moduleOk`,
  `c0ContainersMod_fn_sound`
- Closed `<fn>_sound` theorems for all `20` container functions under `c0ContainersEnv`
- Concrete `Mem 64` non-vacuity (`nv_containers_lifecycle`) exercising `c0_heap_init`,
  `Arena` (`init`, `mark`, `alloc`, `reset`, `free`), `Vec` (`init`, `push`, `get`, `free`),
  `HashMap` (`init`, `put`, `get`, `del`, `free`), and `AllocHeapInv.destroy`!
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Containers.Proofs.Cert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Proofs.AllocCert LeanQbe.T.Std.Alloc.Proofs.BuddyCert
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Containers.Src.Arena LeanQbe.T.Std.Containers.Src.Vec
open LeanQbe.T.Std.Containers.Src.HashMap
open LeanQbe.T.Std.Containers.Spec

@[expose] public section

/-! ## 1. Per-Container & Combined `47`-Function Modules & Canonical Spec Tables -/

/-- The `20` verified C0 container functions (`5` Arena + `7` Vec + `8` HashMap). -/
public def c0ContainersOnlyFns : List Fn :=
  c0_arena_fns ++ (c0_vec_fns ++ c0_map_fns)

/-- Full linked container function list (`27` `c0AllocMod` fns + `20` container fns = `47`). -/
public def c0ContainersFns : List Fn :=
  Alloc.Src.Slab.c0AllocMod.fns ++ c0ContainersOnlyFns

/-- Closed acyclic `LeanQbe.T.Module` linking `c0AllocMod` + `{Arena, Vec, HashMap}` (`47` fns). -/
public def c0ContainersMod : LeanQbe.T.Module :=
  { fns := c0ContainersFns, externs := [], exits := [] }

/-- Canonical specification table & environment for `c0ArenaMod` (`32` fns). -/
public abbrev c0ArenaSpecs : List SpecEntry :=
  Alloc.Spec.Slab.allocSpecs ++ Spec.Arena.specs

public abbrev c0ArenaEnv : Env :=
  Env.ofTable c0ArenaSpecs

/-- Canonical specification table & environment for `c0VecMod` (`34` fns). -/
public abbrev c0VecSpecs : List SpecEntry :=
  Alloc.Spec.Slab.allocSpecs ++ Spec.Vec.specs

public abbrev c0VecEnv : Env :=
  Env.ofTable c0VecSpecs

/-- Canonical specification table & environment for `c0HashMapMod` (`35` fns). -/
public abbrev c0HashMapSpecs : List SpecEntry :=
  Alloc.Spec.Slab.allocSpecs ++ Spec.HashMap.specs

public abbrev c0HashMapEnv : Env :=
  Env.ofTable c0HashMapSpecs

/-- Specification table for the `20` container functions. -/
public abbrev c0ContainersOnlySpecs : List SpecEntry :=
  Spec.Arena.specs ++ (Spec.Vec.specs ++ Spec.HashMap.specs)

/-- Full `47`-entry canonical specification table & environment for `c0ContainersMod`. -/
public abbrev c0ContainersSpecs : List SpecEntry :=
  Alloc.Spec.Slab.allocSpecs ++ c0ContainersOnlySpecs

public abbrev c0ContainersEnv : Env :=
  Env.ofTable c0ContainersSpecs

/-- Concrete initial `Mem 64` for `nv_containers_lifecycle`: `37,596` zero bytes at `0x10000#64`
hosting disjoint `C0Arena` (`16` B), `C0Vec` (`24` B), `C0Map` (`32` B) structs plus `33,500`-B
(`8`-page) `C0Alloc` heap at `0x11000#64`. -/
public def nvContainersMem : Mem 64 :=
  (List.replicate 37596 (0 : UInt8)).At 0x10000#64

end

private theorem allFns_wf_of_forall : ∀ {fs : List Fn}, (∀ f ∈ fs, f.Wf) → AllFns Fn.Wf fs
  | [], _ => trivial
  | f :: fs, h =>
    ⟨h f List.mem_cons_self,
      allFns_wf_of_forall (fs := fs) fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-- Small-allocation non-OOM lemma (`sz ≤ 2048`) when `live = AllocMap.empty`. -/
private theorem not_mayOom_small_empty {h poolBase : BitVec 64} {poolCap sz : Nat}
    (hsz : sz ≤ 2048) : ¬MayOom h poolBase poolCap AllocMap.empty sz := by
  rintro ⟨st, hawf, hlive_eq, hcond⟩
  rw [ite_eq_left hsz] at hcond
  have hwf := hawf.1; have hlay := hwf.1; have hbm := hwf.2.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp1 : 1 ≤ st.numPages := hlay.2.2.2.2.2.2.2.2.1
  have hno_free : ∀ j, j < st.pages.length →
      (st.pages.getD j default).state ≠ Alloc.Spec.pageFree := by
    intro j hj hfr
    have hpos : 0 < 1 <<< (st.pages.getD j default).sc_or_ord.toNat := by
      rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
    have hge : 1 <<< (st.pages.getD j default).sc_or_ord.toNat ≤
        Alloc.Spec.freePagesCount st.pages := by
      have haux : ∀ (l : List Alloc.Spec.C0PageMeta) (k : Nat), k < l.length →
          (l.getD k default).state = Alloc.Spec.pageFree →
          1 <<< (l.getD k default).sc_or_ord.toNat ≤ Alloc.Spec.freePagesCount l := by
        intro l
        induction l with
        | nil => intro k hk; simp at hk
        | cons x l ih =>
          intro k hk hfk
          unfold Alloc.Spec.freePagesCount
          simp only [List.map_cons, List.sum_cons]
          cases k with
          | zero => simp only [List.getD_cons_zero] at hfk ⊢; rw [ite_eq_left hfk]; omega
          | succ k' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
            simp only [List.getD_cons_succ] at hfk ⊢
            have := ih k' hk hfk; unfold Alloc.Spec.freePagesCount at this; omega
      exact haux st.pages j hj hfr
    have := hwf.2.2.2.2; omega
  obtain ⟨j, _, hj_lt, hj_ne_int, _⟩ := (hwf.2.2.1 0 (by omega)).elim False.elim id
  have hj_nf : (st.pages.getD j default).state ≠ Alloc.Spec.pageFree := hno_free j hj_lt
  have hst_le : (st.pages.getD j default).state.toNat ≤ 3 := (hbm.1 j hj_lt).1
  have hst : (st.pages.getD j default).state = Alloc.Spec.pageInterior ∨
      (st.pages.getD j default).state = Alloc.Spec.pageFree ∨
      (st.pages.getD j default).state = Alloc.Spec.pageLarge ∨
      (st.pages.getD j default).state = Alloc.Spec.pageSlab := by
    unfold Alloc.Spec.pageInterior Alloc.Spec.pageFree Alloc.Spec.pageLarge Alloc.Spec.pageSlab
    have hc : (st.pages.getD j default).state.toNat = 0 ∨
        (st.pages.getD j default).state.toNat = 1 ∨
        (st.pages.getD j default).state.toNat = 2 ∨
        (st.pages.getD j default).state.toNat = 3 := by omega
    rcases hc with h | h | h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; left; exact BitVec.eq_of_toNat_eq h
    · right; right; right; exact BitVec.eq_of_toNat_eq h
  rcases hst with h | h | hlg | hsl
  · exact absurd h hj_ne_int
  · exact absurd h hj_nf
  · have hpa := layoutWf_pageAddr_toNat hlay (by omega : j ≤ st.numPages)
    have hde := layoutWf_dataEnd_toNat hlay
    have hlive_q : st.liveAt (st.pageAddr j) =
        some ((st.pages.getD j default).run_pages.toNat * Alloc.Spec.pageSize) := by
      unfold HeapState.liveAt
      rw [ite_eq_left (by rw [hpa, hde]; unfold Alloc.Spec.pageSize; omega)]; dsimp only
      have hoff : (st.pageAddr j).toNat - st.dataBase.toNat = j * 4096 := by
        rw [hpa]; unfold Alloc.Spec.pageSize; omega
      have hidx : ((st.pageAddr j).toNat - st.dataBase.toNat) >>> Alloc.Spec.pageShift = j := by
        rw [hoff, Nat.shiftRight_eq_div_pow]; unfold Alloc.Spec.pageShift; omega
      have hpo : ((st.pageAddr j).toNat - st.dataBase.toNat) &&& Alloc.Spec.pageMask = 0 := by
        rw [hoff]; unfold Alloc.Spec.pageMask; have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hidx, hpo, List.getElem?_eq_getElem hj_lt, ← getD_eq_getElem_pm st.pages hj_lt]
      dsimp only; rw [ite_eq_left ⟨hlg, rfl⟩]
    rw [hlive_eq] at hlive_q; cases hlive_q
  · have ⟨hsc, _, ⟨s, hs_lt, hs_f⟩, _⟩ := (hbm.1 j hj_lt).2.2.2 hsl
    have hlive_q : st.liveAt (st.pageAddr j + BitVec.ofNat 64 (s * slabStride
        (st.pages.getD j default).sc_or_ord.toNat)) =
        some (slabStride (st.pages.getD j default).sc_or_ord.toNat) := by
      rw [liveAt_at_slabSlot hlay (by omega) hsc hs_lt hsl rfl]
      have hnsf : (st.pages.getD j default).isSlotFree s ≠ true := by
        dsimp only [Alloc.Spec.C0PageMeta.isSlotFree]; rw [hs_f]; decide
      exact ite_eq_right hnsf
    rw [hlive_eq] at hlive_q; cases hlive_q

private theorem allocHeapInv_liveAt_zero {h poolBase : BitVec 64} {poolCap : Nat}
    {live : AllocMap} {m : Mem 64} (hm : AllocHeapInv h poolBase poolCap live m) :
    live 0#64 = none := by
  obtain ⟨st, hawf, rfl, _⟩ := hm
  have hdb := layoutWf_dataBase_toNat hawf.1.1
  have hhdr := layoutWf_hdrAddr_toNat hawf.1.1
  have hhb : 0 < Alloc.Spec.heapBytes := by unfold Alloc.Spec.heapBytes; omega
  have hmb : 0 < Alloc.Spec.metaBytes := by unfold Alloc.Spec.metaBytes; omega
  have h0_lt : 0 < st.dataBase.toNat := by omega
  unfold HeapState.liveAt
  rw [ite_eq_right (fun hle => by have : (0#64 : BitVec 64).toNat = 0 := rfl; omega)]

private theorem allocHeapInv_sep_liveAt_zero {h poolBase : BitVec 64} {poolCap : Nat}
    {live : AllocMap} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AllocHeapInv h poolBase poolCap live ⋆ R) m) : live 0#64 = none :=
  (sep_pure_l.mp (sep_mono (fun _ h1 => ⟨allocHeapInv_liveAt_zero h1, h1⟩) hm)).1

private theorem bytes_to_region (a : BitVec 64) (n : Nat) (m : Mem 64)
    (h : bytes a (List.replicate n (0 : UInt8)) m) : region a n m :=
  ⟨List.replicate n 0, List.length_replicate, h.symm⟩

private theorem rep_add : ∀ (k n : Nat) (x : UInt8),
    List.replicate (k + n) x = List.replicate k x ++ List.replicate n x
  | 0, _, _ => by rw [Nat.zero_add]; rfl
  | k + 1, n, x => by rw [Nat.succ_add]; exact congrArg (x :: ·) (rep_add k n x)

private theorem bytes_rep_split (a : BitVec 64) (k n2 : Nat)
    (hfit : k + n2 ≤ 2 ^ 64) :
    bytes a (List.replicate (k + n2) (0 : UInt8)) =
      (bytes a (List.replicate k (0 : UInt8)) ⋆
        bytes (a + BitVec.ofNat 64 k) (List.replicate n2 (0 : UInt8))) := by
  dsimp only [bytes]
  rw [rep_add, Mem.At_append_sep _ _ a (by simp only [List.length_replicate]; omega),
    List.length_replicate]

private theorem bytes_rep_peel (a : BitVec 64) (k n2 : Nat)
    (hfit : k + n2 ≤ 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes a (List.replicate (k + n2) (0 : UInt8)) ⋆ R) m) :
    (bytes (a + BitVec.ofNat 64 k) (List.replicate n2 (0 : UInt8)) ⋆ region a k ⋆ R) m := by
  rw [bytes_rep_split a k n2 hfit] at hm
  have hm' : (bytes a (List.replicate k (0 : UInt8)) ⋆
      (bytes (a + BitVec.ofNat 64 k) (List.replicate n2 (0 : UInt8)) ⋆ R)) m :=
    sep_cast hm (by ac_rfl)
  exact sep_cast (sep_mono (bytes_to_region a k) hm') (by ac_rfl)

private theorem nvContainersMem_split :
    (region 0x10000#64 16 ⋆ region 0x10010#64 24 ⋆ region 0x10028#64 32 ⋆
      region 0x11000#64 33500 ⋆ bytes 0x10048#64 (List.replicate 4024 0)) nvContainersMem := by
  have hm0 : (bytes 0x10000#64 (List.replicate (16 + 37580) (0 : UInt8)) ⋆ emp)
      nvContainersMem := by
    rw [sep_emp]; rfl
  have hm1 := bytes_rep_peel 0x10000#64 16 37580 (by decide) hm0
  rw [show (0x10000#64 : BitVec 64) + 16#64 = 0x10010#64 from rfl,
    show 37580 = 24 + 37556 from rfl] at hm1
  have hm2 := bytes_rep_peel 0x10010#64 24 37556 (by decide)
    (R := region 0x10000#64 16 ⋆ emp) (sep_cast hm1 (by ac_rfl))
  rw [show (0x10010#64 : BitVec 64) + 24#64 = 0x10028#64 from rfl,
    show 37556 = 32 + 37524 from rfl] at hm2
  have hm3 := bytes_rep_peel 0x10028#64 32 37524 (by decide)
    (R := region 0x10010#64 24 ⋆ region 0x10000#64 16 ⋆ emp) (sep_cast hm2 (by ac_rfl))
  rw [show (0x10028#64 : BitVec 64) + 32#64 = 0x10048#64 from rfl,
    show 37524 = 4024 + 33500 from rfl] at hm3
  have hp4 := bytes_rep_split 0x10048#64 4024 33500 (by decide)
  rw [show (0x10048#64 : BitVec 64) + 4024#64 = 0x11000#64 from rfl] at hp4
  rw [hp4] at hm3
  have hm4 : (bytes 0x11000#64 (List.replicate 33500 (0 : UInt8)) ⋆
      (bytes 0x10048#64 (List.replicate 4024 (0 : UInt8)) ⋆ region 0x10028#64 32 ⋆
        region 0x10010#64 24 ⋆ region 0x10000#64 16 ⋆ emp)) nvContainersMem :=
    sep_cast hm3 (by ac_rfl)
  have hm5 : ((region 0x10000#64 16 ⋆ region 0x10010#64 24 ⋆ region 0x10028#64 32 ⋆
      region 0x11000#64 33500 ⋆ bytes 0x10048#64 (List.replicate 4024 0)) ⋆ emp)
      nvContainersMem :=
    sep_cast (sep_mono (bytes_to_region 0x11000#64 33500) hm4) (by ac_rfl)
  rwa [sep_emp] at hm5

public section

/-! ## 2. Per-Container & Combined Whole-Module Certificates (`ModuleOk`) -/

theorem c0ArenaSpecs_sigs :
    c0ArenaSpecs.map SpecEntry.sig = c0ArenaMod.fns.map Fn.sig := by
  simp only [c0ArenaSpecs, List.map_append, Alloc.Spec.Slab.allocSpecs_sigs,
    Spec.Arena.specs_sigs, c0ArenaMod_fns, List.map_append]

theorem c0ArenaMod_allFns_wf : AllFns Fn.Wf c0ArenaMod.fns :=
  allFns_wf_of_forall c0ArenaMod_wf

/-- Closed segment certificate for `c0ArenaMod` (`32` functions). -/
theorem c0ArenaCert : SegCert [] c0ArenaMod.fns c0ArenaSpecs := by
  intro Γ _ hOwn
  rw [c0ArenaMod_fns, c0ArenaSpecs]
  exact TableImpl.append_sigs (c0AllocCert Γ (Env.Sat.nil Γ) hOwn.left)
    Alloc.Spec.Slab.allocSpecs_sigs (Proofs.Arena.c0ArenaSegCert Γ hOwn.left hOwn.right)

/-- Whole-module soundness proof for `c0ArenaMod` under canonical `c0ArenaEnv`. -/
theorem c0ArenaMod_moduleOk : ModuleOk c0ArenaEnv c0ArenaMod :=
  ModuleOk.ofCanonicalSigs c0ArenaMod_checkAcyclic c0ArenaMod_allFns_wf c0ArenaSpecs_sigs
    fun Γ hOwn => c0ArenaCert Γ (Env.Sat.nil Γ) hOwn

theorem c0VecSpecs_sigs :
    c0VecSpecs.map SpecEntry.sig = c0VecMod.fns.map Fn.sig := by
  simp only [c0VecSpecs, List.map_append, Alloc.Spec.Slab.allocSpecs_sigs,
    Spec.Vec.specs_sigs, c0VecMod_fns, List.map_append]

theorem c0VecMod_allFns_wf : AllFns Fn.Wf c0VecMod.fns :=
  allFns_wf_of_forall c0VecMod_wf

/-- Closed segment certificate for `c0VecMod` (`34` functions). -/
theorem c0VecCert : SegCert [] c0VecMod.fns c0VecSpecs := by
  intro Γ _ hOwn
  rw [c0VecMod_fns, c0VecSpecs]
  exact TableImpl.append_sigs (c0AllocCert Γ (Env.Sat.nil Γ) hOwn.left)
    Alloc.Spec.Slab.allocSpecs_sigs (Proofs.Vec.c0VecSegCert Γ hOwn.left hOwn.right)

/-- Whole-module soundness proof for `c0VecMod` under canonical `c0VecEnv`. -/
theorem c0VecMod_moduleOk : ModuleOk c0VecEnv c0VecMod :=
  ModuleOk.ofCanonicalSigs c0VecMod_checkAcyclic c0VecMod_allFns_wf c0VecSpecs_sigs
    fun Γ hOwn => c0VecCert Γ (Env.Sat.nil Γ) hOwn

theorem c0HashMapSpecs_sigs :
    c0HashMapSpecs.map SpecEntry.sig = c0HashMapMod.fns.map Fn.sig := by
  simp only [c0HashMapSpecs, List.map_append, Alloc.Spec.Slab.allocSpecs_sigs,
    Spec.HashMap.specs_sigs, c0HashMapMod_fns, List.map_append]

theorem c0HashMapMod_allFns_wf : AllFns Fn.Wf c0HashMapMod.fns :=
  allFns_wf_of_forall c0HashMapMod_wf

/-- Closed segment certificate for `c0HashMapMod` (`35` functions). -/
theorem c0HashMapCert : SegCert [] c0HashMapMod.fns c0HashMapSpecs := by
  intro Γ _ hOwn
  rw [c0HashMapMod_fns, c0HashMapSpecs]
  exact TableImpl.append_sigs (c0AllocCert Γ (Env.Sat.nil Γ) hOwn.left)
    Alloc.Spec.Slab.allocSpecs_sigs (Proofs.HashMap.c0MapSegCert Γ hOwn.left hOwn.right)

/-- Whole-module soundness proof for `c0HashMapMod` under canonical `c0HashMapEnv`. -/
theorem c0HashMapMod_moduleOk : ModuleOk c0HashMapEnv c0HashMapMod :=
  ModuleOk.ofCanonicalSigs c0HashMapMod_checkAcyclic c0HashMapMod_allFns_wf c0HashMapSpecs_sigs
    fun Γ hOwn => c0HashMapCert Γ (Env.Sat.nil Γ) hOwn

theorem c0ContainersOnlySpecs_sigs :
    c0ContainersOnlySpecs.map SpecEntry.sig = c0ContainersOnlyFns.map Fn.sig := by
  simp only [c0ContainersOnlySpecs, c0ContainersOnlyFns, List.map_append,
    Spec.Arena.specs_sigs, Spec.Vec.specs_sigs, Spec.HashMap.specs_sigs]

theorem c0ContainersSpecs_sigs :
    c0ContainersSpecs.map SpecEntry.sig = c0ContainersMod.fns.map Fn.sig := by
  rw [c0ContainersSpecs, List.map_append, Alloc.Spec.Slab.allocSpecs_sigs,
    c0ContainersOnlySpecs_sigs, ← List.map_append]; rfl

/-- Segment certificate for all `20` container functions against `c0AllocMod`. -/
theorem c0ContainersOnlyCert :
    SegCert Alloc.Spec.Slab.allocSpecs c0ContainersOnlyFns c0ContainersOnlySpecs := by
  intro Γ hAlloc hOwn
  have hV := hOwn.right.left
  have hM := hOwn.right.right
  rw [c0ContainersOnlyFns, c0ContainersOnlySpecs]
  exact TableImpl.append_sigs (Proofs.Arena.c0ArenaSegCert Γ hAlloc hOwn.left)
    Spec.Arena.specs_sigs (TableImpl.append_sigs (Proofs.Vec.c0VecSegCert Γ hAlloc hV)
      Spec.Vec.specs_sigs (Proofs.HashMap.c0MapSegCert Γ hAlloc hM))

/-- Closed segment certificate for full `c0ContainersMod` (`47` functions, `deps = []`). -/
theorem c0ContainersCert : SegCert [] c0ContainersMod.fns c0ContainersSpecs := by
  intro Γ _ hOwn
  change TableImpl Γ (Alloc.Src.Slab.c0AllocMod.fns ++ c0ContainersOnlyFns)
    (Alloc.Spec.Slab.allocSpecs ++ c0ContainersOnlySpecs)
  exact TableImpl.append_sigs (c0AllocCert Γ (Env.Sat.nil Γ) hOwn.left)
    Alloc.Spec.Slab.allocSpecs_sigs (c0ContainersOnlyCert Γ hOwn.left hOwn.right)

theorem c0ContainersMod_checkAcyclicTrie : c0ContainersMod.checkAcyclicTrie = true := by
  decide

theorem c0ContainersMod_wf : ∀ f ∈ c0ContainersMod.fns, f.Wf := by
  intro f hf
  simp only [c0ContainersMod, c0ContainersFns, c0ContainersOnlyFns, List.mem_append] at hf
  rcases hf with h | h | h | h
  · exact c0ArenaMod_wf f (by rw [c0ArenaMod_fns]; exact List.mem_append_left _ h)
  · exact Src.Arena.fns_wf f h
  · exact Src.Vec.fns_wf f h
  · exact Src.HashMap.fns_wf f h

theorem c0ContainersMod_allFns_wf : AllFns Fn.Wf c0ContainersMod.fns :=
  allFns_wf_of_forall c0ContainersMod_wf

theorem c0ContainersEnv_sat : c0ContainersEnv.Sat c0ContainersSpecs :=
  Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie c0ContainersMod_checkAcyclicTrie
    (names_eq_of_sigs_eq c0ContainersSpecs_sigs))

theorem c0ContainersMod_tableImpl :
    TableImpl c0ContainersEnv c0ContainersMod.fns c0ContainersSpecs :=
  c0ContainersCert c0ContainersEnv (Env.Sat.nil c0ContainersEnv) c0ContainersEnv_sat

/-- Whole-module soundness proof for full `47`-function `c0ContainersMod`. -/
theorem c0ContainersMod_moduleOk : ModuleOk c0ContainersEnv c0ContainersMod :=
  ModuleOk.ofCanonicalTrie c0ContainersMod_checkAcyclicTrie c0ContainersMod_allFns_wf
    (names_eq_of_sigs_eq c0ContainersSpecs_sigs)
    fun Γ hOwn => c0ContainersCert Γ (Env.Sat.nil Γ) hOwn

/-- Per-function soundness lookup for any function in `c0ContainersMod`. -/
theorem c0ContainersMod_fn_sound {fn : Fn} (hfn : fn ∈ c0ContainersMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : c0ContainersEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp c0ContainersEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclicTrie c0ContainersMod_checkAcyclicTrie)
    c0ContainersMod_tableImpl fn hfn xs m Q X hspec

/-! ## 3. Closed Soundness Theorems for All `20` Container Functions under `c0ContainersEnv` -/

private theorem sat_buddy : c0ContainersEnv.Sat Alloc.Spec.Buddy.specs :=
  c0ContainersEnv_sat.left.left

private theorem sat_arena : c0ContainersEnv.Sat Spec.Arena.specs :=
  c0ContainersEnv_sat.right.left

private theorem sat_vec : c0ContainersEnv.Sat Spec.Vec.specs :=
  c0ContainersEnv_sat.right.right.left

private theorem sat_map : c0ContainersEnv.Sat Spec.HashMap.specs :=
  c0ContainersEnv_sat.right.right.right

private theorem cert_swap12 (A B : Mem 64 → Prop) {C : Mem 64 → Prop} :
    (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]

private theorem cert_rot2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := by
  rw [sep_assoc, cert_swap12 A B] at h; exact h

private theorem cert_unrot2 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := by
  rw [cert_swap12 B A, ← sep_assoc] at h; exact h

private theorem cert_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by
  rwa [sep_assoc] at h

private theorem cert_init_perm {Ra Rv Rm Rh Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Ra ⋆ Rv ⋆ Rm ⋆ Rh ⋆ Rgap) m) :
    (Rh ⋆ (Ra ⋆ Rv ⋆ Rm ⋆ Rgap)) m := by
  have h0 : (Ra ⋆ (Rv ⋆ (Rm ⋆ (Rh ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Rm Rh, cert_swap12 Rv Rh, cert_swap12 Ra Rh] at h0
  simpa only [sep_assoc] using h0

private theorem cert_focus_a {Inv Ra Rv Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ (Ra ⋆ Rv ⋆ Rm ⋆ Rgap)) m) :
    (Ra ⋆ (Inv ⋆ Rv ⋆ Rm ⋆ Rgap)) m := by
  have h0 : (Inv ⋆ (Ra ⋆ (Rv ⋆ (Rm ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Inv Ra] at h0
  simpa only [sep_assoc] using h0

private theorem cert_focus_v {Inv Ra Rv Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ Ra ⋆ Rv ⋆ Rm ⋆ Rgap) m) :
    (Rv ⋆ (Inv ⋆ (Ra ⋆ Rm ⋆ Rgap))) m := by
  have h0 : (Inv ⋆ (Ra ⋆ (Rv ⋆ (Rm ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Ra Rv, cert_swap12 Inv Rv] at h0
  simpa only [sep_assoc] using h0

private theorem cert_unfocus_v {Rv Inv Ra Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Rv ⋆ (Inv ⋆ Ra ⋆ Rm ⋆ Rgap)) m) :
    (Inv ⋆ Ra ⋆ Rv ⋆ Rm ⋆ Rgap) m := by
  have h0 : (Rv ⋆ (Inv ⋆ (Ra ⋆ (Rm ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Rv Inv, cert_swap12 Rv Ra] at h0
  simpa only [sep_assoc] using h0

private theorem cert_focus_m {Inv Ra Rv Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ Ra ⋆ Rv ⋆ Rm ⋆ Rgap) m) :
    (Rm ⋆ (Inv ⋆ (Ra ⋆ Rv ⋆ Rgap))) m := by
  have h0 : (Inv ⋆ (Ra ⋆ (Rv ⋆ (Rm ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Rv Rm, cert_swap12 Ra Rm, cert_swap12 Inv Rm] at h0
  simpa only [sep_assoc] using h0

private theorem cert_unfocus_m {Rm Inv Ra Rv Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Rm ⋆ (Inv ⋆ Ra ⋆ Rv ⋆ Rgap)) m) :
    (Inv ⋆ (Ra ⋆ Rv ⋆ Rm ⋆ Rgap)) m := by
  have h0 : (Rm ⋆ (Inv ⋆ (Ra ⋆ (Rv ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Rm Inv, cert_swap12 Rm Ra, cert_swap12 Rm Rv] at h0
  simpa only [sep_assoc] using h0

private theorem cert_assoc5_l {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E)) m) : (A ⋆ B ⋆ C ⋆ D ⋆ E) m := by
  simpa only [sep_assoc] using h

private theorem cert_arena_rst {Inv At R Reg : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ At ⋆ Reg ⋆ R) m) :
    (Inv ⋆ At ⋆ (Reg ⋆ emp) ⋆ R) m := by
  rwa [sep_emp]

private theorem cert_alloc_pre {At Inv Rv Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (At ⋆ (Inv ⋆ Rv ⋆ Rm ⋆ Rgap)) m) :
    (Inv ⋆ At ⋆ (Rv ⋆ Rm ⋆ Rgap)) m := by
  have h0 : (At ⋆ (Inv ⋆ (Rv ⋆ (Rm ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 At Inv] at h0
  simpa only [sep_assoc] using h0

private theorem cert_free_pre {Inv At R : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ At ⋆ R) m) :
    ((Inv ⋆ At ⋆ emp) ⋆ R) m := by
  simpa only [sep_emp, sep_assoc] using h

private theorem cert_assoc5_a {Inv Ra Rv Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ Ra ⋆ (Rv ⋆ Rm ⋆ Rgap)) m) :
    (Inv ⋆ Ra ⋆ Rv ⋆ Rm ⋆ Rgap) m := by
  simpa only [sep_assoc] using h

private theorem cert_get_pre {Inv At Ra Rm Rgap : Mem 64 → Prop} {m : Mem 64}
    (h : (Inv ⋆ At ⋆ (Ra ⋆ Rm ⋆ Rgap)) m) :
    (At ⋆ (Inv ⋆ Ra ⋆ Rm ⋆ Rgap)) m := by
  have h0 : (Inv ⋆ (At ⋆ (Ra ⋆ (Rm ⋆ Rgap)))) m := by simpa only [sep_assoc] using h
  rw [cert_swap12 Inv At] at h0
  simpa only [sep_assoc] using h0

private theorem heap_init_sound :
    ∀ xs m Q X, Alloc.Spec.Buddy.c0HeapInitSpec xs m Q X →
      Func.wp c0ContainersEnv Alloc.Src.PageBuddy.c0_heap_init.body xs m Q X :=
  fun xs m Q X h => c0ContainersMod_fn_sound (fn := Alloc.Src.PageBuddy.c0_heap_init)
    (List.mem_append_left _ (List.mem_append_left _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (Alloc.Spec.Buddy.has_c0_heap_init sat_buddy xs m Q X h)

private theorem heap_init_alloc_sound {poolBase poolCap : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post Alloc.Src.PageBuddy.c0_heap_init.rs} {X : XPost}
    (hm : (region poolBase poolCap.toNat ⋆ R) m)
    (hQ : ∀ h m',
      ((h = 0#64 ∧
        (2 ^ 64 ≤ poolBase.toNat + poolCap.toNat ∨
          poolCap.toNat < Alloc.Spec.initPad poolBase +
            Alloc.Spec.heapBytes + Alloc.Spec.pageStride) ∧
        (region poolBase poolCap.toNat ⋆ R) m') ∨
       (h ≠ 0#64 ∧ h = poolBase + BitVec.ofNat 64 (Alloc.Spec.initPad poolBase) ∧
        h.toNat % 16 = 0 ∧ poolBase.toNat + poolCap.toNat < 2 ^ 64 ∧
        Alloc.Spec.initPad poolBase + Alloc.Spec.heapBytes + Alloc.Spec.pageStride ≤
          poolCap.toNat ∧
        (AllocHeapInv h poolBase poolCap.toNat AllocMap.empty ⋆ R) m')) →
      Q (h, ()) m') :
    Func.wp c0ContainersEnv Alloc.Src.PageBuddy.c0_heap_init.body
      (poolBase, poolCap, ()) m Q X := by
  apply heap_init_sound
  refine ⟨R, hm, fun h m' hres => ?_⟩
  rcases hres with ⟨rfl, hbad, hm'⟩ | ⟨st, hnz, hheq, hal, hfit, hmin, hwf, he, hm'⟩
  · exact hQ 0#64 m' (Or.inl ⟨rfl, hbad, hm'⟩)
  · exact hQ h m' (Or.inr ⟨hnz, hheq, hal, hfit, hmin,
      sep_mono (fun _ hs => ⟨st, allocWf_of_empty hwf he, he, hs⟩) hm'.2⟩)

private theorem cont_sound (fn : Fn) {specs : List SpecEntry} {spec : Spec fn.as fn.rs}
    (hsat : c0ContainersEnv.Sat specs)
    (hhas : ∀ {Γ : Env}, Γ.Sat specs → Γ.Has fn.name spec)
    (hmem : fn ∈ c0ContainersOnlyFns) :
    ∀ xs m Q X, spec xs m Q X → Func.wp c0ContainersEnv fn.body xs m Q X :=
  fun xs m Q X h => c0ContainersMod_fn_sound
    (by simp only [c0ContainersMod, c0ContainersFns, List.mem_append]; exact Or.inr hmem)
    (hhas hsat xs m Q X h)

private theorem arena_sound (fn : Fn) {spec : Spec fn.as fn.rs}
    (hhas : ∀ {Γ : Env}, Γ.Sat Spec.Arena.specs → Γ.Has fn.name spec) (hm : fn ∈ c0_arena_fns) :
    ∀ xs m Q X, spec xs m Q X → Func.wp c0ContainersEnv fn.body xs m Q X :=
  cont_sound fn sat_arena hhas (List.mem_append_left _ hm)

private theorem vec_sound (fn : Fn) {spec : Spec fn.as fn.rs}
    (hhas : ∀ {Γ : Env}, Γ.Sat Spec.Vec.specs → Γ.Has fn.name spec) (hm : fn ∈ c0_vec_fns) :
    ∀ xs m Q X, spec xs m Q X → Func.wp c0ContainersEnv fn.body xs m Q X :=
  cont_sound fn sat_vec hhas (List.mem_append_right _ (List.mem_append_left _ hm))

private theorem map_sound (fn : Fn) {spec : Spec fn.as fn.rs}
    (hhas : ∀ {Γ : Env}, Γ.Sat Spec.HashMap.specs → Γ.Has fn.name spec) (hm : fn ∈ c0_map_fns) :
    ∀ xs m Q X, spec xs m Q X → Func.wp c0ContainersEnv fn.body xs m Q X :=
  cont_sound fn sat_map hhas (List.mem_append_right _ (List.mem_append_right _ hm))

theorem c0_arena_init_sound :
    ∀ xs m Q X, Spec.Arena.c0ArenaInitSpec xs m Q X →
      Func.wp c0ContainersEnv c0_arena_init.body xs m Q X :=
  arena_sound c0_arena_init Spec.Arena.has_c0_arena_init (.head _)

theorem c0_arena_alloc_sound :
    ∀ xs m Q X, Spec.Arena.c0ArenaAllocSpec xs m Q X →
      Func.wp c0ContainersEnv c0_arena_alloc.body xs m Q X :=
  arena_sound c0_arena_alloc Spec.Arena.has_c0_arena_alloc (.tail _ (.head _))

theorem c0_arena_mark_sound :
    ∀ xs m Q X, Spec.Arena.c0ArenaMarkSpec xs m Q X →
      Func.wp c0ContainersEnv c0_arena_mark.body xs m Q X :=
  arena_sound c0_arena_mark Spec.Arena.has_c0_arena_mark (.tail _ (.tail _ (.head _)))

theorem c0_arena_reset_sound :
    ∀ xs m Q X, Spec.Arena.c0ArenaResetSpec xs m Q X →
      Func.wp c0ContainersEnv c0_arena_reset.body xs m Q X :=
  arena_sound c0_arena_reset Spec.Arena.has_c0_arena_reset
    (.tail _ (.tail _ (.tail _ (.head _))))

theorem c0_arena_free_sound :
    ∀ xs m Q X, Spec.Arena.c0ArenaFreeSpec xs m Q X →
      Func.wp c0ContainersEnv c0_arena_free.body xs m Q X :=
  arena_sound c0_arena_free Spec.Arena.has_c0_arena_free
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem c0_vec_init_sound :
    ∀ xs m Q X, Spec.Vec.c0VecInitSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_init.body xs m Q X :=
  vec_sound c0_vec_init Spec.Vec.has_c0_vec_init (.head _)

theorem c0_vec_free_sound :
    ∀ xs m Q X, Spec.Vec.c0VecFreeSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_free.body xs m Q X :=
  vec_sound c0_vec_free Spec.Vec.has_c0_vec_free (.tail _ (.head _))

theorem c0_vec_reserve_sound :
    ∀ xs m Q X, Spec.Vec.c0VecReserveSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_reserve.body xs m Q X :=
  vec_sound c0_vec_reserve Spec.Vec.has_c0_vec_reserve (.tail _ (.tail _ (.head _)))

theorem c0_vec_push_sound :
    ∀ xs m Q X, Spec.Vec.c0VecPushSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_push.body xs m Q X :=
  vec_sound c0_vec_push Spec.Vec.has_c0_vec_push (.tail _ (.tail _ (.tail _ (.head _))))

theorem c0_vec_pop_sound :
    ∀ xs m Q X, Spec.Vec.c0VecPopSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_pop.body xs m Q X :=
  vec_sound c0_vec_pop Spec.Vec.has_c0_vec_pop
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem c0_vec_get_sound :
    ∀ xs m Q X, Spec.Vec.c0VecGetSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_get.body xs m Q X :=
  vec_sound c0_vec_get Spec.Vec.has_c0_vec_get
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem c0_vec_set_sound :
    ∀ xs m Q X, Spec.Vec.c0VecSetSpec xs m Q X →
      Func.wp c0ContainersEnv c0_vec_set.body xs m Q X :=
  vec_sound c0_vec_set Spec.Vec.has_c0_vec_set
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem c0_map_hash_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapHashSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_hash.body xs m Q X :=
  map_sound c0_map_hash Spec.HashMap.has_c0_map_hash (.head _)

theorem c0_map_insert_fresh_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapInsertFreshSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_insert_fresh.body xs m Q X :=
  map_sound c0_map_insert_fresh Spec.HashMap.has_c0_map_insert_fresh (.tail _ (.head _))

theorem c0_map_rehash_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapRehashSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_rehash.body xs m Q X :=
  map_sound c0_map_rehash Spec.HashMap.has_c0_map_rehash (.tail _ (.tail _ (.head _)))

theorem c0_map_init_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapInitSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_init.body xs m Q X :=
  map_sound c0_map_init Spec.HashMap.has_c0_map_init (.tail _ (.tail _ (.tail _ (.head _))))

theorem c0_map_free_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapFreeSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_free.body xs m Q X :=
  map_sound c0_map_free Spec.HashMap.has_c0_map_free
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

theorem c0_map_get_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapGetSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_get.body xs m Q X :=
  map_sound c0_map_get Spec.HashMap.has_c0_map_get
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

theorem c0_map_del_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapDelSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_del.body xs m Q X :=
  map_sound c0_map_del Spec.HashMap.has_c0_map_del
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))

theorem c0_map_put_sound :
    ∀ xs m Q X, Spec.HashMap.c0MapPutSpec xs m Q X →
      Func.wp c0ContainersEnv c0_map_put.body xs m Q X :=
  map_sound c0_map_put Spec.HashMap.has_c0_map_put
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))

/-! ## 4. Concrete `Mem 64` End-to-End Non-Vacuity Proof (`<= std3`) -/

/-- Concrete nonzero-base lifecycle exercising `c0_heap_init` + `Arena` + `Vec` + `HashMap` +
`AllocHeapInv.destroy` on `nvContainersMem` (`XPost := fun _ _ _ _ => False`). -/
theorem nv_containers_lifecycle :
    Func.wp c0ContainersEnv Alloc.Src.PageBuddy.c0_heap_init.body
      (0x11000#64, 33500#64, ()) nvContainersMem
      (fun (h, ()) m1 =>
        h = 0x11000#64 ∧ h ≠ 0#64 ∧
        Func.wp c0ContainersEnv c0_arena_init.body (0x10000#64, 256#64, ()) m1
          (fun () m2 =>
            Func.wp c0ContainersEnv c0_arena_mark.body (0x10000#64, ()) m2
              (fun (mc0, mu0, ()) m3 =>
                Func.wp c0ContainersEnv c0_arena_alloc.body (h, 0x10000#64, 64#64, ()) m3
                  (fun (p1, ()) m4 =>
                    p1 ≠ 0#64 ∧ p1.toNat % 16 = 0 ∧
                    Func.wp c0ContainersEnv c0_arena_reset.body (h, 0x10000#64, mc0, mu0, ()) m4
                      (fun () m5 =>
                        Func.wp c0ContainersEnv c0_arena_free.body (h, 0x10000#64, ()) m5
                          (fun () m6 =>
                            Func.wp c0ContainersEnv c0_vec_init.body (h, 0x10010#64, 0#64, ()) m6
                              (fun (ok1, ()) m7 =>
                                ok1 = true ∧
                                Func.wp c0ContainersEnv c0_vec_push.body
                                  (h, 0x10010#64, 42#64, ()) m7
                                  (fun (ok2, ()) m8 =>
                                    ok2 = true ∧
                                    Func.wp c0ContainersEnv c0_vec_get.body
                                      (0x10010#64, 0#64, ()) m8
                                      (fun (ok3, v3, ()) m9 =>
                                        ok3 = true ∧ v3 = 42#64 ∧
                                        Func.wp c0ContainersEnv c0_vec_free.body
                                          (h, 0x10010#64, ()) m9
                                          (fun () m10 =>
                                            Func.wp c0ContainersEnv c0_map_init.body
                                              (h, 0x10028#64, 0#64, ()) m10
                                              (fun (ok4, ()) m11 =>
                                                ok4 = true ∧
                                                Func.wp c0ContainersEnv c0_map_put.body
                                                  (h, 0x10028#64, 7#64, 99#64, ()) m11
                                                  (fun (ok5, ()) m12 =>
                                                    ok5 = true ∧
                                                    Func.wp c0ContainersEnv c0_map_get.body
                                                      (0x10028#64, 7#64, ()) m12
                                                      (fun (f6, v6, ()) m13 =>
                                                        f6 = true ∧ v6 = 99#64 ∧
                                                        Func.wp c0ContainersEnv c0_map_del.body
                                                          (0x10028#64, 7#64, ()) m13
                                                          (fun (ok7, ()) m14 =>
                                                            ok7 = true ∧
                                                            Func.wp c0ContainersEnv c0_map_free.body
                                                              (h, 0x10028#64, ()) m14
                                                              (fun () m15 =>
                                                                (region 0x11000#64 33500 ⋆
                                                                 region 0x10000#64 16 ⋆
                                                                 region 0x10010#64 24 ⋆
                                                                 region 0x10028#64 32 ⋆
                                                                 bytes 0x10048#64
                                                                   (List.replicate 4024 0)) m15)
                                                              (fun _ _ _ _ => False))
                                                          (fun _ _ _ _ => False))
                                                      (fun _ _ _ _ => False))
                                                  (fun _ _ _ _ => False))
                                              (fun _ _ _ _ => False))
                                          (fun _ _ _ _ => False))
                                      (fun _ _ _ _ => False))
                                  (fun _ _ _ _ => False))
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  let Rgap : Mem 64 → Prop := bytes 0x10048#64 (List.replicate 4024 (0 : UInt8))
  let Ra0 : Mem 64 → Prop := region 0x10000#64 16
  let Rv0 : Mem 64 → Prop := region 0x10010#64 24
  let Rm0 : Mem 64 → Prop := region 0x10028#64 32
  have hpad : Alloc.Spec.initPad 0x11000#64 = 0 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  refine heap_init_alloc_sound (R := Ra0 ⋆ Rv0 ⋆ Rm0 ⋆ Rgap)
    (by rw [hcap33500]; exact cert_init_perm nvContainersMem_split) ?_
  intro h m1 hres
  rcases hres with ⟨_, hbad, _⟩ | ⟨hnz, hheq, _, _, _, hm1⟩
  · rw [hcap33500, hpad] at hbad; unfold Alloc.Spec.heapBytes Alloc.Spec.pageStride at hbad
    have : (0x11000#64 : BitVec 64).toNat = 69632 := rfl; omega
  rw [hcap33500] at hm1
  have hh_val : h = 0x11000#64 := by rw [hheq, hpad]; decide
  refine ⟨hh_val, hnz, ?_⟩
  -- 1. `c0_arena_init`, `c0_arena_mark`, `c0_arena_alloc(64)`, `c0_arena_reset`, `c0_arena_free`
  apply c0_arena_init_sound
  refine ⟨AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ Rv0 ⋆ Rm0 ⋆ Rgap,
    cert_focus_a hm1, fun m2 hm2 => ?_⟩
  have hwf0 : Spec.Arena.Arena.Wf [] (Spec.Arena.arenaClampCap 256#64) AllocMap.empty :=
    ⟨⟨by unfold Spec.Arena.arenaMinCap Spec.Arena.arenaClampCap; decide,
      by unfold Spec.Arena.arenaMaxAlloc; decide, by decide⟩,
     ⟨(fun _ hc => nomatch hc), List.nodup_nil⟩⟩
  apply c0_arena_mark_sound
  refine ⟨[], Spec.Arena.arenaClampCap 256#64, AllocMap.empty,
    AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ Rv0 ⋆ Rm0 ⋆ Rgap,
    hwf0, hm2, fun mc0 mu0 hmk hemp hrc htk hmc hmu hm3 => ?_⟩
  apply c0_arena_alloc_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty, [], Spec.Arena.arenaClampCap 256#64,
    Rv0 ⋆ Rm0 ⋆ Rgap, hwf0, cert_alloc_pre hm3, fun p1 m4 hres4 => ?_⟩
  rcases hres4 with ⟨_, hfail, _⟩ | ⟨_, hp1_ne, hp1_al, _, chunks1, live1, hwf1, hch, hoth1, hm4⟩
  · exfalso
    rcases hfail with hbig | ⟨_, _, _, hoom⟩
    · unfold Spec.Arena.arenaMaxAlloc at hbig; have : (64#64 : BitVec 64).toNat = 64 := rfl; omega
    · have hsz : (32 + max (Spec.Arena.arenaClampCap 256#64).toNat
          (Spec.Arena.arenaAlignUp 64#64).toNat) ≤ 2048 := by decide
      exact not_mayOom_small_empty hsz hoom
  rcases hch with ⟨_, _, _, _, hnil, _⟩ |
      ⟨blk1, acap1, _, rfl, hp1_eq, rfl⟩
  · cases hnil
  refine ⟨hp1_ne, hp1_al, ?_⟩
  have hmk1 : Spec.Arena.MarkValid
      [{ ptr := blk1, used := (Spec.Arena.arenaAlignUp 64#64).toNat,
         cap := max (Spec.Arena.arenaClampCap 256#64).toNat (Spec.Arena.arenaAlignUp 64#64).toNat,
         allocCap := acap1, pad := 0#64 }] mc0 mu0 := by
    rw [hmc, hmu]; exact Or.inl ⟨rfl, rfl⟩
  have he1 : Spec.Arena.AfterMarkMem
      [{ ptr := blk1, used := (Spec.Arena.arenaAlignUp 64#64).toNat,
         cap := max (Spec.Arena.arenaClampCap 256#64).toNat (Spec.Arena.arenaAlignUp 64#64).toNat,
         allocCap := acap1, pad := 0#64 }] mc0 mu0 =
      (region (blk1 + 32#64) (Spec.Arena.arenaAlignUp 64#64).toNat ⋆ emp) := by
    have hne : blk1 ≠ 0#64 := (hwf1.2.1 _ List.mem_cons_self).1.1
    rcases hmk with ⟨rfl, rfl⟩ | ⟨_, c, _, hmem, _⟩
    · dsimp only [Spec.Arena.AfterMarkMem, Spec.Arena.dropUntilMark]
      rw [ite_eq_right hne]; rfl
    · have hlen := congrArg List.length hmem; simp at hlen
  apply c0_arena_reset_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty.insert blk1 acap1, _, Spec.Arena.arenaClampCap 256#64,
    Rv0 ⋆ Rm0 ⋆ Rgap, hwf1, hmk1, ?_, fun m5 hm5 => ?_⟩
  · rw [he1, ← hp1_eq]; exact cert_arena_rst hm4
  rcases hm5 with ⟨hwf_r, hoth_r, hm5'⟩
  have hpop_eq : Spec.Arena.takeUntilMark mc0
      [{ ptr := blk1, used := (Spec.Arena.arenaAlignUp 64#64).toNat,
         cap := max (Spec.Arena.arenaClampCap 256#64).toNat (Spec.Arena.arenaAlignUp 64#64).toNat,
         allocCap := acap1, pad := 0#64 }] =
      [{ ptr := blk1, used := (Spec.Arena.arenaAlignUp 64#64).toNat,
         cap := max (Spec.Arena.arenaClampCap 256#64).toNat (Spec.Arena.arenaAlignUp 64#64).toNat,
         allocCap := acap1, pad := 0#64 }] := by
    have hne : blk1 ≠ 0#64 := (hwf1.2.1 _ List.mem_cons_self).1.1
    rcases hmk with ⟨rfl, rfl⟩ | ⟨_, c, _, hmem, _⟩
    · dsimp only [Spec.Arena.takeUntilMark]; rw [ite_eq_right hne]
    · have hlen := congrArg List.length hmem; simp at hlen
  have hlive_emp5 : Spec.Arena.eraseChunks (AllocMap.empty.insert blk1 acap1)
      (Spec.Arena.takeUntilMark mc0
        [{ ptr := blk1, used := (Spec.Arena.arenaAlignUp 64#64).toNat,
           cap := max (Spec.Arena.arenaClampCap 256#64).toNat
             (Spec.Arena.arenaAlignUp 64#64).toNat,
           allocCap := acap1, pad := 0#64 }]) = AllocMap.empty := by
    rw [hpop_eq]; dsimp only [Spec.Arena.eraseChunks]; funext q; by_cases hqb : q = blk1
    · subst hqb; exact AllocMap.erase_self _ q
    · rw [AllocMap.erase_ne _ hqb, AllocMap.insert_ne _ hqb]
  have hrst_nil : Spec.Arena.resetChunks
      [{ ptr := blk1, used := (Spec.Arena.arenaAlignUp 64#64).toNat,
         cap := max (Spec.Arena.arenaClampCap 256#64).toNat (Spec.Arena.arenaAlignUp 64#64).toNat,
         allocCap := acap1, pad := 0#64 }] mc0 mu0 = [] := by
    have hne : blk1 ≠ 0#64 := (hwf1.2.1 _ List.mem_cons_self).1.1
    rcases hmk with ⟨rfl, rfl⟩ | ⟨_, c, _, hmem, _⟩
    · dsimp only [Spec.Arena.resetChunks, Spec.Arena.dropUntilMark]; rw [ite_eq_right hne]
    · have hlen := congrArg List.length hmem; simp at hlen
  rw [hlive_emp5, hrst_nil] at hwf_r hm5'
  apply c0_arena_free_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty, [], Spec.Arena.arenaClampCap 256#64,
    Rv0 ⋆ Rm0 ⋆ Rgap, hwf_r, ?_, fun m6 hm6 => ?_⟩
  · dsimp only [Spec.Arena.AfterMarkMem]
    exact cert_free_pre hm5'
  dsimp only [Spec.Arena.eraseChunks] at hm6
  rcases hm6 with ⟨_, hm6'⟩
  have hm6_mid : (Spec.Arena.Arena.At 0x10000#64 [] (Spec.Arena.arenaClampCap 256#64) ⋆
      (AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ (Rv0 ⋆ Rm0 ⋆ Rgap))) m6 :=
    cert_rot2 hm6'
  have hm6_ra : (AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ Ra0 ⋆ Rv0 ⋆ Rm0 ⋆ Rgap) m6 := by
    have hreg : ∀ m, Spec.Arena.Arena.At 0x10000#64 [] (Spec.Arena.arenaClampCap 256#64) m →
        Ra0 m := fun _ ha => by
      dsimp only [Spec.Arena.Arena.At, Spec.Arena.chunksOwnMem] at ha
      rw [sep_emp] at ha
      exact ⟨_, rfl, ha.symm⟩
    exact cert_assoc5_a (cert_unrot2 (sep_mono hreg hm6_mid))
  -- 2. `c0_vec_init(0)`, `c0_vec_push(42)`, `c0_vec_get(0)`, `c0_vec_free`
  apply c0_vec_init_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty, Ra0 ⋆ Rm0 ⋆ Rgap,
    cert_unrot2 (cert_focus_v hm6_ra),
    fun ok1 m7 hres7 => ?_⟩
  rcases hres7 with ⟨rfl, hfail7, _⟩ | ⟨rfl, _, buf7, bcap7, live7, hwf7, h7, _, hm7⟩
  · exfalso
    rcases hfail7 with hbig | ⟨hpos, _⟩
    · unfold Spec.Vec.vecMaxCap at hbig; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    · have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  rw [ite_eq_left rfl] at h7
  rcases h7 with ⟨rfl, rfl, rfl⟩
  have h0to : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [h0to] at hwf7 hm7
  refine ⟨rfl, ?_⟩
  apply c0_vec_push_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty, 0#64, 0, 0, [], Ra0 ⋆ Rm0 ⋆ Rgap,
    hwf7, hm7, fun ok2 m8 hres8 => ?_⟩
  rcases hres8 with ⟨rfl, hfail8, _⟩ | ⟨rfl, buf8, cap8, bcap8, live8, hwf8, hoth8, hm8⟩
  · exfalso
    rcases hfail8 with hbig | ⟨_, _, newCap, _, _, hle, hoom⟩
    · unfold Spec.Vec.vecMaxCap at hbig; simp at hbig
    · simp at hle; exact not_mayOom_small_empty (by omega : newCap * 8 ≤ 2048) hoom
  have hvmem8 : Spec.Vec.Vec.MemWf buf8 cap8 bcap8 [42#64] := hwf8.1
  dsimp only [List.nil_append] at hm8
  refine ⟨rfl, ?_⟩
  apply c0_vec_get_sound
  refine ⟨buf8, cap8, bcap8, [42#64], AllocHeapInv h 0x11000#64 33500 live8 ⋆ Ra0 ⋆ Rm0 ⋆ Rgap,
    hvmem8, cert_get_pre hm8, ?_⟩
  dsimp only
  have hgt0 : (0#64 : BitVec 64).toNat < ([42#64] : List (BitVec 64)).length := by decide
  rw [dite_eq_left hgt0]
  refine ⟨rfl, rfl, ?_⟩
  have hlive8_0 : live8 0#64 = none :=
    allocHeapInv_sep_liveAt_zero (cert_assoc_r hm8)
  apply c0_vec_free_sound
  refine ⟨0x11000#64, 33500, live8, buf8, cap8, bcap8, [42#64], Ra0 ⋆ Rm0 ⋆ Rgap,
    hwf8, hm8, fun m10 hm10 => ?_⟩
  rcases hm10 with ⟨_, hm10'⟩
  have hbuf8_nz : buf8 ≠ 0#64 := fun heq => by
    unfold Spec.Vec.Vec.MemWf at hvmem8; rw [ite_eq_left heq] at hvmem8; cases hvmem8.2.2.2.2
  have hlive10 : (if buf8 = 0#64 then live8 else live8.erase buf8) = AllocMap.empty := by
    rw [ite_eq_right hbuf8_nz]; funext q
    by_cases hqb : q = buf8
    · subst hqb; exact AllocMap.erase_self _ q
    · by_cases hq0 : q = 0#64
      · subst hq0; rw [AllocMap.erase_ne _ hqb]; exact hlive8_0
      · rw [AllocMap.erase_ne _ hqb, hoth8 q hq0 hqb]
  rw [hlive10] at hm10'
  have hm10_mid : (Spec.Vec.Vec.At 0x10010#64 0#64 0 0 [] ⋆
      (AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ (Ra0 ⋆ Rm0 ⋆ Rgap))) m10 :=
    cert_rot2 hm10'
  have hm10_rv : (AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ Ra0 ⋆ Rv0 ⋆ Rm0 ⋆ Rgap) m10 := by
    have hreg : ∀ m, Spec.Vec.Vec.At 0x10010#64 0#64 0 0 [] m → Rv0 m := fun _ hv => by
      dsimp only [Spec.Vec.Vec.At] at hv; simp only [↓reduceIte, sep_emp] at hv
      exact ⟨_, rfl, hv.symm⟩
    have h0 := sep_mono hreg hm10_mid
    rw [← sep_assoc (AllocHeapInv _ _ _ _), ← sep_assoc (AllocHeapInv _ _ _ _)] at h0
    exact cert_unfocus_v h0
  -- 3. `c0_map_init(0)`, `c0_map_put(7, 99)`, `c0_map_get(7)`, `c0_map_del(7)`, `c0_map_free`
  apply c0_map_init_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty, Ra0 ⋆ Rv0 ⋆ Rgap,
    cert_unrot2 (cert_focus_m hm10_rv),
    fun ok4 m11 hres11 => ?_⟩
  rcases hres11 with ⟨rfl, hfail11, _⟩ |
      ⟨rfl, tbl11, cap11, bcap11, slots11, live11, hwf11, h11, _, hm11⟩
  · exfalso
    rcases hfail11 with hbig | ⟨hpos, _⟩
    · unfold Spec.HashMap.mapMaxCap at hbig; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    · have : (0#64 : BitVec 64).toNat = 0 := rfl; omega
  rw [ite_eq_left rfl] at h11
  rcases h11 with ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨rfl, ?_⟩
  apply c0_map_put_sound
  refine ⟨0x11000#64, 33500, AllocMap.empty, 0#64, 0, 0, 0, 0, [],
    Spec.HashMap.mapEmptyModel, Ra0 ⋆ Rv0 ⋆ Rgap, hwf11, hm11,
    fun ok5 m12 hres12 => ?_⟩
  rcases hres12 with ⟨rfl, hfail12, _⟩ |
      ⟨rfl, tbl12, len12, used12, cap12, bcap12, slots12, live12, hwf12, hoth12, hm12⟩
  · exfalso
    rcases hfail12 with ⟨hbig, _⟩ | hbig | ⟨rcap, _, _, _, _, hle, hoom⟩
    · unfold Spec.HashMap.mapMaxCap at hbig; omega
    · unfold Spec.HashMap.mapMaxCap at hbig; omega
    · rw [ite_eq_left rfl] at hle
      exact not_mayOom_small_empty (by omega : rcap * 24 ≤ 2048) hoom
  have hmm12 : Spec.HashMap.HashMap.MemWf tbl12 len12 used12 cap12 bcap12 slots12
      (Spec.HashMap.mapPutModel Spec.HashMap.mapEmptyModel 7#64 99#64) := hwf12.1
  have htbl12_nz : tbl12 ≠ 0#64 := fun heq => by
    unfold Spec.HashMap.HashMap.MemWf at hmm12; rw [ite_eq_left heq] at hmm12
    have hm7 := congrFun hmm12.2.2.2.2.2 7#64
    simp [Spec.HashMap.mapPutModel, Spec.HashMap.mapEmptyModel] at hm7
  refine ⟨rfl, ?_⟩
  apply c0_map_get_sound
  refine ⟨tbl12, len12, used12, cap12, bcap12, slots12,
    Spec.HashMap.mapPutModel Spec.HashMap.mapEmptyModel 7#64 99#64,
    AllocHeapInv h 0x11000#64 33500 live12 ⋆ Ra0 ⋆ Rv0 ⋆ Rgap,
    hmm12, cert_get_pre hm12, ?_⟩
  have hget12 :
      Spec.HashMap.mapPutModel Spec.HashMap.mapEmptyModel 7#64 99#64 7#64 = some 99#64 := by
    simp [Spec.HashMap.mapPutModel]
  rw [hget12]; dsimp only
  refine ⟨rfl, rfl, ?_⟩
  apply c0_map_del_sound
  refine ⟨tbl12, len12, used12, cap12, bcap12, slots12,
    Spec.HashMap.mapPutModel Spec.HashMap.mapEmptyModel 7#64 99#64,
    AllocHeapInv h 0x11000#64 33500 live12 ⋆ Ra0 ⋆ Rv0 ⋆ Rgap,
    hmm12, cert_get_pre hm12, fun len14 slots14 m14 _ hmw14 hm14 => ?_⟩
  dsimp only [hget12, Option.isSome]
  refine ⟨rfl, ?_⟩
  have hwf14 : Spec.HashMap.HashMap.Wf tbl12 len14 used12 cap12 bcap12 slots14
      (Spec.HashMap.mapDelModel
        (Spec.HashMap.mapPutModel Spec.HashMap.mapEmptyModel 7#64 99#64) 7#64) live12 :=
    ⟨hmw14, hwf12.2⟩
  have hm14_top : (AllocHeapInv h 0x11000#64 33500 live12 ⋆
      Spec.HashMap.HashMap.At 0x10028#64 tbl12 len14 used12 cap12 bcap12 slots14 ⋆
      (Ra0 ⋆ Rv0 ⋆ Rgap)) m14 :=
    cert_unrot2 (by simpa only [sep_assoc] using hm14)
  have hlive12_0 : live12 0#64 = none :=
    allocHeapInv_sep_liveAt_zero (cert_assoc_r hm14_top)
  apply c0_map_free_sound
  refine ⟨0x11000#64, 33500, live12, tbl12, len14, used12, cap12, bcap12, slots14,
    Spec.HashMap.mapDelModel
      (Spec.HashMap.mapPutModel Spec.HashMap.mapEmptyModel 7#64 99#64) 7#64,
    Ra0 ⋆ Rv0 ⋆ Rgap, hwf14, hm14_top, fun m15 hm15 => ?_⟩
  rcases hm15 with ⟨_, hm15'⟩
  have hlive15 : (if tbl12 = 0#64 then live12 else live12.erase tbl12) = AllocMap.empty := by
    rw [ite_eq_right htbl12_nz]; funext q
    by_cases hqt : q = tbl12
    · subst hqt; exact AllocMap.erase_self _ q
    · by_cases hq0 : q = 0#64
      · subst hq0; rw [AllocMap.erase_ne _ hqt]; exact hlive12_0
      · rw [AllocMap.erase_ne _ hqt, hoth12 q hq0 hqt]
  rw [hlive15] at hm15'
  have hm15_mid : (Spec.HashMap.HashMap.At 0x10028#64 0#64 0 0 0 0 [] ⋆
      (AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆ (Ra0 ⋆ Rv0 ⋆ Rgap))) m15 :=
    cert_rot2 hm15'
  have hm15_h : (AllocHeapInv h 0x11000#64 33500 AllocMap.empty ⋆
      (Ra0 ⋆ Rv0 ⋆ Rm0 ⋆ Rgap)) m15 := by
    have hreg : ∀ m, Spec.HashMap.HashMap.At 0x10028#64 0#64 0 0 0 0 [] m → Rm0 m := fun _ hm => by
      dsimp only [Spec.HashMap.HashMap.At] at hm; simp only [↓reduceIte, sep_emp] at hm
      exact ⟨_, rfl, hm.symm⟩
    have h0 := sep_mono hreg hm15_mid
    rw [← sep_assoc (AllocHeapInv _ _ _ _), ← sep_assoc (AllocHeapInv _ _ _ _)] at h0
    exact cert_unfocus_m h0
  have hdest : ∀ m, AllocHeapInv h 0x11000#64 33500 AllocMap.empty m →
      region 0x11000#64 33500 m := fun _ hx => AllocHeapInv.destroy hx
  exact cert_assoc5_l (sep_mono hdest hm15_h)

/-! ## 5. Strict `<= std3` Axiom Guards -/

#assert_std3 c0ArenaSpecs_sigs
#assert_std3 c0ArenaMod_allFns_wf
#assert_std3 c0ArenaCert
#assert_std3 c0ArenaMod_moduleOk
#assert_std3 c0VecSpecs_sigs
#assert_std3 c0VecMod_allFns_wf
#assert_std3 c0VecCert
#assert_std3 c0VecMod_moduleOk
#assert_std3 c0HashMapSpecs_sigs
#assert_std3 c0HashMapMod_allFns_wf
#assert_std3 c0HashMapCert
#assert_std3 c0HashMapMod_moduleOk
#assert_std3 c0ContainersOnlySpecs_sigs
#assert_std3 c0ContainersSpecs_sigs
#assert_std3 c0ContainersOnlyCert
#assert_std3 c0ContainersCert
#assert_std3 c0ContainersMod_checkAcyclicTrie
#assert_std3 c0ContainersMod_allFns_wf
#assert_std3 c0ContainersEnv_sat
#assert_std3 c0ContainersMod_moduleOk
#assert_std3 c0ContainersMod_fn_sound
#assert_std3 c0_arena_init_sound
#assert_std3 c0_arena_alloc_sound
#assert_std3 c0_arena_mark_sound
#assert_std3 c0_arena_reset_sound
#assert_std3 c0_arena_free_sound
#assert_std3 c0_vec_init_sound
#assert_std3 c0_vec_free_sound
#assert_std3 c0_vec_reserve_sound
#assert_std3 c0_vec_push_sound
#assert_std3 c0_vec_pop_sound
#assert_std3 c0_vec_get_sound
#assert_std3 c0_vec_set_sound
#assert_std3 c0_map_hash_sound
#assert_std3 c0_map_insert_fresh_sound
#assert_std3 c0_map_rehash_sound
#assert_std3 c0_map_init_sound
#assert_std3 c0_map_free_sound
#assert_std3 c0_map_get_sound
#assert_std3 c0_map_del_sound
#assert_std3 c0_map_put_sound
#assert_std3 nv_containers_lifecycle

end

end LeanQbe.T.Std.Containers.Proofs.Cert
