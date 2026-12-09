/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Std.Alloc.Src.PageBuddy
public import LeanQbe.T.Std.Alloc.Spec.Buddy
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Std.Alloc.Proofs.Lib.Dyadic
import LeanQbe.T.Std.Alloc.Proofs.Buddy.c0_buddy_push
import LeanQbe.T.Std.Alloc.Proofs.Buddy.c0_buddy_unlink
import LeanQbe.T.Std.Alloc.Proofs.Buddy.c0_buddy_alloc
import LeanQbe.T.Std.Alloc.Proofs.Buddy.c0_buddy_free
import LeanQbe.T.Std.Alloc.Proofs.Buddy.c0_buddy_free_range
import LeanQbe.T.Std.Alloc.Proofs.Buddy.c0_heap_init
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation

/-!
# Phase 1a Page-Buddy Module Certificate & Concrete Non-Vacuity (`Proofs/BuddyCert.lean`)

Assembles the closed whole-module certificate for `c0BuddyMod` (6 acyclic C0 functions, `0` externs,
`0` exits, `XPost := fun _ _ _ _ => False`, `<= std3`):
- `c0BuddyCert : SegCert [] c0BuddyMod.fns Spec.Buddy.specs`
- `c0BuddyEnv`, `c0BuddyEnv_sat`, `c0BuddyMod_allFns_wf`, `c0BuddyMod_moduleOk`
- Closed `<fn>_sound` theorems for all 6 Phase 1a functions
- Public `c0_buddy_free_large_sound` corollary for freeing any live `PAGE_LARGE` block
- Concrete `Mem 64` non-vacuity (`nv_buddy_lifecycle_nonzero`: `init -> alloc (0, 2, 0) -> free
  out-of-order (2, 0, 0) -> coalesce back to single order-3 block [0] -> HeapInv.destroy`, AND
  `nv_buddy_base0_safety`: `pool_base = 0#64 -> h = 16#64 ≠ 0#64 -> alloc -> free -> destroy`)
- `#assert_std3` guards on every exported certificate and non-vacuity theorem.
-/

set_option autoImplicit false

namespace LeanQbe.T.Std.Alloc.Proofs.BuddyCert

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Std.Alloc.Src.PageBuddy
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Buddy
open LeanQbe.T.Std.Alloc.Proofs.Lib
open LeanQbe.T.Std.Alloc.Proofs.Buddy

/-! ## 1. Segment Certificate & Closed `ModuleOk` -/

/-- Canonical segment certificate for `c0BuddyMod` (`6` functions, `deps = []`). -/
public theorem c0BuddyCert : SegCert [] c0BuddyMod.fns Spec.Buddy.specs := by
  intro Γ _hDeps hOwn
  have hPush := has_c0_buddy_push hOwn
  have hUnlink := has_c0_buddy_unlink hOwn
  have hFree := has_c0_buddy_free hOwn
  have hFreeRange := has_c0_buddy_free_range hOwn
  simp only [TableImpl, c0BuddyMod, c0_buddy_fns, Spec.Buddy.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_buddy_push_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_buddy_unlink_wp Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_buddy_alloc_wp Γ hPush hUnlink⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_buddy_free_wp Γ hPush hUnlink⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_buddy_free_range_wp Γ hFree⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, c0_heap_init_wp Γ hFreeRange⟩

/-- Canonical closed specification environment for `c0BuddyMod`. -/
public abbrev c0BuddyEnv : Env := Env.ofTable Spec.Buddy.specs

/-- `c0BuddyEnv` satisfies every row of `Spec.Buddy.specs`. -/
public theorem c0BuddyEnv_sat : c0BuddyEnv.Sat Spec.Buddy.specs :=
  Env.Sat.ofTable_self Spec.Buddy.specs_nodup

/-- Every function in `c0BuddyMod` is well-formed. -/
public theorem c0BuddyMod_allFns_wf : AllFns Fn.Wf c0BuddyMod.fns := by
  simp only [AllFns, c0BuddyMod, c0_buddy_fns]
  exact ⟨c0BuddyMod_wf _ (by simp [c0BuddyMod, c0_buddy_fns]),
    c0BuddyMod_wf _ (by simp [c0BuddyMod, c0_buddy_fns]),
    c0BuddyMod_wf _ (by simp [c0BuddyMod, c0_buddy_fns]),
    c0BuddyMod_wf _ (by simp [c0BuddyMod, c0_buddy_fns]),
    c0BuddyMod_wf _ (by simp [c0BuddyMod, c0_buddy_fns]),
    c0BuddyMod_wf _ (by simp [c0BuddyMod, c0_buddy_fns]), trivial⟩

/-- Table implementation witness for `c0BuddyMod` under `c0BuddyEnv`. -/
public theorem c0BuddyMod_tableImpl : TableImpl c0BuddyEnv c0BuddyMod.fns Spec.Buddy.specs :=
  c0BuddyCert c0BuddyEnv (Env.Sat.nil c0BuddyEnv) c0BuddyEnv_sat

/-- Whole-module soundness proof for `c0BuddyMod` under canonical `c0BuddyEnv`. -/
public theorem c0BuddyMod_moduleOk : ModuleOk c0BuddyEnv c0BuddyMod :=
  ModuleOk.ofCanonicalSigs c0BuddyMod_checkAcyclic c0BuddyMod_allFns_wf specs_sigs
    (fun Γ hOwn => c0BuddyCert Γ (Env.Sat.nil Γ) hOwn)

/-- Per-function soundness lookup for any function in `c0BuddyMod` under `c0BuddyEnv`. -/
public theorem c0BuddyMod_fn_sound {fn : Fn} (hfn : fn ∈ c0BuddyMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hspec : c0BuddyEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp c0BuddyEnv fn.body xs m Q X :=
  Env.ofTable_sound (Module.fns_namesNodup_of_checkAcyclic c0BuddyMod_checkAcyclic)
    c0BuddyMod_tableImpl fn hfn xs m Q X hspec

/-! ## 2. Closed Per-Function Soundness Theorems -/

public theorem c0_buddy_push_sound :
    ∀ xs m Q X, c0BuddyPushSpec xs m Q X → Func.wp c0BuddyEnv c0_buddy_push.body xs m Q X :=
  c0_buddy_push_wp c0BuddyEnv

public theorem c0_buddy_unlink_sound :
    ∀ xs m Q X, c0BuddyUnlinkSpec xs m Q X → Func.wp c0BuddyEnv c0_buddy_unlink.body xs m Q X :=
  c0_buddy_unlink_wp c0BuddyEnv

public theorem c0_buddy_alloc_sound :
    ∀ xs m Q X, c0BuddyAllocSpec xs m Q X → Func.wp c0BuddyEnv c0_buddy_alloc.body xs m Q X :=
  c0_buddy_alloc_wp c0BuddyEnv (has_c0_buddy_push c0BuddyEnv_sat)
    (has_c0_buddy_unlink c0BuddyEnv_sat)

public theorem c0_buddy_free_sound :
    ∀ xs m Q X, c0BuddyFreeSpec xs m Q X → Func.wp c0BuddyEnv c0_buddy_free.body xs m Q X :=
  c0_buddy_free_wp c0BuddyEnv (has_c0_buddy_push c0BuddyEnv_sat)
    (has_c0_buddy_unlink c0BuddyEnv_sat)

public theorem c0_buddy_free_range_sound :
    ∀ xs m Q X, c0BuddyFreeRangeSpec xs m Q X →
      Func.wp c0BuddyEnv c0_buddy_free_range.body xs m Q X :=
  c0_buddy_free_range_wp c0BuddyEnv (has_c0_buddy_free c0BuddyEnv_sat)

public theorem c0_heap_init_sound :
    ∀ xs m Q X, c0HeapInitSpec xs m Q X → Func.wp c0BuddyEnv c0_heap_init.body xs m Q X :=
  c0_heap_init_wp c0BuddyEnv (has_c0_buddy_free_range c0BuddyEnv_sat)

/-! ## 3. Live-Large Release Helper & Pigeonhole Alloc Guarantees -/

private theorem slabStride_le_2048 (sc : Nat) : slabStride sc ≤ 2048 := by
  by_cases h : sc < 23
  · exact (by decide : ∀ c : Fin 23, slabStride c.val ≤ 2048) ⟨sc, h⟩
  · rw [show sc = (sc - 23) + 23 by omega]; exact show 16 ≤ 2048 by decide

/-- Any `pidx < st.numPages` with `st.liveAt (st.pageAddr pidx) = some ((1 <<< ord) * pageSize)`
must be a `pageLarge` descriptor of exact span `1 <<< ord`. -/
private theorem large_meta_of_liveAt {st : HeapState} {h poolBase : BitVec 64} {poolCap ord : Nat}
    (hwf : st.Wf h poolBase poolCap) {pidx : Nat} (hp : pidx < st.numPages)
    (hlive : st.liveAt (st.pageAddr pidx) = some ((1 <<< ord) * pageSize)) :
    (st.pages.getD pidx default).state = pageLarge ∧
    (st.pages.getD pidx default).run_pages.toNat = 1 <<< ord := by
  have hlay := hwf.1
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpa := layoutWf_pageAddr_toNat hlay (Nat.le_of_lt hp)
  have hde := layoutWf_dataEnd_toNat hlay
  have hpos : 0 < 1 <<< ord := by rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos ord
  unfold HeapState.liveAt at hlive
  have hrange : st.dataBase.toNat ≤ (st.pageAddr pidx).toNat ∧
      (st.pageAddr pidx).toNat < st.dataEnd.toNat := by
    rw [hpa, hde]; unfold pageSize; omega
  rw [ite_eq_left hrange] at hlive
  dsimp only at hlive
  have hoff : (st.pageAddr pidx).toNat - st.dataBase.toNat = pidx * 4096 := by
    rw [hpa]; unfold pageSize; omega
  have hidx_eq : ((st.pageAddr pidx).toNat - st.dataBase.toNat) >>> pageShift = pidx := by
    rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
  have hpo_eq : ((st.pageAddr pidx).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
    rw [hoff]; unfold pageMask
    have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hp' : pidx < st.pages.length := by omega
  rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem hp', ← getD_eq_getElem_pm st.pages hp'] at hlive
  dsimp only at hlive
  by_cases hlg : (st.pages.getD pidx default).state = pageLarge
  · rw [ite_eq_left ⟨hlg, rfl⟩] at hlive
    have heq := Option.some.inj hlive
    exact ⟨hlg, by unfold pageSize at heq; omega⟩
  · have hnot : ¬ ((st.pages.getD pidx default).state = pageLarge ∧ 0 = 0) := fun h => hlg h.1
    rw [ite_eq_right hnot] at hlive
    by_cases hsl : (st.pages.getD pidx default).state = pageSlab
    · rw [ite_eq_left hsl] at hlive
      split at hlive
      · have heq := Option.some.inj hlive
        have hle := slabStride_le_2048 (st.pages.getD pidx default).sc_or_ord.toNat
        unfold pageSize at heq; omega
      · nomatch hlive
    · rw [ite_eq_right hsl] at hlive; nomatch hlive

/-- Right-to-left sum bound: total `pageFree` + `pageLarge` spans never exceed `pages.length`. -/
private theorem free_plus_large_le_length {pages : List C0PageMeta} (hbw : PagesBlockWf pages)
    {pidx : Nat} (hp : pidx < pages.length) (hlg : (pages.getD pidx default).state = pageLarge) :
    freePagesCount pages + (pages.getD pidx default).run_pages.toNat ≤ pages.length := by
  let w : C0PageMeta → Nat := fun pm =>
    if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat
    else if pm.state = pageLarge then pm.run_pages.toNat
    else 0
  have hw_int : ∀ pm : C0PageMeta, pm.state = pageInterior → w pm = 0 := fun pm hi => by
    dsimp only [w]
    rw [ite_eq_right (by rw [hi]; decide), ite_eq_right (by rw [hi]; decide)]
  have hdrop_skip : ∀ (i k : Nat), i < k → k ≤ pages.length →
      (∀ j, i < j → j < k → (pages.getD j default).state = pageInterior) →
      ∀ hi : i < pages.length,
      ((pages.drop i).map w).sum = w (pages.getD i default) + ((pages.drop k).map w).sum := by
    intro i k hik hkle hint hi
    have hstep : ∀ d, i + 1 + d ≤ k →
        ((pages.drop (i + 1)).map w).sum =
          ((pages.drop (i + 1 + d)).map w).sum := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hlt_j : i + 1 + d < pages.length := by omega
        have hdrop_eq : pages.drop (i + 1 + d) =
            pages[i + 1 + d]'hlt_j :: pages.drop (i + 1 + d + 1) :=
          List.drop_eq_getElem_cons hlt_j
        have h_int : (pages[i + 1 + d]'hlt_j).state = pageInterior := by
          rw [← getD_eq_getElem_pm pages hlt_j]; exact hint (i + 1 + d) (by omega) (by omega)
        rw [ih (by omega), hdrop_eq, List.map_cons, List.sum_cons, hw_int _ h_int, Nat.zero_add]
        have : i + 1 + (d + 1) = i + 1 + d + 1 := by omega
        rw [this]
    have hd_eq := hstep (k - (i + 1)) (by omega)
    have hidx : i + 1 + (k - (i + 1)) = k := by omega
    rw [hidx] at hd_eq
    rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
      ← getD_eq_getElem_pm pages hi, hd_eq]
  have hbound_drop : ∀ d, d ≤ pages.length →
      ((pages.drop (pages.length - d)).map w).sum ≤ d := by
    intro d
    refine Nat.strongRecOn d ?_
    intro d ih hdle
    cases d with
    | zero => simp
    | succ d' =>
      let i := pages.length - (d' + 1)
      have hi : i < pages.length := by omega
      have hbw_i := hbw i hi
      by_cases hfr : (pages.getD i default).state = pageFree
      · have hfb := hbw_i.2.1 hfr
        have hsp_pos : 0 < 1 <<< (pages.getD i default).sc_or_ord.toNat := by
          rw [shiftLeft_one_eq_pow]; exact Nat.two_pow_pos _
        let sp := 1 <<< (pages.getD i default).sc_or_ord.toNat
        have hskip := hdrop_skip i (i + sp) (by omega) hfb.2.2.1 hfb.2.2.2 hi
        have hwi : w (pages.getD i default) = sp := by dsimp only [w]; rw [ite_eq_left hfr]
        have hrec := ih (pages.length - (i + sp)) (by omega) (by omega)
        have hidx : pages.length - (pages.length - (i + sp)) = i + sp := by omega
        rw [hidx] at hrec
        change ((pages.drop i).map w).sum ≤ d' + 1
        rw [hskip, hwi]; omega
      · by_cases hlg_i : (pages.getD i default).state = pageLarge
        · have hlb := hbw_i.2.2.1 hlg_i
          let sp := (pages.getD i default).run_pages.toNat
          have hskip := hdrop_skip i (i + sp) (by omega) hlb.2.1 hlb.2.2 hi
          have hwi : w (pages.getD i default) = sp := by
            dsimp only [w]; rw [ite_eq_right hfr, ite_eq_left hlg_i]
          have hrec := ih (pages.length - (i + sp)) (by omega) (by omega)
          have hidx : pages.length - (pages.length - (i + sp)) = i + sp := by omega
          rw [hidx] at hrec
          change ((pages.drop i).map w).sum ≤ d' + 1
          rw [hskip, hwi]; omega
        · have hwi : w (pages.getD i default) = 0 := by
            dsimp only [w]; rw [ite_eq_right hfr, ite_eq_right hlg_i]
          have hrec := ih d' (by omega) (by omega)
          have hidx : pages.length - d' = i + 1 := by omega
          rw [hidx] at hrec
          change ((pages.drop i).map w).sum ≤ d' + 1
          rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons,
            ← getD_eq_getElem_pm pages hi, hwi, Nat.zero_add]
          omega
  have htot := hbound_drop pages.length (Nat.le_refl _)
  rw [Nat.sub_self, List.drop_zero] at htot
  have hle_sum : ∀ (xs : List C0PageMeta),
      (xs.map fun pm => if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum ≤
        (xs.map w).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : (if x.state = pageFree then 1 <<< x.sc_or_ord.toNat else 0) ≤ w x := by
        dsimp only [w]; split <;> omega
      omega
  have hsplit : pages = pages.take pidx ++ [pages[pidx]'hp] ++ pages.drop (pidx + 1) := by
    have h1 := List.take_append_drop pidx pages
    rw [List.drop_eq_getElem_cons hp] at h1
    rw [List.append_assoc]; exact h1.symm
  have hnf_p : (pages[pidx]'hp).state ≠ pageFree := by
    rw [← getD_eq_getElem_pm pages hp, hlg]; decide
  have hw_p : w (pages[pidx]'hp) = (pages.getD pidx default).run_pages.toNat := by
    rw [← getD_eq_getElem_pm pages hp]; dsimp only [w]
    rw [ite_eq_right (by rw [hlg]; decide), ite_eq_left hlg]
  have hfc_eq : freePagesCount pages =
      ((pages.take pidx).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum +
      ((pages.drop (pidx + 1)).map fun pm =>
        if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum := by
    unfold freePagesCount
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ite_eq_right hnf_p, Nat.add_zero]
  have htot_eq : (pages.map w).sum =
      ((pages.take pidx).map w).sum + (pages.getD pidx default).run_pages.toNat +
      ((pages.drop (pidx + 1)).map w).sum := by
    conv => lhs; rw [hsplit]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hw_p]
  have h1 := hle_sum (pages.take pidx)
  have h2 := hle_sum (pages.drop (pidx + 1))
  omega

/-- Freeing any live `PAGE_LARGE` block `(pidx, ord)` restores `Wf` and erases `pageAddr pidx`. -/
public theorem c0_buddy_free_large_sound {h poolBase : BitVec 64} {poolCap : Nat}
    {st : HeapState} {pidx ord : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post []} {X : XPost}
    (hwf : st.Wf h poolBase poolCap)
    (hord : ord.toNat < numOrders)
    (halign : pidx.toNat % (1 <<< ord.toNat) = 0)
    (hp : pidx.toNat < st.numPages)
    (hlive : st.liveAt (st.pageAddr pidx.toNat) = some ((1 <<< ord.toNat) * pageSize))
    (hm : (heapMem st ⋆ region (st.pageAddr pidx.toNat) ((1 <<< ord.toNat) * pageSize) ⋆ R) m)
    (hQ : ∀ st' m',
      st'.Wf h poolBase poolCap →
      st'.SameLayout st →
      st'.hdr.free_pages.toNat = st.hdr.free_pages.toNat + (1 <<< ord.toNat) →
      st'.liveAt = st.liveAt.erase (st.pageAddr pidx.toNat) →
      (heapMem st' ⋆ R) m' →
      Q () m') :
    Func.wp c0BuddyEnv c0_buddy_free.body (h, pidx, ord, ()) m Q X := by
  have hlay := hwf.1
  have hbm := hwf.2.1
  have hbw := hbm.1
  have hcov := hwf.2.2.1
  have hnob := hwf.2.2.2.1
  have hfp := hwf.2.2.2.2
  have hplen : st.pages.length = st.numPages := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_len : pidx.toNat < st.pages.length := by omega
  have ⟨hlg, hrp⟩ := large_meta_of_liveAt hwf hp hlive
  have hbound : pidx.toNat + (1 <<< ord.toNat) ≤ st.numPages := by
    have := ((hbw pidx.toNat hp_len).2.2.1 hlg).2.1; omega
  let pm0 := st.pages.getD pidx.toNat default
  let pmInt : C0PageMeta := { pm0 with state := pageInterior, sc_or_ord := 0#8, run_pages := 0#32 }
  let pages0 := st.pages.set pidx.toNat pmInt
  have ⟨_, hclr⟩ := PagesBlockWf.clear_block hbw hp_len pmInt rfl
  have hunc0 : RangeUnclaimed pages0 pidx.toNat (1 <<< ord.toNat) :=
    hclr (1 <<< ord.toNat) (Or.inr ⟨hlg, hrp.symm⟩)
  have hcov0 : CoveredOutside pages0
      (fun j => False ∨ (pidx.toNat ≤ j ∧ j < pidx.toNat + (1 <<< ord.toNat))) := by
    intro j hj
    rw [List.length_set] at hj
    by_cases hin : pidx.toNat ≤ j ∧ j < pidx.toNat + (1 <<< ord.toNat)
    · exact Or.inl (Or.inr hin)
    · right
      obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j hj).elim False.elim id
      have hne : i ≠ pidx.toNat := by
        intro heq; subst heq
        unfold blockSpan at hispan
        have hnf : (st.pages.getD pidx.toNat default).state ≠ pageFree := by rw [hlg]; decide
        rw [ite_eq_right hnf, ite_eq_left hlg, hrp] at hispan
        exact hin ⟨hile, hispan⟩
      refine ⟨i, hile, by rw [List.length_set]; exact hilt, ?_, ?_⟩
      · rw [getD_set_ne_pm st.pages hne pmInt]; exact hine
      · rw [getD_set_ne_pm st.pages hne pmInt]; exact hispan
  have hfp_le : st.hdr.free_pages.toNat + (1 <<< ord.toNat) ≤ st.numPages := by
    have hle := free_plus_large_le_length hbw hp_len hlg
    rw [hfp, ← hrp, ← hplen]; exact hle
  exact c0_buddy_free_sound (h, pidx, ord, ()) m Q X
    ⟨poolBase, poolCap, st, fun _ => False, R, hlay, hbm, hnob, hfp, hord, halign, hbound, hfp_le,
      Or.inr ⟨hlg, hrp⟩, hunc0, hcov0, hm,
      fun st' m' hlay' hbm' hnob' hsame' hfp_add' hfp_cnt' hcov' _ hlive' hm' =>
        hQ st' m' ⟨hlay', hbm', hcov', hnob', hfp_cnt'⟩ hsame' hfp_add' hlive' hm'⟩

/-! ## 4. Concrete Non-Vacuity Helpers (`8`-Page Heap, `poolCap = 33500`) -/

/-- Concrete 33,500-byte raw contiguous buffer at `poolBase` (`numPages = 8 = 2^3`). -/
@[expose] public def nvRawMem (poolBase : BitVec 64) : Mem 64 :=
  (List.replicate 33500 (0 : UInt8)).At poolBase

public theorem nvRawMem_region (poolBase : BitVec 64) :
    region poolBase 33500 (nvRawMem poolBase) :=
  ⟨List.replicate 33500 0, List.length_replicate, rfl⟩

/-- Whenever `0 < st.hdr.free_pages.toNat`, some buddy list `k ≥ 0` is non-empty. -/
private theorem exists_buddy_of_free_pos {st : HeapState} {h poolBase : BitVec 64} {poolCap : Nat}
    (hwf : st.Wf h poolBase poolCap) (hpos : 0 < st.hdr.free_pages.toNat) :
    ∃ k : Fin 24, st.buddyLists k ≠ [] := by
  have hfp := hwf.2.2.2.2
  rw [hfp] at hpos
  suffices hex : ∃ i, i < st.pages.length ∧ (st.pages.getD i default).state = pageFree by
    obtain ⟨i, hi, hif⟩ := hex
    have ho := ((hwf.2.1.1 i hi).2.1 hif).1
    have hmem : i ∈ st.buddyLists ⟨_, ho⟩ :=
      ((hwf.2.1.2.1 ⟨_, ho⟩).2.2.2 i).mpr ⟨hi, hif, rfl⟩
    exact ⟨⟨_, ho⟩, fun hnil => by rw [hnil] at hmem; nomatch hmem⟩
  have haux : ∀ (xs : List C0PageMeta),
      0 < (xs.map fun pm => if pm.state = pageFree then 1 <<< pm.sc_or_ord.toNat else 0).sum →
      ∃ i, i < xs.length ∧ (xs.getD i default).state = pageFree := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hs
      simp only [List.map_cons, List.sum_cons] at hs
      by_cases hxf : x.state = pageFree
      · exact ⟨0, by simp, by simpa using hxf⟩
      · rw [ite_eq_right hxf, Nat.zero_add] at hs
        obtain ⟨i, hi, hif⟩ := ih hs
        exact ⟨i + 1, by simp; omega, by simpa using hif⟩
  exact haux st.pages hpos

/-- Pigeonhole coalescing lemma for 8-page heap after 1 order-0 allocation: the untouched 4-page
dyadic half (`[0..3]` or `[4..7]`) must be a free block of order `≥ 2` (by `NoFreeBuddies`). -/
private theorem exists_ord2_after_one_page {st : HeapState} {h poolBase : BitVec 64}
    {poolCap p1 : Nat} (hwf : st.Wf h poolBase poolCap) (hnp : st.numPages = 8) (hp1 : p1 < 8)
    (hlive : st.liveAt = AllocMap.empty.insert (st.pageAddr p1) pageSize) :
    ∃ k : Fin 24, 2 ≤ k.val ∧ st.buddyLists k ≠ [] := by
  have hlay := hwf.1
  have hbm := hwf.2.1
  have hbw := hbm.1
  have hcov := hwf.2.2.1
  have hnob := hwf.2.2.2.1
  have hplen : st.pages.length = 8 := by rw [hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnp]
  have hde := layoutWf_dataEnd_toNat hlay
  have hnonlive_ne : ∀ i, i < 8 → i ≠ p1 →
      (st.pages.getD i default).state ≠ pageLarge ∧
      (st.pages.getD i default).state ≠ pageSlab := by
    intro i hi hne
    have hpa := layoutWf_pageAddr_toNat hlay (pidx := i) (by omega)
    have hne_addr : st.pageAddr i ≠ st.pageAddr p1 := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [hpa, layoutWf_pageAddr_toNat hlay (pidx := p1) (by omega)] at h1
      unfold pageSize at h1; omega
    constructor
    · intro hlg
      have hval : st.liveAt (st.pageAddr i) = none := by
        rw [hlive, AllocMap.insert_ne _ hne_addr]; rfl
      unfold HeapState.liveAt at hval
      have hrange : st.dataBase.toNat ≤ (st.pageAddr i).toNat ∧
          (st.pageAddr i).toNat < st.dataEnd.toNat := by
        rw [hpa, hde]; unfold pageSize; omega
      rw [ite_eq_left hrange] at hval; dsimp only at hval
      have hoff : (st.pageAddr i).toNat - st.dataBase.toNat = i * 4096 := by
        rw [hpa]; unfold pageSize; omega
      have hidx_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) >>> pageShift = i := by
        rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
      have hpo_eq : ((st.pageAddr i).toNat - st.dataBase.toNat) &&& pageMask = 0 := by
        rw [hoff]; unfold pageMask
        have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
      rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : i < st.pages.length),
        ← getD_eq_getElem_pm st.pages (by omega)] at hval
      dsimp only at hval
      rw [ite_eq_left ⟨hlg, rfl⟩] at hval
      nomatch hval
    · intro hsl
      have hslWf := (hbw i (by omega)).2.2.2 hsl
      rcases hslWf with ⟨hsc, _, ⟨s, hs_lt, hs_false⟩, _⟩
      -- Any slab page yields `some (slabStride sc)` where `slabStride sc ≤ 2048 ≠ 4096`.
      have hstr_le := slabStride_le_2048 (st.pages.getD i default).sc_or_ord.toNat
      have hstr_pos : 0 < slabStride (st.pages.getD i default).sc_or_ord.toNat := by
        have : ∀ sc : Fin 23, 0 < slabStride sc.val := by decide
        exact this ⟨_, hsc⟩
      have hstr_fit : slabCount (st.pages.getD i default).sc_or_ord.toNat *
          slabStride (st.pages.getD i default).sc_or_ord.toNat ≤ 4096 := by
        have : ∀ sc : Fin 23, slabCount sc.val * slabStride sc.val ≤ 4096 := by decide
        exact this ⟨_, hsc⟩
      let sc := (st.pages.getD i default).sc_or_ord.toNat
      let stride := slabStride sc
      have hpo_lt : s * stride < 4096 := by
        have h1 : (s + 1) * stride ≤ slabCount sc * stride := Nat.mul_le_mul_right stride hs_lt
        rw [Nat.succ_mul] at h1
        change s * stride + stride ≤ slabCount sc * stride at h1
        have h2 : slabCount sc * stride ≤ 4096 := hstr_fit
        have h3 : 0 < stride := hstr_pos
        omega
      let p : BitVec 64 := st.dataBase + BitVec.ofNat 64 (i * 4096 + s * stride)
      have hp_toNat : p.toNat = st.dataBase.toNat + i * 4096 + s * stride := by
        have hdb := layoutWf_dataBase_toNat hlay
        have hhdr := layoutWf_hdrAddr_toNat hlay
        have htot := layoutWf_total_le_cap hlay
        have hcap := hlay.2.2.1
        dsimp only [p]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold heapBytes metaBytes pageSize pageStride at *
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have hval : st.liveAt p = some stride := by
        unfold HeapState.liveAt
        have hrange : st.dataBase.toNat ≤ p.toNat ∧ p.toNat < st.dataEnd.toNat := by
          rw [hp_toNat, hde]; unfold pageSize; omega
        rw [ite_eq_left hrange]; dsimp only
        have hoff : p.toNat - st.dataBase.toNat = i * 4096 + s * stride := by omega
        have hidx_eq : (p.toNat - st.dataBase.toNat) >>> pageShift = i := by
          rw [hoff, Nat.shiftRight_eq_div_pow]; unfold pageShift; omega
        have hpo_eq : (p.toNat - st.dataBase.toNat) &&& pageMask = s * stride := by
          rw [hoff]; unfold pageMask
          have : (4095 : Nat) = 2 ^ 12 - 1 := rfl
          rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
        rw [hidx_eq, hpo_eq, List.getElem?_eq_getElem (by omega : i < st.pages.length),
          ← getD_eq_getElem_pm st.pages (by omega)]
        dsimp only
        have hmod0 : (s * stride) % slabStride sc = 0 := Nat.mul_mod_left s (slabStride sc)
        have hdiv_eq : (s * stride) / slabStride sc = s := Nat.mul_div_cancel s hstr_pos
        have hsf : (st.pages.getD i default).isSlotFree s = false := hs_false
        have hsc_eq : (st.pages.getD i default).sc_or_ord.toNat = sc := rfl
        have hs_lt' : s < slabCount sc := hs_lt
        simp only [hsl, show pageSlab ≠ pageLarge by decide, false_and, ↓reduceIte, hsc_eq,
          hmod0, hdiv_eq, hs_lt', hsf, Bool.not_false, and_self]
        rfl
      rw [hlive] at hval
      unfold AllocMap.insert AllocMap.empty at hval
      split at hval
      · have heq := Option.some.inj hval
        have hle : stride ≤ 2048 := hstr_le
        unfold pageSize at heq; omega
      · nomatch hval
  -- Pick the untouched 4-page half `base ∈ {0, 4}` not containing `p1`!
  let base := if p1 < 4 then 4 else 0
  have hbase_al : base = 0 ∨ base = 4 := by dsimp only [base]; split <;> simp
  have hp1_not_in : ¬ (base ≤ p1 ∧ p1 < base + 4) := by dsimp only [base]; split <;> omega
  -- If `p1 < 8`, `p1` itself has `run_pages = 1` (since `liveAt (pageAddr p1) = some 4096`).
  have hp1_span1 : ∀ j, base ≤ j → j < base + 4 →
      ∃ i, i ≤ j ∧ i < 8 ∧ (st.pages.getD i default).state = pageFree ∧
        j < i + (1 <<< (st.pages.getD i default).sc_or_ord.toNat) := by
    intro j hj1 hj2
    obtain ⟨i, hile, hilt, hine, hispan⟩ := (hcov j (by omega)).elim False.elim id
    rw [hplen] at hilt
    have hif : (st.pages.getD i default).state = pageFree := by
      by_cases hip1 : i = p1
      · subst hip1
        have hpa_p1 : st.liveAt (st.pageAddr i) = some ((1 <<< 0) * pageSize) := by
          rw [hlive, AllocMap.insert_self]; rfl
        have ⟨hlg, hrp⟩ := large_meta_of_liveAt hwf (by omega) hpa_p1
        unfold blockSpan at hispan
        have hnf : (st.pages.getD i default).state ≠ pageFree := by rw [hlg]; decide
        rw [ite_eq_right hnf, ite_eq_left hlg, hrp] at hispan
        omega
      · have ⟨hnl, hns⟩ := hnonlive_ne i hilt hip1
        have hle := (hbw i (by omega)).1
        unfold pageInterior pageFree pageLarge pageSlab at *; bv_omega
    unfold blockSpan at hispan; rw [ite_eq_left hif] at hispan
    exact ⟨i, hile, hilt, hif, hispan⟩
  -- Suppose for contradiction that NO buddy list `k ≥ 2` is non-empty!
  exact Classical.byContradiction fun hno2 => by
    have hord_le1 : ∀ i, i < 8 → (st.pages.getD i default).state = pageFree →
        (st.pages.getD i default).sc_or_ord.toNat ≤ 1 := by
      intro i hi hif
      have ho := ((hbw i (by omega)).2.1 hif).1
      exact Classical.byContradiction fun hgt => by
        have hmem : i ∈ st.buddyLists ⟨_, ho⟩ :=
          ((hbm.2.1 ⟨_, ho⟩).2.2.2 i).mpr ⟨by omega, hif, rfl⟩
        exact hno2 ⟨⟨_, ho⟩, by dsimp only; omega, fun hnil => by rw [hnil] at hmem; nomatch hmem⟩
    -- Every free block covering `j ∈ [base, base+4)` has order ≤ 1 and starts in `[base, base+4)`.
    have hfree_ord1 : ∀ (a : Nat), (a = base ∨ a = base + 2) →
        (st.pages.getD a default).state = pageFree ∧
        (st.pages.getD a default).sc_or_ord.toNat = 1 := by
      intro a ha
      obtain ⟨i0, hi0_le, hi0_lt, hi0_f, hi0_sp⟩ := hp1_span1 a (by omega) (by omega)
      have ho0 := hord_le1 i0 hi0_lt hi0_f
      have hal0 := ((hbw i0 (by omega)).2.1 hi0_f).2.1
      have hsh0 : 1 <<< 0 = 1 := rfl
      have hsh1 : 1 <<< 1 = 2 := rfl
      have hi0_eq : i0 = a := by
        have : (st.pages.getD i0 default).sc_or_ord.toNat = 0 ∨
               (st.pages.getD i0 default).sc_or_ord.toNat = 1 := by omega
        rcases this with h0 | h1
        · rw [h0, hsh0] at hi0_sp; omega
        · rw [h1, hsh1] at hi0_sp hal0
          have ha_even : a % 2 = 0 := by
            rcases hbase_al with hb | hb <;> rcases ha with rfl | rfl <;> omega
          omega
      subst i0
      by_cases h1 : (st.pages.getD a default).sc_or_ord.toNat = 1
      · exact ⟨hi0_f, h1⟩
      · have h0 : (st.pages.getD a default).sc_or_ord.toNat = 0 := by omega
        obtain ⟨i1, hi1_le, hi1_lt, hi1_f, hi1_sp⟩ := hp1_span1 (a + 1) (by omega) (by omega)
        have ho1 := hord_le1 i1 hi1_lt hi1_f
        have hal1 := ((hbw i1 (by omega)).2.1 hi1_f).2.1
        have : (st.pages.getD i1 default).sc_or_ord.toNat = 0 ∨
               (st.pages.getD i1 default).sc_or_ord.toNat = 1 := by omega
        rcases this with ho1_0 | ho1_1
        · rw [ho1_0, hsh0] at hi1_sp
          have hi1_eq : i1 = a + 1 := by omega
          subst i1
          have hnb := hnob a (by omega) hi0_f (by rw [h0]; unfold numOrders; decide)
          have hxor : a ^^^ (1 <<< 0) = a + 1 := by
            rcases hbase_al with hb | hb <;> rcases ha with rfl | rfl <;> rw [hb] <;> decide
          rw [h0, hxor] at hnb
          exact False.elim (hnb (by omega) ⟨hi1_f, ho1_0⟩)
        · rw [ho1_1, hsh1] at hi1_sp hal1
          have ha_even : a % 2 = 0 := by
            rcases hbase_al with hb | hb <;> rcases ha with rfl | rfl <;> omega
          have hi1_eq : i1 = a := by omega
          subst i1; omega
    have ⟨hf0, ho0⟩ := hfree_ord1 base (Or.inl rfl)
    have ⟨hf2, ho2⟩ := hfree_ord1 (base + 2) (Or.inr rfl)
    have hnb := hnob base (by omega) hf0 (by rw [ho0]; unfold numOrders; decide)
    have hxor : base ^^^ (1 <<< 1) = base + 2 := by
      rcases hbase_al with hb | hb <;> rw [hb] <;> decide
    rw [ho0, hxor] at hnb
    exact hnb (by omega) ⟨hf2, ho2⟩

/-! ## 5. Concrete Non-Vacuity Theorems (`XPost := fun _ _ _ _ => False`) -/

/-- Full concrete Phase 1a lifecycle non-vacuity (`poolBase = 0x10000#64`, `poolCap = 33500`,
`numPages = 8 = 2^3`, `XPost := False`):
`init -> alloc order 0 -> alloc order 2 -> alloc order 0 -> free out-of-order (2, 0, 0) ->
coalesce back to 100% free single order-3 block [0] -> HeapInv.destroy` recovering raw
`region 0x10000#64 33500`. -/
public theorem nv_buddy_lifecycle_nonzero :
    Func.wp c0BuddyEnv c0_heap_init.body (0x10000#64, 33500#64, ()) (nvRawMem 0x10000#64)
      (fun (h, ()) m1 =>
        h = 0x10000#64 ∧ h ≠ 0#64 ∧
        Func.wp c0BuddyEnv c0_buddy_alloc.body (h, 0#32, ()) m1
          (fun (p1, ()) m2 =>
            p1 ≠ nilPage ∧
            Func.wp c0BuddyEnv c0_buddy_alloc.body (h, 2#32, ()) m2
              (fun (p2, ()) m3 =>
                p2 ≠ nilPage ∧
                Func.wp c0BuddyEnv c0_buddy_alloc.body (h, 0#32, ()) m3
                  (fun (p3, ()) m4 =>
                    p3 ≠ nilPage ∧
                    Func.wp c0BuddyEnv c0_buddy_free.body (h, p2, 2#32, ()) m4
                      (fun () m5 =>
                        Func.wp c0BuddyEnv c0_buddy_free.body (h, p1, 0#32, ()) m5
                          (fun () m6 =>
                            Func.wp c0BuddyEnv c0_buddy_free.body (h, p3, 0#32, ()) m6
                              (fun () m7 =>
                                (∃ stF : HeapState,
                                  stF.Wf h 0x10000#64 33500 ∧
                                  stF.liveAt = AllocMap.empty ∧
                                  stF.hdr.free_pages.toNat = 8 ∧
                                  stF.buddyLists ⟨3, by decide⟩ = [0] ∧
                                  heapMem stF m7) ∧
                                region 0x10000#64 33500 m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have hpad : initPad 0x10000#64 = 0 := by decide
  have hnp : calcNumPages 0x10000#64 33500 = 8 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  apply c0_heap_init_sound
  refine ⟨emp, by rw [hcap33500, sep_emp]; exact nvRawMem_region 0x10000#64, ?_⟩
  intro h m1 hres
  rcases hres with ⟨_, hbad, _⟩ | ⟨st0, hnz, hheq, _, _, _, hwf0, hlive0, hfp0, hm1⟩
  · rw [hcap33500, hpad] at hbad
    unfold heapBytes pageStride at hbad
    have : (0x10000#64 : BitVec 64).toNat = 65536 := rfl
    omega
  rw [hcap33500] at hwf0
  have hh_val : h = 0x10000#64 := by rw [hheq, hpad]; decide
  have hnp0 : st0.numPages = 8 := by rw [hwf0.1.2.2.2.2.2.2.2.1, hnp]
  refine ⟨hh_val, hnz, ?_⟩
  -- Step 1: `alloc` order 0 -> `p1`
  apply c0_buddy_alloc_sound
  refine ⟨0x10000#64, 33500, st0, emp, hwf0, hm1, ?_⟩
  intro p1 m2 hres1
  rcases hres1 with ⟨_, hfail1, _⟩ |
      ⟨st1, hp1_ne, _, hp1_lt, hp1_al, _, hwf1, hsame1, hfp1, _, _, _, hp1_none, hlive1, hm2⟩
  · exfalso
    rcases hfail1 with h24 | hall
    · unfold numOrders at h24; simp at h24
    · obtain ⟨k, hkne⟩ := exists_buddy_of_free_pos hwf0 (by rw [hfp0, hnp0]; omega)
      exact hkne (hall k (Nat.zero_le _))
  have hnp1 : st1.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame1).2.2.2.2.2.2.2.2.2.2.1]; exact hnp0
  have hpa1 : st1.pageAddr p1.toNat = st0.pageAddr p1.toNat := by
    unfold HeapState.pageAddr HeapState.dataBase; rw [(sameLayout_symm hsame1).2.2.2.2.2.1]
  have hlive1' : st1.liveAt = AllocMap.empty.insert (st1.pageAddr p1.toNat) pageSize := by
    rw [hlive1, hlive0, hpa1]; rfl
  refine ⟨hp1_ne, ?_⟩
  -- Step 2: `alloc` order 2 -> `p2`
  apply c0_buddy_alloc_sound
  refine ⟨0x10000#64, 33500, st1, region (st0.pageAddr p1.toNat) pageSize ⋆ emp, hwf1,
    sep_cast hm2 (by
      rw [show (1 <<< (0#32 : BitVec 32).toNat) * pageSize = pageSize from Nat.one_mul _,
        sep_assoc]), ?_⟩
  intro p2 m3 hres2
  rcases hres2 with ⟨_, hfail2, _⟩ |
      ⟨st2, hp2_ne, _, hp2_lt, hp2_al, _, hwf2, hsame2, hfp2, _, _, _, hp2_none, hlive2, hm3⟩
  · exfalso
    rcases hfail2 with h24 | hall
    · unfold numOrders at h24; simp at h24
    · obtain ⟨k, hk2, hkne⟩ := exists_ord2_after_one_page hwf1 hnp1 (by omega) hlive1'
      exact hkne (hall k hk2)
  have hnp2 : st2.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame2).2.2.2.2.2.2.2.2.2.2.1]; exact hnp1
  have hfp2_val : st2.hdr.free_pages.toNat = 3 := by
    have : (1 <<< (2#32 : BitVec 32).toNat) = 4 := rfl
    have : (1 <<< (0#32 : BitVec 32).toNat) = 1 := rfl
    omega
  refine ⟨hp2_ne, ?_⟩
  -- Step 3: `alloc` order 0 -> `p3`
  apply c0_buddy_alloc_sound
  refine ⟨0x10000#64, 33500, st2,
    region (st1.pageAddr p2.toNat) (4 * pageSize) ⋆ region (st0.pageAddr p1.toNat) pageSize ⋆ emp,
    hwf2, sep_cast hm3 (by
      rw [show (1 <<< (2#32 : BitVec 32).toNat) = 4 from rfl]; ac_rfl), ?_⟩
  intro p3 m4 hres3
  rcases hres3 with ⟨_, hfail3, _⟩ |
      ⟨st3, hp3_ne, _, hp3_lt, hp3_al, _, hwf3, hsame3, hfp3, _, _, _, hp3_none, hlive3, hm4⟩
  · exfalso
    rcases hfail3 with h24 | hall
    · unfold numOrders at h24; simp at h24
    · obtain ⟨k, hkne⟩ := exists_buddy_of_free_pos hwf2 (by omega)
      exact hkne (hall k (Nat.zero_le _))
  have hnp3 : st3.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame3).2.2.2.2.2.2.2.2.2.2.1]; exact hnp2
  have hdb21 : st2.dataBase = st1.dataBase := (sameLayout_symm hsame2).2.2.2.2.2.1
  have hdb32 : st3.dataBase = st2.dataBase := (sameLayout_symm hsame3).2.2.2.2.2.1
  have hdb10 : st1.dataBase = st0.dataBase := (sameLayout_symm hsame1).2.2.2.2.2.1
  have hp2_ne_p3 : st2.pageAddr p3.toNat ≠ st1.pageAddr p2.toNat := by
    intro heq
    rw [heq, hlive2, AllocMap.insert_self] at hp3_none; nomatch hp3_none
  have hp1_ne_p3 : st2.pageAddr p3.toNat ≠ st0.pageAddr p1.toNat := by
    intro heq
    rw [heq, hlive2, AllocMap.insert_ne _ (by rwa [← heq]), hlive1, AllocMap.insert_self]
      at hp3_none
    nomatch hp3_none
  have hp1_ne_p2 : st1.pageAddr p2.toNat ≠ st0.pageAddr p1.toNat := by
    intro heq; rw [heq, hlive1, AllocMap.insert_self] at hp2_none; nomatch hp2_none
  refine ⟨hp3_ne, ?_⟩
  -- Step 4 (out-of-order): `free` `p2` (order 2) FIRST!
  have hpa3_p2 : st3.pageAddr p2.toNat = st1.pageAddr p2.toNat := by
    unfold HeapState.pageAddr; rw [hdb32, hdb21]
  have hlive3_p2 :
      st3.liveAt (st3.pageAddr p2.toNat) = some ((1 <<< (2#32 : BitVec 32).toNat) * pageSize) := by
    rw [hpa3_p2, hlive3, AllocMap.insert_ne _ (Ne.symm hp2_ne_p3), hlive2, AllocMap.insert_self]
  refine c0_buddy_free_large_sound
    (R := region (st2.pageAddr p3.toNat) pageSize ⋆ region (st0.pageAddr p1.toNat) pageSize ⋆ emp)
    hwf3 (by unfold numOrders; decide) hp2_al (by omega) hlive3_p2
    (sep_cast hm4 (by
      rw [hpa3_p2, show (1 <<< (2#32 : BitVec 32).toNat) = 4 from rfl,
        show (1 <<< (0#32 : BitVec 32).toNat) = 1 from rfl, Nat.one_mul]
      ac_rfl)) ?_
  intro st4 m5 hwf4 hsame4 _ hlive4 hm5
  have hnp4 : st4.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame4).2.2.2.2.2.2.2.2.2.2.1]; exact hnp3
  have hdb43 : st4.dataBase = st3.dataBase := (sameLayout_symm hsame4).2.2.2.2.2.1
  -- Step 5 (out-of-order): `free` `p1` (order 0) SECOND!
  have hpa4_p1 : st4.pageAddr p1.toNat = st0.pageAddr p1.toNat := by
    unfold HeapState.pageAddr; rw [hdb43, hdb32, hdb21, hdb10]
  have hlive4_p1 :
      st4.liveAt (st4.pageAddr p1.toNat) = some ((1 <<< (0#32 : BitVec 32).toNat) * pageSize) := by
    rw [hpa4_p1, hlive4, hpa3_p2, AllocMap.erase_ne _ (Ne.symm hp1_ne_p2),
      hlive3, AllocMap.insert_ne _ (Ne.symm hp1_ne_p3),
      hlive2, AllocMap.insert_ne _ (Ne.symm hp1_ne_p2), hlive1, AllocMap.insert_self]
  refine c0_buddy_free_large_sound
    (R := region (st2.pageAddr p3.toNat) pageSize ⋆ emp)
    hwf4 (by unfold numOrders; decide) hp1_al (by omega) hlive4_p1
    (sep_cast hm5 (by
      rw [hpa4_p1, show (1 <<< (0#32 : BitVec 32).toNat) = 1 from rfl, Nat.one_mul]; ac_rfl)) ?_
  intro st5 m6 hwf5 hsame5 _ hlive5 hm6
  have hnp5 : st5.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame5).2.2.2.2.2.2.2.2.2.2.1]; exact hnp4
  have hdb54 : st5.dataBase = st4.dataBase := (sameLayout_symm hsame5).2.2.2.2.2.1
  -- Step 6 (out-of-order): `free` `p3` (order 0) THIRD!
  have hpa5_p3 : st5.pageAddr p3.toNat = st2.pageAddr p3.toNat := by
    unfold HeapState.pageAddr; rw [hdb54, hdb43, hdb32]
  have hlive5_p3 :
      st5.liveAt (st5.pageAddr p3.toNat) = some ((1 <<< (0#32 : BitVec 32).toNat) * pageSize) := by
    rw [hpa5_p3, hlive5, hpa4_p1, AllocMap.erase_ne _ hp1_ne_p3,
      hlive4, hpa3_p2, AllocMap.erase_ne _ hp2_ne_p3, hlive3, AllocMap.insert_self]
  refine c0_buddy_free_large_sound (R := emp)
    hwf5 (by unfold numOrders; decide) hp3_al (by omega) hlive5_p3
    (sep_cast hm6 (by
      rw [hpa5_p3, show (1 <<< (0#32 : BitVec 32).toNat) = 1 from rfl, Nat.one_mul]; ac_rfl)) ?_
  intro st6 m7 hwf6 hsame6 _ hlive6 hm7
  have hnp6 : st6.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame6).2.2.2.2.2.2.2.2.2.2.1]; exact hnp5
  have hlive6_empty : st6.liveAt = AllocMap.empty := by
    funext q
    rw [hlive6, hpa5_p3, hlive5, hpa4_p1, hlive4, hpa3_p2, hlive3, hlive2, hlive1, hlive0]
    by_cases hq3 : q = st2.pageAddr p3.toNat
    · subst hq3; simp [AllocMap.empty]
    · rw [AllocMap.erase_ne _ hq3]
      by_cases hq1 : q = st0.pageAddr p1.toNat
      · subst hq1; simp [AllocMap.empty]
      · rw [AllocMap.erase_ne _ hq1]
        by_cases hq2 : q = st1.pageAddr p2.toNat
        · subst hq2; simp [AllocMap.empty]
        · simp [hq3, hq2, hq1, AllocMap.empty]
  have ⟨hfp6_8, hbl6_3⟩ := coalesced_single_block_of_pow2 hwf6 hlive6_empty (m := 3)
    (by unfold numOrders; decide) hnp6
  rw [sep_emp] at hm7
  exact ⟨⟨st6, hwf6, hlive6_empty, hfp6_8, hbl6_3, hm7⟩,
    HeapInv.destroy ⟨st6, hwf6, hlive6_empty, hm7⟩⟩

/-- Concrete base-0 (`poolBase = 0#64`) `FastInterp` safety non-vacuity (`XPost := False`):
`c0_heap_init(0, 33500)` returns `h = 16#64 ≠ 0#64` (16B aligned), `c0_buddy_alloc(h, 0)` returns a
block with payload address `p ≥ 336`, `p ≠ 0#64`, `p % 16 = 0`, `c0_buddy_free` coalesces back to
100% free (`free_pages = 8 ∧ buddyLists 3 = [0]`), and `HeapInv.destroy` recovers raw
`region 0#64 33500`. -/
public theorem nv_buddy_base0_safety :
    Func.wp c0BuddyEnv c0_heap_init.body (0#64, 33500#64, ()) (nvRawMem 0#64)
      (fun (h, ()) m1 =>
        h = 16#64 ∧ h ≠ 0#64 ∧ h.toNat % 16 = 0 ∧
        Func.wp c0BuddyEnv c0_buddy_alloc.body (h, 0#32, ()) m1
          (fun (pidx, ()) m2 =>
            pidx ≠ nilPage ∧
            ∃ (p : BitVec 64),
              336 ≤ p.toNat ∧ p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧
              Func.wp c0BuddyEnv c0_buddy_free.body (h, pidx, 0#32, ()) m2
                (fun () m3 =>
                  (∃ stF : HeapState,
                    stF.Wf h 0#64 33500 ∧
                    stF.liveAt = AllocMap.empty ∧
                    stF.hdr.free_pages.toNat = 8 ∧
                    stF.buddyLists ⟨3, by decide⟩ = [0] ∧
                    heapMem stF m3) ∧
                  region 0#64 33500 m3)
                (fun _ _ _ _ => False))
          (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have hpad : initPad 0#64 = 16 := by decide
  have hnp : calcNumPages 0#64 33500 = 8 := by decide
  have hcap33500 : (33500#64 : BitVec 64).toNat = 33500 := rfl
  apply c0_heap_init_sound
  refine ⟨emp, by rw [hcap33500, sep_emp]; exact nvRawMem_region 0#64, ?_⟩
  intro h m1 hres
  rcases hres with ⟨_, hbad, _⟩ | ⟨st0, hnz, hheq, hal, _, _, hwf0, hlive0, hfp0, hm1⟩
  · rw [hcap33500, hpad] at hbad
    unfold heapBytes pageStride at hbad
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  rw [hcap33500] at hwf0
  have hh_val : h = 16#64 := by rw [hheq, hpad]; decide
  have hnp0 : st0.numPages = 8 := by rw [hwf0.1.2.2.2.2.2.2.2.1, hnp]
  refine ⟨hh_val, hnz, hal, ?_⟩
  apply c0_buddy_alloc_sound
  refine ⟨0#64, 33500, st0, emp, hwf0, hm1, ?_⟩
  intro pidx m2 hres1
  rcases hres1 with ⟨_, hfail1, _⟩ |
      ⟨st1, hp_ne, _, hp_lt, hp_al, _, hwf1, hsame1, _, _, _, _, hp_none, hlive1, hm2⟩
  · exfalso
    rcases hfail1 with h24 | hall
    · unfold numOrders at h24; simp at h24
    · obtain ⟨k, hkne⟩ := exists_buddy_of_free_pos hwf0 (by rw [hfp0, hnp0]; omega)
      exact hkne (hall k (Nat.zero_le _))
  have hnp1 : st1.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame1).2.2.2.2.2.2.2.2.2.2.1]; exact hnp0
  have hpa_eq : st1.pageAddr pidx.toNat = st0.pageAddr pidx.toNat := by
    unfold HeapState.pageAddr HeapState.dataBase; rw [(sameLayout_symm hsame1).2.2.2.2.2.1]
  have h336 : 336 ≤ (st0.pageAddr pidx.toNat).toNat := by
    rw [layoutWf_pageAddr_toNat hwf0.1 (Nat.le_of_lt hp_lt)]
    have := layoutWf_dataBase_ge_336 hwf0.1; omega
  refine ⟨hp_ne, st0.pageAddr pidx.toNat, h336,
    layoutWf_pageAddr_ne_zero hwf0.1 (Nat.le_of_lt hp_lt),
    layoutWf_pageAddr_align16 hwf0.1 (Nat.le_of_lt hp_lt), ?_⟩
  have hlive1_p : st1.liveAt (st1.pageAddr pidx.toNat) =
      some ((1 <<< (0#32 : BitVec 32).toNat) * pageSize) := by
    rw [hpa_eq, hlive1, AllocMap.insert_self]
  refine c0_buddy_free_large_sound hwf1 (by unfold numOrders; decide) hp_al (by omega) hlive1_p
    (by rw [hpa_eq]; exact hm2) ?_
  intro st2 m3 hwf2 hsame2 _ hlive2 hm3
  have hnp2 : st2.numPages = 8 := by
    unfold HeapState.numPages; rw [(sameLayout_symm hsame2).2.2.2.2.2.2.2.2.2.2.1]; exact hnp1
  have hlive2_empty : st2.liveAt = AllocMap.empty := by
    rw [hlive2, hpa_eq, hlive1, AllocMap.erase_insert_of_none hp_none, hlive0]
  have ⟨hfp2_8, hbl2_3⟩ := coalesced_single_block_of_pow2 hwf2 hlive2_empty (m := 3)
    (by unfold numOrders; decide) hnp2
  rw [sep_emp] at hm3
  exact ⟨⟨st2, hwf2, hlive2_empty, hfp2_8, hbl2_3, hm3⟩,
    HeapInv.destroy ⟨st2, hwf2, hlive2_empty, hm3⟩⟩

/-! ## 6. Strict `<= std3` Axiom Guards -/

#assert_std3 c0BuddyMod_moduleOk
#assert_std3 c0_heap_init_sound
#assert_std3 c0_buddy_alloc_sound
#assert_std3 c0_buddy_free_sound
#assert_std3 c0_buddy_free_range_sound
#assert_std3 c0_buddy_free_large_sound
#assert_std3 HeapInv.destroy
#assert_std3 coalesced_single_block_of_pow2
#assert_std3 nv_buddy_lifecycle_nonzero
#assert_std3 nv_buddy_base0_safety

end LeanQbe.T.Std.Alloc.Proofs.BuddyCert
