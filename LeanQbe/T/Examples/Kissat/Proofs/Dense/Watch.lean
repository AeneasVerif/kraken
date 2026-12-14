/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena

/-!
# Watch Slice & Mode-Indexed Watch Helpers (`Proofs.Dense.Watch`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 3. Watch Slice & Mode-Indexed Watch Helpers -/

public theorem watchSliceOk_mono {F F' : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F)) (hcv : cv ≤ cv')
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hw : ∀ j < rem, wstk'[p + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F' cv' al' ar' wstk' lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne (by omega)
      (CNF.entails_clause_trans hF hent) (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @large p rem w0 cref hp1 hp2 hf hlt hcr _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hlt (href _ hcr)
      (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem watchSliceOk_relocate {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @large p rem w0 cref hp1 hp2 hf hlt hcr _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hlt hcr
      (ih (p' := p' + 2) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem watchSliceOk_append_large {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : WatchSliceOk F cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hcr : wstk'[p' + rem + 1]? = some cref)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    WatchSliceOk F cv al ar wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty =>
    exact .large (by simpa using hw0) (by simpa [Nat.add_assoc] using hcr) hfl hlt href .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hn hl he
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))
  | @large p rem w cr hp1 hp2 hf2 hlt2 hcr2 _ ih =>
    refine .large (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf2 hlt2 hcr2
      (ih (p' := p' + 2)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))

public theorem denseWatchSliceOk_toWatchSliceOk {F : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem) :
    WatchSliceOk F cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin hp hf hn hl he _ ih => exact .bin hp hf hn hl he ih
  | occ hp1 hp2 hf _ hlt hcr _ ih => exact .large hp1 hp2 hf hlt hcr ih

public theorem denseWatchesInv_toWatchesInv {F : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)} (h : DenseWatchesInv F cv al wl ar wvec wstk) :
    WatchesInv F cv al wl ar wvec wstk :=
  ⟨h.layout, fun l hl => denseWatchSliceOk_toWatchSliceOk (h.slices l hl)⟩

public theorem denseWatchSliceOk_mono {F F' : List (List Nat)} {cv cv' al al' : Nat}
    {ar ar' wstk wstk' : List (BitVec 32)} {lit p rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F)) (hcv : cv ≤ cv')
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al')
    (hw : ∀ j < rem, wstk'[p + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem) :
    DenseWatchSliceOk F' cv' al' ar' wstk' lit p rem := by
  induction h with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne (by omega)
      (CNF.entails_clause_trans hF hent) (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @occ p rem w0 cref hp1 hp2 hf hge3 hlt hcr _ ih =>
    refine .occ (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hge3 hlt (href _ hcr)
      (ih fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem denseWatchSliceOk_relocate {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem) :
    DenseWatchSliceOk F cv al ar wstk' lit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hp hf hne hlt hent _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hne hlt hent
      (ih (p' := p' + 1) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
  | @occ p rem w0 cref hp1 hp2 hf hge3 hlt hcr _ ih =>
    refine .occ (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf hge3 hlt hcr
      (ih (p' := p' + 2) fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))

public theorem denseWatchSliceOk_append_occ {F : List (List Nat)} {cv al : Nat}
    {ar wstk wstk' : List (BitVec 32)} {lit p p' rem : Nat} {w0 cref : BitVec 32}
    (hw : ∀ j < rem, wstk'[p' + j]? = wstk[p + j]?)
    (h : DenseWatchSliceOk F cv al ar wstk lit p rem)
    (hw0 : wstk'[p' + rem]? = some w0) (hcr : wstk'[p' + rem + 1]? = some cref)
    (hfl : (w0 &&& 0x80000000#32) = 0#32) (hge3 : 3 ≤ w0.toNat) (hlt : cref.toNat < 0x80000000)
    (href : cref.toNat ∈ arenaClauseRefs ar al) :
    DenseWatchSliceOk F cv al ar wstk' lit p' (rem + 2) := by
  induction h generalizing p' with
  | empty =>
    exact .occ (by simpa using hw0) (by simpa [Nat.add_assoc] using hcr) hfl hge3 hlt href .empty
  | @bin p rem w hp hf hn hl he _ ih =>
    refine .bin (by simpa using (hw 0 (by omega)).trans hp) hf hn hl he
      (ih (p' := p' + 1)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 1) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))
  | @occ p rem w cr hp1 hp2 hf2 hge2 hlt2 hcr2 _ ih =>
    refine .occ (by simpa using (hw 0 (by omega)).trans hp1)
      (by simpa [Nat.add_assoc] using (hw 1 (by omega)).trans hp2) hf2 hge2 hlt2 hcr2
      (ih (p' := p' + 2)
        (fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw (j + 2) (by omega))
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcr))

public theorem denseSlice_step_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    1 ≤ rem ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    DenseWatchSliceOk F_cur cv al ar wstk lit (p + 1) (rem - 1) := by
  cases hslice with
  | empty => simp at hpos
  | @bin _ rem' w0' hp' _ _ hlt hent hrest =>
    rw [hp'] at hp; cases hp; exact ⟨by omega, hlt, hent, hrest⟩
  | @occ _ _ _ _ hp' _ hocc =>
    rw [hp'] at hp; cases hp; exact absurd hocc hbin

public theorem denseSlice_step_occ {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (hslice : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) (hpos : 0 < rem)
    (hp : wstk[p]? = some w0) (hocc : (w0 &&& 0x80000000#32) = 0#32) :
    ∃ (cref : BitVec 32),
      2 ≤ rem ∧ wstk[p + 1]? = some cref ∧ 3 ≤ w0.toNat ∧ cref.toNat < 0x80000000 ∧
      cref.toNat ∈ arenaClauseRefs ar al ∧
      DenseWatchSliceOk F_cur cv al ar wstk lit (p + 2) (rem - 2) := by
  cases hslice with
  | empty => simp at hpos
  | @bin _ _ _ hp' hbin =>
    rw [hp'] at hp; cases hp; exact absurd hocc hbin
  | @occ _ rem' w0' cref hp' hp1 _ hsz hlt href hrest =>
    rw [hp'] at hp; cases hp
    exact ⟨cref, by omega, hp1, hsz, hlt, href, hrest⟩

public theorem denseSlice_congr {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p p' rem rem' : Nat}
    (hp : p = p') (hrem : rem = rem')
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    DenseWatchSliceOk F_cur cv al ar wstk lit p' rem' := by
  subst hp hrem; exact h

public theorem modeWatchesInv_layout {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    WatchStackLayout cv wl wvec wstk := by
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h
  · exact h.layout
  · exact h.layout

public theorem modeWatchesInv_with_refs {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar ar' wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk)
    (href : ∀ r ∈ arenaClauseRefs ar al, r ∈ arenaClauseRefs ar' al) :
    ModeWatchesInv F_cur cv al wl dm ar' wvec wstk := by
  have hent : (cnfOfClauses F_cur).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]; exact fun _ h => h
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h ⊢
  · exact ⟨h.layout, fun l hl =>
      watchSliceOk_mono hent (Nat.le_refl _) href (fun _ _ => rfl) (h.slices l hl)⟩
  · exact ⟨h.layout, fun l hl =>
      denseWatchSliceOk_mono hent (Nat.le_refl _) href (fun _ _ => rfl) (h.slices l hl)⟩

public theorem modeWatchesInv_mono {F F' : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (h : ModeWatchesInv F cv al wl dm ar wvec wstk) :
    ModeWatchesInv F' cv al wl dm ar wvec wstk := by
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h ⊢
  · exact ⟨h.layout, fun l hl =>
      watchSliceOk_mono hF (Nat.le_refl _) (fun _ r => r) (fun _ _ => rfl) (h.slices l hl)⟩
  · exact ⟨h.layout, fun l hl =>
      denseWatchSliceOk_mono hF (Nat.le_refl _) (fun _ r => r) (fun _ _ => rfl) (h.slices l hl)⟩

public theorem modeWatchesInv_to_sparse {F_cur : List (List Nat)} {cv al wl : Nat}
    {dm : BitVec 64} {ar wvec wstk : List (BitVec 32)}
    (h : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) :
    ModeWatchesInv F_cur cv al wl 0#64 ar wvec wstk := by
  simp only [ModeWatchesInv, ↓reduceIte]
  by_cases hc : dm = 0#64 <;> simp only [ModeWatchesInv, hc, ↓reduceIte] at h
  · exact h
  · exact denseWatchesInv_toWatchesInv h

public theorem denseWatchLargeOk_markGarb {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hwat : DenseWatchLargeOk h vs) (ag' : BitVec 64) :
    let ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 0x00080000#32)
    DenseWatchLargeOk (h.set_arena_garbage ag') { vs with arena := ar' } := by
  intro ar' hdm l hl
  obtain ⟨hrefs, _, _, _, _⟩ := arenaClausesInv_markGarb halen ha href
  have hcref_wf := ha.refs_wf cref href
  have hlt : cref < vs.arena.length := by omega
  have hdisj : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, r ≠ cref →
      (r + 3 + arenaClauseSize vs.arena r ≤ cref) ∨
      (cref + 3 + arenaClauseSize vs.arena cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · have := arenaScanRefs_disjoint hr href h1; have := (ha.refs_wf r hr).2.2.1; omega
    · have := arenaScanRefs_disjoint href hr h2; have := hcref_wf.2.2.1; omega
  have hgarb_c : ((ar'[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = true := by
    dsimp only [ar']; rw [List.getElem?_set_self hlt, Option.getD_some, bne_iff_ne]
    exact (bv32_or_garb_bits (arenaHdr vs.arena cref)).1
  have ⟨hnd, hall⟩ := hwat hdm l hl
  refine ⟨hnd, fun pr hmem => ?_⟩
  have ⟨h1, h2, h3⟩ := hall pr hmem
  refine ⟨h1, hrefs ▸ h2, fun hoom hng => ?_⟩
  by_cases hrc : pr.2.toNat = cref
  · rw [hrc] at hng; rw [hgarb_c] at hng; cases hng
  · have hne0 : cref ≠ pr.2.toNat := Ne.symm hrc
    have hng0 : ((vs.arena[pr.2.toNat]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      dsimp only [ar'] at hng; rwa [List.getElem?_set_ne hne0] at hng
    have hne3 : cref ≠ pr.2.toNat + 3 := by
      rcases hdisj pr.2.toNat h2 hrc with h1' | h2'
      · have := (ha.refs_wf _ h2).2.1; omega
      · omega
    have hne4 : cref ≠ pr.2.toNat + 4 := by
      rcases hdisj pr.2.toNat h2 hrc with h1' | h2'
      · have := (ha.refs_wf _ h2).2.1; omega
      · omega
    dsimp only [ar']
    rw [List.getElem?_set_ne hne3, List.getElem?_set_ne hne4]
    exact h3 hoom hng0

public theorem denseWatchLargeOk_congr {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk h vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hoom : h'.oom = h.oom)
    (har : vs'.arena = vs.arena) (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  rw [hal, hcv, hoom, har, hwv, hws]
  exact hwat (hdm ▸ hdm') l (hcv ▸ hl)

public theorem denseWatchLargeOk_of_dense_nz {h : FullHdr} {vs : ArrVals}
    (hdm : h.dense_mode ≠ 0#64) : DenseWatchLargeOk h vs :=
  fun hz => absurd hz hdm

public theorem denseWatchLargeOk_of_sublist {h h' : FullHdr} {vs vs' : ArrVals}
    (hwat : DenseWatchLargeOk h vs)
    (hdm : h'.dense_mode = h.dense_mode) (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hoom : h'.oom = h.oom)
    (har : vs'.arena = vs.arena)
    (hsub : ∀ l < 2 * h.cur_vars.toNat,
      (arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))) :
    DenseWatchLargeOk h' vs' := by
  intro hdm' l hl
  have h1 := hwat (hdm ▸ hdm') l (hcv ▸ hl)
  rw [hal, hcv, hoom, har]
  exact ⟨((hsub l (hcv ▸ hl)).map _).nodup h1.1,
    fun pr hmem => h1.2 pr ((hsub l (hcv ▸ hl)).mem hmem)⟩

private theorem arenaWatchLargePairs_succ (wstk : List (BitVec 32)) (p rem : Nat) :
    arenaWatchLargePairs wstk p (rem + 1) =
      if (wstk[p]?.getD 0#32 &&& 0x80000000#32) = 0#32 then
        match rem with
        | 0 => []
        | rem' + 1 =>
          (wstk[p]?.getD 0#32, wstk[p + 1]?.getD 0#32) :: arenaWatchLargePairs wstk (p + 2) rem'
      else arenaWatchLargePairs wstk (p + 1) rem := by cases rem <;> rfl

public theorem arenaWatchLargePairs_congr_slice {w1 w2 : List (BitVec 32)} :
    ∀ {rem p1 p2 : Nat}, (∀ j < rem, w1[p1 + j]? = w2[p2 + j]?) →
      arenaWatchLargePairs w1 p1 rem = arenaWatchLargePairs w2 p2 rem
  | 0, _, _, _ => rfl
  | r + 1, p1, p2, heq => by
    have h0 : w1[p1]?.getD 0#32 = w2[p2]?.getD 0#32 := by
      have := heq 0 (by omega); simp only [Nat.add_zero] at this; rw [this]
    rw [arenaWatchLargePairs_succ, arenaWatchLargePairs_succ, h0]
    by_cases hfl : (w2[p2]?.getD 0#32 &&& 0x80000000#32) = 0#32
    · simp only [hfl, ↓reduceIte]; cases r with
      | zero => rfl
      | succ r' =>
        dsimp only; rw [show w1[p1 + 1]?.getD 0#32 = w2[p2 + 1]?.getD 0#32 by rw [heq 1 (by omega)]]
        congr 1; exact arenaWatchLargePairs_congr_slice fun j hj => by
          simpa [Nat.add_assoc, Nat.add_comm 2 j] using heq (j + 2) (by omega)
    · simp only [hfl, ↓reduceIte]
      exact arenaWatchLargePairs_congr_slice fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq (j + 1) (by omega)

public theorem arenaWatchLargePairs_append_pair {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 cref : BitVec 32}
    (hs : WatchSliceOk F_cur cv al ar wstk lit p rem) :
    wstk[p + rem]? = some w0 → wstk[p + rem + 1]? = some cref →
    (w0 &&& 0x80000000#32) = 0#32 →
    arenaWatchLargePairs wstk p (rem + 2) = arenaWatchLargePairs wstk p rem ++ [(w0, cref)] := by
  induction hs with
  | empty =>
    intro hw0 hw1 hflag
    rw [Nat.add_zero] at hw0 hw1
    rw [show (2 : Nat) = (0 + 1) + 1 from rfl, arenaWatchLargePairs_succ]
    simp [hw0, hflag, hw1, arenaWatchLargePairs]
  | @bin p r bw hp hhi _ _ _ _ ih =>
    intro hw0 hw1 hflag
    have h1 : arenaWatchLargePairs wstk p (r + 1 + 2) =
        arenaWatchLargePairs wstk (p + 1) (r + 2) := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, arenaWatchLargePairs_succ]
      simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    have h2 : arenaWatchLargePairs wstk p (r + 1) = arenaWatchLargePairs wstk (p + 1) r := by
      rw [arenaWatchLargePairs_succ]; simp only [hp, Option.getD_some, hhi, ↓reduceIte]
    rw [h1, h2]
    exact ih (by rwa [show p + 1 + r = p + (r + 1) by omega])
      (by rwa [show p + 1 + r + 1 = p + (r + 1) + 1 by omega]) hflag
  | @large p r lw0 lcr hp0 hp1 hlo _ _ _ ih =>
    intro hw0 hw1 hflag
    have hlhs : arenaWatchLargePairs wstk p (r + 2 + 2) =
        (lw0, lcr) :: arenaWatchLargePairs wstk (p + 2) (r + 2) := by
      rw [show r + 2 + 2 = (r + 2 + 1) + 1 by omega, arenaWatchLargePairs_succ]
      simp [hp0, hlo, hp1]
    have hcur : arenaWatchLargePairs wstk p (r + 2) =
        (lw0, lcr) :: arenaWatchLargePairs wstk (p + 2) r := by
      rw [show r + 2 = (r + 1) + 1 by omega, arenaWatchLargePairs_succ]; simp [hp0, hlo, hp1]
    rw [hlhs, hcur, List.cons_append,
      ih (by rwa [show p + 2 + r = p + (r + 2) by omega])
         (by rwa [show p + 2 + r + 1 = p + (r + 2) + 1 by omega]) hflag]

public theorem denseWatchLargeOk_set_oom {h : FullHdr} {vs : ArrVals}
    (hwat : DenseWatchLargeOk h vs) :
    DenseWatchLargeOk (h.set_oom 1#64) vs := by
  intro hdm l hl
  have h0 := hwat hdm l hl
  refine ⟨h0.1, fun pr hmem => ⟨(h0.2 pr hmem).1, (h0.2 pr hmem).2.1, fun hoom =>
    absurd hoom (fun hc => by cases hc)⟩⟩

public theorem denseWatchLargeOk_of_no_large {h : FullHdr} {vs : ArrVals}
    (hnil : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat,
      Spec.Arena.arenaWatchLargePairs vs.watch_stk
        (watchOff vs.watch_vec l) (watchSize vs.watch_vec l) = []) :
    DenseWatchLargeOk h vs := by
  intro hdm l hl
  rw [hnil hdm l hl]
  exact ⟨List.nodup_nil, fun _ hmem => nomatch hmem⟩

public theorem arenaWatchLargePairs_eq_nil_of_bin {wstk : List (BitVec 32)} :
    ∀ {p rem : Nat},
      (∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      Spec.Arena.arenaWatchLargePairs wstk p rem = []
  | _, 0, _ => rfl
  | p, rem + 1, hbin => by
    have hp0 := hbin 0 (Nat.zero_lt_succ rem)
    simp only [Nat.add_zero] at hp0
    unfold Spec.Arena.arenaWatchLargePairs
    simp only [hp0, ↓reduceIte]
    exact arenaWatchLargePairs_eq_nil_of_bin fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbin (j + 1) (by omega)

public theorem arenaWatchLargePairs_congr {wstk wstk' : List (BitVec 32)} :
    ∀ {rem p p' : Nat},
      (∀ k < rem, wstk'[p' + k]? = wstk[p + k]?) →
      Spec.Arena.arenaWatchLargePairs wstk' p' rem =
        Spec.Arena.arenaWatchLargePairs wstk p rem
  | 0, _, _, _ => rfl
  | 1, p, p', h => by
    have h0 : wstk'[p']? = wstk[p]? := by simpa using h 0 (Nat.zero_lt_succ 0)
    unfold Spec.Arena.arenaWatchLargePairs
    rw [h0]
    split <;> rfl
  | rem + 2, p, p', h => by
    have h0 : wstk'[p']? = wstk[p]? := by simpa using h 0 (Nat.zero_lt_succ (rem + 1))
    have h1 : wstk'[p' + 1]? = wstk[p + 1]? := h 1 (by omega)
    have hrem : ∀ k < rem + 1, wstk'[(p' + 1) + k]? = wstk[(p + 1) + k]? := fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 1) (by omega)
    have hrem2 : ∀ k < rem, wstk'[(p' + 2) + k]? = wstk[(p + 2) + k]? := fun k hk => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 2) (by omega)
    unfold Spec.Arena.arenaWatchLargePairs
    rw [h0]
    split
    · dsimp only
      rw [h1, arenaWatchLargePairs_congr hrem2]
    · exact arenaWatchLargePairs_congr hrem

end LeanQbe.T.Examples.Kissat.Proofs.Dense
