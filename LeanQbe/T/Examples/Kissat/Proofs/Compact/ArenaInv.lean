/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Pure Arena-Compaction Helpers (`Proofs.Compact.ArenaInv`)

Pure `List (BitVec 32)` arena-prefix compaction invariants (`CompactArenaPrefix`), `arenaScanRefs`
prefix/append lemmas, binary watch-push preservation (`compactArena_push_watch_bins_ok`), and
`LastLearnedWf` helpers for `kissat_compact_arena` (`0` `FullMem`, `0` `Kissat.Proof.*`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact

/-! ## 1. Pure List, Unmapping & Watch-Append Helpers -/

/-- Extends `(xs.drop off).take n` by one element at `off + n`. -/
public theorem drop_take_succ {α : Type} {xs : List α} {off n : Nat}
    (hlt : off + n < xs.length) :
    (xs.drop off).take (n + 1) = (xs.drop off).take n ++ [xs[off + n]'hlt] := by
  rw [List.take_add_one, List.getElem?_drop]
  simp [List.getElem?_eq_getElem hlt]

/-- Appends one fresh variable-disjoint literal onto `kept` preserving unmapped variable nodup. -/
public theorem nodup_unmap_kept {ncv ovnew : Nat} {inv : List (BitVec 32)}
    {kept : List Nat} (hpre : ∀ x ∈ kept, x / 2 < ncv)
    (hkept_nd : (kept.map (· / 2)).Nodup)
    {knew : Nat} (hknew_lt : knew / 2 < ncv)
    (hinv_new : (inv[knew / 2]?.getD 0#32).toNat = ovnew)
    (hinv_inj : ∀ {n1 n2}, n1 < ncv → n2 < ncv →
      (inv[n1]?.getD 0#32).toNat = (inv[n2]?.getD 0#32).toNat → n1 = n2)
    (hfresh : ovnew ∉ (kept.map fun x => (inv[x / 2]?.getD 0#32).toNat)) :
    ((kept ++ [knew]).map (· / 2)).Nodup := by
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨hkept_nd, by simp, ?_⟩
  intro a ha b hb heq
  rw [List.mem_singleton] at hb; subst hb
  rw [List.mem_map] at ha; obtain ⟨x, hx, rfl⟩ := ha
  have hx_lt := hpre x hx
  have hinv_eq : (inv[x / 2]?.getD 0#32).toNat = (inv[knew / 2]?.getD 0#32).toNat := by
    rw [heq]
  have _ := hinv_inj hx_lt hknew_lt hinv_eq
  rw [hinv_new] at hinv_eq
  exact hfresh (List.mem_map.mpr ⟨x, hx, hinv_eq⟩)

/-- Transfers clause entailment from `olits` to mapped kept literals modulo false-assigned units. -/
public theorem compactArena_entails_kept {F_cur : List (List Nat)} {inv : List (BitVec 32)}
    {olits kept : List Nat} (hold : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (hsub : ∀ l ∈ olits, l ∈ kept.map (compactUnmapLit inv) ∨
      (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv))) :=
  entails_of_mem_or_false hold hsub

/-- Appends one binary watch word onto a `CompactUnmapBinSliceOk` slice. -/
private theorem compactUnmapBinSliceOk_append_bin {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk wstk' : List (BitVec 32)} {nlit off off' rem : Nat}
    {w0 : BitVec 32} (h : CompactUnmapBinSliceOk ncv inv F_cur wstk nlit off rem)
    (hpre : ∀ idx < rem, wstk'[off' + idx]? = wstk[off + idx]?)
    (hw0 : wstk'[off' + rem]? = some w0)
    (hfl : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hlt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * ncv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [compactUnmapLit inv nlit, compactUnmapLit inv (w0 &&& 0x7FFFFFFF#32).toNat])) :
    CompactUnmapBinSliceOk ncv inv F_cur wstk' nlit off' (rem + 1) := by
  induction h generalizing off' with
  | empty =>
    rw [Nat.add_zero] at hw0
    exact .bin hw0 hfl hne hlt hent .empty
  | @bin p rem0 w1 hp hfl1 hne1 hlt1 hent1 _ ih =>
    have hp0 : wstk'[off']? = some w1 := by simpa using (hpre 0 (by omega)).trans hp
    have hw0' : wstk'[(off' + 1) + rem0]? = some w0 := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw0
    have hpre' : ∀ idx < rem0, wstk'[(off' + 1) + idx]? = wstk[(p + 1) + idx]? := by
      intro idx hi
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpre (idx + 1) (by omega)
    exact .bin hp0 hfl1 hne1 hlt1 hent1 (ih hpre' hw0')

/-- Preserves `CompactUnmapBinsOk` across one binary `kissat_push_watch` call (`cnt = 1`). -/
public theorem compactArena_push_watch_bins_ok {h : FullHdr} {ncv : Nat}
    {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {wvec wstk wvec' wstk' wsort' : List (BitVec 32)}
    {lit other : BitVec 32} {ok : Bool} {wlen' : BitVec 64}
    (hncv : ncv ≤ h.cur_vars.toNat) (hlit : lit.toNat < 2 * ncv)
    (hoth : other.toNat < 2 * ncv) (hoth31 : other.toNat < 0x7FFFFFFF)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv lit.toNat, compactUnmapLit inv other.toNat]))
    (hbin : CompactUnmapBinsOk ncv inv F_cur h.cur_vars.toNat h.wlen.toNat wvec wstk)
    (hpost : Dense.PushWatchPost h wvec wstk lit
      ((other &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 ok wlen' wvec' wstk' wsort') :
    CompactUnmapBinsOk ncv inv F_cur h.cur_vars.toNat wlen'.toNat wvec' wstk' := by
  obtain ⟨_, _, _, _, hlay', hoth_eq, hok_t, hok_f⟩ := hpost
  have hbw := bv32_bin_word_props hoth31
  refine ⟨hlay', fun l h1 h2 => ?_, fun l hl => ?_⟩
  · exact (hoth_eq l h2 (by omega)).1.trans (hbin.empty_hi l h1 h2)
  · cases ok with
    | false =>
      by_cases he : l = lit.toNat
      · subst he
        obtain ⟨hsz, hpre⟩ := hok_f rfl (by omega)
        rw [hsz]
        exact compactUnmapBinSliceOk_relocate hpre (hbin.slices _ hl)
      · obtain ⟨hsz, hoth_l⟩ := hoth_eq l (by omega) he
        rw [hsz]
        exact compactUnmapBinSliceOk_relocate hoth_l (hbin.slices l hl)
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0, _⟩ := hok_t rfl
      by_cases he : l = lit.toNat
      · subst he
        rw [hsz, show (1#32 : BitVec 32).toNat = 1 from rfl]
        refine compactUnmapBinSliceOk_append_bin (hbin.slices _ hl) hpre hw0 hbw.1 hbw.2.1
          (by rw [hbw.2.2]; exact hoth) (by rw [hbw.2.2]; exact hent)
      · obtain ⟨hsz_l, hoth_l⟩ := hoth_eq l (by omega) he
        rw [hsz_l]
        exact compactUnmapBinSliceOk_relocate hoth_l (hbin.slices l hl)

/-! ## 2. Arena-Scan Prefix & Appending Lemmas -/

/-- Finds the last clause offset reaching `alen` in `arenaScanRefs`. -/
public theorem arenaScanRefs_last {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos : Nat}, alen - pos ≤ fuel → pos + 3 ≤ alen →
      (∀ r ∈ arenaScanRefs ar alen pos fuel,
        arenaNextOff ar alen r = alen ∨ arenaNextOff ar alen r + 3 ≤ alen) →
      ∃ r ∈ arenaScanRefs ar alen pos fuel, arenaNextOff ar alen r = alen
  | 0, _, _, _, _ => by omega
  | fuel + 1, pos, hfl, hle, hchain => by
    unfold arenaScanRefs at hchain ⊢; simp only [hle, ↓reduceIte] at hchain ⊢
    rcases hchain pos List.mem_cons_self with hlast | hmore
    · exact ⟨pos, List.mem_cons_self, hlast⟩
    · have hb := Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
      obtain ⟨r, hr, hre⟩ := arenaScanRefs_last (fuel := fuel)
        (pos := arenaNextOff ar alen pos) (by omega) hmore
        fun r' hr' => hchain r' (List.mem_cons_of_mem _ hr')
      exact ⟨r, List.mem_cons_of_mem _ hr, hre⟩

private theorem arenaScanRefs_append_one {ar : List (BitVec 32)} {alen sz : Nat}
    (hsz : 3 ≤ sz) (hhdr : (ar[alen]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz_eq : (ar[alen + 2]?.getD 0#32).toNat = sz) :
    ∀ fuel, 2 ≤ fuel → arenaScanRefs ar (alen + 3 + sz) alen fuel = [alen]
  | fuel + 1, hf => by
    have hp : alen + 3 ≤ alen + 3 + sz := by omega
    have hnxt : arenaNextOff ar (alen + 3 + sz) alen = alen + 3 + sz := by
      unfold arenaNextOff; simp [hsz_eq, hhdr]
    cases fuel with
    | zero => omega
    | succ f' =>
      have hp2 : ¬ (alen + 3 + sz + 3 ≤ alen + 3 + sz) := by omega
      simp [arenaScanRefs, hp, hnxt, hp2]

/-- Extends `arenaScanRefs` by appending one valid non-shrunk clause at `alen`. -/
public theorem arenaScanRefs_eq_of_prefix {ar1 ar2 : List (BitVec 32)} {alen sz : Nat}
    (hsz : 3 ≤ sz) (hhdr2 : (ar2[alen]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz2 : (ar2[alen + 2]?.getD 0#32).toNat = sz)
    (hchain : ∀ pos, pos ∈ arenaScanRefs ar1 alen 0 alen →
      arenaNextOff ar1 alen pos = alen ∨ arenaNextOff ar1 alen pos + 3 ≤ alen)
    (hlast : alen = 0 ∨
      ∃ r ∈ arenaScanRefs ar1 alen 0 alen, arenaNextOff ar1 alen r = alen)
    (hhold : ∀ r ∈ arenaScanRefs ar1 alen 0 alen,
      arenaNextOff ar2 (alen + 3 + sz) r = arenaNextOff ar1 alen r) :
    arenaScanRefs ar2 (alen + 3 + sz) 0 (alen + 3 + sz) =
      arenaScanRefs ar1 alen 0 alen ++ [alen] := by
  have go : ∀ (fuel pos : Nat), alen - pos ≤ fuel →
      (pos = alen ∨ (pos + 3 ≤ alen ∧
        (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
          arenaNextOff ar1 alen r = alen ∨ arenaNextOff ar1 alen r + 3 ≤ alen))) →
      (∀ r ∈ arenaScanRefs ar1 alen pos fuel,
        arenaNextOff ar2 (alen + 3 + sz) r = arenaNextOff ar1 alen r) →
      arenaScanRefs ar2 (alen + 3 + sz) pos (fuel + 3 + sz) =
        arenaScanRefs ar1 alen pos fuel ++ [alen] := by
    intro fuel; induction fuel with
    | zero =>
      intro pos _ hpos _
      rcases hpos with rfl | ⟨hle, _⟩
      · simp [arenaScanRefs]
        exact arenaScanRefs_append_one hsz hhdr2 hsz2 (3 + sz) (by omega)
      · omega
    | succ f ih =>
      intro pos hfl hpos hsub
      rcases hpos with rfl | ⟨hle, hstep_ok⟩
      · have h1 : ¬ (pos + 3 ≤ pos) := by omega
        rw [arenaScanRefs]; simp only [h1, ↓reduceIte, List.nil_append]
        exact arenaScanRefs_append_one hsz hhdr2 hsz2 (f + 1 + 3 + sz) (by omega)
      · have hp2 : pos + 3 ≤ alen + 3 + sz := by omega
        have hnxt := hsub pos (by simp [arenaScanRefs, hle])
        have hb := Dense.arenaNextOff_bounds (ar := ar1) (alen := alen) (cref := pos) hle
        have hstep : f + 1 + 3 + sz = (f + 3 + sz) + 1 := by omega
        rw [hstep]; unfold arenaScanRefs
        simp only [hle, hp2, ↓reduceIte, hnxt, List.cons_append]; congr 1
        have hok := hstep_ok pos (by simp [arenaScanRefs, hle])
        refine ih (arenaNextOff ar1 alen pos) (by omega) ?_ ?_
        · rcases hok with hn | hn3
          · exact Or.inl hn
          · exact Or.inr ⟨hn3, fun r hr => hstep_ok r (by simp [arenaScanRefs, hle, hr])⟩
        · intro r hr; exact hsub r (by simp [arenaScanRefs, hle, hr])
  rcases hlast with rfl | ⟨r, hr, _⟩
  · exact go 0 0 (by omega) (Or.inl rfl) (fun _ h => by simp [arenaScanRefs] at h)
  · have ha3 : 3 ≤ alen := by have := Dense.arenaScanRefs_mem_bounds hr; omega
    simpa [Nat.add_assoc] using go alen 0 (by omega) (Or.inr ⟨ha3, hchain⟩) hhold

/-- Successor of a clause in `arenaClauseRefs` stays in `arenaClauseRefs` when `nxt + 3 ≤ alen`. -/
public theorem arenaNextOff_mem_of_mem {ar : List (BitVec 32)} {alen r : Nat}
    (hr : r ∈ arenaScanRefs ar alen 0 alen)
    (hnext3 : arenaNextOff ar alen r + 3 ≤ alen) :
    arenaNextOff ar alen r ∈ arenaScanRefs ar alen 0 alen := by
  have go : ∀ (fuel pos : Nat), alen - pos ≤ fuel →
      r ∈ arenaScanRefs ar alen pos fuel →
      arenaNextOff ar alen r ∈ arenaScanRefs ar alen pos fuel := by
    intro fuel; induction fuel with
    | zero => intro pos _ hmem; simp [arenaScanRefs] at hmem
    | succ f ih =>
      intro pos hfl hmem
      unfold arenaScanRefs at hmem ⊢; split at hmem
      · rename_i hle
        simp only [hle, ↓reduceIte, List.mem_cons] at hmem ⊢
        rcases hmem with rfl | hrest
        · right
          have hb := Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r) hle
          obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
          unfold arenaScanRefs; simp [hnext3]
        · exact Or.inr (ih (arenaNextOff ar alen pos)
            (by have := Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
                omega)
            hrest)
      · simp at hmem
  exact go alen 0 (by omega) hr

/-- All-sentinel `last_learned[0 ..< 8]` satisfies `LastLearnedWf` at any `alen, ar`. -/
public theorem lastLearnedWf_of_cleared {alen : Nat} {ar ll : List (BitVec 32)}
    (h : ∀ i < 8, ll[i]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    LastLearnedWf alen ar ll :=
  fun i hi => Or.inl (h i hi)

/-! ## 3. Compacted Arena Prefix Invariant (`CompactArenaPrefix`) -/

/-- Valid contiguous compacted arena prefix `[0 ..< dst)` without shrink or garbage markers. -/
public structure CompactArenaPrefix (ncv : Nat) (inv : List (BitVec 32))
    (F_cur : List (List Nat)) (ar : List (BitVec 32)) (dst : Nat) : Prop where
  dst_ok : dst = 0 ∨ 3 ≤ dst
  dst_le : dst ≤ ar.length
  refs_wf : ∀ r ∈ arenaScanRefs ar dst 0 dst,
    r + 3 ≤ dst ∧ 3 ≤ (ar[r + 2]?.getD 0#32).toNat ∧
    r + 3 + (ar[r + 2]?.getD 0#32).toNat = arenaNextOff ar dst r ∧
    arenaNextOff ar dst r ≤ dst ∧
    (arenaNextOff ar dst r = dst ∨ arenaNextOff ar dst r + 3 ≤ dst)
  no_shrk : ∀ r ∈ arenaScanRefs ar dst 0 dst, (ar[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
  no_garb : ∀ r ∈ arenaScanRefs ar dst 0 dst, (ar[r]?.getD 0#32 &&& 0x00080000#32) = 0#32
  srch_2 : ∀ r ∈ arenaScanRefs ar dst 0 dst, (ar[r + 1]?.getD 0#32).toNat = 2
  lits_lt : ∀ r ∈ arenaScanRefs ar dst 0 dst,
    ∀ j < (ar[r + 2]?.getD 0#32).toNat, (ar[r + 3 + j]?.getD 0#32).toNat < 2 * ncv
  nodup : ∀ r ∈ arenaScanRefs ar dst 0 dst,
    ((((ar.drop (r + 3)).take (ar[r + 2]?.getD 0#32).toNat).map BitVec.toNat).map (· / 2)).Nodup
  entails : ∀ r ∈ arenaScanRefs ar dst 0 dst,
    (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((ar.drop (r + 3)).take (ar[r + 2]?.getD 0#32).toNat).map BitVec.toNat).map
        (compactUnmapLit inv)))

/-- Empty prefix `[0 ..< 0)` satisfies `CompactArenaPrefix`. -/
public theorem compactArenaPrefix_empty (ncv : Nat) (inv : List (BitVec 32))
    (F_cur : List (List Nat)) (ar : List (BitVec 32)) :
    CompactArenaPrefix ncv inv F_cur ar 0 :=
  ⟨Or.inl rfl, Nat.zero_le _, fun _ h => by simp [arenaScanRefs] at h,
   fun _ h => by simp [arenaScanRefs] at h, fun _ h => by simp [arenaScanRefs] at h,
   fun _ h => by simp [arenaScanRefs] at h, fun _ h => by simp [arenaScanRefs] at h,
   fun _ h => by simp [arenaScanRefs] at h, fun _ h => by simp [arenaScanRefs] at h⟩

/-- Preserves `CompactArenaPrefix` when `[0 ..< dst)` is unchanged in `ar2`. -/
public theorem compactArenaPrefix_congr {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {ar1 ar2 : List (BitVec 32)} {dst : Nat}
    (h : CompactArenaPrefix ncv inv F_cur ar1 dst) (hle : dst ≤ ar2.length)
    (hpre : ∀ i < dst, ar2[i]? = ar1[i]?) :
    CompactArenaPrefix ncv inv F_cur ar2 dst := by
  have hle1 := h.dst_le
  have hnxt : ∀ r ∈ arenaScanRefs ar1 dst 0 dst,
      arenaNextOff ar2 dst r = arenaNextOff ar1 dst r := by
    intro r hr
    have hwf := h.refs_wf r hr
    have hns := h.no_shrk r hr
    have ha0 := hpre r (by omega)
    have ha2 := hpre (r + 2) (by omega)
    have h1 : ¬ (r + 3 > dst) := by omega
    have h2 : ¬ (r + 3 + (ar1[r + 2]?.getD 0#32).toNat > dst) := by omega
    unfold arenaNextOff
    simp [h1, ha0, ha2, h2, hns]
  have hrefs : arenaScanRefs ar2 dst 0 dst = arenaScanRefs ar1 dst 0 dst :=
    Dense.arenaScanRefs_congr hnxt
  have hsl : ∀ r ∈ arenaScanRefs ar1 dst 0 dst,
      (ar2.drop (r + 3)).take (ar2[r + 2]?.getD 0#32).toNat =
        (ar1.drop (r + 3)).take (ar1[r + 2]?.getD 0#32).toNat := by
    intro r hr
    have hwf := h.refs_wf r hr
    have ha2 := hpre (r + 2) (by omega)
    rw [ha2]
    have hlen_eq : ((ar2.drop (r + 3)).take (ar1[r + 2]?.getD 0#32).toNat).length =
        ((ar1.drop (r + 3)).take (ar1[r + 2]?.getD 0#32).toNat).length := by
      simp only [List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    refine List.ext_getElem hlen_eq fun j hj1 hj2 => ?_
    simp only [List.length_take, List.length_drop] at hj1 hj2
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem (by omega)]
    exact hpre (r + 3 + j) (by omega)
  refine ⟨h.dst_ok, hle, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    fun r hr j hj => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hrefs] at hr
    have hwf := h.refs_wf r hr
    rw [hpre (r + 2) (by omega), hnxt r hr]
    exact hwf
  · rw [hrefs] at hr; have hwf := h.refs_wf r hr; rw [hpre r (by omega)]; exact h.no_shrk r hr
  · rw [hrefs] at hr; have hwf := h.refs_wf r hr; rw [hpre r (by omega)]; exact h.no_garb r hr
  · rw [hrefs] at hr; have hwf := h.refs_wf r hr; rw [hpre (r + 1) (by omega)]
    exact h.srch_2 r hr
  · rw [hrefs] at hr; have hwf := h.refs_wf r hr
    rw [hpre (r + 2) (by omega)] at hj
    rw [hpre (r + 3 + j) (by omega)]
    exact h.lits_lt r hr j hj
  · rw [hrefs] at hr; rw [hsl r hr]; exact h.nodup r hr
  · rw [hrefs] at hr; rw [hsl r hr]; exact h.entails r hr

/-- Preserves `FirstReducibleOk` when `[0 ..< dst)` is unchanged in `ar2`. -/
public theorem firstReducibleOk_congr {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {ar1 ar2 : List (BitVec 32)} {dst : Nat} {fred : BitVec 64}
    (h : CompactArenaPrefix ncv inv F_cur ar1 dst)
    (hpre : ∀ i < dst, ar2[i]? = ar1[i]?)
    (hfr : FirstReducibleOk dst fred ar1) :
    FirstReducibleOk dst fred ar2 := by
  have hnxt : ∀ r ∈ arenaScanRefs ar1 dst 0 dst,
      arenaNextOff ar2 dst r = arenaNextOff ar1 dst r := by
    intro r hr
    have hwf := h.refs_wf r hr
    have hns := h.no_shrk r hr
    unfold arenaNextOff
    simp [show ¬ (r + 3 > dst) by omega, hpre r (by omega), hpre (r + 2) (by omega),
      show ¬ (r + 3 + (ar1[r + 2]?.getD 0#32).toNat > dst) by omega, hns]
  have hrefs : arenaScanRefs ar2 dst 0 dst = arenaScanRefs ar1 dst 0 dst :=
    Dense.arenaScanRefs_congr hnxt
  exact hfr.imp id (fun hm => by unfold arenaClauseRefs at hm ⊢; rwa [hrefs])

/-- Preserves `FirstReducibleOk` when one clause of size `nsz ≥ 3` is appended at `dst`. -/
public theorem firstReducibleOk_append {ncv nsz dst : Nat} {fred : BitVec 64}
    {inv : List (BitVec 32)} {F_cur : List (List Nat)} {ar ar' : List (BitVec 32)}
    (h : CompactArenaPrefix ncv inv F_cur ar dst) (hnsz : 3 ≤ nsz)
    (hle : dst + 3 + nsz ≤ ar'.length) (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hns : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = nsz)
    (hfr : FirstReducibleOk dst fred ar) :
    FirstReducibleOk (dst + 3 + nsz) fred ar' := by
  have hpre : CompactArenaPrefix ncv inv F_cur ar' dst :=
    compactArenaPrefix_congr h (by omega) hhold
  have hfr' := firstReducibleOk_congr h hhold hfr
  have hlast : dst = 0 ∨ ∃ r ∈ arenaScanRefs ar' dst 0 dst, arenaNextOff ar' dst r = dst := by
    rcases hpre.dst_ok with hz | h3
    · exact Or.inl hz
    · right; exact arenaScanRefs_last (by omega) h3 fun r hr => (hpre.refs_wf r hr).2.2.2.2
  have hnxts : ∀ r ∈ arenaScanRefs ar' dst 0 dst,
      arenaNextOff ar' (dst + 3 + nsz) r = arenaNextOff ar' dst r := fun r hr => by
    have hwf := hpre.refs_wf r hr
    have hnsr := hpre.no_shrk r hr
    unfold arenaNextOff
    simp [show ¬ (r + 3 > dst) by omega, show ¬ (r + 3 > dst + 3 + nsz) by omega,
      show ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > dst) by omega,
      show ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > dst + 3 + nsz) by omega, hnsr]
  exact hfr'.imp id (fun hm => by
    unfold arenaClauseRefs at hm ⊢
    rw [arenaScanRefs_eq_of_prefix hnsz hns hsz
      (fun r hr => (hpre.refs_wf r hr).2.2.2.2) hlast hnxts]
    exact List.mem_append_left _ hm)

/-- Appends one compacted non-shrunk, non-garbage clause at `dst` to `CompactArenaPrefix`. -/
public theorem compactArenaPrefix_append {ncv nsz dst : Nat}
    {inv : List (BitVec 32)} {F_cur : List (List Nat)} {ar ar' : List (BitVec 32)}
    (h : CompactArenaPrefix ncv inv F_cur ar dst) (hnsz : 3 ≤ nsz)
    (hle : dst + 3 + nsz ≤ ar'.length) (hhold : ∀ i < dst, ar'[i]? = ar[i]?)
    (hns : (ar'[dst]?.getD 0#32 &&& 0x00800000#32) = 0#32)
    (hng : (ar'[dst]?.getD 0#32 &&& 0x00080000#32) = 0#32)
    (hsrch : (ar'[dst + 1]?.getD 0#32).toNat = 2)
    (hsz : (ar'[dst + 2]?.getD 0#32).toNat = nsz)
    (hlts : ∀ j < nsz, (ar'[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hnd : ((((ar'.drop (dst + 3)).take nsz).map BitVec.toNat).map (· / 2)).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((ar'.drop (dst + 3)).take nsz).map BitVec.toNat).map (compactUnmapLit inv)))) :
    CompactArenaPrefix ncv inv F_cur ar' (dst + 3 + nsz) := by
  have hpre : CompactArenaPrefix ncv inv F_cur ar' dst :=
    compactArenaPrefix_congr h (by omega) hhold
  have hlast : dst = 0 ∨ ∃ r ∈ arenaScanRefs ar' dst 0 dst, arenaNextOff ar' dst r = dst := by
    rcases hpre.dst_ok with rfl | h3
    · exact Or.inl rfl
    · right
      exact arenaScanRefs_last (by omega) h3 fun r hr => (hpre.refs_wf r hr).2.2.2.2
  have hnxts : ∀ r ∈ arenaScanRefs ar' dst 0 dst,
      arenaNextOff ar' (dst + 3 + nsz) r = arenaNextOff ar' dst r := by
    intro r hr
    have hwf := hpre.refs_wf r hr
    have hnsr := hpre.no_shrk r hr
    have h1 : ¬ (r + 3 > dst) := by omega
    have h1' : ¬ (r + 3 > dst + 3 + nsz) := by omega
    have h2 : ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > dst) := by omega
    have h2' : ¬ (r + 3 + (ar'[r + 2]?.getD 0#32).toNat > dst + 3 + nsz) := by omega
    unfold arenaNextOff
    simp [h1, h1', h2, h2', hnsr]
  have hrefs : arenaScanRefs ar' (dst + 3 + nsz) 0 (dst + 3 + nsz) =
      arenaScanRefs ar' dst 0 dst ++ [dst] :=
    arenaScanRefs_eq_of_prefix hnsz hns hsz
      (fun r hr => (hpre.refs_wf r hr).2.2.2.2) hlast hnxts
  have hnxt_new : arenaNextOff ar' (dst + 3 + nsz) dst = dst + 3 + nsz := by
    have h1 : ¬ (dst + 3 > dst + 3 + nsz) := by omega
    unfold arenaNextOff; simp [h1, hsz, hns]
  refine ⟨Or.inr (by omega), hle, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_,
    fun r hr j hj => ?_, fun r hr => ?_, fun r hr => ?_⟩
  all_goals rw [hrefs, List.mem_append, List.mem_singleton] at hr
  · rcases hr with hr | rfl
    · have hwf := hpre.refs_wf r hr
      rw [hnxts r hr]
      exact ⟨by omega, hwf.2.1, hwf.2.2.1, by omega, Or.inr (by omega)⟩
    · rw [hsz, hnxt_new]; exact ⟨by omega, hnsz, rfl, Nat.le_refl _, Or.inl rfl⟩
  · rcases hr with hr | rfl
    · exact hpre.no_shrk r hr
    · exact hns
  · rcases hr with hr | rfl
    · exact hpre.no_garb r hr
    · exact hng
  · rcases hr with hr | rfl
    · exact hpre.srch_2 r hr
    · exact hsrch
  · rcases hr with hr | rfl
    · exact hpre.lits_lt r hr j hj
    · rw [hsz] at hj; exact hlts j hj
  · rcases hr with hr | rfl
    · exact hpre.nodup r hr
    · rw [hsz]; exact hnd
  · rcases hr with hr | rfl
    · exact hpre.entails r hr
    · rw [hsz]; exact hent

/-- Promotes `CompactArenaPrefix` at final `alen` into canonical `CompactArenaOk`. -/
public theorem compactArenaPrefix_to_ok {ncv alen : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    (h : CompactArenaPrefix ncv inv F_cur ar alen) :
    CompactArenaOk ncv inv F_cur alen ar := by
  have hle := h.dst_le
  refine ⟨h.dst_ok, fun r hr => ?_, fun r hr => h.no_shrk r hr, fun r hr => h.no_garb r hr,
    fun r hr => h.srch_2 r hr, fun r hr l hl => ?_, fun r hr => h.nodup r hr,
    fun r hr => h.entails r hr⟩
  · have hwf := h.refs_wf r hr
    exact ⟨hwf.1, hwf.2.1, by unfold arenaClauseSize; exact le_of_eq hwf.2.2.1,
      hwf.2.2.2.1, hwf.2.2.2.2⟩
  · have hwf := h.refs_wf r hr
    have hbd : r + 3 + arenaClauseSize ar r ≤ ar.length := by
      unfold arenaClauseSize; omega
    obtain ⟨j, hj, rfl⟩ := (Dense.arenaClauseLits_mem_iff hbd).mp hl
    unfold arenaClauseSize at hj
    exact h.lits_lt r hr j hj

/-! ## 4. Prefix Monotonicity & Reason-Clause Compaction Invariants -/

private theorem arenaScanRefs_prefix_sub_aux {ar1 ar2 : List (BitVec 32)} {d1 d2 : Nat}
    (hle : d1 ≤ d2) (hpre : ∀ i < d1, ar2[i]? = ar1[i]?)
    (hwf : ∀ r ∈ arenaScanRefs ar1 d1 0 d1,
      r + 3 ≤ d1 ∧ 3 ≤ (ar1[r + 2]?.getD 0#32).toNat ∧
      r + 3 + (ar1[r + 2]?.getD 0#32).toNat = arenaNextOff ar1 d1 r ∧
      arenaNextOff ar1 d1 r ≤ d1 ∧
      (arenaNextOff ar1 d1 r = d1 ∨ arenaNextOff ar1 d1 r + 3 ≤ d1))
    (hns : ∀ r ∈ arenaScanRefs ar1 d1 0 d1, (ar1[r]?.getD 0#32 &&& 0x00800000#32) = 0#32) :
    ∀ {f1 f2 pos : Nat}, d1 - pos ≤ f1 → d2 - pos ≤ f2 →
      (∀ r ∈ arenaScanRefs ar1 d1 pos f1, r ∈ arenaScanRefs ar1 d1 0 d1) →
      ∀ r ∈ arenaScanRefs ar1 d1 pos f1, r ∈ arenaScanRefs ar2 d2 pos f2
  | 0, _, _, _, _, _, r, hr => by simp [arenaScanRefs] at hr
  | f1 + 1, 0, pos, hfl1, hfl2, hsub, r, hr => by
    unfold arenaScanRefs at hr; split at hr
    · rename_i hle_p
      have := hsub pos (by simp [arenaScanRefs, hle_p])
      have := (hwf pos this).1; omega
    · simp at hr
  | f1 + 1, f2 + 1, pos, hfl1, hfl2, hsub, r, hr => by
    unfold arenaScanRefs at hr ⊢
    split at hr
    · rename_i hle1
      have hle2 : pos + 3 ≤ d2 := by omega
      simp only [hle2, ↓reduceIte, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr_tail
      · exact Or.inl rfl
      · right
        have hpos_mem : pos ∈ arenaScanRefs ar1 d1 0 d1 :=
          hsub pos (by simp [arenaScanRefs, hle1])
        have hwf_pos := hwf pos hpos_mem
        have hns_pos := hns pos hpos_mem
        have hnxt_eq : arenaNextOff ar2 d2 pos = arenaNextOff ar1 d1 pos := by
          have ha0 := hpre pos (by omega)
          have ha2 := hpre (pos + 2) (by omega)
          have h1 : ¬ (pos + 3 > d1) := by omega
          have h1' : ¬ (pos + 3 > d2) := by omega
          have h2 : ¬ (pos + 3 + (ar1[pos + 2]?.getD 0#32).toNat > d1) := by omega
          have h2' : ¬ (pos + 3 + (ar1[pos + 2]?.getD 0#32).toNat > d2) := by omega
          unfold arenaNextOff; simp [h1, h1', ha0, ha2, h2, h2', hns_pos]
        rw [hnxt_eq]
        have hb1 := hwf_pos.2.2.2.1
        have hnxt_ge : pos < arenaNextOff ar1 d1 pos := by omega
        exact arenaScanRefs_prefix_sub_aux hle hpre hwf hns (by omega) (by omega)
          (fun x hx => hsub x (by unfold arenaScanRefs; simp [hle1, hx])) r hr_tail
    · simp at hr

/-- Every member of `arenaScanRefs ar alen pos fuel` satisfies `pos ≤ r`. -/
private theorem arenaScanRefs_mem_ge {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r : Nat}, r ∈ arenaScanRefs ar alen pos fuel → pos ≤ r
  | 0, _, _, hr => by simp [arenaScanRefs] at hr
  | fuel + 1, pos, r, hr => by
    unfold arenaScanRefs at hr; split at hr
    · rename_i hle
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr_tail
      · exact Nat.le_refl _
      · have hb := Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := pos) hle
        exact Nat.le_trans (by omega) (arenaScanRefs_mem_ge hr_tail)
    · simp at hr

/-- Any clause reference already in compacted prefix `[0 ..< d1)` remains in `[0 ..< d2)` with
identical header, size, and literals when `[0 ..< d1)` is preserved. -/
private theorem compactArenaPrefix_ref_mono {ncv d1 d2 : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {ar1 ar2 : List (BitVec 32)}
    (hpre1 : CompactArenaPrefix ncv inv F_cur ar1 d1) (hle : d1 ≤ d2)
    (hd2 : d2 ≤ ar2.length) (hpre : ∀ i < d1, ar2[i]? = ar1[i]?)
    {r : Nat} (hr : r ∈ arenaScanRefs ar1 d1 0 d1) :
    r ∈ arenaScanRefs ar2 d2 0 d2 ∧
    ar2[r]? = ar1[r]? ∧
    arenaClauseGarb ar2 r = arenaClauseGarb ar1 r ∧
    arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
  have hwf := hpre1.refs_wf r hr
  have hmem := arenaScanRefs_prefix_sub_aux hle hpre hpre1.refs_wf hpre1.no_shrk
    (Nat.le_refl _) (Nat.le_refl _) (fun _ hx => hx) r hr
  have har_eq := hpre r (by omega)
  have hgarb : arenaClauseGarb ar2 r = arenaClauseGarb ar1 r := by
    unfold arenaClauseGarb arenaHdr; rw [har_eq]
  have ha2 : ar2[r + 2]? = ar1[r + 2]? := hpre (r + 2) (by omega)
  have hlits : arenaClauseLits ar2 r = arenaClauseLits ar1 r := by
    unfold arenaClauseLits arenaClauseSize
    rw [ha2]
    congr 1
    have h1 := hpre1.dst_le
    have hlen : ((ar2.drop (r + 3)).take (ar1[r + 2]?.getD 0#32).toNat).length =
        ((ar1.drop (r + 3)).take (ar1[r + 2]?.getD 0#32).toNat).length := by
      simp only [List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    refine List.ext_getElem hlen fun j hj1 hj2 => ?_
    simp only [List.length_take, List.length_drop] at hj1 hj2
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by omega), ← List.getElem?_eq_getElem (by omega)]
    exact hpre (r + 3 + j) (by omega)
  exact ⟨hmem, har_eq, hgarb, hlits⟩

/-- Outer-loop invariant for `reason` updates inside `kissat_compact_arena`. -/
@[expose] public def CompactArenaReasonsInv (F_cur : List (List Nat))
    (old_cv ncv src dst : Nat) (inv : List (BitVec 32))
    (ar_orig arL : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns rsnsL ws1 : List (BitVec 32)) : Prop :=
  (∀ v < old_cv,
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    (r0 = 0xFFFFFFFF#32 ∨ (r0 &&& 0x80000000#32) ≠ 0#32 ∨
      (lvl[v]?.getD 0#32).toNat = 0 ∨
      (vals[2 * v]?.getD 0#8 = 0#8 ∧ vals[2 * v + 1]?.getD 0#8 = 0#8)) →
    rsnsL[v]? = rsns[v]?) ∧
  (∀ v < old_cv, ∀ s < 2,
    let p := 2 * v + s
    let r0 := rsns[v]?.getD 0xFFFFFFFF#32
    vals[p]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
    if r0.toNat < src then
      (∃ q ∈ arenaClauseLits ar_orig r0.toNat,
        q ≠ p ∧ 0 < (lvl[q / 2]?.getD 0#32).toNat ∧ q / 2 < old_cv ∧
        (ws1[q / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        rsnsL[v]? = some ((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [p, q])) ∨
      (let r1 := rsnsL[v]?.getD 0xFFFFFFFF#32;
       r1 ≠ 0xFFFFFFFF#32 ∧ (r1 &&& 0x80000000#32) = 0#32 ∧
        r1.toNat ∈ arenaScanRefs arL dst 0 dst ∧
        arenaClauseGarb arL r1.toNat = false ∧
        (∀ nq ∈ arenaClauseLits arL r1.toNat, nq < 2 * ncv) ∧
        (∃ np ∈ arenaClauseLits arL r1.toNat, compactUnmapLit inv np = p) ∧
        (∀ nq ∈ arenaClauseLits arL r1.toNat,
          compactUnmapLit inv nq ∈ arenaClauseLits ar_orig r0.toNat ∧
          (compactUnmapLit inv nq = p ∨
            (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
             compactUnmapLit inv nq ≠ p))))
    else
      rsnsL[v]? = rsns[v]?)

/-- Initial `CompactArenaReasonsInv` at `(src = 0, dst = 0)`. -/
public theorem compactArenaReasonsInv_init (F_cur : List (List Nat))
    (old_cv ncv : Nat) (inv : List (BitVec 32)) (ar : List (BitVec 32))
    (vals : List (BitVec 8)) (lvl rsns ws1 : List (BitVec 32)) :
    CompactArenaReasonsInv F_cur old_cv ncv 0 0 inv ar ar vals lvl rsns rsns ws1 := by
  refine ⟨fun _ _ _ => rfl, fun v _ s _ _ _ _ _ => ?_⟩
  simp

/-- Every clause ref in `arenaScanRefs` strictly greater than `pos` is
`≥ arenaNextOff ar alen pos`. -/
private theorem arenaScanRefs_gt_ge_next {ar : List (BitVec 32)} {alen pos r : Nat}
    (hpos : pos ∈ arenaScanRefs ar alen 0 alen) (hr : r ∈ arenaScanRefs ar alen 0 alen)
    (hlt : pos < r) : arenaNextOff ar alen pos ≤ r := by
  have go : ∀ (fuel p : Nat), alen - p ≤ fuel →
      pos ∈ arenaScanRefs ar alen p fuel → r ∈ arenaScanRefs ar alen p fuel →
      pos < r → arenaNextOff ar alen pos ≤ r := by
    intro fuel; induction fuel with
    | zero => intro p _ hp _; simp [arenaScanRefs] at hp
    | succ f ih =>
      intro p hfl hp hr_m hlt_pr
      unfold arenaScanRefs at hp hr_m
      split at hp
      · rename_i hle
        simp only [hle, ↓reduceIte, List.mem_cons] at hp hr_m
        have hb := Dense.arenaNextOff_bounds (ar := ar) (alen := alen) (cref := p) hle
        rcases hp with rfl | hp_tail
        · rcases hr_m with rfl | hr_tail
          · omega
          · exact arenaScanRefs_mem_ge hr_tail
        · rcases hr_m with rfl | hr_tail
          · have := arenaScanRefs_mem_ge hp_tail; omega
          · exact ih (arenaNextOff ar alen p) (by omega) hp_tail hr_tail hlt_pr
      · simp at hp
  exact go alen 0 (by omega) hpos hr hlt

/-- Preserves `CompactArenaReasonsInv` when `arL` is modified only at offsets `≥ dst`. -/
public theorem compactArenaReasonsInv_congr_ar {F_cur : List (List Nat)}
    {old_cv ncv src dst d2 : Nat} {inv : List (BitVec 32)}
    {ar_orig ar1 ar2 : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns rsnsL ws1 : List (BitVec 32)}
    (h : CompactArenaReasonsInv F_cur old_cv ncv src dst inv ar_orig ar1 vals lvl rsns rsnsL ws1)
    (hpre1 : CompactArenaPrefix ncv inv F_cur ar1 dst) (hle : dst ≤ d2)
    (hd2 : d2 ≤ ar2.length) (hagree : ∀ i < dst, ar2[i]? = ar1[i]?) :
    CompactArenaReasonsInv F_cur old_cv ncv src d2 inv ar_orig ar2 vals lvl rsns rsnsL ws1 := by
  refine ⟨h.1, fun v hv s hs hval hlvl hne hbit => ?_⟩
  have hr := h.2 v hv s hs hval hlvl hne hbit
  split at hr
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    rcases hr with hbin | ⟨h1, h2, hmem, hgarb, hlts, hnp, hall⟩
    · exact Or.inl hbin
    · right
      obtain ⟨hmem2, _, hgarb2, hlits2⟩ := compactArenaPrefix_ref_mono hpre1 hle hd2 hagree hmem
      simp only [hgarb2, hlits2]
      exact ⟨h1, h2, hmem2, hgarb, hlts, hnp, hall⟩
  · rename_i hge
    simp only [hge, ↓reduceIte]; exact hr

/-- Inside `kissat_compact_arena`, any active positive-level variable has `rsnsL[v] = src` iff
its initial reason `rsns[v] = src` (assuming `src < alen`). -/
public theorem compactArenaReasonsInv_rsns_eq_src {F_cur : List (List Nat)}
    {old_cv ncv src dst alen : Nat} {inv : List (BitVec 32)}
    {ar_orig arL : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns rsnsL ws1 : List (BitVec 32)}
    (hr_inv : CompactArenaReasonsInv F_cur old_cv ncv src dst inv ar_orig arL vals lvl rsns
      rsnsL ws1)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst)
    (hsrc_lt : src < alen) (hal_lt : alen < 2 ^ 31) (hd_le : dst ≤ src)
    {v s : Nat} (hv : v < old_cv) (hs : s < 2)
    (hval : vals[2 * v + s]?.getD 0#8 = 1#8) (hlvl : 0 < (lvl[v]?.getD 0#32).toNat) :
    (rsnsL[v]?.getD 0xFFFFFFFF#32).toNat = src ↔
    (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src := by
  let r0 := rsns[v]?.getD 0xFFFFFFFF#32
  by_cases hff : r0 = 0xFFFFFFFF#32
  · have heq := hr_inv.1 v hv (Or.inl hff)
    simp only [heq]
  · by_cases hbit : (r0 &&& 0x80000000#32) ≠ 0#32
    · have heq := hr_inv.1 v hv (Or.inr (Or.inl hbit))
      simp only [heq]
    · have hbit0 : (r0 &&& 0x80000000#32) = 0#32 := by
        cases h0 : (r0 &&& 0x80000000#32) == 0#32 <;> simp_all
      have hr2 := hr_inv.2 v hv s hs hval hlvl hff hbit0
      split at hr2
      · rename_i hr0_lt
        rcases hr2 with ⟨q, _, _, _, _, _, heq_bin, _⟩ | ⟨_, _, hmem1, _⟩
        · constructor
          · intro hL
            rw [heq_bin, Option.getD_some] at hL
            have h31 :
                (((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32) ||| 0x80000000#32)[31]) = true := by
              simp
            have hf :
                ((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32) ||| 0x80000000#32).toNat < 2 ^ 31 := by
              omega
            rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hf] at h31
            cases h31
          · intro h0; change r0.toNat = src at h0; change r0.toNat < src at hr0_lt; omega
        · have hwf1 := hpreL.refs_wf _ hmem1
          constructor
          · intro hL; exfalso; omega
          · intro h0; change r0.toNat = src at h0; change r0.toNat < src at hr0_lt; omega
      · simp only [hr2]

/-- Advances `CompactArenaReasonsInv` across a skipped or untouched clause `[src .. nsrc)`. -/
public theorem compactArenaReasonsInv_step_skip {F_cur : List (List Nat)}
    {old_cv ncv src nsrc dst alen : Nat} {inv : List (BitVec 32)}
    {ar_orig arL : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns rsnsL ws1 : List (BitVec 32)}
    (hr_inv : CompactArenaReasonsInv F_cur old_cv ncv src dst inv ar_orig arL vals lvl rsns
      rsnsL ws1)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns ws1)
    (hsrc_ref : src ∈ arenaClauseRefs ar_orig alen)
    (hnsrc : nsrc = arenaNextOff ar_orig alen src)
    (hno_at_src : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ src) :
    CompactArenaReasonsInv F_cur old_cv ncv nsrc dst inv ar_orig arL vals lvl rsns rsnsL ws1 := by
  refine ⟨hr_inv.1, fun v hv s hs hval hlvl hne hbit => ?_⟩
  have hprev := hr_inv.2 v hv s hs hval hlvl hne hbit
  by_cases hlt_s : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < src
  · simp only [hlt_s, ↓reduceIte] at hprev
    have hlt_ns : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by
      have := Dense.arenaNextOff_bounds (ar := ar_orig) (alen := alen) (cref := src)
        (by have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega)
      omega
    simp only [hlt_ns, ↓reduceIte]; exact hprev
  · simp only [hlt_s, ↓reduceIte] at hprev
    have hpre_v := hpre_r v hv s hs hval hlvl hne hbit
    have hneq_s := hno_at_src v hv s hs hval hlvl
    have hgt : src < (rsns[v]?.getD 0xFFFFFFFF#32).toNat := by omega
    have hge_ns := arenaScanRefs_gt_ge_next hsrc_ref hpre_v.2.2.1 hgt
    rw [← hnsrc] at hge_ns
    have hn : ¬ (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
    simp only [hn, ↓reduceIte]; exact hprev

private theorem bv32_msb_zero_of_lt {x : BitVec 32} (hlt : x.toNat < 2 ^ 31) :
    x ≠ 0xFFFFFFFF#32 ∧ (x &&& 0x80000000#32) = 0#32 := by
  have hne : x ≠ 0xFFFFFFFF#32 := by
    intro h; rw [h] at hlt; revert hlt; decide
  have hm : (x &&& 0x80000000#32) = 0#32 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    by_cases h31 : i = 31
    · subst h31; rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hlt, Bool.false_and]
    · have hz : (0x80000000#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat,
          show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 by decide,
          Nat.testBit_two_pow]
        simp [Ne.symm h31]
      rw [hz, Bool.and_false]
  exact ⟨hne, hm⟩

private theorem nat_two_mul_xor_one (n : Nat) : (2 * n + 0) ^^^ 1 = 2 * n + 1 := by
  have hdiv : ((2 * n + 0) ^^^ 1) / 2 = (2 * n + 0) / 2 := Common.nat_xor1_div2 (2 * n + 0)
  have htb : ((2 * n + 0) ^^^ 1).testBit 0 = true := by simp
  rw [Nat.testBit_zero, decide_eq_true_eq] at htb
  omega

private theorem nat_two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n + 0 := by
  have hdiv : ((2 * n + 1) ^^^ 1) / 2 = (2 * n + 1) / 2 := Common.nat_xor1_div2 (2 * n + 1)
  have htb : ((2 * n + 1) ^^^ 1).testBit 0 = false := by simp
  rw [Nat.testBit_zero, decide_eq_false_iff_not] at htb
  omega

/-- Advances `CompactArenaReasonsInv` across a binary-promoted clause (`new_sz = 2`). -/
public theorem compactArenaReasonsInv_step_bin {F_cur : List (List Nat)}
    {old_cv ncv src nsrc dst alen : Nat} {inv : List (BitVec 32)}
    {ar_orig arL : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns rsnsL rsnsL' ws1 : List (BitVec 32)}
    {forced_v other_old : BitVec 32}
    (hr_inv : CompactArenaReasonsInv F_cur old_cv ncv src dst inv ar_orig arL vals lvl rsns
      rsnsL ws1)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns ws1)
    (hal_lt : alen < 2 ^ 31)
    (hrsns_len : old_cv ≤ rsnsL.length)
    (hsrc_ref : src ∈ arenaClauseRefs ar_orig alen)
    (hnsrc : nsrc = arenaNextOff ar_orig alen src)
    (hno_other : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat)
    (hforced : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        other_old ≠ 0xFFFFFFFF#32 ∧
        other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [2 * forced_v.toNat + s, other_old.toNat]))
    (hrsns_upd : rsnsL' =
      if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
      else rsnsL) :
    CompactArenaReasonsInv F_cur old_cv ncv nsrc dst inv ar_orig arL vals lvl rsns rsnsL' ws1 := by
  have hnb := Dense.arenaNextOff_bounds (ar := ar_orig) (alen := alen) (cref := src)
    (by have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega)
  have hsrc_lt31 : src < 2 ^ 31 := by
    have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega
  refine ⟨fun v hv hcond => ?_, fun v hv s hs hval hlvl hne hbit => ?_⟩
  · have hprev := hr_inv.1 v hv hcond
    rw [hrsns_upd]
    split
    · rename_i hfo
      obtain ⟨s0, hs0, _, hv0, hl0, hrs0, _⟩ := hforced hfo.1
      have hv_ne : v ≠ forced_v.toNat := by
        rintro rfl
        have hmsb := bv32_msb_zero_of_lt
          (by omega : (rsns[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 ^ 31)
        rcases hcond with hr0 | hbit0 | hlz | ⟨hz0, hz1⟩
        · exact hmsb.1 hr0
        · exact hbit0 hmsb.2
        · omega
        · have : s0 = 0 ∨ s0 = 1 := by omega
          rcases this with rfl | rfl
          · simp [hz0] at hv0
          · simp [hz1] at hv0
      rw [List.getElem?_set_ne (Ne.symm hv_ne)]; exact hprev
    · exact hprev
  · have hprev := hr_inv.2 v hv s hs hval hlvl hne hbit
    have hpre_v := hpre_r v hv s hs hval hlvl hne hbit
    by_cases hlt_s : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < src
    · simp only [hlt_s, ↓reduceIte] at hprev
      have hlt_ns : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
      simp only [hlt_ns, ↓reduceIte]
      have hv_eq : rsnsL'[v]? = rsnsL[v]? := by
        rw [hrsns_upd]; split
        · rename_i hfo
          obtain ⟨_, _, _, _, _, hrs0, _⟩ := hforced hfo.1
          have hne_fv : v ≠ forced_v.toNat := by intro h; subst h; omega
          rw [List.getElem?_set_ne (Ne.symm hne_fv)]
        · rfl
      rw [hv_eq]; exact hprev
    · simp only [hlt_s, ↓reduceIte] at hprev
      by_cases heq_s : (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src
      · have hlt_ns : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
        simp only [hlt_ns, ↓reduceIte]
        obtain ⟨hfn, rfl⟩ := hno_other v hv s hs hval hlvl heq_s
        obtain ⟨s0, hs0, hf_lt, hv0, hl0, hrs0, ho_ne, ho_mem, ho_nep, ho_lvl, ho_lt,
          ho_ws1, ho_ent⟩ := hforced hfn
        have hs_eq : s = s0 := by
          have hs01 : s = 0 ∨ s = 1 := by omega
          have hs001 : s0 = 0 ∨ s0 = 1 := by omega
          rcases hs01 with rfl | rfl <;> rcases hs001 with rfl | rfl <;> try rfl
          · have hff := hpre_v.1
            rw [nat_two_mul_xor_one, hv0] at hff; cases hff
          · have hff := hpre_v.1
            rw [nat_two_mul_add_one_xor_one, hv0] at hff; cases hff
        subst hs_eq
        left
        refine ⟨other_old.toNat, ?_, ho_nep, ho_lvl, ho_lt, ho_ws1, ?_, ho_ent⟩
        · rw [hrs0]; exact ho_mem
        · rw [hrsns_upd]
          split
          · rw [List.getElem?_set_self (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
          · rename_i hneg; exact absurd ⟨hfn, ho_ne⟩ hneg
      · have hgt : src < (rsns[v]?.getD 0xFFFFFFFF#32).toNat := by omega
        have hge_ns := arenaScanRefs_gt_ge_next hsrc_ref hpre_v.2.2.1 hgt
        rw [← hnsrc] at hge_ns
        have hn_ns : ¬ (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
        simp only [hn_ns, ↓reduceIte]
        have hv_eq : rsnsL'[v]? = rsnsL[v]? := by
          rw [hrsns_upd]; split
          · rename_i hfo
            obtain ⟨_, _, _, _, _, hrs0, _⟩ := hforced hfo.1
            have hne_fv : v ≠ forced_v.toNat := by intro h; subst h; omega
            rw [List.getElem?_set_ne (Ne.symm hne_fv)]
          · rfl
        rw [hv_eq]; exact hprev

/-- Advances `CompactArenaReasonsInv` across a retained arena clause (`new_sz ≥ 3`). -/
public theorem compactArenaReasonsInv_step_large {F_cur : List (List Nat)}
    {old_cv ncv src nsrc dst new_sz alen : Nat} {inv : List (BitVec 32)}
    {ar_orig arL arW : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns rsnsL rsnsL' ws1 : List (BitVec 32)}
    {forced_v : BitVec 32}
    (hr_inv : CompactArenaReasonsInv F_cur old_cv ncv src dst inv ar_orig arL vals lvl rsns
      rsnsL ws1)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns ws1)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst)
    (hpreW : CompactArenaPrefix ncv inv F_cur arW (dst + 3 + new_sz))
    (hal_lt : alen < 2 ^ 31)
    (hdst_lt31 : dst < 2 ^ 31)
    (hagree : ∀ i < dst, arW[i]? = arL[i]?)
    (hrsns_len : old_cv ≤ rsnsL.length)
    (hsrc_ref : src ∈ arenaClauseRefs ar_orig alen)
    (hnsrc : nsrc = arenaNextOff ar_orig alen src)
    (hszW : (arW[dst + 2]?.getD 0#32).toNat = new_sz)
    (hdst_mem : dst ∈ arenaScanRefs arW (dst + 3 + new_sz) 0 (dst + 3 + new_sz))
    (hno_other : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat)
    (hforced : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        (∃ np ∈ arenaClauseLits arW dst, compactUnmapLit inv np = 2 * forced_v.toNat + s) ∧
        (∀ nq ∈ arenaClauseLits arW dst,
          compactUnmapLit inv nq ∈ arenaClauseLits ar_orig src ∧
          (compactUnmapLit inv nq = 2 * forced_v.toNat + s ∨
            (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
             compactUnmapLit inv nq ≠ 2 * forced_v.toNat + s))))
    (hrsns_upd : rsnsL' =
      if forced_v ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst)
      else rsnsL) :
    CompactArenaReasonsInv F_cur old_cv ncv nsrc (dst + 3 + new_sz) inv ar_orig arW
      vals lvl rsns rsnsL' ws1 := by
  have hnb := Dense.arenaNextOff_bounds (ar := ar_orig) (alen := alen) (cref := src)
    (by have := Dense.arenaScanRefs_mem_bounds hsrc_ref; omega)
  have hr_w := compactArenaReasonsInv_congr_ar hr_inv hpreL (by omega) hpreW.dst_le hagree
  refine ⟨fun v hv hcond => ?_, fun v hv s hs hval hlvl hne hbit => ?_⟩
  · have hprev := hr_w.1 v hv hcond
    rw [hrsns_upd]
    split
    · rename_i hfn
      obtain ⟨s0, hs0, _, hv0, hl0, hrs0, _⟩ := hforced hfn
      have hv_ne : v ≠ forced_v.toNat := by
        rintro rfl
        have hmsb := bv32_msb_zero_of_lt
          (by omega : (rsns[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat < 2 ^ 31)
        rcases hcond with hr0 | hbit0 | hlz | ⟨hz0, hz1⟩
        · exact hmsb.1 hr0
        · exact hbit0 hmsb.2
        · omega
        · have : s0 = 0 ∨ s0 = 1 := by omega
          rcases this with rfl | rfl
          · simp [hz0] at hv0
          · simp [hz1] at hv0
      rw [List.getElem?_set_ne (Ne.symm hv_ne)]; exact hprev
    · exact hprev
  · have hprev := hr_w.2 v hv s hs hval hlvl hne hbit
    have hpre_v := hpre_r v hv s hs hval hlvl hne hbit
    by_cases hlt_s : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < src
    · simp only [hlt_s, ↓reduceIte] at hprev
      have hlt_ns : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
      simp only [hlt_ns, ↓reduceIte]
      have hv_eq : rsnsL'[v]? = rsnsL[v]? := by
        rw [hrsns_upd]; split
        · rename_i hfn
          obtain ⟨_, _, _, _, _, hrs0, _⟩ := hforced hfn
          have hne_fv : v ≠ forced_v.toNat := by intro h; subst h; omega
          rw [List.getElem?_set_ne (Ne.symm hne_fv)]
        · rfl
      rw [hv_eq]; exact hprev
    · simp only [hlt_s, ↓reduceIte] at hprev
      by_cases heq_s : (rsns[v]?.getD 0xFFFFFFFF#32).toNat = src
      · have hlt_ns : (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
        simp only [hlt_ns, ↓reduceIte]
        obtain ⟨hfn, rfl⟩ := hno_other v hv s hs hval hlvl heq_s
        obtain ⟨s0, hs0, hf_lt, hv0, hl0, hrs0, hnp, hall⟩ := hforced hfn
        have hs_eq : s = s0 := by
          have hs01 : s = 0 ∨ s = 1 := by omega
          have hs001 : s0 = 0 ∨ s0 = 1 := by omega
          rcases hs01 with rfl | rfl <;> rcases hs001 with rfl | rfl <;> try rfl
          · have hff := hpre_v.1
            rw [nat_two_mul_xor_one, hv0] at hff; cases hff
          · have hff := hpre_v.1
            rw [nat_two_mul_add_one_xor_one, hv0] at hff; cases hff
        subst hs_eq
        right
        have hget_dst : rsnsL'[forced_v.toNat]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 dst := by
          rw [hrsns_upd]
          split
          · rw [List.getElem?_set_self (by omega), Option.getD_some]
          · exact absurd hfn (by assumption)
        have hdst_toNat : (BitVec.ofNat 32 dst).toNat = dst := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hmsb := bv32_msb_zero_of_lt (x := BitVec.ofNat 32 dst) (by omega)
        have hgarb_d : arenaClauseGarb arW dst = false := by
          unfold arenaClauseGarb arenaHdr
          rw [hpreW.no_garb dst hdst_mem]; rfl
        have hlits_lt_d : ∀ nq ∈ arenaClauseLits arW dst, nq < 2 * ncv := by
          intro nq hnq
          have hbd : dst + 3 + arenaClauseSize arW dst ≤ arW.length := by
            unfold arenaClauseSize; rw [hszW]; exact hpreW.dst_le
          obtain ⟨j, hj, rfl⟩ := (Dense.arenaClauseLits_mem_iff hbd).mp hnq
          unfold arenaClauseSize at hj
          exact hpreW.lits_lt dst hdst_mem j hj
        rw [hget_dst, hdst_toNat]
        refine ⟨hmsb.1, hmsb.2, hdst_mem, hgarb_d, hlits_lt_d, hnp, fun nq hnq => ?_⟩
        obtain ⟨hm_l, hrest⟩ := hall nq hnq
        rw [hrs0]; exact ⟨hm_l, hrest⟩
      · have hgt : src < (rsns[v]?.getD 0xFFFFFFFF#32).toNat := by omega
        have hge_ns := arenaScanRefs_gt_ge_next hsrc_ref hpre_v.2.2.1 hgt
        rw [← hnsrc] at hge_ns
        have hn_ns : ¬ (rsns[v]?.getD 0xFFFFFFFF#32).toNat < nsrc := by omega
        simp only [hn_ns, ↓reduceIte]
        have hv_eq : rsnsL'[v]? = rsnsL[v]? := by
          rw [hrsns_upd]; split
          · rename_i hfn
            obtain ⟨_, _, _, _, _, hrs0, _⟩ := hforced hfn
            have hne_fv : v ≠ forced_v.toNat := by intro h; subst h; omega
            rw [List.getElem?_set_ne (Ne.symm hne_fv)]
          · rfl
        rw [hv_eq]; exact hprev

/-- Promotes final `CompactArenaReasonsInv` into `CompactReasonPost`. -/
public theorem compactArenaReasonsInv_to_post {F_cur : List (List Nat)}
    {old_cv ncv src dst alen : Nat} {inv : List (BitVec 32)} {ar_orig arE : List (BitVec 32)}
    {vals : List (BitVec 8)} {lvl rsns rsnsE ws1 : List (BitVec 32)}
    (hr_inv : CompactArenaReasonsInv F_cur old_cv ncv src dst inv ar_orig arE vals lvl rsns
      rsnsE ws1)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns ws1)
    (hdone : ∀ r ∈ arenaClauseRefs ar_orig alen, r < src) :
    CompactReasonPost F_cur old_cv ncv inv dst ar_orig arE vals lvl rsns rsnsE ws1 := by
  refine ⟨hr_inv.1, fun v hv s hs hval hlvl hne hbit => ?_⟩
  have hpre_v := hpre_r v hv s hs hval hlvl hne hbit
  have hr_lt := hdone _ hpre_v.2.2.1
  have hr := hr_inv.2 v hv s hs hval hlvl hne hbit
  simp only [hr_lt, ↓reduceIte] at hr
  exact hr

end LeanQbe.T.Examples.Kissat.Proofs.Compact
