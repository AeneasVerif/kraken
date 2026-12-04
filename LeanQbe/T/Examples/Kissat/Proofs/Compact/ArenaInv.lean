/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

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
public theorem compactUnmapBinSliceOk_append_bin {ncv : Nat} {inv : List (BitVec 32)}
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

end LeanQbe.T.Examples.Kissat.Proofs.Compact
