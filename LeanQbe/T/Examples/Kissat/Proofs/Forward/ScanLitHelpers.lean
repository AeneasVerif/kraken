/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Helpers & Sub-Phase WP Lemmas for `kissat_forward_scan_literal`
(`Proofs.Forward.ScanLitHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Header Helper & Loop Invariants -/

/-- Header with updated `(arena_garbage, wusable, ant_sz)` fields. -/
public noncomputable abbrev slHdr (h : FullHdr) (ag wu asz : BitVec 64) : FullHdr :=
  ((h.set_arena_garbage ag).set_wusable wu).set_ant_sz asz

public theorem slHdr_self (h : FullHdr) :
    slHdr h h.arena_garbage h.wusable h.ant_sz = h := by
  cases h; rfl

public theorem slHdr_frame (h : FullHdr) (ag wu asz : BitVec 64) :
    DenseHdrFrame h (slHdr h ag wu asz) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem slHdr_set_ag (h : FullHdr) (ag0 wu0 asz0 ag1 : BitVec 64) :
    (slHdr h ag0 wu0 asz0).set_arena_garbage ag1 = slHdr h ag1 wu0 asz0 := by
  cases h; rfl

public theorem slHdr_set_wu (h : FullHdr) (ag0 wu0 asz0 wu1 : BitVec 64) :
    (slHdr h ag0 wu0 asz0).set_wusable wu1 = slHdr h ag0 wu1 asz0 := by
  cases h; rfl

public theorem slHdr_set_asz (h : FullHdr) (ag0 wu0 asz0 asz1 : BitVec 64) :
    (slHdr h ag0 wu0 asz0).set_ant_sz asz1 = slHdr h ag0 wu0 asz1 := by
  cases h; rfl

public theorem sl_ok_of_hdr {h : FullHdr} {ag0 wu0 asz0 ag1 wu1 asz1 : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk occ : List (BitVec 32)}
    (hok : ScanLitOk (slHdr h ag0 wu0 asz0) vals lm fl ar wvec wstk occ) :
    ScanLitOk (slHdr h ag1 wu1 asz1) vals lm fl ar wvec wstk occ :=
  { max_vars_lt := hok.max_vars_lt
    arena_cap_lt := hok.arena_cap_lt
    wcap_lt := hok.wcap_lt
    cur_vars_le := hok.cur_vars_le
    arena_len_le := hok.arena_len_le
    wlen_le := hok.wlen_le
    vals_len := hok.vals_len
    lm_len := hok.lm_len
    fl_len := hok.fl_len
    ar_len := hok.ar_len
    wvec_len := hok.wvec_len
    wstk_len := hok.wstk_len
    occ_len := hok.occ_len
    dense_nz := hok.dense_nz }

public theorem sl_ok_to_base {h : FullHdr} {ag wu asz : BitVec 64}
    {vals lm : List (BitVec 8)} {fl ar wvec wstk occ : List (BitVec 32)}
    (hok : ScanLitOk (slHdr h ag wu asz) vals lm fl ar wvec wstk occ) :
    ScanLitOk h vals lm fl ar wvec wstk occ :=
  { max_vars_lt := hok.max_vars_lt
    arena_cap_lt := hok.arena_cap_lt
    wcap_lt := hok.wcap_lt
    cur_vars_le := hok.cur_vars_le
    arena_len_le := hok.arena_len_le
    wlen_le := hok.wlen_le
    vals_len := hok.vals_len
    lm_len := hok.lm_len
    fl_len := hok.fl_len
    ar_len := hok.ar_len
    wvec_len := hok.wvec_len
    wstk_len := hok.wstk_len
    occ_len := hok.occ_len
    dense_nz := hok.dense_nz }

/-- Result soundness for `kissat_forward_scan_literal`. -/
public abbrev ScanResOk (F_cur : List (List Nat)) (lm : List (BitVec 8))
    (ar0 : List (BitVec 32)) (cref res : BitVec 32) : Prop :=
  res = 0xFFFFFFFF#32 ∨ res = 0xFFFFFFFE#32 ∨
    (res.toNat ∈ arenaClauseLits ar0 cref.toNat ∧
      lm[res.toNat]?.getD 0#8 ≠ 0#8 ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((arenaClauseLits ar0 cref.toNat).filter (· != res.toNat))))

/-- Main loop invariant of `kissat_forward_scan_literal` over `(ag, fl, ar, wstk)`. -/
@[expose] public def ScanLoopInv (h : FullHdr) (F_cur : List (List Nat))
    (vals lm : List (BitVec 8)) (ar0 wvec0 wstk0 occ : List (BitVec 32))
    (cref scan_lit : BitVec 32) (off_s end_s p q : Nat)
    (ag : BitVec 64) (fl ar wstk : List (BitVec 32)) : Prop :=
  ScanLitOk (slHdr h ag h.wusable h.ant_sz) vals lm fl ar wvec0 wstk occ ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  ArenaVarsNodup h.arena_len.toNat ar ∧
  Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat ∧
  arenaHdr ar cref.toNat = arenaHdr ar0 cref.toNat ∧
  arenaClauseGarb ar cref.toNat = false ∧
  arenaClauseSize ar cref.toNat = arenaClauseSize ar0 cref.toNat ∧
  arenaClauseLits ar cref.toNat = arenaClauseLits ar0 cref.toNat ∧
  off_s ≤ q ∧ q ≤ p ∧ p ≤ end_s ∧
  (∀ idx, idx < off_s ∨ end_s ≤ idx → wstk[idx]? = wstk0[idx]?) ∧
  (∀ idx, p ≤ idx → idx < end_s → wstk[idx]? = wstk0[idx]?) ∧
  DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk scan_lit.toNat
    off_s (q - off_s) ∧
  DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk scan_lit.toNat
    p (end_s - p)

/-- Post-compaction invariant (before adding `steps` to `ant_sz`). -/
@[expose] public def ScanPostOk (h : FullHdr) (F_cur : List (List Nat))
    (vals lm : List (BitVec 8)) (ar0 : List (BitVec 32)) (cref : BitVec 32)
    (ag wu : BitVec 64) (fl ar wvec wstk occ : List (BitVec 32)) : Prop :=
  ScanLitOk (slHdr h ag wu h.ant_sz) vals lm fl ar wvec wstk occ ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
  DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk ∧
  ArenaVarsNodup h.arena_len.toNat ar ∧
  Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar h.arena_len.toNat) ar ∧
  arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat ∧
  arenaHdr ar cref.toNat = arenaHdr ar0 cref.toNat ∧
  arenaClauseGarb ar cref.toNat = false ∧
  arenaClauseSize ar cref.toNat = arenaClauseSize ar0 cref.toNat ∧
  arenaClauseLits ar cref.toNat = arenaClauseLits ar0 cref.toNat

/-- Inner `j < dsz` literal-scan loop invariant. -/
@[expose] public def OccJLoopInv (vals lm : List (BitVec 8)) (ar0 ar : List (BitVec 32))
    (cref cr dsz cand_j j : BitVec 32) : Prop :=
  j.toNat ≤ dsz.toNat ∧
  (cand_j = 0xFFFFFFFF#32 → ∀ t < j.toNat,
    let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
    dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8) ∧
  (cand_j ≠ 0xFFFFFFFF#32 →
    cand_j.toNat ∈ arenaClauseLits ar0 cref.toNat ∧
    lm[cand_j.toNat]?.getD 0#8 ≠ 0#8 ∧
    cand_j.toNat ^^^ 1 ∈ arenaClauseLits ar cr.toNat ∧
    ∀ t < j.toNat,
      let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
      dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
      dl = cand_j.toNat ^^^ 1)

/-- Postcondition of the inner `j < dsz` literal-scan loop. -/
@[expose] public def OccJPost (F : FwdExtraFrame) (hp : BitVec 64) (h : FullHdr)
    (F_cur : List (List Nat)) (vals lm : List (BitVec 8))
    (ar0 wvec0 wstk0 occ ar : List (BitVec 32)) (cref scan_lit cr dsz : BitVec 32)
    (off_s end_s p q : Nat) (R : Mem 64 → Prop) (mp : Mem 64)
    (miss_b cand_b : BitVec 32) (sat_cr_b : Bool) (j_b : BitVec 32) (ms : Mem 64) : Prop :=
  (sat_cr_b = true → ∃ ag' fl' ar' wstk',
    ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s (p + 2) q
      ag' fl' ar' wstk' ∧
    (Eq ((slHdr h ag' h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena ar' ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk' ⋆ F hp (slHdr h ag' h.wusable h.ant_sz) ⋆ R) ms) ∧
  (sat_cr_b = false → ms = mp ∧
    (miss_b = 0#32 → j_b = dsz ∧ (cand_b ≠ 0xFFFFFFFF#32 →
      cand_b.toNat ∈ arenaClauseLits ar0 cref.toNat ∧
      lm[cand_b.toNat]?.getD 0#8 ≠ 0#8 ∧
      cand_b.toNat ^^^ 1 ∈ arenaClauseLits ar cr.toNat ∧
      ∀ t < dsz.toNat,
        let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
        dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
        dl = cand_b.toNat ^^^ 1)))

/-! ## 2. Pure Step & Preservation Lemmas -/

public theorem sl_mem_clause_lits_iff {ar : List (BitVec 32)} {cr l : Nat}
    (hbd : cr + 3 + arenaClauseSize ar cr ≤ ar.length) :
    l ∈ arenaClauseLits ar cr ↔
      ∃ t < arenaClauseSize ar cr, (ar[cr + 3 + t]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [List.mem_iff_getElem] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    have htl : t < arenaClauseSize ar cr := by
      simp [List.length_take, List.length_drop] at ht; omega
    have hlt_ar : cr + 3 + t < ar.length := by omega
    refine ⟨t, htl, ?_⟩
    rw [List.getElem?_eq_getElem hlt_ar, Option.getD_some, ← hxt]
    simp [List.getElem_take, List.getElem_drop]
  · rintro ⟨t, ht, hget⟩
    have hlt_ar : cr + 3 + t < ar.length := by omega
    rw [List.getElem?_eq_getElem hlt_ar, Option.getD_some] at hget
    refine ⟨ar[cr + 3 + t]'hlt_ar, ?_, hget⟩
    rw [List.mem_iff_getElem]
    refine ⟨t, by simp [List.length_take, List.length_drop]; omega, ?_⟩
    simp [List.getElem_take, List.getElem_drop]

public theorem sl_push_bin {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag : BitVec 64}
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (hp_lt : p < end_s) (hp_ws : p < wstk.length)
    (hflag : (wstk[p]'hp_ws &&& 0x80000000#32) ≠ 0#32) :
    let w0 := wstk[p]'hp_ws
    q < wstk.length ∧ w0 ≠ 0xFFFFFFFF#32 ∧
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [scan_lit.toNat, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s (p + 1) (q + 1)
      ag fl ar (wstk.set q w0) := by
  obtain ⟨hok, ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, hq_ge, hq_le, hp_le, hout, hrem,
    hpref, hsuf⟩ := hinv
  have hwp : wstk[p]? = some (wstk[p]'hp_ws) := List.getElem?_eq_getElem hp_ws
  have hne : wstk[p]'hp_ws ≠ 0xFFFFFFFF#32 := by
    have hns := denseWatchSliceOk_ne_sentinel hsuf 0 (by omega)
    simpa [hwp] using hns
  obtain ⟨_, hot_lt, hent, hsuf'⟩ := denseSlice_step_bin hsuf (by omega) hwp hflag
  have hq_ws : q < wstk.length := by omega
  let wstk2 := wstk.set q (wstk[p]'hp_ws)
  refine ⟨hq_ws, hne, hot_lt, hent,
    { hok with wstk_len := by simp [hok.wstk_len] },
    ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, by omega, by omega, by omega,
    fun idx hidx => by rw [List.getElem?_set_ne (by omega)]; exact hout idx hidx,
    fun idx hi1 hi2 => by
      rw [List.getElem?_set_ne (by omega)]; exact hrem idx (by omega) hi2,
    ?_, ?_⟩
  · rw [show q + 1 - off_s = (q - off_s) + 1 by omega]
    have hqs : wstk2[off_s + (q - off_s)]? = some (wstk[p]'hp_ws) := by
      dsimp only [wstk2]; rw [show off_s + (q - off_s) = q by omega]
      exact List.getElem?_set_self hq_ws
    exact denseWatchSliceOk_append_bin
      (fun k hk => List.getElem?_set_ne (by omega))
      hpref hqs hflag hne hot_lt hent
  · rw [show end_s - (p + 1) = end_s - p - 1 by omega]
    exact denseWatchSliceOk_relocate
      (fun k hk => List.getElem?_set_ne (by omega))
      hsuf'

public theorem sl_occ_info {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag : BitVec 64}
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (hp_lt : p < end_s) (hp_ws : p < wstk.length)
    (hflag : (wstk[p]'hp_ws &&& 0x80000000#32) = 0#32) :
    p + 1 < end_s ∧
    ∀ (hp1_ws : p + 1 < wstk.length),
      let w0 := wstk[p]'hp_ws
      let cr := wstk[p + 1]'hp1_ws
      cr.toNat < 0x80000000 ∧ cr.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s (p + 2) q
        ag fl ar wstk ∧
      q + 1 < wstk.length ∧
      ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s (p + 2) (q + 2)
        ag fl ar ((wstk.set q w0).set (q + 1) cr) := by
  obtain ⟨hok, ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, hq_ge, hq_le, hp_le, hout, hrem,
    hpref, hsuf⟩ := hinv
  have hwp : wstk[p]? = some (wstk[p]'hp_ws) := List.getElem?_eq_getElem hp_ws
  obtain ⟨cr, h2le, hcr_s, hw0_ge3, hcr_lt, hcr_mem, hsuf'⟩ :=
    denseSlice_step_occ hsuf (by omega) hwp hflag
  refine ⟨by omega, fun hp1_ws => ?_⟩
  have hcr_val : wstk[p + 1]'hp1_ws = cr := by
    rw [List.getElem?_eq_getElem hp1_ws] at hcr_s; exact Option.some.inj hcr_s
  have hq_ws : q < wstk.length := by omega
  have hq1_ws : q + 1 < wstk.length := by omega
  have hsuf2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk scan_lit.toNat
      (p + 2) (end_s - (p + 2)) :=
    denseSlice_congr rfl (by omega) hsuf'
  have hskip : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s (p + 2) q
      ag fl ar wstk :=
    ⟨hok, ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, hq_ge, by omega, by omega, hout,
      fun idx hi1 hi2 => hrem idx (by omega) hi2, hpref, hsuf2⟩
  let wstk2 := (wstk.set q (wstk[p]'hp_ws)).set (q + 1) (wstk[p + 1]'hp1_ws)
  have hpush : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s
      (p + 2) (q + 2) ag fl ar wstk2 :=
    ⟨{ hok with wstk_len := by simp [wstk2, hok.wstk_len] },
      ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, by omega, by omega, by omega,
      fun idx hidx => by
        dsimp only [wstk2]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hout idx hidx,
      fun idx hi1 hi2 => by
        dsimp only [wstk2]
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hrem idx (by omega) hi2,
      by
        rw [show q + 2 - off_s = (q - off_s) + 2 by omega]
        have hq0 : wstk2[off_s + (q - off_s)]? = some (wstk[p]'hp_ws) := by
          dsimp only [wstk2]
          rw [show off_s + (q - off_s) = q by omega, List.getElem?_set_ne (by omega),
            List.getElem?_set_self hq_ws]
        have hq1 : wstk2[off_s + (q - off_s) + 1]? = some cr := by
          dsimp only [wstk2]
          rw [show off_s + (q - off_s) + 1 = q + 1 by omega,
            List.getElem?_set_self (by simp [hq1_ws]), hcr_val]
        exact denseWatchSliceOk_append_occ
          (fun k hk => by
            dsimp only [wstk2]
            rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
          hpref hq0 hq1 hflag hw0_ge3 hcr_lt hcr_mem,
      denseWatchSliceOk_relocate
        (fun k hk => by
          dsimp only [wstk2]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)])
        hsuf2⟩
  exact ⟨hcr_val.symm ▸ hcr_lt, hcr_val.symm ▸ hcr_mem, hskip, hq1_ws, hpush⟩

public theorem sl_mark_garb {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag ag' : BitVec 64}
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    {cr : Nat} (hcr : cr ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hne : cr ≠ cref.toNat) :
    let ar' := ar.set cr (arenaHdr ar cr ||| 0x00080000#32)
    ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag' fl ar' wstk := by
  obtain ⟨hok, ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, hq_ge, hq_le, hp_le, hout, hrem,
    hpref, hsuf⟩ := hinv
  have hal_le : h.arena_len.toNat ≤ ar.length := by rw [hok.ar_len]; exact hok.arena_len_le
  have hmg := arenaClausesInv_markGarb hal_le ha hcr
  have hnd' := hmg.2.2.1 hnd
  have hsrch' : Spec.Arena.arenaLargeSrchOk
      (arenaClauseRefs (ar.set cr (arenaHdr ar cr ||| 0x00080000#32)) h.arena_len.toNat)
      (ar.set cr (arenaHdr ar cr ||| 0x00080000#32)) :=
    arenaLargeSrchOk_markGarb hal_le ha hcr hsrch
  have href_ar : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := hrefs.symm ▸ href0
  have hwf_cr := ha.refs_wf cr hcr
  have hwf_ref := ha.refs_wf cref.toNat href_ar
  have hdisj : cref.toNat + 3 + arenaClauseSize ar cref.toNat ≤ cr ∨ cr + 3 ≤ cref.toNat := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (by have := arenaScanRefs_disjoint hcr href_ar hlt; omega)
    · exact Or.inl (by have := arenaScanRefs_disjoint href_ar hcr hgt; omega)
  let ar' := ar.set cr (arenaHdr ar cr ||| 0x00080000#32)
  have hhdr' : arenaHdr ar' cref.toNat = arenaHdr ar cref.toNat := by
    unfold arenaHdr; exact congrArg (·.getD 0#32) (List.getElem?_set_ne hne)
  have hgb' : arenaClauseGarb ar' cref.toNat = arenaClauseGarb ar cref.toNat := by
    unfold arenaClauseGarb; rw [hhdr']
  have hsz' : arenaClauseSize ar' cref.toNat = arenaClauseSize ar cref.toNat := by
    unfold arenaClauseSize
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (List.getElem?_set_ne (by omega : cr ≠ cref.toNat + 2))
  have hbd1 : cref.toNat + 3 + arenaClauseSize ar cref.toNat ≤ ar.length := by omega
  have hbd2 : cref.toNat + 3 + arenaClauseSize ar' cref.toNat ≤ ar'.length := by
    rw [hsz', List.length_set]; exact hbd1
  have hlits' : arenaClauseLits ar' cref.toNat = arenaClauseLits ar cref.toNat :=
    arenaClauseLits_eq_of_hold hbd1 hbd2 hsz' fun k hk => List.getElem?_set_ne (by omega)
  exact ⟨{ sl_ok_of_hdr (ag1 := ag') hok with
      ar_len := by
        show ar'.length = h.arena_cap.toNat
        dsimp only [ar']; rw [List.length_set, (sl_ok_to_base hok).ar_len] },
    hmg.2.1, hnd', hsrch', hmg.1.trans hrefs, hhdr'.trans hhdr, hgb'.trans hng,
    hsz'.trans hsz, hlits'.trans hlits, hq_ge, hq_le, hp_le, hout, hrem,
    denseWatchSliceOk_congr_refs hmg.1 hpref,
    denseWatchSliceOk_congr_refs hmg.1 hsuf⟩

public theorem sl_with_flags {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl fl' ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag : BitVec 64}
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (hfl' : fl'.length = h.max_vars.toNat) :
    ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl' ar wstk := by
  obtain ⟨hok, rest⟩ := hinv
  exact ⟨{ hok with fl_len := hfl' }, rest⟩

public theorem sl_finalize_shrink {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ occ' fl ar wstk wstk_c : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q q_fin : Nat} {ag wu' : BitVec 64}
    (hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar0 wvec0 wstk0)
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (hsl : scan_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_eq : off_s = watchOff wvec0 scan_lit.toNat)
    (hsz_eq : end_s - off_s = watchSize wvec0 scan_lit.toNat)
    (hwl : wstk_c.length = h.wcap.toNat) (hocc' : occ'.length = 2 * h.max_vars.toNat)
    (hq_ge : off_s ≤ q_fin) (hq_ge_q : q ≤ q_fin)
    (hq_le : q_fin ≤ end_s) (hq_fin_eq : q_fin - q = end_s - p)
    (hout : ∀ idx, idx < off_s ∨ end_s ≤ idx → wstk_c[idx]? = wstk0[idx]?)
    (hpref_c : ∀ idx < q - off_s, wstk_c[off_s + idx]? = wstk[off_s + idx]?)
    (hsuf_c : ∀ idx < end_s - p, wstk_c[q + idx]? = wstk[p + idx]?) :
    let wvec' := wvec0.set (2 * scan_lit.toNat + 1) (BitVec.ofNat 32 (q_fin - off_s))
    ScanPostOk h F_cur vals lm ar0 cref ag wu' fl ar wvec' wstk_c occ' := by
  obtain ⟨hok, ha, hnd, hsrch, hrefs, hhdr, hng, hsz, hlits, hq_ge0, hq_le0, hp_le0, _, _,
    hpref0, hsuf0⟩ := hinv
  have hokb := sl_ok_to_base hok
  have hmx := hokb.max_vars_lt; have hwc := hokb.wcap_lt; have hcv := hokb.cur_vars_le
  have hwl0 := hokb.wlen_le; have hwv0 := hokb.wvec_len
  unfold dimacsBound at hmx hwc
  have h2l1 : 2 * scan_lit.toNat + 1 < wvec0.length := by rw [hwv0]; omega
  have hnsz_le : q_fin - off_s ≤ watchSize wvec0 scan_lit.toNat := by omega
  have hnsz32 : q_fin - off_s < 2 ^ 32 := by
    have := hdw0.layout.bounds scan_lit.toNat hsl; omega
  have h1 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk_c scan_lit.toNat
      off_s (q - off_s) :=
    denseWatchSliceOk_relocate (fun idx hi => hpref_c idx hi) hpref0
  have h2 : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk_c scan_lit.toNat
      (off_s + (q - off_s)) (end_s - p) := by
    rw [show off_s + (q - off_s) = q by omega]
    exact denseWatchSliceOk_relocate (fun idx hi => hsuf_c idx hi) hsuf0
  have hcat : DenseWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat ar wstk_c scan_lit.toNat
      off_s (q_fin - off_s) := by
    rw [show q_fin - off_s = (q - off_s) + (end_s - p) by omega]
    exact denseWatchSliceOk_append h1 h2
  have hns_cat : ∀ idx < q_fin - off_s, wstk_c[watchOff wvec0 scan_lit.toNat + idx]? ≠
      some 0xFFFFFFFF#32 := by
    rw [← hoff_eq]; exact denseWatchSliceOk_ne_sentinel hcat
  have hlay' := watchStackLayout_shrink_slice hdw0.layout hsl h2l1 hnsz_le hnsz32
    (fun idx hidx => by rw [← hoff_eq, ← hsz_eq] at hidx; exact hout idx (by omega))
    hns_cat
  let wvec' := wvec0.set (2 * scan_lit.toNat + 1) (BitVec.ofNat 32 (q_fin - off_s))
  have hdw' : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      ar wvec' wstk_c := by
    refine ⟨hlay', fun j hj => ?_⟩
    have hoff_j : watchOff wvec' j = watchOff wvec0 j := by
      unfold watchOff; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
    rw [hoff_j]
    by_cases hje : j = scan_lit.toNat
    · subst hje
      have hsz_j : watchSize wvec' scan_lit.toNat = q_fin - off_s := by
        unfold watchSize; dsimp only [wvec']
        rw [List.getElem?_set_self h2l1, Option.getD_some, bv32_ofNat_toNat hnsz32]
      rw [hsz_j, ← hoff_eq]; exact hcat
    · have hsz_j : watchSize wvec' j = watchSize wvec0 j := by
        unfold watchSize; dsimp only [wvec']; rw [List.getElem?_set_ne (by omega)]
      rw [hsz_j]
      have hsl0 := denseWatchSliceOk_congr_refs hrefs (hdw0.slices j hj)
      by_cases hpos : 0 < watchSize wvec0 j
      · by_cases hpos_s : 0 < watchSize wvec0 scan_lit.toNat
        · have hdisj := hdw0.layout.disjoint j scan_lit.toNat hj hsl hje hpos hpos_s
          exact denseWatchSliceOk_relocate (fun idx hi =>
            hout (watchOff wvec0 j + idx) (by omega)) hsl0
        · have hze : end_s = off_s := by omega
          exact denseWatchSliceOk_relocate (fun idx hi =>
            hout (watchOff wvec0 j + idx) (by omega)) hsl0
      · have hz : watchSize wvec0 j = 0 := by omega
        rw [hz]; exact .empty
  exact ⟨{ sl_ok_of_hdr (wu1 := wu') hok with
      wvec_len := by
        show wvec'.length = 4 * h.max_vars.toNat
        dsimp only [wvec']; rw [List.length_set, hwv0],
      wstk_len := hwl,
      occ_len := hocc' },
    ha, hdw', hnd, hsrch, hrefs, hhdr, hng, hsz, hlits⟩

public theorem sl_finalize_eq {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl ar wstk : List (BitVec 32)}
    {cref scan_lit : BitVec 32} {off_s end_s p q : Nat} {ag : BitVec 64}
    (hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar0 wvec0 wstk0)
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s p q
      ag fl ar wstk)
    (hsl : scan_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_eq : off_s = watchOff wvec0 scan_lit.toNat)
    (hsz_eq : end_s - off_s = watchSize wvec0 scan_lit.toNat) (heq : p = q) :
    ScanPostOk h F_cur vals lm ar0 cref ag h.wusable fl ar wvec0 wstk occ := by
  subst heq
  have hokb := sl_ok_to_base hinv.1
  have hmx := hokb.max_vars_lt; have hcv := hokb.cur_vars_le; have hwv0 := hokb.wvec_len
  unfold dimacsBound at hmx
  have h2l1 : 2 * scan_lit.toNat + 1 < wvec0.length := by rw [hwv0]; omega
  have hs := sl_finalize_shrink hdw0 hinv hsl hoff_eq hsz_eq (wstk_c := wstk)
    (occ' := occ) (wu' := h.wusable) (q_fin := end_s) hokb.wstk_len hokb.occ_len
    (by have := hinv.2.2.2.2.2.2.2.2.2.1; have := hinv.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (by have := hinv.2.2.2.2.2.2.2.2.2.2.2.1; omega) (Nat.le_refl _) rfl
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ _ => rfl) (fun _ _ => rfl)
  have hwv_self : wvec0.set (2 * scan_lit.toNat + 1) (BitVec.ofNat 32 (end_s - off_s)) = wvec0 := by
    rw [hsz_eq]; unfold watchSize
    rw [List.getElem?_eq_getElem h2l1, Option.getD_some, BitVec.ofNat_toNat]
    simp [BitVec.setWidth_eq]
  dsimp only at hs; rw [hwv_self] at hs; exact hs

public theorem sl_occ_subsumed {h : FullHdr} {F_cur : List (List Nat)}
    {vals : List (BitVec 8)} {ar0 ar : List (BitVec 32)} {cref cr dsz cand_b : BitVec 32}
    (hvs : Level0ValsSound F_cur h.cur_vars.toNat vals)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar)
    (hnd : ArenaVarsNodup h.arena_len.toNat ar)
    (hrefs : arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs ar0 h.arena_len.toNat)
    (hlits : arenaClauseLits ar cref.toNat = arenaClauseLits ar0 cref.toNat)
    (href0 : cref.toNat ∈ arenaClauseRefs ar0 h.arena_len.toNat)
    (hng0 : arenaClauseGarb ar cref.toNat = false)
    (hcr_lt : cr.toNat + 3 + dsz.toNat ≤ ar.length)
    (href_cr : cr.toNat ∈ arenaClauseRefs ar h.arena_len.toNat)
    (hng_cr : arenaClauseGarb ar cr.toNat = false)
    (hdsz : dsz.toNat = arenaClauseSize ar cr.toNat)
    (hnegD : cand_b.toNat ^^^ 1 ∈ arenaClauseLits ar cr.toNat)
    (hallD : ∀ t < dsz.toNat,
      let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
      dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8 ∨
      dl = cand_b.toNat ^^^ 1) :
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((arenaClauseLits ar0 cref.toNat).filter (· != cand_b.toNat))) := by
  have href_ar : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat := hrefs.symm ▸ href0
  have hcl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar0 cref.toNat)) :=
    hlits ▸ ha.entails cref.toNat href_ar hng0
  have hD_ent := ha.entails cr.toNat href_cr hng_cr
  have hD_lt := ha.lits_lt cr.toNat href_cr hng_cr
  have hD_nd := hnd cr.toNat href_cr hng_cr
  have hne_cand : cand_b.toNat ∉ arenaClauseLits ar cr.toNat := by
    have h1 := nodup_div2_no_taut hD_nd hnegD
    have h2 : cand_b.toNat ^^^ 1 ^^^ 1 = cand_b.toNat := litNeg_litNeg cand_b.toNat
    rwa [h2] at h1
  refine fwd_scan_large_strengthen hcl_ent hD_ent (fun dl hdl => ?_)
  have hbd : cr.toNat + 3 + arenaClauseSize ar cr.toNat ≤ ar.length := by rw [← hdsz]; exact hcr_lt
  obtain ⟨t, ht, hteq⟩ := (sl_mem_clause_lits_iff hbd).mp hdl
  have ht' : t < dsz.toNat := by rw [hdsz]; exact ht
  rcases hallD t ht' with hmem | hff | heq
  · rw [hteq] at hmem
    exact Or.inl ⟨hmem, fun h => hne_cand (h ▸ hdl)⟩
  · rw [hteq] at hff
    exact Or.inr (Or.inl (hvs.false_sound dl (hD_lt dl hdl) hff))
  · rw [hteq] at heq
    exact Or.inr (Or.inr heq)

public theorem sl_j_keep {vals lm : List (BitVec 8)} {ar0 ar : List (BitVec 32)}
    {cref cr dsz cand_j j dl : BitVec 32}
    (hinv : OccJLoopInv vals lm ar0 ar cref cr dsz cand_j j)
    (hdl_eq : ar[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl)
    (hok : dl.toNat ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl.toNat]?.getD 0#8 = 0xFF#8)
    (hj1_le : j.toNat + 1 ≤ dsz.toNat) :
    OccJLoopInv vals lm ar0 ar cref cr dsz cand_j (j + 1#32) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind
  refine ⟨by omega, fun hcn t ht => ?_, fun hcs => ?_⟩
  · rw [hj1] at ht; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
    · exact hinv.2.1 hcn t h
    · subst h; rw [hdl_eq]; exact hok
  · obtain ⟨hmC, hlmC, hnD, hall⟩ := hinv.2.2 hcs
    refine ⟨hmC, hlmC, hnD, fun t ht => ?_⟩
    rw [hj1] at ht; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
    · exact hall t h
    · subst h; rw [hdl_eq]; exact hok.imp id Or.inl

public theorem sl_j_cand {vals lm : List (BitVec 8)} {ar0 ar : List (BitVec 32)}
    {cref cr dsz j dl : BitVec 32}
    (hc_none : ∀ t < j.toNat,
      let dl := (ar[cr.toNat + 3 + t]?.getD 0#32).toNat
      dl ∈ arenaClauseLits ar0 cref.toNat ∨ vals[dl]?.getD 0#8 = 0xFF#8)
    (hdl_eq : ar[cr.toNat + 3 + j.toNat]?.getD 0#32 = dl)
    (hmem_dln : (dl ^^^ 1#32).toNat ∈ arenaClauseLits ar0 cref.toNat)
    (hlm_dln : lm[(dl ^^^ 1#32).toNat]?.getD 0#8 ≠ 0#8)
    (hdl_memD : dl.toNat ∈ arenaClauseLits ar cr.toNat)
    (hne_ff : (dl ^^^ 1#32) ≠ 0xFFFFFFFF#32) (hj1_le : j.toNat + 1 ≤ dsz.toNat) :
    OccJLoopInv vals lm ar0 ar cref cr dsz (dl ^^^ 1#32) (j + 1#32) := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := by grind
  have hneg_eq : (dl ^^^ 1#32).toNat ^^^ 1 = dl.toNat := by
    change (dl.toNat ^^^ 1) ^^^ 1 = dl.toNat; exact litNeg_litNeg dl.toNat
  refine ⟨by omega, fun h => absurd h hne_ff, fun _ =>
    ⟨hmem_dln, hlm_dln, by rw [hneg_eq]; exact hdl_memD, fun t ht => ?_⟩⟩
  rw [hj1] at ht; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with h | h
  · exact (hc_none t h).imp id Or.inl
  · subst h; rw [hdl_eq]; exact Or.inr (Or.inr hneg_eq.symm)

/-! ## 3. Factored WP Sub-Phases (`slGarbFlagsExpr` & `slCompactExpr`) -/

/-- Inner flag-marking loop when a clause `cr` is found satisfied (`Src/Forward.lean:353-358`). -/
@[expose] public def slGarbFlagsExpr {V : Ty → Type} {K : List Ty → Type}
    (par pvals pfl : V i64) (cr dsz cand_j j : V i32)
    (Bj : K [i32, i32, .bool, i32]) : Expr V K [i32] :=
  Expr.group (sig := [[i32]]) (fun Jm =>
    Blocks.cons (fun (mj, ()) =>
      Expr.let_ (Op.mk (.cmp .ult i32 .bool rfl) (Arg.var mj, Arg.var dsz, ())) (fun (bm, ()) =>
      Expr.jnz (Arg.var bm)
        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var cr, ())) (fun (cr64, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var cr64, Arg.imm 3, ())) (fun (c3, ()) =>
        Expr.let_ (Op.mk (.zext 32 64) (Arg.var mj, ())) (fun (mj64, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var c3, Arg.var mj64, ())) (fun (idx, ()) =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var idx, Arg.imm 4, ())) (fun (off, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var par, Arg.var off, ())) (fun (addr, ()) =>
        Expr.load i32 (Arg.var addr) (fun ml =>
        Expr.group (sig := [[]]) (fun _ =>
          Blocks.cons (fun _ =>
            Expr.let_ (Op.mk (.add i32) (Arg.var mj, Arg.imm 1, ())) (fun (mj1, ()) =>
            Expr.jump Jm.fst (Arg.var mj1, ()))) Blocks.nil)
          (fun Jin =>
          Expr.let_ (Op.mk (.zext 32 64) (Arg.var ml, ())) (fun (ml64, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pvals, Arg.var ml64, ())) (fun (va, ()) =>
          Expr.load i8 (Arg.var va) (fun vv =>
          Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
          Expr.let_ (Op.mk (.sext 8 32) (Arg.var vv, ())) (fun (vv32, ()) =>
          Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8, ())) (fun (z32, ()) =>
          Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var vv32, Arg.var z32, ()))
            (fun (bz, ()) =>
          Expr.jnz (Arg.var bz)
            (Expr.let_ (Op.mk (.lshr i32) (Arg.var ml, Arg.imm 1, ())) (fun (v1, ()) =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var v1, ())) (fun (v1_64, ()) =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var v1_64, Arg.imm 4, ())) (fun (fo1, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pfl, Arg.var fo1, ())) (fun (fa1, ()) =>
            Expr.let_ (Op.mk (.lshr i32) (Arg.var ml, Arg.imm 1, ())) (fun (v2, ()) =>
            Expr.let_ (Op.mk (.zext 32 64) (Arg.var v2, ())) (fun (v2_64, ()) =>
            Expr.let_ (Op.mk (.mul i64) (Arg.var v2_64, Arg.imm 4, ())) (fun (fo2, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var pfl, Arg.var fo2, ())) (fun (fa2, ()) =>
            Expr.load i32 (Arg.var fa2) (fun fv =>
            Expr.let_ (Op.mk (.or i32) (Arg.var fv, Arg.imm 16, ())) (fun (fv2, ()) =>
            Expr.store (Arg.var fv2) (Arg.var fa1) (Expr.jump Jin.fst ()))))))))))))
            (Expr.jump Jin.fst ())))))))))))))))))
        (Expr.jump Bj (Arg.imm 0, Arg.var cand_j, Arg.imm true, Arg.var j, ()))))
    Blocks.nil) (fun Jm => Expr.jump Jm.fst (Arg.imm 0, ()))

/-- WP lemma for `slGarbFlagsExpr`. -/
public theorem sl_garb_flags_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    {hp : Val i64} {h : FullHdr} {F_cur : List (List Nat)} {vals lm : List (BitVec 8)}
    {ar0 wvec0 wstk0 occ fl0 ar_p ar_g wstk : List (BitVec 32)}
    {cref scan_lit cr dsz cand_j j : Val i32} {off_s end_s p q : Nat} {ag_g : BitVec 64}
    {R : Mem 64 → Prop} {m0 mp : Mem 64} {Bj : Cont [i32, i32, .bool, i32]}
    (hinv_g : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s end_s (p + 2) q
      ag_g fl0 ar_g wstk)
    (hcr_dsz : cr.toNat + 3 + dsz.toNat ≤ ar_g.length)
    (hlits_lt : ∀ t < dsz.toNat, (ar_g[cr.toNat + 3 + t]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hm0 : (Eq ((slHdr h ag_g h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl0 ⋆
      array (t := i32) h.arena ar_g ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk ⋆ F hp (slHdr h ag_g h.wusable h.ant_sz) ⋆ R) m0)
    (hBj : ∀ r m',
      (match r with
        | (miss_b, cand_b, sat_cr_b, j_b, ()) =>
          OccJPost F hp h F_cur vals lm ar0 wvec0 wstk0 occ ar_p cref scan_lit cr dsz off_s end_s
            p q R mp miss_b cand_b sat_cr_b j_b m') → Bj r m') :
    wp Γ Q X (slGarbFlagsExpr h.arena h.values h.flags cr dsz cand_j j Bj) m0 := by
  have hok := sl_ok_to_base hinv_g.1
  have hmx := hok.max_vars_lt; have harc := hok.arena_cap_lt; have hcv := hok.cur_vars_le
  unfold dimacsBound at hmx harc
  unfold slGarbFlagsExpr
  refine wp_loop_inv (ts := [i32])
    (fun (mj, ()) mm => mj.toNat ≤ dsz.toNat ∧ ∃ fl_m : List (BitVec 32),
      fl_m.length = h.max_vars.toNat ∧
      (Eq ((slHdr h ag_g h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl_m ⋆
        array (t := i32) h.arena ar_g ⋆ array (t := i32) h.watch_vec wvec0 ⋆
        array (t := i32) h.watch_stk wstk ⋆ F hp (slHdr h ag_g h.wusable h.ant_sz) ⋆ R) mm)
    (fun (mj, ()) _ => dsz.toNat - mj.toNat) ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨Nat.zero_le _, fl0, hok.fl_len, hm0⟩
  · rintro _ ⟨mj, ⟨⟩⟩ mm ⟨hmj_le, fl_m, hflm, hmm⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hmj_lt : mj.toNat < dsz.toNat := by assumption
          have hidx_lt : cr.toNat + 3 + mj.toNat < ar_g.length := by omega
          have hml_lt : (ar_g[cr.toNat + 3 + mj.toNat]'hidx_lt).toNat < 2 * h.cur_vars.toNat := by
            have := hlits_lt mj.toNat hmj_lt
            rwa [List.getElem?_eq_getElem hidx_lt, Option.getD_some] at this
          have hmj1 : (mj + 1).toNat = mj.toNat + 1 := by grind (instances := 0)
          have hvals_len : vals.length = 2 * h.max_vars.toNat := hok.vals_len
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [])
                (fun () mJ => ∃ fl' : List (BitVec 32), fl'.length = h.max_vars.toNat ∧
                  (Eq ((slHdr h ag_g h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
                    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl' ⋆
                    array (t := i32) h.arena ar_g ⋆ array (t := i32) h.watch_vec wvec0 ⋆
                    array (t := i32) h.watch_stk wstk ⋆
                    F hp (slHdr h ag_g h.wusable h.ant_sz) ⋆ R) mJ) ?_ ?_
              · rintro _ ⟨⟩ mJ ⟨fl', hfl', hmJ⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  · ftactic => change dsz.toNat - (mj + 1).toNat < dsz.toNat - mj.toNat; omega
                  · ftactic => exact ⟨by omega, fl', hfl', hmJ⟩
              · intro _ hJin
                have hcr_idx : cr.toNat + mj.toNat + 3 = cr.toNat + 3 + mj.toNat := by omega
                have hml_lt' : (ar_g[cr.toNat + mj.toNat + 3]'(by omega)).toNat <
                    2 * h.cur_vars.toNat := by
                  simpa only [hcr_idx] using hml_lt
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      refine (fun {s1} (hl : s1.length = fl_m.length)
                          (hm : (Eq ((slHdr h ag_g h.wusable h.ant_sz).At hp) ⋆
                            array (t := i8) h.values vals ⋆ array (t := i8) h.lit_mark lm ⋆
                            array (t := i32) h.flags s1 ⋆ array (t := i32) h.arena ar_g ⋆
                            array (t := i32) h.watch_vec wvec0 ⋆
                            array (t := i32) h.watch_stk wstk ⋆
                            F hp (slHdr h ag_g h.wusable h.ant_sz) ⋆ R) _) =>
                          ⟨s1, hl.trans hflm, hm⟩) (by assumption)
                        (by dsimp only [slHdr]; framecalc)
                  · ftactic => exact ⟨fl_m, hflm, hmm⟩
      · ftactic =>
          exact ⟨fun _ => ⟨ag_g, fl_m, ar_g, wstk, sl_with_flags hinv_g hflm, hmm⟩,
            fun h => False.elim (Bool.noConfusion h)⟩

/-- Tail-compaction & watch-slice shrink block (`Src/Forward.lean:215-223`). -/
@[expose] public def slCompactExpr {V : Ty → Type} {K : List Ty → Type}
    (hp pwvec pwstk pocc : V i64) (scan_lit : V i32) (p_b q_b off_s end_s : V i64)
    (Jf : K [i64, i64]) : Expr V K [i32] :=
  Expr.let_ (Op.mk (.cmp .ne i64 .bool rfl) (Arg.var p_b, Arg.var q_b, ())) (fun (bne, ()) =>
  Expr.jnz (Arg.var bne)
    (Expr.group (sig := [[i64, i64]]) (fun Jc =>
      Blocks.cons (fun st =>
        let p_c := st.1; let q_c := st.2.1;
        Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p_c, Arg.var end_s, ()))
          (fun (bp, ()) =>
        Expr.jnz (Arg.var bp)
          (Expr.let_ (Op.mk (.mul i64) (Arg.var q_c, Arg.imm 4, ())) (fun (oq, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var oq, ())) (fun (aq, ()) =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var p_c, Arg.imm 4, ())) (fun (op, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var op, ())) (fun (ap, ()) =>
          Expr.load i32 (Arg.var ap) (fun v =>
          Expr.store (Arg.var v) (Arg.var aq)
            (Expr.let_ (Op.mk (.add i64) (Arg.var q_c, Arg.imm 1, ())) (fun (q1, ()) =>
            Expr.let_ (Op.mk (.add i64) (Arg.var p_c, Arg.imm 1, ())) (fun (p1, ()) =>
            Expr.jump Jc.fst (Arg.var p1, Arg.var q1, ()))))))))))
          (Expr.group (sig := [[i64]]) (fun Jz =>
            Blocks.cons (fun (cd, ()) =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var cd, Arg.var end_s, ()))
                (fun (bc, ()) =>
              Expr.jnz (Arg.var bc)
                (Expr.let_ (Op.mk (.mul i64) (Arg.var cd, Arg.imm 4, ())) (fun (oc, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var oc, ())) (fun (ac, ()) =>
                Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var ac)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var cd, Arg.imm 1, ())) (fun (c1, ()) =>
                  Expr.jump Jz.fst (Arg.var c1, ()))))))
                (Expr.let_ (Op.mk (.zext 32 64) (Arg.var scan_lit, ())) (fun (sl64, ()) =>
                Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1, ()) =>
                Expr.let_ (Op.mk (.shl i64) (Arg.var sl64, Arg.var c1, ())) (fun (sl2, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var sl2, Arg.imm 1, ())) (fun (sl2p, ()) =>
                Expr.let_ (Op.mk (.mul i64) (Arg.var sl2p, Arg.imm 4, ())) (fun (ow, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var pwvec, Arg.var ow, ())) (fun (aw, ()) =>
                Expr.let_ (Op.mk (.sub i64) (Arg.var q_c, Arg.var off_s, ())) (fun (qoff, ()) =>
                Expr.let_ (Op.mk (.trunc 64 32) (Arg.var qoff, ())) (fun (qoff32, ()) =>
                Expr.store (Arg.var qoff32) (Arg.var aw)
                  (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) (fun (pwu1, ()) =>
                  Expr.load i64 (Arg.var pwu1) (fun wu0 =>
                  Expr.let_ (Op.mk (.sub i64) (Arg.var end_s, Arg.var q_c, ())) (fun (diff, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var wu0, Arg.var diff, ())) (fun (wu1, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) (fun (pwu2, ()) =>
                  Expr.store (Arg.var wu1) (Arg.var pwu2)
                    (Expr.let_ (Op.mk (.sub i64) (Arg.var end_s, Arg.var q_c, ())) fun (d0, ()) =>
                    Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) fun (sh1, ()) =>
                    Expr.let_ (Op.mk (.lshr i64) (Arg.var d0, Arg.var sh1, ())) fun (drp, ()) =>
                    Expr.let_ (Op.mk (.zext 32 64) (Arg.var scan_lit, ())) fun (slo0, ()) =>
                    Expr.let_ (Op.mk (.mul i64) (Arg.var slo0, Arg.imm 4, ())) fun (oo0, ()) =>
                    Expr.let_ (Op.mk (.add i64) (Arg.var pocc, Arg.var oo0, ())) fun (ao0, ()) =>
                    Expr.group (sig := [[i32]]) (fun _ =>
                      Blocks.cons (fun (tv, ()) =>
                        Expr.store (Arg.var tv) (Arg.var ao0)
                          (Expr.jump Jf (Arg.var p_c, Arg.var q_c, ()))) Blocks.nil)
                      fun Jt =>
                      Expr.let_ (Op.mk (.zext 32 64) (Arg.var scan_lit, ())) fun (slo1, ()) =>
                      Expr.let_ (Op.mk (.mul i64) (Arg.var slo1, Arg.imm 4, ())) fun (oo1, ()) =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var pocc, Arg.var oo1, ())) fun (ao1, ()) =>
                      Expr.load i32 (Arg.var ao1) fun ov1 =>
                      Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov1, ())) fun (ov64, ()) =>
                      Expr.let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ov64, Arg.var drp, ()))
                        fun (bgt, ()) =>
                      Expr.jnz (Arg.var bgt)
                        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var scan_lit, ())) fun (slo2, ()) =>
                        Expr.let_ (Op.mk (.mul i64) (Arg.var slo2, Arg.imm 4, ())) fun (oo2, ()) =>
                        Expr.let_ (Op.mk (.add i64) (Arg.var pocc, Arg.var oo2, ()))
                          fun (ao2, ()) =>
                        Expr.load i32 (Arg.var ao2) fun ov2 =>
                        Expr.let_ (Op.mk (.zext 32 64) (Arg.var ov2, ())) fun (ov2_64, ()) =>
                        Expr.let_ (Op.mk (.sub i64) (Arg.var ov2_64, Arg.var drp, ()))
                          fun (subo, ()) =>
                        Expr.let_ (Op.mk (.trunc 64 32) (Arg.var subo, ())) fun (subo32, ()) =>
                        Expr.jump Jt.fst (Arg.var subo32, ()))
                        (Expr.jump Jt.fst (Arg.imm 0, ()))))))))))))))))))))
            Blocks.nil) (fun Jz => Expr.jump Jz.fst (Arg.var q_c, ())))))
      Blocks.nil) (fun Jc => Expr.jump Jc.fst (Arg.var p_b, Arg.var q_b, ())))
    (Expr.jump Jf (Arg.var p_b, Arg.var q_b, ())))

/-- WP lemma for `slCompactExpr`. -/
public theorem sl_compact_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post [i32]} {X : XPost}
    (hF : FwdFrameOk F)
    {hp p_b q_b off_s end_s : Val i64} {h : FullHdr} {F_cur : List (List Nat)}
    {vals lm : List (BitVec 8)} {ar0 wvec0 wstk0 occ fl ar wstk : List (BitVec 32)}
    {cref scan_lit : Val i32} {ag : BitVec 64} {R : Mem 64 → Prop} {mb : Mem 64}
    {Jf : Cont [i64, i64]}
    (hdw0 : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar0 wvec0 wstk0)
    (hinv : ScanLoopInv h F_cur vals lm ar0 wvec0 wstk0 occ cref scan_lit off_s.toNat end_s.toNat
      p_b.toNat q_b.toNat ag fl ar wstk)
    (hsl : scan_lit.toNat < 2 * h.cur_vars.toNat)
    (hoff_eq : off_s.toNat = watchOff wvec0 scan_lit.toNat)
    (hsz_eq : end_s.toNat - off_s.toNat = watchSize wvec0 scan_lit.toNat)
    (hend_le : end_s.toNat ≤ h.wcap.toNat)
    (hmb : (Eq ((slHdr h ag h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl ⋆
      array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec0 ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.work_stk2 occ ⋆
      F hp (slHdr h ag h.wusable h.ant_sz) ⋆ R) mb)
    (hJf : ∀ p_f q_f wu' wvec' wstk' occ' mf,
      ScanPostOk h F_cur vals lm ar0 cref ag wu' fl ar wvec' wstk' occ' →
      (Eq ((slHdr h ag wu' h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl ⋆
        array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.work_stk2 occ' ⋆
        F hp (slHdr h ag wu' h.ant_sz) ⋆ R) mf →
      Jf (p_f, q_f, ()) mf) :
    wp Γ Q X (slCompactExpr hp h.watch_vec h.watch_stk h.work_stk2 scan_lit p_b q_b off_s end_s
      Jf) mb := by
  have hok := sl_ok_to_base hinv.1
  have hmx := hok.max_vars_lt; have hwc := hok.wcap_lt; have hcv := hok.cur_vars_le
  unfold dimacsBound at hmx hwc
  have hocc_len : occ.length = 2 * h.max_vars.toNat := hok.occ_len
  have hsl_occ : scan_lit.toNat < occ.length := by omega
  have hqb_ge : off_s.toNat ≤ q_b.toNat := hinv.2.2.2.2.2.2.2.2.2.1
  have hqb_le : q_b.toNat ≤ p_b.toNat := hinv.2.2.2.2.2.2.2.2.2.2.1
  have hpb_le : p_b.toNat ≤ end_s.toNat := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hout_b := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold slCompactExpr
  sym =>
    fsteps_nogrp
    · ftactic =>
        refine wp_loop_inv (ts := [i64, i64])
          (fun (p_c, q_c, ()) mc => q_b.toNat ≤ q_c.toNat ∧ p_b.toNat ≤ p_c.toNat ∧
            q_c.toNat ≤ p_c.toNat ∧ p_c.toNat ≤ end_s.toNat ∧
            q_c.toNat - q_b.toNat = p_c.toNat - p_b.toNat ∧ ∃ wstk_c : List (BitVec 32),
            wstk_c.length = h.wcap.toNat ∧
            (∀ idx, idx < off_s.toNat ∨ end_s.toNat ≤ idx → wstk_c[idx]? = wstk0[idx]?) ∧
            (∀ idx < q_b.toNat - off_s.toNat,
              wstk_c[off_s.toNat + idx]? = wstk[off_s.toNat + idx]?) ∧
            (∀ idx < q_c.toNat - q_b.toNat, wstk_c[q_b.toNat + idx]? = wstk[p_b.toNat + idx]?) ∧
            (∀ idx, p_c.toNat ≤ idx → idx < end_s.toNat → wstk_c[idx]? = wstk[idx]?) ∧
            (Eq ((slHdr h ag h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
              array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl ⋆
              array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec0 ⋆
              array (t := i32) h.watch_stk wstk_c ⋆ array (t := i32) h.work_stk2 occ ⋆
              F hp (slHdr h ag h.wusable h.ant_sz) ⋆ R) mc)
          (fun (p_c, _, ()) _ => end_s.toNat - p_c.toNat) ?_ ?_
        · intro _ hLoopC
          sym =>
            fsteps_nogrp
            ftactic =>
              exact ⟨Nat.le_refl _, Nat.le_refl _, hqb_le, hpb_le, by omega, wstk, hok.wstk_len,
                hout_b, fun _ _ => rfl, fun _ h => by omega, fun _ _ _ => rfl, hmb⟩
        · rintro _ ⟨p_c, q_c, ⟨⟩⟩ mc
            ⟨hqc_ge, hpc_ge, hqc_le, hpc_le, hdiff, wstk_c, hwc_l, hout_c, hpref_c, hmid_c,
              hsuf_c, hmc⟩ hLoopC
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hpc_lt : p_c.toNat < end_s.toNat := by assumption
                have hp1 : (p_c + 1).toNat = p_c.toNat + 1 := by bv_omega
                change end_s.toNat - (p_c + 1).toNat < end_s.toNat - p_c.toNat; omega
            · ftactic =>
                have hpc_lt : p_c.toNat < end_s.toNat := by assumption
                have hp1 : (p_c + 1).toNat = p_c.toNat + 1 := by bv_omega
                have hq1 : (q_c + 1).toNat = q_c.toNat + 1 := by bv_omega
                have hpc_ws : p_c.toNat < wstk_c.length := by omega
                have hqc_ws : q_c.toNat < wstk_c.length := by omega
                refine (fun {s1} (h1 : s1 = wstk_c.set q_c.toNat (wstk_c[p_c.toNat]'hpc_ws))
                    => ?_) (by assumption)
                subst h1
                refine ⟨by omega, by omega, by omega, by omega, by omega,
                  wstk_c.set q_c.toNat (wstk_c[p_c.toNat]'hpc_ws), by simp [hwc_l],
                  fun idx hidx => by
                    rw [List.getElem?_set_ne (by omega)]; exact hout_c idx hidx,
                  fun idx hi => by rw [List.getElem?_set_ne (by omega)]; exact hpref_c idx hi,
                  fun idx hi => ?_,
                  fun idx hi1 hi2 => by
                    rw [List.getElem?_set_ne (by omega)]; exact hsuf_c idx (by omega) hi2,
                  by framecalc⟩
                rcases Nat.lt_or_eq_of_le (by omega : idx ≤ q_c.toNat - q_b.toNat) with h | h
                · rw [List.getElem?_set_ne (by omega)]; exact hmid_c idx h
                · rw [show q_b.toNat + idx = q_c.toNat by omega,
                    List.getElem?_set_self hqc_ws,
                    show p_b.toNat + idx = p_c.toNat by omega,
                    ← List.getElem?_eq_getElem hpc_ws]
                  exact hsuf_c p_c.toNat (Nat.le_refl _) hpc_lt
            · ftactic =>
                have hpc_eq : p_c.toNat = end_s.toNat := by
                  have hge : ¬ (p_c.toNat < end_s.toNat) := by assumption
                  omega
                refine wp_loop_inv (ts := [i64])
                  (fun (cd, ()) md => q_c.toNat ≤ cd.toNat ∧ cd.toNat ≤ end_s.toNat ∧
                    ∃ wstk_d : List (BitVec 32), wstk_d.length = h.wcap.toNat ∧
                    (∀ idx, idx < off_s.toNat ∨ end_s.toNat ≤ idx → wstk_d[idx]? = wstk0[idx]?) ∧
                    (∀ idx < q_b.toNat - off_s.toNat,
                      wstk_d[off_s.toNat + idx]? = wstk[off_s.toNat + idx]?) ∧
                    (∀ idx < q_c.toNat - q_b.toNat,
                      wstk_d[q_b.toNat + idx]? = wstk[p_b.toNat + idx]?) ∧
                    (Eq ((slHdr h ag h.wusable h.ant_sz).At hp) ⋆ array (t := i8) h.values vals ⋆
                      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl ⋆
                      array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wvec0 ⋆
                      array (t := i32) h.watch_stk wstk_d ⋆ array (t := i32) h.work_stk2 occ ⋆
                      F hp (slHdr h ag h.wusable h.ant_sz) ⋆ R) md)
                  (fun (cd, ()) _ => end_s.toNat - cd.toNat) ?_ ?_
                · intro _ hLoopZ
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      exact ⟨Nat.le_refl _, by omega, wstk_c, hwc_l, hout_c, hpref_c, hmid_c, hmc⟩
                · rintro _ ⟨cd, ⟨⟩⟩ md
                    ⟨hcd_ge, hcd_le, wstk_d, hwd_l, hout_d, hpref_d, hmid_d, hmd⟩ hLoopZ
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hcd_lt : cd.toNat < end_s.toNat := by assumption
                        have hcd1 : (cd + 1).toNat = cd.toNat + 1 := by bv_omega
                        change end_s.toNat - (cd + 1).toNat < end_s.toNat - cd.toNat; omega
                    · ftactic =>
                        have hcd_lt : cd.toNat < end_s.toNat := by assumption
                        have hcd1 : (cd + 1).toNat = cd.toNat + 1 := by bv_omega
                        refine (fun {s1} (h1 : s1 = wstk_d.set cd.toNat 0xFFFFFFFF#32) => ?_)
                          (by assumption)
                        subst h1
                        exact ⟨by omega, by omega, wstk_d.set cd.toNat 0xFFFFFFFF#32,
                          by simp [hwd_l],
                          fun idx hidx => by
                            rw [List.getElem?_set_ne (by omega)]; exact hout_d idx hidx,
                          fun idx hi => by
                            rw [List.getElem?_set_ne (by omega)]; exact hpref_d idx hi,
                          fun idx hi => by
                            rw [List.getElem?_set_ne (by omega)]; exact hmid_d idx hi,
                          by framecalc⟩
                    · ftactic =>
                        have h2l1 : 2 * scan_lit.toNat + 1 < wvec0.length := by
                          rw [hok.wvec_len]; omega
                        have hqoff_bv : (q_c - off_s).setWidth 32 =
                            BitVec.ofNat 32 (q_c.toNat - off_s.toNat) := by
                          grind (instances := 0)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            let wv1 := wvec0.set (2 * scan_lit.toNat + 1)
                              ((q_c - off_s).setWidth 32)
                            refine wp_join_group (ts := [i32])
                              (fun _ md2 =>
                                (Eq ((slHdr h ag (h.wusable + (end_s - q_c)) h.ant_sz).At hp) ⋆
                                  array (t := i8) h.values vals ⋆
                                  array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.flags fl ⋆
                                  array (t := i32) h.arena ar ⋆ array (t := i32) h.watch_vec wv1 ⋆
                                  array (t := i32) h.watch_stk wstk_d ⋆
                                  array (t := i32) h.work_stk2 occ ⋆
                                  F hp (slHdr h ag h.wusable h.ant_sz) ⋆ R) md2) ?_ ?_
                            · rintro _ ⟨tv, ⟨⟩⟩ md2 hmd2
                              rw [Blocks.get_here]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine (fun {occ1} (hocc1 : occ1 = occ.set scan_lit.toNat tv) =>
                                    ?_) (by assumption)
                                  subst hocc1
                                  have hocc1_len :
                                      (occ.set scan_lit.toNat tv).length =
                                        2 * h.max_vars.toNat := by
                                    rw [List.length_set]; exact hocc_len
                                  have hwu_hdr := slHdr_set_wu h ag h.wusable h.ant_sz
                                    (h.wusable + (end_s - q_c))
                                  have hF_eq :
                                      F hp (slHdr h ag (h.wusable + (end_s - q_c)) h.ant_sz) =
                                      F hp (slHdr h ag h.wusable h.ant_sz) :=
                                    (hF hp h _ (slHdr_frame h ag _ h.ant_sz)).symm.trans
                                      (hF hp h _ (slHdr_frame h ag h.wusable h.ant_sz))
                                  have hpost := sl_finalize_shrink hdw0 hinv hsl hoff_eq hsz_eq
                                    (occ' := occ.set scan_lit.toNat tv)
                                    (wu' := h.wusable + (end_s - q_c)) hwd_l
                                    hocc1_len (by omega) hqc_ge (by omega) (by omega) hout_d
                                    hpref_d (fun idx hi => hmid_d idx (by omega))
                                  dsimp only at hpost
                                  rw [← hqoff_bv] at hpost
                                  refine hJf p_c q_c (h.wusable + (end_s - q_c)) wv1 wstk_d
                                    (occ.set scan_lit.toNat tv) _ hpost ?_
                                  rw [hF_eq]
                                  dsimp only [slHdr, wv1] at hwu_hdr ⊢
                                  rw [← hwu_hdr]
                                  framecalc
                            · intro _ hJt
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine (fun {wvx} (hx : wvx = wv1) => ?_) (by assumption)
                                    subst hx; framecalc
                                · ftactic =>
                                    refine (fun {wvx} (hx : wvx = wv1) => ?_) (by assumption)
                                    subst hx; framecalc
    · ftactic =>
        have heq_nat : p_b.toNat = q_b.toNat := by grind (instances := 0)
        exact hJf p_b q_b h.wusable wvec0 wstk occ mb
          (sl_finalize_eq hdw0 hinv hsl hoff_eq hsz_eq heq_nat) hmb

end LeanQbe.T.Examples.Kissat.Proofs.Forward
