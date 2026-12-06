/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Pure Helpers for `kissat_forward_dense_roundtrip` (`Proofs.Forward.RoundtripHelpers`)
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
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Header Normalization & Bounds Helpers -/

public noncomputable abbrev rtHdr (h : FullHdr) (oom wlen wu nb : BitVec 64) : FullHdr :=
  (((h.set_oom oom).set_wlen wlen).set_wusable wu).set_num_binary nb

public theorem rtHdr_self (h : FullHdr) :
    rtHdr h h.oom h.wlen h.wusable h.num_binary = h := by
  cases h; rfl

public theorem rtHdr_set_wlen_wu (h : FullHdr) (oom wl wu nb wl' wu' : BitVec 64) :
    ((rtHdr h oom wl wu nb).set_wlen wl').set_wusable wu' = rtHdr h oom wl' wu' nb := by
  cases h; rfl

public theorem rtHdr_set_wlen_wu_nb (h : FullHdr) (oom wl wu nb wl' wu' nb' : BitVec 64) :
    (((rtHdr h oom wl wu nb).set_wlen wl').set_wusable wu').set_num_binary nb' =
      rtHdr h oom wl' wu' nb' := by
  cases h; rfl

public theorem rtHdr_set_oom (h : FullHdr) (oom wl wu nb oom' : BitVec 64) :
    (rtHdr h oom wl wu nb).set_oom oom' = rtHdr h oom' wl wu nb := by
  cases h; rfl

public theorem rtHdr_frame (h : FullHdr) (oom wl wu nb : BitVec 64) :
    DenseHdrFrame h (rtHdr h oom wl wu nb) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem rt_ok_to_flushLargeOk {h : FullHdr} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {lm : List (BitVec 8)} {wvec wstk wsort scr : List (BitVec 32)}
    (hok : DenseRoundtripOk h vals lvl lm wvec wstk wsort scr) :
    FlushLargeOk h wvec wstk wsort :=
  ⟨hok.max_vars_lt, hok.wcap_lt, hok.cur_vars_le, hok.wlen_le,
   hok.wvec_len, hok.wstk_len, hok.wsort_len⟩

public theorem rt_ok_after_flush {h : FullHdr} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {lm : List (BitVec 8)}
    {wvec wstk wsort scr wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' : BitVec 64}
    (hok : DenseRoundtripOk h vals lvl lm wvec wstk wsort scr)
    (hfl : FlushLargeOk ((h.set_wlen wlen').set_wusable wu') wvec' wstk' wsort') :
    DenseRoundtripOk ((h.set_wlen wlen').set_wusable wu') vals lvl lm wvec' wstk' wsort' scr :=
  { hok with
    wlen_le := hfl.wlen_le,
    wvec_len := hfl.wvec_len,
    wstk_len := hfl.wstk_len,
    wsort_len := hfl.wsort_len }

/-! ## 2. Mode-Polymorphic Watch Slice & Dirty-Mark Tracking -/

@[expose] public def RTModeSliceOk (F_cur : List (List Nat)) (cv al : Nat) (dm : BitVec 64)
    (ar wstk : List (BitVec 32)) (lit p rem : Nat) : Prop :=
  if dm = 0#64 then WatchSliceOk F_cur cv al ar wstk lit p rem
  else DenseWatchSliceOk F_cur cv al ar wstk lit p rem

public theorem rtModeSliceOk_of_mode {F_cur : List (List Nat)} {cv al wl : Nat} {dm : BitVec 64}
    {ar wvec wstk : List (BitVec 32)} {lit : Nat}
    (hm : ModeWatchesInv F_cur cv al wl dm ar wvec wstk) (hl : lit < 2 * cv) :
    RTModeSliceOk F_cur cv al dm ar wstk lit (watchOff wvec lit) (watchSize wvec lit) := by
  by_cases hdm : dm = 0#64
  · simp only [RTModeSliceOk, ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
    exact hm.slices lit hl
  · simp only [RTModeSliceOk, ModeWatchesInv, hdm, ↓reduceIte] at hm ⊢
    exact hm.slices lit hl

public theorem rtModeSliceOk_step_bin {F_cur : List (List Nat)} {cv al : Nat} {dm : BitVec 64}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : RTModeSliceOk F_cur cv al dm ar wstk lit p rem) (hrem : 0 < rem)
    (hp : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
    (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    RTModeSliceOk F_cur cv al dm ar wstk lit (p + 1) (rem - 1) := by
  by_cases hdm : dm = 0#64
  · simp only [RTModeSliceOk, hdm, ↓reduceIte] at h ⊢
    obtain ⟨_, hlt, hent, hrest⟩ := watchSliceOk_step_bin h hrem hp hbin
    exact ⟨hlt, hent, hrest⟩
  · simp only [RTModeSliceOk, hdm, ↓reduceIte] at h ⊢
    obtain ⟨_, hlt, hent, hrest⟩ := denseSlice_step_bin h hrem hp hbin
    exact ⟨hlt, hent, hrest⟩

public theorem rtModeSliceOk_step_nonbin {F_cur : List (List Nat)} {cv al : Nat} {dm : BitVec 64}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat} {w0 : BitVec 32}
    (h : RTModeSliceOk F_cur cv al dm ar wstk lit p rem) (hrem : 0 < rem)
    (hp : wstk[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32) :
    2 ≤ rem ∧ RTModeSliceOk F_cur cv al dm ar wstk lit (p + 2) (rem - 2) := by
  by_cases hdm : dm = 0#64
  · simp only [RTModeSliceOk, hdm, ↓reduceIte] at h ⊢
    obtain ⟨h2, _, _, _, _, hrest⟩ := watchSliceOk_step_large h hrem hp hnb
    exact ⟨h2, hrest⟩
  · simp only [RTModeSliceOk, hdm, ↓reduceIte] at h ⊢
    obtain ⟨_, h2, _, _, _, _, hrest⟩ := denseSlice_step_occ h hrem hp hnb
    exact ⟨h2, hrest⟩

public inductive RTSliceContainsBin (wstk : List (BitVec 32)) : Nat → Nat → Nat → Prop
  | here {p rem : Nat} {w0 : BitVec 32} (hrem : 0 < rem)
      (hw0 : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
      RTSliceContainsBin wstk p rem (w0 &&& 0x7FFFFFFF#32).toNat
  | step_bin {p rem x : Nat} {w0 : BitVec 32} (hrem : 0 < rem)
      (hw0 : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) :
      RTSliceContainsBin wstk (p + 1) (rem - 1) x → RTSliceContainsBin wstk p rem x
  | step_nonbin {p rem x : Nat} {w0 : BitVec 32} (hrem : 2 ≤ rem)
      (hw0 : wstk[p]? = some w0) (hnb : (w0 &&& 0x80000000#32) = 0#32) :
      RTSliceContainsBin wstk (p + 2) (rem - 2) x → RTSliceContainsBin wstk p rem x

public theorem rtSliceContainsBin_zero {wstk : List (BitVec 32)} {p x : Nat}
    (h : RTSliceContainsBin wstk p 0 x) : False := by
  cases h <;> omega

public theorem rtSliceContainsBin_bin_ne {wstk : List (BitVec 32)} {p rem x : Nat}
    {w0 : BitVec 32} (h : RTSliceContainsBin wstk p rem x) (hw : wstk[p]? = some w0)
    (hbin : (w0 &&& 0x80000000#32) ≠ 0#32) (hne : x ≠ (w0 &&& 0x7FFFFFFF#32).toNat) :
    RTSliceContainsBin wstk (p + 1) (rem - 1) x := by
  cases h with
  | here _ hw' _ => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd rfl hne
  | step_bin _ _ _ h1 => exact h1
  | step_nonbin _ hw' hnb => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hnb hbin

public theorem rtSliceContainsBin_nonbin {wstk : List (BitVec 32)} {p rem x : Nat}
    {w0 : BitVec 32} (h : RTSliceContainsBin wstk p rem x) (hw : wstk[p]? = some w0)
    (hnb : (w0 &&& 0x80000000#32) = 0#32) :
    RTSliceContainsBin wstk (p + 2) (rem - 2) x := by
  cases h with
  | here _ hw' hbin => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hnb hbin
  | step_bin _ hw' hbin _ => rw [hw] at hw'; cases Option.some.inj hw'; exact absurd hnb hbin
  | step_nonbin _ _ _ h1 => exact h1

public theorem rt_litMark_clear_of_zero {mv cv p : Nat} {wstk : List (BitVec 32)}
    {lm : List (BitVec 8)}
    (hdirty : ∀ x < 2 * cv, lm[x]? ≠ some 0#8 → RTSliceContainsBin wstk p 0 x)
    (hhi : ∀ x, 2 * cv ≤ x → x < 2 * mv → lm[x]?.getD 0#8 = 0#8) :
    LitMarksClear mv lm := by
  intro x hx
  by_cases hlt : x < 2 * cv
  · have h0 : lm[x]? = some 0#8 :=
      Classical.byContradiction fun hne => rtSliceContainsBin_zero (hdirty x hlt hne)
    rw [h0]; rfl
  · exact hhi x (Nat.le_of_not_lt hlt) hx

public theorem rt_litMark_set_one {mv cv off sz : Nat} {wstk : List (BitVec 32)}
    {lm : List (BitVec 8)} {ot : Nat}
    (hot_lt : ot < 2 * cv)
    (hdirty : ∀ x < 2 * cv, lm[x]? ≠ some 0#8 → RTSliceContainsBin wstk off sz x)
    (hhi : ∀ x, 2 * cv ≤ x → x < 2 * mv → lm[x]?.getD 0#8 = 0#8)
    (hmem : RTSliceContainsBin wstk off sz ot) :
    (∀ x < 2 * cv, (lm.set ot 1#8)[x]? ≠ some 0#8 → RTSliceContainsBin wstk off sz x) ∧
    (∀ x, 2 * cv ≤ x → x < 2 * mv → (lm.set ot 1#8)[x]?.getD 0#8 = 0#8) := by
  refine ⟨fun x hx hne => ?_, fun x hx1 hx2 => ?_⟩
  · by_cases hxe : x = ot
    · subst hxe; exact hmem
    · rw [List.getElem?_set_ne (Ne.symm hxe)] at hne
      exact hdirty x hx hne
  · rw [List.getElem?_set_ne (by omega)]; exact hhi x hx1 hx2

public theorem rt_litMark_clear_one {mv cv p rem : Nat} {wstk : List (BitVec 32)}
    {lm : List (BitVec 8)} {w0 : BitVec 32}
    (hlm_len : lm.length = 2 * mv) (hcv_le : cv ≤ mv)
    (hw0 : wstk[p]? = some w0) (hbin : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hot_lt : (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv)
    (hdirty : ∀ x < 2 * cv, lm[x]? ≠ some 0#8 → RTSliceContainsBin wstk p rem x)
    (hhi : ∀ x, 2 * cv ≤ x → x < 2 * mv → lm[x]?.getD 0#8 = 0#8) :
    let ot := (w0 &&& 0x7FFFFFFF#32).toNat
    (∀ x < 2 * cv, (lm.set ot 0#8)[x]? ≠ some 0#8 → RTSliceContainsBin wstk (p + 1) (rem - 1) x) ∧
    (∀ x, 2 * cv ≤ x → x < 2 * mv → (lm.set ot 0#8)[x]?.getD 0#8 = 0#8) := by
  intro ot
  refine ⟨fun x hx hne => ?_, fun x hx1 hx2 => ?_⟩
  · have hne_ot : x ≠ ot := fun heq => by
      subst heq; apply hne; rw [List.getElem?_set_self (by omega)]
    have hx_old : lm[x]? ≠ some 0#8 := fun heq => by
      apply hne; rw [List.getElem?_set_ne (Ne.symm hne_ot)]; exact heq
    exact rtSliceContainsBin_bin_ne (hdirty x hx hx_old) hw0 hbin hne_ot
  · rw [List.getElem?_set_ne (by omega)]; exact hhi x hx1 hx2

/-! ## 3. Collected Binary-Pair Buffer & Run-Sorting Invariants -/

@[expose] public def BinPairsOk (F_cur : List (List Nat)) (cv scap nb : Nat)
    (scr : List (BitVec 32)) : Prop :=
  scr.length = scap ∧ 2 * nb ≤ scap ∧
  ∀ k < nb, ∃ a b : BitVec 32,
    scr[2 * k]? = some a ∧ scr[2 * k + 1]? = some b ∧
    a.toNat < 2 * cv ∧ b.toNat < 2 * cv ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])

public theorem binPairsOk_empty {F_cur : List (List Nat)} {cv scap : Nat}
    {scr : List (BitVec 32)} (hlen : scr.length = scap) :
    BinPairsOk F_cur cv scap 0 scr :=
  ⟨hlen, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

public theorem binPairsOk_push {F_cur : List (List Nat)} {cv scap nb : Nat}
    {scr : List (BitVec 32)} {a b : BitVec 32}
    (hbp : BinPairsOk F_cur cv scap nb scr) (hcap : 2 * nb + 2 ≤ scap)
    (ha : a.toNat < 2 * cv) (hb : b.toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) :
    BinPairsOk F_cur cv scap (nb + 1) ((scr.set (2 * nb) a).set (2 * nb + 1) b) := by
  obtain ⟨hlen, _, hall⟩ := hbp
  refine ⟨by simp [hlen], by omega, fun k hk => ?_⟩
  by_cases hkn : k = nb
  · subst hkn
    refine ⟨a, b, ?_, ?_, ha, hb, hent⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
    · rw [List.getElem?_set_self (by simp [hlen]; omega)]
  · obtain ⟨ak, bk, h1, h2, h3, h4, h5⟩ := hall k (by omega)
    refine ⟨ak, bk, ?_, ?_, h3, h4, h5⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h1
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h2

@[expose] public def RunPairOk (F_cur : List (List Nat)) (cv : Nat) (rl v : BitVec 32) : Prop :=
  v.toNat < 2 * cv ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [rl.toNat, v.toNat])

@[expose] public def RunSliceOk (F_cur : List (List Nat)) (cv scap nb rs re : Nat)
    (rl : BitVec 32) (scr : List (BitVec 32)) : Prop :=
  BinPairsOk F_cur cv scap nb scr ∧ ∀ k, rs ≤ k → k < re → scr[2 * k]? = some rl

public theorem runSliceOk_get {F_cur : List (List Nat)} {cv scap nb rs re x : Nat}
    {rl : BitVec 32} {scr : List (BitVec 32)}
    (h : RunSliceOk F_cur cv scap nb rs re rl scr) (hre : re ≤ nb)
    (hx1 : rs ≤ x) (hx2 : x < re) (hbd : 2 * x + 1 < scr.length) :
    RunPairOk F_cur cv rl (scr[2 * x + 1]'hbd) := by
  obtain ⟨⟨_, _, hall⟩, hrl⟩ := h
  obtain ⟨a, b, ha, hb, _, hblt, hent⟩ := hall x (by omega)
  have h1 := hrl x hx1 hx2
  rw [ha] at h1; cases Option.some.inj h1
  rw [List.getElem?_eq_getElem hbd] at hb; cases Option.some.inj hb
  exact ⟨hblt, hent⟩

public theorem runSliceOk_set_odd {F_cur : List (List Nat)} {cv scap nb rs re x : Nat}
    {rl v : BitVec 32} {scr : List (BitVec 32)}
    (h : RunSliceOk F_cur cv scap nb rs re rl scr)
    (hx1 : rs ≤ x) (hx2 : x < re) (hv : RunPairOk F_cur cv rl v) :
    RunSliceOk F_cur cv scap nb rs re rl (scr.set (2 * x + 1) v) := by
  obtain ⟨⟨hlen, h2nb, hall⟩, hrl⟩ := h
  refine ⟨⟨by simp [hlen], h2nb, fun k hk => ?_⟩, fun k hk1 hk2 => ?_⟩
  · by_cases hkx : k = x
    · subst hkx
      obtain ⟨a, _, ha, _, halt, _, _⟩ := hall k hk
      have h1 := hrl k hx1 hx2
      rw [ha] at h1; cases Option.some.inj h1
      exact ⟨rl, v, by rw [List.getElem?_set_ne (by omega)]; exact ha,
        by rw [List.getElem?_set_self (by omega)], halt, hv.1, hv.2⟩
    · obtain ⟨ak, bk, h1, h2, h3, h4, h5⟩ := hall k hk
      exact ⟨ak, bk, by rw [List.getElem?_set_ne (by omega)]; exact h1,
        by rw [List.getElem?_set_ne (by omega)]; exact h2, h3, h4, h5⟩
  · rw [List.getElem?_set_ne (by omega)]; exact hrl k hk1 hk2

/-! ## 4. Reset & Emit Helpers -/

public theorem rt_entails_pair_comm {F : CNF Nat} {a b : Nat}
    (h : F.EntailsClause (cnfClause [a, b])) :
    F.EntailsClause (cnfClause [b, a]) := by
  rw [CNF.entails_clause_def] at h ⊢
  intro α hα
  have s := (clauseEvalVal_iff α _).mpr (h α hα)
  rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at s ⊢
  cases ha : evalLitVal α a <;> cases hb : evalLitVal α b <;> simp_all

public theorem rt_wvec_zero_step {wvec : List (BitVec 32)} {l : Nat}
    (hlen : 2 * l + 1 < wvec.length)
    (hpre : ∀ j < l, watchOff wvec j = 0 ∧ watchSize wvec j = 0) :
    let wvec' := (wvec.set (2 * l) 0#32).set (2 * l + 1) 0#32
    ∀ j < l + 1, watchOff wvec' j = 0 ∧ watchSize wvec' j = 0 := by
  intro wvec' j hj
  by_cases hjl : j = l
  · subst hjl
    constructor
    · unfold watchOff; dsimp only [wvec']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]; rfl
    · unfold watchSize; dsimp only [wvec']
      rw [List.getElem?_set_self (by simp; omega)]; rfl
  · obtain ⟨h1, h2⟩ := hpre j (by omega)
    constructor
    · unfold watchOff at h1 ⊢; dsimp only [wvec']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h1
    · unfold watchSize at h2 ⊢; dsimp only [wvec']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact h2

public theorem rt_push_bin_post {F : FwdExtraFrame} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {alen : Nat} {vals : List (BitVec 8)}
    {lvl : List (BitVec 32)} {lm : List (BitVec 8)}
    {ar wvec wstk wsort scr wvec' wstk' wsort' : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom wlen wu nb wlen' wu' : BitVec 64}
    {lit ot : BitVec 32} {ok : Bool} {m' : Mem 64}
    (hok : DenseRoundtripOk (rtHdr h oom wlen wu nb) vals lvl lm wvec wstk wsort scr)
    (hmw : ModeWatchesInv F_cur h.cur_vars.toNat alen wlen.toNat h.dense_mode ar wvec wstk)
    (hot_lt : ot.toNat < 2 * h.cur_vars.toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat, ot.toNat]))
    (hpost : PushWatchPost (rtHdr h oom wlen wu nb) wvec wstk lit
      ((ot &&& 0x7FFFFFFF#32) ||| 0x80000000#32) 0#32 1#32 ok wlen' wvec' wstk' wsort')
    (hm' : (Eq (((rtHdr h oom wlen wu nb).set_wlen wlen').set_wusable wu' |>.At hp) ⋆
      array (t := i32) h.watch_vec wvec' ⋆ array (t := i32) h.watch_stk wstk' ⋆
      array (t := i32) h.wsort wsort' ⋆
      F hp (((rtHdr h oom wlen wu nb).set_wlen wlen').set_wusable wu') ⋆
      (array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr ⋆ R)) m') :
    let h' := rtHdr h oom wlen' wu' nb
    DenseRoundtripOk h' vals lvl lm wvec' wstk' wsort' scr ∧
    ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' ∧
    (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvec' ⋆
      array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆
      array (t := i32) h.scratch_buf scr ⋆ F hp h' ⋆ R) m' := by
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hok.cur_vars_le
  unfold dimacsBound at hmx
  obtain ⟨hwl', hwv', hws', hso', hlay', hoth', hokt, hokf⟩ := hpost
  obtain ⟨hbin, hne, hlo⟩ := fwd_bv32_or_bin_flag (ot := ot) (by omega)
  have hmw' := modeWatchesInv_of_push_bin hmw hlay' hoth'
    (fun ht => by
      obtain ⟨h1, _, h3, h4, h5, _⟩ := hokt ht
      exact ⟨h1, h3, h4, h5⟩)
    (fun hf => hokf hf) hbin hne (by rw [hlo]; exact hot_lt) (by rw [hlo]; exact hent)
  have hh' := rtHdr_set_wlen_wu h oom wlen wu nb wlen' wu'
  rw [hh'] at hm'
  refine ⟨{ hok with wlen_le := hwl', wvec_len := hwv', wstk_len := hws', wsort_len := hso' },
    hmw', ?_⟩
  dsimp only [rtHdr] at hm' ⊢
  framecalc


/-! ## 5. Verified WP Sub-Phase Helpers (`clear_lm`, `scan_slice`, `emit`) -/

@[expose] public def rtClearLmExpr {V : Ty → Type} {K : List Ty → Type}
    (pwstk plm : V i64) (nlits off end_ nb : V i64) (ov : V .bool)
    (Jout : K [i64, .bool]) : Expr V K [] :=
  Expr.group (sig := [[i64]]) (fun Js_3 =>
    Blocks.cons (fun (p, ()) =>
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p, Arg.var end_, ())) (fun (bp, ()) =>
      Expr.jnz (Arg.var bp)
        (Expr.let_ (Op.mk (.mul i64) (Arg.var p, Arg.imm 4, ())) (fun (op, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var op, ())) (fun (ap, ()) =>
        Expr.load i32 (Arg.var ap) (fun w0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 1, ())) (fun (p1, ()) =>
        Expr.group (sig := [[i64]]) (fun _ =>
          Blocks.cons (fun (pn, ()) => Expr.jump Js_3.fst (Arg.var pn, ())) Blocks.nil)
          (fun Js =>
          Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x80000000, ())) (fun (bw, ()) =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var bw, Arg.imm 0, ())) (fun (bb, ()) =>
          Expr.jnz (Arg.var bb)
            (Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x7FFFFFFF, ())) (fun (ot, ()) =>
            Expr.group (sig := [[]]) (fun _ =>
              Blocks.cons (fun _ => Expr.jump Js.fst (Arg.var p1, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64, ()) =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var ot64, Arg.var nlits, ()))
                (fun (bot, ()) =>
              Expr.jnz (Arg.var bot)
                (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64b, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64b, ())) (fun (alm, ()) =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
                Expr.store (Arg.var z8) (Arg.var alm) (Expr.jump Js_4.fst ())))))
                (Expr.jump Js_4.fst ()))))))
            (Expr.group (sig := [[i64]]) (fun _ =>
              Blocks.cons (fun (pn, ()) => Expr.jump Js.fst (Arg.var pn, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p1, Arg.var end_, ()))
                (fun (bp1, ()) =>
              Expr.jnz (Arg.var bp1)
                (Expr.let_ (Op.mk (.add i64) (Arg.var p1, Arg.imm 1, ())) (fun (p2, ()) =>
                Expr.jump Js_4.fst (Arg.var p2, ())))
                (Expr.jump Js_4.fst (Arg.var p1, ())))))))))))))
        (Expr.jump Jout (Arg.var nb, Arg.var ov, ()))))
    Blocks.nil) (fun Js_3 => Expr.jump Js_3.fst (Arg.var off, ()))

public theorem rt_clear_lm_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {cv mv al : Nat} {dm : BitVec 64}
    {pwstk plm nlits off sz nb : Val i64} {ov : Val .bool}
    {ar wstk : List (BitVec 32)} {lm0 : List (BitVec 8)}
    {lit : Nat} {R : Mem 64 → Prop} {m0 : Mem 64} {Jout : Cont [i64, .bool]}
    (hcv_le : cv ≤ mv) (hnlits : nlits.toNat = 2 * cv)
    (hlm0_len : lm0.length = 2 * mv)
    (hbound : off.toNat + sz.toNat ≤ wstk.length) (hws_lt : wstk.length < 2 * dimacsBound)
    (hslice0 : RTModeSliceOk F_cur cv al dm ar wstk lit off.toNat sz.toNat)
    (hdirty0 : ∀ x < 2 * cv, lm0[x]? ≠ some 0#8 → RTSliceContainsBin wstk off.toNat sz.toNat x)
    (hhi0 : ∀ x, 2 * cv ≤ x → x < 2 * mv → lm0[x]?.getD 0#8 = 0#8)
    (hm0 : (array (t := i32) pwstk wstk ⋆ array (t := i8) plm lm0 ⋆ R) m0)
    (hJout : ∀ (lmF : List (BitVec 8)) (mF : Mem 64),
      lmF.length = 2 * mv → LitMarksClear mv lmF →
      (array (t := i32) pwstk wstk ⋆ array (t := i8) plm lmF ⋆ R) mF →
      Jout (nb, ov, ()) mF) :
    wp Γ Q X (rtClearLmExpr pwstk plm nlits off (off + sz) nb ov Jout) m0 := by
  unfold dimacsBound at hws_lt
  have hend_eq : (off + sz).toNat = off.toNat + sz.toNat := by bv_omega
  unfold rtClearLmExpr
  refine wp_loop_inv (ts := [i64])
    (fun (p, ()) mP => p.toNat ≤ (off + sz).toNat ∧
      ∃ rem lmP, p.toNat + rem = (off + sz).toNat ∧
      RTModeSliceOk F_cur cv al dm ar wstk lit p.toNat rem ∧
      lmP.length = 2 * mv ∧
      (∀ x < 2 * cv, lmP[x]? ≠ some 0#8 → RTSliceContainsBin wstk p.toNat rem x) ∧
      (∀ x, 2 * cv ≤ x → x < 2 * mv → lmP[x]?.getD 0#8 = 0#8) ∧
      (array (t := i32) pwstk wstk ⋆ array (t := i8) plm lmP ⋆ R) mP)
    (fun (p, ()) _ => (off + sz).toNat - p.toNat) ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        exact ⟨by omega, sz.toNat, lm0, by omega, hslice0, hlm0_len, hdirty0, hhi0, hm0⟩
  · rintro _ ⟨p, ⟨⟩⟩ mP ⟨hp_le, rem, lmP, hpr, hslice, hlmP, hdirtyP, hhiP, hmP⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < (off + sz).toNat := by assumption
          have hrem_pos : 0 < rem := by omega
          have hp_ws : p.toNat < wstk.length := by omega
          have hp1_eq : (p + 1).toNat = p.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64])
                (fun (pn, ()) mN => pn.toNat ≤ (off + sz).toNat ∧ p.toNat < pn.toNat ∧
                  ∃ remN lmN, pn.toNat + remN = (off + sz).toNat ∧
                  RTModeSliceOk F_cur cv al dm ar wstk lit pn.toNat remN ∧
                  lmN.length = 2 * mv ∧
                  (∀ x < 2 * cv, lmN[x]? ≠ some 0#8 → RTSliceContainsBin wstk pn.toNat remN x) ∧
                  (∀ x, 2 * cv ≤ x → x < 2 * mv → lmN[x]?.getD 0#8 = 0#8) ∧
                  (array (t := i32) pwstk wstk ⋆ array (t := i8) plm lmN ⋆ R) mN) ?_ ?_
              · rintro _ ⟨pn, ⟨⟩⟩ mN ⟨hpn_le, hpgt, remN, lmN, hprN, hsN, hlmN, hdirtyN, hhiN, hmN⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change (off + sz).toNat - pn.toNat < (off + sz).toNat - p.toNat; omega
                  · ftactic =>
                      exact ⟨hpn_le, remN, lmN, hprN, hsN, hlmN, hdirtyN, hhiN, hmN⟩
              · intro _ hJs
                have hw0_eq : wstk[p.toNat]? = some (wstk[p.toNat]'hp_ws) :=
                  List.getElem?_eq_getElem hp_ws
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hbin : (wstk[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 := by assumption
                      obtain ⟨hot_lt, _, hslice1⟩ :=
                        rtModeSliceOk_step_bin hslice hrem_pos hw0_eq hbin
                      refine wp_join_group (ts := [])
                        (fun () m4 => ∃ lm4, lm4.length = 2 * mv ∧
                          (∀ x < 2 * cv, lm4[x]? ≠ some 0#8 →
                            RTSliceContainsBin wstk (p.toNat + 1) (rem - 1) x) ∧
                          (∀ x, 2 * cv ≤ x → x < 2 * mv → lm4[x]?.getD 0#8 = 0#8) ∧
                          (array (t := i32) pwstk wstk ⋆ array (t := i8) plm lm4 ⋆ R) m4) ?_ ?_
                      · rintro _ ⟨⟩ m4 ⟨lm4, hlm4, hdirty4, hhi4, hm4⟩
                        rw [Blocks.get_here]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨by omega, by omega, rem - 1, lm4, by omega, hp1_eq ▸ hslice1,
                              hlm4, fun x hx hne => hp1_eq ▸ hdirty4 x hx hne, hhi4, hm4⟩
                      · intro _ hJs4
                        have hot_lm : (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat < lmP.length :=
                          by omega
                        have hot_nl : (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat < nlits.toNat :=
                          by omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            obtain ⟨h1, h2⟩ := rt_litMark_clear_one hlmP hcv_le hw0_eq hbin
                              hot_lt hdirtyP hhiP
                            refine (fun {lm1} (hpk : lm1 = lmP.set
                                (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat 0#8) => ?_)
                              (Eq.trans (by assumption)
                                (congrArg (lmP.set · 0#8) (bv32_and_7fffffff_toNat _).symm))
                            subst hpk
                            exact ⟨lmP.set _ 0#8, by simp [hlmP], h1, h2, by framecalc⟩
                  · ftactic =>
                      have hnb : (wstk[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by assumption
                      obtain ⟨hrem2, hslice2⟩ :=
                        rtModeSliceOk_step_nonbin hslice hrem_pos hw0_eq hnb
                      refine wp_join_group (ts := [i64])
                        (fun (pn, ()) m4 => pn.toNat = p.toNat + 2 ∧ m4 = mP) ?_ ?_
                      · rintro _ ⟨pn, ⟨⟩⟩ m4 ⟨hpn2, rfl⟩
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨by omega, by omega, rem - 2, lmP, by omega, hpn2 ▸ hslice2, hlmP,
                              fun x hx hne => hpn2 ▸ rtSliceContainsBin_nonbin (hdirtyP x hx hne)
                                hw0_eq hnb, hhiP, hmP⟩
                      · intro _ hJs4
                        have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by bv_omega
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨hp2_eq, rfl⟩
      · ftactic =>
          have hrem0 : rem = 0 := by omega
          subst hrem0
          exact hJout lmP mP hlmP (rt_litMark_clear_of_zero hdirtyP hhiP) hmP

@[expose] public def rtScanSliceExpr {V : Ty → Type} {K : List Ty → Type}
    (pwstk pvals plm pscr : V i64) (nlits scap_pairs l off end_ nb0 : V i64)
    (lv : V i8) (ov_in : V .bool) (Ja2 : K [i64, .bool, i64]) : Expr V K [] :=
  Expr.group (sig := [[i64, i64]]) (fun Js_2 =>
    Blocks.cons (fun st =>
      let nb := st.1; let p := st.2.1;
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p, Arg.var end_, ())) (fun (bp, ()) =>
      Expr.jnz (Arg.var bp)
        (Expr.let_ (Op.mk (.mul i64) (Arg.var p, Arg.imm 4, ())) (fun (op, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var op, ())) (fun (ap, ()) =>
        Expr.load i32 (Arg.var ap) (fun w0 =>
        Expr.let_ (Op.mk (.add i64) (Arg.var p, Arg.imm 1, ())) (fun (p1, ()) =>
        Expr.group (sig := [[i64, .bool, i64]]) (fun _ =>
          Blocks.cons (fun st3 =>
            Expr.jump Js_2.fst (Arg.var st3.1, Arg.var st3.2.2.1, ())) Blocks.nil)
          (fun Js_3 =>
          Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x80000000, ())) (fun (bw, ()) =>
          Expr.let_ (Op.mk (.cmp .ne i32 .bool rfl) (Arg.var bw, Arg.imm 0, ())) (fun (bb, ()) =>
          Expr.jnz (Arg.var bb)
            (Expr.let_ (Op.mk (.and i32) (Arg.var w0, Arg.imm 0x7FFFFFFF, ())) (fun (ot, ()) =>
            Expr.group (sig := [[i64, .bool]]) (fun _ =>
              Blocks.cons (fun st4 =>
                Expr.jump Js_3.fst (Arg.var st4.1, Arg.var st4.2.1, Arg.var p1, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64, ()) =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var ot64, Arg.var nlits, ()))
                (fun (bot, ()) =>
              Expr.jnz (Arg.var bot)
                (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64b, ()) =>
                Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64b, ())) (fun (alm, ()) =>
                Expr.load i8 (Arg.var alm) (fun mk =>
                Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8, ()) =>
                Expr.let_ (Op.mk (.zext 8 32) (Arg.var mk, ())) (fun (mk32, ()) =>
                Expr.let_ (Op.mk (.zext 8 32) (Arg.var z8, ())) (fun (z32, ()) =>
                Expr.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var mk32, Arg.var z32, ()))
                  (fun (bmk, ()) =>
                Expr.jnz (Arg.var bmk)
                  (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64c, ()) =>
                  Expr.let_ (Op.mk (.add i64) (Arg.var plm, Arg.var ot64c, ())) (fun (alm2, ()) =>
                  Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 1, ())) (fun (o8, ()) =>
                  Expr.store (Arg.var o8) (Arg.var alm2)
                    (Expr.group (sig := [[i64, .bool]]) (fun _ =>
                      Blocks.cons (fun st5 =>
                        Expr.jump Js_4.fst (Arg.var st5.1, Arg.var st5.2.1, ())) Blocks.nil)
                      (fun Js_5 =>
                      Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8b, ()) =>
                      Expr.let_ (Op.mk (.sext 8 32) (Arg.var lv, ())) (fun (lv32, ()) =>
                      Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8b, ())) (fun (z32b, ()) =>
                      Expr.let_ (Op.mk (.cmp .sle i32 .bool rfl) (Arg.var lv32, Arg.var z32b, ()))
                        (fun (blv, ()) =>
                      Expr.jnz (Arg.var blv)
                        (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64d, ()) =>
                        Expr.let_ (Op.mk (.add i64) (Arg.var pvals, Arg.var ot64d, ()))
                          (fun (av, ()) =>
                        Expr.load i8 (Arg.var av) (fun ov =>
                        Expr.let_ (Op.mk (.trunc 32 8) (Arg.imm 0, ())) (fun (z8c, ()) =>
                        Expr.let_ (Op.mk (.sext 8 32) (Arg.var ov, ())) (fun (ov32, ()) =>
                        Expr.let_ (Op.mk (.sext 8 32) (Arg.var z8c, ())) (fun (z32c, ()) =>
                        Expr.let_ (Op.mk (.cmp .sle i32 .bool rfl)
                          (Arg.var ov32, Arg.var z32c, ())) (fun (bov, ()) =>
                        Expr.jnz (Arg.var bov)
                          (Expr.let_ (Op.mk (.zext 32 64) (Arg.var ot, ())) (fun (ot64e, ()) =>
                          Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var l, Arg.var ot64e, ()))
                            (fun (blot, ()) =>
                          Expr.jnz (Arg.var blot)
                            (Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl)
                              (Arg.var nb, Arg.var scap_pairs, ())) (fun (bsc, ()) =>
                            Expr.jnz (Arg.var bsc)
                              (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1a, ()) =>
                              Expr.let_ (Op.mk (.shl i64) (Arg.var nb, Arg.var c1a, ()))
                                (fun (nb2a, ()) =>
                              Expr.let_ (Op.mk (.mul i64) (Arg.var nb2a, Arg.imm 4, ()))
                                (fun (onb0, ()) =>
                              Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var onb0, ()))
                                (fun (anb0, ()) =>
                              Expr.let_ (Op.mk (.trunc 64 32) (Arg.var l, ())) (fun (l32, ()) =>
                              Expr.store (Arg.var l32) (Arg.var anb0)
                                (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1b, ()) =>
                                Expr.let_ (Op.mk (.shl i64) (Arg.var nb, Arg.var c1b, ()))
                                  (fun (nb2b, ()) =>
                                Expr.let_ (Op.mk (.add i64) (Arg.var nb2b, Arg.imm 1, ()))
                                  (fun (nb2p, ()) =>
                                Expr.let_ (Op.mk (.mul i64) (Arg.var nb2p, Arg.imm 4, ()))
                                  (fun (onb1, ()) =>
                                Expr.let_ (Op.mk (.add i64) (Arg.var pscr, Arg.var onb1, ()))
                                  (fun (anb1, ()) =>
                                Expr.store (Arg.var ot) (Arg.var anb1)
                                  (Expr.let_ (Op.mk (.add i64) (Arg.var nb, Arg.imm 1, ()))
                                    (fun (nbn, ()) =>
                                  Expr.jump Js_5.fst
                                    (Arg.var nbn, Arg.var ov_in, ())))))))))))))))
                              (Expr.jump Ja2 (Arg.var nb, Arg.imm true, Arg.var p1, ()))))
                            (Expr.jump Js_5.fst (Arg.var nb, Arg.var ov_in, ())))))
                          (Expr.jump Js_5.fst (Arg.var nb, Arg.var ov_in, ()))))))))))
                        (Expr.jump Js_5.fst (Arg.var nb, Arg.var ov_in, ()))))))))))))
                  (Expr.jump Js_4.fst (Arg.var nb, Arg.var ov_in, ()))))))))))
                (Expr.jump Js_4.fst (Arg.var nb, Arg.var ov_in, ())))))))
            (Expr.group (sig := [[i64]]) (fun _ =>
              Blocks.cons (fun (pn, ()) =>
                Expr.jump Js_3.fst (Arg.var nb, Arg.var ov_in, Arg.var pn, ())) Blocks.nil)
              (fun Js_4 =>
              Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var p1, Arg.var end_, ()))
                (fun (bp1, ()) =>
              Expr.jnz (Arg.var bp1)
                (Expr.let_ (Op.mk (.add i64) (Arg.var p1, Arg.imm 1, ())) (fun (p2, ()) =>
                Expr.jump Js_4.fst (Arg.var p2, ())))
                (Expr.jump Js_4.fst (Arg.var p1, ())))))))))))))
        (Expr.jump Ja2 (Arg.var nb, Arg.var ov_in, Arg.var p, ()))))
    Blocks.nil) (fun Js_2 => Expr.jump Js_2.fst (Arg.var nb0, Arg.var off, ()))

public theorem rt_scan_slice_wp {Γ : Env} {Q : Post []} {X : XPost}
    {F_cur : List (List Nat)} {cv mv al scap : Nat} {dm : BitVec 64}
    {pwstk pvals plm pscr nlits scap_pairs l off sz nb0 : Val i64} {lv : Val i8}
    {ar wstk scr0 : List (BitVec 32)} {vals lm0 : List (BitVec 8)}
    {R : Mem 64 → Prop} {m0 : Mem 64} {Ja2 : Cont [i64, .bool, i64]}
    (hcv_le : cv ≤ mv) (hmx : mv < 2 * dimacsBound) (hnlits : nlits.toNat = 2 * cv)
    (hscap : scap_pairs.toNat = scap / 2) (hscap_lt : scap < dimacsBound)
    (hl_lt : l.toNat < 2 * cv)
    (hvals_len : vals.length = 2 * mv) (hlm0_len : lm0.length = 2 * mv)
    (hbound : off.toNat + sz.toNat ≤ wstk.length) (hws_lt : wstk.length < 2 * dimacsBound)
    (hslice0 : RTModeSliceOk F_cur cv al dm ar wstk l.toNat off.toNat sz.toNat)
    (hlm_clr : LitMarksClear mv lm0)
    (hbp0 : BinPairsOk F_cur cv scap nb0.toNat scr0)
    (hm0 : (array (t := i32) pwstk wstk ⋆ array (t := i8) pvals vals ⋆
      array (t := i8) plm lm0 ⋆ array (t := i32) pscr scr0 ⋆ R) m0)
    (hJa2 : ∀ (nb' : BitVec 64) (ov' : Bool) (pfin : Val i64)
        (lm' : List (BitVec 8)) (scr' : List (BitVec 32)) (m' : Mem 64),
      lm'.length = 2 * mv → BinPairsOk F_cur cv scap nb'.toNat scr' →
      (∀ x < 2 * cv, lm'[x]? ≠ some 0#8 → RTSliceContainsBin wstk off.toNat sz.toNat x) →
      (∀ x, 2 * cv ≤ x → x < 2 * mv → lm'[x]?.getD 0#8 = 0#8) →
      (array (t := i32) pwstk wstk ⋆ array (t := i8) pvals vals ⋆
        array (t := i8) plm lm' ⋆ array (t := i32) pscr scr' ⋆ R) m' →
      Ja2 (nb', ov', pfin, ()) m') :
    wp Γ Q X (rtScanSliceExpr pwstk pvals plm pscr nlits scap_pairs l off (off + sz) nb0 lv
      false Ja2) m0 := by
  unfold dimacsBound at hmx hscap_lt hws_lt
  have hend_eq : (off + sz).toNat = off.toNat + sz.toNat := by bv_omega
  unfold rtScanSliceExpr
  refine wp_loop_inv (ts := [i64, i64])
    (fun (nb, p, ()) mP => p.toNat ≤ (off + sz).toNat ∧
      ∃ rem lmP scrP, p.toNat + rem = (off + sz).toNat ∧
      RTModeSliceOk F_cur cv al dm ar wstk l.toNat p.toNat rem ∧
      lmP.length = 2 * mv ∧ BinPairsOk F_cur cv scap nb.toNat scrP ∧
      (∀ x, RTSliceContainsBin wstk p.toNat rem x → RTSliceContainsBin wstk off.toNat sz.toNat x) ∧
      (∀ x < 2 * cv, lmP[x]? ≠ some 0#8 → RTSliceContainsBin wstk off.toNat sz.toNat x) ∧
      (∀ x, 2 * cv ≤ x → x < 2 * mv → lmP[x]?.getD 0#8 = 0#8) ∧
      (array (t := i32) pwstk wstk ⋆ array (t := i8) pvals vals ⋆
        array (t := i8) plm lmP ⋆ array (t := i32) pscr scrP ⋆ R) mP)
    (fun (_, p, ()) _ => (off + sz).toNat - p.toNat) ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        refine ⟨by omega, sz.toNat, lm0, scr0, by omega, hslice0, hlm0_len, hbp0, fun _ hx => hx,
          fun x hx hne => absurd ?_ hne, fun x _ hx2 => hlm_clr x hx2, hm0⟩
        have h0 := hlm_clr x (by omega)
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
        rw [List.getElem?_eq_getElem (by omega), h0]
  · rintro _ ⟨nb, p, ⟨⟩⟩ mP
      ⟨hp_le, rem, lmP, scrP, hpr, hslice, hlmP, hbpP, hsubP, hdirtyP, hhiP, hmP⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < (off + sz).toNat := by assumption
          have hrem_pos : 0 < rem := by omega
          have hp_ws : p.toNat < wstk.length := by omega
          have hp1_eq : (p + 1).toNat = p.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (ts := [i64, .bool, i64])
                (fun (nbN, _, pn, ()) mN => pn.toNat ≤ (off + sz).toNat ∧ p.toNat < pn.toNat ∧
                  ∃ remN lmN scrN, pn.toNat + remN = (off + sz).toNat ∧
                  RTModeSliceOk F_cur cv al dm ar wstk l.toNat pn.toNat remN ∧
                  lmN.length = 2 * mv ∧ BinPairsOk F_cur cv scap nbN.toNat scrN ∧
                  (∀ x, RTSliceContainsBin wstk pn.toNat remN x →
                    RTSliceContainsBin wstk off.toNat sz.toNat x) ∧
                  (∀ x < 2 * cv, lmN[x]? ≠ some 0#8 →
                    RTSliceContainsBin wstk off.toNat sz.toNat x) ∧
                  (∀ x, 2 * cv ≤ x → x < 2 * mv → lmN[x]?.getD 0#8 = 0#8) ∧
                  (array (t := i32) pwstk wstk ⋆ array (t := i8) pvals vals ⋆
                    array (t := i8) plm lmN ⋆ array (t := i32) pscr scrN ⋆ R) mN) ?_ ?_
              · rintro _ ⟨nbN, _, pn, ⟨⟩⟩ mN
                  ⟨hpn_le, hpgt, remN, lmN, scrN, hprN, hsN, hlmN, hbpN, hsubN, hdirtyN, hhiN, hmN⟩
                rw [Blocks.get_here]; dsimp only
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      change (off + sz).toNat - pn.toNat < (off + sz).toNat - p.toNat; omega
                  · ftactic =>
                      exact ⟨hpn_le, remN, lmN, scrN, hprN, hsN, hlmN, hbpN, hsubN, hdirtyN, hhiN,
                        hmN⟩
              · intro _ hJs3
                have hw0_eq : wstk[p.toNat]? = some (wstk[p.toNat]'hp_ws) :=
                  List.getElem?_eq_getElem hp_ws
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hbin : (wstk[p.toNat]'hp_ws &&& 0x80000000#32) ≠ 0#32 := by assumption
                      obtain ⟨hot_lt, hent, hslice1⟩ :=
                        rtModeSliceOk_step_bin hslice hrem_pos hw0_eq hbin
                      have hsub1 : ∀ x, RTSliceContainsBin wstk (p.toNat + 1) (rem - 1) x →
                          RTSliceContainsBin wstk off.toNat sz.toNat x :=
                        fun x hx => hsubP x (.step_bin hrem_pos hw0_eq hbin hx)
                      refine wp_join_group (ts := [i64, .bool])
                        (fun (nb4, _, ()) m4 => ∃ lm4 scr4, lm4.length = 2 * mv ∧
                          BinPairsOk F_cur cv scap nb4.toNat scr4 ∧
                          (∀ x < 2 * cv, lm4[x]? ≠ some 0#8 →
                            RTSliceContainsBin wstk off.toNat sz.toNat x) ∧
                          (∀ x, 2 * cv ≤ x → x < 2 * mv → lm4[x]?.getD 0#8 = 0#8) ∧
                          (array (t := i32) pwstk wstk ⋆ array (t := i8) pvals vals ⋆
                            array (t := i8) plm lm4 ⋆ array (t := i32) pscr scr4 ⋆ R) m4) ?_ ?_
                      · rintro _ ⟨nb4, _, ⟨⟩⟩ m4 ⟨lm4, scr4, hlm4, hbp4, hdirty4, hhi4, hm4⟩
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨by omega, by omega, rem - 1, lm4, scr4, by omega,
                              hp1_eq ▸ hslice1, hlm4, hbp4,
                              fun x hx => hsub1 x (hp1_eq ▸ hx), hdirty4, hhi4, hm4⟩
                      · intro _ hJs4
                        have hot_lm : (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat < lmP.length :=
                          by omega
                        have hot_nl : (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat < nlits.toNat :=
                          by omega
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hot_mem := hsubP _ (.here hrem_pos hw0_eq hbin)
                              obtain ⟨hdirty1, hhi1⟩ :=
                                rt_litMark_set_one hot_lt hdirtyP hhiP hot_mem
                              refine wp_join_group (ts := [i64, .bool])
                                (fun (nb5, _, ()) m5 => ∃ scr5,
                                  BinPairsOk F_cur cv scap nb5.toNat scr5 ∧
                                  (array (t := i32) pwstk wstk ⋆ array (t := i8) pvals vals ⋆
                                    array (t := i8) plm
                                      (lmP.set (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat 1#8) ⋆
                                    array (t := i32) pscr scr5 ⋆ R) m5) ?_ ?_
                              · rintro _ ⟨nb5, _, ⟨⟩⟩ m5 ⟨scr5, hbp5, hm5⟩
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact ⟨_, scr5, by simp [hlmP], hbp5, hdirty1, hhi1, hm5⟩
                              · intro _ hJs5
                                have hot_vl :
                                    (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat < vals.length :=
                                  by omega
                                refine (fun {lm1} (hpk : lm1 = lmP.set
                                    (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32).toNat 1#8) => ?_)
                                  (Eq.trans (by assumption)
                                    (congrArg (lmP.set · 1#8) (bv32_and_7fffffff_toNat _).symm))
                                subst hpk
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hnb_lt : nb.toNat < scap / 2 := by grind (instances := 0)
                                      have h2nb_lt : 2 * nb.toNat < scrP.length := by
                                        have := hbpP.1; omega
                                      have h2nb1_lt : 2 * nb.toNat + 1 < scrP.length := by
                                        have := hbpP.1; omega
                                      have hnb1 : (nb + 1).toNat = nb.toNat + 1 := by bv_omega
                                      have hl32 : (l.setWidth 32).toNat = l.toNat :=
                                        bv64_setWidth32_toNat (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have hbp1 := binPairsOk_push hbpP (by omega)
                                            (a := l.setWidth 32)
                                            (b := wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32)
                                            (by rw [hl32]; exact hl_lt) hot_lt
                                            (by rw [hl32]; exact hent)
                                          refine (fun {s1 s2}
                                              (h1 : s1 = scrP.set (2 * nb.toNat) (l.setWidth 32))
                                              (h2 : s2 = s1.set (2 * nb.toNat + 1)
                                                (wstk[p.toNat]'hp_ws &&& 0x7FFFFFFF#32)) => ?_)
                                            (by assumption) (by assumption)
                                          subst h1 h2
                                          exact ⟨_, by rw [hnb1]; exact hbp1, by framecalc⟩
                                  · ftactic =>
                                      exact hJa2 nb true (p + 1) _ scrP _ (by simp [hlmP]) hbpP
                                        hdirty1 hhi1 (by framecalc)
                                  · ftactic => exact ⟨scrP, hbpP, by framecalc⟩
                                  · ftactic => exact ⟨scrP, hbpP, by framecalc⟩
                                  · ftactic => exact ⟨scrP, hbpP, by framecalc⟩
                          · ftactic => exact ⟨lmP, scrP, hlmP, hbpP, hdirtyP, hhiP, hmP⟩
                  · ftactic =>
                      have hnb : (wstk[p.toNat]'hp_ws &&& 0x80000000#32) = 0#32 := by assumption
                      obtain ⟨hrem2, hslice2⟩ :=
                        rtModeSliceOk_step_nonbin hslice hrem_pos hw0_eq hnb
                      have hsub2 : ∀ x, RTSliceContainsBin wstk (p.toNat + 2) (rem - 2) x →
                          RTSliceContainsBin wstk off.toNat sz.toNat x :=
                        fun x hx => hsubP x (.step_nonbin hrem2 hw0_eq hnb hx)
                      refine wp_join_group (ts := [i64])
                        (fun (pn, ()) m4 => pn.toNat = p.toNat + 2 ∧ m4 = mP) ?_ ?_
                      · rintro _ ⟨pn, ⟨⟩⟩ m4 ⟨hpn2, rfl⟩
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            exact ⟨by omega, by omega, rem - 2, lmP, scrP, by omega,
                              hpn2 ▸ hslice2, hlmP, hbpP,
                              fun x hx => hsub2 x (hpn2 ▸ hx), hdirtyP, hhiP, hmP⟩
                      · intro _ hJs4
                        have hp2_eq : (p + 1#64 + 1#64).toNat = p.toNat + 2 := by bv_omega
                        sym =>
                          fsteps_nogrp
                          ftactic => exact ⟨hp2_eq, rfl⟩
      · ftactic => exact hJa2 nb false p lmP scrP mP hlmP hbpP hdirtyP hhiP hmP

@[expose] public def rtEmitExpr {V : Ty → Type} {K : List Ty → Type}
    (hp pwvec pwstk ppairs nlits nb : V i64) : Expr V K [] :=
  Expr.group (sig := [[i64]]) (fun Js =>
    Blocks.cons (fun (l, ()) =>
      Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var l, Arg.var nlits, ())) (fun (bl, ()) =>
      Expr.jnz (Arg.var bl)
        (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1, ()) =>
        Expr.let_ (Op.mk (.shl i64) (Arg.var l, Arg.var c1, ())) (fun (l2, ()) =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var l2, Arg.imm 4, ())) (fun (o0, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwvec, Arg.var o0, ())) (fun (a0, ()) =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var a0)
          (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1b, ()) =>
          Expr.let_ (Op.mk (.shl i64) (Arg.var l, Arg.var c1b, ())) (fun (l2b, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var l2b, Arg.imm 1, ())) (fun (l2p, ()) =>
          Expr.let_ (Op.mk (.mul i64) (Arg.var l2p, Arg.imm 4, ())) (fun (o1, ()) =>
          Expr.let_ (Op.mk (.add i64) (Arg.var pwvec, Arg.var o1, ())) (fun (a1, ()) =>
          Expr.store (t := i32) (Arg.imm 0) (Arg.var a1)
            (Expr.let_ (Op.mk (.add i64) (Arg.var l, Arg.imm 1, ())) (fun (ln, ()) =>
            Expr.jump Js.fst (Arg.var ln, ()))))))))))))))
        (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 0, ())) (fun (z0, ()) =>
        Expr.let_ (Op.mk (.mul i64) (Arg.var z0, Arg.imm 4, ())) (fun (oz, ()) =>
        Expr.let_ (Op.mk (.add i64) (Arg.var pwstk, Arg.var oz, ())) (fun (az, ()) =>
        Expr.store (t := i32) (Arg.imm 0) (Arg.var az)
          (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 56, ())) (fun (pwl, ()) =>
          Expr.store (t := i64) (Arg.imm 1) (Arg.var pwl)
            (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 464, ())) (fun (pwu, ()) =>
            Expr.store (t := i64) (Arg.imm 0) (Arg.var pwu)
              (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 504, ())) (fun (pnb, ()) =>
              Expr.store (t := i64) (Arg.var nb) (Arg.var pnb)
                (Expr.group (sig := [[i64]]) (fun _ =>
                  Blocks.cons (fun _ => Expr.ret ()) Blocks.nil) (fun Jbrk =>
                Expr.group (sig := [[i64]]) (fun Jk =>
                  Blocks.cons (fun (k, ()) =>
                    Expr.let_ (Op.mk (.cmp .ult i64 .bool rfl) (Arg.var k, Arg.var nb, ()))
                      (fun (bk, ()) =>
                    Expr.jnz (Arg.var bk)
                      (Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1, ()) =>
                      Expr.let_ (Op.mk (.shl i64) (Arg.var k, Arg.var c1, ())) (fun (k2, ()) =>
                      Expr.let_ (Op.mk (.mul i64) (Arg.var k2, Arg.imm 4, ())) (fun (ok0, ()) =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var ppairs, Arg.var ok0, ()))
                        (fun (ak0, ()) =>
                      Expr.load i32 (Arg.var ak0) (fun a =>
                      Expr.let_ (Op.mk (.sext 32 64) (Arg.imm 1, ())) (fun (c1b, ()) =>
                      Expr.let_ (Op.mk (.shl i64) (Arg.var k, Arg.var c1b, ())) (fun (k2b, ()) =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var k2b, Arg.imm 1, ())) (fun (k2p, ()) =>
                      Expr.let_ (Op.mk (.mul i64) (Arg.var k2p, Arg.imm 4, ())) (fun (ok1, ()) =>
                      Expr.let_ (Op.mk (.add i64) (Arg.var ppairs, Arg.var ok1, ()))
                        (fun (ak1, ()) =>
                      Expr.load i32 (Arg.var ak1) (fun b =>
                      Expr.let_ (Op.mk (.and i32) (Arg.var b, Arg.imm 0x7FFFFFFF, ()))
                        (fun (bm, ()) =>
                      Expr.let_ (Op.mk (.or i32) (Arg.var bm, Arg.imm 0x80000000, ()))
                        (fun (wb, ()) =>
                      Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                        "kissat_push_watch"
                        (Arg.var hp, Arg.var a, Arg.var wb, Arg.imm 0, Arg.imm 1, ())
                        (fun (ok1, ()) =>
                      Expr.jnz (Arg.var ok1)
                        (Expr.let_ (Op.mk (.and i32) (Arg.var a, Arg.imm 0x7FFFFFFF, ()))
                          (fun (am, ()) =>
                        Expr.let_ (Op.mk (.or i32) (Arg.var am, Arg.imm 0x80000000, ()))
                          (fun (wa, ()) =>
                        Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [.bool])
                          "kissat_push_watch"
                          (Arg.var hp, Arg.var b, Arg.var wa, Arg.imm 0, Arg.imm 1, ())
                          (fun (ok2, ()) =>
                        Expr.jnz (Arg.var ok2)
                          (Expr.let_ (Op.mk (.add i64) (Arg.var k, Arg.imm 1, ())) (fun (kn, ()) =>
                          Expr.jump Jk.fst (Arg.var kn, ())))
                          (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 760, ()))
                            (fun (poom, ()) =>
                          Expr.store (t := i64) (Arg.imm 1) (Arg.var poom)
                            (Expr.jump Jbrk.fst (Arg.var k, ()))))))))
                        (Expr.let_ (Op.mk (.add i64) (Arg.var hp, Arg.imm 760, ()))
                          (fun (poom, ()) =>
                        Expr.store (t := i64) (Arg.imm 1) (Arg.var poom)
                          (Expr.jump Jbrk.fst (Arg.var k, ())))))))))))))))))))
                      (Expr.jump Jbrk.fst (Arg.var k, ()))))
                  Blocks.nil) (fun Jk => Expr.jump Jk.fst (Arg.imm 0, ()))))))))))))))))
    Blocks.nil) (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))

private theorem rt_push_bin_only_pres {cv mv : Nat} {h : FullHdr}
    {wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit ot : BitVec 32} {ok : Bool} (hcv : cv ≤ mv) (hmv : mv < 2 ^ 31)
    (hbin : ∀ j < 2 * cv, ∀ idx < watchSize wvec j,
      (wstk[watchOff wvec j + idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hpost : PushWatchPost h wvec wstk lit ((ot &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
      0#32 1#32 ok wlen' wvec' wstk' wsort')
    (hbf : (((ot &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32)
    (hcv_eq : h.cur_vars.toNat = cv) :
    ∀ j < 2 * cv, ∀ idx < watchSize wvec' j,
      (wstk'[watchOff wvec' j + idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
  have _ := hcv; have _ := hmv
  obtain ⟨_, _, _, _, _, hoth, hokt, hokf⟩ := hpost
  intro j hj idx hidx
  by_cases hje : j = lit.toNat
  · subst hje
    cases ok with
    | false =>
      obtain ⟨hsz, hk⟩ := hokf rfl (by omega)
      rw [hsz] at hidx
      rw [hk idx hidx]
      exact hbin lit.toNat (by omega) idx hidx
    | true =>
      obtain ⟨_, _, hsz, hk, hw0, _⟩ := hokt rfl
      have hcnt1 : (1#32 : BitVec 32).toNat = 1 := rfl
      rw [hsz, hcnt1] at hidx
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | heq
      · rw [hk idx hlt]
        exact hbin lit.toNat (by omega) idx hlt
      · subst heq; rw [hw0, Option.getD_some]; exact hbf
  · obtain ⟨hsz, hk⟩ := hoth j (by omega) hje
    rw [hsz] at hidx
    rw [hk idx hidx]
    exact hbin j hj idx hidx

public theorem rt_emit_wp {Γ : Env} {F : FwdExtraFrame} {Q : Post []} {X : XPost}
    (hF : FwdFrameOk F) (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith F))
    {hp nlits nb : Val i64} {h : FullHdr} {F_cur : List (List Nat)} {alen : Nat}
    {vals lm : List (BitVec 8)} {lvl ar wvec0 wstk0 wsort0 scr : List (BitVec 32)}
    {R : Mem 64 → Prop} {oom0 wlen0 wu0 nb0 : BitVec 64} {m0 : Mem 64}
    (hnlits : nlits.toNat = 2 * h.cur_vars.toNat) (hwcap : 0 < h.wcap.toNat)
    (hok0 : DenseRoundtripOk (rtHdr h oom0 wlen0 wu0 nb0) vals lvl lm wvec0 wstk0 wsort0 scr)
    (hlm : LitMarksClear h.max_vars.toNat lm)
    (hbp : BinPairsOk F_cur h.cur_vars.toNat h.scratch_cap.toNat nb.toNat scr)
    (hm0 : (Eq ((rtHdr h oom0 wlen0 wu0 nb0).At hp) ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i8) h.lit_mark lm ⋆
      array (t := i32) h.watch_vec wvec0 ⋆ array (t := i32) h.watch_stk wstk0 ⋆
      array (t := i32) h.wsort wsort0 ⋆ array (t := i32) h.scratch_buf scr ⋆
      F hp (rtHdr h oom0 wlen0 wu0 nb0) ⋆ R) m0)
    (hQ : ∀ (oom' wlen' wusable' nb' : BitVec 64) (lm' : List (BitVec 8))
        (wvec' wstk' wsort' scr' : List (BitVec 32)) (m' : Mem 64),
      let h' := rtHdr h oom' wlen' wusable' nb'
      DenseRoundtripOk h' vals lvl lm' wvec' wstk' wsort' scr' →
      LitMarksClear h.max_vars.toNat lm' →
      ModeWatchesInv F_cur h.cur_vars.toNat alen wlen'.toNat h.dense_mode ar wvec' wstk' →
      (∀ l < 2 * h.cur_vars.toNat,
        Spec.Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) = []) →
      (Eq (h'.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
        array (t := i8) h.lit_mark lm' ⋆ array (t := i32) h.watch_vec wvec' ⋆
        array (t := i32) h.watch_stk wstk' ⋆ array (t := i32) h.wsort wsort' ⋆
        array (t := i32) h.scratch_buf scr' ⋆ F hp h' ⋆ R) m' →
      Q () m') :
    wp Γ Q X (rtEmitExpr hp h.watch_vec h.watch_stk h.scratch_buf nlits nb) m0 := by
  have hmx : h.max_vars.toNat < 2 * dimacsBound := hok0.max_vars_lt
  have hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat := hok0.cur_vars_le
  have hsc_lt : h.scratch_cap.toNat < dimacsBound := hok0.scratch_cap_lt
  unfold dimacsBound at hmx hsc_lt
  unfold rtEmitExpr
  refine wp_loop_inv (ts := [i64])
    (fun (l, ()) mL => l.toNat ≤ 2 * h.cur_vars.toNat ∧ ∃ wvecL : List (BitVec 32),
      wvecL.length = 4 * h.max_vars.toNat ∧
      (∀ j < l.toNat, watchOff wvecL j = 0 ∧ watchSize wvecL j = 0) ∧
      (Eq ((rtHdr h oom0 wlen0 wu0 nb0).At hp) ⋆ array (t := i8) h.values vals ⋆
        array (t := i32) h.level lvl ⋆ array (t := i8) h.lit_mark lm ⋆
        array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstk0 ⋆
        array (t := i32) h.wsort wsort0 ⋆ array (t := i32) h.scratch_buf scr ⋆
        F hp (rtHdr h oom0 wlen0 wu0 nb0) ⋆ R) mL)
    (fun (l, ()) _ => 2 * h.cur_vars.toNat - l.toNat) ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨Nat.zero_le _, wvec0, hok0.wvec_len, fun _ h => by simp at h, hm0⟩
  · rintro _ ⟨l, ⟨⟩⟩ mL ⟨hl_le, wvecL, hwvL, hzeroL, hmL⟩ hLoop
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hl_lt : l.toNat < 2 * h.cur_vars.toNat := by grind (instances := 0)
          have h0_lt : 2 * l.toNat < wvecL.length := by omega
          have h1_lt : 2 * l.toNat + 1 < wvecL.length := by omega
          have hl1 : (l + 1).toNat = l.toNat + 1 := by bv_omega
          sym =>
            fsteps_nogrp
            · ftactic =>
                change 2 * h.cur_vars.toNat - (l + 1).toNat < 2 * h.cur_vars.toNat - l.toNat
                omega
            · ftactic =>
                refine (fun {w1 w2} (hpk0 : w1 = wvecL.set (2 * l.toNat) 0#32)
                    (hpk1 : w2 = w1.set (2 * l.toNat + 1) 0#32) => ?_)
                  (by assumption) (by assumption)
                subst hpk0 hpk1
                exact ⟨by omega, (wvecL.set (2 * l.toNat) 0#32).set (2 * l.toNat + 1) 0#32,
                  by simp [hwvL], by rw [hl1]; exact rt_wvec_zero_step h1_lt hzeroL, by framecalc⟩
      · ftactic =>
          have hl_eq : l.toNat = 2 * h.cur_vars.toNat := by grind (instances := 0)
          have hws_len : wstk0.length = h.wcap.toNat := hok0.wstk_len
          have hws0_lt : 0 < wstk0.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine (fun {ws1} (hpk_ws : ws1 = wstk0.set 0 0#32) => ?_) (by assumption)
              subst hpk_ws
              have hF1 : F hp (rtHdr h oom0 1#64 0#64 nb) = F hp (rtHdr h oom0 wlen0 wu0 nb0) :=
                (hF hp h _ (rtHdr_frame h oom0 1#64 0#64 nb)).symm.trans
                  (hF hp h _ (rtHdr_frame h oom0 wlen0 wu0 nb0))
              have hh1 := rtHdr_set_wlen_wu_nb h oom0 wlen0 wu0 nb0 1#64 0#64 nb
              have hok1 : DenseRoundtripOk (rtHdr h oom0 1#64 0#64 nb) vals lvl lm wvecL
                  (wstk0.set 0 0#32) wsort0 scr :=
                { hok0 with
                  wlen_le := (by change 1 ≤ h.wcap.toNat; omega),
                  wvec_len := hwvL,
                  wstk_len := (by rw [List.length_set]; exact hws_len) }
              have hmw1 : ModeWatchesInv F_cur h.cur_vars.toNat alen (1#64 : BitVec 64).toNat
                  h.dense_mode ar wvecL (wstk0.set 0 0#32) :=
                modeWatchesInv_reset_empty (fun j hj => hzeroL j (by omega))
              refine wp_join_group (ts := [i64])
                (fun _ mE => ∃ oomE wlenE wuE wvecE wstkE wsortE,
                  let hE := rtHdr h oomE wlenE wuE nb
                  DenseRoundtripOk hE vals lvl lm wvecE wstkE wsortE scr ∧
                  ModeWatchesInv F_cur h.cur_vars.toNat alen wlenE.toNat h.dense_mode ar wvecE
                    wstkE ∧
                  (∀ j < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvecE j,
                    (wstkE[watchOff wvecE j + idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) ∧
                  (Eq (hE.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                    array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvecE ⋆
                    array (t := i32) h.watch_stk wstkE ⋆ array (t := i32) h.wsort wsortE ⋆
                    array (t := i32) h.scratch_buf scr ⋆ F hp hE ⋆ R) mE) ?_ ?_
              · rintro _ ⟨_, ⟨⟩⟩ mE ⟨oomE, wlenE, wuE, wvecE, wstkE, wsortE, hokE, hmwE, hbinE, hmE⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    exact hQ oomE wlenE wuE nb lm wvecE wstkE wsortE scr mE hokE hlm hmwE
                      (fun j hj => arenaWatchLargePairs_eq_nil_of_bin (hbinE j hj)) hmE
              · intro _ hBrk
                refine wp_loop_inv (ts := [i64])
                  (fun (k, ()) mK => k.toNat ≤ nb.toNat ∧ ∃ wlenK wuK wvecK wstkK wsortK,
                    let hK := rtHdr h oom0 wlenK wuK nb
                    DenseRoundtripOk hK vals lvl lm wvecK wstkK wsortK scr ∧
                    ModeWatchesInv F_cur h.cur_vars.toNat alen wlenK.toNat h.dense_mode ar wvecK
                      wstkK ∧
                    (∀ j < 2 * h.cur_vars.toNat, ∀ idx < watchSize wvecK j,
                      (wstkK[watchOff wvecK j + idx]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) ∧
                    (Eq (hK.At hp) ⋆ array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                      array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wvecK ⋆
                      array (t := i32) h.watch_stk wstkK ⋆ array (t := i32) h.wsort wsortK ⋆
                      array (t := i32) h.scratch_buf scr ⋆ F hp hK ⋆ R) mK)
                  (fun (k, ()) _ => nb.toNat - k.toNat) ?_ ?_
                · intro _ hLoopK
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine ⟨Nat.zero_le _, 1#64, 0#64, wvecL, wstk0.set 0 0#32, wsort0,
                        hok1, hmw1, fun j hj idx hidx => by
                          have hzj := (hzeroL j (by omega)).2
                          rw [hzj] at hidx; simp at hidx, ?_⟩
                      rw [hF1, ← hh1]; framecalc
                · rintro _ ⟨k, ⟨⟩⟩ mK ⟨hk_le, wlenK, wuK, wvecK, wstkK, wsortK, hokK, hmwK,
                      hbinK, hmK⟩ hLoopK
                  rw [Blocks.get_here]; dsimp only
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hk_lt : k.toNat < nb.toNat := by assumption
                        have h2k_lt : 2 * k.toNat < scr.length := by
                          have := hbp.1; have := hbp.2.1; omega
                        have h2k1_lt : 2 * k.toNat + 1 < scr.length := by
                          have := hbp.1; have := hbp.2.1; omega
                        obtain ⟨a, b, ha_eq, hb_eq, ha_lt, hb_lt, hent⟩ := hbp.2.2 k.toNat hk_lt
                        have ha_get : a = scr[2 * k.toNat]'h2k_lt := by
                          rw [List.getElem?_eq_getElem h2k_lt] at ha_eq
                          exact (Option.some.inj ha_eq).symm
                        have hb_get : b = scr[2 * k.toNat + 1]'h2k1_lt := by
                          rw [List.getElem?_eq_getElem h2k1_lt] at hb_eq
                          exact (Option.some.inj hb_eq).symm
                        subst ha_get hb_get
                        have hwa := fwd_bv32_or_bin_flag (ot := scr[2 * k.toNat]'h2k_lt) (by omega)
                        have hwb :=
                          fwd_bv32_or_bin_flag (ot := scr[2 * k.toNat + 1]'h2k1_lt) (by omega)
                        have hk1 : (k + 1).toNat = k.toNat + 1 := by grind (instances := 0)
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_of_spec _ _ (hPush (hp, scr[2 * k.toNat]'h2k_lt,
                              (scr[2 * k.toNat + 1]'h2k1_lt &&& 0x7FFFFFFF#32) ||| 0x80000000#32,
                              0#32, 1#32, ()) mK _ X ?_)
                            refine ⟨rtHdr h oom0 wlenK wuK nb, wvecK, wstkK, wsortK,
                              array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                                array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.scratch_buf scr ⋆
                                R,
                              rt_ok_to_flushLargeOk hokK, modeWatchesInv_layout hmwK,
                              fun _ => hwb.2.1, fun h2 => by simp at h2, ?_, ?_⟩
                            · dsimp only [rtHdr]; framecalc
                            · intro ok1 wlen1 wu1 wvec1 wstk1 wsort1 m1
                              dsimp only; intro hpost1 hm1
                              obtain ⟨hok1', hmw1', hm1'⟩ :=
                                rt_push_bin_post hokK hmwK hb_lt hent hpost1 hm1
                              have hbin1 := rt_push_bin_only_pres hcv_le (by omega) hbinK hpost1
                                hwb.1 rfl
                              clear hm1
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    refine wp_call_of_spec _ _ (hPush (hp,
                                      scr[2 * k.toNat + 1]'h2k1_lt,
                                      (scr[2 * k.toNat]'h2k_lt &&& 0x7FFFFFFF#32) ||| 0x80000000#32,
                                      0#32, 1#32, ()) m1 _ X ?_)
                                    refine ⟨rtHdr h oom0 wlen1 wu1 nb, wvec1, wstk1, wsort1,
                                      array (t := i8) h.values vals ⋆ array (t := i32) h.level lvl ⋆
                                        array (t := i8) h.lit_mark lm ⋆
                                        array (t := i32) h.scratch_buf scr ⋆ R,
                                      rt_ok_to_flushLargeOk hok1', modeWatchesInv_layout hmw1',
                                      fun _ => hwa.2.1, fun h2 => by simp at h2, ?_, ?_⟩
                                    · dsimp only [rtHdr]; framecalc using hm1'
                                    · intro ok2 wlen2 wu2 wvec2 wstk2 wsort2 m2
                                      dsimp only; intro hpost2 hm2
                                      obtain ⟨hok2', hmw2', hm2'⟩ :=
                                        rt_push_bin_post hok1' hmw1' ha_lt
                                          (rt_entails_pair_comm hent) hpost2 hm2
                                      have hbin2 := rt_push_bin_only_pres hcv_le (by omega) hbin1
                                        hpost2 hwa.1 rfl
                                      clear hm2 hm1'
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic =>
                                            change nb.toNat - (k + 1).toNat <
                                              nb.toNat - k.toNat; omega
                                        · ftactic =>
                                            exact ⟨by omega, wlen2, wu2, wvec2, wstk2, wsort2,
                                              hok2', hmw2', hbin2, hm2'⟩
                                        · ftactic =>
                                            refine ⟨1#64, wlen2, wu2, wvec2, wstk2, wsort2,
                                              { hok2' with wlen_le := hok2'.wlen_le }, hmw2',
                                              hbin2, ?_⟩
                                            have hFo : F hp (rtHdr h 1#64 wlen2 wu2 nb) =
                                                F hp (rtHdr h oom0 wlen2 wu2 nb) :=
                                              (hF hp h _ (rtHdr_frame h 1#64 wlen2 wu2 nb)).symm
                                                |>.trans
                                                (hF hp h _ (rtHdr_frame h oom0 wlen2 wu2 nb))
                                            have hso := rtHdr_set_oom h oom0 wlen2 wu2 nb 1#64
                                            dsimp only [rtHdr] at hFo hso
                                            rw [hFo, ← hso]; framecalc
                                · ftactic =>
                                    refine ⟨1#64, wlen1, wu1, wvec1, wstk1, wsort1,
                                      { hok1' with wlen_le := hok1'.wlen_le }, hmw1', hbin1, ?_⟩
                                    have hFo :=
                                      (hF hp h _ (rtHdr_frame h 1#64 wlen1 wu1 nb)).symm.trans
                                        (hF hp h _ (rtHdr_frame h oom0 wlen1 wu1 nb))
                                    have hso := rtHdr_set_oom h oom0 wlen1 wu1 nb 1#64
                                    dsimp only [rtHdr] at hFo hso
                                    rw [hFo, ← hso]; framecalc
                    · ftactic =>
                        exact ⟨oom0, wlenK, wuK, wvecK, wstkK, wsortK, hokK, hmwK, hbinK, hmK⟩


end LeanQbe.T.Examples.Kissat.Proofs.Forward
