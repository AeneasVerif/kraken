/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Pure Helpers, Spatial Carvers & Loop Invariants for `kissat_substitute_clauses`
(`Proofs.Substitute.RewriteArHelpers`)

Provides the `8`-array spatial view (`RaScanMem0`, `ra_open_mem0`, `ra_close_mem0`,
`ra_scanRest_eq`) and pure `FullHdr` + `ArrVals` arena clause-rewrite invariants and transition
lemmas for `kissat_substitute_clauses` (zero `Src.*` imports, zero `Proof.*` imports, zero
`FullMem`, zero `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 0. Pure-Kernel `Nat`, `BitVec` & `ArrVals` Micro-Helpers -/

private theorem ra_proj {α : Type _} (f : FullHdr → α) {a b : FullHdr} (h : a = b)
    {v : α} (hv : f b = v) : f a = v := (congrArg f h).trans hv

private theorem ra_bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x :=
  BitVec.eq_of_toNat_eq (Common.bv32_ofNat_toNat x.isLt)
private theorem ra_lt_2mv {x cv mv : Nat} (hx : x < 2 * cv) (hle : cv ≤ mv) : x < 2 * mv :=
  Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hle)
private theorem ra_lt_add3 (p : Nat) : p < p + 3 := Nat.lt_add_of_pos_right (by decide)
private theorem ra_add1_lt_add3 (p : Nat) : p + 1 < p + 3 := Nat.add_lt_add_left (by decide) p
private theorem ra_add2_lt_add3 (p : Nat) : p + 2 < p + 3 := Nat.add_lt_add_left (by decide) p
private theorem ra_lt_of_add3_le {p n : Nat} (h : p + 3 ≤ n) : p < n :=
  Nat.lt_of_lt_of_le (ra_lt_add3 p) h
private theorem ra_add1_lt_of_add3_le {p n : Nat} (h : p + 3 ≤ n) : p + 1 < n :=
  Nat.lt_of_lt_of_le (ra_add1_lt_add3 p) h
private theorem ra_add2_lt_of_add3_le {p n : Nat} (h : p + 3 ≤ n) : p + 2 < n :=
  Nat.lt_of_lt_of_le (ra_add2_lt_add3 p) h
private theorem ra_add3_lt_of_blk {p sz n : Nat} (hsz : 0 < sz) (h : p + 3 + sz ≤ n) : p + 3 < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsz) h
private theorem ra_add4_lt_of_blk {p sz n : Nat} (hsz : 1 < sz) (h : p + 3 + sz ≤ n) : p + 4 < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hsz (p + 3)) h
private theorem ra_lit_lt_of_blk {p sz j n : Nat} (hj : j < sz) (h : p + 3 + sz ≤ n) :
    p + 3 + j < n := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (p + 3)) h
private theorem ra_sub1_lt_of_blk {p sz n : Nat} (hsz : 1 ≤ sz) (h : p + 3 + sz ≤ n) :
    p + 3 + sz - 1 < n :=
  Nat.lt_of_lt_of_le
    (Nat.sub_lt (Nat.lt_of_lt_of_le hsz (Nat.le_add_left sz (p + 3))) Nat.zero_lt_one) h
private theorem ra_lt_succ_of_ne {j k : Nat} (hj : j < k + 1) (hne : j ≠ k) : j < k :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne
private theorem ra_ne_add_pos {p k : Nat} (hk : 0 < k) : p ≠ p + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right hk)
private theorem ra_add3_add_ne_0 (p j : Nat) : p + 3 + j ≠ p :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (ra_lt_add3 p) (Nat.le_add_right _ _))
private theorem ra_add3_add_ne_1 (p j : Nat) : p + 3 + j ≠ p + 1 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (ra_add1_lt_add3 p) (Nat.le_add_right _ _))
private theorem ra_add3_add_ne_2 (p j : Nat) : p + 3 + j ≠ p + 2 :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (ra_add2_lt_add3 p) (Nat.le_add_right _ _))
private theorem ra_add3_add_ne_last {p j sz : Nat} (hj : j < sz - 1) (hsz : 1 ≤ sz) :
    p + 3 + j ≠ p + 3 + sz - 1 :=
  Nat.add_sub_assoc hsz (p + 3) ▸ Nat.ne_of_lt (Nat.add_lt_add_left hj (p + 3))
private theorem ra_sub_add1_le_sub {a t n : Nat} (hat : a ≤ t) (htn : t < n) :
    t - a + 1 ≤ n - a :=
  Nat.sub_add_comm hat ▸ Nat.sub_le_sub_right (Nat.succ_le_of_lt htn) a
private theorem ra_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le (Nat.add_comm a b ▸ h)
private theorem ra_sub_lt_of_lt_add {a b c : Nat} (ha : a ≤ c) (h : c < a + b) : c - a < b :=
  Nat.sub_lt_left_of_lt_add ha (Nat.add_comm a b ▸ h)
private theorem ra_lt_of_add3_le_blk {a p sz i : Nat} (ha : a < p + 3) (h : p + 3 + sz ≤ i) :
    a < i := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)) h

/-! ## 1. Spatial Carvers & Scan Header Equivalence -/

/-- `8`-array active footprint directly accessed inside `kissat_substitute_clauses` loops. -/
@[expose] public def raScanArrs : List ArrayFieldTag :=
  [.arena, .repr, .lit_mark, .values, .work_stk1, .tarjan_mark, .flags, .scratch_buf]

/-- Complement of `raScanArrs` inside `substClausesArrs`. -/
@[expose] public def raScanRest : List ArrayFieldTag :=
  substClausesArrs.filter (· ∉ raScanArrs)

/-- Header fields mutated directly inside a clause rewrite step (`arena_garbage`, `num_redundant`,
`num_irred`, `oom`). -/
@[expose] public def RaHdrEq (h_out h : FullHdr) : Prop :=
  h = (((h_out.set_arena_garbage h.arena_garbage).set_num_redundant
    h.num_redundant).set_num_irred h.num_irred).set_oom h.oom

public theorem raHdrEq_refl (h : FullHdr) : RaHdrEq h h := rfl

public theorem raHdrEq_set_ag {h_out h : FullHdr} (heq : RaHdrEq h_out h) (ag : BitVec 64) :
    RaHdrEq h_out (h.set_arena_garbage ag) := by
  unfold RaHdrEq at heq ⊢; rw [heq]; rfl

public theorem raHdrEq_set_num_redundant {h_out h : FullHdr} (heq : RaHdrEq h_out h)
    (nr : BitVec 64) : RaHdrEq h_out (h.set_num_redundant nr) := by
  unfold RaHdrEq at heq ⊢; rw [heq]; rfl

public theorem raHdrEq_set_num_irred {h_out h : FullHdr} (heq : RaHdrEq h_out h)
    (ni : BitVec 64) : RaHdrEq h_out (h.set_num_irred ni) := by
  unfold RaHdrEq at heq ⊢; rw [heq]; rfl

public theorem raHdrEq_set_oom {h_out h : FullHdr} (heq : RaHdrEq h_out h) (oom : BitVec 64) :
    RaHdrEq h_out (h.set_oom oom) := by
  unfold RaHdrEq at heq ⊢; rw [heq]; rfl

public theorem raHdrEq_denseFrame {h_out h : FullHdr} (heq : RaHdrEq h_out h) :
    DenseHdrFrame h_out h := by
  rw [heq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem raHdrEq_bounds {h_out h : FullHdr} (heq : RaHdrEq h_out h)
    (hb : SubstHdrBounds h_out) : SubstHdrBounds h :=
  substHdrBounds_of_denseFrame (raHdrEq_denseFrame heq) (by rw [heq]; exact { hb.dense with }) hb

/-- `8`-array + `raScanRest` spatial predicate with `h0`-anchored pointers so every arena/repr/
`lit_mark`/`values`/`work_stk1`/`tarjan_mark`/`flags`/`scratch_buf` access matches syntactically. -/
public abbrev RaScanMem0 (F : SubstExtraFrame) (hp : BitVec 64) (h0 h_out h1 : FullHdr)
    (vs1 : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h1.At hp) ⋆ array (t := i32) h0.arena vs1.arena ⋆
  array (t := i32) h0.repr vs1.repr ⋆ array (t := i8) h0.lit_mark vs1.lit_mark ⋆
  array (t := i8) h0.values vs1.values ⋆ array (t := i32) h0.work_stk1 vs1.work_stk1 ⋆
  array (t := i32) h0.tarjan_mark vs1.tarjan_mark ⋆
  array (t := i32) h0.flags vs1.flags ⋆ array (t := i32) h0.scratch_buf vs1.scratch_buf ⋆
  ArrSet h_out raScanRest vs1 ⋆ F hp h_out ⋆ R

private theorem raScanArrs_eq (h0 : FullHdr) (vs : ArrVals) :
    ArrSet h0 raScanArrs vs =
      (array (t := i32) h0.arena vs.arena ⋆ array (t := i32) h0.repr vs.repr ⋆
       array (t := i8) h0.lit_mark vs.lit_mark ⋆ array (t := i8) h0.values vs.values ⋆
       array (t := i32) h0.work_stk1 vs.work_stk1 ⋆
       array (t := i32) h0.tarjan_mark vs.tarjan_mark ⋆
       array (t := i32) h0.flags vs.flags ⋆ array (t := i32) h0.scratch_buf vs.scratch_buf) := by
  simp only [raScanArrs, ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp, sep_assoc]

private theorem ra_rest_set {vs vs_out : ArrVals} {b : ArrayFieldTag}
    (hb : b ∈ raScanArrs) (xs : List (Val b.elemTy))
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs a = vs_out a) :
    ∀ a ∈ substClausesArrs, a ∉ raScanArrs → (vs.set b xs) a = vs_out a :=
  fun a ha hnot => (Lib.arrVals_get_set_ne_of_not_mem hnot hb xs).trans (hrest a ha hnot)

private theorem ra_get_set_rest {vs : ArrVals} {a : ArrayFieldTag} (ha : a ∉ raScanArrs)
    (b : ArrayFieldTag) (hb : b ∈ raScanArrs) (xs : List (Val b.elemTy)) :
    (vs.set b xs) a = vs a :=
  Lib.arrVals_get_set_ne_of_not_mem ha hb xs

public theorem ra_open_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RaHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SubstMem hp h1 substClausesArrs vs ⋆ F hp h1 ⋆ R) m) :
    RaScanMem0 F hp h0 h_out h1 vs R m := by
  have hfr := raHdrEq_denseFrame heq
  rw [← hF hp h_out h1 hfr] at hm
  have hm1 := substMem_carve_sub substClausesArrs_nodup (sub := raScanArrs) (by decide) (by decide)
    hp h1 vs (F hp h_out ⋆ R) (by simpa only [sep_assoc] using hm)
  rw [SubstMem, ArrSet.congr_hdr (h' := h0) (hfr0.cfg.trans hfr.cfg).symm, raScanArrs_eq,
    ArrSet.congr_hdr (h' := h_out) hfr.cfg.symm] at hm1
  simpa only [RaScanMem0, raScanRest, sep_assoc] using hm1

public theorem ra_close_mem0 {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h0 h_out h1 : FullHdr} (hfr0 : DenseHdrFrame h0 h_out)
    (heq : RaHdrEq h_out h1) {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : RaScanMem0 F hp h0 h_out h1 vs R m) :
    (SubstMem hp h1 substClausesArrs vs ⋆ F hp h1 ⋆ R) m := by
  have hfr := raHdrEq_denseFrame heq
  rw [← hF hp h_out h1 hfr]
  have hm1 : (SubstMem hp h1 raScanArrs vs ⋆ ArrSet h1 raScanRest vs ⋆ (F hp h_out ⋆ R)) m := by
    rw [SubstMem, ArrSet.congr_hdr (h' := h0) (hfr0.cfg.trans hfr.cfg).symm, raScanArrs_eq,
      ArrSet.congr_hdr (h' := h_out) hfr.cfg.symm]
    simpa only [RaScanMem0, sep_assoc] using hm
  have hm2 := substMem_merge_sub substClausesArrs_nodup (sub := raScanArrs) (by decide) (by decide)
    hp rfl (vs := vs) (vs' := vs) hm1
  have hvs : mergeArrVals raScanArrs vs vs = vs := ArrVals.ext fun a =>
    if ha : a ∈ raScanArrs then mergeArrVals_mem ha else mergeArrVals_not_mem ha
  rw [hvs, ← sep_assoc] at hm2; exact hm2

public theorem ra_scanRest_eq {h_out : FullHdr} {vs : ArrVals}
    {ar rp ws1 tmk fl sb : List (BitVec 32)} {lm va : List (BitVec 8)} :
    ArrSet h_out raScanRest
      { vs with
        arena := ar, repr := rp, lit_mark := lm,
        values := va, work_stk1 := ws1, tarjan_mark := tmk,
        flags := fl, scratch_buf := sb } =
    ArrSet h_out raScanRest vs :=
  ArrSet.congr_vals fun a ha => by
    have h : a ∉ raScanArrs := by
      simp only [raScanRest, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2
    exact (ra_get_set_rest h .scratch_buf (by decide) sb).trans <|
      (ra_get_set_rest h .flags (by decide) fl).trans <|
      (ra_get_set_rest h .tarjan_mark (by decide) tmk).trans <|
      (ra_get_set_rest h .work_stk1 (by decide) ws1).trans <|
      (ra_get_set_rest h .values (by decide) va).trans <|
      (ra_get_set_rest h .lit_mark (by decide) lm).trans <|
      (ra_get_set_rest h .repr (by decide) rp).trans <|
      ra_get_set_rest h .arena (by decide) ar

public theorem ra_set_oom_inv {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hb : SubstHdrBounds h) (hlen : ArrLensOk h substClausesArrs vs)
    (hinv : SubstRewriteInvW F0 F_cur h vs) (oom : BitVec 64) :
    let h' := h.set_oom oom
    DenseHdrFrame h h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substClausesArrs vs ∧
    SubstRewriteInvW F0 F_cur h' vs := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hfr, substHdrBounds_of_denseFrame hfr { hb.dense with } hb,
    Lib.arrLensOk_subset_congr_hdr (h := h) (h' := h.set_oom oom) rfl (fun _ ha => ha) hlen,
    substRewriteInvW_set_oom hinv oom⟩

public theorem ra_set_oom_mem {F : SubstExtraFrame} (hF : SubstExtraFrameOk F)
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (oom : BitVec 64)
    (hm : (Eq ((h.set_oom oom).At hp) ⋆ ArrSet h substClausesArrs vs ⋆ F hp h ⋆ R) m) :
    (SubstMem hp (h.set_oom oom) substClausesArrs vs ⋆ F hp (h.set_oom oom) ⋆ R) m := by
  have hfr : DenseHdrFrame h (h.set_oom oom) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ArrSet.congr_hdr (h := h) (h' := h.set_oom oom) rfl, hF hp h (h.set_oom oom) hfr] at hm
  exact hm

/-! ## 2. Pure BitVec & List Utilities -/

public theorem ra_u64_shl1_toNat (x : BitVec 64) (hx : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat :=
  Common.bv64_shl1_nat_toNat hx

public theorem ra_bit23_or_garb (w : BitVec 32) :
    ((w ||| 0x00080000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) :=
  bit23_or_garb w

public theorem ra_bit19_or_garb_ne0 (w : BitVec 32) :
    ((w ||| 0x00080000#32) &&& 0x00080000#32) ≠ 0#32 :=
  bit19_or_garb_ne0 w

public theorem ra_bit23_or_shrk (w : BitVec 32) :
    ((w ||| 0x00800000#32) &&& 0x00800000#32) ≠ 0#32 :=
  bit23_or_shrk w

public theorem ra_litVar_eq_iff (a b : Nat) : a / 2 = b / 2 ↔ a = b ∨ a = b ^^^ 1 := by
  constructor
  · intro h
    have ha := Nat.div_add_mod a 2
    have hb := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · left; rw [← ha, ← hb, h, ha0, hb0]
    · right; rw [← ha, ← hb, h, ha0, hb1, Common.nat_two_mul_add_one_xor_one, Nat.add_zero]
    · right
      let q := b / 2
      have ha' : a = 2 * q + 1 := by rw [← ha, h, ha1]
      have hb' : b = 2 * q := by rw [← hb, hb0, Nat.add_zero]
      rw [ha', hb', Common.nat_two_mul_xor_one]
    · left; rw [← ha, ← hb, h, ha1, hb1]
  · rintro (rfl | rfl)
    · rfl
    · exact Common.nat_xor1_div2 b

public theorem ra_litNeg_lt_two_mul {l n : Nat} (h : l < 2 * n) : l ^^^ 1 < 2 * n :=
  Common.nat_xor1_lt h

public theorem ra_bv32_xor1_toNat (x : BitVec 32) : (x ^^^ 1#32).toNat = x.toNat ^^^ 1 :=
  Common.bv32_xor1_toNat x

public theorem ra_bv8_setWidth32_eq_zero {x : BitVec 8} (h : BitVec.setWidth 32 x = 0#32) :
    x = 0#8 :=
  (Common.bv8_zext32_zero_iff x).mp h

public theorem ra_bv32_add1_toNat {k : BitVec 32} (hk : k.toNat + 1 < 2 ^ 32) :
    (k + 1#32).toNat = k.toNat + 1 :=
  Common.bv32_add1_toNat hk

public theorem ra_off3_toNat {p : BitVec 64} {k : BitVec 32} (h : p.toNat + 3 + k.toNat < 2 ^ 64) :
    (p + 3#64 + BitVec.setWidth 64 k).toNat = p.toNat + 3 + k.toNat :=
  Common.bv64_add3_zext_toNat h

/-- Empty-large-watch preservation across a scan/propagation boundary. -/
public abbrev RaNoLargePres (h0 h' : FullHdr) (vs0 vs' : ArrVals) : Prop :=
  (∀ l < 2 * h0.cur_vars.toNat,
    arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec l)
      (watchSize vs0.watch_vec l) = []) →
  ∀ l < 2 * h'.cur_vars.toNat,
    arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
      (watchSize vs'.watch_vec l) = []

public theorem raNoLargePres_refl (h : FullHdr) (vs : ArrVals) :
    RaNoLargePres h h vs vs := fun hnol l hl => hnol l hl

public theorem raNoLargePres_trans {h0 h1 h2 : FullHdr} {vs0 vs1 vs2 : ArrVals}
    (h01 : RaNoLargePres h0 h1 vs0 vs1) (h12 : RaNoLargePres h1 h2 vs1 vs2) :
    RaNoLargePres h0 h2 vs0 vs2 := fun hnol l hl => h12 (h01 hnol) l hl

public theorem raNoLargePres_congr_wv_ws {h0 h1 h2 : FullHdr} {vs0 vs1 vs2 : ArrVals}
    (hnol : RaNoLargePres h0 h1 vs0 vs1) (hcv : h2.cur_vars = h1.cur_vars)
    (hwv : vs2.watch_vec = vs1.watch_vec) (hws : vs2.watch_stk = vs1.watch_stk) :
    RaNoLargePres h0 h2 vs0 vs2 := fun h0nol l hl => by
  rw [hwv, hws]; exact hnol h0nol l (by rw [← hcv]; exact hl)

private theorem ra_watchBinExtend_prefix {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk' : List (BitVec 32)} {lit p' base : Nat} :
    ∀ k, (∀ j, base ≤ j → j < base + k →
      ∃ w0 : BitVec 32,
        wstk'[p' + j]? = some w0 ∧ (w0 &&& 0x80000000#32) ≠ 0#32 ∧ w0 ≠ 0xFFFFFFFF#32 ∧
        (w0 &&& 0x7FFFFFFF#32).toNat < 2 * cv ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7FFFFFFF#32).toNat])) →
    WatchSliceOk F_cur cv al ar wstk' lit p' base →
    WatchSliceOk F_cur cv al ar wstk' lit p' (base + k) ∧
      arenaWatchLargePairs wstk' p' (base + k) = arenaWatchLargePairs wstk' p' base
  | 0, _, hsl => ⟨by rw [Nat.add_zero]; exact hsl, rfl⟩
  | k + 1, hk, hsl => by
    obtain ⟨hsl_k, hlp_k⟩ := ra_watchBinExtend_prefix k
      (fun j hj1 hj2 => hk j hj1 (Nat.lt_succ_of_lt hj2)) hsl
    obtain ⟨w0, hw0, hfl, hne, hlt, hent⟩ :=
      hk (base + k) (Nat.le_add_right base k) (Nat.lt_succ_self (base + k))
    have hsl_k1 : WatchSliceOk F_cur cv al ar wstk' lit p' (base + k + 1) :=
      wsAppendBin (Nat.le_refl _) (fun _ h => h) (fun _ _ => rfl) hsl_k hw0 hfl hne hlt hent
    have hlp_k1 : arenaWatchLargePairs wstk' p' (base + k + 1) =
        arenaWatchLargePairs wstk' p' (base + k) :=
      arenaWatchLargePairs_append_bin_of_ws hsl_k hw0 hfl
    exact ⟨Nat.add_assoc base k 1 ▸ hsl_k1, Nat.add_assoc base k 1 ▸ hlp_k1.trans hlp_k⟩

public theorem ra_watchBinExtend_slices {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals}
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len) (har : vs'.arena = vs.arena)
    (hwat : Dense.WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk)
    (hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat vs'.watch_vec vs'.watch_stk)
    (hwext : Spec.Clause.WatchBinExtendOk F_cur h vs vs') :
    Dense.WatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk ∧
    (∀ l < 2 * h.cur_vars.toNat,
      arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
      arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l)) := by
  have hsl_eq : ∀ l < 2 * h.cur_vars.toNat,
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs'.watch_stk
        l (watchOff vs'.watch_vec l) (watchSize vs'.watch_vec l) ∧
      arenaWatchLargePairs vs'.watch_stk (watchOff vs'.watch_vec l)
        (watchSize vs'.watch_vec l) =
      arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
        (watchSize vs.watch_vec l) := fun l hl => by
    obtain ⟨hsz_le, hpre, happ⟩ := hwext l hl
    obtain ⟨hsl1, hlp1⟩ := ra_watchBinExtend_prefix
      (watchSize vs'.watch_vec l - watchSize vs.watch_vec l)
      (fun j hj1 hj2 => happ j hj1 (Nat.add_sub_cancel' hsz_le ▸ hj2))
      (Dense.watchSliceOk_relocate hpre (hwat.slices l hl))
    rw [Nat.add_sub_cancel' hsz_le] at hsl1 hlp1
    exact ⟨hsl1, hlp1.trans (Dense.arenaWatchLargePairs_congr_slice hpre)⟩
  exact ⟨⟨hlay', fun l hl => hcv ▸ hal ▸ har ▸ (hsl_eq l (hcv ▸ hl)).1⟩,
    fun l hl => (hsl_eq l hl).2⟩

public theorem ra_values_false_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) (hl0 : h.cur_level = 0#64)
    {rl : Nat} (hrl_lt : rl < 2 * h.cur_vars.toNat)
    (hnsgt : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 (vs.values[rl]?.getD 0#8)))
    (hne0 : BitVec.signExtend 32 (vs.values[rl]?.getD 0#8) ≠ 0#32) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [rl ^^^ 1]) := by
  have hneg : vs.values[rl]?.getD 0#8 = 0xFF#8 :=
    Common.bv8_dom_neg_of_not_pos_ne0 (hw.vals_domain rl hrl_lt) hnsgt hne0
  have hpos : vs.values[rl ^^^ 1]?.getD 0#8 = 1#8 := (hw.vals_neg_iff rl hrl_lt).mp hneg
  have hnl_lt : rl ^^^ 1 < 2 * h.cur_vars.toNat := ra_litNeg_lt_two_mul hrl_lt
  have hlv0 : (vs.level[(rl ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
    have hle := hw.vals_lvl_le (rl ^^^ 1) hnl_lt hpos
    rw [hl0] at hle; exact Nat.le_zero.mp hle
  exact hw.vals_level0_sound (rl ^^^ 1) hnl_lt hpos hlv0

public theorem ra_cov_entails_slice {F_cur : List (List Nat)} {ar_o ar2 : List (BitVec 32)}
    {p sz nsz : Nat}
    (hbd : p + 3 + sz ≤ ar_o.length)
    (hent_o : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (arenaClauseLits ar_o p)))
    (hsz_eq : sz = arenaClauseSize ar_o p)
    (hcov : ∀ j < sz,
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(ar_o[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
      ∃ m < nsz, LitEquiv (cnfOfClauses F_cur)
        (ar_o[p + 3 + j]?.getD 0#32).toNat
        (ar2[p + 3 + m]?.getD 0#32).toNat) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz).map fun m => (ar2[p + 3 + m]?.getD 0#32).toNat)) := by
  rw [CNF.entails_clause_def] at hent_o ⊢; intro α hα
  obtain ⟨l, hl_mem, hl_true⟩ := List.any_eq_true.mp ((clauseEvalVal_iff α _).mpr (hent_o α hα))
  obtain ⟨j, hj, rfl⟩ := (arenaClauseLits_mem_iff (hsz_eq ▸ hbd)).mp hl_mem
  rcases hcov j (hsz_eq.symm ▸ hj) with hfalse | ⟨m, hm, heqv⟩
  · have hsf := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp hfalse α hα)
    simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at hsf
    change evalLitVal α (litNeg _) = true at hsf
    rw [evalLitVal_litNeg, hl_true] at hsf; cases hsf
  · rw [← clauseEvalVal_iff, clauseEvalVal, List.any_eq_true]
    exact ⟨_, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, litEquiv_eval hα heqv ▸ hl_true⟩

public theorem ra_nsz0_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs) {p sz : Nat}
    (hp_ref : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p = false)
    (hbd : p + 3 + sz ≤ vs.arena.length)
    (hsz_eq : sz = arenaClauseSize vs.arena p)
    (hcov : ∀ j < sz,
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(vs.arena[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
      ∃ m < 0, LitEquiv (cnfOfClauses F_cur)
        (vs.arena[p + 3 + j]?.getD 0#32).toNat
        (vs.arena[p + 3 + m]?.getD 0#32).toNat) :
    (cnfOfClauses F_cur).Unsat ∧ F0.Unsat := by
  have h0 := ra_cov_entails_slice (ar2 := vs.arena) hbd
    (hw.arena.entails p hp_ref hng) hsz_eq hcov
  rw [List.range_zero, List.map_nil] at h0
  have hcur : (cnfOfClauses F_cur).Unsat := CNF.unsat_iff_not_sat.mpr fun α hα => by
    have hs := (clauseEvalVal_iff α _).mpr (CNF.entails_clause_def.mp h0 α hα)
    cases hs
  exact ⟨hcur, hw.ext_sound.2 hcur⟩

/-! ## 3. Generic Level-0 Arena Block Replacement, Garbage & In-Place Shrink -/

private theorem ra_coreWitnessInv_l0_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h2 : FullHdr} {vs1 vs2 : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h1 vs1) (hl0 : h1.cur_level = 0#64)
    (hcv : h2.cur_vars = h1.cur_vars) (hinc : h2.inconsistent = h1.inconsistent)
    (hcl : h2.cur_level = h1.cur_level) (hte : h2.trail_end = h1.trail_end)
    (hva : vs2.values = vs1.values) (hlv : vs2.level = vs1.level)
    (hrs : vs2.reason = vs1.reason) (htr : vs2.trail = vs1.trail)
    (htp : vs2.trail_pos = vs1.trail_pos) (hft : vs2.frame_trail = vs1.frame_trail)
    (ha' : ArenaClausesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat vs2.arena)
    (hwat : ModeWatchesInv F_cur h2.cur_vars.toNat h2.arena_len.toNat h2.wlen.toNat
      h2.dense_mode vs2.arena vs2.watch_vec vs2.watch_stk)
    (hsrch : ∀ r ∈ arenaClauseRefs vs2.arena h2.arena_len.toNat,
      ((vs2.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (vs2.arena[r + 1]?.getD 0#32).toNat ∧
      (vs2.arena[r + 1]?.getD 0#32).toNat < (vs2.arena[r + 2]?.getD 0#32).toNat) :
    CoreWitnessInv F0 F_cur h2 vs2 :=
  have hrsn : ∀ idx < h2.trail_end.toNat,
      vs2.reason[(vs2.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 :=
    fun idx hidx => by
      rw [hrs, htr]
      exact hw.level0_rsn_none idx (hte ▸ hidx) (by
        have hle := hw.lvl_le idx (hte ▸ hidx); rw [hl0] at hle; exact Nat.le_zero.mp hle)
  { ext_sound := hcv.symm ▸ hw.ext_sound, inconsistent_sound := hinc.symm ▸ hw.inconsistent_sound
    arena := ha', watches := hwat
    cur_level_le := hcl.symm ▸ hte.symm ▸ hw.cur_level_le
    trail_lits_lt := htr.symm ▸ hte.symm ▸ hcv.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hte.symm ▸ hw.trail_vars_nodup
    vals_domain := hva.symm ▸ hcv.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hcv.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hte.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hcv.symm ▸ hte.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva.symm ▸ hlv.symm ▸ hcv.symm ▸ hcl.symm ▸ hw.vals_lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hte.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hcl.symm ▸ hte.symm ▸ hw.levels_inhabited
    vals_level0_sound := hva.symm ▸ hlv.symm ▸ hcv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hte.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hcv.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft.symm ▸ hcl.symm ▸ hte.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hcl.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hft.symm ▸ hlv.symm ▸ htr.symm ▸ hcl.symm ▸ hw.frame_trail_before_lt
    reason_inv := fun idx hidx hne => absurd (hrsn idx hidx) hne
    reason_lit_mem := fun idx hidx hne => absurd (hrsn idx hidx) hne
    srch_ok := hsrch }

public theorem ra_arenaBlockReplace_l0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out h' : FullHdr} {vs_out vs' : ArrVals} {cref : Nat}
    (hb : SubstHdrBounds h_out) (hlen : ArrLensOk h_out substClausesArrs vs_out)
    (hinv : SubstRewriteInvW F0 F_cur h_out vs_out)
    (heq : RaHdrEq h_out h')
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs' a = vs_out a)
    (hrp_eq : vs'.repr = vs_out.repr) (hva : vs'.values = vs_out.values)
    (hws1_len : vs'.work_stk1.length = 2 * h_out.max_vars.toNat)
    (htmk_len : vs'.tarjan_mark.length = 2 * h_out.max_vars.toNat)
    (hfl_len : vs'.flags.length = h_out.max_vars.toNat)
    (hsb_len : vs'.scratch_buf.length = h_out.scratch_cap.toNat)
    (href : cref ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (har'_len : vs'.arena.length = h_out.arena_cap.toNat)
    (hlm'_len : vs'.lit_mark.length = 2 * h_out.max_vars.toNat)
    (hlm'_zero : LitMarkZero h_out vs'.lit_mark)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs_out.arena cref ≤ i →
      vs'.arena[i]? = vs_out.arena[i]?)
    (hnxt_cref : arenaNextOff vs'.arena h_out.arena_len.toNat cref =
      arenaNextOff vs_out.arena h_out.arena_len.toNat cref)
    (hsz_cref : 3 ≤ (vs'.arena[cref + 2]?.getD 0#32).toNat ∧
      (vs'.arena[cref + 2]?.getD 0#32).toNat ≤ arenaClauseSize vs_out.arena cref)
    (hshrk_cref : (vs'.arena[cref]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 →
      ∃ t, cref + 3 + (vs'.arena[cref + 2]?.getD 0#32).toNat ≤ t ∧ t < h_out.arena_len.toNat ∧
        vs'.arena[t]? = some 0xFFFFFFFF#32)
    (hsrch_cref : ((vs'.arena[cref]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (vs'.arena[cref + 1]?.getD 0#32).toNat ∧
      (vs'.arena[cref + 1]?.getD 0#32).toNat < (vs'.arena[cref + 2]?.getD 0#32).toNat)
    (hlive_cref : (vs'.arena[cref]?.getD 0#32 &&& 0x00080000#32) = 0#32 →
      (∀ j < (vs'.arena[cref + 2]?.getD 0#32).toNat,
        (vs'.arena[cref + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat) ∧
      (∀ i j, i < j → j < (vs'.arena[cref + 2]?.getD 0#32).toNat →
        (vs'.arena[cref + 3 + i]?.getD 0#32).toNat / 2 ≠
        (vs'.arena[cref + 3 + j]?.getD 0#32).toNat / 2) ∧
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((List.range (vs'.arena[cref + 2]?.getD 0#32).toNat).map fun j =>
          (vs'.arena[cref + 3 + j]?.getD 0#32).toNat))) :
    DenseHdrFrame h_out h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substClausesArrs vs' ∧
    SubstRewriteInvW F0 F_cur h' vs' ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat ∧
    h'.arena_len = h_out.arena_len := by
  have hfr := raHdrEq_denseFrame heq; have hb' := raHdrEq_bounds heq hb
  have hw := hinv.core.witness; have ha := hw.arena
  have hcref_wf := ha.refs_wf cref href; have hale := hb.dense.arena_len_le
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := hlen .arena (by decide)
  have hmv' : h'.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hlen' : ArrLensOk h' substClausesArrs vs' := fun a ha' => by
    rw [expectedArrLen_congr_hdr hfr.cfg]
    by_cases h1 : a = .arena; · subst h1; exact har'_len
    by_cases h2 : a = .lit_mark; · subst h2; exact hlm'_len
    by_cases h3 : a = .repr
    · subst h3; exact (congrArg List.length hrp_eq).trans (hlen .repr (by decide))
    by_cases h4 : a = .values
    · subst h4; exact (congrArg List.length hva).trans (hlen .values (by decide))
    by_cases h5 : a = .work_stk1; · subst h5; exact hws1_len
    by_cases h6 : a = .tarjan_mark; · subst h6; exact htmk_len
    by_cases h7 : a = .flags; · subst h7; exact hfl_len
    by_cases h8 : a = .scratch_buf; · subst h8; exact hsb_len
    have hnot : a ∉ raScanArrs := fun hm => by
      simp only [raScanArrs, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
    rw [hrest a ha' hnot]; exact hlen a ha'
  have hblk_eq : ∀ r ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat, r ≠ cref →
      ∀ i, r ≤ i → i < arenaNextOff vs_out.arena h_out.arena_len.toNat r →
        vs'.arena[i]? = vs_out.arena[i]? := fun r hr hne i hi1 hi2 => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hout i (Or.inl (Nat.lt_of_lt_of_le hi2 (arenaScanRefs_disjoint hr href hlt)))
    · exact hout i (Or.inr (Nat.le_trans hcref_wf.2.2.1
        (Nat.le_trans (arenaScanRefs_disjoint href hr hgt) hi1)))
  have hnxt : ∀ r ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat,
      arenaNextOff vs'.arena h_out.arena_len.toNat r =
        arenaNextOff vs_out.arena h_out.arena_len.toNat r := fun r hr => by
    by_cases hrc : r = cref
    · subst r; exact hnxt_cref
    · have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hrc
      have hr3 := Nat.le_trans (Nat.le_add_right _ _) hrwf.2.2.1
      exact arenaNextOff_congr_block (hbe r (Nat.le_refl r) (ra_lt_of_add3_le hr3))
        (hbe (r + 2) (Nat.le_add_right r 2) (ra_add2_lt_of_add3_le hr3))
        fun i hi1 hi2 => hbe i
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ _)) hi1) hi2
  have hrefs : arenaClauseRefs vs'.arena h_out.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat := arenaClauseRefs_congr hnxt
  have hother : ∀ r ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat, r ≠ cref →
      arenaClauseSize vs'.arena r = arenaClauseSize vs_out.arena r ∧
      arenaClauseGarb vs'.arena r = arenaClauseGarb vs_out.arena r ∧
      arenaClauseLits vs'.arena r = arenaClauseLits vs_out.arena r := fun r hr hne => by
    have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hne
    have hr3 := Nat.le_trans (Nat.le_add_right _ _) hrwf.2.2.1
    have hblk_r := Nat.le_trans (Nat.le_trans hrwf.2.2.1 hrwf.2.2.2.1) hale
    have hszr : arenaClauseSize vs'.arena r = arenaClauseSize vs_out.arena r := by
      unfold arenaClauseSize; rw [hbe (r + 2) (Nat.le_add_right r 2) (ra_add2_lt_of_add3_le hr3)]
    refine ⟨hszr,
      by unfold arenaClauseGarb arenaHdr; rw [hbe r (Nat.le_refl r) (ra_lt_of_add3_le hr3)],
      arenaClauseLits_eq_of_hold (harl_o.symm ▸ hblk_r) (har'_len.symm ▸ hszr.symm ▸ hblk_r) hszr
        fun j hj => hbe (r + 3 + j) (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ _))
          (ra_lit_lt_of_blk hj hrwf.2.2.1)⟩
  have hclits : arenaClauseLits vs'.arena cref =
      (List.range (vs'.arena[cref + 2]?.getD 0#32).toNat).map fun j =>
        (vs'.arena[cref + 3 + j]?.getD 0#32).toNat :=
    list_drop_take_map_toNat_eq_range (har'_len.symm ▸ Nat.le_trans
      (Nat.add_le_add_left hsz_cref.2 _) (Nat.le_trans (Nat.le_trans hcref_wf.2.2.1
        hcref_wf.2.2.2.1) hale))
  have hc_ng_z : arenaClauseGarb vs'.arena cref = false →
      (vs'.arena[cref]?.getD 0#32 &&& 0x00080000#32) = 0#32 := fun hng => by
    unfold arenaClauseGarb arenaHdr at hng; simpa only [bne_eq_false_iff_eq] using hng
  have ha1 : ArenaClausesInv F_cur h_out.cur_vars.toNat h_out.arena_len.toNat vs'.arena := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; rw [hnxt r hr]
      by_cases hrc : r = cref
      · subst r; exact ⟨hcref_wf.1, hsz_cref.1,
          Nat.le_trans (Nat.add_le_add_left hsz_cref.2 _) hcref_wf.2.2.1,
          hcref_wf.2.2.2.1, hcref_wf.2.2.2.2⟩
      · rw [(hother r hr hrc).1]; exact ha.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; exact hshrk_cref hsh
      · have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hrc
        have hr3 := Nat.le_trans (Nat.le_add_right _ _) hrwf.2.2.1
        have hsh0 : (arenaHdr vs_out.arena r &&& 0x00800000#32) ≠ 0#32 := by
          unfold arenaHdr at hsh ⊢; rwa [hbe r (Nat.le_refl r) (ra_lt_of_add3_le hr3)] at hsh
        obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
        obtain ⟨t0, ht0_lo, ht0_hi, ht0_nxt, ht0_sent⟩ :=
          arenaNextOff_hits_sentinel hrwf.1 hsh0 ht1 ht2 hsent
        rw [(hother r hr hrc).1]
        exact ⟨t0, ht0_lo, Nat.lt_of_le_of_lt ht0_hi ht2, by
          rw [hbe t0 (Nat.le_trans (Nat.le_trans (Nat.le_add_right r 3) (Nat.le_add_right _ _))
            ht0_lo) (ht0_nxt ▸ Nat.lt_succ_self t0)]; exact ht0_sent⟩
    · intro r hr hng1; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; intro l hl; rw [hclits, List.mem_map] at hl; rcases hl with ⟨j, hj, rfl⟩
        exact (hlive_cref (hc_ng_z hng1)).1 j (List.mem_range.mp hj)
      · rw [(hother r hr hrc).2.1] at hng1; rw [(hother r hr hrc).2.2]; exact ha.lits_lt r hr hng1
    · intro r hr hng1; rw [hrefs] at hr
      by_cases hrc : r = cref
      · subst r; rw [hclits]; exact (hlive_cref (hc_ng_z hng1)).2.2
      · rw [(hother r hr hrc).2.1] at hng1; rw [(hother r hr hrc).2.2]; exact ha.entails r hr hng1
  have hnd1 : ArenaVarsNodup h_out.arena_len.toNat vs'.arena := fun r hr hng1 => by
    rw [hrefs] at hr
    by_cases hrc : r = cref
    · subst r; rw [hclits, List.map_map]
      exact nodup_range_map_of_pairwise (hlive_cref (hc_ng_z hng1)).2.1
    · obtain ⟨_, hgb, hlt⟩ := hother r hr hrc
      rw [hgb] at hng1; rw [hlt]; exact hinv.core.arena_nodup r hr hng1
  have hinc' : h'.inconsistent = h_out.inconsistent := ra_proj FullHdr.inconsistent heq rfl
  have hal' : h'.arena_len = h_out.arena_len := ra_proj FullHdr.arena_len heq rfl
  have hwl' : h'.wlen = h_out.wlen := ra_proj FullHdr.wlen heq rfl
  have hdm' : h'.dense_mode = h_out.dense_mode := ra_proj FullHdr.dense_mode heq rfl
  have hcl' : h'.cur_level = h_out.cur_level := ra_proj FullHdr.cur_level heq rfl
  have hte' : h'.trail_end = h_out.trail_end := ra_proj FullHdr.trail_end heq rfl
  have hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hwat := hw.watches; unfold ModeWatchesInv at hwat ⊢
    have hwv : vs'.watch_vec = vs_out.watch_vec := hrest .watch_vec (by decide) (by decide)
    have hws : vs'.watch_stk = vs_out.watch_stk := hrest .watch_stk (by decide) (by decide)
    rw [hfr.cur_vars, hal', hwl', hdm', hwv, hws]
    simp only [hinv.core.dense_zero, ↓reduceIte] at hwat ⊢
    exact ⟨hwat.layout, fun l hl => watchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ h => h)
      (Nat.le_refl _) (fun r hr => hrefs.symm ▸ hr) (fun _ _ => rfl) (hwat.slices l hl)⟩
  have hsrch' : ∀ r ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat,
      ((vs'.arena[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false →
      2 ≤ (vs'.arena[r + 1]?.getD 0#32).toNat ∧
      (vs'.arena[r + 1]?.getD 0#32).toNat < (vs'.arena[r + 2]?.getD 0#32).toNat := by
    intro r hr hng1; rw [hal', hrefs] at hr
    by_cases hrc : r = cref
    · subst r; exact hsrch_cref hng1
    · have hrwf := ha.refs_wf r hr; have hbe := hblk_eq r hr hrc
      have hr3 := Nat.le_trans (Nat.le_add_right _ _) hrwf.2.2.1
      rw [hbe r (Nat.le_refl r) (ra_lt_of_add3_le hr3)] at hng1
      rw [hbe (r + 1) (Nat.le_add_right r 1) (ra_add1_lt_of_add3_le hr3),
        hbe (r + 2) (Nat.le_add_right r 2) (ra_add2_lt_of_add3_le hr3)]
      exact hw.srch_ok r hr hng1
  have hw' := ra_coreWitnessInv_l0_upd hw hinv.core.cur_level_zero hfr.cur_vars hinc' hcl' hte' hva
    (hrest .level (by decide) (by decide)) (hrest .reason (by decide) (by decide))
    (hrest .trail (by decide) (by decide)) (hrest .trail_pos (by decide) (by decide))
    (hrest .frame_trail (by decide) (by decide)) (hal'.symm ▸ hfr.cur_vars.symm ▸ ha1) hwat' hsrch'
  exact ⟨hfr, hb', hlen',
    ⟨⟨hw', hcl'.trans hinv.core.cur_level_zero, hal'.symm ▸ hnd1,
      hdm'.trans hinv.core.dense_zero⟩, fun x hx => hlm'_zero x (hmv' ▸ hx)⟩,
    hal'.symm ▸ hrefs, hal'⟩

public theorem ra_overwriteGarb_l0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out h' : FullHdr} {vs_out vs' : ArrVals} {cref : Nat}
    (hb : SubstHdrBounds h_out) (hlen : ArrLensOk h_out substClausesArrs vs_out)
    (hinv : SubstRewriteInvW F0 F_cur h_out vs_out) (heq : RaHdrEq h_out h')
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs' a = vs_out a)
    (hrp_eq : vs'.repr = vs_out.repr) (hva : vs'.values = vs_out.values)
    (hws1_len : vs'.work_stk1.length = 2 * h_out.max_vars.toNat)
    (htmk_len : vs'.tarjan_mark.length = 2 * h_out.max_vars.toNat)
    (hfl_len : vs'.flags.length = h_out.max_vars.toNat)
    (hsb_len : vs'.scratch_buf.length = h_out.scratch_cap.toNat)
    (href : cref ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (har'_len : vs'.arena.length = h_out.arena_cap.toNat)
    (hlm'_len : vs'.lit_mark.length = 2 * h_out.max_vars.toNat)
    (hlm'_zero : LitMarkZero h_out vs'.lit_mark)
    (hhdr' : vs'.arena[cref]? = some (arenaHdr vs_out.arena cref ||| 0x00080000#32))
    (hsz' : vs'.arena[cref + 2]? = vs_out.arena[cref + 2]?)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs_out.arena cref ≤ i →
      vs'.arena[i]? = vs_out.arena[i]?) :
    DenseHdrFrame h_out h' ∧ SubstHdrBounds h' ∧ ArrLensOk h' substClausesArrs vs' ∧
    SubstRewriteInvW F0 F_cur h' vs' ∧
    arenaClauseRefs vs'.arena h'.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat ∧
    h'.arena_len = h_out.arena_len := by
  have ha := hinv.core.witness.arena; have hwf := ha.refs_wf cref href
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := hlen .arena (by decide)
  have hget_c : vs_out.arena[cref]? = some (arenaHdr vs_out.arena cref) := by
    have hlt : cref < vs_out.arena.length :=
      harl_o.symm ▸ ra_lt_of_add3_le (Nat.le_trans hwf.1 hb.dense.arena_len_le)
    unfold arenaHdr; rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  refine ra_arenaBlockReplace_l0 hb hlen hinv heq hrest hrp_eq hva hws1_len htmk_len
    hfl_len hsb_len href har'_len
    hlm'_len hlm'_zero hout ?_ (by rw [hsz']; exact ⟨hwf.2.1, Nat.le_refl _⟩) ?_ ?_ ?_
  · have h1 : ¬ (cref + 3 > h_out.arena_len.toNat) := Nat.not_lt.mpr hwf.1
    have h2 : ¬ (cref + 3 + (vs_out.arena[cref + 2]?.getD 0#32).toNat > h_out.arena_len.toNat) :=
      Nat.not_lt.mpr (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1)
    unfold arenaNextOff
    simp only [h1, ↓reduceIte, hsz', h2, hhdr', Option.getD_some, ra_bit23_or_garb]
    rw [hget_c, Option.getD_some]
    by_cases hsh : (arenaHdr vs_out.arena cref &&& 0x00800000#32) ≠ 0#32
    · rw [ite_eq_left hsh, ite_eq_left hsh]
      exact arenaSkipShrk_congr fun i hi _ => hout i (Or.inr hi)
    · rw [ite_eq_right hsh, ite_eq_right hsh]
  · intro hsh; rw [hhdr', Option.getD_some, ra_bit23_or_garb] at hsh
    obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term cref href hsh
    refine ⟨t, by rw [hsz']; exact ht1, ht2, ?_⟩
    rw [hout t (Or.inr (by change cref + 3 + arenaClauseSize vs_out.arena cref ≤ t; exact ht1))]
    exact hsent
  · intro hng; rw [hhdr', Option.getD_some] at hng
    exact absurd (bne_eq_false_iff_eq.mp hng) (ra_bit19_or_garb_ne0 _)
  · intro hng; rw [hhdr', Option.getD_some] at hng; exact absurd hng (ra_bit19_or_garb_ne0 _)

public theorem ra_inPlaceShrink_l0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs' : ArrVals} {cref nsz : Nat}
    (hb : SubstHdrBounds h_out) (hlen : ArrLensOk h_out substClausesArrs vs_out)
    (hinv : SubstRewriteInvW F0 F_cur h_out vs_out)
    (hrest : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs' a = vs_out a)
    (hrp_eq : vs'.repr = vs_out.repr) (hva : vs'.values = vs_out.values)
    (hws1_len : vs'.work_stk1.length = 2 * h_out.max_vars.toNat)
    (htmk_len : vs'.tarjan_mark.length = 2 * h_out.max_vars.toNat)
    (hfl_len : vs'.flags.length = h_out.max_vars.toNat)
    (hsb_len : vs'.scratch_buf.length = h_out.scratch_cap.toNat)
    (hcref : cref ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena cref = false)
    (hnsz3 : 3 ≤ nsz) (hnsz_le : nsz ≤ arenaClauseSize vs_out.arena cref)
    (har'_len : vs'.arena.length = h_out.arena_cap.toNat)
    (hlm'_len : vs'.lit_mark.length = 2 * h_out.max_vars.toNat)
    (hlm'_zero : LitMarkZero h_out vs'.lit_mark)
    (hhdr' : vs'.arena[cref]? = some
      (if nsz < arenaClauseSize vs_out.arena cref ∧
          (arenaHdr vs_out.arena cref &&& 0x00800000#32) = 0#32 then
        arenaHdr vs_out.arena cref ||| 0x00800000#32 else arenaHdr vs_out.arena cref))
    (hsrch' : 2 ≤ (vs'.arena[cref + 1]?.getD 0#32).toNat ∧
      (vs'.arena[cref + 1]?.getD 0#32).toNat < nsz)
    (hsz' : vs'.arena[cref + 2]? = some (BitVec.ofNat 32 nsz))
    (hpad_old : ∀ j, nsz ≤ j → j < arenaClauseSize vs_out.arena cref - 1 →
      vs'.arena[cref + 3 + j]? = vs_out.arena[cref + 3 + j]?)
    (hlast_sent : nsz < arenaClauseSize vs_out.arena cref →
      (arenaHdr vs_out.arena cref &&& 0x00800000#32) = 0#32 →
      vs'.arena[cref + 3 + arenaClauseSize vs_out.arena cref - 1]? = some 0xFFFFFFFF#32)
    (hlast_keep : nsz < arenaClauseSize vs_out.arena cref →
      (arenaHdr vs_out.arena cref &&& 0x00800000#32) ≠ 0#32 →
      vs'.arena[cref + 3 + arenaClauseSize vs_out.arena cref - 1]? =
        vs_out.arena[cref + 3 + arenaClauseSize vs_out.arena cref - 1]?)
    (hout : ∀ i, i < cref ∨ cref + 3 + arenaClauseSize vs_out.arena cref ≤ i →
      vs'.arena[i]? = vs_out.arena[i]?)
    (hlits_lt' : ∀ j < nsz,
      (vs'.arena[cref + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (hpw' : ∀ i j, i < j → j < nsz →
      (vs'.arena[cref + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs'.arena[cref + 3 + j]?.getD 0#32).toNat / 2)
    (hent' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((List.range nsz).map fun j => (vs'.arena[cref + 3 + j]?.getD 0#32).toNat))) :
    ArrLensOk h_out substClausesArrs vs' ∧ SubstRewriteInvW F0 F_cur h_out vs' ∧
    arenaClauseRefs vs'.arena h_out.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat := by
  have ha := hinv.core.witness.arena; have hwf := ha.refs_wf cref hcref
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := hlen .arena (by decide)
  let old_sz := arenaClauseSize vs_out.arena cref
  have hold_le : cref + 3 + old_sz ≤ h_out.arena_len.toNat := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
  have h1old : 1 ≤ old_sz := Nat.le_trans (by decide : 1 ≤ 3) hwf.2.1
  have hsz_n : (vs'.arena[cref + 2]?.getD 0#32).toNat = nsz := by
    rw [hsz', Option.getD_some, Common.bv32_ofNat_toNat
      (Nat.lt_of_le_of_lt hnsz_le (vs_out.arena[cref + 2]?.getD 0#32).isLt)]
  have hold_ne : ∀ j, j < old_sz →
      vs_out.arena[cref + 3 + j]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun j hj => by
    have hbd : cref + 3 + old_sz ≤ vs_out.arena.length :=
      harl_o.symm ▸ Nat.le_trans hold_le hb.dense.arena_len_le
    have hlt_j : cref + 3 + j < vs_out.arena.length := ra_lit_lt_of_blk hj hbd
    rw [List.getElem?_eq_getElem hlt_j, Option.getD_some]
    have hlt_v := ha.lits_lt cref hcref hng _ ((arenaClauseLits_mem_iff hbd).mpr
      ⟨j, hj, by rw [List.getElem?_eq_getElem hlt_j, Option.getD_some]⟩)
    intro heq; rw [heq] at hlt_v
    exact absurd (Nat.lt_trans hlt_v (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left 2 hb.dense.cur_vars_le)
      (Lib.denseHdrBounds_two_max_vars_lt_2p30 hb.dense))) (by decide)
  have hpad_ne : ∀ i, cref + 3 + nsz ≤ i → i < cref + 3 + old_sz - 1 →
      vs'.arena[i]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun i hi1 hi2 => by
    have hc3_le : cref + 3 ≤ i := Nat.le_trans (Nat.le_add_right _ _) hi1
    have hj_lt : i - (cref + 3) < old_sz - 1 :=
      ra_sub_lt_of_lt_add hc3_le (Nat.add_sub_assoc h1old (cref + 3) ▸ hi2)
    rw [(Nat.add_sub_cancel' hc3_le).symm,
      hpad_old (i - (cref + 3)) (ra_le_sub_of_add_le hi1) hj_lt]
    exact hold_ne (i - (cref + 3)) (Nat.lt_of_lt_of_le hj_lt (Nat.sub_le old_sz 1))
  have ⟨_, _, hlen', hinv', hrefs', _⟩ :=
    ra_arenaBlockReplace_l0 hb hlen hinv (raHdrEq_refl h_out) hrest hrp_eq hva hws1_len htmk_len
      hfl_len hsb_len hcref har'_len hlm'_len hlm'_zero hout ?_
      (by rw [hsz_n]; exact ⟨hnsz3, hnsz_le⟩) ?_ (fun _ => ⟨hsrch'.1, hsz_n.symm ▸ hsrch'.2⟩) ?_
  · exact ⟨hlen', hinv', hrefs'⟩
  · have h1 : ¬ (cref + 3 > h_out.arena_len.toNat) := Nat.not_lt.mpr hwf.1
    have h2 : ¬ (cref + 3 + old_sz > h_out.arena_len.toNat) := Nat.not_lt.mpr hold_le
    have h2' : ¬ (cref + 3 + nsz > h_out.arena_len.toNat) :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.add_le_add_left hnsz_le _) hold_le)
    have hold_sz_eq : (vs_out.arena[cref + 2]?.getD 0#32).toNat = old_sz := rfl
    change vs'.arena[cref]? = some
      (if nsz < old_sz ∧ (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32 then
        vs_out.arena[cref]?.getD 0#32 ||| 0x00800000#32
      else vs_out.arena[cref]?.getD 0#32) at hhdr'
    by_cases hcond : nsz < old_sz ∧ (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32
    · simp only [hcond, and_self, ↓reduceIte] at hhdr'
      have hsh1 : ((vs_out.arena[cref]?.getD 0#32 ||| 0x00800000#32) &&& 0x00800000#32) ≠ 0#32 :=
        ra_bit23_or_shrk _
      unfold arenaNextOff
      simp only [h1, h2, h2', hsz_n, hold_sz_eq, hhdr', Option.getD_some, hcond.2,
        eq_true hsh1, ne_eq, not_true_eq_false, ↓reduceIte]
      have hle_last : cref + 3 + nsz ≤ cref + 3 + old_sz - 1 :=
        Nat.add_sub_assoc h1old (cref + 3) ▸ Nat.add_le_add_left (Nat.le_sub_one_of_lt hcond.1) _
      have hlt_last := ra_sub1_lt_of_blk h1old hold_le
      rw [arenaSkipShrk_of_first_sentinel hle_last hlt_last (hlast_sent hcond.1 hcond.2) hpad_ne
        (ra_sub_add1_le_sub hle_last hlt_last),
        Nat.sub_add_cancel (Nat.le_trans h1old (Nat.le_add_left old_sz (cref + 3)))]
    · simp only [hcond, ↓reduceIte] at hhdr'
      by_cases hsh0 : (vs_out.arena[cref]?.getD 0#32 &&& 0x00800000#32) = 0#32
      · have hnsz_eq : nsz = old_sz :=
          Nat.le_antisymm hnsz_le (Nat.not_lt.mp fun hlt => hcond ⟨hlt, hsh0⟩)
        unfold arenaNextOff
        simp only [h1, h2, hsz_n, hold_sz_eq, hhdr', Option.getD_some, hsh0, ↓reduceIte, hnsz_eq]
        rfl
      · obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term cref hcref hsh0
        obtain ⟨t0, ht0_lo, ht0_hi, ht0_nxt, ht0_sent, ht0_first⟩ :=
          arenaSkipShrk_first_sentinel ht1 ht2 hsent (ra_sub_add1_le_sub ht1 ht2)
        unfold arenaNextOff
        simp only [h1, h2, h2', hsz_n, hold_sz_eq, hhdr', Option.getD_some, hsh0, ne_eq,
          not_false_eq_true, ↓reduceIte]
        rw [ht0_nxt]
        have hnsz_t0 := Nat.le_trans (Nat.add_le_add_left hnsz_le _) ht0_lo
        have ht0_lt := Nat.lt_of_le_of_lt ht0_hi ht2
        refine arenaSkipShrk_of_first_sentinel hnsz_t0 ht0_lt
          (by rw [hout t0 (Or.inr ht0_lo)]; exact ht0_sent) (fun i hi1 hi2 => ?_)
          (ra_sub_add1_le_sub hnsz_t0 ht0_lt)
        by_cases hmid : i < cref + 3 + old_sz
        · by_cases hlast : i = cref + 3 + old_sz - 1
          · subst i; by_cases hlt_n : nsz < old_sz
            · rw [hlast_keep hlt_n hsh0, Nat.add_sub_assoc h1old]
              exact hold_ne (old_sz - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hwf.2.1)
                Nat.zero_lt_one)
            · exact absurd (Nat.le_trans (Nat.add_le_add_left (Nat.not_lt.mp hlt_n) _) hi1)
                (Nat.not_le.mpr (Nat.sub_lt
                  (Nat.lt_of_lt_of_le h1old (Nat.le_add_left old_sz (cref + 3))) Nat.zero_lt_one))
          · exact hpad_ne i hi1 (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hmid) hlast)
        · have hge := Nat.not_lt.mp hmid
          rw [hout i (Or.inr hge)]; exact ht0_first i hge hi2
  · intro hsh; rw [hsz_n]; rw [hhdr', Option.getD_some] at hsh
    by_cases hcond : nsz < old_sz ∧ (arenaHdr vs_out.arena cref &&& 0x00800000#32) = 0#32
    · exact ⟨cref + 3 + old_sz - 1,
        Nat.add_sub_assoc h1old (cref + 3) ▸ Nat.add_le_add_left (Nat.le_sub_one_of_lt hcond.1) _,
        ra_sub1_lt_of_blk h1old hold_le, hlast_sent hcond.1 hcond.2⟩
    · rw [ite_eq_right hcond] at hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term cref hcref hsh
      exact ⟨t, Nat.le_trans (Nat.add_le_add_left hnsz_le _) ht1, ht2,
        by rw [hout t (Or.inr ht1)]; exact hsent⟩
  · intro _; rw [hsz_n]; exact ⟨hlits_lt', hpw', hent'⟩

/-! ## 4. Pure Loop Invariant Structures & Transition Lemmas -/

/-- Outer clause-scan loop invariant (`p < h->arena_len`). -/
public structure RaOuterPure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h_out : FullHdr) (vs0 vs_out : ArrVals) (p un : Nat) : Prop where
  fr : DenseHdrFrame h0 h_out
  hb : SubstHdrBounds h_out
  len : ArrLensOk h_out substClausesArrs vs_out
  inv : SubstRewriteInvW F0 F_cur h_out vs_out
  wat : DenseWatchLargeOk (h_out.set_oom 1#64) vs_out
  nol : RaNoLargePres h0 h_out vs0 vs_out
  fuel_eq : h_out.fuel = h0.fuel
  alen_eq : h_out.arena_len = h0.arena_len
  fred_eq : h_out.first_reducible = h0.first_reducible
  repr_eq : vs_out.repr = vs0.repr
  refs_eq : arenaClauseRefs vs_out.arena h_out.arena_len.toNat =
    arenaClauseRefs vs0.arena h0.arena_len.toNat
  un_le : un ≤ 2 * h_out.max_vars.toNat
  ustk_ok : UnitsSoundInv F_cur h_out.cur_vars.toNat vs_out.work_stk1 un
  p_pos : p = h_out.arena_len.toNat ∨ p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat
  gu_eq : vs_out.glue_used[23]? = vs0.glue_used[23]?

/-- Shared core invariant for Loop 2 (dedup/value-filter/tautology pass over clause literals). -/
public structure RaLoop2Core (h_out : FullHdr) (vs_out vs2 : ArrVals)
    (p sz nsz : Nat) : Prop where
  len : ArrLensOk h_out substClausesArrs vs2
  repr_eq : vs2.repr = vs_out.repr
  vals_eq : vs2.values = vs_out.values
  ws1_eq : vs2.work_stk1 = vs_out.work_stk1
  rest_eq : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs2 a = vs_out a
  nsz_le : nsz ≤ sz
  pad : ∀ j, nsz ≤ j → j < sz → vs2.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?
  out : ∀ i, i < p + 3 ∨ p + 3 + sz ≤ i → vs2.arena[i]? = vs_out.arena[i]?
  lits_lt : ∀ j < sz, (vs2.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat
  pw : ∀ i j, i < j → j < nsz →
    (vs2.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
    (vs2.arena[p + 3 + j]?.getD 0#32).toNat / 2
  lm : ∀ x < 2 * h_out.max_vars.toNat, vs2.lit_mark[x]?.getD 0#8 ≠ 0#8 ↔
    ∃ m < nsz, (vs2.arena[p + 3 + m]?.getD 0#32).toNat = x

/-- Loop 2 running invariant at index `k`, output size `nsz`. -/
public structure RaLoop2Inv (F_cur : List (List Nat)) (h_out : FullHdr) (vs_out vs2 : ArrVals)
    (p sz k nsz : Nat) : Prop where
  core : RaLoop2Core h_out vs_out vs2 p sz nsz
  k_le : k ≤ sz
  nsz_k : nsz ≤ k
  cov : ∀ j < k,
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs_out.arena[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
    ∃ m < nsz, LitEquiv (cnfOfClauses F_cur)
      (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
      (vs2.arena[p + 3 + m]?.getD 0#32).toNat

/-- Loop 2 break/exit postcondition (`taut` flag + output size `nsz`). -/
public structure RaLoop2Brk (F_cur : List (List Nat)) (h_out : FullHdr) (vs_out vs2 : ArrVals)
    (p sz : Nat) (taut : Bool) (nsz : Nat) : Prop where
  core : RaLoop2Core h_out vs_out vs2 p sz nsz
  cov : taut = false → ∀ j < sz,
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [(vs_out.arena[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
    ∃ m < nsz, LitEquiv (cnfOfClauses F_cur)
      (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
      (vs2.arena[p + 3 + m]?.getD 0#32).toNat

/-- Loop 3 (`lit_mark` clear pass over `[0, nsz)`) invariant. -/
public structure RaClear3Pure (h_out : FullHdr) (vs_out vs2 vs3 : ArrVals)
    (p nsz k3 : Nat) : Prop where
  len : ArrLensOk h_out substClausesArrs vs3
  repr_eq : vs3.repr = vs_out.repr
  vals_eq : vs3.values = vs_out.values
  ws1_eq : vs3.work_stk1 = vs_out.work_stk1
  ar_eq : vs3.arena = vs2.arena
  rest_eq : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs3 a = vs_out a
  k3_le : k3 ≤ nsz
  lm : ∀ x < 2 * h_out.max_vars.toNat, vs3.lit_mark[x]?.getD 0#8 ≠ 0#8 →
    ∃ i, k3 ≤ i ∧ i < nsz ∧ (vs3.arena[p + 3 + i]?.getD 0#32).toNat = x

public theorem ra_outer_set_scratch {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {p un : Nat} {sb' : List (BitVec 32)}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hsb' : sb'.length = vs_out.scratch_buf.length) :
    RaOuterPure F0 F_cur h0 h_out vs0 { vs_out with scratch_buf := sb' } p un :=
  ⟨ho.fr, ho.hb,
   Lib.arrLensOk_set ho.len .scratch_buf sb' (hsb'.trans (ho.len .scratch_buf (by decide))),
   ⟨⟨{ ho.inv.core.witness with }, ho.inv.core.cur_level_zero, ho.inv.core.arena_nodup,
     ho.inv.core.dense_zero⟩, ho.inv.lit_mark_zero⟩,
   denseWatchLargeOk_set_oom_congr ho.wat rfl rfl rfl rfl rfl,
   ho.nol, ho.fuel_eq, ho.alen_eq, ho.fred_eq, ho.repr_eq, ho.refs_eq, ho.un_le, ho.ustk_ok,
   ho.p_pos, ho.gu_eq⟩

public theorem ra_clear3_set_flags {h_out : FullHdr} {vs_out vs2 vs3 : ArrVals}
    {p nsz k3 : Nat} {fl' : List (BitVec 32)}
    (hc : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (hfl' : fl'.length = vs3.flags.length) :
    RaClear3Pure h_out vs_out vs2 { vs3 with flags := fl' } p nsz k3 :=
  ⟨Lib.arrLensOk_set hc.len .flags fl' (hfl'.trans (hc.len .flags (by decide))),
   hc.repr_eq, hc.vals_eq, hc.ws1_eq, hc.ar_eq,
   ra_rest_set (b := .flags) (by decide) fl' hc.rest_eq,
   hc.k3_le, hc.lm⟩

/-- Per-clause completion postcondition (feeds outer loop step `p := np, un := un'`). -/
public structure RaDonePure (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 h_out h4 : FullHdr) (vs0 vs_out vs4 : ArrVals) (un' : Nat) : Prop where
  fr : DenseHdrFrame h0 h4
  hb : SubstHdrBounds h4
  len : ArrLensOk h4 substClausesArrs vs4
  inv : SubstRewriteInvW F0 F_cur h4 vs4
  wat : DenseWatchLargeOk (h4.set_oom 1#64) vs4
  nol : RaNoLargePres h0 h4 vs0 vs4
  fuel_eq : h4.fuel = h0.fuel
  alen_eq : h4.arena_len = h0.arena_len
  fred_eq : h4.first_reducible = h0.first_reducible
  repr_eq : vs4.repr = vs0.repr
  refs_eq : arenaClauseRefs vs4.arena h4.arena_len.toNat =
    arenaClauseRefs vs_out.arena h_out.arena_len.toNat
  un_le : un' ≤ 2 * h4.max_vars.toNat
  ustk_ok : UnitsSoundInv F_cur h4.cur_vars.toNat vs4.work_stk1 un'
  gu_eq : vs4.glue_used[23]? = vs_out.glue_used[23]?

private theorem ra_done_of_replace {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs4 : ArrVals} {p un : Nat}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (heq4 : RaHdrEq h_out h4)
    (hfr_o4 : DenseHdrFrame h_out h4) (hb4 : SubstHdrBounds h4)
    (hlen4 : ArrLensOk h4 substClausesArrs vs4) (hinv4 : SubstRewriteInvW F0 F_cur h4 vs4)
    (hrefs4 : arenaClauseRefs vs4.arena h4.arena_len.toNat =
      arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hal4 : h4.arena_len = h_out.arena_len)
    (hrest4 : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs4 a = vs_out a)
    (hrp4 : vs4.repr = vs_out.repr) (hws4 : vs4.work_stk1 = vs_out.work_stk1) :
    RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un := by
  have hwv4 : vs4.watch_vec = vs_out.watch_vec := hrest4 .watch_vec (by decide) (by decide)
  have hws_eq : vs4.watch_stk = vs_out.watch_stk := hrest4 .watch_stk (by decide) (by decide)
  have hwat4 : DenseWatchLargeOk (h4.set_oom 1#64) vs4 :=
    denseWatchLargeOk_set_oom_congr ho.wat (ra_proj FullHdr.dense_mode heq4 rfl)
      hfr_o4.cur_vars hrefs4 hwv4 hws_eq
  have hnol4 : RaNoLargePres h0 h4 vs0 vs4 :=
    raNoLargePres_trans ho.nol (raNoLargePres_congr_wv_ws (raNoLargePres_refl h_out vs_out)
      hfr_o4.cur_vars hwv4 hws_eq)
  have hus4 : UnitsSoundInv F_cur h4.cur_vars.toNat vs4.work_stk1 un := by
    rw [hws4, hfr_o4.cur_vars]; exact ho.ustk_ok
  have hmv : h4.max_vars = h_out.max_vars := congrArg FullHdrCfg.max_vars hfr_o4.cfg
  exact ⟨DenseHdrFrame.trans ho.fr hfr_o4, hb4, hlen4, hinv4, hwat4, hnol4,
    (ra_proj FullHdr.fuel heq4 rfl).trans ho.fuel_eq, hal4.trans ho.alen_eq,
    (ra_proj FullHdr.first_reducible heq4 rfl).trans ho.fred_eq,
    hrp4.trans ho.repr_eq, hrefs4, hmv.symm ▸ ho.un_le,
    hus4, congrArg (·[23]?) (hrest4 .glue_used (by decide) (by decide))⟩

public theorem ra_loop2_init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out : ArrVals} {p un sz : Nat}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p) :
    RaLoop2Inv F_cur h_out vs_out vs_out p sz 0 0 := by
  have harl : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have hale := ho.hb.dense.arena_len_le
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  refine ⟨⟨ho.len, rfl, rfl, rfl, fun _ _ _ => rfl, Nat.zero_le _, fun _ _ _ => rfl,
      fun _ _ => rfl, ?_, fun _ _ _ h => absurd h (Nat.not_lt_zero _), ?_⟩,
    Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · intro j hj
    have hbd : p + 3 + arenaClauseSize vs_out.arena p ≤ vs_out.arena.length :=
      harl.symm ▸ Nat.le_trans (Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) hale
    have hmem : (vs_out.arena[p + 3 + j]?.getD 0#32).toNat ∈ arenaClauseLits vs_out.arena p :=
      (arenaClauseLits_mem_iff hbd).mpr ⟨j, hsz_eq ▸ hj, rfl⟩
    exact ho.inv.core.witness.arena.lits_lt p hp_ref hng _ hmem
  · intro x hx; constructor
    · intro hnz; exact absurd (ho.inv.lit_mark_zero x hx) hnz
    · rintro ⟨_, hm, _⟩; exact absurd hm (Nat.not_lt_zero _)

public theorem ra_loop2_lit_prep {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat}
    (hb : SubstHdrBounds h_out)
    (hrepr : ReprEquiv F_cur h_out.cur_vars.toNat vs_out.repr)
    (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hk_lt : k < sz) (hp_blk : p + 3 + sz ≤ h_out.arena_cap.toNat) :
    let l2 := vs2.arena[p + 3 + k]?.getD 0#32
    let rl2 := vs2.repr[l2.toNat]?.getD 0#32
    p + 3 + k < vs2.arena.length ∧ l2.toNat < 2 * h_out.cur_vars.toNat ∧
    l2.toNat < vs2.repr.length ∧ rl2.toNat < 2 * h_out.cur_vars.toNat ∧
    LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat ∧
    (rl2 ^^^ 1#32).toNat < vs2.lit_mark.length ∧ rl2.toNat < vs2.lit_mark.length ∧
    rl2.toNat < vs2.values.length := by
  have hcv_le := hb.dense.cur_vars_le
  have harl2 : vs2.arena.length = h_out.arena_cap.toNat := hi.core.len .arena (by decide)
  have hrpl2 : vs2.repr.length = 2 * h_out.max_vars.toNat := hi.core.len .repr (by decide)
  have hlml2 : vs2.lit_mark.length = 2 * h_out.max_vars.toNat := hi.core.len .lit_mark (by decide)
  have hvall2 : vs2.values.length = 2 * h_out.max_vars.toNat := hi.core.len .values (by decide)
  let l2 := vs2.arena[p + 3 + k]?.getD 0#32
  have hl2_lt : l2.toNat < 2 * h_out.cur_vars.toNat := hi.core.lits_lt k hk_lt
  have hrl2_eq : vs2.repr[l2.toNat]?.getD 0#32 = vs_out.repr[l2.toNat]?.getD 0#32 := by
    rw [hi.core.repr_eq]
  have hrl2_lt : (vs2.repr[l2.toNat]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat := by
    rw [hrl2_eq]; exact reprEquiv_lt hrepr hl2_lt
  have hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat (vs2.repr[l2.toNat]?.getD 0#32).toNat := by
    rw [hrl2_eq]; exact reprEquiv_litEquiv hrepr hl2_lt
  have hnx := ra_litNeg_lt_two_mul hrl2_lt
  exact ⟨harl2.symm ▸ ra_lit_lt_of_blk hk_lt hp_blk, hl2_lt,
    hrpl2.symm ▸ ra_lt_2mv hl2_lt hcv_le, hrl2_lt, hrl2_eqv,
    by rw [ra_bv32_xor1_toNat, hlml2]; exact ra_lt_2mv hnx hcv_le,
    hlml2.symm ▸ ra_lt_2mv hrl2_lt hcv_le, hvall2.symm ▸ ra_lt_2mv hrl2_lt hcv_le⟩

public theorem ra_push_step {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat} {l2 rl2 : BitVec 32}
    (hb : SubstHdrBounds h_out) (hk_lt : k < sz)
    (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hp_blk : p + 3 + sz ≤ h_out.arena_cap.toNat)
    (hl2_orig : vs2.arena[p + 3 + k]? = some l2)
    (hrl2_lt : rl2.toNat < 2 * h_out.cur_vars.toNat)
    (hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat)
    (hlm_neg0 : vs2.lit_mark[rl2.toNat ^^^ 1]?.getD 0#8 = 0#8)
    (hlm_pos0 : vs2.lit_mark[rl2.toNat]?.getD 0#8 = 0#8) :
    RaLoop2Inv F_cur h_out vs_out
      { vs2 with
        lit_mark := vs2.lit_mark.set rl2.toNat 1#8
        arena := vs2.arena.set (p + 3 + nsz) rl2 } p sz (k + 1) (nsz + 1) := by
  have hcv_le := hb.dense.cur_vars_le
  have harl2 : vs2.arena.length = h_out.arena_cap.toNat := hi.core.len .arena (by decide)
  have hlml2 : vs2.lit_mark.length = 2 * h_out.max_vars.toNat := hi.core.len .lit_mark (by decide)
  have hnsz_k := hi.nsz_k
  have hnsz_lt_sz : nsz < sz := Nat.lt_of_le_of_lt hnsz_k hk_lt
  have hpos_ar : p + 3 + nsz < vs2.arena.length :=
    harl2.symm ▸ ra_lit_lt_of_blk hnsz_lt_sz hp_blk
  have hrl2_mv : rl2.toNat < 2 * h_out.max_vars.toNat := ra_lt_2mv hrl2_lt hcv_le
  have hrl2_lm : rl2.toNat < vs2.lit_mark.length := hlml2.symm ▸ hrl2_mv
  let lm2' := vs2.lit_mark.set rl2.toNat 1#8
  let ar2' := vs2.arena.set (p + 3 + nsz) rl2
  let vs2' : ArrVals := (vs2.set .lit_mark lm2').set .arena ar2'
  have hlen2' : ArrLensOk h_out substClausesArrs vs2' :=
    Lib.arrLensOk_set
      (Lib.arrLensOk_set hi.core.len .lit_mark lm2' (List.length_set.trans hlml2))
      .arena ar2' (List.length_set.trans harl2)
  refine ⟨⟨hlen2', hi.core.repr_eq, hi.core.vals_eq, hi.core.ws1_eq,
      ra_rest_set (b := .arena) (by decide) ar2'
        (ra_rest_set (b := .lit_mark) (by decide) lm2' hi.core.rest_eq),
      Nat.succ_le_of_lt hnsz_lt_sz, ?_, ?_, ?_, ?_, ?_⟩,
    Nat.succ_le_of_lt hk_lt, Nat.succ_le_succ hnsz_k, ?_⟩
  · intro j hj1 hj2; change ar2'[p + 3 + j]? = _; dsimp only [ar2']
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_of_succ_le hj1) (p + 3)))]
    exact hi.core.pad j (Nat.le_of_succ_le hj1) hj2
  · intro i hi'; change ar2'[i]? = _; dsimp only [ar2']
    have hne : p + 3 + nsz ≠ i := hi'.elim
      (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
      (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hnsz_lt_sz (p + 3)) h2))
    rw [List.getElem?_set_ne hne]; exact hi.core.out i hi'
  · intro j hj; change (ar2'[p + 3 + j]?.getD 0#32).toNat < _; dsimp only [ar2']
    by_cases hjn : j = nsz
    · subst hjn; rw [List.getElem?_set_self hpos_ar, Option.getD_some]; exact hrl2_lt
    · rw [List.getElem?_set_ne (fun h => hjn (Nat.add_left_cancel h).symm)]
      exact hi.core.lits_lt j hj
  · intro i j hij hj
    change (ar2'[p + 3 + i]?.getD 0#32).toNat / 2 ≠ (ar2'[p + 3 + j]?.getD 0#32).toNat / 2
    dsimp only [ar2']
    by_cases hj_last : j = nsz
    · subst hj_last
      rw [List.getElem?_set_self hpos_ar,
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hij (p + 3))), Option.getD_some]
      intro hdv; rcases (ra_litVar_eq_iff _ rl2.toNat).mp hdv with heq | heq
      · exact (hi.core.lm rl2.toNat hrl2_mv).mpr ⟨i, hij, heq⟩ hlm_pos0
      · exact (hi.core.lm (rl2.toNat ^^^ 1) (ra_lt_2mv (ra_litNeg_lt_two_mul hrl2_lt) hcv_le)).mpr
          ⟨i, hij, heq⟩ hlm_neg0
    · have hj_lt : j < nsz := ra_lt_succ_of_ne hj hj_last
      rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left (Nat.lt_trans hij hj_lt) _)),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj_lt _))]
      exact hi.core.pw i j hij hj_lt
  · intro x hx
    change lm2'[x]?.getD 0#8 ≠ 0#8 ↔ ∃ m < nsz + 1, (ar2'[p + 3 + m]?.getD 0#32).toNat = x
    dsimp only [lm2', ar2']; constructor
    · intro hnz
      by_cases hxr : x = rl2.toNat
      · subst hxr; refine ⟨nsz, Nat.lt_succ_self nsz, ?_⟩
        rw [List.getElem?_set_self hpos_ar, Option.getD_some]
      · rw [List.getElem?_set_ne (Ne.symm hxr)] at hnz
        obtain ⟨m', hm', hm'_eq⟩ := (hi.core.lm x hx).mp hnz
        refine ⟨m', Nat.lt_succ_of_lt hm', ?_⟩
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hm' (p + 3)))]; exact hm'_eq
    · rintro ⟨m', hm', hm'_eq⟩
      by_cases hmn : m' = nsz
      · subst hmn; rw [List.getElem?_set_self hpos_ar, Option.getD_some] at hm'_eq
        subst hm'_eq; rw [List.getElem?_set_self hrl2_lm, Option.getD_some]; decide
      · have hm'_lt : m' < nsz := ra_lt_succ_of_ne hm' hmn
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hm'_lt (p + 3)))] at hm'_eq
        have hnz := (hi.core.lm x hx).mpr ⟨m', hm'_lt, hm'_eq⟩
        by_cases hxr : x = rl2.toNat
        · subst hxr; rw [List.getElem?_set_self hrl2_lm, Option.getD_some]; decide
        · rw [List.getElem?_set_ne (Ne.symm hxr)]; exact hnz
  · intro j hj
    change _ ∨ ∃ m < nsz + 1, LitEquiv _ _ (ar2'[p + 3 + m]?.getD 0#32).toNat; dsimp only [ar2']
    by_cases hjk : j = k
    · subst hjk; refine Or.inr ⟨nsz, Nat.lt_succ_self nsz, ?_⟩
      rw [List.getElem?_set_self hpos_ar, Option.getD_some, ← hi.core.pad j hnsz_k hk_lt,
        hl2_orig, Option.getD_some]; exact hrl2_eqv
    · rcases hi.cov j (ra_lt_succ_of_ne hj hjk) with hf | ⟨m', hm', heqv⟩
      · exact Or.inl hf
      · refine Or.inr ⟨m', Nat.lt_succ_of_lt hm', ?_⟩
        rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hm' (p + 3)))]; exact heqv

private theorem ra_loop2_skip_step {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat} {l2 : BitVec 32}
    (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz) (hk_lt : k < sz)
    (hl2_orig : vs2.arena[p + 3 + k]? = some l2)
    (hcov_k : (cnfOfClauses F_cur).EntailsClause (cnfClause [l2.toNat ^^^ 1]) ∨
      ∃ m < nsz, LitEquiv (cnfOfClauses F_cur) l2.toNat (vs2.arena[p + 3 + m]?.getD 0#32).toNat) :
    RaLoop2Inv F_cur h_out vs_out vs2 p sz (k + 1) nsz :=
  ⟨hi.core, Nat.succ_le_of_lt hk_lt, Nat.le_succ_of_le hi.nsz_k, fun j hj => by
    by_cases hjk : j = k
    · subst hjk; rwa [← hi.core.pad j hi.nsz_k hk_lt, hl2_orig, Option.getD_some]
    · exact hi.cov j (ra_lt_succ_of_ne hj hjk)⟩

public theorem ra_loop2_dup_step {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat} {l2 rl2 : BitVec 32}
    (hb : SubstHdrBounds h_out) (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hk_lt : k < sz) (hrl2_lt : rl2.toNat < 2 * h_out.cur_vars.toNat)
    (hl2_orig : vs2.arena[p + 3 + k]? = some l2)
    (hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat)
    (hlm_nz : vs2.lit_mark[rl2.toNat]?.getD 0#8 ≠ 0#8) :
    RaLoop2Inv F_cur h_out vs_out vs2 p sz (k + 1) nsz := by
  obtain ⟨m_dup, hm_dup_lt, hm_dup_eq⟩ :=
    (hi.core.lm rl2.toNat (ra_lt_2mv hrl2_lt hb.dense.cur_vars_le)).mp hlm_nz
  exact ra_loop2_skip_step hi hk_lt hl2_orig (Or.inr ⟨m_dup, hm_dup_lt, hm_dup_eq.symm ▸ hrl2_eqv⟩)

public theorem ra_loop2_false_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h_out : FullHdr} {vs_out vs2 : ArrVals} {p sz k nsz : Nat} {l2 rl2 : BitVec 32}
    (hw_out : CoreWitnessInv F0 F_cur h_out vs_out) (hl0 : h_out.cur_level = 0#64)
    (hi : RaLoop2Inv F_cur h_out vs_out vs2 p sz k nsz)
    (hk_lt : k < sz) (hrl2_lt : rl2.toNat < 2 * h_out.cur_vars.toNat)
    (hl2_orig : vs2.arena[p + 3 + k]? = some l2)
    (hrl2_eqv : LitEquiv (cnfOfClauses F_cur) l2.toNat rl2.toNat)
    (hnsgt : ¬ BitVec.slt 0#32 (BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8)))
    (hne0 : BitVec.signExtend 32 (vs2.values[rl2.toNat]?.getD 0#8) ≠ 0#32) :
    RaLoop2Inv F_cur h_out vs_out vs2 p sz (k + 1) nsz :=
  ra_loop2_skip_step hi hk_lt hl2_orig <| Or.inl <|
    entails_clause_subst
      (fun _ hm => ⟨_, List.mem_singleton.mpr rfl, (List.mem_singleton.mp hm) ▸ hrl2_eqv.symm.neg⟩)
      (ra_values_false_entails hw_out hl0 hrl2_lt
        (hi.core.vals_eq ▸ hnsgt) (hi.core.vals_eq ▸ hne0))

public theorem ra_clear3_init {F_cur : List (List Nat)} {h_out : FullHdr}
    {vs_out vs2 : ArrVals} {p sz nsz : Nat} {taut : Bool}
    (hb : RaLoop2Brk F_cur h_out vs_out vs2 p sz taut nsz) :
    RaClear3Pure h_out vs_out vs2 vs2 p nsz 0 :=
  ⟨hb.core.len, hb.core.repr_eq, hb.core.vals_eq, hb.core.ws1_eq, rfl, hb.core.rest_eq,
    Nat.zero_le _, fun x hx hnz => by
      obtain ⟨m', hm1', hm2'⟩ := (hb.core.lm x hx).mp hnz
      exact ⟨m', Nat.zero_le _, hm1', hm2'⟩⟩

public theorem ra_clear3_step {F_cur : List (List Nat)} {h_out : FullHdr}
    {vs_out vs2 vs3 : ArrVals} {p sz nsz k3 : Nat} {taut : Bool}
    (hb_out : SubstHdrBounds h_out)
    (hb : RaLoop2Brk F_cur h_out vs_out vs2 p sz taut nsz)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (hk3_lt : k3 < nsz) (hp_blk : p + 3 + sz ≤ h_out.arena_cap.toNat) :
    let l := vs3.arena[p + 3 + k3]?.getD 0#32
    p + 3 + k3 < vs3.arena.length ∧ l.toNat < vs3.lit_mark.length ∧
    RaClear3Pure h_out vs_out vs2 { vs3 with lit_mark := vs3.lit_mark.set l.toNat 0#8 }
      p nsz (k3 + 1) := by
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hlml3 : vs3.lit_mark.length = 2 * h_out.max_vars.toNat := hc3.len .lit_mark (by decide)
  have hk3_sz : k3 < sz := Nat.lt_of_lt_of_le hk3_lt hb.core.nsz_le
  let l := vs3.arena[p + 3 + k3]?.getD 0#32
  have hl_lt_v : l.toNat < 2 * h_out.cur_vars.toNat := by
    dsimp only [l]; rw [hc3.ar_eq]; exact hb.core.lits_lt k3 hk3_sz
  have hl_lt_lm : l.toNat < vs3.lit_mark.length :=
    hlml3.symm ▸ ra_lt_2mv hl_lt_v hb_out.dense.cur_vars_le
  let lm3' := vs3.lit_mark.set l.toNat 0#8
  let vs3' : ArrVals := vs3.set .lit_mark lm3'
  have hlen3' : ArrLensOk h_out substClausesArrs vs3' :=
    Lib.arrLensOk_set hc3.len .lit_mark lm3' (List.length_set.trans hlml3)
  refine ⟨harl3.symm ▸ ra_lit_lt_of_blk hk3_sz hp_blk, hl_lt_lm, hlen3', hc3.repr_eq, hc3.vals_eq,
    hc3.ws1_eq, hc3.ar_eq, ra_rest_set (b := .lit_mark) (by decide) lm3' hc3.rest_eq,
    Nat.succ_le_of_lt hk3_lt, fun x hx hnz => ?_⟩
  change lm3'[x]?.getD 0#8 ≠ 0#8 at hnz; dsimp only [lm3'] at hnz
  by_cases hxeq : x = l.toNat
  · rw [hxeq, List.getElem?_set_self hl_lt_lm, Option.getD_some] at hnz
    exact absurd rfl hnz
  · rw [List.getElem?_set_ne (Ne.symm hxeq)] at hnz
    obtain ⟨i, hi1, hi2, hieq⟩ := hc3.lm x hx hnz
    have hine : i ≠ k3 := fun heq => hxeq (heq ▸ hieq).symm
    exact ⟨i, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi1 (Ne.symm hine)), hi2, hieq⟩

public theorem ra_clear3_done {F_cur : List (List Nat)} {h_out : FullHdr}
    {vs_out vs2 vs3 : ArrVals} {p sz nsz k3 : Nat} {taut : Bool}
    (hb : RaLoop2Brk F_cur h_out vs_out vs2 p sz taut nsz)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3) (hge : ¬ k3 < nsz) :
    LitMarkZero h_out vs3.lit_mark ∧
    (∀ j < sz, (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat) ∧
    (∀ i j, i < j → j < nsz →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2) ∧
    (∀ i, i < p + 3 ∨ p + 3 + sz ≤ i → vs3.arena[i]? = vs_out.arena[i]?) ∧
    (∀ j, nsz ≤ j → j < sz → vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?) ∧
    (taut = false →
      ∀ j < sz,
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [(vs_out.arena[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
        ∃ m < nsz, LitEquiv (cnfOfClauses F_cur)
          (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
          (vs3.arena[p + 3 + m]?.getD 0#32).toNat) := by
  have hk3_eq : k3 = nsz := Nat.le_antisymm hc3.k3_le (Nat.not_lt.mp hge)
  have har3 := hc3.ar_eq
  refine ⟨fun x hx => Classical.byContradiction fun hnz => by
      obtain ⟨i, hi1, hi2, _⟩ := hc3.lm x hx hnz
      exact absurd (Nat.lt_of_le_of_lt (hk3_eq ▸ hi1) hi2) (Nat.lt_irrefl _),
    fun j hj => har3 ▸ hb.core.lits_lt j hj,
    fun i j hij hj => har3 ▸ hb.core.pw i j hij hj,
    fun i hi => har3 ▸ hb.core.out i hi,
    fun j hj1 hj2 => har3 ▸ hb.core.pad j hj1 hj2,
    fun ht j hj => har3 ▸ hb.cov ht j hj⟩

public theorem ra_garb_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p sz nsz k3 un : Nat}
    {hdr : BitVec 32} {ag4 nr4 ni4 : BitVec 64}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (hhdr_eq : arenaHdr vs_out.arena p = hdr)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz ≤ i → vs3.arena[i]? = vs_out.arena[i]?) :
    let h4 := ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred ni4
    let vs4 : ArrVals := { vs3 with arena := vs3.arena.set p (hdr ||| 0x00080000#32) }
    p < vs3.arena.length ∧ RaHdrEq h_out h4 ∧
      RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un := by
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hlml3 : vs3.lit_mark.length = 2 * h_out.max_vars.toNat := hc3.len .lit_mark (by decide)
  have hp_lt3 : p < vs3.arena.length :=
    harl3.symm ▸ ra_lt_of_add3_le (Nat.le_trans hwf.1 ho.hb.dense.arena_len_le)
  let h4 := ((h_out.set_arena_garbage ag4).set_num_redundant nr4).set_num_irred ni4
  let ar4 := vs3.arena.set p (hdr ||| 0x00080000#32)
  let vs4 : ArrVals := vs3.set .arena ar4
  have heq4 : RaHdrEq h_out h4 :=
    raHdrEq_set_num_irred (raHdrEq_set_num_redundant (raHdrEq_set_ag (raHdrEq_refl h_out) ag4) nr4)
      ni4
  have hrest4 : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs4 a = vs_out a :=
    ra_rest_set (b := .arena) (by decide) ar4 hc3.rest_eq
  obtain ⟨hfr_o4, hb4, hlen4, hinv4, hrefs4, hal4⟩ :=
    ra_overwriteGarb_l0 ho.hb ho.len ho.inv heq4 hrest4 hc3.repr_eq hc3.vals_eq
      (hc3.len .work_stk1 (by decide)) (hc3.len .tarjan_mark (by decide))
      (hc3.len .flags (by decide)) (hc3.len .scratch_buf (by decide)) hp_ref
      (by show ar4.length = _; dsimp only [ar4]; rw [List.length_set, harl3]) hlml3 hlm3_zero
      (by show ar4[p]? = _; dsimp only [ar4]; rw [List.getElem?_set_self hp_lt3, hhdr_eq])
      (by show ar4[p + 2]? = _; dsimp only [ar4]
          rw [List.getElem?_set_ne (ra_ne_add_pos (by decide))]
          exact har3_out (p + 2) (Or.inl (ra_add2_lt_add3 p)))
      (fun i hi => by
        have hne : p ≠ i :=
          hi.elim Nat.ne_of_gt fun h2 => Nat.ne_of_lt (ra_lt_of_add3_le_blk (ra_lt_add3 p) h2)
        show ar4[i]? = _; dsimp only [ar4]; rw [List.getElem?_set_ne hne]
        exact har3_out i (hi.elim (fun h1 => Or.inl (Nat.lt_trans h1 (ra_lt_add3 p)))
          (fun h2 => Or.inr (hsz_eq.symm ▸ h2))))
  exact ⟨hp_lt3, heq4,
    ra_done_of_replace ho heq4 hfr_o4 hb4 hlen4 hinv4 hrefs4 hal4 hrest4 hc3.repr_eq hc3.ws1_eq⟩

public theorem ra_nsz0_tmk_step {F_cur : List (List Nat)}
    {h4 : FullHdr} {vs4 : ArrVals} {tmk : List (BitVec 32)} {un k : Nat}
    (hb4 : SubstHdrBounds h4) (hlen4 : ArrLensOk h4 substClausesArrs vs4)
    (hus4 : UnitsSoundInv F_cur h4.cur_vars.toNat vs4.work_stk1 un)
    (hun : un ≤ 2 * h4.max_vars.toNat) (hk_lt : k < un)
    (htmk_len : tmk.length = 2 * h4.max_vars.toNat) :
    k < vs4.work_stk1.length ∧
    (BitVec.setWidth 64 (vs4.work_stk1[k]?.getD 0#32 >>> 1#32)).toNat < tmk.length ∧
    (tmk.set (BitVec.setWidth 64 (vs4.work_stk1[k]?.getD 0#32 >>> 1#32)).toNat 0#32).length =
      2 * h4.max_vars.toNat := by
  have hws1l : vs4.work_stk1.length = 2 * h4.max_vars.toNat := hlen4 .work_stk1 (by decide)
  have hu_lt : (vs4.work_stk1[k]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat := (hus4 k hk_lt).1
  have hshr : (BitVec.setWidth 64 (vs4.work_stk1[k]?.getD 0#32 >>> 1#32)).toNat =
      (vs4.work_stk1[k]?.getD 0#32).toNat / 2 :=
    (Common.bv32_setWidth64_toNat _).trans (Common.bv32_lshr1_toNat _)
  exact ⟨hws1l.symm ▸ Nat.lt_of_lt_of_le hk_lt hun,
    (by rw [hshr, htmk_len]
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ 2) (ra_lt_2mv hu_lt hb4.dense.cur_vars_le)),
    by rw [List.length_set, htmk_len]⟩

public theorem ra_nsz0_fail_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs4 : ArrVals} {p un : Nat}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hd4 : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un)
    (tmk' : List (BitVec 32)) (htmk' : tmk'.length = 2 * h4.max_vars.toNat)
    (hcur : (cnfOfClauses F_cur).Unsat) :
    let h_inc := h4.set_inconsistent 1#64
    let vs_t : ArrVals := vs4.set .tarjan_mark tmk'
    DenseHdrFrame h4 h_inc ∧ DenseHdrFrame h0 h_inc ∧ SubstHdrBounds h_inc ∧
    ArrLensOk h_inc substClausesArrs vs_t ∧ SubstRewriteInvW F0 F_cur h_inc vs_t ∧
    DenseWatchLargeOk (h_inc.set_oom 1#64) vs_t ∧ RaNoLargePres h0 h_inc vs0 vs_t ∧
    h_inc.fuel = h0.fuel ∧ h_inc.arena_len = h0.arena_len ∧
    h_inc.first_reducible = h0.first_reducible ∧
    arenaClauseRefs vs_t.arena h_inc.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
  let h_inc := h4.set_inconsistent 1#64
  let vs_t : ArrVals := vs4.set .tarjan_mark tmk'
  have hfr4 : DenseHdrFrame h4 h_inc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hfr4, DenseHdrFrame.trans hd4.fr hfr4,
    substHdrBounds_of_denseFrame hfr4 { hd4.hb.dense with } hd4.hb,
    Lib.arrLensOk_set
      (Lib.arrLensOk_subset_congr_hdr (h := h4) (h' := h_inc) rfl (fun _ ha => ha) hd4.len)
      .tarjan_mark tmk' htmk',
    ⟨⟨coreWitnessInv_congr_vals (vs₁ := vs4) (vs₂ := vs_t) rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (coreWitnessInv_set_inconsistent hd4.inv.core.witness fun _ => hcur),
      hd4.inv.core.cur_level_zero, hd4.inv.core.arena_nodup, hd4.inv.core.dense_zero⟩,
      hd4.inv.lit_mark_zero⟩,
    denseWatchLargeOk_set_oom_congr hd4.wat rfl rfl rfl rfl rfl,
    raNoLargePres_trans hd4.nol (raNoLargePres_congr_wv_ws (raNoLargePres_refl h4 vs4) rfl rfl rfl),
    hd4.fuel_eq, hd4.alen_eq, hd4.fred_eq, hd4.refs_eq.trans ho.refs_eq⟩

public theorem ra_unit_entails {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs3 vs4 : ArrVals} {p sz un : Nat} {hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hd4 : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (harl3 : vs3.arena.length = h_out.arena_cap.toNat)
    (hvs4_ar : vs4.arena = vs3.arena.set p (hdr ||| 0x00080000#32))
    (har3_lt : ∀ j < sz, (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (hcov1 : ∀ j < sz,
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(vs_out.arena[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
      ∃ m < 1, LitEquiv (cnfOfClauses F_cur)
        (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
        (vs3.arena[p + 3 + m]?.getD 0#32).toNat) :
    p + 3 < vs4.arena.length ∧
    (vs4.arena[p + 3]?.getD 0#32).toNat < 2 * h4.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [(vs4.arena[p + 3]?.getD 0#32).toNat]) := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hsz0 : 0 < sz := Nat.lt_of_lt_of_le (by decide : 0 < 3) (hsz_eq ▸ hwf.2.1)
  have hblk_o : p + 3 + sz ≤ h_out.arena_cap.toNat :=
    Nat.le_trans (hsz_eq ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) ho.hb.dense.arena_len_le
  have hget : vs4.arena[p + 3]? = vs3.arena[p + 3]? := by
    rw [hvs4_ar, List.getElem?_set_ne (ra_ne_add_pos (by decide))]
  have hent1 := ra_cov_entails_slice (harl_o.symm ▸ hblk_o)
    (ho.inv.core.witness.arena.entails p hp_ref hng) hsz_eq hcov1
  rw [List.range_one, List.map_singleton, Nat.add_zero] at hent1
  exact ⟨by rw [hvs4_ar, List.length_set, harl3]; exact ra_add3_lt_of_blk hsz0 hblk_o,
    by rw [hget, hd4.fr.cur_vars.trans ho.fr.cur_vars.symm]; exact har3_lt 0 hsz0,
    by rw [hget]; exact hent1⟩

public theorem ra_push_unit_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 : FullHdr} {vs0 vs_out vs4 : ArrVals} {un : Nat}
    (hd4 : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un)
    (hun_lt : un < 2 * h4.max_vars.toNat) {ul : BitVec 32}
    (hul_lt : ul.toNat < 2 * h4.cur_vars.toNat)
    (hul_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause [ul.toNat]))
    (tmk' : List (BitVec 32)) (htmk' : tmk'.length = 2 * h4.max_vars.toNat) :
    RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out
      { vs4 with tarjan_mark := tmk', work_stk1 := vs4.work_stk1.set un ul } (un + 1) := by
  let ws1' := vs4.work_stk1.set un ul
  let vs4' : ArrVals := (vs4.set .tarjan_mark tmk').set .work_stk1 ws1'
  have hws1l : vs4.work_stk1.length = 2 * h4.max_vars.toNat := hd4.len .work_stk1 (by decide)
  exact ⟨hd4.fr, hd4.hb,
    Lib.arrLensOk_set (Lib.arrLensOk_set hd4.len .tarjan_mark tmk' htmk')
      .work_stk1 ws1' (List.length_set.trans hws1l),
    ⟨⟨coreWitnessInv_congr_vals (vs₁ := vs4) (vs₂ := vs4') rfl rfl rfl rfl rfl rfl rfl rfl rfl
        hd4.inv.core.witness,
      hd4.inv.core.cur_level_zero, hd4.inv.core.arena_nodup, hd4.inv.core.dense_zero⟩,
      hd4.inv.lit_mark_zero⟩,
    denseWatchLargeOk_set_oom_congr hd4.wat rfl rfl rfl rfl rfl,
    raNoLargePres_trans hd4.nol (raNoLargePres_congr_wv_ws (raNoLargePres_refl h4 vs4) rfl rfl rfl),
    hd4.fuel_eq, hd4.alen_eq, hd4.fred_eq, hd4.repr_eq, hd4.refs_eq, Nat.succ_le_of_lt hun_lt,
    fun i hi => by
      dsimp only [vs4', ws1']
      by_cases hiu : i = un
      · subst hiu; rw [List.getElem?_set_self (hws1l.symm ▸ hun_lt), Option.getD_some]
        exact ⟨hul_lt, hul_ent⟩
      · rw [List.getElem?_set_ne (Ne.symm hiu)]; exact hd4.ustk_ok i (ra_lt_succ_of_ne hi hiu),
    hd4.gu_eq⟩

public theorem ra_addbin_prep {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs3 vs4 vs5 : ArrVals} {p sz un : Nat} {hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (harl3 : vs3.arena.length = h_out.arena_cap.toNat)
    (har5_eq : vs5.arena = vs4.arena)
    (hvs4_ar : vs4.arena = vs3.arena.set p (hdr ||| 0x00080000#32))
    (hcov2 : ∀ j < sz,
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause [(vs_out.arena[p + 3 + j]?.getD 0#32).toNat ^^^ 1]) ∨
      ∃ m < 2, LitEquiv (cnfOfClauses F_cur)
        (vs_out.arena[p + 3 + j]?.getD 0#32).toNat
        (vs3.arena[p + 3 + m]?.getD 0#32).toNat) :
    p + 3 < vs5.arena.length ∧ p + 4 < vs5.arena.length ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause
      [(vs5.arena[p + 3]?.getD 0#32).toNat, (vs5.arena[p + 4]?.getD 0#32).toNat]) := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hsz3 : 3 ≤ sz := hsz_eq ▸ hwf.2.1
  have hblk_o : p + 3 + sz ≤ h_out.arena_cap.toNat :=
    Nat.le_trans (hsz_eq ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) ho.hb.dense.arena_len_le
  have hget3 : vs5.arena[p + 3]? = vs3.arena[p + 3]? := by
    rw [har5_eq, hvs4_ar, List.getElem?_set_ne (ra_ne_add_pos (by decide))]
  have hget4 : vs5.arena[p + 4]? = vs3.arena[p + 4]? := by
    rw [har5_eq, hvs4_ar, List.getElem?_set_ne (ra_ne_add_pos (by decide))]
  have hent2 := ra_cov_entails_slice (harl_o.symm ▸ hblk_o)
    (ho.inv.core.witness.arena.entails p hp_ref hng) hsz_eq hcov2
  rw [show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_singleton, Nat.add_zero,
    ← hget3, ← hget4] at hent2
  exact ⟨by rw [har5_eq, hvs4_ar, List.length_set, harl3]
            exact ra_add3_lt_of_blk (Nat.lt_of_lt_of_le (by decide) hsz3) hblk_o,
    by rw [har5_eq, hvs4_ar, List.length_set, harl3]
       exact ra_add4_lt_of_blk (Nat.lt_of_lt_of_le (by decide) hsz3) hblk_o, hent2⟩

private theorem ra_ar4_eq_lit {ar4 ar3 : List (BitVec 32)} {p nsz sz j : Nat}
    (h1sz : 1 ≤ sz) (hj : nsz < sz → j < sz - 1)
    (har4_eq : ∀ i, i ≠ p → i ≠ p + 1 → i ≠ p + 2 →
      (nsz < sz → i ≠ p + 3 + sz - 1) → ar4[i]? = ar3[i]?) :
    ar4[p + 3 + j]? = ar3[p + 3 + j]? :=
  har4_eq (p + 3 + j) (ra_add3_add_ne_0 p j) (ra_add3_add_ne_1 p j) (ra_add3_add_ne_2 p j)
    fun hlt => ra_add3_add_ne_last (hj hlt) h1sz

private theorem ra_ar4_eq_out {ar4 ar3 : List (BitVec 32)} {p nsz sz i : Nat}
    (h1sz : 1 ≤ sz) (hi : i < p ∨ p + 3 + sz ≤ i)
    (har4_eq : ∀ i, i ≠ p → i ≠ p + 1 → i ≠ p + 2 →
      (nsz < sz → i ≠ p + 3 + sz - 1) → ar4[i]? = ar3[i]?) :
    ar4[i]? = ar3[i]? :=
  har4_eq i
    (hi.elim Nat.ne_of_lt fun h => Nat.ne_of_gt (ra_lt_of_add3_le_blk (ra_lt_add3 p) h))
    (hi.elim (fun h => Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_succ_self p))) fun h =>
      Nat.ne_of_gt (ra_lt_of_add3_le_blk (ra_add1_lt_add3 p) h))
    (hi.elim (fun h => Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_add_of_pos_right (by decide)))) fun h =>
      Nat.ne_of_gt (ra_lt_of_add3_le_blk (ra_add2_lt_add3 p) h))
    fun _ => hi.elim
      (fun h => Nat.ne_of_lt (Nat.add_sub_assoc h1sz (p + 3) ▸
        Nat.lt_of_lt_of_le (Nat.lt_trans h (ra_lt_add3 p)) (Nat.le_add_right _ _)))
      (fun h => Nat.ne_of_gt (ra_sub1_lt_of_blk h1sz h))

public theorem ra_shrink_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p sz nsz k3 un : Nat}
    {ar4 : List (BitVec 32)}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz = arenaClauseSize vs_out.arena p)
    (hnsz3 : 3 ≤ nsz) (hnsz_le : nsz ≤ sz)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz k3)
    (har4_len : ar4.length = h_out.arena_cap.toNat)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (hhdr4 : ar4[p]? = some
      (if nsz < arenaClauseSize vs_out.arena p ∧
          (arenaHdr vs_out.arena p &&& 0x00800000#32) = 0#32 then
        arenaHdr vs_out.arena p ||| 0x00800000#32 else arenaHdr vs_out.arena p))
    (hsrch4 : 2 ≤ (ar4[p + 1]?.getD 0#32).toNat ∧ (ar4[p + 1]?.getD 0#32).toNat < nsz)
    (hsz4 : ar4[p + 2]? = some (BitVec.ofNat 32 nsz))
    (hlast_sent : nsz < arenaClauseSize vs_out.arena p →
      (arenaHdr vs_out.arena p &&& 0x00800000#32) = 0#32 →
      ar4[p + 3 + arenaClauseSize vs_out.arena p - 1]? = some 0xFFFFFFFF#32)
    (hlast_keep : nsz < arenaClauseSize vs_out.arena p →
      (arenaHdr vs_out.arena p &&& 0x00800000#32) ≠ 0#32 →
      ar4[p + 3 + arenaClauseSize vs_out.arena p - 1]? =
        vs_out.arena[p + 3 + arenaClauseSize vs_out.arena p - 1]?)
    (har4_eq : ∀ i, i ≠ p → i ≠ p + 1 → i ≠ p + 2 →
      (nsz < sz → i ≠ p + 3 + sz - 1) → ar4[i]? = vs3.arena[i]?)
    (har3_pad : ∀ j, nsz ≤ j → j < sz → vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p ∨ p + 3 + sz ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz, (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out { vs3 with arena := ar4 } un := by
  have hlml3 : vs3.lit_mark.length = 2 * h_out.max_vars.toNat := hc3.len .lit_mark (by decide)
  have h1sz : 1 ≤ sz := Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_trans hnsz3 hnsz_le)
  let vs4 : ArrVals := vs3.set .arena ar4
  have hrest4 : ∀ a ∈ substClausesArrs, a ∉ raScanArrs → vs4 a = vs_out a :=
    ra_rest_set (b := .arena) (by decide) ar4 hc3.rest_eq
  have hlit_nsz : ∀ j < nsz, ar4[p + 3 + j]? = vs3.arena[p + 3 + j]? := fun j hj =>
    ra_ar4_eq_lit h1sz (fun hlt => Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt hlt)) har4_eq
  have hmap_eq : ((List.range nsz).map fun j => (ar4[p + 3 + j]?.getD 0#32).toNat) =
      ((List.range nsz).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat) :=
    List.map_congr_left fun j hj => by rw [hlit_nsz j (List.mem_range.mp hj)]
  obtain ⟨hlen4, hinv4, hrefs4⟩ := ra_inPlaceShrink_l0 (vs' := vs4) ho.hb ho.len ho.inv hrest4
    hc3.repr_eq hc3.vals_eq (hc3.len .work_stk1 (by decide)) (hc3.len .tarjan_mark (by decide))
    (hc3.len .flags (by decide)) (hc3.len .scratch_buf (by decide))
    hp_ref hng hnsz3 (hsz_eq ▸ hnsz_le) har4_len hlml3 hlm3_zero hhdr4 hsrch4 hsz4
    (fun j hj1 hj2 => by
      rw [← hsz_eq] at hj2; show ar4[p + 3 + j]? = _
      rw [ra_ar4_eq_lit h1sz (fun _ => hj2) har4_eq]
      exact har3_pad j hj1 (Nat.lt_of_lt_of_le hj2 (Nat.sub_le sz 1)))
    hlast_sent hlast_keep
    (fun i hi => by
      rw [← hsz_eq] at hi; show ar4[i]? = _
      rw [ra_ar4_eq_out h1sz hi har4_eq]; exact har3_out i hi)
    (fun j hj => by
      show (ar4[p + 3 + j]?.getD 0#32).toNat < _
      rw [hlit_nsz j hj]; exact har3_lt j (Nat.lt_of_lt_of_le hj hnsz_le))
    (fun i j hij hj => by
      rw [show vs4.arena = ar4 from rfl, hlit_nsz i (Nat.lt_trans hij hj), hlit_nsz j hj]
      exact har3_pw i j hij hj)
    (by rw [show vs4.arena = ar4 from rfl, hmap_eq]; exact hent_n)
  exact ra_done_of_replace ho (raHdrEq_refl h_out) (DenseHdrFrame.refl h_out) ho.hb hlen4 hinv4
    hrefs4 rfl hrest4 hc3.repr_eq hc3.ws1_eq

private theorem ra_last_ne_0 {p sz : Nat} (h1sz : 1 ≤ sz) : p + 3 + sz - 1 ≠ p :=
  Nat.add_sub_assoc h1sz (p + 3) ▸ ra_add3_add_ne_0 p (sz - 1)
private theorem ra_last_ne_1 {p sz : Nat} (h1sz : 1 ≤ sz) : p + 3 + sz - 1 ≠ p + 1 :=
  Nat.add_sub_assoc h1sz (p + 3) ▸ ra_add3_add_ne_1 p (sz - 1)
private theorem ra_last_ne_2 {p sz : Nat} (h1sz : 1 ≤ sz) : p + 3 + sz - 1 ≠ p + 2 :=
  Nat.add_sub_assoc h1sz (p + 3) ▸ ra_add3_add_ne_2 p (sz - 1)

public theorem ra_shrink_lt_shrk0_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p k3 un : Nat} {sz32 nsz hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz32.toNat = arenaClauseSize vs_out.arena p)
    (hhdr_eq : arenaHdr vs_out.arena p = hdr)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz32.toNat)
    (hshrk_z : (hdr &&& 0x00800000#32) = 0#32)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz.toNat k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_pad : ∀ j, nsz.toNat ≤ j → j < sz32.toNat →
      vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz32.toNat ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz32.toNat,
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz.toNat →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz.toNat).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
    let ar4b := (ar4a.set p (hdr ||| 0x00800000#32)).set (p + 3 + sz32.toNat - 1) 0xFFFFFFFF#32
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out { vs3 with arena := ar4b } un := by
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have h1sz : 1 ≤ sz32.toNat := Nat.le_trans (by decide : 1 ≤ 3) (hsz_eq ▸ hwf.2.1)
  have hblk : p + 3 + sz32.toNat ≤ vs3.arena.length :=
    harl3.symm ▸ Nat.le_trans (hsz_eq ▸ Nat.le_trans hwf.2.2.1 hwf.2.2.2.1) ho.hb.dense.arena_len_le
  have hp3_le : p + 3 ≤ vs3.arena.length := Nat.le_trans (Nat.le_add_right _ _) hblk
  let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
  let ar4b := (ar4a.set p (hdr ||| 0x00800000#32)).set (p + 3 + sz32.toNat - 1) 0xFFFFFFFF#32
  have har4a_len : ar4a.length = vs3.arena.length := by
    dsimp only [ar4a]; rw [List.length_set, List.length_set]
  refine ra_shrink_done (ar4 := ar4b) ho hp_ref hng hsz_eq hnsz3 (Nat.le_of_lt hnsz_lt) hc3
    (by dsimp only [ar4b]; rw [List.length_set, List.length_set, har4a_len, harl3]) hlm3_zero
    ?_ ?_ ?_ ?_ ?_ ?_ har3_pad
    (fun i hi => har3_out i (hi.elim (fun h1 => Or.inl (Nat.lt_trans h1 (ra_lt_add3 p))) Or.inr))
    har3_lt har3_pw hent_n
  · dsimp only [ar4b]; rw [← hsz_eq, hhdr_eq]
    simp only [hnsz_lt, hshrk_z, and_self, ite_true]
    rw [List.getElem?_set_ne (ra_last_ne_0 h1sz),
      List.getElem?_set_self (har4a_len.symm ▸ ra_lt_of_add3_le hp3_le)]
  · dsimp only [ar4b, ar4a]
    rw [List.getElem?_set_ne (ra_last_ne_1 h1sz),
      List.getElem?_set_ne (ra_ne_add_pos (by decide)),
      List.getElem?_set_self (by rw [List.length_set]; exact ra_add1_lt_of_add3_le hp3_le),
      Option.getD_some]
    exact ⟨by decide, Nat.lt_of_lt_of_le (by decide : 2 < 3) hnsz3⟩
  · dsimp only [ar4b, ar4a]
    rw [List.getElem?_set_ne (ra_last_ne_2 h1sz),
      List.getElem?_set_ne (ra_ne_add_pos (by decide)),
      List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) p)),
      List.getElem?_set_self (ra_add2_lt_of_add3_le hp3_le), ra_bv32_ofNat_toNat]
  · intro _ _; dsimp only [ar4b]; rw [← hsz_eq]
    exact List.getElem?_set_self
      (by rw [List.length_set, har4a_len]; exact ra_sub1_lt_of_blk h1sz hblk)
  · intro _ hne; exact absurd (hhdr_eq.symm ▸ hshrk_z) hne
  · intro i h0' h1' h2' h3'; dsimp only [ar4b, ar4a]
    rw [List.getElem?_set_ne (h3' hnsz_lt).symm, List.getElem?_set_ne h0'.symm,
      List.getElem?_set_ne h1'.symm, List.getElem?_set_ne h2'.symm]

public theorem ra_shrink_lt_shrk1_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p k3 un : Nat} {sz32 nsz hdr : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz32.toNat = arenaClauseSize vs_out.arena p)
    (hhdr_eq : arenaHdr vs_out.arena p = hdr)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_lt : nsz.toNat < sz32.toNat)
    (hshrk_ne : (hdr &&& 0x00800000#32) ≠ 0#32)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz.toNat k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_pad : ∀ j, nsz.toNat ≤ j → j < sz32.toNat →
      vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz32.toNat ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz32.toNat,
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz.toNat →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz.toNat).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out { vs3 with arena := ar4a } un := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have h1sz : 1 ≤ sz32.toNat := Nat.le_trans (by decide : 1 ≤ 3) (hsz_eq ▸ hwf.2.1)
  have hp3_le : p + 3 ≤ h_out.arena_cap.toNat := Nat.le_trans hwf.1 ho.hb.dense.arena_len_le
  let ar4a := (vs3.arena.set (p + 2) nsz).set (p + 1) 2#32
  refine ra_shrink_done (ar4 := ar4a) ho hp_ref hng hsz_eq hnsz3 (Nat.le_of_lt hnsz_lt) hc3
    (by dsimp only [ar4a]; rw [List.length_set, List.length_set, harl3]) hlm3_zero
    ?_ ?_ ?_ ?_ ?_ ?_ har3_pad
    (fun i hi => har3_out i (hi.elim (fun h1 => Or.inl (Nat.lt_trans h1 (ra_lt_add3 p))) Or.inr))
    har3_lt har3_pw hent_n
  · dsimp only [ar4a]; rw [hhdr_eq]; simp only [hshrk_ne, and_false, ite_false]
    rw [List.getElem?_set_ne (ra_ne_add_pos (by decide)).symm,
      List.getElem?_set_ne (ra_ne_add_pos (by decide)).symm]
    refine (har3_out p (Or.inl (ra_lt_add3 p))).trans ?_
    rw [← hhdr_eq]; unfold arenaHdr
    rw [List.getElem?_eq_getElem (harl_o.symm ▸ ra_lt_of_add3_le hp3_le), Option.getD_some]
  · dsimp only [ar4a]
    rw [List.getElem?_set_self (by rw [List.length_set, harl3]; exact ra_add1_lt_of_add3_le hp3_le),
      Option.getD_some]
    exact ⟨by decide, Nat.lt_of_lt_of_le (by decide : 2 < 3) hnsz3⟩
  · dsimp only [ar4a]
    rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) p)),
      List.getElem?_set_self (harl3.symm ▸ ra_add2_lt_of_add3_le hp3_le), ra_bv32_ofNat_toNat]
  · intro _ hz; exact absurd (hhdr_eq ▸ hz) hshrk_ne
  · intro _ _; dsimp only [ar4a]; rw [← hsz_eq]
    rw [List.getElem?_set_ne (ra_last_ne_1 h1sz).symm,
      List.getElem?_set_ne (ra_last_ne_2 h1sz).symm, Nat.add_sub_assoc h1sz]
    exact har3_pad (sz32.toNat - 1) (Nat.le_sub_one_of_lt hnsz_lt)
      (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h1sz) Nat.zero_lt_one)
  · intro i _ h1' h2' _; dsimp only [ar4a]
    rw [List.getElem?_set_ne h1'.symm, List.getElem?_set_ne h2'.symm]

public theorem ra_shrink_eq_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out : FullHdr} {vs0 vs_out vs2 vs3 : ArrVals} {p k3 un : Nat} {sz32 nsz : BitVec 32}
    (ho : RaOuterPure F0 F_cur h0 h_out vs0 vs_out p un)
    (hp_ref : p ∈ arenaClauseRefs vs_out.arena h_out.arena_len.toNat)
    (hng : arenaClauseGarb vs_out.arena p = false)
    (hsz_eq : sz32.toNat = arenaClauseSize vs_out.arena p)
    (hp2_get : vs_out.arena[p + 2]? = some sz32)
    (hnsz3 : 3 ≤ nsz.toNat) (hnsz_eq : nsz.toNat = sz32.toNat)
    (hc3 : RaClear3Pure h_out vs_out vs2 vs3 p nsz.toNat k3)
    (hlm3_zero : LitMarkZero h_out vs3.lit_mark)
    (har3_pad : ∀ j, nsz.toNat ≤ j → j < sz32.toNat →
      vs3.arena[p + 3 + j]? = vs_out.arena[p + 3 + j]?)
    (har3_out : ∀ i, i < p + 3 ∨ p + 3 + sz32.toNat ≤ i → vs3.arena[i]? = vs_out.arena[i]?)
    (har3_lt : ∀ j < sz32.toNat,
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat < 2 * h_out.cur_vars.toNat)
    (har3_pw : ∀ i j, i < j → j < nsz.toNat →
      (vs3.arena[p + 3 + i]?.getD 0#32).toNat / 2 ≠
      (vs3.arena[p + 3 + j]?.getD 0#32).toNat / 2)
    (hent_n : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range nsz.toNat).map fun j => (vs3.arena[p + 3 + j]?.getD 0#32).toNat))) :
    RaDonePure F0 F_cur h0 h_out h_out vs0 vs_out vs3 un := by
  have harl_o : vs_out.arena.length = h_out.arena_cap.toNat := ho.len .arena (by decide)
  have harl3 : vs3.arena.length = h_out.arena_cap.toNat := hc3.len .arena (by decide)
  have hwf := ho.inv.core.witness.arena.refs_wf p hp_ref
  have hp3_le : p + 3 ≤ h_out.arena_cap.toNat := Nat.le_trans hwf.1 ho.hb.dense.arena_len_le
  have hvs3_eq : { vs3 with arena := vs3.arena } = vs3 := rfl
  rw [← hvs3_eq]
  refine ra_shrink_done (ar4 := vs3.arena) ho hp_ref hng hsz_eq hnsz3 (Nat.le_of_eq hnsz_eq) hc3
    harl3 hlm3_zero ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ => rfl) har3_pad
    (fun i hi => har3_out i (hi.elim (fun h1 => Or.inl (Nat.lt_trans h1 (ra_lt_add3 p))) Or.inr))
    har3_lt har3_pw hent_n
  · simp only [← hsz_eq, hnsz_eq, Nat.lt_irrefl, false_and, ite_false]
    refine (har3_out p (Or.inl (ra_lt_add3 p))).trans ?_
    unfold arenaHdr
    rw [List.getElem?_eq_getElem (harl_o.symm ▸ ra_lt_of_add3_le hp3_le), Option.getD_some]
  · have hng_b : ((vs_out.arena[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := hng
    have hsr := ho.inv.core.witness.srch_ok p hp_ref hng_b
    rw [har3_out (p + 1) (Or.inl (ra_add1_lt_add3 p))]
    exact ⟨hsr.1, by rw [hnsz_eq, hsz_eq]; exact hsr.2⟩
  · rw [hnsz_eq, ra_bv32_ofNat_toNat sz32, ← hp2_get]
    exact har3_out (p + 2) (Or.inl (ra_add2_lt_add3 p))
  · intro hlt; rw [← hsz_eq, hnsz_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro hlt; rw [← hsz_eq, hnsz_eq] at hlt; exact absurd hlt (Nat.lt_irrefl _)

public theorem ra_after_binRaw {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_out h4 h6 : FullHdr} {vs0 vs_out vs4 vs6 : ArrVals} {un : Nat} {r : BitVec 64}
    (hd : RaDonePure F0 F_cur h0 h_out h4 vs0 vs_out vs4 un)
    (hfr : DenseHdrFrame h4 h6) (hb6 : SubstHdrBounds h6)
    (hlen6 : ArrLensOk h6 substClausesArrs vs6)
    (hpost : Spec.Clause.AddBinRawPost F_cur h4 h6 vs4 vs6 r)
    (hhdr : h6 = Spec.Clause.addBinRawHdr h4 h6.wlen h6.wusable h6.num_binary h6.oom)
    (hpres : ∀ a ∈ substClausesArrs, a ∉ Spec.Clause.addBinRawArrs → vs6 a = vs4 a) :
    RaDonePure F0 F_cur h0 h_out h6 vs0 vs_out vs6 un := by
  have hcur46 : h6.cur_vars = h4.cur_vars := hfr.cur_vars
  have hal6 : h6.arena_len = h4.arena_len := ra_proj FullHdr.arena_len hhdr rfl
  have hdm6 : h6.dense_mode = h4.dense_mode := ra_proj FullHdr.dense_mode hhdr rfl
  have hcl6 : h6.cur_level = h4.cur_level := ra_proj FullHdr.cur_level hhdr rfl
  have har6 : vs6.arena = vs4.arena := hpres .arena (by decide) (by decide)
  have hwat4 : Dense.WatchesInv F_cur h4.cur_vars.toNat h4.arena_len.toNat h4.wlen.toNat
      vs4.arena vs4.watch_vec vs4.watch_stk := by
    have hmw := hd.inv.core.witness.watches; unfold ModeWatchesInv at hmw
    simpa only [hd.inv.core.dense_zero, ↓reduceIte] using hmw
  obtain ⟨hwat6, hpairs_eq⟩ :=
    ra_watchBinExtend_slices hcur46 hal6 har6 hwat4 hpost.ok.layout hpost.watch_ext
  have hmw6 : ModeWatchesInv F_cur h6.cur_vars.toNat h6.arena_len.toNat h6.wlen.toNat
      h6.dense_mode vs6.arena vs6.watch_vec vs6.watch_stk := by
    unfold ModeWatchesInv; simp only [hdm6.trans hd.inv.core.dense_zero, ↓reduceIte]; exact hwat6
  have hw6 := ra_coreWitnessInv_l0_upd hd.inv.core.witness hd.inv.core.cur_level_zero hcur46
    (ra_proj FullHdr.inconsistent hhdr rfl) hcl6 (ra_proj FullHdr.trail_end hhdr rfl)
    (hpres .values (by decide) (by decide)) (hpres .level (by decide) (by decide))
    (hpres .reason (by decide) (by decide)) (hpres .trail (by decide) (by decide))
    (hpres .trail_pos (by decide) (by decide)) (hpres .frame_trail (by decide) (by decide))
    (har6.symm ▸ hal6.symm ▸ hcur46.symm ▸ hd.inv.core.witness.arena) hmw6
    (har6.symm ▸ hal6.symm ▸ hd.inv.core.witness.srch_ok)
  have hwat_lg6 : DenseWatchLargeOk (h6.set_oom 1#64) vs6 :=
    denseWatchLargeOk_set_oom_of_sublist hd.wat hdm6 hcur46 hal6 har6 fun l hl => by
      change (arenaWatchLargePairs vs6.watch_stk (watchOff vs6.watch_vec l)
        (watchSize vs6.watch_vec l)).Sublist _
      rw [hpairs_eq l hl]; exact List.Sublist.refl _
  have hnol46 : RaNoLargePres h4 h6 vs4 vs6 := fun hnol l hl => by
    rw [hcur46] at hl; rw [hpairs_eq l hl]; exact hnol l hl
  have hmv : h6.max_vars = h4.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hlm6 : vs6.lit_mark = vs4.lit_mark := hpres .lit_mark (by decide) (by decide)
  have hws16 : vs6.work_stk1 = vs4.work_stk1 := hpres .work_stk1 (by decide) (by decide)
  exact ⟨DenseHdrFrame.trans hd.fr hfr, hb6, hlen6,
    ⟨⟨hw6, hcl6.trans hd.inv.core.cur_level_zero,
      har6.symm ▸ hal6.symm ▸ hd.inv.core.arena_nodup, hdm6.trans hd.inv.core.dense_zero⟩,
     fun x hx => hlm6.symm ▸ hd.inv.lit_mark_zero x (hmv ▸ hx)⟩,
    hwat_lg6, raNoLargePres_trans hd.nol hnol46,
    (ra_proj FullHdr.fuel hhdr rfl).trans hd.fuel_eq, hal6.trans hd.alen_eq,
    (ra_proj FullHdr.first_reducible hhdr rfl).trans hd.fred_eq,
    (hpres .repr (by decide) (by decide)).trans hd.repr_eq, har6.symm ▸ hal6.symm ▸ hd.refs_eq,
    hmv.symm ▸ hd.un_le, hws16.symm ▸ hcur46.symm ▸ hd.ustk_ok,
    hpost.glue_used_23_eq.trans hd.gu_eq⟩

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
