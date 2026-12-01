/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Kitten.LemmasBtAdd
import LeanQbe.T.Examples.Kissat.Proof.Kitten.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_max_vars
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_add_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_watch_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_assign
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_move_to_front
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_analyze_clause
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.kitten_flip_literal

/-!
# K1 FrameCalc -> Legacy `Proof.Kitten` Compatibility Shim (`Proof.Kitten.ShimK1`)

Adapts the `9` pure `FullMem`-free K1 proofs (`Proofs.Kitten.*`) back to the legacy
`Proof.Kitten.Spec` contracts (`kitten_*_shim`) and preserves the pure `K6` helper lemmas used
by `WpAddLive` and `WpAnalyze0`, enabling retirement of `WpLeaf`, `WpPropagate`, `WpBtFlip`,
and `WpAnaClause`. Zero public `*_wp` theorems, zero C0 steppers, zero witness constructors.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Proof.Kitten

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Kitten.Spec
open LeanQbe.T.Examples.Kissat.Src.Kitten

open K6MemATactics K6PtrTactics
open scoped K6MemATactics K6PtrTactics

/-! ## 1. Pure Helpers Kept for `WpAddLive` and `WpAnalyze0` -/

theorem k6_flip_mv32_eq {L : K6Layout} {cap : Nat} (hL_mv : L.maxV = k6MaxV cap) :
    (BitVec.ofNat 64 (k6MaxV cap)).setWidth 32 = L.mv32 := by
  have hm := L.hmaxV
  rw [← hL_mv]; unfold K6Layout.mv32; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem k6a_ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem k6a_ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

theorem k6a_fl_or2_and2_nz (x : BitVec 32) : ((x ||| 2#32) &&& 2#32) ≠ 0#32 := by
  intro h; exact absurd (congrArg (·.getLsbD 1) h) (by simp)

theorem k6a_fl_andnot2_and2_zero (x : BitVec 32) :
    ((x &&& ~~~2#32) &&& 2#32) = 0#32 := by
  c0_bv_bit_grind

theorem k6a_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  rcases k6_nat_xor1_cases l with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem k6a_setQueue_preserves_inv {E : K6Sub} {P : (Nat → Bool) → Prop}
    {ks : K6State} (hinv : K6Inv E.cap P ks) (hmv : ks.max_v = E.mv32)
    {qf ql qs qst : BitVec 32} {qp qn qsa : List (BitVec 32)}
    (hqp : qp.length = E.effV) (hqn : qn.length = E.effV) (hqsa : qsa.length = E.effV) :
    let ks' : K6State :=
      { ks with qfirst := qf, qlast := ql, qsearch := qs, qstamp := qst,
                qprev := qp, qnext := qn, qstampArr := qsa }
    K6Inv E.cap P ks' :=
  K6Inv.of_sub { hinv.shapes_at hmv with qprev_len := hqp, qnext_len := hqn, qstampArr_len := hqsa }
    (k6ClausesOk_cast (hinv.clauses_at hmv)) hinv.watches
    (k6BaseAssignOk_cast hinv.assign) hinv.reasons

theorem k6a_filter_length_flip_one {α : Type} [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {a : α} (ha : a ∈ l) {P Q : α → Bool}
    (hP : P a = false) (hQ : Q a = true) (hother : ∀ x ∈ l, x ≠ a → Q x = P x) :
    (l.filter Q).length = (l.filter P).length + 1 := by
  induction l with
  | nil => cases ha
  | cons x tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_tl⟩
    rcases List.mem_cons.mp ha with rfl | ha_tl
    · have heq : tl.filter Q = tl.filter P := List.filter_congr fun y hy =>
        hother y (List.mem_cons_of_mem _ hy) (fun heq => hx_not (heq ▸ hy))
      simp only [List.filter_cons, hP, hQ, heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    · have hqx : Q x = P x := hother x List.mem_cons_self (fun heq => hx_not (heq ▸ ha_tl))
      have hrec := ih hnd_tl ha_tl (fun y hy => hother y (List.mem_cons_of_mem _ hy))
      simp only [List.filter_cons, hqx]; cases P x <;> simp [hrec]

theorem k6a_filterMap_congr {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem k6a_mem_resolvent_iff {ks : K6State} {idx l : Nat} :
    l ∈ k6ResolventLits ks idx ↔
      (∃ j < idx, (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1 ∧
        ks.lvlArr[(l ^^^ 1) / 2]?.getD 0#32 = ks.lvl ∧
        (ks.flags[(l ^^^ 1) / 2]?.getD 0#32 &&& 2#32) ≠ 0#32) ∨
      (∃ i, 1 ≤ i ∧ i < min ks.nkl.toNat ks.kl.length ∧ (ks.kl[i]?.getD 0#32).toNat = l) := by
  unfold k6ResolventLits; rw [List.mem_append, List.mem_filterMap, List.mem_map]
  constructor
  · rintro (⟨j, hj, hif⟩ | ⟨b, hb, rfl⟩)
    · left; rw [List.mem_range] at hj; dsimp only at hif; split at hif
      · rename_i hc; simp only [Option.some.injEq] at hif
        have hx : (ks.trl[j]?.getD 0#32).toNat = l ^^^ 1 := by rw [← hif, k6_nat_xor1_xor1]
        exact ⟨j, hj, hx, hx ▸ hc.1, hx ▸ hc.2⟩
      · cases hif
    · right; rw [List.mem_iff_getElem] at hb; obtain ⟨k, hk, rfl⟩ := hb
      have hk' : k + 1 < min ks.nkl.toNat ks.kl.length := by simp [List.length_take] at hk; omega
      refine ⟨k + 1, by omega, hk', ?_⟩
      simp [List.getElem_take, List.getElem?_eq_getElem (by omega : k + 1 < ks.kl.length)]
  · rintro (⟨j, hj, htrl, hlvl, hfl⟩ | ⟨i, hi1, hi2, rfl⟩)
    · left; refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp only [htrl, hlvl, hfl, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        k6_nat_xor1_xor1]
    · right; have hi_lt : i < ks.kl.length := by omega
      refine ⟨ks.kl[i]'hi_lt, ?_, by simp [List.getElem?_eq_getElem hi_lt]⟩
      rw [List.mem_iff_getElem]; refine ⟨i - 1, by simp [List.length_take]; omega, ?_⟩
      simp only [List.getElem_drop, List.getElem_take, show 1 + (i - 1) = i by omega]

theorem k6AnaPreserved_refl (ks : K6State) : K6AnaPreserved ks ks :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem k6AnaPreserved_frame (ks : K6State) {fl an na op kl nk} :
    K6AnaPreserved ks
      { ks with flags := fl, ana := an, nana := na, openCnt := op, kl := kl, nkl := nk } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem k6AnaPreserved_trans {ks1 ks2 ks3 : K6State}
    (h12 : K6AnaPreserved ks1 ks2) (h23 : K6AnaPreserved ks2 ks3) : K6AnaPreserved ks1 ks3 :=
  ⟨h23.nv.trans h12.nv, h23.nc.trans h12.nc, h23.lvl.trans h12.lvl, h23.prop.trans h12.prop,
   h23.trl_end.trans h12.trl_end, h23.unass.trans h12.unass, h23.incons.trans h12.incons,
   h23.alen.trans h12.alen, h23.acap.trans h12.acap, h23.nassump.trans h12.nassump,
   h23.status.trans h12.status, h23.max_v.trans h12.max_v, h23.max_orig.trans h12.max_orig,
   h23.max_cl.trans h12.max_cl, h23.neq.trans h12.neq, h23.lvlArr.trans h12.lvlArr,
   h23.rsn.trans h12.rsn, h23.trl.trans h12.trl, h23.vals.trans h12.vals,
   h23.assump.trans h12.assump, h23.whead.trans h12.whead, h23.wnext.trans h12.wnext,
   h23.wblit.trans h12.wblit, h23.clOff.trans h12.clOff, h23.clSz.trans h12.clSz,
   h23.arena.trans h12.arena⟩

theorem k6a_inv_of_ana_clean {E : K6Sub} {P : (Nat → Bool) → Prop} {ks st : K6State}
    (hinv : K6Inv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : K6TrailSynced ks)
    (hsh : st.ShapesOk E) (hp : K6AnaPreserved ks st)
    (hnkl : st.nkl.toNat ≤ E.effV) (hnana : st.nana.toNat ≤ E.effV)
    (hfl : ∀ v < st.nv.toNat, (st.flags[v]?.getD 0#32 &&& 2#32) = 0#32) :
    K6Inv E.cap P st ∧ K6TrailSynced st := by
  have hcl := k6ClausesOk_cast (hinv.clauses_at hmv) hp.acap hp.max_v hp.max_orig hp.max_cl hp.nv
    hp.nc hp.alen hp.nassump (Or.inl hp.incons) hp.assump hp.clOff hp.clSz hp.arena (Or.inr hnkl)
    (Or.inr hnana) (Or.inr hfl)
  have hba := k6BaseAssignOk_cast hinv.assign hp.nv hp.trl_end hp.prop hp.unass hp.vals hp.trl
    hp.lvl hp.lvlArr hp.rsn
  have hw : K6WatchesOk st := by
    obtain ⟨ch, h1, h2, h3, h4⟩ := hinv.watches
    refine ⟨ch, by rw [hp.nv]; exact h1, h2,
      fun l hl => by rw [hp.wnext, hp.whead]; exact h3 l (by rwa [← hp.nv]),
      fun l hl w hw => by
        simp only [k6ClauseLits, k6ClauseSize, k6ClauseOff, hp.nc, hp.nv, hp.arena, hp.wblit,
          hp.clSz, hp.clOff] at *
        exact h4 l hl w hw⟩
  have hrsn : K6ReasonOk st := fun i hi => by
    rw [hp.trl_end] at hi
    simpa only [hp.trl, hp.rsn, hp.nc, k6ClauseLits, k6ClauseOff, k6ClauseSize, hp.clOff, hp.clSz,
      hp.arena] using hinv.reasons i hi
  exact ⟨K6Inv.of_sub hsh hcl hw hba hrsn, k6TrailSynced_cast hsync hp.trl_end hp.trl hp.vals⟩

/-! ## 2. Local `K6` ↔ `Spec.Kitten` Bridge Helpers -/

private def toKittenLayout (L : K6Layout) : Spec.Kitten.KittenLayout := ⟨L.maxV, L.acap⟩

private def toKittenSub (E : K6Sub) : Spec.Kitten.KittenSub := ⟨toKittenLayout E.cap, E.effV⟩

private def toKittenState (ks : K6State) : Spec.Kitten.KittenState where
  nv := ks.nv; nc := ks.nc; lvl := ks.lvl; prop := ks.prop; trl_end := ks.trl_end
  unass := ks.unass; incons := ks.incons; qfirst := ks.qfirst; qlast := ks.qlast
  qsearch := ks.qsearch; qstamp := ks.qstamp; ticks := ks.ticks; tick_lim := ks.tick_lim
  alen := ks.alen; acap := ks.acap; nassump := ks.nassump; nkl := ks.nkl; nana := ks.nana
  status := ks.status; phase := ks.phase; openCnt := ks.openCnt; max_v := ks.max_v
  max_orig := ks.max_orig; max_cl := ks.max_cl; neq := ks.neq; hdrTail := ks.hdrTail
  lvlArr := ks.lvlArr; rsn := ks.rsn; qprev := ks.qprev; qnext := ks.qnext
  qstampArr := ks.qstampArr; trl := ks.trl; flags := ks.flags; ana := ks.ana; kl := ks.kl
  assump := ks.assump; vals := ks.vals; whead := ks.whead; wnext := ks.wnext; wblit := ks.wblit
  clOff := ks.clOff; clSz := ks.clSz; arena := ks.arena

private def ofKittenState (ks : Spec.Kitten.KittenState) : K6State where
  nv := ks.nv; nc := ks.nc; lvl := ks.lvl; prop := ks.prop; trl_end := ks.trl_end
  unass := ks.unass; incons := ks.incons; qfirst := ks.qfirst; qlast := ks.qlast
  qsearch := ks.qsearch; qstamp := ks.qstamp; ticks := ks.ticks; tick_lim := ks.tick_lim
  alen := ks.alen; acap := ks.acap; nassump := ks.nassump; nkl := ks.nkl; nana := ks.nana
  status := ks.status; phase := ks.phase; openCnt := ks.openCnt; max_v := ks.max_v
  max_orig := ks.max_orig; max_cl := ks.max_cl; neq := ks.neq; hdrTail := ks.hdrTail
  lvlArr := ks.lvlArr; rsn := ks.rsn; qprev := ks.qprev; qnext := ks.qnext
  qstampArr := ks.qstampArr; trl := ks.trl; flags := ks.flags; ana := ks.ana; kl := ks.kl
  assump := ks.assump; vals := ks.vals; whead := ks.whead; wnext := ks.wnext; wblit := ks.wblit
  clOff := ks.clOff; clSz := ks.clSz; arena := ks.arena

private theorem k6MaxV_eq_kittenMaxVars (n : Nat) :
    k6MaxV n = Spec.Kitten.kittenMaxVars n := by
  unfold k6MaxV Spec.Kitten.kittenMaxVars k6MinScr Spec.Kitten.kittenMinScr k6MaxVCap
    Spec.Kitten.kittenMaxVCap
  rfl

private theorem k6Sub_valid (E : K6Sub) : (toKittenSub E).Valid :=
  ⟨⟨E.cap.hmaxV.1, E.cap.hmaxV.2, E.cap.hacap.1, E.cap.hacap.2, E.cap.hmaxV_even, E.cap.hscr⟩,
   E.heffV⟩

private theorem k6UnpackU8x4_eq : ∀ xs, k6UnpackU8x4 xs = Spec.Kitten.kittenUnpackU8x4 xs
  | [] => rfl
  | _ :: ws => by
    unfold k6UnpackU8x4 Spec.Kitten.kittenUnpackU8x4; rw [k6UnpackU8x4_eq ws]; rfl

private theorem k6DeinterleaveEven_eq :
    ∀ xs, k6DeinterleaveEven xs = Spec.Kitten.kittenDeinterleaveEven xs
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    unfold k6DeinterleaveEven Spec.Kitten.kittenDeinterleaveEven; rw [k6DeinterleaveEven_eq rest]

private theorem k6DeinterleaveOdd_eq :
    ∀ xs, k6DeinterleaveOdd xs = Spec.Kitten.kittenDeinterleaveOdd xs
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => by
    unfold k6DeinterleaveOdd Spec.Kitten.kittenDeinterleaveOdd; rw [k6DeinterleaveOdd_eq rest]

private theorem k6SubOf_toKitten (L : K6Layout) (mv : Nat) :
    toKittenSub (k6SubOf L mv) = Spec.Kitten.kittenSubOf (toKittenLayout L) mv := by
  unfold k6SubOf Spec.Kitten.kittenSubOf toKittenSub toKittenLayout
  by_cases hc : 256 ≤ mv ∧ mv ≤ L.maxV ∧ mv % 2 = 0
  · rw [dite_eq_left hc, ite_eq_left hc]
  · rw [dite_eq_right hc, ite_eq_right hc]

private theorem toKittenSub_ofSlab (L : K6Layout) (xs : List (BitVec 32)) :
    toKittenSub (k6SubOfSlab L xs) = Spec.Kitten.kittenSubOfSlab (toKittenLayout L) xs :=
  k6SubOf_toKitten L (xs[21]?.getD 0#32).toNat

private theorem toKittenState_ofSlabAt (E : K6Sub) (xs : List (BitVec 32)) :
    toKittenState (K6State.ofSlabAt E xs) =
      Spec.Kitten.KittenState.ofSlabAt (toKittenSub E) xs := by
  unfold toKittenState K6State.ofSlabAt Spec.Kitten.KittenState.ofSlabAt
  rw [k6UnpackU8x4_eq, k6DeinterleaveEven_eq, k6DeinterleaveOdd_eq]; rfl

private theorem toKittenState_ofSlab (L : K6Layout) (xs : List (BitVec 32)) :
    toKittenState (K6State.ofSlab L xs) =
      Spec.Kitten.KittenState.ofSlab (toKittenLayout L) xs := by
  unfold K6State.ofSlab Spec.Kitten.KittenState.ofSlab
  rw [toKittenState_ofSlabAt, toKittenSub_ofSlab]

private theorem toKittenState_ofScratch (L : K6Layout) (scr : List (BitVec 32)) :
    toKittenState (k6StateOfScratch L scr) =
      Spec.Kitten.kittenStateOfScratch (toKittenLayout L) scr :=
  toKittenState_ofSlab L (scr.drop L.k6Base)

private theorem toKittenLayout_ofCap {cap : Nat} (hge : k6MinScr ≤ cap) (hlt : cap < dimacsBound) :
    toKittenLayout (k6LayoutOfCap cap hge hlt) = Spec.Kitten.kittenLayoutOfCap cap := by
  dsimp only [toKittenLayout, k6LayoutOfCap, Spec.Kitten.kittenLayoutOfCap]
  rw [k6MaxV_eq_kittenMaxVars]

private theorem k6Interleave_eq :
    ∀ xs ys, k6Interleave xs ys = Spec.Kitten.kittenInterleave xs ys
  | x :: xs, y :: ys => by
    unfold k6Interleave Spec.Kitten.kittenInterleave; rw [k6Interleave_eq xs ys]
  | [], _ => rfl
  | _ :: _, [] => rfl

private theorem k6Mem_eq_kittenMem (E : K6Sub) (kPtr : BitVec 64) (ks : K6State) :
    K6Mem E kPtr ks = Spec.Kitten.kittenMem (toKittenSub E) kPtr (toKittenState ks) := by
  unfold K6Mem K6Tree Spec.Kitten.kittenMem
  dsimp only [SepTree.eval]; simp only [sep_assoc]; rw [k6Interleave_eq]; rfl

private theorem k5WChain_iff {wnext : List (BitVec 32)} {hd : BitVec 32} {ch : List Nat} :
    K5WChain wnext hd ch ↔ Spec.Kitten.KittenWChain wnext hd ch := by
  constructor
  · intro h; induction h with | nil => exact .nil | cons hw _ ih => exact .cons hw ih
  · intro h; induction h with | nil => exact .nil | cons hw _ ih => exact .cons hw ih

private theorem k6ShapesOk_iff {E : K6Sub} {ks : K6State} :
    ks.ShapesOk E ↔ (toKittenState ks).ShapesOk (toKittenSub E) := by
  constructor
  · intro h; exact ⟨h.hdrTail_len, h.lvlArr_len, h.rsn_len, h.qprev_len, h.qnext_len,
      h.qstampArr_len, h.trl_len, h.flags_len, h.ana_len, h.kl_len, h.assump_len, h.vals_len,
      h.whead_len, h.wnext_len, h.wblit_len, h.clOff_len, h.clSz_len, h.arena_len⟩
  · intro h; exact ⟨h.hdrTail_len, h.lvlArr_len, h.rsn_len, h.qprev_len, h.qnext_len,
      h.qstampArr_len, h.trl_len, h.flags_len, h.ana_len, h.kl_len, h.assump_len, h.vals_len,
      h.whead_len, h.wnext_len, h.wblit_len, h.clOff_len, h.clSz_len, h.arena_len⟩

private theorem k6ClausesOk_iff {E : K6Sub} {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6ClausesOk E P ks ↔ Spec.Kitten.KittenClausesOk (toKittenSub E) P (toKittenState ks) := by
  constructor
  · intro h; exact ⟨h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq, h.nv_le, h.nc_le,
      h.alen_le, h.nassump_le, h.nkl_le, h.nana_le, h.cl_wf, h.cl_mono, h.incons_ok,
      h.assump_ok, h.flags_clean⟩
  · intro h; exact ⟨h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq, h.nv_le, h.nc_le,
      h.alen_le, h.nassump_le, h.nkl_le, h.nana_le, h.cl_wf, h.cl_mono, h.incons_ok,
      h.assump_ok, h.flags_clean⟩

private theorem k6WatchesOk_iff {ks : K6State} :
    K6WatchesOk ks ↔ Spec.Kitten.KittenWatchesOk (toKittenState ks) := by
  constructor
  · rintro ⟨ch, hlen, hnd, hch, hmem⟩
    exact ⟨ch, hlen, hnd, fun l hl => k5WChain_iff.mp (hch l hl), hmem⟩
  · rintro ⟨ch, hlen, hnd, hch, hmem⟩
    exact ⟨ch, hlen, hnd, fun l hl => k5WChain_iff.mpr (hch l hl), hmem⟩

private theorem k6BaseAssignOk_iff {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6BaseAssignOk P ks ↔ Spec.Kitten.KittenBaseAssignOk P (toKittenState ks) := by
  constructor
  · intro h; exact ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff,
      h.vals_nz_iff_trl, h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono,
      h.dec_earliest, h.lvl0_ok⟩
  · intro h; exact ⟨h.trl_end_le, h.prop_le, h.unass_eq, h.vals_dom, h.vals_neg_iff,
      h.vals_nz_iff_trl, h.trl_nodup, h.trl_lt, h.trl_lvl_le, h.unass_lvl_zero, h.trl_lvl_mono,
      h.dec_earliest, h.lvl0_ok⟩

private theorem k6Inv_iff {L : K6Layout} {P : (Nat → Bool) → Prop} {ks : K6State} :
    K6Inv L P ks ↔ Spec.Kitten.KittenInv (toKittenLayout L) P (toKittenState ks) := by
  constructor
  · intro h
    refine ⟨h.heff, ?_, ?_, k6WatchesOk_iff.mp h.watches,
      k6BaseAssignOk_iff.mp h.assign, h.reasons⟩
    · rw [← k6SubOf_toKitten]; exact k6ShapesOk_iff.mp h.shapes
    · rw [← k6SubOf_toKitten]; exact k6ClausesOk_iff.mp h.clauses
  · intro h
    refine ⟨h.heff, ?_, ?_, k6WatchesOk_iff.mpr h.watches,
      k6BaseAssignOk_iff.mpr h.assign, h.reasons⟩
    · have := h.shapes; rw [← k6SubOf_toKitten] at this; exact k6ShapesOk_iff.mpr this
    · have := h.clauses; rw [← k6SubOf_toKitten] at this; exact k6ClausesOk_iff.mpr this

private theorem k6AnaInv_iff {E : K6Sub} {P : (Nat → Bool) → Prop} {ks : K6State} {idx : Nat} :
    K6AnaInv E P ks idx ↔
      Spec.Kitten.KittenAnaInv (toKittenSub E) P (toKittenState ks) idx := by
  constructor
  · intro h
    exact ⟨k6ShapesOk_iff.mp h.shapes, h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq,
      h.nv_le, h.nc_le, h.alen_le, h.nassump_le, h.lvl_pos, h.idx_le, h.cl_wf, h.cl_mono,
      h.incons_ok, h.assump_ok, k6WatchesOk_iff.mp h.watches, k6BaseAssignOk_iff.mp h.assign,
      h.synced, h.reasons, h.nkl_pos, h.nkl_le, h.nana_le, h.ana_nodup, h.ana_lt, h.flags_seen,
      h.kl_nonTop, h.kl_injective, h.nkl_count, h.kl_nodup, h.open_eq, h.seen_in_trl⟩
  · intro h
    exact ⟨k6ShapesOk_iff.mpr h.shapes, h.acap_eq, h.max_v_eq, h.max_orig_eq, h.max_cl_eq,
      h.nv_le, h.nc_le, h.alen_le, h.nassump_le, h.lvl_pos, h.idx_le, h.cl_wf, h.cl_mono,
      h.incons_ok, h.assump_ok, k6WatchesOk_iff.mpr h.watches, k6BaseAssignOk_iff.mpr h.assign,
      h.synced, h.reasons, h.nkl_pos, h.nkl_le, h.nana_le, h.ana_nodup, h.ana_lt, h.flags_seen,
      h.kl_nonTop, h.kl_injective, h.nkl_count, h.kl_nodup, h.open_eq, h.seen_in_trl⟩

private theorem k6BtPreserved_of_kitten {ks : K6State} {ks' : Spec.Kitten.KittenState}
    (h : Spec.Kitten.KittenBtPreserved (toKittenState ks) ks') :
    K6BtPreserved ks (ofKittenState ks') :=
  ⟨h.nv, h.nc, h.incons, h.alen, h.acap, h.nassump, h.nkl, h.nana, h.status, h.phase,
   h.openCnt, h.max_v, h.max_orig, h.max_cl, h.neq, h.hdrTail, h.assump, h.ana, h.kl,
   h.whead, h.wnext, h.wblit, h.clOff, h.clSz, h.arena, h.flags2_eq, h.lvlArr_kept⟩

private theorem k6PropPreserved_of_kitten {ks : K6State} {ks' : Spec.Kitten.KittenState}
    (h : Spec.Kitten.KittenPropPreserved (toKittenState ks) ks') :
    K6PropPreserved ks (ofKittenState ks') :=
  ⟨h.nv, h.nc, h.lvl, h.incons, h.alen, h.acap, h.nassump, h.status, h.openCnt, h.max_v,
   h.max_orig, h.max_cl, h.neq, h.assump⟩

private theorem k6AnaPreserved_of_kitten {ks : K6State} {ks' : Spec.Kitten.KittenState}
    (h : Spec.Kitten.KittenAnaPreserved (toKittenState ks) ks') :
    K6AnaPreserved ks (ofKittenState ks') :=
  ⟨h.nv, h.nc, h.lvl, h.prop, h.trl_end, h.unass, h.incons, h.alen, h.acap, h.nassump,
   h.status, h.max_v, h.max_orig, h.max_cl, h.neq, h.lvlArr, h.rsn, h.trl, h.vals, h.assump,
   h.whead, h.wnext, h.wblit, h.clOff, h.clSz, h.arena⟩

private theorem k6TailEq_of_kitten {L : K6Layout} {ks : K6State} {ks' : Spec.Kitten.KittenState}
    (h : Spec.Kitten.kittenTailEq (toKittenLayout L) (toKittenState ks) ks') :
    K6TailEq L ks (ofKittenState ks') := h

private def ofKittenSub (E : Spec.Kitten.KittenSub) (hE : E.Valid) : K6Sub :=
  ⟨⟨E.cap.maxV, E.cap.acap, ⟨hE.1.1, hE.1.2.1⟩, ⟨hE.1.2.2.1, hE.1.2.2.2.1⟩,
    hE.1.2.2.2.2.1, hE.1.2.2.2.2.2⟩, E.effV, hE.2⟩

private theorem m6MaxVSpec_le_kitten :
    Spec.Le m6MaxVSpec Spec.Kitten.kittenMaxVarsSpec := by
  rintro ⟨cap, ⟨⟩⟩ m Q _ h
  change Q (BitVec.ofNat 64 (k6MaxV cap.toNat), ()) m at h
  change Q (BitVec.ofNat 64 (Spec.Kitten.kittenMaxVars cap.toNat), ()) m
  rwa [← k6MaxV_eq_kittenMaxVars]

private theorem kittenMaxVarsSpec_le_m6 :
    Spec.Le Spec.Kitten.kittenMaxVarsSpec m6MaxVSpec := by
  rintro ⟨cap, ⟨⟩⟩ m Q _ h
  change Q (BitVec.ofNat 64 (Spec.Kitten.kittenMaxVars cap.toNat), ()) m at h
  change Q (BitVec.ofNat 64 (k6MaxV cap.toNat), ()) m
  rwa [k6MaxV_eq_kittenMaxVars]

private theorem k6AddTicksSpec_le_kitten :
    Spec.Le k6AddTicksSpec Spec.Kitten.kittenAddTicksSpec := by
  rintro ⟨kPtr, delta, ⟨⟩⟩ m Q _ ⟨E, ks, R, hsh, hm, hQ⟩
  exact ⟨toKittenSub E, toKittenState ks, R, k6Sub_valid E, k6ShapesOk_iff.mp hsh,
    k6Mem_eq_kittenMem E kPtr ks ▸ hm, fun tk' m' hm' => hQ tk' m' (by rwa [k6Mem_eq_kittenMem])⟩

private theorem kittenAddTicksSpec_le_k6 :
    Spec.Le Spec.Kitten.kittenAddTicksSpec k6AddTicksSpec := by
  rintro ⟨kPtr, delta, ⟨⟩⟩ m Q _ ⟨E, ks, R, hE, hsh, hm, hQ⟩
  refine ⟨ofKittenSub E hE, ofKittenState ks, R, k6ShapesOk_iff.mpr hsh, ?_, fun tk' m' hm' => ?_⟩
  · change K6Mem (ofKittenSub E hE) kPtr (ofKittenState ks) ⋆ R |> (· m)
    rw [k6Mem_eq_kittenMem]; exact hm
  · rw [k6Mem_eq_kittenMem] at hm'; exact hQ tk' m' hm'

/-! ## 3. Flip-Literal Header & Scratch-Split Helpers -/

private theorem k6MinScr_of_k6MaxV_pos {cap : Nat} (hpos : 0 < k6MaxV cap) :
    k6MinScr ≤ cap := by
  by_cases h : k6MinScr ≤ cap
  · exact h
  · exfalso; have hz := k6MaxV_eq_zero (Nat.lt_of_not_le h); omega

private theorem kittenHdrOk_of_fullCfg {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    (hscr_ge : k6MinScr ≤ c.scratch_cap) :
    Spec.Kitten.KittenHdrOk (LegacyBridge.toFullHdr c s) c.hdr c.avail
      (Spec.Kitten.kittenMaxVars c.scratch_cap) := by
  have hdb : dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have h2db : 2 * dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
  have hmv_lt : c.mv < 2 ^ 64 := Nat.lt_trans c.hmv hdb
  have hmaxv_lt : c.max_vars < 2 ^ 64 := Nat.lt_trans c.hmaxv h2db
  have hbva_lt : c.bva_cap < 2 ^ 64 := by have := c.hbva; omega
  have hnc_lt : c.nc < 2 ^ 64 := Nat.lt_trans c.hnc hdb
  have har_lt : c.arena_cap < 2 ^ 64 := Nat.lt_trans c.harena h2db
  have hw_lt : c.wcap < 2 ^ 64 := Nat.lt_trans c.hwcap h2db
  have hdel_lt : c.delayed_cap < 2 ^ 64 := Nat.lt_trans c.hdel hdb
  have hred_lt : c.red_cap < 2 ^ 64 := Nat.lt_trans c.hred h2db
  have hext_lt : c.extend_cap < 2 ^ 64 := Nat.lt_trans c.hext hdb
  have hscr_lt : c.scratch_cap < 2 ^ 64 := Nat.lt_trans c.hscr hdb
  have hcv_lt : s.core.cur_vars < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.cur_vars_le hmaxv_lt
  have hal_lt : s.core.arena_len < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.arena_len_le har_lt
  have hwl_lt : s.core.wlen < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.wlen_le hw_lt
  have hte_lt : s.core.trail_end < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le) hmaxv_lt
  have hpr_lt : s.core.propagated < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hlen.core_ok.propagated_le
      (Nat.le_trans hlen.core_ok.trail_end_le hlen.core_ok.cur_vars_le)) hmaxv_lt
  have htl_lt : s.core.tmp_len < 2 ^ 64 := Nat.lt_of_le_of_lt hlen.core_ok.tmp_len_le hmaxv_lt
  have hml_lt : s.core.min_clr_len < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hlen.core_ok.min_clr_len_le hmaxv_lt
  have hav_ge : 1152 ≤ c.avail := by
    have := c.hsize; unfold Proof.Spec.fullFixedBytes at *; omega
  have hmv_pos : 0 < Spec.Kitten.kittenMaxVars c.scratch_cap := by
    rw [← k6MaxV_eq_kittenMaxVars]; have := (k6MaxV_bounds hscr_ge).1; omega
  have bvo : ∀ n, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine
    { mv_lt := by change (BitVec.ofNat 64 c.mv).toNat < dimacsBound; rw [bvo _ hmv_lt]; exact c.hmv
      max_vars_eq := by
        change (BitVec.ofNat 64 c.max_vars).toNat =
          (BitVec.ofNat 64 c.mv).toNat + (BitVec.ofNat 64 c.bva_cap).toNat
        rw [bvo _ hmaxv_lt, bvo _ hmv_lt, bvo _ hbva_lt]; exact c.hbva
      max_vars_lt := by
        change (BitVec.ofNat 64 c.max_vars).toNat < 2 * dimacsBound
        rw [bvo _ hmaxv_lt]; exact c.hmaxv
      nc_lt := by change (BitVec.ofNat 64 c.nc).toNat < dimacsBound; rw [bvo _ hnc_lt]; exact c.hnc
      arena_cap_lt := by
        change (BitVec.ofNat 64 c.arena_cap).toNat < 2 * dimacsBound
        rw [bvo _ har_lt]; exact c.harena
      wcap_lt := by
        change (BitVec.ofNat 64 c.wcap).toNat < 2 * dimacsBound
        rw [bvo _ hw_lt]; exact c.hwcap
      delayed_cap_lt := by
        change (BitVec.ofNat 64 c.delayed_cap).toNat < dimacsBound
        rw [bvo _ hdel_lt]; exact c.hdel
      red_cap_lt := by
        change (BitVec.ofNat 64 c.red_cap).toNat < 2 * dimacsBound
        rw [bvo _ hred_lt]; exact c.hred
      extend_cap_lt := by
        change (BitVec.ofNat 64 c.extend_cap).toNat < dimacsBound
        rw [bvo _ hext_lt]; exact c.hext
      scratch_cap_lt := by
        change (BitVec.ofNat 64 c.scratch_cap).toNat < dimacsBound
        rw [bvo _ hscr_lt]; exact c.hscr
      scr_ge := by
        change Spec.Kitten.kittenMinScr ≤ (BitVec.ofNat 64 c.scratch_cap).toNat
        rw [bvo _ hscr_lt]; exact hscr_ge
      maxV_eq := by
        change Spec.Kitten.kittenMaxVars c.scratch_cap =
          Spec.Kitten.kittenMaxVars (BitVec.ofNat 64 c.scratch_cap).toNat
        rw [bvo _ hscr_lt]
      maxV_pos := hmv_pos
      avail_ge := hav_ge
      hp_fit := c.havail_fit
      hsize := by
        change Proof.Spec.fullFixedBytes (BitVec.ofNat 64 c.max_vars).toNat +
          4 * (BitVec.ofNat 64 c.arena_cap).toNat + 4 * (BitVec.ofNat 64 c.wcap).toNat +
          12 * (BitVec.ofNat 64 c.delayed_cap).toNat + 4 * (BitVec.ofNat 64 c.red_cap).toNat +
          4 * (BitVec.ofNat 64 c.extend_cap).toNat + 4 * (BitVec.ofNat 64 c.scratch_cap).toNat ≤
          c.avail
        rw [bvo _ hmaxv_lt, bvo _ har_lt, bvo _ hw_lt, bvo _ hdel_lt, bvo _ hred_lt,
          bvo _ hext_lt, bvo _ hscr_lt]
        exact c.hsize
      ptrs_eq := by
        change Spec.Internal.initPtrsUpd (LegacyBridge.toFullHdr c s) c.hdr
          (BitVec.ofNat 64 c.max_vars).toNat = LegacyBridge.toFullHdr c s
        rw [bvo _ hmaxv_lt]; rfl
      watch_stk_eq := by
        change c.pWstk = c.pArena + BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.arena_cap).toNat)
        rw [bvo _ har_lt]; rfl
      delayed_eq := by
        change c.pDelayed = c.pWstk + BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.wcap).toNat)
        rw [bvo _ hw_lt]; rfl
      red_refs_eq := by
        change c.pRedRefs = c.pDelayed +
          BitVec.ofNat 64 (12 * (BitVec.ofNat 64 c.delayed_cap).toNat)
        rw [bvo _ hdel_lt]; rfl
      extend_stk_eq := by
        change c.pExtendStk = c.pRedRefs + BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.red_cap).toNat)
        rw [bvo _ hred_lt]; rfl
      scratch_buf_eq := by
        change c.pScratchBuf = c.pExtendStk +
          BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c.extend_cap).toNat)
        rw [bvo _ hext_lt]; rfl
      cur_vars_le := by
        change (BitVec.ofNat 64 s.core.cur_vars).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
        rw [bvo _ hcv_lt, bvo _ hmaxv_lt]; exact hlen.core_ok.cur_vars_le
      arena_len_le := by
        change (BitVec.ofNat 64 s.core.arena_len).toNat ≤ (BitVec.ofNat 64 c.arena_cap).toNat
        rw [bvo _ hal_lt, bvo _ har_lt]; exact hlen.core_ok.arena_len_le
      wlen_le := by
        change (BitVec.ofNat 64 s.core.wlen).toNat ≤ (BitVec.ofNat 64 c.wcap).toNat
        rw [bvo _ hwl_lt, bvo _ hw_lt]; exact hlen.core_ok.wlen_le
      trail_end_le := by
        change (BitVec.ofNat 64 s.core.trail_end).toNat ≤ (BitVec.ofNat 64 s.core.cur_vars).toNat
        rw [bvo _ hte_lt, bvo _ hcv_lt]; exact hlen.core_ok.trail_end_le
      propagated_le := by
        change (BitVec.ofNat 64 s.core.propagated).toNat ≤
          (BitVec.ofNat 64 s.core.trail_end).toNat
        rw [bvo _ hpr_lt, bvo _ hte_lt]; exact hlen.core_ok.propagated_le
      tmp_len_le := by
        change (BitVec.ofNat 64 s.core.tmp_len).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
        rw [bvo _ htl_lt, bvo _ hmaxv_lt]; exact hlen.core_ok.tmp_len_le
      min_clr_len_le := by
        change (BitVec.ofNat 64 s.core.min_clr_len).toNat ≤ (BitVec.ofNat 64 c.max_vars).toNat
        rw [bvo _ hml_lt, bvo _ hmaxv_lt]; exact hlen.core_ok.min_clr_len_le }

private def fullScrDynNoScr (c : FullCfg) (sc : FullScratch) : Mem 64 → Prop :=
  array (t := i32) c.pDelayed sc.delayed ⋆
  array (t := i32) c.pRedRefs sc.red_refs ⋆
  array (t := i32) c.pExtendStk sc.extend_stk

private def fullArrsNoScr (c : FullCfg) (s : FullState) : Mem 64 → Prop :=
  FullCoreArrays c s.core ⋆
  (FullScrByteArrs c s.scratch ⋆ FullScrU32A c s.scratch ⋆ FullScrWksArrs c s.scratch ⋆
    FullScrMetaArrs c s.scratch ⋆ fullScrDynNoScr c s.scratch) ⋆
  c.pad

private theorem fullArrs_split_scr (c : FullCfg) (s : FullState) :
    LegacyBridge.FullArrs c s =
      (array (t := i32) c.pScratchBuf s.scratch.scratch_buf ⋆ fullArrsNoScr c s) := by
  unfold LegacyBridge.FullArrs FullScratchArrays FullScrDynArrs fullArrsNoScr fullScrDynNoScr
  ac_rfl

private theorem lengthsOk_upd_scr {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c)
    {scr' : List (BitVec 32)} (hscr' : scr'.length = c.scratch_cap) :
    ({ s with scratch := { s.scratch with scratch_buf := scr' } } : FullState).LengthsOk c :=
  have hs := hlen.scratch_ok
  ⟨hlen.core_ok,
   ⟨hs.1, hs.2, hs.3, hs.4, hs.5, hs.6, hs.7, hs.8, hs.9, hs.10, hs.11, hs.12, hs.13, hs.14,
    hs.15, hs.16, hs.17, hs.18, hs.19, hs.20, hs.21, hs.22, hs.23, hscr'⟩⟩

/-! ## 4. All `9` `kitten_*_shim` Adaptations -/

theorem kitten_max_vars_shim (Γ : Env) :
    ∀ args m Q X, m6MaxVSpec args m Q X → Func.wp Γ kitten_max_vars_body args m Q X :=
  fun args m Q X h =>
    Proofs.Kitten.kitten_max_vars_wp Γ args m Q X (m6MaxVSpec_le_kitten args m Q X h)

theorem kitten_add_ticks_shim (Γ : Env) :
    ∀ args m Q X, k6AddTicksSpec args m Q X → Func.wp Γ kitten_add_ticks_body args m Q X :=
  fun args m Q X h =>
    Proofs.Kitten.kitten_add_ticks_wp Γ args m Q X (k6AddTicksSpec_le_kitten args m Q X h)

theorem kitten_watch_clause_shim (Γ : Env) :
    ∀ args m Q X, k6WatchSpec args m Q X → Func.wp Γ kitten_watch_clause_body args m Q X := by
  rintro ⟨kPtr, cid, l0, l1, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hmv, hmc, hcid, hl0, hl1, hm, hQ⟩
  exact Proofs.Kitten.kitten_watch_clause_wp Γ (kPtr, cid, l0, l1, ()) m Q X
    ⟨toKittenSub E, toKittenState ks, R, k6Sub_valid E, k6ShapesOk_iff.mp hsh, hmv, hmc,
      hcid, hl0, hl1, k6Mem_eq_kittenMem E kPtr ks ▸ hm,
      fun m' hm' => hQ m' (by rwa [k6Mem_eq_kittenMem])⟩

theorem kitten_assign_shim (Γ : Env) :
    ∀ args m Q X, k6AssignSpec args m Q X → Func.wp Γ kitten_assign_body args m Q X := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hmv, hlit, hte, hm, hQ⟩
  exact Proofs.Kitten.kitten_assign_wp Γ (kPtr, lit, rsn, ()) m Q X
    ⟨toKittenSub E, toKittenState ks, R, k6Sub_valid E, k6ShapesOk_iff.mp hsh, hmv, hlit, hte,
      k6Mem_eq_kittenMem E kPtr ks ▸ hm, fun m' hm' => hQ m' (by rwa [k6Mem_eq_kittenMem])⟩

theorem kitten_move_to_front_shim (Γ : Env) :
    ∀ args m Q X, k6MtfSpec args m Q X → Func.wp Γ kitten_move_to_front_body args m Q X := by
  rintro ⟨kPtr, v, ⟨⟩⟩ m Q X ⟨E, ks, R, hsh, hmv, hnv, hm, hQ⟩
  exact Proofs.Kitten.kitten_move_to_front_wp Γ (kPtr, v, ()) m Q X
    ⟨toKittenSub E, toKittenState ks, R, k6Sub_valid E, k6ShapesOk_iff.mp hsh, hmv, hnv,
      k6Mem_eq_kittenMem E kPtr ks ▸ hm,
      fun qf' ql' qs' qst' qp' qn' qsa' m' hsh' hm' =>
        hQ qf' ql' qs' qst' qp' qn' qsa' m' (k6ShapesOk_iff.mpr hsh')
          (by rwa [k6Mem_eq_kittenMem])⟩

theorem kitten_backtrack_shim (Γ : Env) :
    ∀ args m Q X, step13K6BacktrackSpec args m Q X →
      Func.wp Γ kitten_backtrack_body args m Q X := by
  rintro ⟨kPtr, target_lvl, ⟨⟩⟩ m Q X ⟨E, P, ks, R, hinv, hmv, hsync, hm, hQ⟩
  refine Proofs.Kitten.kitten_backtrack_wp Γ (kPtr, target_lvl, ()) m Q X
    ⟨toKittenSub E, P, toKittenState ks, R,
      ⟨k6Sub_valid E, k6Inv_iff.mp hinv, hmv, hsync⟩,
      k6Mem_eq_kittenMem E kPtr ks ▸ hm, fun ks' m' hpost hm' => ?_⟩
  exact hQ (ofKittenState ks') m'
    (k6Inv_iff.mpr hpost.inv) hpost.sync hpost.lvl_eq hpost.te_le
    (k6BtPreserved_of_kitten hpost.pres) (k6TailEq_of_kitten hpost.tail) hpost.kept
    hpost.below_kept (by rwa [k6Mem_eq_kittenMem])

theorem kitten_propagate_shim (Γ : Env) :
    ∀ args m Q X, step13K6PropagateSpec args m Q X →
      Func.wp Γ kitten_propagate_body args m Q X := by
  rintro ⟨kPtr, ⟨⟩⟩ m Q X ⟨E, P, ks, R, hinv, hmv, hsync, hm, hQ⟩
  refine Proofs.Kitten.kitten_propagate_wp Γ (kPtr, ()) m Q X
    ⟨toKittenSub E, P, toKittenState ks, R,
      ⟨k6Sub_valid E, k6Inv_iff.mp hinv, hmv, hsync⟩,
      k6Mem_eq_kittenMem E kPtr ks ▸ hm, fun confl ks' m' hpost hm' => ?_⟩
  exact hQ confl (ofKittenState ks') m'
    (k6Inv_iff.mpr hpost.inv) hpost.sync (k6PropPreserved_of_kitten hpost.pres)
    (k6TailEq_of_kitten hpost.tail) hpost.te_ge hpost.old_trl hpost.new_trl
    hpost.no_confl hpost.confl_ok (by rwa [k6Mem_eq_kittenMem])

theorem kitten_analyze_clause_shim (Γ : Env) :
    ∀ args m Q X, step13K6AnaClauseSpec args m Q X →
      Func.wp Γ kitten_analyze_clause_body args m Q X := by
  rintro ⟨kPtr, cid, skip_v, ⟨⟩⟩ m Q X
    ⟨E, P, ks, idx, R, hana, hcid, hdec, hlits, hskip, hm, hQ⟩
  refine Proofs.Kitten.kitten_analyze_clause_wp Γ (kPtr, cid, skip_v, ()) m Q X
    ⟨toKittenSub E, P, toKittenState ks, idx, R,
      ⟨k6Sub_valid E, k6AnaInv_iff.mp hana, hcid, hdec, hlits, hskip⟩,
      k6Mem_eq_kittenMem E kPtr ks ▸ hm, fun ks' m' hpost hm' => ?_⟩
  exact hQ (ofKittenState ks') m'
    (k6AnaInv_iff.mpr hpost.anaInv) (k6AnaPreserved_of_kitten hpost.pres)
    (k6TailEq_of_kitten hpost.tail) hpost.entails hpost.flags_mono
    (by rwa [k6Mem_eq_kittenMem])

theorem kitten_flip_literal_shim (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" m6MaxVSpec)
    (hAddTicks : Γ.Has "kitten_add_ticks" k6AddTicksSpec) :
    ∀ args m Q X, step13K6FlipSpec args m Q X →
      Func.wp Γ kitten_flip_literal_body args m Q X := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨c, s, P, L, R, hh, hlen, hL_len, hL_mv, hinv, hlit, hm, hQ⟩
  rcases hh with rfl
  have hscr_ge : k6MinScr ≤ c.scratch_cap :=
    k6MinScr_of_k6MaxV_pos (by rw [← hL_mv]; have := L.hmaxV.1; omega)
  have hk := kittenHdrOk_of_fullCfg hlen hscr_ge
  let h := LegacyBridge.toFullHdr c s
  have hscr_lt : c.scratch_cap < 2 ^ 64 := by
    have : dimacsBound < 2 ^ 64 := by unfold dimacsBound; decide
    exact Nat.lt_trans c.hscr this
  have hcap_eq : h.scratch_cap.toNat = c.scratch_cap := by
    change (BitVec.ofNat 64 c.scratch_cap).toNat = c.scratch_cap; bv_omega
  have hL_eq : L = k6LayoutOfCap c.scratch_cap hscr_ge c.hscr :=
    (k6LayoutOfCap_eq hL_len hL_mv hscr_ge c.hscr).symm
  have hL_toK : toKittenLayout L = Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat := by
    rw [hL_eq, hcap_eq]; exact toKittenLayout_ofCap hscr_ge c.hscr
  have hinv_k : Spec.Kitten.KittenInv (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) P
      (Spec.Kitten.kittenStateOfScratch (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat)
        s.scratch.scratch_buf) := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact k6Inv_iff.mp hinv
  have hlit_k : lit.toNat < 2 * (Spec.Kitten.kittenStateOfScratch
      (Spec.Kitten.kittenLayoutOfCap h.scratch_cap.toNat) s.scratch.scratch_buf).nv.toNat := by
    rw [← hL_toK, ← toKittenState_ofScratch]; exact hlit
  have hm_k : (Eq (h.At c.hdr) ⋆ array (t := i32) h.scratch_buf s.scratch.scratch_buf ⋆
      (fullArrsNoScr c s ⋆ R)) m := by
    rw [LegacyBridge.fullMem_eq_hdr c s, fullArrs_split_scr c s] at hm
    exact sep_cast hm (by ac_rfl)
  refine Proofs.Kitten.kitten_flip_literal_wp Γ
    (hMaxV.of_le kittenMaxVarsSpec_le_m6) (hAddTicks.of_le kittenAddTicksSpec_le_k6)
    (c.hdr, lit, ()) m Q X ⟨P, h, c.avail, Spec.Kitten.kittenMaxVars c.scratch_cap,
      s.scratch.scratch_buf, fullArrsNoScr c s ⋆ R,
      ⟨hk, hlen.scratch_ok.scratch_buf_len.trans hcap_eq.symm, hinv_k, hlit_k⟩,
      hm_k, fun ok scr' m' hpost hm' => ?_⟩
  let s' : FullState := { s with scratch := { s.scratch with scratch_buf := scr' } }
  have hscr'_len : scr'.length = c.scratch_cap := hpost.scr_len.trans hcap_eq
  have hlen' : s'.LengthsOk c := lengthsOk_upd_scr hlen hscr'_len
  have hpre : ∀ i < L.k6Base, scr'[i]? = s.scratch.scratch_buf[i]? := fun i hi => by
    apply hpost.prefix_eq i; rw [← hL_toK]; exact hi
  have hinv' : K6Inv L P (k6StateOfScratch L scr') := by
    apply k6Inv_iff.mpr; rw [toKittenState_ofScratch, hL_toK]; exact hpost.inv
  have hnv' : (k6StateOfScratch L scr').nv = (k6StateOfScratch L s.scratch.scratch_buf).nv := by
    change (toKittenState (k6StateOfScratch L scr')).nv =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nv
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nv_eq
  have htail' : K6TailEq L (k6StateOfScratch L s.scratch.scratch_buf)
      (k6StateOfScratch L scr') := by
    have ht := hpost.tail_eq; rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
      at ht
    exact ht
  have hna' : (k6StateOfScratch L scr').nassump =
      (k6StateOfScratch L s.scratch.scratch_buf).nassump := by
    change (toKittenState (k6StateOfScratch L scr')).nassump =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).nassump
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.nassump_eq
  have hass' : k6AssumpLitsS L scr' = k6AssumpLitsS L s.scratch.scratch_buf := by
    have ha := hpost.assump_eq; rw [← hL_toK, ← toKittenState_ofScratch, ← toKittenState_ofScratch]
      at ha
    exact ha
  have hneq' : (k6StateOfScratch L scr').neq = (k6StateOfScratch L s.scratch.scratch_buf).neq := by
    change (toKittenState (k6StateOfScratch L scr')).neq =
      (toKittenState (k6StateOfScratch L s.scratch.scratch_buf)).neq
    rw [toKittenState_ofScratch, toKittenState_ofScratch, hL_toK]; exact hpost.neq_eq
  have hm_out : (FullMem c s' ⋆ R) m' := by
    rw [LegacyBridge.fullMem_eq_hdr c s', fullArrs_split_scr c s']
    exact sep_cast hm' (by ac_rfl)
  exact hQ ok scr' m' hlen' hpre hinv' hnv' htail' hna' hass' hneq' hm_out

end LeanQbe.T.Examples.Kissat.Proof.Kitten
end
