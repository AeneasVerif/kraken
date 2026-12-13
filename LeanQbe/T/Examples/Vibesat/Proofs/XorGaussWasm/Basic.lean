/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Vibesat.Proofs.Lib.XorF2
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs

/-!
# Shared Pure, Byte-Memory & `SearchPrepMem` Framing Helpers (`Proofs.XorGaussWasm.Basic`)

Provides:
1. Pure GF(2) soundness bridges (`entailsClause_filter_vals_false`, `xorVarsSound_of_gotMask`,
   `xorVarsSound_of_mrkToggle`, `xorVarsSound_of_mrkClear`, `litToLiteral_xor_one`).
2. Unaligned `u8`/`u16`/`u32` load, store, and splice lemmas over `wasmMemBytes` (`bytes`).
3. `XgHdrInv` projections (`ArenaOk`, `WatchHdrBounds`, `WatchArenaBounds`, `WatchLevel0ValsSound`),
   `SearchPrepMem` mark updates, and read-only framed adapters for `kissat_arena_next`,
   `kissat_has_binary`, and `kissat_has_ternary` (`0` `Proof.*`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open Kraken.Bedrock2.Test

/-! ## 1. Pure GF(2) Soundness Bridges -/

fc_unfold SearchPrepMem

public theorem two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by wnf_omega

public theorem two_mul_add_one_xor_one (v : Nat) : (2 * v + 1) ^^^ 1 = 2 * v := by wnf_omega

private theorem litToLiteral_xor_one {l : Nat} :
    litToLiteral (l ^^^ 1) = (litVar l, !(litToLiteral l).2) := by
  unfold litToLiteral litVar litSign
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by wnf_omega
  have hmod : (l ^^^ 1) % 2 = 1 - l % 2 := by wnf_omega
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [hdiv, hmod, h]

/-- Filtering level-0 falsified literals (`vals[l] = 0xFF`) from an entailed arena clause
leaves an entailed subclause `kept`. -/
public theorem entailsClause_filter_vals_false {F_cur : List (List Nat)} {F0 : CNF Nat}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hl0 : h.cur_level = 0#64) {lits kept : List Nat}
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause lits))
    (hkept : ∀ l ∈ lits, l < 2 * h.cur_vars.toNat ∧
      ((vs.values[l]?.getD 0#8 = 0xFF#8) ∨ l ∈ kept)) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause kept) := by
  refine entails_of_mem_or_false hent fun l hl => ?_
  rcases hkept l hl with ⟨hlt, hfl | hk⟩
  · right
    have hlt_neg : l ^^^ 1 < 2 * h.cur_vars.toNat := by wnf_omega
    have htrue : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw.vals_neg_iff l hlt).mp hfl
    have hlv := hw.vals_lvl_le (l ^^^ 1) hlt_neg htrue
    have hcl0 : h.cur_level.toNat = 0 := by rw [hl0]; rfl
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by omega
    have hs := hw.vals_level0_sound (l ^^^ 1) hlt_neg htrue hlvl0
    simpa [litNeg] using hs
  · exact Or.inl hk

/-- Parity of `swarPopcnt32` on `m < 32` equals `maskParity 5 m`. -/
public theorem swarPopcnt32_and1_eq_maskParity5 (m : Fin 32) :
    ((swarPopcnt32 (BitVec.ofNat 32 m.1) &&& 1#32) == 1#32) = maskParity 5 m.1 := by
  revert m; decide

private theorem vgExpectedMask_eq_parityMask {k : Nat} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    {rhs : BitVec 8} (hr : rhs.toNat ≤ 1) :
    vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat) =
      parityMask k (rhs != 1#8) := by
  have hr_eq : (rhs != 1#8) = decide (rhs.toNat = 0) := by
    have hr01 : rhs = 0#8 ∨ rhs = 1#8 := by wnf_omega
    rcases hr01 with rfl | rfl <;> rfl
  rw [hr_eq]
  have hdec : ∀ (k0 : Fin 3) (r0 : Fin 2),
      vgExpectedMask (BitVec.ofNat 32 (k0.1 + 3)) (BitVec.ofNat 32 r0.1) =
        parityMask (k0.1 + 3) (decide (r0.1 = 0)) := by decide
  have := hdec ⟨k - 3, by omega⟩ ⟨rhs.toNat, by omega⟩
  simpa [Nat.sub_add_cancel hk3] using this

/-- Any verified `kind ∈ {2, 3}` base row whose `got_mask` contains `vgExpectedMask k rhs`
satisfies `XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8)`. -/
public theorem xorVarsSound_of_gotMask {F_cur : List (List Nat)} {k : Nat} (hk2 : 2 ≤ k)
    (hk5 : k ≤ 5) {vs : List Nat} (hlen : vs.length = k) {rhs : BitVec 8} (hr : rhs.toNat ≤ 1)
    {gm : BitVec 32}
    (hgm : (gm &&& vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat)) =
      vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat))
    (hsnd : ∀ midx < 2 ^ k, gm.getLsbD midx = true →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorMaskClause vs midx))) :
    XorVarsSound (cnfOfClauses F_cur) vs (rhs == 1#8) := by
  have hbit : ∀ m < 2 ^ k,
      (vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat)).getLsbD m = true →
      gm.getLsbD m = true := by
    intro m _ hm
    have heq : (gm &&& vgExpectedMask (BitVec.ofNat 32 k)
        (BitVec.ofNat 32 rhs.toNat)).getLsbD m = true := by
      rw [hgm]; exact hm
    rw [BitVec.getLsbD_and] at heq
    exact (Bool.and_eq_true _ _ |>.mp heq).1
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    match vs, hlen with
    | [v0, v1], _ =>
      have hr01 : rhs = 0#8 ∨ rhs = 1#8 := by wnf_omega
      rcases hr01 with rfl | rfl
      · have hx1 : xorMaskClause [v0, v1] 1 = [2 * v0 + 1, 2 * v1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hx2 : xorMaskClause [v0, v1] 2 = [2 * v0, 2 * v1 + 1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hc1 := hsnd 1 (by decide) (hbit 1 (by decide) (by decide))
        have hc2 := hsnd 2 (by decide) (hbit 2 (by decide) (by decide))
        rw [hx1] at hc1; rw [hx2] at hc2
        have hb := xorVarsSound_of_binPair hc1 (by
          simpa [litNeg, two_mul_xor_one, two_mul_add_one_xor_one] using hc2)
        simpa [litVar, litSign, show (2 * v0 + 1) / 2 = v0 by omega] using hb
      · have hx0 : xorMaskClause [v0, v1] 0 = [2 * v0, 2 * v1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hx3 : xorMaskClause [v0, v1] 3 = [2 * v0 + 1, 2 * v1 + 1] := by
          simp [xorMaskClause, mkLit, List.range_succ]
        have hc0 := hsnd 0 (by decide) (hbit 0 (by decide) (by decide))
        have hc3 := hsnd 3 (by decide) (hbit 3 (by decide) (by decide))
        rw [hx0] at hc0; rw [hx3] at hc3
        have hb := xorVarsSound_of_binPair hc0 (by
          simpa [litNeg, two_mul_xor_one] using hc3)
        simpa [litVar, litSign, show (2 * v0 + 1) / 2 = v0 by omega] using hb
  · have hk3 : 3 ≤ k := by omega
    have hpm : gm &&& parityMask vs.length (rhs != 1#8) = parityMask vs.length (rhs != 1#8) := by
      rw [hlen, ← vgExpectedMask_eq_parityMask hk3 hk5 hr]
      exact hgm
    have hxs := xorVarsSound_of_parityMask (F := cnfOfClauses F_cur) (vs := vs) (seen := gm)
      (p := (rhs != 1#8)) (by omega) (by omega) hpm (fun m hm => hsnd m (hlen ▸ hm))
    simpa [bne] using hxs

/-- Functional XOR-sum of all variables `< mv` currently marked `mrk[v] = 1#8` under `α`. -/
@[expose] public def xorMrkSum (mrk : List (BitVec 8)) (α : Nat → Bool) (mv : Nat) : Bool :=
  (List.range mv).foldl
    (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) false

private theorem foldl_xor_shift (init : Bool) (xs : List Nat) (f : Bool → Nat → Bool)
    (hstep : ∀ b x, f b x = (b != f false x)) :
    xs.foldl f init = (init != xs.foldl f false) := by
  induction xs generalizing init with
  | nil => cases init <;> rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f init x), ih (f false x), hstep init x, Bool.bne_assoc]

public theorem xorMrkSum_zero {mrk : List (BitVec 8)} (α : Nat → Bool) {mv : Nat}
    (hz : ∀ v < mv, mrk[v]?.getD 0#8 = 0#8) : xorMrkSum mrk α mv = false := by
  unfold xorMrkSum
  suffices h : ∀ (xs : List Nat) (acc : Bool), (∀ v ∈ xs, mrk[v]?.getD 0#8 = 0#8) →
      xs.foldl (fun a v => if mrk[v]?.getD 0#8 = 1#8 then a != α v else a) acc = acc from
    h _ false fun v hv => hz v (List.mem_range.mp hv)
  intro xs acc hxs
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := hxs x List.mem_cons_self
    simp only [hx, show (0#8 = 1#8) ↔ False by decide, ↓reduceIte]
    exact ih acc fun v hv => hxs v (List.mem_cons_of_mem _ hv)

private theorem foldl_mrk_toggle_aux (mrk : List (BitVec 8)) (α : Nat → Bool)
    {bv : Nat} (hbv : bv < mrk.length) (hd : mrk[bv] = 0#8 ∨ mrk[bv] = 1#8) :
    ∀ xs : List Nat, xs.Nodup →
      let mrk' := mrk.set bv (mrk[bv] ^^^ 1#8)
      xs.foldl (fun a v => if mrk'[v]?.getD 0#8 = 1#8 then a != α v else a) false =
        ((xs.foldl (fun a v => if mrk[v]?.getD 0#8 = 1#8 then a != α v else a) false) !=
          (decide (bv ∈ xs) && α bv)) := by
  intro xs hnd mrk'
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [foldl_xor_shift (if mrk'[x]?.getD 0#8 = 1#8 then false != α x else false) xs _
        (fun b v => by by_cases h : mrk'[v]?.getD 0#8 = 1#8 <;> simp [h]),
      foldl_xor_shift (if mrk[x]?.getD 0#8 = 1#8 then false != α x else false) xs _
        (fun b v => by by_cases h : mrk[v]?.getD 0#8 = 1#8 <;> simp [h]),
      ih hnd.2]
    by_cases hbx : bv = x
    · subst hbx
      have hnot : bv ∉ xs := hnd.1
      have hget : mrk'[bv]?.getD 0#8 = 1#8 ↔ mrk[bv]?.getD 0#8 ≠ 1#8 := by
        have hm0 : mrk[bv]?.getD 0#8 = mrk[bv] := by
          rw [List.getElem?_eq_getElem hbv, Option.getD_some]
        have hm1 : mrk'[bv]?.getD 0#8 = mrk[bv] ^^^ 1#8 := by simp [mrk', hbv]
        rw [hm0, hm1]
        rcases hd with h0 | h0 <;> simp [h0]
      simp only [List.mem_cons, true_or, decide_true, Bool.true_and, hnot, decide_false,
        Bool.false_and, Bool.bne_false]
      by_cases h1 : mrk[bv]?.getD 0#8 = 1#8
      · have hn : ¬ mrk'[bv]?.getD 0#8 = 1#8 := by rw [hget]; exact fun c => c h1
        simp only [h1, hn, ↓reduceIte]
        cases α bv <;> cases xs.foldl _ false <;> rfl
      · have hp : mrk'[bv]?.getD 0#8 = 1#8 := hget.mpr h1
        simp only [h1, hp, ↓reduceIte]
        cases α bv <;> cases xs.foldl _ false <;> rfl
    · have hne : mrk'[x]?.getD 0#8 = mrk[x]?.getD 0#8 := by
        simp [mrk', List.getElem?_set_ne hbx]
      simp only [hne, List.mem_cons, hbx, false_or]
      cases (if mrk[x]?.getD 0#8 = 1#8 then false != α x else false) <;>
        cases (decide (bv ∈ xs) && α bv) <;> cases xs.foldl _ false <;> rfl

private theorem xorMrkSum_toggle {mrk : List (BitVec 8)} (α : Nat → Bool) {mv bv : Nat}
    (hmv : mv ≤ mrk.length) (hbv : bv < mv)
    (hd : mrk[bv]'(by omega) = 0#8 ∨ mrk[bv]'(by omega) = 1#8) :
    xorMrkSum (mrk.set bv ((mrk[bv]'(by omega)) ^^^ 1#8)) α mv =
      (xorMrkSum mrk α mv != α bv) := by
  unfold xorMrkSum
  have h := foldl_mrk_toggle_aux mrk α (by omega) hd (List.range mv) List.nodup_range
  simpa [List.mem_range, hbv] using h

/-- Toggling all variables of an F2-sound source row `srcVars` (`< mv`) into `mrk` and XORing
`srcRhs` into `accRhs` preserves `xorMrkSum mrk α mv = (accRhs == 1#8)`. -/
public theorem xorVarsSound_of_mrkToggle {F_cur : List (List Nat)} {mv : Nat}
    {srcVars : List Nat} {srcRhs : BitVec 8}
    (hsrc_rhs : srcRhs.toNat ≤ 1)
    (hsnd : XorVarsSound (cnfOfClauses F_cur) srcVars (srcRhs == 1#8))
    (hsrc_lt : ∀ v ∈ srcVars, v < mv) :
    ∀ (mrk : List (BitVec 8)) (accRhs : BitVec 8),
      accRhs.toNat ≤ 1 →
      mrk.length ≥ mv →
      (∀ v < mv, mrk[v]?.getD 0#8 = 0#8 ∨ mrk[v]?.getD 0#8 = 1#8) →
      (∀ α, (cnfOfClauses F_cur).Sat α → xorMrkSum mrk α mv = (accRhs == 1#8)) →
      let mrk' := srcVars.foldl (fun m v =>
        if h : v < m.length then m.set v (m[v] ^^^ 1#8) else m) mrk
      mrk'.length = mrk.length ∧
      (accRhs ^^^ srcRhs).toNat ≤ 1 ∧
      (∀ v < mv, mrk'[v]?.getD 0#8 = 0#8 ∨ mrk'[v]?.getD 0#8 = 1#8) ∧
      (∀ α, (cnfOfClauses F_cur).Sat α →
        xorMrkSum mrk' α mv = ((accRhs ^^^ srcRhs) == 1#8)) := by
  have fold_step : ∀ (xs : List Nat) (m0 : List (BitVec 8)),
      m0.length ≥ mv →
      (∀ v ∈ xs, v < mv) →
      (∀ v < mv, m0[v]?.getD 0#8 = 0#8 ∨ m0[v]?.getD 0#8 = 1#8) →
      let m1 := xs.foldl (fun m v => if h : v < m.length then m.set v (m[v] ^^^ 1#8) else m) m0
      m1.length = m0.length ∧
      (∀ v < mv, m1[v]?.getD 0#8 = 0#8 ∨ m1[v]?.getD 0#8 = 1#8) ∧
      (∀ α, xorMrkSum m1 α mv = (xorMrkSum m0 α mv != xorEvalVars α xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro m0 hlen _ hdom
      refine ⟨rfl, hdom, fun α => ?_⟩
      simp [xorEvalVars_nil]
    | cons v vs ih =>
      intro m0 hlen hlt hdom
      have hv_lt : v < mv := hlt v List.mem_cons_self
      have hvl : v < m0.length := by omega
      have hdv : m0[v] = 0#8 ∨ m0[v] = 1#8 := by
        simpa [List.getElem?_eq_getElem hvl] using hdom v hv_lt
      let mMid := m0.set v (m0[v] ^^^ 1#8)
      have hmMid :
          (if h : v < m0.length then m0.set v (m0[v] ^^^ 1#8) else m0) = mMid := by
        simp [hvl, mMid]
      have hmMid_len : mMid.length = m0.length := List.length_set
      have hmMid_dom : ∀ u < mv, mMid[u]?.getD 0#8 = 0#8 ∨ mMid[u]?.getD 0#8 = 1#8 := by
        intro u hu
        by_cases huv : u = v
        · subst huv
          simp only [mMid, List.getElem?_set_self hvl, Option.getD_some]
          rcases hdv with h0 | h0 <;> simp [h0]
        · rw [show mMid[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm huv)]
          exact hdom u hu
      obtain ⟨hl1, hd1, hx1⟩ :=
        ih mMid (by omega) (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hmMid_dom
      refine ⟨?_, ?_, ?_⟩
      · simpa only [List.foldl_cons, hmMid] using hl1.trans hmMid_len
      · simpa only [List.foldl_cons, hmMid] using hd1
      · intro α
        have hx := hx1 α
        have ht := xorMrkSum_toggle α (by omega : mv ≤ m0.length) hv_lt hdv
        rw [List.foldl_cons, hmMid, hx, ht, xorEvalVars_cons]
        cases xorMrkSum m0 α mv <;> cases α v <;> cases xorEvalVars α vs <;> rfl
  intro mrk accRhs hacc hlen hdom hinv
  obtain ⟨hl, hd, hsum⟩ := fold_step srcVars mrk hlen hsrc_lt hdom
  have ha01 : accRhs = 0#8 ∨ accRhs = 1#8 := by wnf_omega
  have hs01 : srcRhs = 0#8 ∨ srcRhs = 1#8 := by wnf_omega
  have hxor_le : (accRhs ^^^ srcRhs).toNat ≤ 1 := by
    rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> decide
  refine ⟨hl, hxor_le, hd, fun α hα => ?_⟩
  rw [hsum α, hinv α hα, hsnd α hα]
  rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> rfl

/-- Clearing all distinct output variables `ovs` from `mrk` until `mrk'` is identically `0` on
`0 ..< mv` proves `XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8)`. -/
private theorem xorVarsSound_of_mrkClear {F_cur : List (List Nat)} {mv : Nat}
    {ovs : List Nat} {rhs : BitVec 8}
    (hnd : ovs.Nodup) (hlt : ∀ v ∈ ovs, v < mv)
    (mrk : List (BitVec 8)) (hlen : mv ≤ mrk.length)
    (hdom : ∀ v < mv, mrk[v]?.getD 0#8 = 0#8 ∨ mrk[v]?.getD 0#8 = 1#8)
    (hinv : ∀ α, (cnfOfClauses F_cur).Sat α → xorMrkSum mrk α mv = (rhs == 1#8)) :
    ∀ (mrk' : List (BitVec 8)),
      (∀ v < mv, mrk'[v]?.getD 0#8 = 0#8) →
      (∀ v < mv, v ∉ ovs → mrk'[v]? = mrk[v]?) →
      (∀ v ∈ ovs, mrk[v]?.getD 0#8 = 1#8) →
      XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8) := by
  have hclear : ∀ (xs : List Nat) (m0 : List (BitVec 8)),
      xs.Nodup → (∀ v ∈ xs, v < mv) → mv ≤ m0.length →
      (∀ v < mv, m0[v]?.getD 0#8 = 0#8 ∨ m0[v]?.getD 0#8 = 1#8) →
      (∀ v ∈ xs, m0[v]?.getD 0#8 = 1#8) →
      (∀ v < mv, m0[v]?.getD 0#8 = 1#8 → v ∈ xs) →
      ∀ α, xorMrkSum m0 α mv = xorEvalVars α xs := by
    intro xs
    induction xs with
    | nil =>
      intro m0 _ _ _ hdm _ hz α
      rw [xorEvalVars_nil]
      refine xorMrkSum_zero α fun v hv => ?_
      rcases hdm v hv with h0 | h1
      · exact h0
      · exact False.elim (List.not_mem_nil (hz v hv h1))
    | cons v vs ih =>
      intro m0 hnd' hlt' hlen' hdom' hall hz' α
      rw [List.nodup_cons] at hnd'
      have hv_lt : v < mv := hlt' v List.mem_cons_self
      have hvl : v < m0.length := by omega
      have hm0v : m0[v] = 1#8 := by
        simpa [List.getElem?_eq_getElem hvl] using hall v List.mem_cons_self
      let m1 := m0.set v 0#8
      have hm1_toggle : xorMrkSum m1 α mv = (xorMrkSum m0 α mv != α v) := by
        have hdv : m0[v] = 0#8 ∨ m0[v] = 1#8 := Or.inr hm0v
        have := xorMrkSum_toggle α (by omega : mv ≤ m0.length) hv_lt hdv
        simpa [m1, hm0v] using this
      have hm1_dom : ∀ u < mv, m1[u]?.getD 0#8 = 0#8 ∨ m1[u]?.getD 0#8 = 1#8 := by
        intro u hu
        by_cases huv : u = v
        · subst huv; simp [m1, hvl]
        · rw [show m1[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm huv)]; exact hdom' u hu
      have hm1_all : ∀ u ∈ vs, m1[u]?.getD 0#8 = 1#8 := by
        intro u hu
        have hne : u ≠ v := fun h => hnd'.1 (h ▸ hu)
        rw [show m1[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm hne)]
        exact hall u (List.mem_cons_of_mem _ hu)
      have hm1_z : ∀ u < mv, m1[u]?.getD 0#8 = 1#8 → u ∈ vs := by
        intro u hu h1
        by_cases huv : u = v
        · subst huv; simp [m1, hvl] at h1
        · rw [show m1[u]? = m0[u]? from List.getElem?_set_ne (Ne.symm huv)] at h1
          rcases List.mem_cons.mp (hz' u hu h1) with rfl | hmem
          · exact False.elim (huv rfl)
          · exact hmem
      have hih := ih m1 hnd'.2 (fun u hu => hlt' u (List.mem_cons_of_mem _ hu))
        (by simpa [m1] using hlen') hm1_dom hm1_all hm1_z α
      rw [xorEvalVars_cons, ← hih, hm1_toggle]
      cases xorMrkSum m0 α mv <;> cases α v <;> rfl
  intro mrk' hmrk0 hpres hall' α hα
  have hz' : ∀ v < mv, mrk[v]?.getD 0#8 = 1#8 → v ∈ ovs := by
    intro v hv h1
    by_cases hmem : v ∈ ovs
    · exact hmem
    · have hp := hpres v hv hmem
      have hz0 := hmrk0 v hv
      rw [hp, h1] at hz0
      cases hz0
  rw [← hinv α hα]
  exact (hclear ovs mrk hnd hlt hlen hdom hall' hz' α).symm

/-! ## 2. Unaligned Byte-Memory Rules (`wasmMemBytes`) -/

private theorem bytes_split3_gen {base : BitVec 64} {bs : List UInt8} {off len : Nat}
    (hoff : off + len ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes base bs =
      (Eq (((bs.drop off).take len).At (base + BitVec.ofNat 64 off)) ⋆
        (Eq ((bs.take off).At base) ⋆
          Eq ((bs.drop (off + len)).At (base + BitVec.ofNat 64 (off + len))))) := by
  have hsplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hl2 : ((bs.drop off).take len).length = len :=
    List.length_take_of_le (by simp only [List.length_drop]; omega)
  have hl3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  change Eq (bs.At base) = _
  conv => lhs; rw [hsplit]
  rw [eq_append_At base (bs.take off) _ (by simp only [List.length_append, hl1, hl2, hl3]; omega),
    hl1, eq_append_At (base + BitVec.ofNat 64 off) _ _ (by simp only [hl2, hl3]; omega),
    hl2, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

private theorem bytes_replace3_gen {base : BitVec 64} {bs ys : List UInt8} {off len : Nat}
    (hoff : off + len ≤ bs.length) (hy : ys.length = len) (hlen : bs.length ≤ 2 ^ 64) :
    bytes base (bs.take off ++ ys ++ bs.drop (off + len)) =
      (Eq (ys.At (base + BitVec.ofNat 64 off)) ⋆
        (Eq ((bs.take off).At base) ⋆
          Eq ((bs.drop (off + len)).At (base + BitVec.ofNat 64 (off + len))))) := by
  have hl1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hl3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  change Eq ((bs.take off ++ ys ++ bs.drop (off + len)).At base) = _
  rw [List.append_assoc,
    eq_append_At base (bs.take off) _ (by simp only [List.length_append, hl1, hy, hl3]; omega),
    hl1, eq_append_At (base + BitVec.ofNat 64 off) _ _ (by simp only [hy, hl3]; omega),
    hy, BitVec.add_assoc, ← BitVec.ofNat_add]
  sep_perm

private theorem ofBytes_one_uint8 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = BitVec.ofNat 8 b.toNat := by
  have hb : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
  rw [hb]; apply BitVec.eq_of_toNat_eq
  have := b.toNat_lt; simp

private theorem toBytes_one_bv8 (v : BitVec 8) :
    Int.toBytes 1 (v.toNat : Int) = [UInt8.ofBitVec v] := by
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 256 := v.isLt
  simp [Nat.toUInt8]; omega

private theorem toBytes_one_uint8 (b : UInt8) :
    Int.toBytes 1 (b.toNat : Int) = [b] := by
  have hb : [b] = [UInt8.ofBitVec b.toBitVec] := rfl
  rw [hb, ← toBytes_one_bv8 b.toBitVec]
  simp

private theorem loadVal_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    loadVal m i8 (base + off) = some (BitVec.ofNat 8 (bs[off.toNat]'(by omega)).toNat) := by
  have h1 : (bs.drop off.toNat).take 1 = [bs[off.toNat]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hm' : (Eq ([bs[off.toNat]'(by omega)].At (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) m := by
    rw [bytes_split3_gen (len := 1) hoff hlen, h1] at hm
    framecalc
  have hld := Mem.loadInt_sep _ (base + BitVec.ofNat 64 off.toNat) 1 _ m hm'
    (by simp) (by decide)
  rw [BitVec.ofNat_toNat] at hld
  change m.loadInt (base + off) i8.bytes = some (Int.ofBytes [bs[off.toNat]'(by omega)]) at hld
  simp only [loadVal, hld, Option.bind_some, i8, ofBits, ofBytes_one_uint8]

public theorem store_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat + 1 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    storeOk m i8 (base + off) ∧
      (bytes base (bs.take off.toNat ++ [UInt8.ofBitVec v] ++ bs.drop (off.toNat + 1)) ⋆ R)
        (storeMem m i8 (base + off) v) := by
  have h1 : (bs.drop off.toNat).take 1 = [bs[off.toNat]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hm' : (Eq ((Int.toBytes 1 ((bs[off.toNat]'(by omega)).toNat : Int)).At
        (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) m := by
    rw [bytes_split3_gen (len := 1) hoff hlen, h1] at hm
    rw [toBytes_one_uint8]
    framecalc
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := 8) v rfl (by decide) hm'
  have hto : Int.toBytes (Ty.bits 8).bytes (v.toNat : Int) = [UInt8.ofBitVec v] :=
    toBytes_one_bv8 v
  rw [hto] at hst
  have hrep : (Eq ([UInt8.ofBitVec v].At (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) =
      (bytes base (bs.take off.toNat ++ [UInt8.ofBitVec v] ++ bs.drop (off.toNat + 1)) ⋆ R) := by
    rw [bytes_replace3_gen (len := 1) hoff (by simp) hlen]
    sep_perm
  refine ⟨by simpa [BitVec.ofNat_toNat] using hok, ?_⟩
  rw [← hrep]
  simpa [BitVec.ofNat_toNat] using hst

private theorem u16_or_shl_eq (b0 b1 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    (BitVec.ofNat 16 b0 ||| (BitVec.ofNat 16 b1 <<< 8)).setWidth 32 =
      BitVec.ofNat 32 (b0 + 256 * b1) := by
  wnf_omega

private theorem u32_or_shl_eq (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) :
    (BitVec.ofNat 32 b0 ||| (BitVec.ofNat 32 b1 <<< 8) |||
      (BitVec.ofNat 32 b2 <<< 16) ||| (BitVec.ofNat 32 b3 <<< 24)) =
      BitVec.ofNat 32 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) := by
  wnf_omega

private theorem rdU16At_eq_or {wmem : List UInt8} {off : Nat} (hoff : off + 2 ≤ wmem.length) :
    (BitVec.ofNat 16 (wmem[off]'(by omega)).toNat |||
      (BitVec.ofNat 16 (wmem[off + 1]'(by omega)).toNat <<< 8)).setWidth 32 =
    rdU16At wmem off := by
  unfold rdU16At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some]
  exact u16_or_shl_eq _ _ (wmem[off]'(by omega)).toNat_lt (wmem[off + 1]'(by omega)).toNat_lt

private theorem rdU32At_eq_or {wmem : List UInt8} {off : Nat} (hoff : off + 4 ≤ wmem.length) :
    (BitVec.ofNat 32 (wmem[off]'(by omega)).toNat |||
      (BitVec.ofNat 32 (wmem[off + 1]'(by omega)).toNat <<< 8) |||
      (BitVec.ofNat 32 (wmem[off + 2]'(by omega)).toNat <<< 16) |||
      (BitVec.ofNat 32 (wmem[off + 3]'(by omega)).toNat <<< 24)) = rdU32At wmem off := by
  unfold rdU32At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, Option.getD_some, Option.getD_some]
  exact u32_or_shl_eq _ _ _ _ (wmem[off]'(by omega)).toNat_lt
    (wmem[off + 1]'(by omega)).toNat_lt (wmem[off + 2]'(by omega)).toNat_lt
    (wmem[off + 3]'(by omega)).toNat_lt

public theorem list_splice_length {bs ys : List UInt8} {off : Nat}
    (hoff : off + ys.length ≤ bs.length) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length)).length = bs.length := by
  simp only [List.length_append, List.length_take_of_le (by omega : off ≤ bs.length),
    List.length_drop]
  omega

public theorem list_splice_getElem? {bs ys : List UInt8} {off j : Nat}
    (hoff : off + ys.length ≤ bs.length) (hj : j < ys.length) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length))[off + j]? = ys[j]? := by
  have hl : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

public theorem list_splice_getElem?_outside {bs ys : List UInt8} {off i : Nat}
    (hoff : off + ys.length ≤ bs.length) (_hi : i < bs.length)
    (hout : i < off ∨ off + ys.length ≤ i) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length))[i]? = bs[i]? := by
  have hl : (bs.take off).length = off := List.length_take_of_le (by omega)
  rcases hout with hlt | hge
  · rw [List.getElem?_append_left (by simp only [List.length_append, hl]; omega),
      List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.append_assoc, List.getElem?_append_right (by omega), hl,
      List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

public theorem list_splice1_eq_set {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    xs.take i ++ [v] ++ xs.drop (i + 1) = xs.set i v := by
  have hl : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  apply List.ext_getElem
  · simp [hl]; omega
  · intro j hj1 hj2
    by_cases hji : j < i
    · rw [List.getElem_append_left (by simp [hl]; omega),
        List.getElem_append_left (by omega), List.getElem_take,
        List.getElem_set_ne (by omega)]
    · by_cases hje : j = i
      · subst hje
        rw [List.getElem_append_left (by simp [hl]),
          List.getElem_append_right (by omega), List.getElem_set_self]
        simp [hl]
      · have hle1 : (xs.take i ++ [v]).length ≤ j := by simp [hl]; omega
        rw [List.getElem_append_right hle1, List.getElem_drop, List.getElem_set_ne (by omega)]
        congr 1; simp [hl]; omega

public theorem rdU8_congr {w1 w2 : List UInt8} {off : Nat} (h : w1[off]? = w2[off]?) :
    rdU8 w1 off = rdU8 w2 off := by
  unfold rdU8; rw [h]

public theorem rdU16At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 2, w1[off + k]? = w2[off + k]?) :
    rdU16At w1 off = rdU16At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU16At rdU8; rw [h0, h 1 (by decide)]

public theorem rdU32At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 4, w1[off + k]? = w2[off + k]?) :
    rdU32At w1 off = rdU32At w2 off := by
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU32At rdU8; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

public theorem rdU8_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off < bound) :
    rdU8 w1 off = rdU8 w2 off :=
  rdU8_congr (h off hoff)

private theorem rdU16At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 2 ≤ bound) :
    rdU16At w1 off = rdU16At w2 off :=
  rdU16At_congr fun _ _ => h _ (by omega)

public theorem rdU32At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 4 ≤ bound) :
    rdU32At w1 off = rdU32At w2 off :=
  rdU32At_congr fun _ _ => h _ (by omega)

@[scoped grind =] public theorem rdU8_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off < w1.length) : rdU8 (w1 ++ w2) off = rdU8 w1 off :=
  rdU8_congr (List.getElem?_append_left h)

@[scoped grind =] public theorem rdU16At_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off + 2 ≤ w1.length) : rdU16At (w1 ++ w2) off = rdU16At w1 off :=
  rdU16At_congr fun _ _ => List.getElem?_append_left (by omega)

@[scoped grind =] public theorem rdU32At_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off + 4 ≤ w1.length) : rdU32At (w1 ++ w2) off = rdU32At w1 off :=
  rdU32At_congr fun _ _ => List.getElem?_append_left (by omega)

@[scoped grind =] private theorem rdU8_set_ne {w : List UInt8} {i off : Nat} {u : UInt8}
    (hne : i ≠ off) : rdU8 (w.set i u) off = rdU8 w off :=
  rdU8_congr (List.getElem?_set_ne hne)

@[scoped grind =] private theorem rdU16At_set_ne {w : List UInt8} {i off : Nat} {u : UInt8}
    (h : i < off ∨ off + 2 ≤ i) : rdU16At (w.set i u) off = rdU16At w off :=
  rdU16At_congr fun _ _ => List.getElem?_set_ne (by omega)

@[scoped grind =] private theorem rdU32At_set_ne {w : List UInt8} {i off : Nat} {u : UInt8}
    (h : i < off ∨ off + 4 ≤ i) : rdU32At (w.set i u) off = rdU32At w off :=
  rdU32At_congr fun _ _ => List.getElem?_set_ne (by omega)

public theorem store_wmem_u8_set {base off : BitVec 64} {bs : List UInt8}
    (v : BitVec 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off.toNat < bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hm : (wasmMemBytes base bs ⋆ R) m) :
    storeOk m i8 (base + off) ∧
      (wasmMemBytes base (bs.set off.toNat (UInt8.ofBitVec v)) ⋆ R)
        (storeMem m i8 (base + off) v) := by
  obtain ⟨hok, hm'⟩ := store_bytes_u8_bv (base := base) (off := off) (bs := bs) (R := R) v
    (by omega) hlen hm
  rw [list_splice1_eq_set bs off.toNat (UInt8.ofBitVec v) hoff] at hm'
  exact ⟨hok, hm'⟩

@[expose] public def wrU32Bytes (wmem : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  List.take off wmem ++
    [UInt8.ofBitVec (BitVec.setWidth 8 v),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))] ++
    List.drop (off + 4) wmem

public theorem wrU32Bytes_length {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    (wrU32Bytes wmem off v).length = wmem.length :=
  list_splice_length (by simpa using hoff)

public theorem wrU32Bytes_getElem?_ne {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) {i : Nat} (hi : i < off ∨ off + 4 ≤ i) :
    (wrU32Bytes wmem off v)[i]? = wmem[i]? := by
  by_cases hil : i < wmem.length
  · exact list_splice_getElem?_outside (by simpa using hoff) hil hi
  · rw [List.getElem?_eq_none (by rw [wrU32Bytes_length hoff]; omega),
      List.getElem?_eq_none (by omega)]

public theorem rdU32At_wrU32Bytes_self {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    rdU32At (wrU32Bytes wmem off v) off = v := by
  let ys : List UInt8 :=
    [UInt8.ofBitVec (BitVec.setWidth 8 v), UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)), UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))]
  have hg (j : Nat) (hj : j < 4) : (wrU32Bytes wmem off v)[off + j]? = ys[j]? :=
    list_splice_getElem? (by simpa [ys] using hoff) (by simpa [ys] using hj)
  have h0 := hg 0 (by decide); simp only [Nat.add_zero] at h0
  unfold rdU32At rdU8
  rw [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  dsimp only [ys, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  wnf_omega

private theorem rdU32At_wrU32Bytes_of_disjoint {wmem : List UInt8} {off j : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) (hdisj : j + 4 ≤ off ∨ off + 4 ≤ j) :
    rdU32At (wrU32Bytes wmem off v) j = rdU32At wmem j :=
  rdU32At_congr fun _ _ => wrU32Bytes_getElem?_ne hoff (by omega)

private theorem dvd_two_pow_of_le {a b : Nat} (h : a ≤ b) : (2 ^ a : Int) ∣ 2 ^ b := by
  exact_mod_cast Nat.pow_dvd_pow 2 h

private theorem u8_ofInt_ediv_eq_ofBitVec (v : BitVec 32) {s : Nat} (hs : s ≤ 24) :
    UInt8.ofNat (v.toInt / (2 ^ s : Int) % 256).toNat =
      UInt8.ofBitVec (BitVec.setWidth 8 (v >>> s)) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 (v.toInt / (2 ^ s : Int) % 256).toNat).toNat =
    (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> s))).toNat
  rw [BitVec.toNat_ofNat, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hmod_lt : (v.toInt / (2 ^ s : Int) % 256).toNat < 256 := by
    have h1 := Int.emod_lt_of_pos (v.toInt / (2 ^ s : Int)) (by decide : (0 : Int) < 256)
    have h2 := Int.emod_nonneg (v.toInt / (2 ^ s : Int)) (by decide : (256 : Int) ≠ 0)
    omega
  rw [Nat.mod_eq_of_lt hmod_lt, show (2 ^ 8 : Nat) = 256 from rfl]
  have hp_ne : ((2 ^ s : Nat) : Int) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have hgoal : v.toInt / ((2 ^ s : Nat) : Int) % 256 =
      (((v.toNat / 2 ^ s % 256 : Nat)) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · rw [← Int.natCast_ediv]; rfl
    · have h32 : ((2 ^ 32 : Nat) : Int) = ((2 ^ (32 - s) : Nat) : Int) * ((2 ^ s : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hsub : ((v.toNat : Int) - ((2 ^ 32 : Nat) : Int)) / ((2 ^ s : Nat) : Int) =
          (v.toNat : Int) / ((2 ^ s : Nat) : Int) - ((2 ^ (32 - s) : Nat) : Int) := by
        rw [h32, Int.sub_mul_ediv_right _ _ hp_ne]
      have hdvd256 : (256 : Int) ∣ ((2 ^ (32 - s) : Nat) : Int) := by
        change ((2 ^ 8 : Nat) : Int) ∣ ((2 ^ (32 - s) : Nat) : Int)
        exact dvd_two_pow_of_le (by omega)
      rw [hsub, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
        have : (v.toNat : Int) / ((2 ^ s : Nat) : Int) - ((2 ^ (32 - s) : Nat) : Int) -
            (v.toNat : Int) / ((2 ^ s : Nat) : Int) = -((2 ^ (32 - s) : Nat) : Int) := by omega
        rw [this]; exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr hdvd256)), ← Int.natCast_ediv]
      rfl
  exact Int.ofNat.inj
    ((Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (256 : Int) ≠ 0))).trans hgoal)

public theorem toBytes4_bv32 (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [UInt8.ofBitVec (BitVec.setWidth 8 v),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))] := by
  have h1 : v.toInt / 256 / 256 = v.toInt / ((2 ^ 16 : Nat) : Int) := by
    rw [Int.ediv_ediv]; simp
  have h2 : v.toInt / 256 / 256 / 256 = v.toInt / ((2 ^ 24 : Nat) : Int) := by
    rw [h1, Int.ediv_ediv]; simp
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using u8_ofInt_ediv_eq_ofBitVec v (s := 0) (by decide)
  · exact u8_ofInt_ediv_eq_ofBitVec v (s := 8) (by decide)
  · rw [h1]; exact u8_ofInt_ediv_eq_ofBitVec v (s := 16) (by decide)
  · rw [h2]; exact u8_ofInt_ediv_eq_ofBitVec v (s := 24) (by decide)

public theorem take_toBytes4_drop_eq_wrU32Bytes {wmem : List UInt8} {off : Nat} (v : BitVec 32) :
    List.take off wmem ++ Int.toBytes 4 v.toInt ++ List.drop (off + 4) wmem =
      wrU32Bytes wmem off v := by
  rw [toBytes4_bv32, wrU32Bytes]

public theorem int_ofBytes_take4_drop_eq_rdU32At {w : List UInt8} {off : Nat}
    (hoff : off + 4 ≤ w.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop off w))) = rdU32At w off := by
  have h4 : (w.drop off).take 4 =
      [w[off]'(by omega), w[off + 1]'(by omega),
       w[off + 2]'(by omega), w[off + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  dsimp only [rdU32At, rdU8]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), h4]
  simp only [Option.getD_some]
  have hof : Int.ofBytes [w[off]'(by omega), w[off + 1]'(by omega),
      w[off + 2]'(by omega), w[off + 3]'(by omega)] =
      ((w[off]'(by omega)).toNat + 256 * (w[off + 1]'(by omega)).toNat +
       65536 * (w[off + 2]'(by omega)).toNat +
       16777216 * (w[off + 3]'(by omega)).toNat : Nat) := by
    simp [Int.ofBytes]; omega
  rw [hof]; apply BitVec.eq_of_toNat_eq
  have := (w[off]'(by omega)).toNat_lt; have := (w[off + 1]'(by omega)).toNat_lt
  have := (w[off + 2]'(by omega)).toNat_lt; have := (w[off + 3]'(by omega)).toNat_lt
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  simp [Nat.mod_eq_of_lt (by omega :
    (w[off]'(by omega)).toNat + 256 * (w[off + 1]'(by omega)).toNat +
    65536 * (w[off + 2]'(by omega)).toNat +
    16777216 * (w[off + 3]'(by omega)).toNat < 2 ^ 32)]
  omega

public theorem got_mask_sound_set {wmem : List UInt8} {baseOff gmOff nBase b0 mask : Nat}
    {F_cur : List (List Nat)}
    (hb0 : b0 < nBase) (hBaseBnd : baseOff + 32 * nBase ≤ gmOff)
    (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hKnd : baseRecKind wmem baseOff b0 = 2 ∨ baseRecKind wmem baseOff b0 = 3)
    (hMaskLt : mask < 2 ^ baseRecK wmem baseOff b0)
    (hPop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hEnt : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask))) :
    GotMaskSound
      (wrU32Bytes wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  let w' := wrU32Bytes wmem (gmOff + 4 * b0)
    (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask))
  have hoff : gmOff + 4 * b0 + 4 ≤ wmem.length := by omega
  have hpre : ∀ i < gmOff, w'[i]? = wmem[i]? := fun _ hi =>
    wrU32Bytes_getElem?_ne hoff (Or.inl (by omega))
  have hbaseRecEq : ∀ b < nBase, baseRecKind w' baseOff b = baseRecKind wmem baseOff b ∧
      baseRecK w' baseOff b = baseRecK wmem baseOff b ∧
      baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := by
    intro b hb
    have : 32 * b + 32 ≤ 32 * nBase := by omega
    exact ⟨by simp only [baseRecKind]; rw [rdU8_eq_of_lt hpre (by omega)],
      by simp only [baseRecK]; rw [rdU8_eq_of_lt hpre (by omega)],
      by simp only [baseRecRhs]; rw [rdU8_eq_of_lt hpre (by omega)]⟩
  have hvarsEq : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecVars w' baseOff b = baseRecVars wmem baseOff b := by
    intro b hb hkb
    have hk5 := hkLe5 b hb hkb
    have : 32 * b + 32 ≤ 32 * nBase := by omega
    have hkeq : (rdU8 w' (baseOff + 32 * b + 1)).toNat =
        (rdU8 wmem (baseOff + 32 * b + 1)).toNat := (hbaseRecEq b hb).2.1
    dsimp only [baseRecVars]; rw [hkeq]
    refine List.map_congr_left fun t ht => ?_
    have : t < baseRecK wmem baseOff b := List.mem_range.mp ht
    exact congrArg BitVec.toNat (rdU32At_eq_of_lt hpre (by omega))
  dsimp only [GotMaskSound]
  intro b hb hkb' midx hmidx hbit
  obtain ⟨hkndE, hkE, hrhsE⟩ := hbaseRecEq b hb
  have hkb : baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 :=
    hkndE ▸ hkb'
  rw [show baseRecK w' baseOff b = baseRecK wmem baseOff b from hkE] at hmidx
  rw [show baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b from hrhsE, hvarsEq b hb hkb]
  by_cases hbe : b = b0
  · subst hbe
    rw [rdU32At_wrU32Bytes_self hoff] at hbit
    have hpow : 2 ^ baseRecK wmem baseOff b ≤ 32 :=
      Nat.pow_le_pow_right (by decide) (hkLe5 b hb hkb)
    have hshl : (1#32 <<< BitVec.ofNat 32 mask).getLsbD midx = decide (midx = mask) := by
      have hdec : ∀ m0 k0 : Fin 32,
          (1#32 <<< BitVec.ofNat 32 m0.1).getLsbD k0.1 = decide (k0.1 = m0.1) := by decide
      exact hdec ⟨mask, by omega⟩ ⟨midx, by omega⟩
    rw [BitVec.getLsbD_or, hshl] at hbit
    cases hme : decide (midx = mask)
    · rw [hme, Bool.or_false] at hbit; exact hSound b hb hkb midx hmidx hbit
    · have hmeq := of_decide_eq_true hme; subst hmeq; exact ⟨hPop, hEnt⟩
  · rw [rdU32At_wrU32Bytes_of_disjoint hoff (by omega)] at hbit
    exact hSound b hb hkb midx hmidx hbit

public theorem wasm_vg_rd32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase off : BitVec 64} {wmem : List UInt8} {m : Mem 64}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hoff : off.toNat + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU32At wmem off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m :=
  wp_call_of_spec _ _ (hRd32 (memBase, off, ()) m _ X
    ⟨wmem, P ⋆ R, hoff, hw64, by framecalc, hk⟩)

public theorem wasm_vg_rd16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase off : BitVec 64} {wmem : List UInt8} {m : Mem 64}
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hoff : off.toNat + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU16At wmem off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd16" (Arg.var memBase, Arg.var off, ()) k) m :=
  wp_call_of_spec _ _ (hRd16 (memBase, off, ()) m _ X
    ⟨wmem, P ⋆ R, hoff, hw64, by framecalc, hk⟩)

public theorem wasm_vg_rd8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase off : BitVec 64} {wmem : List UInt8} {m : Mem 64}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hoff : off.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m :=
  wp_call_of_spec _ _ (hRd8 (memBase, off, ()) m _ X
    ⟨wmem, P ⋆ R, hoff, hw64, by framecalc, hk⟩)

public theorem wasm_vg_popcnt32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {x : BitVec 32} {m : Mem 64}
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (swarPopcnt32 x, ())) m) :
    wp Γ Q X (.call (as := [i32]) "vg_popcnt32" (Arg.var x, ()) k) m :=
  wp_call_of_spec _ _ (hPop (x, ()) m _ X hk)

public theorem prep_vg_rd32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hoff : off.toNat + 4 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU32At wmem off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m :=
  wasm_vg_rd32 hRd32 hoff hw64 (P := SearchPrepMem hp h ext vs) hm hk

public theorem prep_vg_rd16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hoff : off.toNat + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU16At wmem off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd16" (Arg.var memBase, Arg.var off, ()) k) m :=
  wasm_vg_rd16 hRd16 hoff hw64 (P := SearchPrepMem hp h ext vs) hm hk

public theorem prep_vg_rd8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hoff : off.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m :=
  wasm_vg_rd8 hRd8 hoff hw64 (P := SearchPrepMem hp h ext vs) hm hk

public theorem bytes_to_region {base : BitVec 64} {wmem : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : wmem.length = n)
    (hm : (wasmMemBytes base wmem ⋆ R) m) : (region base n ⋆ R) m := by
  have hmem : ∀ x, wasmMemBytes base wmem x → region base n x := fun x hx =>
    ⟨wmem, hlen, hx.symm⟩
  exact sep_mono hmem hm

/-- Direct `loadVal` helper for `u8` at `memBase + BitVec.ofNat 64 off` inside `wasmMemBytes`. -/
public theorem load_wmem_u8_at {memBase addr : BitVec 64} {wmem : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 1 ≤ wmem.length) (hwlen : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i8 addr = some (BitVec.ofNat 8 (rdU8 wmem off).toNat) := by
  subst haddr
  have hoff_bv : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 := loadVal_bytes_u8_bv (off := BitVec.ofNat 64 off)
    (by rw [hoff_bv]; exact hoff) (by omega) hm
  have hw : wmem[(BitVec.ofNat 64 off).toNat]'(by rw [hoff_bv]; omega) =
      wmem[off]'(by omega) := by congr 1
  rw [hw] at h1
  simpa [rdU8, List.getElem?_eq_getElem (by omega : off < wmem.length)] using h1

/-- Direct `loadVal` helper for `u16` at `memBase + BitVec.ofNat 64 off` inside `wasmMemBytes`. -/
public theorem load_wmem_u16_at {memBase addr : BitVec 64} {wmem : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 2 ≤ wmem.length) (hwlen : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i16 addr = some (BitVec.ofNat 16 (rdU16At wmem off).toNat) := by
  subst haddr
  have h2 : (wmem.drop off).take 2 =
      [wmem[off]'(by omega), wmem[off + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hm' : (Eq ([wmem[off]'(by omega), wmem[off + 1]'(by omega)].At
        (memBase + BitVec.ofNat 64 off)) ⋆
      ((Eq ((wmem.take off).At memBase) ⋆
        Eq ((wmem.drop (off + 2)).At (memBase + BitVec.ofNat 64 (off + 2)))) ⋆ R)) m := by
    unfold wasmMemBytes at hm
    rw [bytes_split3_gen (len := 2) hoff (by omega), h2] at hm
    framecalc
  have hld := Mem.loadInt_sep _ (memBase + BitVec.ofNat 64 off) 2 _ m hm' (by simp) (by decide)
  change m.loadInt (memBase + BitVec.ofNat 64 off) i16.bytes =
    some (Int.ofBytes [wmem[off]'(by omega), wmem[off + 1]'(by omega)]) at hld
  simp only [loadVal, hld, Option.bind_some, i16, ofBits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hof : Int.ofBytes [wmem[off]'(by omega), wmem[off + 1]'(by omega)] =
      ((wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat : Nat) := by
    simp [Int.ofBytes]; omega
  rw [hof, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  unfold rdU16At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, BitVec.toNat_ofNat]
  have h0 := (wmem[off]'(by omega)).toNat_lt
  have h1 := (wmem[off + 1]'(by omega)).toNat_lt
  simp [Nat.mod_eq_of_lt (by omega :
    (wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega :
    (wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat < 2 ^ 32)]
  omega

/-- Direct `loadVal` helper for `u32` at `memBase + BitVec.ofNat 64 off` inside `wasmMemBytes`. -/
public theorem load_wmem_u32_at {memBase addr : BitVec 64} {wmem : List UInt8} {off : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hoff : off + 4 ≤ wmem.length) (hwlen : wmem.length < 2 ^ 64)
    (haddr : addr = memBase + BitVec.ofNat 64 off)
    (hm : (wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i32 addr = some (rdU32At wmem off) := by
  subst haddr
  have h4 : (wmem.drop off).take 4 =
      [wmem[off]'(by omega), wmem[off + 1]'(by omega),
       wmem[off + 2]'(by omega), wmem[off + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  have hm' : (Eq ([wmem[off]'(by omega), wmem[off + 1]'(by omega),
        wmem[off + 2]'(by omega), wmem[off + 3]'(by omega)].At
        (memBase + BitVec.ofNat 64 off)) ⋆
      ((Eq ((wmem.take off).At memBase) ⋆
        Eq ((wmem.drop (off + 4)).At (memBase + BitVec.ofNat 64 (off + 4)))) ⋆ R)) m := by
    unfold wasmMemBytes at hm
    rw [bytes_split3_gen (len := 4) hoff (by omega), h4] at hm
    framecalc
  have hld := Mem.loadInt_sep _ (memBase + BitVec.ofNat 64 off) 4 _ m hm' (by simp) (by decide)
  change m.loadInt (memBase + BitVec.ofNat 64 off) i32.bytes =
    some (Int.ofBytes [wmem[off]'(by omega), wmem[off + 1]'(by omega),
      wmem[off + 2]'(by omega), wmem[off + 3]'(by omega)]) at hld
  simp only [loadVal, hld, Option.bind_some, i32, ofBits]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hof : Int.ofBytes [wmem[off]'(by omega), wmem[off + 1]'(by omega),
      wmem[off + 2]'(by omega), wmem[off + 3]'(by omega)] =
      ((wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat +
       65536 * (wmem[off + 2]'(by omega)).toNat +
       16777216 * (wmem[off + 3]'(by omega)).toNat : Nat) := by
    simp [Int.ofBytes]; omega
  rw [hof, BitVec.toNat_ofInt]
  unfold rdU32At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, Option.getD_some, Option.getD_some, BitVec.toNat_ofNat]
  have h0 := (wmem[off]'(by omega)).toNat_lt
  have h1 := (wmem[off + 1]'(by omega)).toNat_lt
  have h2 := (wmem[off + 2]'(by omega)).toNat_lt
  have h3 := (wmem[off + 3]'(by omega)).toNat_lt
  simp [Nat.mod_eq_of_lt (by omega :
    (wmem[off]'(by omega)).toNat + 256 * (wmem[off + 1]'(by omega)).toNat +
    65536 * (wmem[off + 2]'(by omega)).toNat +
    16777216 * (wmem[off + 3]'(by omega)).toNat < 2 ^ 32)]
  omega

/-! ## 3. `XgHdrInv` Projections & `SearchPrepMem` Framing Adapters -/

public theorem XgHdrInv.toSparse {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) : SearchSparseInv F0 h vs :=
  ⟨F_cur, hx.inv⟩

public theorem XgHdrInv.arenaOk {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) : ArenaOk h vs.arena where
  len_le := hx.bounds.dense.arena_len_le
  cap := hx.lens .arena (by decide)
  cap_lt := by
    have hlt := hx.bounds.dense.arena_cap_lt
    unfold dimacsBound at hlt
    omega

public theorem XgHdrInv.watchHdrBounds {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) : WatchHdrBounds h where
  max_vars_lt := hx.bounds.dense.max_vars_lt
  wcap_lt := hx.bounds.dense.wcap_lt
  cur_vars_le := hx.bounds.dense.cur_vars_le
  wlen_le := hx.bounds.dense.wlen_le

public theorem XgHdrInv.watchArenaBounds {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) : WatchArenaBounds h where
  hdr := XgHdrInv.watchHdrBounds hx
  arena_cap_lt := hx.bounds.dense.arena_cap_lt
  arena_len_le := hx.bounds.dense.arena_len_le

public theorem XgHdrInv.watchLevel0ValsSound {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) :
    WatchLevel0ValsSound F_cur h.cur_vars.toNat vs.values where
  domain := hx.inv.witness.vals_domain
  false_sound := fun l hl hfl => by
    have hlt_neg : l ^^^ 1 < 2 * h.cur_vars.toNat := by wnf_omega
    have htrue : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hx.inv.witness.vals_neg_iff l hl).mp hfl
    have hlv := hx.inv.witness.vals_lvl_le (l ^^^ 1) hlt_neg htrue
    have hcl0 : h.cur_level.toNat = 0 := by rw [hx.level0]; rfl
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by omega
    exact hx.inv.witness.vals_level0_sound (l ^^^ 1) hlt_neg htrue hlvl0

public theorem preprocessArrs_has_watchBase : watchBaseArrs ⊆ preprocessArrs := by decide
public theorem preprocessArrs_has_hasTernary : hasTernaryArrs ⊆ preprocessArrs := by decide
public theorem preprocessArrs_has_mark : ArrayFieldTag.mark ∈ preprocessArrs := by decide
private theorem preprocessArrs_has_arena : ArrayFieldTag.arena ∈ preprocessArrs := by decide
public theorem preprocessArrs_has_values : ArrayFieldTag.values ∈ preprocessArrs := by decide

/-- Reframe `SearchPrepMem` to carve out `h.arena` for `kissat_arena_next`. -/
private theorem searchPrepMem_carve_arena (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .arena) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .arena) preprocessArrs_has_arena,
    show arrAtom h .arena vs = array (t := i32) h.arena vs.arena from rfl]
  funext m; apply propext
  exact ⟨fun hm => by framecalc, fun hm => by framecalc⟩

/-- Reframe `SearchPrepMem` to carve out `h.mark` for `vg_clear_marks` / mark toggling. -/
public theorem searchPrepMem_carve_mark (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs =
      (array (t := i8) h.mark vs.mark ⋆
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .mark) preprocessArrs_has_mark,
    show arrAtom h .mark vs = array (t := i8) h.mark vs.mark from rfl]
  funext m; apply propext
  exact ⟨fun hm => by framecalc, fun hm => by framecalc⟩

/-- Restore `SearchPrepMem` after updating only `vs.mark` to `mrk'`. -/
public theorem searchPrepMem_set_mark {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrk' : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) h.mark mrk' ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h ⋆ R)) m) :
    (SearchPrepMem hp h ext (vs.set .mark mrk') ⋆ R) m := by
  have hrest : ArrSet h (preprocessArrs.erase .mark) vs =
      ArrSet h (preprocessArrs.erase .mark) (vs.set .mark mrk') := by arr_congr
  rw [searchPrepMem_carve_mark, show (vs.set .mark mrk').mark = mrk' from rfl, ← hrest]
  framecalc

/-- Read-only `kissat_arena_next` invocation under `SearchPrepMem hp h ext vs ⋆ R`. -/
private theorem prep_arenaNext_call {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {cref : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_arena_next" [i64, i32] [i32] (hp, cref, ()) m
      (fun r m' => r = (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()) ∧
        m' = m)
      (fun _ _ _ _ => False) := by
  refine hNext (hp, cref, ()) m _ _ ⟨h, vs.arena,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.erase .arena) vs ⋆
      swpSchedRegion h ⋆ R),
    XgHdrInv.arenaOk hx, ?_, ⟨rfl, rfl⟩⟩
  rw [searchPrepMem_carve_arena] at hm
  framecalc

/-- Read-only `kissat_arena_next` invocation under `SearchSparseInv` (without `F_cur`). -/
private theorem prep_arenaNext_call_sparse {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (_hsp : SearchSparseInv F0 h vs)
    {cref : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_arena_next" [i64, i32] [i32] (hp, cref, ()) m
      (fun r m' => r = (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ()) ∧
        m' = m)
      (fun _ _ _ _ => False) := by
  have haOk : ArenaOk h vs.arena :=
    { len_le := hb.dense.arena_len_le
      cap := hl .arena (by decide)
      cap_lt := by have hlt := hb.dense.arena_cap_lt; unfold dimacsBound at hlt; omega }
  refine hNext (hp, cref, ()) m _ _ ⟨h, vs.arena,
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (preprocessArrs.erase .arena) vs ⋆
      swpSchedRegion h ⋆ R),
    haOk, ?_, ⟨rfl, rfl⟩⟩
  rw [searchPrepMem_carve_arena] at hm
  framecalc

/-- Read-only `kissat_has_binary` invocation under `SearchPrepMem hp h ext vs ⋆ R`. -/
public theorem prep_hasBinary_call {Γ : Env}
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_has_binary" [i64, i32, i32] [.bool] (hp, a, b, ()) m
      (fun r m' =>
        (r.1 = true →
          a.toNat < 2 * h.cur_vars.toNat ∧
          b.toNat < 2 * h.cur_vars.toNat ∧
          a ≠ b ∧ a ≠ b ^^^ 1#32 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat])) ∧
        m' = m)
      (fun _ _ _ _ => False) := by
  have hLens := hx.lens
  refine hBin (hp, a, b, ()) m _ _ ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ watchBaseArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchHdrBounds hx,
    (by arr_lens_sub),
    hx.inv.witness.watches,
    ?_, fun ok hok => ⟨hok, rfl⟩⟩
  unfold SearchPrepMem at hm
  rw [ArrSet.carve watchBaseArrs preprocessArrs_has_watchBase preprocessArrs_nodup
    (by decide)] at hm
  framecalc

/-- Read-only `kissat_has_ternary` invocation under `SearchPrepMem hp h ext vs ⋆ R`. -/
public theorem prep_hasTernary_call {Γ : Env}
    (hTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} (hx : XgHdrInv F0 F_cur hp h ext vs)
    {a b cl : BitVec 32} (ha : a.toNat < 2 * h.cur_vars.toNat)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (SearchPrepMem hp h ext vs ⋆ R) m) :
    Γ "kissat_has_ternary" [i64, i32, i32, i32] [.bool] (hp, a, b, cl, ()) m
      (fun r m' =>
        (r.1 = true → a ≠ b → a ≠ cl → b ≠ cl →
          (cnfOfClauses F_cur).EntailsClause (cnfClause [a.toNat, b.toNat, cl.toNat])) ∧
        m' = m)
      (fun _ _ _ _ => False) := by
  have hLens := hx.lens
  refine hTern (hp, a, b, cl, ()) m _ _ ⟨h, F_cur, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchArenaBounds hx,
    (by arr_lens_sub),
    hx.inv.witness.arena, hx.inv.arena_nodup, hx.inv.witness.watches,
    XgHdrInv.watchLevel0ValsSound hx, ha, ?_, fun ok hok => ⟨hok, rfl⟩⟩
  unfold SearchPrepMem at hm
  rw [ArrSet.carve hasTernaryArrs preprocessArrs_has_hasTernary preprocessArrs_nodup
    (by decide)] at hm
  framecalc

/-! ## 4. Shared BitVec & Mark-Zero Helpers -/

public theorem bv64_add_nat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by wnf_omega

public theorem bv64_add_nat_k (x : BitVec 64) (k : Nat) (hk : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by wnf_omega

public theorem bv64_add_c (a b : BitVec 64) (n : Nat)
    (hbn : b.toNat = n := by decide) (h : a.toNat + n < 2 ^ 64 := by omega) :
    (a + b).toNat = a.toNat + n := by subst hbn; wnf_omega

public theorem bv64_ofNat_add (n : Nat) (b : BitVec 64) (k : Nat)
    (hbk : b.toNat = k := by decide) :
    BitVec.ofNat 64 n + b = BitVec.ofNat 64 (n + k) := by
  subst hbk; wnf_omega

public theorem bv64_add_nat_eq (a : Nat) (b : BitVec 64) :
    BitVec.ofNat 64 a + b = BitVec.ofNat 64 (a + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_add_mod]

public theorem bv64_add_base_eq (memBase : BitVec 64) (a : Nat) (b : BitVec 64) :
    memBase + BitVec.ofNat 64 a + b = memBase + BitVec.ofNat 64 (a + b.toNat) := by
  rw [BitVec.add_assoc, bv64_add_nat_eq]

public theorem bv64_mul2_nat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a * 2).toNat = 2 * a.toNat := by wnf_omega

public theorem bv64_mul4_nat (a : BitVec 64) (h : a.toNat < 2 ^ 61) :
    (a * 4).toNat = a.toNat * 4 := by wnf_omega

public theorem bv64_mul4_div4 (a : BitVec 64) (h : a.toNat < 2 ^ 61) :
    (a * 4).toNat / 4 = a.toNat := by wnf_omega

public theorem bv64_mul4_lit (a : Nat) :
    BitVec.ofNat 64 a * 4#64 = BitVec.ofNat 64 (4 * a) := by wnf_omega

public theorem bv64_rec_eq (baseOff b : BitVec 64)
    (h : baseOff.toNat + 32 * b.toNat < 2 ^ 64) :
    (baseOff + b * 32).toNat = baseOff.toNat + 32 * b.toNat := by wnf_omega

public theorem bv_sw32_nat (a : BitVec 64) (h : a.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 a).toNat = a.toNat := by wnf_omega

public theorem bv_sw64_nat (a : BitVec 32) :
    (BitVec.setWidth 64 a).toNat = a.toNat := by wnf_omega

public theorem bv64_sw32_nat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by wnf_omega

public theorem bv32_ofNat_u8 (n : Nat) (hn : n < 256) :
    BitVec.ofNat 32 n = (BitVec.ofNat 8 n).setWidth 32 := by wnf_omega

public theorem bv32_ofNat_u8_toNat (x : UInt8) :
    (BitVec.ofNat 32 x.toNat).toNat = x.toNat := by wnf_omega

public theorem bv64_ofNat_toNat_id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

public theorem rdU16At_lt16 (wmem : List UInt8) (off : Nat) :
    (rdU16At wmem off).toNat < 2 ^ 16 := by dsimp only [rdU16At]; wnf_omega

public theorem xorVarsSound_of_mrkZero {F_cur : List (List Nat)} {mv : Nat}
    {mrk : List (BitVec 8)} {ovs : List Nat} {rhs : BitVec 8}
    (hzero : ∀ v < mv, mrk[v]?.getD 0#8 = 0#8)
    (hxor : ∀ α, (cnfOfClauses F_cur).Sat α →
      (xorMrkSum mrk α mv != xorEvalVars α ovs) = (rhs == 1#8)) :
    XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8) := by
  intro α hα
  have hz := xorMrkSum_zero α hzero
  have h1 := hxor α hα
  cases h2 : xorEvalVars α ovs <;> simpa [hz, h2] using h1

public theorem lt_of_ult_true {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = true) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h

public theorem le_of_ult_false {w : Nat} {a b : BitVec w} (h : BitVec.ult a b = false) :
    b.toNat ≤ a.toNat := by
  simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using h

public theorem le_of_ule_true {w : Nat} {a b : BitVec w} (h : BitVec.ule a b = true) :
    a.toNat ≤ b.toNat := by
  simpa only [BitVec.ule, decide_eq_true_eq] using h

public theorem lt_of_ule_false {w : Nat} {a b : BitVec w} (h : BitVec.ule b a = false) :
    a.toNat < b.toNat := by
  simpa only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] using h

private theorem hdr_load_of_wp {m : Mem 64} {addr expected : BitVec 64}
    (hwp : wp (rs := [i64]) (fun _ _ _ _ _ _ _ => False) (fun (v, ()) _ => v = expected)
      (fun _ _ _ _ => False) (.load i64 (.imm addr) (fun v => .ret (.var v, ()))) m) :
    loadVal m i64 addr = some expected := by
  rw [wp_load, Arg.val_imm] at hwp
  rcases hwp with ⟨v, hv, hret⟩
  rw [wp_ret] at hret; dsimp only [vals, Arg.val] at hret
  exact hret ▸ hv

public theorem hdr_load_alen (h : FullHdr) (hp : BitVec 64) :
    loadVal (h.At hp) i64 (hp + 48#64) = some h.arena_len :=
  hdr_load_of_wp <| by
    have : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
    sym => fsteps; ftactic => rfl

public theorem hdr_load_vals (h : FullHdr) (hp : BitVec 64) :
    loadVal (h.At hp) i64 (hp + 64#64) = some h.values :=
  hdr_load_of_wp <| by
    have : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
    sym => fsteps; ftactic => rfl

public theorem hdr_load_mark (h : FullHdr) (hp : BitVec 64) :
    loadVal (h.At hp) i64 (hp + 72#64) = some h.mark :=
  hdr_load_of_wp <| by
    have : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
    sym => fsteps; ftactic => rfl

public theorem hdr_load_arena (h : FullHdr) (hp : BitVec 64) :
    loadVal (h.At hp) i64 (hp + 112#64) = some h.arena :=
  hdr_load_of_wp <| by
    have : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
    sym => fsteps; ftactic => rfl

public theorem hdr_load_cv (h : FullHdr) (hp : BitVec 64) :
    loadVal (h.At hp) i64 (hp + 776#64) = some h.cur_vars :=
  hdr_load_of_wp <| by
    have : (Eq (h.At hp) ⋆ emp) (h.At hp) := by rw [sep_emp]
    sym => fsteps; ftactic => rfl

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
