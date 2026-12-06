/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.Base
public import LeanQbe.T.Examples.Vibesat.Proofs.Lib.XorF2
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas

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

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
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

public theorem two_mul_xor_one (v : Nat) : (2 * v) ^^^ 1 = 2 * v + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    simp [Nat.mul_mod_right]
  | succ i =>
    rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    rw [show (2 * v) / 2 = v by omega, show (2 * v + 1) / 2 = v by omega,
      show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.xor_false]

public theorem two_mul_add_one_xor_one (v : Nat) : (2 * v + 1) ^^^ 1 = 2 * v := by
  rw [← two_mul_xor_one, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

public theorem litToLiteral_xor_one {l : Nat} :
    litToLiteral (l ^^^ 1) = (litVar l, !(litToLiteral l).2) := by
  unfold litToLiteral litVar litSign
  have hx : l ^^^ 1 = if l % 2 = 0 then l + 1 else l - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
      · simp only [h0, ↓reduceIte]
        have : (l + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, this]
      · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        have : (l - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, this]
    | succ i =>
      have h1s : (1 : Nat).testBit (i + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.one_le_two_pow (n := i)
          rw [Nat.pow_succ]; omega)]
        rfl
      rw [Nat.testBit_xor, h1s, Bool.xor_false]
      rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
      · simp only [h0, ↓reduceIte]
        rw [Nat.testBit_succ, Nat.testBit_succ, show (l + 1) / 2 = l / 2 by omega]
      · simp only [h1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
        rw [Nat.testBit_succ, Nat.testBit_succ, show (l - 1) / 2 = l / 2 by omega]
  rcases Nat.mod_two_eq_zero_or_one l with h0 | h1
  · simp [hx, h0, show (l + 1) / 2 = l / 2 by omega,
      show (l + 1) % 2 = 1 by omega]
  · simp [hx, h1, show (l - 1) / 2 = l / 2 by omega,
      show (l - 1) % 2 = 0 by omega]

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
    have hv : (l ^^^ 1) / 2 = l / 2 := by
      rcases Nat.mod_two_eq_zero_or_one l with hm | hm
      · have h2 : l = 2 * (l / 2) := by omega
        rw [h2, two_mul_xor_one]; omega
      · have h2 : l = 2 * (l / 2) + 1 := by omega
        rw [h2, two_mul_add_one_xor_one]; omega
    have hlt_neg : l ^^^ 1 < 2 * h.cur_vars.toNat := by omega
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

public theorem vgExpectedMask_eq_parityMask {k : Nat} (hk3 : 3 ≤ k) (hk5 : k ≤ 5)
    {rhs : BitVec 8} (hr : rhs.toNat ≤ 1) :
    vgExpectedMask (BitVec.ofNat 32 k) (BitVec.ofNat 32 rhs.toNat) =
      parityMask k (rhs != 1#8) := by
  have hr_eq : (rhs != 1#8) = decide (rhs.toNat = 0) := by
    rcases (show rhs.toNat = 0 ∨ rhs.toNat = 1 by omega) with h0 | h1
    · have : rhs = 0#8 := BitVec.eq_of_toNat_eq h0; simp [this]
    · have : rhs = 1#8 := BitVec.eq_of_toNat_eq h1; simp [this]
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
      have hr01 : rhs = 0#8 ∨ rhs = 1#8 := by
        rcases (show rhs.toNat = 0 ∨ rhs.toNat = 1 by omega) with h | h
        · exact Or.inl (BitVec.eq_of_toNat_eq h)
        · exact Or.inr (BitVec.eq_of_toNat_eq h)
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

public theorem xorMrkSum_toggle {mrk : List (BitVec 8)} (α : Nat → Bool) {mv bv : Nat}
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
  have ha01 : accRhs = 0#8 ∨ accRhs = 1#8 := by
    rcases (show accRhs.toNat = 0 ∨ accRhs.toNat = 1 by omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  have hs01 : srcRhs = 0#8 ∨ srcRhs = 1#8 := by
    rcases (show srcRhs.toNat = 0 ∨ srcRhs.toNat = 1 by omega) with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (BitVec.eq_of_toNat_eq h)
  have hxor_le : (accRhs ^^^ srcRhs).toNat ≤ 1 := by
    rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> decide
  refine ⟨hl, hxor_le, hd, fun α hα => ?_⟩
  rw [hsum α, hinv α hα, hsnd α hα]
  rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> rfl

/-- Clearing all distinct output variables `ovs` from `mrk` until `mrk'` is identically `0` on
`0 ..< mv` proves `XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8)`. -/
public theorem xorVarsSound_of_mrkClear {F_cur : List (List Nat)} {mv : Nat}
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

public theorem bytes_split3_gen {base : BitVec 64} {bs : List UInt8} {off len : Nat}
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
  ac_rfl

public theorem bytes_replace3_gen {base : BitVec 64} {bs ys : List UInt8} {off len : Nat}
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
  ac_rfl

private theorem ofBytes_one_uint8 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = BitVec.ofNat 8 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have h : Int.ofBytes [b] = (b.toNat : Int) := by simp [Int.ofBytes]
  rw [h]; simp

private theorem toBytes_one_bv8 (v : BitVec 8) :
    Int.toBytes 1 (v.toNat : Int) = [UInt8.ofBitVec v] := by
  simp only [Int.toBytes, Int.take]
  congr 1
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 256 := v.isLt
  simp [Nat.toUInt8]
  omega

private theorem toBytes_one_uint8 (b : UInt8) :
    Int.toBytes 1 (b.toNat : Int) = [b] := by
  have hb : [b] = [UInt8.ofBitVec b.toBitVec] := rfl
  rw [hb, ← toBytes_one_bv8 b.toBitVec]
  simp

public theorem loadVal_bytes_u8_bv {base off : BitVec 64} {bs : List UInt8}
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
    exact sep_cast hm (by ac_rfl)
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
    exact sep_cast hm (by ac_rfl)
  obtain ⟨hok, hst⟩ := store_toBytes_bits (n := 8) v rfl (by decide) hm'
  have hto : Int.toBytes (Ty.bits 8).bytes (v.toNat : Int) = [UInt8.ofBitVec v] :=
    toBytes_one_bv8 v
  rw [hto] at hst
  have hrep : (Eq ([UInt8.ofBitVec v].At (base + BitVec.ofNat 64 off.toNat)) ⋆
      ((Eq ((bs.take off.toNat).At base) ⋆
        Eq ((bs.drop (off.toNat + 1)).At (base + BitVec.ofNat 64 (off.toNat + 1)))) ⋆ R)) =
      (bytes base (bs.take off.toNat ++ [UInt8.ofBitVec v] ++ bs.drop (off.toNat + 1)) ⋆ R) := by
    rw [bytes_replace3_gen (len := 1) hoff (by simp) hlen]
    ac_rfl
  refine ⟨by simpa [BitVec.ofNat_toNat] using hok, ?_⟩
  rw [← hrep]
  simpa [BitVec.ofNat_toNat] using hst

private theorem nat_testBit_add_shl_eq {a b s i : Nat} (ha : a < 2 ^ s) :
    (a + b * 2 ^ s).testBit i = (a ||| (b <<< s)).testBit i := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases his : i < s
  · have hns : ¬ s ≤ i := Nat.not_le_of_lt his
    simp only [hns, decide_false, Bool.false_and, Bool.or_false]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt his
    have hpow : 2 ^ s = 2 ^ i * 2 ^ (k + 1) := by rw [show s = i + (k + 1) by omega, Nat.pow_add]
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : b * 2 ^ s = (b * 2 ^ k * 2) * 2 ^ i := by rw [hpow, hpow2]; ac_rfl
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod _ 1,
      Nat.and_comm 1 _, Nat.and_two_pow_sub_one_eq_mod _ 1,
      Nat.pow_one, Nat.add_mul_mod_self_right]
  · have hsi : s ≤ i := Nat.le_of_not_lt his
    have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hsi))
    simp only [hsi, decide_true, Bool.true_and, ha0, Bool.false_or]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsi
    have hpow : 2 ^ i = 2 ^ s * 2 ^ d := by rw [hd, Nat.pow_add]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt ha, Nat.zero_add, hd, Nat.add_sub_cancel_left]

private theorem nat_add_mul_pow_eq_or_shl {a b s : Nat} (ha : a < 2 ^ s) :
    a + b * 2 ^ s = a ||| (b <<< s) :=
  Nat.eq_of_testBit_eq fun _ => nat_testBit_add_shl_eq ha

private theorem bv_ofNat_or_eq (w x y : Nat) :
    BitVec.ofNat w (x ||| y) = BitVec.ofNat w x ||| BitVec.ofNat w y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem bv_ofNat_shl_eq (w x s : Nat) :
    BitVec.ofNat w (x <<< s) = BitVec.ofNat w x <<< s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and,
    Nat.testBit_shiftLeft]
  by_cases hs : s ≤ i
  · have h1 : ¬ i < s := by omega
    have h2 : i - s < w := by omega
    simp [hs, h1, h2]
  · simp [hs, show i < s by omega]

public theorem u16_or_shl_eq (b0 b1 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    (BitVec.ofNat 16 b0 ||| (BitVec.ofNat 16 b1 <<< 8)).setWidth 32 =
      BitVec.ofNat 32 (b0 + 256 * b1) := by
  have heq : b0 + 256 * b1 = b0 ||| (b1 <<< 8) := by
    rw [Nat.mul_comm 256 _, show (256 : Nat) = 2 ^ 8 from rfl]
    exact nat_add_mul_pow_eq_or_shl h0
  rw [heq, bv_ofNat_or_eq, bv_ofNat_shl_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi16 : i < 16
  · by_cases hi8 : i < 8
    · simp [hi16, hi8]
    · simp [hi16, show ¬ i < 8 by omega, show i - 8 < 16 by omega, show i - 8 < 32 by omega]
  · have h0x : b0.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 ≤ i)))
    have h1x : b1.testBit (i - 8) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 8 ≤ i - 8)))
    simp [hi16, show ¬ i < 8 by omega, h0x, h1x]

public theorem u32_or_shl_eq (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (_h3 : b3 < 256) :
    (BitVec.ofNat 32 b0 ||| (BitVec.ofNat 32 b1 <<< 8) |||
      (BitVec.ofNat 32 b2 <<< 16) ||| (BitVec.ofNat 32 b3 <<< 24)) =
      BitVec.ofNat 32 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) := by
  have he1 : b0 + b1 * 2 ^ 8 = b0 ||| (b1 <<< 8) := nat_add_mul_pow_eq_or_shl h0
  have he2 : (b0 + b1 * 2 ^ 8) + b2 * 2 ^ 16 = (b0 + b1 * 2 ^ 8) ||| (b2 <<< 16) :=
    nat_add_mul_pow_eq_or_shl (by omega)
  have he3 : (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) + b3 * 2 ^ 24 =
      (b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) ||| (b3 <<< 24) :=
    nat_add_mul_pow_eq_or_shl (by omega)
  rw [show b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 =
      ((b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16) + b3 * 2 ^ 24) by omega, he3, he2, he1]
  simp only [bv_ofNat_or_eq, bv_ofNat_shl_eq]

public theorem rdU16At_eq_or {wmem : List UInt8} {off : Nat} (hoff : off + 2 ≤ wmem.length) :
    (BitVec.ofNat 16 (wmem[off]'(by omega)).toNat |||
      (BitVec.ofNat 16 (wmem[off + 1]'(by omega)).toNat <<< 8)).setWidth 32 =
    rdU16At wmem off := by
  unfold rdU16At rdU8
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some]
  exact u16_or_shl_eq _ _ (wmem[off]'(by omega)).toNat_lt (wmem[off + 1]'(by omega)).toNat_lt

public theorem rdU32At_eq_or {wmem : List UInt8} {off : Nat} (hoff : off + 4 ≤ wmem.length) :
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
    exact sep_cast hm (by ac_rfl)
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
    exact sep_cast hm (by ac_rfl)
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
    have hv : (l ^^^ 1) / 2 = l / 2 := by
      rcases Nat.mod_two_eq_zero_or_one l with hm | hm
      · have h2 : l = 2 * (l / 2) := by omega
        rw [h2, two_mul_xor_one]; omega
      · have h2 : l = 2 * (l / 2) + 1 := by omega
        rw [h2, two_mul_add_one_xor_one]; omega
    have hlt_neg : l ^^^ 1 < 2 * h.cur_vars.toNat := by omega
    have htrue : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hx.inv.witness.vals_neg_iff l hl).mp hfl
    have hlv := hx.inv.witness.vals_lvl_le (l ^^^ 1) hlt_neg htrue
    have hcl0 : h.cur_level.toNat = 0 := by rw [hx.level0]; rfl
    have hlvl0 : (vs.level[(l ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by omega
    exact hx.inv.witness.vals_level0_sound (l ^^^ 1) hlt_neg htrue hlvl0

public theorem preprocessArrs_has_watchBase : watchBaseArrs ⊆ preprocessArrs := by decide
public theorem preprocessArrs_has_hasTernary : hasTernaryArrs ⊆ preprocessArrs := by decide
public theorem preprocessArrs_has_mark : ArrayFieldTag.mark ∈ preprocessArrs := by decide
public theorem preprocessArrs_has_arena : ArrayFieldTag.arena ∈ preprocessArrs := by decide

/-- Reframe `SearchPrepMem` to carve out `h.arena` for `kissat_arena_next`. -/
public theorem searchPrepMem_carve_arena (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .arena) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .arena) preprocessArrs_has_arena]
  simp only [arrAtom]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-- Reframe `SearchPrepMem` to carve out `h.mark` for `vg_clear_marks` / mark toggling. -/
public theorem searchPrepMem_carve_mark (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs =
      (array (t := i8) h.mark vs.mark ⋆
        (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h)) := by
  unfold SearchPrepMem
  rw [ArrSet.extract (a := .mark) preprocessArrs_has_mark]
  simp only [arrAtom]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

/-- Restore `SearchPrepMem` after updating only `vs.mark` to `mrk'`. -/
public theorem searchPrepMem_set_mark {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {mrk' : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i8) h.mark mrk' ⋆
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        ArrSet h (preprocessArrs.erase .mark) vs ⋆ swpSchedRegion h ⋆ R)) m) :
    (SearchPrepMem hp h ext (vs.set .mark mrk') ⋆ R) m := by
  have hnot : ArrayFieldTag.mark ∉ preprocessArrs.erase .mark := by decide
  have hrest : ArrSet h (preprocessArrs.erase .mark) vs =
      ArrSet h (preprocessArrs.erase .mark) (vs.set .mark mrk') := by
    refine ArrSet.congr_vals fun a ha => ?_
    have hne : a ≠ .mark := fun he => hnot (he ▸ ha)
    exact (ArrVals.get_set_ne vs hne mrk').symm
  have hmk_eq : (vs.set .mark mrk').mark = mrk' := rfl
  rw [searchPrepMem_carve_mark, hmk_eq, ← hrest]
  exact sep_cast hm (by ac_rfl)

/-- Read-only `kissat_arena_next` invocation under `SearchPrepMem hp h ext vs ⋆ R`. -/
public theorem prep_arenaNext_call {Γ : Env}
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
  exact sep_cast hm (by ac_rfl)

/-- Read-only `kissat_arena_next` invocation under `SearchSparseInv` (without `F_cur`). -/
public theorem prep_arenaNext_call_sparse {Γ : Env}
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
  exact sep_cast hm (by ac_rfl)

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
  have hCarve : SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ ArrSet h watchBaseArrs vs ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.filter (· ∉ watchBaseArrs)) vs ⋆ swpSchedRegion h)) := by
    unfold SearchPrepMem
    rw [ArrSet.carve watchBaseArrs preprocessArrs_has_watchBase preprocessArrs_nodup (by decide)]
    funext mx; apply propext
    exact ⟨fun hmx => sep_cast hmx (by ac_rfl), fun hmx => sep_cast hmx (by ac_rfl)⟩
  refine hBin (hp, a, b, ()) m _ _ ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ watchBaseArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchHdrBounds hx,
    (fun tag htag => hx.lens tag (preprocessArrs_has_watchBase htag)),
    hx.inv.witness.watches,
    ?_, fun ok hok => ⟨hok, rfl⟩⟩
  rw [hCarve] at hm
  exact sep_cast hm (by ac_rfl)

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
  have hCarve : SearchPrepMem hp h ext vs =
      (Eq (h.At hp) ⋆ ArrSet h hasTernaryArrs vs ⋆
        (array64 (hp - 2304#64) ext ⋆
          ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h)) := by
    unfold SearchPrepMem
    rw [ArrSet.carve hasTernaryArrs preprocessArrs_has_hasTernary preprocessArrs_nodup (by decide)]
    funext mx; apply propext
    exact ⟨fun hmx => sep_cast hmx (by ac_rfl), fun hmx => sep_cast hmx (by ac_rfl)⟩
  refine hTern (hp, a, b, cl, ()) m _ _ ⟨h, F_cur, vs,
    (array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ hasTernaryArrs)) vs ⋆ swpSchedRegion h ⋆ R),
    XgHdrInv.watchArenaBounds hx,
    (fun tag htag => hx.lens tag (preprocessArrs_has_hasTernary htag)),
    hx.inv.witness.arena, hx.inv.arena_nodup, hx.inv.witness.watches,
    XgHdrInv.watchLevel0ValsSound hx, ha, ?_, fun ok hok => ⟨hok, rfl⟩⟩
  rw [hCarve] at hm
  exact sep_cast hm (by ac_rfl)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
