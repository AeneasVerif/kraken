/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.Lib.XorF2
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic

/-!
# Shared Pure, Byte-Memory & `SearchPrepMem` Framing Helpers (`Proofs.XorGaussWasm.Basic`)

Provides:
1. Pure GF(2) soundness bridges (`entailsClause_filter_vals_false`, `xorVarsSound_of_gotMask`,
   `xorVarsSound_of_mrkToggle`, `litToLiteral_xor_one`).
2. Unaligned `u8`/`u16`/`u32` load, store, and splice lemmas over `wasmMemBytes` (`bytes`).
3. `XgHdrInv` projections (`WatchHdrBounds`, `WatchArenaBounds`, `WatchLevel0ValsSound`),
   `SearchPrepMem` mark carving, and read-only framed adapters for `kissat_has_binary` and
   `kissat_has_ternary` (`0` `Proof.*`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm

/-! ## 1. Pure GF(2) Soundness Bridges -/

fc_unfold wasmMemBytes

private theorem bv8_eq_zero_or_one {x : BitVec 8} (h : x.toNat ≤ 1) : x = 0#8 ∨ x = 1#8 :=
  match hx : x.toNat with
  | 0 => Or.inl (BitVec.eq_of_toNat_eq hx)
  | 1 => Or.inr (BitVec.eq_of_toNat_eq hx)
  | _ + 2 => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (hx ▸ h)))

private theorem nat_add_mul_le_of_lt {a c i j : Nat} (h : i < j) :
    a + c * i + c ≤ a + c * j := by
  rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left c h) a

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
    have hlt_neg : l ^^^ 1 < 2 * h.cur_vars.toNat := Common.nat_xor1_lt hlt
    have htrue : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hw.vals_neg_iff l hlt).mp hfl
    have hlv := hw.vals_lvl_le (l ^^^ 1) hlt_neg htrue
    rw [hl0] at hlv
    exact hw.vals_level0_sound (l ^^^ 1) hlt_neg htrue (Nat.eq_zero_of_le_zero hlv)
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
    rcases bv8_eq_zero_or_one hr with rfl | rfl <;> rfl
  rw [hr_eq]
  have hdec : ∀ (k0 : Fin 3) (r0 : Fin 2),
      vgExpectedMask (BitVec.ofNat 32 (k0.1 + 3)) (BitVec.ofNat 32 r0.1) =
        parityMask (k0.1 + 3) (decide (r0.1 = 0)) := by decide
  have h := hdec ⟨k - 3, Nat.sub_lt_left_of_lt_add hk3 (Nat.lt_succ_of_le hk5)⟩
    ⟨rhs.toNat, Nat.lt_succ_of_le hr⟩
  rwa [Nat.sub_add_cancel hk3] at h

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
        (BitVec.ofNat 32 rhs.toNat)).getLsbD m = true := by rw [hgm]; exact hm
    rw [BitVec.getLsbD_and] at heq
    exact (Bool.and_eq_true _ _ |>.mp heq).1
  by_cases hk2_eq : k = 2
  · subst hk2_eq
    match vs, hlen with
    | [v0, v1], _ =>
      rcases bv8_eq_zero_or_one hr with rfl | rfl
      · have hc1 : (cnfOfClauses F_cur).EntailsClause (cnfClause [mkLit v0 false, mkLit v1 true]) :=
          hsnd 1 (by decide) (hbit 1 (by decide) (by decide))
        have hc2 : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [litNeg (mkLit v0 false), litNeg (mkLit v1 true)]) := by
          have h := hsnd 2 (by decide) (hbit 2 (by decide) (by decide))
          rwa [show litNeg (mkLit v0 false) = 2 * v0 from Common.nat_two_mul_add_one_xor_one v0,
            show litNeg (mkLit v1 true) = 2 * v1 + 1 from Common.nat_two_mul_xor_one v1]
        have hb := xorVarsSound_of_binPair hc1 hc2
        rwa [litVar_mkLit, litVar_mkLit, litSign_mkLit, litSign_mkLit] at hb
      · have hc0 : (cnfOfClauses F_cur).EntailsClause (cnfClause [mkLit v0 true, mkLit v1 true]) :=
          hsnd 0 (by decide) (hbit 0 (by decide) (by decide))
        have hc3 : (cnfOfClauses F_cur).EntailsClause
            (cnfClause [litNeg (mkLit v0 true), litNeg (mkLit v1 true)]) := by
          have h := hsnd 3 (by decide) (hbit 3 (by decide) (by decide))
          rwa [show litNeg (mkLit v0 true) = 2 * v0 + 1 from Common.nat_two_mul_xor_one v0,
            show litNeg (mkLit v1 true) = 2 * v1 + 1 from Common.nat_two_mul_xor_one v1]
        have hb := xorVarsSound_of_binPair hc0 hc3
        rwa [litVar_mkLit, litVar_mkLit, litSign_mkLit, litSign_mkLit] at hb
  · have hk3 : 3 ≤ k := Nat.lt_of_le_of_ne hk2 (Ne.symm hk2_eq)
    have hpm : gm &&& parityMask vs.length (rhs != 1#8) = parityMask vs.length (rhs != 1#8) := by
      rw [hlen, ← vgExpectedMask_eq_parityMask hk3 hk5 hr]; exact hgm
    have hxs := xorVarsSound_of_parityMask (F := cnfOfClauses F_cur) (vs := vs) (seen := gm)
      (p := (rhs != 1#8)) (hlen ▸ hk3) (hlen ▸ hk5) hpm (fun m hm => hsnd m (hlen ▸ hm))
    exact Bool.not_not (rhs == 1#8) ▸ hxs

/-- Functional XOR-sum of all variables `< mv` currently marked `mrk[v] = 1#8` under `α`. -/
@[expose] public def xorMrkSum (mrk : List (BitVec 8)) (α : Nat → Bool) (mv : Nat) : Bool :=
  (List.range mv).foldl
    (fun acc v => if mrk[v]?.getD 0#8 = 1#8 then acc != α v else acc) false

public theorem foldl_xor_shift (init : Bool) (xs : List Nat) (f : Bool → Nat → Bool)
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
    rw [List.foldl_cons, hxs x List.mem_cons_self]
    simp only [show (0#8 = 1#8) ↔ False by decide, ↓reduceIte]
    exact ih acc fun v hv => hxs v (List.mem_cons_of_mem _ hv)

private theorem foldl_mrk_toggle_aux (mrk : List (BitVec 8)) (α : Nat → Bool)
    {bv : Nat} (hbv : bv < mrk.length) (hd : mrk[bv] = 0#8 ∨ mrk[bv] = 1#8) :
    ∀ xs : List Nat, xs.Nodup →
      let mrk' := mrk.set bv (mrk[bv] ^^^ 1#8)
      xs.foldl (fun a v => if mrk'[v]?.getD 0#8 = 1#8 then a != α v else a) false =
        ((xs.foldl (fun a v => if mrk[v]?.getD 0#8 = 1#8 then a != α v else a) false) !=
          (decide (bv ∈ xs) && α bv)) := by
  have hstep : ∀ (m : List (BitVec 8)) b v,
      (if m[v]?.getD 0#8 = 1#8 then b != α v else b) =
        (b != if m[v]?.getD 0#8 = 1#8 then false != α v else false) := fun m b v => by
    by_cases h : m[v]?.getD 0#8 = 1#8 <;> simp only [h, ↓reduceIte, Bool.false_bne, Bool.bne_false]
  intro xs hnd mrk'
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, List.foldl_cons,
      foldl_xor_shift _ xs _ (hstep mrk'), foldl_xor_shift _ xs _ (hstep mrk), ih hnd.2]
    by_cases hbx : bv = x
    · subst hbx
      have hget : mrk'[bv]?.getD 0#8 = 1#8 ↔ mrk[bv]?.getD 0#8 ≠ 1#8 := by
        rw [List.getElem?_eq_getElem hbv, List.getElem?_set_self hbv,
          Option.getD_some, Option.getD_some]
        rcases hd with h0 | h0 <;> rw [h0] <;> decide
      rw [decide_eq_true List.mem_cons_self, decide_eq_false hnd.1,
        Bool.true_and, Bool.false_and, Bool.bne_false]
      by_cases h1 : mrk[bv]?.getD 0#8 = 1#8
      · simp only [h1, show ¬ mrk'[bv]?.getD 0#8 = 1#8 from fun h => hget.mp h h1, ↓reduceIte]
        cases α bv <;> cases xs.foldl _ false <;> rfl
      · simp only [h1, hget.mpr h1, ↓reduceIte]
        cases α bv <;> cases xs.foldl _ false <;> rfl
    · have hne : mrk'[x]?.getD 0#8 = mrk[x]?.getD 0#8 := by rw [List.getElem?_set_ne hbx]
      have hmem : (bv ∈ x :: xs) ↔ bv ∈ xs := by
        rw [List.mem_cons, eq_false hbx, false_or]
      rw [hne, decide_eq_decide.mpr hmem]
      cases (if mrk[x]?.getD 0#8 = 1#8 then false != α x else false) <;>
        cases (decide (bv ∈ xs) && α bv) <;> cases xs.foldl _ false <;> rfl

private theorem xorMrkSum_toggle {mrk : List (BitVec 8)} (α : Nat → Bool) {mv bv : Nat}
    (hmv : mv ≤ mrk.length) (hbv : bv < mv)
    (hd : mrk[bv]'(Nat.lt_of_lt_of_le hbv hmv) = 0#8 ∨
      mrk[bv]'(Nat.lt_of_lt_of_le hbv hmv) = 1#8) :
    xorMrkSum (mrk.set bv ((mrk[bv]'(Nat.lt_of_lt_of_le hbv hmv)) ^^^ 1#8)) α mv =
      (xorMrkSum mrk α mv != α bv) := by
  have h := foldl_mrk_toggle_aux mrk α (Nat.lt_of_lt_of_le hbv hmv) hd
    (List.range mv) List.nodup_range
  rw [xorMrkSum, xorMrkSum, h, decide_eq_true (List.mem_range.mpr hbv), Bool.true_and]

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
      exact ⟨rfl, hdom, fun α => by rw [List.foldl_nil, xorEvalVars_nil, Bool.bne_false]⟩
    | cons v vs ih =>
      intro m0 hlen hlt hdom
      have hv_lt : v < mv := hlt v List.mem_cons_self
      have hvl : v < m0.length := Nat.lt_of_lt_of_le hv_lt hlen
      have hdv : m0[v] = 0#8 ∨ m0[v] = 1#8 := by
        have h := hdom v hv_lt; rwa [List.getElem?_eq_getElem hvl, Option.getD_some] at h
      let mMid := m0.set v (m0[v] ^^^ 1#8)
      have hmMid : (if h : v < m0.length then m0.set v (m0[v] ^^^ 1#8) else m0) = mMid := by
        simp only [hvl, ↓reduceDIte, mMid]
      have hmMid_len : mMid.length = m0.length := List.length_set
      have hmMid_dom : ∀ u < mv, mMid[u]?.getD 0#8 = 0#8 ∨ mMid[u]?.getD 0#8 = 1#8 := by
        intro u hu
        by_cases huv : u = v
        · subst huv
          rw [List.getElem?_set_self hvl, Option.getD_some]
          rcases hdv with h0 | h0 <;> rw [h0] <;> decide
        · rw [List.getElem?_set_ne (Ne.symm huv)]; exact hdom u hu
      obtain ⟨hl1, hd1, hx1⟩ :=
        ih mMid (hmMid_len.symm ▸ hlen) (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) hmMid_dom
      refine ⟨?_, ?_, fun α => ?_⟩
      · rw [List.foldl_cons, hmMid]; exact hl1.trans hmMid_len
      · rw [List.foldl_cons, hmMid]; exact hd1
      · rw [List.foldl_cons, hmMid, hx1 α, xorMrkSum_toggle α hlen hv_lt hdv, xorEvalVars_cons]
        cases xorMrkSum m0 α mv <;> cases α v <;> cases xorEvalVars α vs <;> rfl
  intro mrk accRhs hacc hlen hdom hinv
  obtain ⟨hl, hd, hsum⟩ := fold_step srcVars mrk hlen hsrc_lt hdom
  have ha01 := bv8_eq_zero_or_one hacc
  have hs01 := bv8_eq_zero_or_one hsrc_rhs
  have hxor_le : (accRhs ^^^ srcRhs).toNat ≤ 1 := by
    rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> decide
  refine ⟨hl, hxor_le, hd, fun α hα => ?_⟩
  rw [hsum α, hinv α hα, hsnd α hα]
  rcases ha01 with rfl | rfl <;> rcases hs01 with rfl | rfl <;> rfl

/-! ## 2. Unaligned Byte-Memory Rules (`wasmMemBytes`) -/

private theorem ofBytes_one_uint8 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = BitVec.ofNat 8 b.toNat := by
  dsimp only [Int.ofBytes, List.foldr]
  rw [Int.zero_mul, Int.zero_add, BitVec.ofInt_natCast]

private theorem nat_horner4 (a b c d : Nat) :
    ((d * 256 + c) * 256 + b) * 256 + a = a + 256 * b + 65536 * c + 16777216 * d := by
  rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc,
    Nat.mul_comm d, Nat.mul_comm c, Nat.mul_comm b, Nat.add_comm _ a,
    Nat.add_comm (_ + _) (256 * b), Nat.add_comm (16777216 * d), ← Nat.add_assoc, ← Nat.add_assoc]

private theorem u8_pair_lt16 (a b : UInt8) : a.toNat + 256 * b.toNat < 2 ^ 16 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_right a.toNat_lt _)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 256 (Nat.le_of_lt_succ b.toNat_lt)) 256)

private theorem bv32_u8_byte_toNat (v : BitVec 32) (s : Nat) :
    (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> s))).toNat = v.toNat / 2 ^ s % 256 := by
  rw [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

private theorem list_splice_length {bs ys : List UInt8} {off : Nat}
    (hoff : off + ys.length ≤ bs.length) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length)).length = bs.length := by
  rw [List.length_append, List.length_append,
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff),
    List.length_drop, Nat.add_sub_cancel' hoff]

public theorem list_splice_getElem? {bs ys : List UInt8} {off j : Nat}
    (hoff : off + ys.length ≤ bs.length) (hj : j < ys.length) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length))[off + j]? = ys[j]? := by
  have hl : (bs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff)
  rw [List.append_assoc, List.getElem?_append_right (hl.symm ▸ Nat.le_add_right off j),
    hl, Nat.add_sub_cancel_left, List.getElem?_append_left hj]

public theorem list_splice_getElem?_outside {bs ys : List UInt8} {off i : Nat}
    (hoff : off + ys.length ≤ bs.length) (_hi : i < bs.length)
    (hout : i < off ∨ off + ys.length ≤ i) :
    (bs.take off ++ ys ++ bs.drop (off + ys.length))[i]? = bs[i]? := by
  have hl : (bs.take off).length = off :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hoff)
  rcases hout with hlt | hge
  · rw [List.getElem?_append_left (by
        rw [List.length_append, hl]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)),
      List.getElem?_append_left (hl.symm ▸ hlt), List.getElem?_take_of_lt hlt]
  · have h1 : off ≤ i := Nat.le_trans (Nat.le_add_right _ _) hge
    have h2 : ys.length ≤ i - off := Nat.le_sub_of_add_le' hge
    rw [List.append_assoc, List.getElem?_append_right (hl.symm ▸ h1), hl,
      List.getElem?_append_right h2, List.getElem?_drop, Nat.sub_sub, Nat.add_sub_cancel' hge]

private theorem list_splice1_eq_set {α : Type _} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    xs.take i ++ [v] ++ xs.drop (i + 1) = xs.set i v := by
  have hl : (xs.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  apply List.ext_getElem
  · rw [List.length_append, List.length_append, hl, List.length_singleton,
      List.length_drop, List.length_set, Nat.add_sub_cancel' hi]
  · intro j hj1 hj2
    rw [List.length_set] at hj2
    rcases Nat.lt_trichotomy j i with hji | rfl | hij
    · have h1 : j < (xs.take i).length := hl.symm ▸ hji
      rw [List.getElem_append_left (by
          rw [List.length_append]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)),
        List.getElem_append_left h1, List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hji)]
    · rw [List.getElem_append_left (by rw [List.length_append, hl]; exact Nat.lt_succ_self j),
        List.getElem_append_right (hl.symm ▸ Nat.le_refl j), List.getElem_set_self]
      simp only [hl, Nat.sub_self, List.getElem_cons_zero]
    · have hle : (xs.take i ++ [v]).length ≤ j := by
        rw [List.length_append, hl, List.length_singleton]; exact hij
      rw [List.getElem_append_right hle, List.getElem_drop,
        List.getElem_set_ne (Nat.ne_of_lt hij)]
      congr 1; rw [List.length_append, hl, List.length_singleton, Nat.add_sub_cancel' hij]

public theorem rdU8_congr {w1 w2 : List UInt8} {off : Nat} (h : w1[off]? = w2[off]?) :
    rdU8 w1 off = rdU8 w2 off := by
  unfold rdU8; rw [h]

public theorem rdU16At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 2, w1[off + k]? = w2[off + k]?) :
    rdU16At w1 off = rdU16At w2 off := by
  have h0 := h 0 (by decide); rw [Nat.add_zero] at h0
  unfold rdU16At rdU8; rw [h0, h 1 (by decide)]

public theorem rdU32At_congr {w1 w2 : List UInt8} {off : Nat}
    (h : ∀ k < 4, w1[off + k]? = w2[off + k]?) :
    rdU32At w1 off = rdU32At w2 off := by
  have h0 := h 0 (by decide); rw [Nat.add_zero] at h0
  unfold rdU32At rdU8; rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

public theorem rdU8_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off < bound) :
    rdU8 w1 off = rdU8 w2 off :=
  rdU8_congr (h off hoff)

public theorem rdU32At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 4 ≤ bound) :
    rdU32At w1 off = rdU32At w2 off :=
  rdU32At_congr fun _ hk => h _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) hoff)

public theorem rdU8_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off < w1.length) : rdU8 (w1 ++ w2) off = rdU8 w1 off :=
  rdU8_congr (List.getElem?_append_left h)

public theorem rdU16At_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off + 2 ≤ w1.length) : rdU16At (w1 ++ w2) off = rdU16At w1 off :=
  rdU16At_congr fun _ hk =>
    List.getElem?_append_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) h)

public theorem rdU32At_append_left {w1 w2 : List UInt8} {off : Nat}
    (h : off + 4 ≤ w1.length) : rdU32At (w1 ++ w2) off = rdU32At w1 off :=
  rdU32At_congr fun _ hk =>
    List.getElem?_append_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk off) h)

@[expose] public def wrU16Bytes (wmem : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  List.take off wmem ++
    [UInt8.ofBitVec (BitVec.setWidth 8 v),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8))] ++
    List.drop (off + 2) wmem

public theorem wrU16Bytes_length {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 2 ≤ wmem.length) :
    (wrU16Bytes wmem off v).length = wmem.length :=
  list_splice_length hoff

public theorem wrU16Bytes_getElem?_ne {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 2 ≤ wmem.length) {i : Nat} (hi : i < off ∨ off + 2 ≤ i) :
    (wrU16Bytes wmem off v)[i]? = wmem[i]? := by
  by_cases hil : i < wmem.length
  · exact list_splice_getElem?_outside hoff hil hi
  · have hge := Nat.le_of_not_lt hil
    rw [List.getElem?_eq_none (wrU16Bytes_length hoff ▸ hge), List.getElem?_eq_none hge]

public theorem rdU16At_wrU16Bytes_self {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 2 ≤ wmem.length) :
    rdU16At (wrU16Bytes wmem off v) off = (v &&& 0xFFFF#32) := by
  let ys : List UInt8 :=
    [UInt8.ofBitVec (BitVec.setWidth 8 v), UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8))]
  have hg (j : Nat) (hj : j < 2) : (wrU16Bytes wmem off v)[off + j]? = ys[j]? :=
    list_splice_getElem? hoff hj
  have h0 := hg 0 (by decide); rw [Nat.add_zero] at h0
  unfold rdU16At rdU8
  rw [h0, hg 1 (by decide)]
  dsimp only [ys, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [show UInt8.toNat (UInt8.ofBitVec (BitVec.setWidth 8 v)) = v.toNat % 256 from by
      rw [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth],
    bv32_u8_byte_toNat v 8, show (2 ^ 8 : Nat) = 256 from rfl,
    ← Nat.mod_mul, BitVec.toNat_ofNat, BitVec.toNat_and,
    show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 * 256 < 2 ^ 32))]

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
  list_splice_length hoff

public theorem wrU32Bytes_getElem?_ne {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) {i : Nat} (hi : i < off ∨ off + 4 ≤ i) :
    (wrU32Bytes wmem off v)[i]? = wmem[i]? := by
  by_cases hil : i < wmem.length
  · exact list_splice_getElem?_outside hoff hil hi
  · have hge := Nat.le_of_not_lt hil
    rw [List.getElem?_eq_none (wrU32Bytes_length hoff ▸ hge), List.getElem?_eq_none hge]

public theorem rdU32At_wrU32Bytes_self {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    rdU32At (wrU32Bytes wmem off v) off = v := by
  let ys : List UInt8 :=
    [UInt8.ofBitVec (BitVec.setWidth 8 v), UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)), UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))]
  have hg (j : Nat) (hj : j < 4) : (wrU32Bytes wmem off v)[off + j]? = ys[j]? :=
    list_splice_getElem? hoff hj
  have h0 := hg 0 (by decide); rw [Nat.add_zero] at h0
  unfold rdU32At rdU8
  rw [h0, hg 1 (by decide), hg 2 (by decide), hg 3 (by decide)]
  dsimp only [ys, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [show UInt8.toNat (UInt8.ofBitVec (BitVec.setWidth 8 v)) = v.toNat % 256 from by
      rw [UInt8.toNat_ofBitVec, BitVec.toNat_setWidth],
    bv32_u8_byte_toNat v 8, bv32_u8_byte_toNat v 16, bv32_u8_byte_toNat v 24,
    show (2 ^ 8 : Nat) = 256 from rfl, show (2 ^ 16 : Nat) = 65536 from rfl,
    show (2 ^ 24 : Nat) = 16777216 from rfl,
    ← Nat.mod_mul, show (256 * 256 : Nat) = 65536 from rfl,
    ← Nat.mod_mul, show (65536 * 256 : Nat) = 16777216 from rfl,
    ← Nat.mod_mul, show (16777216 * 256 : Nat) = 2 ^ 32 from rfl,
    Nat.mod_eq_of_lt v.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]

private theorem rdU32At_wrU32Bytes_of_disjoint {wmem : List UInt8} {off j : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) (hdisj : j + 4 ≤ off ∨ off + 4 ≤ j) :
    rdU32At (wrU32Bytes wmem off v) j = rdU32At wmem j :=
  rdU32At_congr fun k hk => wrU32Bytes_getElem?_ne hoff (hdisj.elim
    (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk j) h))
    (fun h => Or.inr (Nat.le_trans h (Nat.le_add_right j k))))

private theorem dvd_two_pow_of_le {a b : Nat} (h : a ≤ b) : (2 ^ a : Int) ∣ 2 ^ b := by
  exact_mod_cast Nat.pow_dvd_pow 2 h

private theorem u8_ofInt_ediv_eq_ofBitVec {w : Nat} (v : BitVec w) {s : Nat} (hs : s + 8 ≤ w) :
    UInt8.ofNat (v.toInt / (2 ^ s : Int) % 256).toNat =
      UInt8.ofBitVec (BitVec.setWidth 8 (v >>> s)) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 8 (v.toInt / (2 ^ s : Int) % 256).toNat).toNat =
    (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> s))).toNat
  rw [BitVec.toNat_ofNat, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hmod_lt : (v.toInt / (2 ^ s : Int) % 256).toNat < 256 :=
    (Int.toNat_lt (Int.emod_nonneg _ (by decide : (256 : Int) ≠ 0))).mpr
      (Int.emod_lt_of_pos _ (by decide : (0 : Int) < 256))
  rw [Nat.mod_eq_of_lt hmod_lt, show (2 ^ 8 : Nat) = 256 from rfl]
  have hp_ne : ((2 ^ s : Nat) : Int) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  have hgoal : v.toInt / ((2 ^ s : Nat) : Int) % 256 =
      (((v.toNat / 2 ^ s % 256 : Nat)) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases hsign : 2 * v.toNat < 2 ^ w
    · simp only [hsign, ↓reduceIte]; rw [← Int.natCast_ediv]; rfl
    · simp only [hsign, ↓reduceIte]
      have hw : ((2 ^ w : Nat) : Int) = ((2 ^ (w - s) : Nat) : Int) * ((2 ^ s : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Nat.pow_add,
          Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right s 8) hs)]
      have hsub : ((v.toNat : Int) - ((2 ^ w : Nat) : Int)) / ((2 ^ s : Nat) : Int) =
          (v.toNat : Int) / ((2 ^ s : Nat) : Int) - ((2 ^ (w - s) : Nat) : Int) := by
        rw [hw, Int.sub_mul_ediv_right _ _ hp_ne]
      have hdvd256 : (256 : Int) ∣ ((2 ^ (w - s) : Nat) : Int) := by
        change ((2 ^ 8 : Nat) : Int) ∣ ((2 ^ (w - s) : Nat) : Int)
        exact dvd_two_pow_of_le (Nat.le_sub_of_add_le' hs)
      rw [hsub, Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd256, Int.sub_zero, Int.emod_emod,
        ← Int.natCast_ediv]
      rfl
  exact Int.ofNat.inj
    ((Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (256 : Int) ≠ 0))).trans hgoal)

private theorem toBytes2_bv16 (u : BitVec 16) :
    Int.toBytes 2 u.toInt =
      [UInt8.ofBitVec (BitVec.setWidth 8 u),
       UInt8.ofBitVec (BitVec.setWidth 8 (u >>> 8))] := by
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  exact ⟨by simpa using u8_ofInt_ediv_eq_ofBitVec u (s := 0) (by decide),
    u8_ofInt_ediv_eq_ofBitVec u (s := 8) (by decide)⟩

public theorem take_toBytes2_drop_eq_wrU16Bytes {wmem : List UInt8} {off : Nat} (v : BitVec 32) :
    List.take off wmem ++ Int.toBytes 2 (v.truncate 16).toInt ++ List.drop (off + 2) wmem =
      wrU16Bytes wmem off v := by
  rw [toBytes2_bv16, wrU16Bytes]
  have h0 : BitVec.setWidth 8 (v.truncate 16) = BitVec.setWidth 8 v :=
    BitVec.setWidth_setWidth_of_le v (by decide)
  have h1 : BitVec.setWidth 8 (v.truncate 16 >>> 8) = BitVec.setWidth 8 (v >>> 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show (2 ^ 16 : Nat) = 2 ^ 8 * 2 ^ 8 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod]
  rw [h0, h1]

private theorem toBytes1_bv8 (v : BitVec 8) :
    Int.toBytes 1 v.toInt = [UInt8.ofBitVec v] := by
  revert v; decide

public theorem take_toBytes1_drop_eq_set {w : List UInt8} {off : Nat} (hoff : off < w.length)
    (v : BitVec 8) :
    List.take off w ++ Int.toBytes 1 v.toInt ++ List.drop (off + 1) w =
      w.set off (UInt8.ofBitVec v) := by
  rw [toBytes1_bv8, list_splice1_eq_set w off _ hoff]

public theorem int_ofBytes_take1_drop_eq_rdU8 {w : List UInt8} {off : Nat}
    (hoff : off + 1 ≤ w.length) :
    BitVec.ofInt 8 (Int.ofBytes (List.take 1 (List.drop off w))) =
      BitVec.ofNat 8 (rdU8 w off).toNat := by
  rw [List.drop_eq_getElem_cons hoff, List.take_succ_cons, List.take_zero, ofBytes_one_uint8,
    rdU8, List.getElem?_eq_getElem hoff, Option.getD_some]

public theorem int_ofBytes_take2_drop_eq_rdU16At {w : List UInt8} {off : Nat}
    (hoff : off + 2 ≤ w.length) :
    BitVec.ofInt 16 (Int.ofBytes (List.take 2 (List.drop off w))) =
      BitVec.ofNat 16 (rdU16At w off).toNat := by
  have h0l : off < w.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff
  rw [List.drop_eq_getElem_cons h0l, List.take_succ_cons,
    List.drop_eq_getElem_cons hoff, List.take_succ_cons, List.take_zero]
  dsimp only [Int.ofBytes, List.foldr]
  rw [Int.zero_mul, Int.zero_add, Int.mul_comm _ 256, Int.add_comm,
    show (256 : Int) = (256 : Nat) from rfl, ← Int.natCast_mul, ← Int.natCast_add,
    BitVec.ofInt_natCast]
  unfold rdU16At rdU8
  rw [List.getElem?_eq_getElem h0l, List.getElem?_eq_getElem hoff, Option.getD_some,
    Option.getD_some, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (u8_pair_lt16 _ _) (by decide : 2 ^ 16 < 2 ^ 32))]

private theorem toBytes4_bv32 (v : BitVec 32) :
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
  have h0 : off < w.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hoff
  have h1 : off + 1 < w.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 4) off) hoff
  have h2 : off + 2 < w.length :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 4) off) hoff
  rw [List.drop_eq_getElem_cons h0, List.take_succ_cons,
    List.drop_eq_getElem_cons h1, List.take_succ_cons,
    List.drop_eq_getElem_cons h2, List.take_succ_cons,
    List.drop_eq_getElem_cons hoff, List.take_succ_cons, List.take_zero]
  dsimp only [rdU32At, rdU8]
  rw [List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hoff,
    Option.getD_some, Option.getD_some, Option.getD_some, Option.getD_some]
  dsimp only [Int.ofBytes, List.foldr]
  rw [Int.zero_mul, Int.zero_add, show (256 : Int) = (256 : Nat) from rfl,
    ← Int.natCast_mul, ← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_add,
    ← Int.natCast_mul, ← Int.natCast_add, BitVec.ofInt_natCast, nat_horner4]

public theorem baseRecWf_k_le5 {wmem : List UInt8} {baseOff curVars b : Nat}
    {vals : List (BitVec 8)} (hwf : BaseRecWf wmem baseOff curVars vals b) :
    baseRecK wmem baseOff b ≤ 5 := by
  rcases hwf with ⟨_, hw⟩
  by_cases h1 : baseRecKind wmem baseOff b = 1
  · simp only [h1, ↓reduceIte] at hw; exact hw.1 ▸ (by decide)
  · simp only [h1, ↓reduceIte] at hw
    rcases hw.1 with ⟨_, h2⟩ | ⟨_, _, h5⟩
    · exact h2 ▸ (by decide)
    · exact h5

public theorem baseRec_congr {w1 w2 : List UInt8} {baseOff b : Nat}
    (hRec : ∀ j < 32, w1[baseOff + 32 * b + j]? = w2[baseOff + 32 * b + j]?)
    (hk5 : baseRecK w2 baseOff b ≤ 5) :
    baseRecKind w1 baseOff b = baseRecKind w2 baseOff b ∧
    baseRecK w1 baseOff b = baseRecK w2 baseOff b ∧
    baseRecRhs w1 baseOff b = baseRecRhs w2 baseOff b ∧
    baseRecVars w1 baseOff b = baseRecVars w2 baseOff b := by
  have h8 (j : Nat) (hj : j < 32) : rdU8 w1 (baseOff + 32 * b + j) =
      rdU8 w2 (baseOff + 32 * b + j) := rdU8_congr (hRec j hj)
  have hknd : baseRecKind w1 baseOff b = baseRecKind w2 baseOff b := by
    have h := congrArg UInt8.toNat (h8 0 (by decide)); rwa [Nat.add_zero] at h
  have hkk : baseRecK w1 baseOff b = baseRecK w2 baseOff b :=
    congrArg UInt8.toNat (h8 1 (by decide))
  have hrhs : baseRecRhs w1 baseOff b = baseRecRhs w2 baseOff b :=
    congrArg (fun x : UInt8 => BitVec.ofNat 8 x.toNat) (h8 2 (by decide))
  refine ⟨hknd, hkk, hrhs, ?_⟩
  dsimp only [baseRecVars]; change (List.range (baseRecK w1 baseOff b)).map _ = _
  rw [hkk]; refine List.map_congr_left fun t ht => ?_
  have ht4 : t ≤ 4 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (List.mem_range.mp ht) hk5)
  exact congrArg BitVec.toNat (rdU32At_congr fun j hj => by
    rw [Nat.add_assoc (baseOff + 32 * b), Nat.add_assoc (baseOff + 32 * b)]
    exact hRec (12 + 4 * t + j) (Nat.add_lt_add_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ht4) 12) hj))

public theorem baseRecWf_congr {w1 w2 : List UInt8} {baseOff curVars b : Nat}
    {vals : List (BitVec 8)}
    (hRec : ∀ j < 32, w1[baseOff + 32 * b + j]? = w2[baseOff + 32 * b + j]?)
    (hwf : BaseRecWf w2 baseOff curVars vals b) :
    BaseRecWf w1 baseOff curVars vals b := by
  obtain ⟨hknd, hkk, hrhs, hvars⟩ := baseRec_congr hRec (baseRecWf_k_le5 hwf)
  have hv0 : rdU32At w1 (baseOff + 32 * b + 12) = rdU32At w2 (baseOff + 32 * b + 12) :=
    rdU32At_congr fun j hj => by
      rw [Nat.add_assoc]; exact hRec (12 + j) (Nat.lt_trans (Nat.add_lt_add_left hj 12) (by decide))
  dsimp only [BaseRecWf] at hwf ⊢
  rw [hknd, hkk, hrhs, hvars, hv0]; exact hwf

public theorem derivStep_congr {w1 w2 : List UInt8} {sc bound : Nat}
    (heq : ∀ i < bound, w1[i]? = w2[i]?)
    (hbd : sc + 12 + 4 * ((rdU16At w2 (sc + 4)).toNat + derivStepOutK w2 sc) ≤ bound) :
    rdU16At w1 (sc + 4) = rdU16At w2 (sc + 4) ∧
    derivStepOutK w1 sc = derivStepOutK w2 sc ∧
    derivStepRhs w1 sc = derivStepRhs w2 sc ∧
    derivStepOutVars w1 sc = derivStepOutVars w2 sc := by
  have h12 : sc + 12 ≤ bound := Nat.le_trans (Nat.le_add_right _ _) hbd
  have hns : rdU16At w1 (sc + 4) = rdU16At w2 (sc + 4) :=
    rdU16At_congr fun j hj => heq _ (Nat.lt_of_lt_of_le (by
      rw [Nat.add_assoc]
      exact Nat.add_lt_add_left (Nat.lt_trans (Nat.add_lt_add_left hj 4) (by decide)) sc) h12)
  have hok : derivStepOutK w1 sc = derivStepOutK w2 sc :=
    congrArg UInt8.toNat (rdU8_eq_of_lt heq
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 6 < 12) sc) h12))
  have hrhs : derivStepRhs w1 sc = derivStepRhs w2 sc :=
    congrArg (fun x : UInt8 => BitVec.ofNat 8 x.toNat) (rdU8_eq_of_lt heq
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 7 < 12) sc) h12))
  refine ⟨hns, hok, hrhs, ?_⟩
  dsimp only [derivStepOutVars]; change (List.range (derivStepOutK w1 sc)).map _ = _
  rw [hns, hok]; refine List.map_congr_left fun t ht => ?_
  have htt : t < derivStepOutK w2 sc := List.mem_range.mp ht
  exact congrArg BitVec.toNat (rdU32At_eq_of_lt heq (Nat.le_trans (by
    rw [Nat.add_assoc, ← Nat.mul_succ, Nat.add_assoc (sc + 12), ← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left htt _)) _) hbd))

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
  have hoff : gmOff + 4 * b0 + 4 ≤ wmem.length :=
    Nat.le_trans (nat_add_mul_le_of_lt hb0) hGmBnd
  dsimp only [GotMaskSound]
  intro b hb hkb' midx hmidx hbit
  have hRec : ∀ j < 32, w'[baseOff + 32 * b + j]? = wmem[baseOff + 32 * b + j]? :=
    fun j hj => wrU32Bytes_getElem?_ne hoff (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (Nat.le_trans (nat_add_mul_le_of_lt hb) (Nat.le_trans hBaseBnd (Nat.le_add_right _ _)))))
  have hkndE : baseRecKind w' baseOff b = baseRecKind wmem baseOff b := by
    have h := congrArg UInt8.toNat (rdU8_congr (hRec 0 (by decide))); rwa [Nat.add_zero] at h
  have hkb : baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 := hkndE ▸ hkb'
  obtain ⟨_, hkE, hrhsE, hvarsE⟩ := baseRec_congr hRec (hkLe5 b hb hkb)
  rw [hkE] at hmidx; rw [hrhsE, hvarsE]
  by_cases hbe : b = b0
  · subst hbe
    rw [rdU32At_wrU32Bytes_self hoff] at hbit
    have hpow : 2 ^ baseRecK wmem baseOff b ≤ 32 :=
      Nat.pow_le_pow_right (by decide) (hkLe5 b hb hkb)
    have hshl : (1#32 <<< BitVec.ofNat 32 mask).getLsbD midx = decide (midx = mask) := by
      have hdec : ∀ m0 k0 : Fin 32,
          (1#32 <<< BitVec.ofNat 32 m0.1).getLsbD k0.1 = decide (k0.1 = m0.1) := by decide
      exact hdec ⟨mask, Nat.lt_of_lt_of_le hMaskLt hpow⟩ ⟨midx, Nat.lt_of_lt_of_le hmidx hpow⟩
    rw [BitVec.getLsbD_or, hshl] at hbit
    cases hme : decide (midx = mask)
    · rw [hme, Bool.or_false] at hbit; exact hSound b hb hkb midx hmidx hbit
    · have hmeq := of_decide_eq_true hme; subst hmeq; exact ⟨hPop, hEnt⟩
  · have hdisj : gmOff + 4 * b + 4 ≤ gmOff + 4 * b0 ∨ gmOff + 4 * b0 + 4 ≤ gmOff + 4 * b :=
      (Nat.lt_or_gt_of_ne hbe).elim
        (fun h => Or.inl (nat_add_mul_le_of_lt h)) (fun h => Or.inr (nat_add_mul_le_of_lt h))
    rw [rdU32At_wrU32Bytes_of_disjoint hoff hdisj] at hbit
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
    ⟨wmem, P ⋆ R, hoff, hw64, by fperm hm, hk⟩)

public theorem wasm_vg_rd16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase off : BitVec 64} {wmem : List UInt8} {m : Mem 64}
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hoff : off.toNat + 2 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU16At wmem off.toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd16" (Arg.var memBase, Arg.var off, ()) k) m :=
  wp_call_of_spec _ _ (hRd16 (memBase, off, ()) m _ X
    ⟨wmem, P ⋆ R, hoff, hw64, by fperm hm, hk⟩)

public theorem wasm_vg_rd8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {P R : Mem 64 → Prop} {memBase off : BitVec 64} {wmem : List UInt8} {m : Mem 64}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hoff : off.toNat + 1 ≤ wmem.length) (hw64 : wmem.length < 2 ^ 64)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 wmem off.toNat).toNat, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m :=
  wp_call_of_spec _ _ (hRd8 (memBase, off, ()) m _ X
    ⟨wmem, P ⋆ R, hoff, hw64, by fperm hm, hk⟩)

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

/-! ## 3. `XgHdrInv` Projections & `SearchPrepMem` Framing Adapters -/

public theorem XgHdrInv.toSparse {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) : SearchSparseInv F0 h vs :=
  ⟨F_cur, hx.inv⟩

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
    have hlt_neg : l ^^^ 1 < 2 * h.cur_vars.toNat := Common.nat_xor1_lt hl
    have htrue : vs.values[l ^^^ 1]?.getD 0#8 = 1#8 := (hx.inv.witness.vals_neg_iff l hl).mp hfl
    have hlv := hx.inv.witness.vals_lvl_le (l ^^^ 1) hlt_neg htrue
    rw [hx.level0] at hlv
    exact hx.inv.witness.vals_level0_sound (l ^^^ 1) hlt_neg htrue (Nat.eq_zero_of_le_zero hlv)

public theorem preprocessArrs_has_watchBase : watchBaseArrs ⊆ preprocessArrs := by decide
public theorem preprocessArrs_has_hasTernary : hasTernaryArrs ⊆ preprocessArrs := by decide
public theorem preprocessArrs_has_mark : ArrayFieldTag.mark ∈ preprocessArrs := by decide
public theorem preprocessArrs_has_values : ArrayFieldTag.values ∈ preprocessArrs := by decide

public theorem arenaOk_of_bounds {h : FullHdr} {vs : ArrVals}
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs) : ArenaOk h vs.arena where
  len_le := hb.dense.arena_len_le
  cap := hl .arena (by decide)
  cap_lt := Nat.lt_trans hb.dense.arena_cap_lt (by decide)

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
  exact ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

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
  fperm hm

/-! ## 4. Shared BitVec & Mark-Zero Helpers -/

public theorem bv64_add_nat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat :=
  Common.bv64_add_toNat h

public theorem bv64_add_nat_k (x : BitVec 64) (k : Nat) (hk : x.toNat + k < 2 ^ 64) :
    (x + BitVec.ofNat 64 k).toNat = x.toNat + k :=
  Common.bv64_add_off_toNat k hk

public theorem bv64_add_c (a b : BitVec 64) (n : Nat)
    (hbn : b.toNat = n := by decide) (h : a.toNat + n < 2 ^ 64) :
    (a + b).toNat = a.toNat + n :=
  hbn ▸ Common.bv64_add_toNat (hbn.symm ▸ h)

public theorem bv64_add_nat_eq (a : Nat) (b : BitVec 64) :
    BitVec.ofNat 64 a + b = BitVec.ofNat 64 (a + b.toNat) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod])

public theorem bv64_ofNat_add (n : Nat) (b : BitVec 64) (k : Nat)
    (hbk : b.toNat = k := by decide) :
    BitVec.ofNat 64 n + b = BitVec.ofNat 64 (n + k) :=
  hbk ▸ bv64_add_nat_eq n b

public theorem bv64_add_base_eq (memBase : BitVec 64) (a : Nat) (b : BitVec 64) :
    memBase + BitVec.ofNat 64 a + b = memBase + BitVec.ofNat 64 (a + b.toNat) := by
  rw [BitVec.add_assoc, bv64_add_nat_eq]

public theorem bv64_mul2_nat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a * 2).toNat = 2 * a.toNat := by
  rw [BitVec.toNat_mul, show (2 : BitVec 64).toNat = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv64_mul4_nat (a : BitVec 64) (h : a.toNat < 2 ^ 61) :
    (a * 4).toNat = a.toNat * 4 := by
  rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt
    (Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide : 2 ^ 61 * 4 < 2 ^ 64))]

public theorem bv64_rec_eq (baseOff b : BitVec 64)
    (h : baseOff.toNat + 32 * b.toNat < 2 ^ 64) :
    (baseOff + b * 32).toNat = baseOff.toNat + 32 * b.toNat := by
  have hm : (b * 32).toNat = 32 * b.toNat := by
    rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)]
  rw [BitVec.toNat_add, hm, Nat.mod_eq_of_lt h]

public theorem bv_sw32_nat (a : BitVec 64) (h : a.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 a).toNat = a.toNat :=
  Common.bv64_setWidth32_toNat h

public theorem bv_sw64_nat (a : BitVec 32) :
    (BitVec.setWidth 64 a).toNat = a.toNat :=
  Common.bv32_setWidth64_toNat a

public theorem bv64_sw32_nat (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n)).toNat = n := by
  rw [Common.bv32_setWidth64_toNat, Common.bv32_ofNat_toNat hn]

public theorem bv32_ofNat_u8 (n : Nat) (hn : n < 256) :
    BitVec.ofNat 32 n = (BitVec.ofNat 8 n).setWidth 32 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])

public theorem bv32_ofNat_u8_toNat (x : UInt8) :
    (BitVec.ofNat 32 x.toNat).toNat = x.toNat :=
  Common.bv32_ofNat_toNat (Nat.lt_trans x.toNat_lt (by decide))

public theorem bv64_ofNat_toNat_id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

public theorem rdU16At_lt16 (wmem : List UInt8) (off : Nat) :
    (rdU16At wmem off).toNat < 2 ^ 16 := by
  dsimp only [rdU16At]
  rw [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans (u8_pair_lt16 _ _) (by decide : 2 ^ 16 < 2 ^ 32))]
  exact u8_pair_lt16 _ _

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

/-- Opaque proposition wrapper preventing `Grind.Sym` from substituting cut continuations. -/
public structure OpaqueEq {α : Type} (a b : α) : Prop where
  eq : a = b

public theorem wp_slice_opaque {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {α : Type} {f : α → Expr Val Cont rs} {e : Expr Val Cont rs} {k0 : α}
    (heq : e = f k0) (h : ∀ k : α, OpaqueEq k k0 → wp Γ Q X (f k) m) : wp Γ Q X e m :=
  heq ▸ h k0 ⟨rfl⟩

public theorem wp_slice_opaque2 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {α β : Type} {f : α → β → Expr Val Cont rs} {e : Expr Val Cont rs}
    {k1 : α} {k2 : β} (heq : e = f k1 k2)
    (h : ∀ a b, OpaqueEq a k1 → OpaqueEq b k2 → wp Γ Q X (f a b) m) : wp Γ Q X e m :=
  heq ▸ h k1 k2 ⟨rfl⟩ ⟨rfl⟩

public theorem wp_slice_opaque3 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {α β γ : Type} {f : α → β → γ → Expr Val Cont rs} {e : Expr Val Cont rs}
    {k1 : α} {k2 : β} {k3 : γ} (heq : e = f k1 k2 k3)
    (h : ∀ a b c, OpaqueEq a k1 → OpaqueEq b k2 → OpaqueEq c k3 → wp Γ Q X (f a b c) m) :
    wp Γ Q X e m :=
  heq ▸ h k1 k2 k3 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
