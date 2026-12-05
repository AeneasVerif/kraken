/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Kitten.Base
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.InternalBase
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_backtrack
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_propagate
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_analyze
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1FlipHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K2Base
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# Shared Invariants, Memory View, & Post Helpers for `kitten_solve` (`Proofs.Kitten.K2Solve`)

Provides the `K2SolveMem` view, `assump` pointer lemma, solve-loop invariants
(`K2LvlUpper`, `K2TopNonempty`, `K2AssumpBelow`, `K2FreeDecLate`, `K2SolveFrame`,
`K2SolveLoopInv`), pure preservation lemmas for prelude/decision/propagate/analyze/lvl0 steps,
and postcondition assembly helpers (`0` `Proof.*` imports, `0` `public section`,
`set_option framecalc.check true`, `<= 100` cols).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std Std.Sat Std.ExtHashMap
open scoped LeanQbe.T.FC
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten

/-! ## 1. `K2SolveMem` View & Pointer Helpers -/

@[expose] public def kittenSolveRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQNext)) ks.qnext ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQStamp)) ks.qstampArr ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAna)) ks.ana ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oKl)) ks.kl ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWHead)) ks.whead ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWLink))
    (kittenInterleave ks.wnext ks.wblit) ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oWTail)) ks.wtail ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena

@[expose, reducible] public def K2SolveMem (E : KittenSub) (kPtr : BitVec 64)
    (ks : KittenState) (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
            (Eq (h.At hp) ⋆ (kittenSolveRest E kPtr ks ⋆ R))))))

private theorem k2s_pull5 {A0 A1 A2 A3 A4 A5 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ R)))))) =
      (A5 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ R)))))) := by
  rw [k1f_pull4 (A0 := A1), k1f_pull1]

private theorem k2s_pull7 {A0 A1 A2 A3 A4 A5 A6 A7 R : Mem 64 → Prop} :
    (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ (A7 ⋆ R)))))))) =
      (A7 ⋆ (A0 ⋆ (A1 ⋆ (A2 ⋆ (A3 ⋆ (A4 ⋆ (A5 ⋆ (A6 ⋆ R)))))))) := by
  rw [k1f_pull4 (A0 := A3), k1f_pull2 (A0 := A1), k1f_pull1]

private theorem kittenMem_eq_solve_inner (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState) :
    kittenMem E kPtr ks =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oQPrev)) ks.qprev ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oAssump)) ks.assump ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                kittenSolveRest E kPtr ks))))) := by
  unfold kittenMem kittenSolveRest; simp only [sep_assoc]
  congr 1
  rw [k1f_pull2]; congr 1
  rw [k2s_pull5]; congr 1
  rw [k2s_pull7]; congr 1
  rw [k2s_pull7]

public theorem kittenMem_eq_solve (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop) :
    (kittenMem E kPtr ks ⋆ (Eq (h.At hp) ⋆ R)) = K2SolveMem E kPtr ks h hp R := by
  rw [kittenMem_eq_solve_inner]; unfold K2SolveMem; simp only [sep_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1
  rw [k1f_pull1]

public theorem k2_ptr_assump (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (9 : BitVec 32) * E.mv32) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oAssump) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_mv32_toNat hE
  unfold KittenSub.oAssump; grind

public theorem k2_solve_hdr_set_lvl (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (8 / 4) x = kittenHdrWords { ks with lvl := x } := rfl

public theorem k2_solve_hdr_set_prop (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (12 / 4) x = kittenHdrWords { ks with prop := x } := rfl

public theorem k2_solve_hdr_set_trl_end (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (16 / 4) x = kittenHdrWords { ks with trl_end := x } := rfl

public theorem k2_solve_hdr_set_unass (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (20 / 4) x = kittenHdrWords { ks with unass := x } := rfl

public theorem k2_solve_hdr_set_incons (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (24 / 4) x = kittenHdrWords { ks with incons := x } := rfl

public theorem k2_solve_hdr_set_qsearch (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (36 / 4) x = kittenHdrWords { ks with qsearch := x } := rfl

public theorem k2_solve_hdr_set_tick_lim (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (48 / 4) x = kittenHdrWords { ks with tick_lim := x } := rfl

public theorem k2_solve_hdr_set_status (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (72 / 4) x = kittenHdrWords { ks with status := x } := rfl

public theorem k2_solve_hdr_set_fail_cid (ks : KittenState) (x : BitVec 32) :
    (kittenHdrWords ks).set (104 / 4) x =
      kittenHdrWords { ks with hdrTail := ks.hdrTail.set 1 x } := rfl

/-! ## 2. Pure Solve-Loop Invariants & Preservation Lemmas -/

@[expose] public def K2LvlUpper (ks : KittenState) : Prop :=
  ∀ L0, ks.nassump.toNat < L0 → L0 ≤ ks.lvl.toNat →
    ∃ i < ks.trl_end.toNat, (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = L0

@[expose] public def K2TopNonempty (ks : KittenState) (confl : BitVec 32) : Prop :=
  confl ≠ 0xFFFFFFFF#32 → 0 < ks.lvl.toNat →
    ∃ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = ks.lvl.toNat

@[expose] public def K2AssumpBelow (ks : KittenState) : Prop :=
  ∀ j < ks.nassump.toNat, j < ks.lvl.toNat →
    ks.vals[(ks.assump[j]?.getD 0#32).toNat]? = some 1#8 ∧
    (ks.lvlArr[(ks.assump[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ j + 1

@[expose] public def K2FreeDecLate (ks : KittenState) : Prop :=
  ∀ p < ks.trl_end.toNat,
    0 < (ks.lvlArr[(ks.trl[p]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
    ks.rsn[(ks.trl[p]?.getD 0#32).toNat / 2]?.getD 0#32 = 0xFFFFFFFF#32 →
    (ks.trl[p]?.getD 0#32).toNat ∉ kittenAssumpLits ks →
    ∀ a ∈ kittenAssumpLits ks, ∃ q < p, (ks.trl[q]?.getD 0#32).toNat = a

public structure K2SolveFrame (L : KittenLayout) (ks0 ks : KittenState) : Prop where
  nv : ks.nv = ks0.nv
  tail : kittenTailEq L ks0 ks
  nassump : ks.nassump = ks0.nassump
  assump : ks.assump = ks0.assump
  neq : ks.neq = ks0.neq

public theorem K2SolveFrame.trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h1 : K2SolveFrame L ks0 ks1) (h2 : K2SolveFrame L ks1 ks2) : K2SolveFrame L ks0 ks2 :=
  ⟨h2.nv.trans h1.nv, kittenTailEq_trans h1.tail h2.tail,
   h2.nassump.trans h1.nassump, h2.assump.trans h1.assump, h2.neq.trans h1.neq⟩

public structure K2SolveLoopInv (L : KittenLayout) (P : (Nat → Bool) → Prop)
    (ks0 ks : KittenState) (confl : BitVec 32) : Prop where
  inv : KittenInv L P ks
  sync : KittenTrailSynced ks
  frame : K2SolveFrame L ks0 ks
  lvlup : K2LvlUpper ks
  topne : K2TopNonempty ks confl
  assumpBelow : K2AssumpBelow ks
  late : K2FreeDecLate ks
  confl_ok : confl ≠ 0xFFFFFFFF#32 →
    confl.toNat < ks.nc.toNat ∧ ∀ l ∈ kittenClauseLits ks confl.toNat, ks.vals[l]? = some 2#8

public theorem k2_lvl_le_nassump_add_trl_end {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hup : K2LvlUpper ks) :
    ks.lvl.toNat ≤ ks.nassump.toNat + ks.trl_end.toNat := by
  have hstep : ∀ d, ks.nassump.toNat + d ≤ ks.lvl.toNat → 0 < d →
      ∃ i < ks.trl_end.toNat, d - 1 ≤ i ∧
        (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
          ks.nassump.toNat + d := by
    intro d; induction d with
    | zero => intro _ hz; omega
    | succ d ih =>
      intro hle _
      obtain ⟨i, hi, hiv⟩ := hup (ks.nassump.toNat + (d + 1)) (by omega) hle
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨i, hi, Nat.zero_le _, hiv⟩
      · obtain ⟨j, hj, hj_le, hjv⟩ := ih (by omega) (Nat.pos_of_ne_zero hd0)
        refine ⟨i, hi, ?_, hiv⟩
        by_cases hlt : d ≤ i
        · omega
        · exfalso; have hm := hinv.assign.trl_lvl_mono i j (by omega) hj
          rw [hiv, hjv] at hm; omega
  by_cases hle : ks.lvl.toNat ≤ ks.nassump.toNat
  · omega
  · obtain ⟨i, hi, hge, _⟩ := hstep (ks.lvl.toNat - ks.nassump.toNat) (by omega) (by omega)
    omega

public theorem k2_inv_set_lvl {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) (v : BitVec 32)
    (hvl : ∀ w < ks.nv.toNat, (ks.lvlArr[w]?.getD 0#32).toNat ≤ v.toNat) :
    KittenInv L P { ks with lvl := v } :=
  ⟨hinv.heff, { hinv.shapes with }, kittenClausesOk_cast hinv.clauses, hinv.watches,
   { hinv.assign with trl_lvl_le := hvl }, hinv.reasons⟩

public theorem k2_inv_set_tick_lim {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) (v : BitVec 32) : KittenInv L P { ks with tick_lim := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem k2_inv_set_qsearch {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) (v : BitVec 32) : KittenInv L P { ks with qsearch := v } :=
  kittenInv_cast hinv { hinv.shapes with }

public theorem k2_inv_set_fail_cid {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) {cid : BitVec 32}
    (hcid : cid = 0xFFFFFFFF#32 ∨ cid.toNat < ks.nc.toNat) :
    KittenInv L P { ks with hdrTail := ks.hdrTail.set 1 cid } := by
  have hlen : ks.hdrTail.length = 7 := hinv.shapes.hdrTail_len
  have h1 : 1 < ks.hdrTail.length := by omega
  have h4 : (ks.hdrTail.set 1 cid)[4]? = ks.hdrTail[4]? := List.getElem?_set_ne (by decide)
  refine ⟨hinv.heff, { hinv.shapes with hdrTail_len := by simp [hlen] }, ?_,
    hinv.watches, { hinv.assign with }, hinv.reasons⟩
  refine { hinv.clauses with
    nunits_le := by dsimp only; rw [h4]; exact hinv.clauses.nunits_le
    units_ok := fun ui hui => by
      dsimp only at hui ⊢; rw [h4] at hui; exact hinv.clauses.units_ok ui hui
    fail_cid_ok := by dsimp only; rw [List.getElem?_set_self h1, Option.getD_some]; exact hcid }

public theorem k2_tailEq_set_hdr {L : KittenLayout} {ks : KittenState}
    (v_lvl v_inc v_qs v_tl v_st : BitVec 32) :
    kittenTailEq L ks
      { ks with
        lvl := v_lvl, incons := v_inc, qsearch := v_qs, tick_lim := v_tl, status := v_st } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem k2_tailEq_set_fail_cid {L : KittenLayout} {ks : KittenState} (cid : BitVec 32) :
    kittenTailEq L ks { ks with hdrTail := ks.hdrTail.set 1 cid } :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem k2_mem_assumpLits_of_lt {ks : KittenState}
    (hlen : ks.nassump.toNat ≤ ks.assump.length) {i : Nat} (hi : i < ks.nassump.toNat) :
    (ks.assump[i]?.getD 0#32).toNat ∈ kittenAssumpLits ks := by
  unfold kittenAssumpLits; rw [List.mem_map]; refine ⟨ks.assump[i]?.getD 0#32, ?_, rfl⟩
  rw [List.mem_take_iff_getElem]
  exact ⟨i, by omega, by simp [List.getElem?_eq_getElem (by omega : i < ks.assump.length)]⟩

public theorem k2_assumpBelow_all {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) (hab : K2AssumpBelow ks) (hge : ks.nassump.toNat ≤ ks.lvl.toNat) :
    ∀ a ∈ kittenAssumpLits ks, ks.vals[a]? = some 1#8 := by
  intro a ha
  simp only [kittenAssumpLits, List.mem_map, List.mem_take_iff_getElem] at ha
  obtain ⟨ab, ⟨ia, hia, hab_eq⟩, rfl⟩ := ha
  have hlen : ks.nassump.toNat ≤ ks.assump.length := by
    rw [hinv.shapes.assump_len]; exact hinv.clauses.nassump_le
  have hget := (hab ia (by omega) (by omega)).1
  rw [List.getElem?_eq_getElem (by omega : ia < ks.assump.length), Option.getD_some] at hget
  rw [← hab_eq]; exact hget

public theorem k2_trl_idx_eq_of_val {L : KittenLayout} {P : (Nat → Bool) → Prop} {ks : KittenState}
    (hinv : KittenInv L P ks) {p q : Nat} (hp : p < ks.trl_end.toNat) (hq : q < ks.trl_end.toNat)
    (heq : (ks.trl[p]?.getD 0#32).toNat = (ks.trl[q]?.getD 0#32).toNat) : p = q := by
  by_cases hpq : p = q
  · exact hpq
  · exfalso; exact kitten_trl_nodup_var_ne hinv.shapes hinv.clauses.nv_le hinv.assign hp hq hpq
      (congrArg (· / 2) heq)

public theorem k2_vals_some {E : KittenSub} {ks : KittenState} (hsh : ks.ShapesOk E)
    {i : Nat} (hi : i < 2 * E.effV) {b : BitVec 8} (h : ks.vals[i]?.getD 0#8 = b) :
    ks.vals[i]? = some b := by
  have hlt : i < ks.vals.length := by rw [hsh.vals_len]; exact hi
  rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h
  rw [List.getElem?_eq_getElem hlt, h]

public theorem k2_bv32_shl1_or_bit {nv effV : Nat} {v ph : BitVec 32}
    (hv : v.toNat < nv) (hnv : nv ≤ effV) (heff : effV ≤ 8192) (hph : ph.toNat < 2) :
    ((v <<< (1 : Nat)) ||| ph).toNat = 2 * v.toNat + ph.toNat ∧
      ((v <<< (1 : Nat)) ||| ph).toNat < 2 * nv := by
  have h01 : ph = 0#32 ∨ ph = 1#32 := by grind
  rcases h01 with rfl | rfl
  · grind
  · have hor : (v <<< (1 : Nat) ||| 1#32).toNat = 2 * v.toNat + 1 := by
      apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind
    grind

public theorem k2_inc_lvl_sat_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} (hL : L.Valid) (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hframe : K2SolveFrame L ks0 ks) (hab : K2AssumpBelow ks) (hlate : K2FreeDecLate ks)
    (hlvl_lt : ks.lvl.toNat < ks.nassump.toNat)
    (hsat : ks.vals[(ks.assump[ks.lvl.toNat]?.getD 0#32).toNat]? = some 1#8) :
    let ks' := { ks with lvl := ks.lvl + 1#32 }
    K2SolveLoopInv L P ks0 ks' 0xFFFFFFFF#32 := by
  intro ks'
  have hmL := hL.2.1; have hmE := hinv.heff; have hna := hinv.clauses.nassump_le
  have hna_le8 : ks.nassump.toNat ≤ 8192 := by
    have heff_eq : (kittenSubOf L ks.max_v.toNat).effV = ks.max_v.toNat := kittenSubOf_effV hmE
    omega
  have hlvl1 : (ks.lvl + 1#32).toNat = ks.lvl.toNat + 1 := by bv_omega
  have hinv' := k2_inv_set_lvl hinv (ks.lvl + 1#32) fun w hw => by
    change (ks.lvlArr[w]?.getD 0#32).toNat ≤ (ks.lvl + 1#32).toNat
    rw [hlvl1]; have := hinv.assign.trl_lvl_le w hw; omega
  refine ⟨hinv', kittenTrailSynced_cast hsync,
    K2SolveFrame.trans hframe ⟨rfl, k2_tailEq_set_hdr _ _ _ _ _, rfl, rfl, rfl⟩,
    fun L0 hgt hle => by dsimp only [ks'] at hgt hle; rw [hlvl1] at hle; omega,
    fun h => absurd rfl h,
    fun j hj1 hj2 => by
      dsimp only [ks'] at hj1 hj2 ⊢; rw [hlvl1] at hj2
      by_cases hje : j = ks.lvl.toNat
      · subst hje
        have ha_lt := hinv.clauses.assump_ok ks.lvl.toNat hlvl_lt
        have hvl := hinv.assign.trl_lvl_le
          ((ks.assump[ks.lvl.toNat]?.getD 0#32).toNat / 2) (by omega)
        exact ⟨hsat, by omega⟩
      · exact hab j hj1 (by omega),
    hlate, fun h => absurd rfl h⟩

public theorem k2_decide_step_preserves {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} (hL : L.Valid) (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hframe : K2SolveFrame L ks0 ks) (hup : K2LvlUpper ks) (hab : K2AssumpBelow ks)
    (hlate : K2FreeDecLate ks) {lit : BitVec 32} (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hun : ks.vals[lit.toNat]? = some 0#8)
    (hcase : (ks.lvl.toNat < ks.nassump.toNat ∧ lit = ks.assump[ks.lvl.toNat]?.getD 0#32) ∨
      ks.nassump.toNat ≤ ks.lvl.toNat) :
    let ks' := kittenAssignStep { ks with lvl := ks.lvl + 1#32 } lit 0xFFFFFFFF#32
    KittenInv L P ks' ∧ KittenTrailSynced ks' ∧ K2SolveFrame L ks0 ks' ∧
    K2LvlUpper ks' ∧
    (0 < ks'.lvl.toNat → ∃ i < ks'.trl_end.toNat,
      (ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = ks'.lvl.toNat) ∧
    K2AssumpBelow ks' ∧ K2FreeDecLate ks' := by
  intro ks'; have hmL := hL.2.1; have hmE := hinv.heff
  have hnv := hinv.clauses.nv_le; have hna := hinv.clauses.nassump_le
  have hnv_le8 : ks.nv.toNat ≤ 8192 ∧ ks.nassump.toNat ≤ 8192 := by
    have heff_eq : (kittenSubOf L ks.max_v.toNat).effV = ks.max_v.toNat := kittenSubOf_effV hmE
    omega
  have hle_te := k2_lvl_le_nassump_add_trl_end hinv hup; have hte_le := hinv.assign.trl_end_le
  have hlvl1_nat : (ks.lvl + 1#32).toNat = ks.lvl.toNat + 1 := by bv_omega
  have hlvl1_ne0 : ks.lvl + 1#32 ≠ 0#32 := by grind
  have hinv1 := k2_inv_set_lvl hinv (ks.lvl + 1#32) fun v hv => by
    change (ks.lvlArr[v]?.getD 0#32).toNat ≤ (ks.lvl + 1#32).toNat
    rw [hlvl1_nat]; have := hinv.assign.trl_lvl_le v hv; omega
  have hdec1 : ∀ i < ks.trl_end.toNat,
      ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks.lvl + 1#32 := fun i hi heq => by
    have hli := hinv.assign.trl_lt _
      (kitten_mem_trailLits_of_lt hi (by rw [hinv.shapes.trl_len]; omega))
    have hle := hinv.assign.trl_lvl_le ((ks.trl[i]?.getD 0#32).toNat / 2) (by omega)
    have hcon := congrArg BitVec.toNat heq; rw [hlvl1_nat] at hcon; omega
  obtain ⟨hinv', hsync'⟩ := kittenAssignStep_preserves_inv hL hinv1 hsync hlit hun
    (fun h => absurd h hlvl1_ne0) (fun _ _ => hdec1) (Or.inl rfl)
  have hte_lt := kitten_trl_end_lt_of_unassigned hinv.shapes hnv hinv.assign hlit (by simp [hun])
  have hv_div := (k1_bv32_div2_lt hlit).1
  have e_te : ks'.trl_end.toNat = ks.trl_end.toNat + 1 := by
    dsimp only [ks', kittenAssignStep]; bv_omega
  have e_trl_lt : ∀ i < ks.trl_end.toNat, ks'.trl[i]? = ks.trl[i]? := fun i hi => by
    dsimp only [ks', kittenAssignStep]; exact List.getElem?_set_ne (by omega)
  have e_trl_end : ks'.trl[ks.trl_end.toNat]? = some lit := by
    dsimp only [ks', kittenAssignStep]
    exact List.getElem?_set_self (by rw [hinv.shapes.trl_len]; omega)
  have e_lvl_v : ks'.lvlArr[lit.toNat / 2]? = some (ks.lvl + 1#32) := by
    dsimp only [ks', kittenAssignStep]; rw [hv_div]
    exact List.getElem?_set_self (by rw [hinv.shapes.lvlArr_len]; omega)
  have e_val_lit : ks'.vals[lit.toNat]? = some 1#8 := by
    have hsy := hsync' ks.trl_end.toNat (by rw [e_te]; omega)
    dsimp only at hsy; rw [e_trl_end, Option.getD_some] at hsy; exact hsy.1
  have hnot_trl : ∀ i < ks.trl_end.toNat, (ks.trl[i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    fun i hi heq => by
      have hnz := (hinv.assign.vals_nz_iff_trl lit.toNat hlit).mpr ⟨i, hi, heq⟩; simp [hun] at hnz
  have e_var_other : ∀ v, v ≠ lit.toNat / 2 →
      ks'.lvlArr[v]? = ks.lvlArr[v]? ∧ ks'.rsn[v]? = ks.rsn[v]? := fun v hne => by
    dsimp only [ks', kittenAssignStep]; rw [hv_div]
    exact ⟨List.getElem?_set_ne hne.symm, List.getElem?_set_ne hne.symm⟩
  have hval_old : ∀ l < 2 * ks.nv.toNat, ks.vals[l]? = some 1#8 →
      ks'.vals[l]? = some 1#8 ∧ ks'.lvlArr[l / 2]? = ks.lvlArr[l / 2]? := by
    intro l hl h1
    obtain ⟨q, hq, hqv⟩ := (hinv.assign.vals_nz_iff_trl l hl).mp (by simp [h1])
    have hsy_q := hsync q hq; dsimp only at hsy_q
    have hl_eq : (ks.trl[q]?.getD 0#32).toNat = l := by
      rcases (litVar_eq_iff (ks.trl[q]?.getD 0#32).toNat l).mp
        (by simpa [litVar] using hqv) with heq | heq
      · exact heq
      · exfalso; have hx : (ks.trl[q]?.getD 0#32).toNat ^^^ 1 = l := by
          rw [heq, show litNeg l = l ^^^ 1 from rfl, k1_nat_xor1_xor1]
        rw [hx, h1] at hsy_q; cases hsy_q.2
    have hsy_q' := hsync' q (by rw [e_te]; omega); dsimp only at hsy_q'
    rw [e_trl_lt q hq, hl_eq] at hsy_q'
    exact ⟨hsy_q'.1, (e_var_other (l / 2) (by rw [← hqv]; exact hnot_trl q hq)).1⟩
  have hall_ass : lit.toNat ∉ kittenAssumpLits ks →
      ∀ a ∈ kittenAssumpLits ks, ks.vals[a]? = some 1#8 := by
    intro hnot
    rcases hcase with ⟨hlt, rfl⟩ | hge
    · exfalso; apply hnot
      exact k2_mem_assumpLits_of_lt (by rw [hinv.shapes.assump_len]; exact hna) hlt
    · exact k2_assumpBelow_all hinv hab hge
  refine ⟨hinv', hsync',
    K2SolveFrame.trans hframe ⟨rfl, kittenTailEq_trans
      (⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ :
        kittenTailEq L ks { ks with lvl := ks.lvl + 1#32 })
      (kittenTailEq_of_assignStep lit 0xFFFFFFFF#32 hlit), rfl, rfl, rfl⟩,
    fun L0 hL0 hLle => by
      change L0 ≤ (ks.lvl + 1#32).toNat at hLle; rw [hlvl1_nat] at hLle
      by_cases htop : L0 = ks.lvl.toNat + 1
      · subst htop; refine ⟨ks.trl_end.toNat, by rw [e_te]; omega, ?_⟩
        rw [e_trl_end, Option.getD_some, e_lvl_v, Option.getD_some, hlvl1_nat]
      · obtain ⟨i, hi, hiv⟩ := hup L0 hL0 (by omega)
        refine ⟨i, by rw [e_te]; omega, ?_⟩
        rw [e_trl_lt i hi, (e_var_other _ (hnot_trl i hi)).1]; exact hiv,
    fun _ => ⟨ks.trl_end.toNat, by rw [e_te]; omega, by
      rw [e_trl_end, Option.getD_some, e_lvl_v, Option.getD_some]; rfl⟩,
    fun j hj1 hj2 => by
      change j < ks.nassump.toNat at hj1
      change j < (ks.lvl + 1#32).toNat at hj2; rw [hlvl1_nat] at hj2
      by_cases hje : j = ks.lvl.toNat
      · subst hje
        rcases hcase with ⟨_, rfl⟩ | hge
        · refine ⟨e_val_lit, ?_⟩
          change (ks'.lvlArr[(ks.assump[ks.lvl.toNat]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ _
          rw [e_lvl_v, Option.getD_some, hlvl1_nat]; exact Nat.le_refl _
        · omega
      · obtain ⟨hv1, hlv1⟩ := hab j hj1 (by omega)
        have ha_lt := hinv.clauses.assump_ok j hj1
        obtain ⟨hv1', hlv1'⟩ := hval_old _ ha_lt hv1
        exact ⟨hv1', by
          change (ks'.lvlArr[(ks.assump[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ j + 1
          rw [hlv1']; exact hlv1⟩,
    by intro p hp hpos hrsn hnot a ha; rw [e_te] at hp; change a ∈ kittenAssumpLits ks at ha
       by_cases hpe : p = ks.trl_end.toNat
       · subst hpe; rw [e_trl_end, Option.getD_some] at hnot
         have ha_val := hall_ass hnot a ha
         have ha_lt : a < 2 * ks.nv.toNat := by
           simp only [kittenAssumpLits, List.mem_map, List.mem_take_iff_getElem] at ha
           obtain ⟨_, ⟨ia, hia, rfl⟩, rfl⟩ := ha
           have hlen : ks.nassump.toNat ≤ ks.assump.length := by
             rw [hinv.shapes.assump_len]; exact hinv.clauses.nassump_le
           simpa [List.getElem?_eq_getElem (by omega : ia < ks.assump.length)] using
             hinv.clauses.assump_ok ia (by omega)
         obtain ⟨q, hq, hqv⟩ := (hinv.assign.vals_nz_iff_trl a ha_lt).mp (by simp [ha_val])
         have hsy_q := hsync q hq
         have ha_eq : (ks.trl[q]?.getD 0#32).toNat = a := by
           rcases (litVar_eq_iff (ks.trl[q]?.getD 0#32).toNat a).mp
             (by simpa [litVar] using hqv) with heq | heq
           · exact heq
           · exfalso; have hx : (ks.trl[q]?.getD 0#32).toNat ^^^ 1 = a := by
               rw [heq, show litNeg a = a ^^^ 1 from rfl, k1_nat_xor1_xor1]
             dsimp only at hsy_q; rw [hx, ha_val] at hsy_q; cases hsy_q.2
         exact ⟨q, hq, by rw [e_trl_lt q hq]; exact ha_eq⟩
       · have hp' : p < ks.trl_end.toNat := by omega
         rw [e_trl_lt p hp', (e_var_other _ (hnot_trl p hp')).1] at hpos
         rw [e_trl_lt p hp', (e_var_other _ (hnot_trl p hp')).2] at hrsn
         rw [e_trl_lt p hp'] at hnot
         obtain ⟨q, hqp, hqa⟩ := hlate p hp' hpos hrsn hnot a ha
         exact ⟨q, hqp, by rw [e_trl_lt q (by omega)]; exact hqa⟩⟩

public theorem k2_allDecisionsInAssumps_of_late {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hlate : K2FreeDecLate ks) {ia : Nat} (hia : ia < ks.nassump.toNat)
    (hfals : ks.vals[(ks.assump[ia]?.getD 0#32).toNat]? = some 2#8) :
    ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks)).Sat β := by
  have hlen_a : ks.nassump.toNat ≤ ks.assump.length := by
    rw [hinv.shapes.assump_len]; exact hinv.clauses.nassump_le
  have ha_mem := k2_mem_assumpLits_of_lt hlen_a hia
  refine kitten_falsified_assump_unsat hinv hsync (fun d hd => ?_) hia hfals
  by_cases hd_mem : d ∈ kittenAssumpLits ks
  · exact hd_mem
  · exfalso; have hnv := hinv.clauses.nv_le
    have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
      rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; omega
    obtain ⟨p, hp, rfl, hpos, hrsn⟩ := (kitten_mem_trailDecisions_iff htrl_len).mp hd
    obtain ⟨q, hq, hqa⟩ := hlate p hp hpos hrsn hd_mem _ ha_mem
    have hsy := hsync q (Nat.lt_trans hq hp); dsimp only at hsy
    rw [hqa, hfals] at hsy; cases hsy.1

public theorem k2_solveLoopInv_of_propagate {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks ks' : KittenState} {confl : BitVec 32}
    (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hframe : K2SolveFrame E.cap ks0 ks) (hup : K2LvlUpper ks)
    (htop : 0 < ks.lvl.toNat → ∃ i < ks.trl_end.toNat,
      (ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = ks.lvl.toNat)
    (hab : K2AssumpBelow ks) (hlate : K2FreeDecLate ks)
    (hpost : KittenPropagatePost E P ks ks' confl) :
    K2SolveLoopInv E.cap P ks0 ks' confl :=
  ⟨hpost.inv, hpost.sync,
   K2SolveFrame.trans hframe
     ⟨hpost.pres.nv, hpost.tail, hpost.pres.nassump, hpost.pres.assump, hpost.pres.neq⟩,
   fun L0 hL0 hLle => by
     rw [hpost.pres.nassump] at hL0; rw [hpost.pres.lvl] at hLle
     obtain ⟨i, hi, hiv⟩ := hup L0 hL0 hLle
     obtain ⟨ht, hl, _⟩ := hpost.old_trl i hi
     exact ⟨i, Nat.lt_of_lt_of_le hi hpost.te_ge, by rw [ht, hl]; exact hiv⟩,
   fun _ hpos => by
     rw [hpost.pres.lvl] at hpos ⊢
     obtain ⟨i, hi, hiv⟩ := htop hpos
     obtain ⟨ht, hl, _⟩ := hpost.old_trl i hi
     exact ⟨i, Nat.lt_of_lt_of_le hi hpost.te_ge, by rw [ht, hl]; exact hiv⟩,
   fun j hj1 hj2 => by
     rw [hpost.pres.nassump] at hj1; rw [hpost.pres.lvl] at hj2
     rw [hpost.pres.assump]
     obtain ⟨hv1, hlv1⟩ := hab j hj1 hj2
     have ha_lt := hinv.clauses.assump_ok j hj1
     obtain ⟨q, hq, hqv⟩ := (hinv.assign.vals_nz_iff_trl _ ha_lt).mp (by simp [hv1])
     have hsy_q := hsync q hq; dsimp only at hsy_q
     have ha_eq : (ks.trl[q]?.getD 0#32).toNat = (ks.assump[j]?.getD 0#32).toNat := by
       rcases (litVar_eq_iff (ks.trl[q]?.getD 0#32).toNat _).mp
         (by simpa [litVar] using hqv) with heq | heq
       · exact heq
       · exfalso; have hx : (ks.trl[q]?.getD 0#32).toNat ^^^ 1 =
             (ks.assump[j]?.getD 0#32).toNat := by
           rw [heq, show litNeg _ = _ ^^^ 1 from rfl, k1_nat_xor1_xor1]
         rw [hx, hv1] at hsy_q; cases hsy_q.2
     obtain ⟨ht, hl, _⟩ := hpost.old_trl q hq
     have hsy_q' := hpost.sync q (Nat.lt_of_lt_of_le hq hpost.te_ge); dsimp only at hsy_q'
     rw [ht, ha_eq] at hsy_q'
     rw [ha_eq] at hl
     exact ⟨hsy_q'.1, by rw [hl]; exact hlv1⟩,
   fun p hp_lt hpos hrsn hnot a ha => by
     have hass_eq : kittenAssumpLits ks' = kittenAssumpLits ks := by
       unfold kittenAssumpLits; rw [hpost.pres.nassump, hpost.pres.assump]
     rw [hass_eq] at hnot ha
     by_cases hp_old : p < ks.trl_end.toNat
     · obtain ⟨ht, hl, hr⟩ := hpost.old_trl p hp_old
       rw [ht, hl] at hpos; rw [ht, hr] at hrsn; rw [ht] at hnot
       obtain ⟨q, hqp, hqa⟩ := hlate p hp_old hpos hrsn hnot a ha
       exact ⟨q, hqp, by rw [(hpost.old_trl q (Nat.lt_trans hqp hp_old)).1]; exact hqa⟩
     · exact absurd hrsn (hpost.new_trl p (by omega) hp_lt).2,
   hpost.confl_ok⟩

public theorem k2_solveLoopInv_of_analyze {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks ks' : KittenState} (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hframe : K2SolveFrame E.cap ks0 ks) (hup : K2LvlUpper ks) (hab : K2AssumpBelow ks)
    (hlate : K2FreeDecLate ks) (hpost : KittenAnalyzePost E P ks ks' true) :
    KittenInv E.cap P ks' ∧ KittenTrailSynced ks' ∧ K2SolveFrame E.cap ks0 ks' ∧
    K2LvlUpper ks' ∧
    (0 < ks'.lvl.toNat → ∃ i < ks'.trl_end.toNat,
      (ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = ks'.lvl.toNat) ∧
    K2AssumpBelow ks' ∧ K2FreeDecLate ks' := by
  obtain ⟨hlvl_lt, htop', hdec_sub, hkept_below⟩ := hpost.ok_true rfl
  refine ⟨hpost.inv, hpost.sync,
   K2SolveFrame.trans hframe
     ⟨hpost.nv_eq, hpost.tail, hpost.nassump_eq, hpost.assump_eq, hpost.neq_eq⟩,
   fun L0 hL0 hLle => by
     rw [hpost.nassump_eq] at hL0
     obtain ⟨i, hi, hiv⟩ := hup L0 hL0 (Nat.le_trans hLle (Nat.le_of_lt hlvl_lt))
     obtain ⟨hi', ht, hl⟩ := hkept_below i hi (by rw [hiv]; exact hLle)
     exact ⟨i, hi', by rw [ht, hl]; exact hiv⟩,
   fun hpos => by
     obtain ⟨i, hi, hiv⟩ := htop' hpos
     exact ⟨i, hi, congrArg BitVec.toNat hiv⟩,
   fun j hj1 hj2 => by
     rw [hpost.nassump_eq] at hj1; rw [hpost.assump_eq]
     obtain ⟨hv1, hlv1⟩ := hab j hj1 (Nat.lt_trans hj2 hlvl_lt)
     have ha_lt := hinv.clauses.assump_ok j hj1
     obtain ⟨q, hq, hqv⟩ := (hinv.assign.vals_nz_iff_trl _ ha_lt).mp (by simp [hv1])
     have hsy_q := hsync q hq; dsimp only at hsy_q
     have ha_eq : (ks.trl[q]?.getD 0#32).toNat = (ks.assump[j]?.getD 0#32).toNat := by
       rcases (litVar_eq_iff (ks.trl[q]?.getD 0#32).toNat _).mp
         (by simpa [litVar] using hqv) with heq | heq
       · exact heq
       · exfalso; have hx : (ks.trl[q]?.getD 0#32).toNat ^^^ 1 =
             (ks.assump[j]?.getD 0#32).toNat := by
           rw [heq, show litNeg _ = _ ^^^ 1 from rfl, k1_nat_xor1_xor1]
         rw [hx, hv1] at hsy_q; cases hsy_q.2
     have hq_le : (ks.lvlArr[(ks.trl[q]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
         ks'.lvl.toNat := by rw [ha_eq]; omega
     obtain ⟨hq', ht, hl⟩ := hkept_below q hq hq_le
     have hsy_q' := hpost.sync q hq'; dsimp only at hsy_q'
     rw [ht, ha_eq] at hsy_q'
     rw [ha_eq] at hl
     exact ⟨hsy_q'.1, by rw [hl]; exact hlv1⟩,
   fun p hp hpos hrsn hnot a ha => by
     have hass_eq : kittenAssumpLits ks' = kittenAssumpLits ks := by
       unfold kittenAssumpLits; rw [hpost.nassump_eq, hpost.assump_eq]
     rw [hass_eq] at hnot ha
     have hnv' := hpost.inv.clauses.nv_le; have hnv := hinv.clauses.nv_le
     have htrl_len' : ks'.trl_end.toNat ≤ ks'.trl.length := by
       rw [hpost.inv.shapes.trl_len]; have := hpost.inv.assign.trl_end_le; omega
     have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
       rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; omega
     obtain ⟨p0, hp0, hp0_eq, hp0_dec, hp0_lvl⟩ :=
       hdec_sub _ ((kitten_mem_trailDecisions_iff htrl_len').mpr ⟨p, hp, rfl, hpos, hrsn⟩)
     have hle0 : (ks.lvlArr[(ks.trl[p0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
         ks'.lvl.toNat := by rw [hp0_eq]; exact hp0_lvl
     obtain ⟨hp0', hp0_trl, _⟩ := hkept_below p0 hp0 hle0
     obtain rfl : p0 = p := k2_trl_idx_eq_of_val hpost.inv hp0' hp (by rw [hp0_trl]; exact hp0_eq)
     obtain ⟨_, _, _, hpos0, hrsn0⟩ := (kitten_mem_trailDecisions_iff htrl_len).mp hp0_dec
     obtain ⟨q, hqp, hqa⟩ := hlate p0 hp0 (by rw [← hp0_eq] at hpos0; exact hpos0)
       (by rw [← hp0_eq] at hrsn0; exact hrsn0) (by rw [← hp0_trl]; exact hnot) a ha
     have hq_lvl := Nat.le_trans (hinv.assign.trl_lvl_mono q p0 (Nat.le_of_lt hqp) hp0) hle0
     exact ⟨q, hqp, by rw [(hkept_below q (Nat.lt_trans hqp hp0) hq_lvl).2.1]; exact hqa⟩⟩

public theorem k2_solveLoopInv_of_lvl0 {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} (hinv : KittenInv L P ks) (hsync : KittenTrailSynced ks)
    (hlvl0 : ks.lvl = 0#32) (hframe : K2SolveFrame L ks0 ks) :
    K2SolveLoopInv L P ks0 ks 0xFFFFFFFF#32 :=
  ⟨hinv, hsync, hframe,
   fun L0 hL0 hLle => by rw [hlvl0] at hLle; simp at hLle; omega,
   fun h => absurd rfl h,
   fun j _ hj2 => by rw [hlvl0] at hj2; simp at hj2,
   fun p hp hpos => by
     exfalso; have hnv := hinv.clauses.nv_le
     have htrl_len : ks.trl_end.toNat ≤ ks.trl.length := by
       rw [hinv.shapes.trl_len]; have := hinv.assign.trl_end_le; omega
     have hlp := hinv.assign.trl_lt _ (kitten_mem_trailLits_of_lt hp htrl_len)
     have hle := hinv.assign.trl_lvl_le ((ks.trl[p]?.getD 0#32).toNat / 2) (by omega)
     rw [hlvl0] at hle; simp at hle; omega,
   fun h => absurd rfl h⟩

public theorem k2_solve_unass_all_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 : KittenState} {vals' : List (BitVec 8)} {lvl' rsn' : List (BitVec 32)}
    {best_v : BitVec 32} (hE : E.Valid) (hinv0 : KittenInv E.cap P ks0) (hmv0 : ks0.max_v = E.mv32)
    (hvl_len : vals'.length = 2 * E.effV) (hlv_len : lvl'.length = E.effV)
    (hrs_len : rsn'.length = E.effV)
    (hvals0 : ∀ l < 2 * ks0.nv.toNat, vals'[l]?.getD 0#8 = 0#8)
    (hlvl0 : ∀ v < ks0.nv.toNat, lvl'[v]?.getD 0#32 = 0#32)
    (hrsn0 : ∀ v < ks0.nv.toNat, rsn'[v]?.getD 0#32 = 0xFFFFFFFF#32)
    (htail : ∀ w, ks0.nv.toNat ≤ w → w < E.effV →
      lvl'[w]? = ks0.lvlArr[w]? ∧ rsn'[w]? = ks0.rsn[w]? ∧
      vals'[2 * w]? = ks0.vals[2 * w]? ∧ vals'[2 * w + 1]? = ks0.vals[2 * w + 1]?) :
    let ks1 : KittenState :=
      { ks0 with
        lvl := 0#32, prop := 0#32, trl_end := 0#32, unass := ks0.nv,
        qsearch := best_v, status := 0#32,
        vals := vals', lvlArr := lvl', rsn := rsn' }
    KittenInv E.cap P ks1 ∧ KittenTrailSynced ks1 ∧ K2SolveFrame E.cap ks0 ks1 := by
  intro ks1
  have hsh0 := kittenInv_shapes_at hE hinv0 hmv0
  have hcl0 := kittenInv_clauses_at hE hinv0 hmv0
  have hsub_eq : kittenSubOf E.cap ks0.max_v.toNat = E := by
    rw [hmv0, kittenSub_mv32_toNat hE]; exact kittenSubOf_eq hE
  refine ⟨⟨hinv0.heff, ?_, ?_, hinv0.watches, ?_, ?_⟩,
    fun i hi => by dsimp only [ks1] at hi; simp only [BitVec.toNat_zero] at hi; omega,
    ⟨rfl, ⟨rfl, rfl, fun w hw1 hw2 => by
      have hwe : w < E.effV := by rw [hmv0, kittenSub_mv32_toNat hE] at hw2; exact hw2
      obtain ⟨h1, h2, h3, h4⟩ := htail w hw1 hwe
      exact ⟨h1, h2, rfl, h3, h4, rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, rfl⟩⟩
  · rw [hsub_eq]; exact { hsh0 with lvlArr_len := hlv_len, rsn_len := hrs_len, vals_len := hvl_len }
  · rw [hsub_eq]; exact kittenClausesOk_cast hcl0
  · refine ⟨by dsimp only [ks1]; simp, by dsimp only [ks1]; simp,
      by dsimp only [ks1]; simp,
      fun l hl => by left; exact hvals0 l hl,
      fun l hl => (by
        dsimp only [ks1] at hl ⊢
        have hlx : l ^^^ 1 < 2 * ks0.nv.toNat := by
          rcases k1_nat_xor1_cases l with ⟨hpar, hx⟩ | ⟨hpar, hx⟩ <;> omega
        rw [hvals0 l hl, hvals0 (l ^^^ 1) hlx]
        constructor <;> intro h <;> cases h),
      fun l hl => by
        dsimp only [ks1]; rw [hvals0 l hl]
        exact ⟨fun h => absurd rfl h, fun ⟨_, hi, _⟩ => by simp at hi⟩,
      by unfold kittenTrailLits; dsimp only [ks1]; simp,
      fun l hl => by unfold kittenTrailLits at hl; dsimp only [ks1] at hl; simp at hl,
      fun v hv => by dsimp only [ks1]; rw [hlvl0 v hv]; simp,
      fun v hv _ => ⟨hlvl0 v hv, hrsn0 v hv⟩,
      fun _ j _ hj => by dsimp only [ks1] at hj; simp at hj,
      fun i _ _ hi => by dsimp only [ks1] at hi; simp at hi,
      fun i hi => by dsimp only [ks1] at hi; simp at hi⟩
  · intro i hi; dsimp only [ks1] at hi; simp at hi

public theorem k2_unit_assign_preserves {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 ks : KittenState} {uc u : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32)
    (hsync : KittenTrailSynced ks) (hlvl0 : ks.lvl = 0#32) (hframe : K2SolveFrame E.cap ks0 ks)
    (huc_lt : uc.toNat < ks.nc.toNat) (huc_lits : kittenClauseLits ks uc.toNat = [u.toNat])
    (hu0 : ks.vals[u.toNat]? = some 0#8) :
    let ks' := kittenAssignStep ks u uc
    u.toNat < 2 * E.effV ∧ ks.trl_end.toNat < E.effV ∧
    KittenInv E.cap P ks' ∧ KittenTrailSynced ks' ∧ ks'.lvl = 0#32 ∧
    K2SolveFrame E.cap ks0 ks' := by
  intro ks'
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwf := hcl.cl_wf uc.toNat huc_lt
  have hu_lt : u.toNat < 2 * ks.nv.toNat := hwf.2.1 u.toNat (by rw [huc_lits]; simp)
  have hu_ent : kittenSemEntails P [u.toNat] := by rw [← huc_lits]; exact hwf.2.2.1
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh hcl.nv_le hinv.assign hu_lt (by simp [hu0])
  obtain ⟨hinv', hsync'⟩ := kittenAssignStep_preserves_inv hE.1 hinv hsync hu_lt hu0
    (fun _ => hu_ent) (fun hpos => by rw [hlvl0] at hpos; simp at hpos)
    (Or.inr ⟨huc_lt, by rw [huc_lits]; simp,
      fun x hx hne => by rw [huc_lits] at hx; simp at hx; exact absurd hx hne⟩)
  exact ⟨by have := hcl.nv_le; omega, by have := hcl.nv_le; omega, hinv', hsync', hlvl0,
    K2SolveFrame.trans hframe ⟨rfl, kittenTailEq_of_assignStep u uc hu_lt, rfl, rfl, rfl⟩⟩

public theorem k2_solve_decide_prep {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks0 km : KittenState} (hE : E.Valid) (hinv : KittenInv E.cap P km) (hmv : km.max_v = E.mv32)
    (hsync : KittenTrailSynced km) (hframe : K2SolveFrame E.cap ks0 km)
    (hup : K2LvlUpper km) (hab : K2AssumpBelow km) (hlate : K2FreeDecLate km)
    {pick3 phase : BitVec 32} (hpk_lt : pick3.toNat < km.nv.toNat)
    (hpk_val : km.vals[2 * pick3.toNat]?.getD 0#8 = 0#8)
    (hge : km.nassump.toNat ≤ km.lvl.toNat) :
    let ks_q := { km with qsearch := pick3 }
    let ph := (ks_q.flags[pick3.toNat]?.getD 0#32 ^^^ phase) &&& 1#32
    let lit_d := (pick3 <<< (1 : Nat)) ||| ph
    let ks' := kittenAssignStep { ks_q with lvl := ks_q.lvl + 1#32 } lit_d 0xFFFFFFFF#32
    lit_d.toNat < 2 * E.effV ∧ km.trl_end.toNat < km.nv.toNat ∧
    KittenInv E.cap P ks' ∧ KittenTrailSynced ks' ∧ K2SolveFrame E.cap ks0 ks' ∧
    K2LvlUpper ks' ∧
    (0 < ks'.lvl.toNat → ∃ i < ks'.trl_end.toNat,
      (ks'.lvlArr[(ks'.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = ks'.lvl.toNat) ∧
    K2AssumpBelow ks' ∧ K2FreeDecLate ks' := by
  intro ks_q ph lit_d ks'
  have hmE := kittenSub_effV_bounds hE
  have hsh_m := kittenInv_shapes_at hE hinv hmv
  have hnv_m := (kittenInv_clauses_at hE hinv hmv).nv_le
  have hinv_q := k2_inv_set_qsearch hinv pick3
  have hmv_q : ks_q.max_v = E.mv32 := hmv
  have hsh_q := kittenInv_shapes_at hE hinv_q hmv_q
  have hframe_q : K2SolveFrame E.cap ks0 ks_q := K2SolveFrame.trans hframe
    ⟨rfl, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, rfl⟩
  have hph_lt : ph.toNat < 2 := by dsimp only [ph]; grind
  have hlit_d := k2_bv32_shl1_or_bit hpk_lt hnv_m hmE.2.1 hph_lt
  have hlit_0 : ks_q.vals[lit_d.toNat]? = some 0#8 := by
    rcases (by omega : ph.toNat = 0 ∨ ph.toNat = 1) with h0 | h1
    · rw [hlit_d.1, h0, Nat.add_zero]
      exact k2_vals_some hsh_q (by omega) hpk_val
    · have hxor : 2 * pick3.toNat + 1 = (2 * pick3.toNat) ^^^ 1 := by
        rcases k1_nat_xor1_cases (2 * pick3.toNat) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [hlit_d.1, h1, hxor]
      exact k2_vals_some hsh_q (by omega)
        (kitten_vals_xor1_zero hinv_q (by change 2 * pick3.toNat < 2 * km.nv.toNat; omega) hpk_val)
  have hte_lt := kitten_trl_end_lt_of_unassigned hsh_q hnv_m hinv_q.assign
    (by change lit_d.toNat < 2 * km.nv.toNat; exact hlit_d.2)
    (by change ks_q.vals[lit_d.toNat]?.getD 0#8 = 0#8; rw [hlit_0]; rfl)
  obtain ⟨hinv_d, hsync_d, hframe_d, hup_d, htop_d, hab_d, hlate_d⟩ :=
    k2_decide_step_preserves hE.1 hinv_q hsync hframe_q hup hab hlate
      (by change lit_d.toNat < 2 * ks_q.nv.toNat; exact hlit_d.2) hlit_0 (Or.inr hge)
  exact ⟨Nat.lt_of_lt_of_le hlit_d.2 (by change 2 * km.nv.toNat ≤ 2 * E.effV; omega),
    hte_lt, hinv_d, hsync_d, hframe_d, hup_d, htop_d, hab_d, hlate_d⟩

public theorem k2_solve_pick_bounds {E : KittenSub} {km : KittenState} (hmE : E.effV ≤ 8192)
    (hnv_m : km.nv.toNat ≤ E.effV) {c : BitVec 32} (hc_lt : c.toNat < km.nv.toNat) :
    (c <<< (1 : Nat)).toNat = 2 * c.toNat ∧ (c <<< (1 : Nat)).toNat < 2 * E.effV ∧
      c.toNat < E.effV := by
  grind

/-! ## 3. Postcondition Assembly Helpers -/

public theorem fullHdr_with_fuel_self (h : FullHdr) : { h with fuel := h.fuel } = h := by
  cases h; rfl

public theorem k2_solve_mem_in {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hpre : KittenSolveFullPre P h scr)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m) :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    K2SolveMem E (L.kPtr h.scratch_buf) ks0 h hp
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R) m := by
  intro L ks0 E
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hscr_len' : scr.length = L.scrLen := hpre.scr_len.trans hL_scr.symm
  have h_scr : array (t := i32) h.scratch_buf scr =
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
        kittenMem E (L.kPtr h.scratch_buf) ks0) :=
    array_scratch_eq_kitten hL hscr_len'
  rw [h_scr] at hm
  have hm1 : (kittenMem E (L.kPtr h.scratch_buf) ks0 ⋆
      (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R))) m := by
    rw [k1_flip_post_sep_in] at hm; exact hm
  have hswap : (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ (Eq (h.At hp) ⋆ R)) =
      (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) := k1f_pull1
  rw [hswap, kittenMem_eq_solve] at hm1
  exact hm1

public theorem k2_solve_post_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]}
    (hpre : KittenSolveFullPre P h scr)
    (hQ : ∀ (r fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
      KittenSolveFullPost P h scr scr' r fuel' →
      (Eq ({ h with fuel := fuel' }.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      Q (r, ()) m') :
    let L := kittenLayoutOfCap h.scratch_cap.toNat
    let ks0 := kittenStateOfScratch L scr
    let E := kittenSubOf L ks0.max_v.toNat
    ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat →
      K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E (L.kPtr h.scratch_buf) ks' { h with fuel := fuel' } hp
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R) m' →
      Q (r, ()) m' := by
  intro L ks0 E r fuel' ks' m' hinv' hmv' hsync' hfuel hframe hr hinc huns hm'
  have hL : L.Valid := kittenLayoutOfCap_valid hpre.scr_ge hpre.scr_lt
  have hE : E.Valid := kittenSubOf_valid hL ks0.max_v.toNat
  have hEcap : E.cap = L := kittenSubOf_cap L ks0.max_v.toNat
  have hsh' : ks'.ShapesOk E := kittenInv_shapes_at hE hinv' hmv'
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hpre.scr_ge
  have hkb_le : L.k6Base ≤ scr.length := by
    rw [hpre.scr_len, ← hL_scr]; unfold KittenLayout.scrLen; omega
  have htk_len : (scr.take L.k6Base).length = L.k6Base := List.length_take_of_le hkb_le
  let scr' := scr.take L.k6Base ++ kittenToSlab ks'
  have hscr'_len : scr'.length = h.scratch_cap.toNat := by
    dsimp only [scr']
    rw [List.length_append, htk_len, kittenToSlab_length hE hsh', hEcap]
    unfold KittenLayout.scrLen at hL_scr; unfold KittenLayout.slabLen; omega
  have hpre_eq : ∀ i < L.k6Base, scr'[i]? = scr[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [htk_len]; exact hi), List.getElem?_take_of_lt hi]
  have hof : kittenStateOfScratch L scr' = ks' := by
    unfold kittenStateOfScratch scr'
    have hdrop_eq : (scr.take L.k6Base ++ kittenToSlab ks').drop L.k6Base = kittenToSlab ks' := by
      rw [List.drop_append_of_le_length (by rw [htk_len]; exact Nat.le_refl _)]; simp
    rw [hdrop_eq, ← hEcap]
    exact kittenOfSlab_toSlab hE hsh' hmv'
  have hmK : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
      (Eq ({ h with fuel := fuel' }.At hp) ⋆
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R))) m' := by
    rwa [kittenMem_eq_solve]
  have hm_arr :
      (Eq ({ h with fuel := fuel' }.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' := by
    have hm1 : (kittenMem E (L.kPtr h.scratch_buf) ks' ⋆
        (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
          (Eq ({ h with fuel := fuel' }.At hp) ⋆ R))) m' := by
      have hswap : (Eq ({ h with fuel := fuel' }.At hp) ⋆
          (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆ R)) =
          (array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
            (Eq ({ h with fuel := fuel' }.At hp) ⋆ R)) := k1f_pull1
      rwa [hswap] at hmK
    rw [k1_flip_post_sep_out] at hm1
    rw [← kitten_append_eq_array_scratch hE (by rw [hEcap]; exact htk_len) hsh', hEcap]
    exact hm1
  exact hQ r fuel' scr' m'
    ⟨hscr'_len, hfuel, hpre_eq,
     by change KittenInv L P (kittenStateOfScratch L scr'); rw [hof, ← hEcap]; exact hinv',
     by rw [hof]; exact hsync',
     by rw [hof]; exact hframe.nv,
     by change kittenTailEq L ks0 (kittenStateOfScratch L scr')
        rw [hof, ← hEcap]; exact hframe.tail,
     by rw [hof]; exact hframe.nassump,
     by unfold kittenAssumpLits; rw [hof, hframe.nassump, hframe.assump],
     by rw [hof]; exact hframe.neq,
     hr, hinc,
     fun h20 => by rw [hof]; exact huns h20⟩
    hm_arr

public theorem k2_solve_setStatus_finish {P : (Nat → Bool) → Prop} {h : FullHdr} {hp : BitVec 64}
    {scr : List (BitVec 32)} {R : Mem 64 → Prop} {Q : Post [i64]}
    {E : KittenSub} {ks0 ks : KittenState} {r fuel' : BitVec 64} {st : BitVec 32} {m' : Mem 64}
    (hfin : ∀ (r fuel' : BitVec 64) (ks' : KittenState) (m' : Mem 64),
      KittenInv E.cap P ks' → ks'.max_v = E.mv32 → KittenTrailSynced ks' →
      fuel'.toNat ≤ h.fuel.toNat → K2SolveFrame E.cap ks0 ks' →
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
      (ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64) →
      (r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks')).Sat β) →
      K2SolveMem E (E.cap.kPtr h.scratch_buf) ks' { h with fuel := fuel' } hp
        (array (t := i32) h.scratch_buf (scr.take E.cap.k6Base) ⋆ R) m' →
      Q (r, ()) m')
    (hinv : KittenInv E.cap P ks) (hmv : ks.max_v = E.mv32) (hsync : KittenTrailSynced ks)
    (hfuel : fuel'.toNat ≤ h.fuel.toNat) (hframe : K2SolveFrame E.cap ks0 ks)
    (hr : r = 0#64 ∨ r = 10#64 ∨ r = 20#64)
    (hinc : ks0.lvl = 0#32 ∧ ks0.incons ≠ 0#32 → r = 20#64)
    (huns : r = 20#64 → ∀ β, P β → ¬ (unitsCnf (kittenAssumpLits ks)).Sat β)
    (hm' : K2SolveMem E (E.cap.kPtr h.scratch_buf) { ks with status := st }
      { h with fuel := fuel' } hp
      (array (t := i32) h.scratch_buf (scr.take E.cap.k6Base) ⋆ R) m') :
    Q (r, ()) m' :=
  hfin r fuel' { ks with status := st } m' (kittenSetStatus_preserves_inv hinv st) hmv
    (kittenTrailSynced_cast hsync) hfuel
    (K2SolveFrame.trans hframe
      ⟨rfl, ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, rfl, rfl⟩)
    hr hinc huns hm'

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
