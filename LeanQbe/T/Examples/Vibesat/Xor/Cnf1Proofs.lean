/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Xor.Cnf1
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base

/-!
# Soundness & Buffer-Append Lemmas for `CNF1` (`Vibesat.Xor.Cnf1Proofs`)

Proves:
1. Exact semantic equivalence between `ClauseSat` / `ClausesSat` / `SatExists` and
   `Std.Sat.CNF Nat` (`cnfClause`, `cnfOfClauses`, `ExtUnsatSound`).
2. Valuation-agreement invariance (`clausesSat_congr_vars`) over bounded variable prefixes.
3. `ScanClausesRel` determinism, O(1) offset lookup (`scanClausesRel_lookup`), prefix congruence
   (`scanClausesRel_congr_take`), variable-bound monotonicity (`scanClausesRel_mono_twoNv`),
   and tail clause-append (`scanClausesRel_snoc`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Xor

open Std.Sat
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. Literal & `Std.Sat.CNF Nat` Equivalence Bridges -/

private theorem nat_xor1_eq (l : Nat) :
    l ^^^ 1 = if l % 2 = 0 then l + 1 else l - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · have hl : l = 2 * (l / 2) := by omega
    simp only [h0, ↓reduceIte]
    rw [hl]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have h1b : (1 : Nat).testBit (i + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.one_le_two_pow (n := i); rw [Nat.pow_succ]; omega)]
        rfl
      rw [Nat.testBit_xor, h1b, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * (l / 2) + 1) / 2 = l / 2 by omega,
        show (2 * (l / 2)) / 2 = l / 2 by omega]
  · have hl : l = 2 * (l / 2) + 1 := by omega
    have hne0 : l % 2 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    rw [hl, show 2 * (l / 2) + 1 - 1 = 2 * (l / 2) by omega]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      have h1b : (1 : Nat).testBit (i + 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
          have := Nat.one_le_two_pow (n := i); rw [Nat.pow_succ]; omega)]
        rfl
      rw [Nat.testBit_xor, h1b, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (2 * (l / 2) + 1) / 2 = l / 2 by omega,
        show (2 * (l / 2)) / 2 = l / 2 by omega]

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  rw [nat_xor1_eq]; split <;> omega

public theorem nat_xor1_mod2 (l : Nat) : (l ^^^ 1) % 2 = 1 - l % 2 := by
  rw [nat_xor1_eq]; split <;> omega

public theorem litEval_xor_one (α : Nat → Bool) (l : Nat) :
    litEval α (l ^^^ 1) = !(litEval α l) := by
  unfold litEval
  rw [nat_xor1_div2, nat_xor1_mod2]
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h | h <;> simp [h]

@[simp] public theorem litEval_pos (α : Nat → Bool) (v : Nat) :
    litEval α (2 * v) = α v := by
  unfold litEval
  simp [show (2 * v) % 2 = 0 by omega, show (2 * v) / 2 = v by omega]

@[simp] public theorem litEval_neg (α : Nat → Bool) (v : Nat) :
    litEval α (2 * v + 1) = !(α v) := by
  unfold litEval
  simp [show (2 * v + 1) % 2 = 1 by omega, show (2 * v + 1) / 2 = v by omega]

public theorem litEval_mkLit (α : Nat → Bool) (v : Nat) (pol : Bool) :
    litEval α (mkLit v pol) = (α v == pol) := by
  cases pol <;> simp [mkLit]

public theorem litEval_eq_sat_check (α : Nat → Bool) (l : Nat) :
    (litEval α l = true) ↔ (α (litVar l) = !(litSign l)) := by
  unfold litEval litVar litSign
  have h01 : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h01 with h | h <;> cases α (l / 2) <;> simp [h]

public theorem clauseSat_iff_cnfClause (α : Nat → Bool) (c : List Nat) :
    ClauseSat α c ↔ (cnfClause c).Sat α := by
  rw [clause_sat_cnfClause_iff]
  unfold ClauseSat
  constructor
  · rintro ⟨l, hl, hev⟩
    exact ⟨l, hl, (litEval_eq_sat_check α l).mp hev⟩
  · rintro ⟨l, hl, hev⟩
    exact ⟨l, hl, (litEval_eq_sat_check α l).mpr hev⟩

public theorem clausesSat_iff_cnfOfClauses (α : Nat → Bool) (cls : List (List Nat)) :
    ClausesSat α cls ↔ (cnfOfClauses cls).Sat α := by
  rw [cnf_sat_cnfOfClauses_iff]
  unfold ClausesSat
  exact ⟨fun h c hc => (clauseSat_iff_cnfClause α c).mp (h c hc),
    fun h c hc => (clauseSat_iff_cnfClause α c).mpr (h c hc)⟩

public theorem unsat_cnfOfClauses_iff (cls : List (List Nat)) :
    (cnfOfClauses cls).Unsat ↔ ¬SatExists cls := by
  rw [CNF.unsat_iff_not_sat]
  unfold CNF.Sat SatExists
  constructor
  · intro h ⟨α, hα⟩
    exact h α ((clausesSat_iff_cnfOfClauses α cls).mp hα)
  · intro h α hα
    exact h ⟨α, (clausesSat_iff_cnfOfClauses α cls).mpr hα⟩

@[simp] public theorem clausesSat_nil (α : Nat → Bool) : ClausesSat α [] :=
  fun _ h => nomatch h

public theorem clausesSat_cons (α : Nat → Bool) (c : List Nat) (cls : List (List Nat)) :
    ClausesSat α (c :: cls) ↔ ClauseSat α c ∧ ClausesSat α cls := by
  unfold ClausesSat
  constructor
  · intro h
    exact ⟨h c List.mem_cons_self, fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
  · rintro ⟨hc, hcls⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact hc
    · exact hcls d hd'

public theorem clausesSat_append (α : Nat → Bool) (xs ys : List (List Nat)) :
    ClausesSat α (xs ++ ys) ↔ ClausesSat α xs ∧ ClausesSat α ys := by
  unfold ClausesSat
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hx, hy⟩ c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hx c h1
    · exact hy c h2

public theorem clauseSat_congr_vars {α β : Nat → Bool} {c : List Nat} {mv : Nat}
    (hb : ∀ l ∈ c, litVar l < mv) (heq : ∀ v < mv, α v = β v) :
    ClauseSat α c ↔ ClauseSat β c := by
  unfold ClauseSat
  constructor
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    unfold litEval at hev ⊢
    rw [← heq (l / 2) (hb l hl)]
    exact hev
  · rintro ⟨l, hl, hev⟩
    refine ⟨l, hl, ?_⟩
    unfold litEval at hev ⊢
    rw [heq (l / 2) (hb l hl)]
    exact hev

public theorem clausesSat_congr_vars {α β : Nat → Bool} {cls : List (List Nat)} {mv : Nat}
    (hb : VarsBounded mv cls) (heq : ∀ v < mv, α v = β v) :
    ClausesSat α cls ↔ ClausesSat β cls := by
  unfold ClausesSat
  exact ⟨fun h c hc => (clauseSat_congr_vars (hb c hc) heq).mp (h c hc),
    fun h c hc => (clauseSat_congr_vars (hb c hc) heq).mpr (h c hc)⟩

public theorem varsBounded_append {mv : Nat} {xs ys : List (List Nat)}
    (hx : VarsBounded mv xs) (hy : VarsBounded mv ys) :
    VarsBounded mv (xs ++ ys) := by
  intro c hc l hl
  rcases List.mem_append.mp hc with h1 | h2
  · exact hx c h1 l hl
  · exact hy c h2 l hl

public theorem varsBounded_mono {mv1 mv2 : Nat} {cls : List (List Nat)}
    (hle : mv1 ≤ mv2) (hb : VarsBounded mv1 cls) : VarsBounded mv2 cls :=
  fun c hc l hl => Nat.lt_of_lt_of_le (hb c hc l hl) hle

/-! ## 2. `ScanClausesRel` Structural, Lookup, Congruence & Append Lemmas -/

public theorem scanClausesRel_bounds {ws : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (hpos : pos ≤ ws.length)
    (h : ScanClausesRel ws twoNv pos posEnd offs cls) :
    pos ≤ posEnd ∧ posEnd ≤ ws.length ∧ offs.length = cls.length ∧
      (∀ c ∈ cls, ∀ l ∈ c, l < twoNv) := by
  induction h with
  | nil p =>
    exact ⟨Nat.le_refl _, hpos, rfl, fun _ hc => nomatch hc⟩
  | cons hp hlen _ hlits _ ih =>
    rcases ih hlen with ⟨hle1, hle2, hlen_eq, hall⟩
    refine ⟨by omega, hle2, by simp [hlen_eq], fun c hc l hl => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hlits l hl
    · exact hall c hc' l hl

public theorem scanClausesRel_varsBounded {ws : List (BitVec 32)} {nv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (hpos : pos ≤ ws.length)
    (h : ScanClausesRel ws (2 * nv) pos posEnd offs cls) :
    VarsBounded nv cls := by
  have hall := (scanClausesRel_bounds hpos h).2.2.2
  intro c hc l hl
  have hlt := hall c hc l hl
  unfold litVar
  omega

public theorem scanClausesRel_lookup {ws : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws twoNv pos posEnd offs cls)
    {ci : Nat} (hci : ci < offs.length) :
    let off := (offs[ci]).toNat
    pos ≤ off ∧ off < posEnd ∧ off < ws.length ∧
      off + 1 + (ws.getD off 0#32).toNat ≤ posEnd ∧
      off + 1 + (ws.getD off 0#32).toNat ≤ ws.length ∧
      decodeClauseAt ws off ∈ cls ∧
      cls.getD ci [] = decodeClauseAt ws off := by
  induction h generalizing ci with
  | nil => simp at hci
  | @cons p pEnd os cs hp hlen hp32 _ hrest ih =>
    have hrest_b := scanClausesRel_bounds hlen hrest
    cases ci with
    | zero =>
      have hoff : (BitVec.ofNat 32 p).toNat = p := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
      dsimp only
      rw [List.getElem_cons_zero, hoff, List.getD_cons_zero]
      exact ⟨Nat.le_refl _, by omega, hp, by omega, hlen, List.mem_cons_self, rfl⟩
    | succ ci' =>
      have hci' : ci' < os.length := Nat.lt_of_succ_lt_succ hci
      have ih' := ih hci'
      dsimp only at ih' ⊢
      simp only [List.getElem_cons_succ, List.getD_cons_succ]
      refine ⟨by omega, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1, ih'.2.2.2.2.1,
        List.mem_cons_of_mem _ ih'.2.2.2.2.2.1, ih'.2.2.2.2.2.2⟩

private theorem getD_eq_of_take_eq {α : Type} {xs ys : List α} {L i : Nat} (d : α)
    (hi : i < L) (htk : xs.take L = ys.take L) :
    xs.getD i d = ys.getD i d := by
  have h1 : (xs.take L)[i]? = (ys.take L)[i]? := congrArg (·[i]?) htk
  rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi] at h1
  simp only [List.getD_eq_getElem?_getD, h1]

private theorem slice32_eq_of_take_eq {xs ys : List (BitVec 32)} {L off len : Nat}
    (hb : off + len ≤ L) (htk : xs.take L = ys.take L) :
    slice32 xs off len = slice32 ys off len := by
  have h1 : ((xs.take L).drop off).take len = ((ys.take L).drop off).take len :=
    congrArg (fun l => (l.drop off).take len) htk
  have hconv : ∀ zs : List (BitVec 32), ((zs.take L).drop off).take len = slice32 zs off len := by
    intro zs
    unfold slice32
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [← hconv xs, ← hconv ys, h1]

public theorem decodeClauseAt_congr_take {ws1 ws2 : List (BitVec 32)} {L pos : Nat}
    (hp : pos < L) (hb : pos + 1 + (ws1.getD pos 0#32).toNat ≤ L)
    (htk : ws1.take L = ws2.take L) :
    decodeClauseAt ws1 pos = decodeClauseAt ws2 pos := by
  have hlen : ws1.getD pos 0#32 = ws2.getD pos 0#32 := getD_eq_of_take_eq 0#32 hp htk
  unfold decodeClauseAt
  rw [← hlen, slice32_eq_of_take_eq hb htk]

public theorem scanClausesRel_congr_take {ws1 ws2 : List (BitVec 32)} {twoNv pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (h : ScanClausesRel ws1 twoNv pos posEnd offs cls)
    (hle2 : posEnd ≤ ws2.length)
    (htk : ws1.take posEnd = ws2.take posEnd) :
    ScanClausesRel ws2 twoNv pos posEnd offs cls := by
  induction h with
  | nil p => exact .nil p
  | @cons p pEnd os cs hp hlen hp32 hlits hrest ih =>
    have hb_rest := scanClausesRel_bounds hlen hrest
    have hp_lt_end : p < pEnd := by omega
    have hlen_le_end : p + 1 + (ws1.getD p 0#32).toNat ≤ pEnd := by omega
    have hget_eq : ws2.getD p 0#32 = ws1.getD p 0#32 :=
      (getD_eq_of_take_eq 0#32 hp_lt_end htk).symm
    have hdec_eq : decodeClauseAt ws2 p = decodeClauseAt ws1 p :=
      (decodeClauseAt_congr_take hp_lt_end hlen_le_end htk).symm
    rw [← hdec_eq]
    refine .cons (by omega) (by rw [hget_eq]; omega) hp32
      (by rw [hdec_eq]; exact hlits) (by rw [hget_eq]; exact ih hle2 htk)

public theorem scanClausesRel_mono_twoNv {ws : List (BitVec 32)} {t1 t2 pos posEnd : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (hle : t1 ≤ t2) (h : ScanClausesRel ws t1 pos posEnd offs cls) :
    ScanClausesRel ws t2 pos posEnd offs cls := by
  induction h with
  | nil p => exact .nil p
  | cons hp hlen hp32 hlits _ ih =>
    exact .cons hp hlen hp32 (fun l hl => Nat.lt_of_lt_of_le (hlits l hl) hle) ih

public theorem scanClausesRel_append {ws : List (BitVec 32)} {twoNv p1 p2 p3 : Nat}
    {o1 o2 : List (BitVec 32)} {c1 c2 : List (List Nat)}
    (h1 : ScanClausesRel ws twoNv p1 p2 o1 c1)
    (h2 : ScanClausesRel ws twoNv p2 p3 o2 c2) :
    ScanClausesRel ws twoNv p1 p3 (o1 ++ o2) (c1 ++ c2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hp hlen hp32 hlits _ ih =>
    simpa using ScanClausesRel.cons hp hlen hp32 hlits (ih h2)

public theorem scanClausesRel_snoc {ws ws' : List (BitVec 32)} {twoNv pos wpos : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)} {lits : List (BitVec 32)}
    (h : ScanClausesRel ws twoNv pos wpos offs cls)
    (hwpos32 : wpos < 2 ^ 32)
    (hlits32 : lits.length < 2 ^ 32)
    (hfit : wpos + 1 + lits.length ≤ ws'.length)
    (htk : ws'.take wpos = ws.take wpos)
    (hdr_eq : ws'.getD wpos 0#32 = BitVec.ofNat 32 lits.length)
    (hsl : slice32 ws' (wpos + 1) lits.length = lits)
    (hbnd : ∀ l ∈ lits.map BitVec.toNat, l < twoNv) :
    ScanClausesRel ws' twoNv pos (wpos + 1 + lits.length)
      (offs ++ [BitVec.ofNat 32 wpos]) (cls ++ [lits.map BitVec.toNat]) := by
  have h1 : ScanClausesRel ws' twoNv pos wpos offs cls :=
    scanClausesRel_congr_take h (by omega) htk.symm
  have hlen_nat : (ws'.getD wpos 0#32).toNat = lits.length := by
    rw [hdr_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlits32]
  have hdec : decodeClauseAt ws' wpos = lits.map BitVec.toNat := by
    unfold decodeClauseAt
    rw [hlen_nat, hsl]
  have hsingle : ScanClausesRel ws' twoNv wpos (wpos + 1 + lits.length)
      [BitVec.ofNat 32 wpos] [lits.map BitVec.toNat] := by
    rw [← hdec, ← hlen_nat]
    exact .cons (by omega) (by rw [hlen_nat]; exact hfit) hwpos32
      (by rw [hdec]; exact hbnd) (.nil _)
  exact scanClausesRel_append h1 hsingle

public theorem scanClausesRel_take_self {ws : List (BitVec 32)} {twoNv pos totW : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (htot : totW ≤ ws.length)
    (h : ScanClausesRel ws twoNv pos totW offs cls) :
    ScanClausesRel (ws.take totW) twoNv pos totW offs cls := by
  refine scanClausesRel_congr_take h (by rw [List.length_take]; omega) ?_
  rw [List.take_take, Nat.min_self]

public theorem scanClausesRel_untake {ws : List (BitVec 32)} {twoNv pos totW : Nat}
    {offs : List (BitVec 32)} {cls : List (List Nat)}
    (htot : totW ≤ ws.length)
    (h : ScanClausesRel (ws.take totW) twoNv pos totW offs cls) :
    ScanClausesRel ws twoNv pos totW offs cls := by
  refine scanClausesRel_congr_take h htot ?_
  rw [List.take_take, Nat.min_self]

end LeanQbe.T.Examples.Vibesat.Xor
