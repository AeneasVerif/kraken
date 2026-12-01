/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.kissat_parse_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Dimacs.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.TumbleHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.Deps
public import LeanQbe.T.Examples.Kissat.Src.Parse
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Invariant & Read-Loop Helpers for `kissat_parse_clause` (`Proofs.Parse.IngestHelpers`)

Migrates `IngestClauseState`, header/witness bridges, and Loop-0 transitions over canonical
`FullHdr` + `ArrVals` (`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`,
zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Spec.Dimacs
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Dimacs

/-! ## 1. BitVec, CNF & `ParseClauseHdrPres` Auxiliaries -/

public theorem ing_bv32_lshr1_toNat (x : BitVec 32) :
    (x >>> (1#32 : BitVec 32)).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem ing_bv32_shl1_or_and1 {iv x : BitVec 32} (hiv : iv.toNat < 2 ^ 31) :
    ((iv <<< (1#32 : BitVec 32)) ||| (x &&& (1#32 : BitVec 32))).toNat =
      2 * iv.toNat + x.toNat % 2 := by
  have hsh : (iv <<< (1#32 : BitVec 32)).toNat = 2 * iv.toNat := by
    change (iv <<< 1).toNat = 2 * iv.toNat
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    omega
  have hand : (x &&& (1#32 : BitVec 32)).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_or,
    ← BitVec.testBit_toNat, ← BitVec.testBit_toNat, hsh, hand]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, Nat.mul_mod_right]
    have hx : (2 * iv.toNat + x.toNat % 2) % 2 = x.toNat % 2 := by omega
    rw [hx]; cases Nat.mod_two_eq_zero_or_one x.toNat <;> simp_all
  | succ k =>
    have hhi : (x.toNat % 2).testBit (k + 1) = false := by
      rw [Nat.testBit_succ, show (x.toNat % 2) / 2 = 0 by omega, Nat.zero_testBit]
    rw [hhi, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ,
      show 2 * iv.toNat / 2 = iv.toNat by omega,
      show (2 * iv.toNat + x.toNat % 2) / 2 = iv.toNat by omega]

public theorem ing_bv32_ofNat_lt_of_toNat {x : BitVec 32} {n : Nat} (hlt : x.toNat < n)
    (hn : n < 2 ^ 32 := by omega) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

public theorem ing_bv8_zext32_eq_iff (a b : BitVec 8) :
    BitVec.setWidth 32 a = BitVec.setWidth 32 b ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have ha : a.toNat < 2 ^ 8 := a.isLt
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] at h1
    exact h1
  · intro h; subst h; rfl

public theorem ing_bv8_sext32_sgt0_iff {v : BitVec 8} (hv : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    (0#32 : BitVec 32).slt (v.signExtend 32) = true ↔ v = 1#8 := by
  rcases hv with rfl | rfl | rfl <;> decide

public theorem ing_bv8_sext32_eq0_iff {v : BitVec 8} (hv : v = 0#8 ∨ v = 1#8 ∨ v = 0xFF#8) :
    (v.signExtend 32 == 0#32) = true ↔ v = 0#8 := by
  rcases hv with rfl | rfl | rfl <;> decide

public theorem ing_bv32_eq_zext8_eq {v : BitVec 32} {a : BitVec 8}
    (hv : v = BitVec.setWidth 32 a) :
    (v == BitVec.setWidth 32 a) = true := by
  subst hv; simp

public theorem ing_shiftDownCnf_entails_add (accCnf : CNF Nat) (cl : CNF.Clause Nat) :
    (shiftDownCnf (accCnf.add cl)).Entails (shiftDownCnf accCnf) := by
  simpa [CNF.relabel_id] using cnf_relabel_add_entails id accCnf cl

public theorem ing_cnf_relabel_entails_mono {pi : Nat → Nat} {F G : CNF Nat}
    (h : F.Entails G) : (CNF.relabel pi F).Entails (CNF.relabel pi G) := by
  rw [CNF.entails_def] at h ⊢
  intro α hsat
  rw [CNF.sat_def, CNF.eval_relabel] at hsat ⊢
  exact h (α ∘ pi) hsat

public theorem ing_cnf_entails_trans {A B C : CNF Nat}
    (h1 : A.Entails B) (h2 : B.Entails C) : A.Entails C := by
  rw [CNF.entails_def] at *
  intro α hsat
  exact h2 α (h1 α hsat)

public theorem ing_cnf_entails_cnfOfClauses_cons {F0 : CNF Nat} {cl : List Nat}
    {F_cur : List (List Nat)} (h1 : F0.Entails (cnfOfClauses F_cur))
    (h2 : F0.EntailsClause (cnfClause cl)) : F0.Entails (cnfOfClauses (cl :: F_cur)) := by
  rw [CNF.entails_def] at h1 ⊢
  rw [CNF.entails_clause_def] at h2
  intro α hsat
  rw [cnf_sat_cnfOfClauses_iff]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hmem
  · exact h2 α hsat
  · have hf := h1 α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hf
    exact hf c hmem

public theorem ing_unsat_of_entails_nil {F0 : CNF Nat}
    (h : F0.EntailsClause (cnfClause [])) : F0.Unsat :=
  unsat_of_entails_nil h

public theorem ing_tumble_bv_aux {n l : Nat} (hn : n < 2 ^ 28) (hl : l < 2 * 2 ^ 28) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n ∧
    (BitVec.ofNat 64 n + (1 : BitVec 64)).toNat = n + 1 ∧
    (BitVec.ofNat 32 n).toNat = n ∧
    (BitVec.setWidth 32 (BitVec.ofNat 64 l)).toNat = l ∧
    ((BitVec.setWidth 32 (BitVec.ofNat 64 l)) >>> (1 : Nat)).toNat = l / 2 ∧
    (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 l)) >>>
      (1 : Nat))).toNat = l / 2 := by
  have h1 : BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  have h2 : (BitVec.ofNat 64 n + (1 : BitVec 64)).toNat = n + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h3 : (BitVec.ofNat 32 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have h4 : (BitVec.setWidth 32 (BitVec.ofNat 64 l)).toNat = l := by
    simp [Nat.mod_eq_of_lt (by omega : l < 2 ^ 32)]
  have h5 : ((BitVec.setWidth 32 (BitVec.ofNat 64 l)) >>> (1 : Nat)).toNat = l / 2 := by
    change ((BitVec.setWidth 32 (BitVec.ofNat 64 l)) >>> 1#32).toNat = l / 2
    rw [ing_bv32_lshr1_toNat, h4]
  have h6 : (BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.ofNat 64 l)) >>>
      (1 : Nat))).toNat = l / 2 := by
    rw [BitVec.toNat_setWidth, h5, Nat.mod_eq_of_lt (by omega)]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

public theorem ing_tumble_shift_aux {n : Nat} (hn : n < 2 ^ 60) :
    (BitVec.ofNat 64 n <<< (1 : Nat)).toNat = 2 * n ∧
    ((BitVec.ofNat 64 n <<< (1 : Nat)) + (1 : BitVec 64)).toNat = 2 * n + 1 ∧
    ((BitVec.ofNat 64 n <<< (1 : Nat)) <<< (1 : Nat)).toNat = 4 * n ∧
    (((BitVec.ofNat 64 n <<< (1 : Nat)) <<< (1 : Nat)) + (1 : BitVec 64)).toNat = 4 * n + 1 ∧
    (((BitVec.ofNat 64 n <<< (1 : Nat)) + (1 : BitVec 64)) <<< (1 : Nat)).toNat = 4 * n + 2 ∧
    ((((BitVec.ofNat 64 n <<< (1 : Nat)) + (1 : BitVec 64)) <<< (1 : Nat)) +
      (1 : BitVec 64)).toNat = 4 * n + 3 := by
  have h0 : (BitVec.ofNat 64 n <<< (1 : Nat)).toNat = 2 * n := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [Nat.pow_one, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64)]; omega
  have h1 : ((BitVec.ofNat 64 n <<< (1 : Nat)) + (1 : BitVec 64)).toNat = 2 * n + 1 := by
    rw [BitVec.toNat_add, h0, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : ((BitVec.ofNat 64 n <<< (1 : Nat)) <<< (1 : Nat)).toNat = 4 * n := by
    rw [BitVec.toNat_shiftLeft, h0, Nat.shiftLeft_eq]
    simp only [Nat.pow_one, Nat.mod_eq_of_lt (by omega : 2 * n * 2 < 2 ^ 64)]; omega
  have h3 : (((BitVec.ofNat 64 n <<< (1 : Nat)) <<< (1 : Nat)) + (1 : BitVec 64)).toNat =
      4 * n + 1 := by
    rw [BitVec.toNat_add, h2, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h4 : (((BitVec.ofNat 64 n <<< (1 : Nat)) + (1 : BitVec 64)) <<< (1 : Nat)).toNat =
      4 * n + 2 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
    simp only [Nat.pow_one, Nat.mod_eq_of_lt (by omega : (2 * n + 1) * 2 < 2 ^ 64)]; omega
  have h5 : ((((BitVec.ofNat 64 n <<< (1 : Nat)) + (1 : BitVec 64)) <<< (1 : Nat)) +
      (1 : BitVec 64)).toNat = 4 * n + 3 := by
    rw [BitVec.toNat_add, h4, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

public theorem ing_tumble_ilit_eq {mv : Nat} {extend_cap : BitVec 64}
    {fd : List (BitVec 32)} {ivar : BitVec 32} {l : Nat}
    (htum : decide (mv < extend_cap.toNat) = true) (hivar_lt : ivar.toNat < mv)
    (hivar_eq : ivar = fd[l / 2]?.getD 0xFFFFFFFF#32)
    (hlit32 : (BitVec.setWidth 32 (BitVec.ofNat 64 l)).toNat = l)
    (hmv_lt : mv < 2 ^ 31) :
    ((ivar <<< (1 : Nat)) |||
      (BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& (1 : BitVec 32))).toNat =
      tumbleLit (decide (mv < extend_cap.toNat)) fd l ∧
    ((ivar <<< (1 : Nat)) |||
      (BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& (1 : BitVec 32))).toNat / 2 = ivar.toNat := by
  have heq : ((ivar <<< (1 : Nat)) |||
      (BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& (1 : BitVec 32))).toNat =
      tumbleLit (decide (mv < extend_cap.toNat)) fd l := by
    change ((ivar <<< 1#32) ||| (BitVec.setWidth 32 (BitVec.ofNat 64 l) &&& 1#32)).toNat = _
    rw [ing_bv32_shl1_or_and1 (by omega), hlit32, hivar_eq]
    unfold tumbleLit tumblePi; simp [htum]
  refine ⟨heq, ?_⟩
  rw [heq]; unfold tumbleLit tumblePi; simp [htum, hivar_eq]; omega

public theorem ing_tumble_mapped_lt {mv next e : Nat} {fd : List (BitVec 32)}
    (hm : TumbleInv true mv next fd) (he : e < mv)
    (hmap : fd[e]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32) :
    (fd[e]?.getD 0xFFFFFFFF#32).toNat < mv := by
  have htm := hm rfl
  rcases htm.2.2.1 e he with hff | hlt
  · exact absurd hff hmap
  · exact Nat.lt_of_lt_of_le hlt htm.1

public theorem ing_parseClause_lit_step {cnfBytes : List UInt8} {mv i0 k j l : Nat}
    {acc : List Nat} {rest : List UInt8}
    (hn : nextLitPure mv (cnfBytes.drop k) = .lit l rest) (hdrop : cnfBytes.drop j = rest)
    (hkj : k < j) (hj_hi : j ≤ cnfBytes.length)
    (hpca : parseClauseAux (cnfBytes.length - k + 1) mv (acc.map kissatLitToDimacsLiteral)
      (cnfBytes.drop k) = parseClause mv (cnfBytes.drop i0)) :
    parseClauseAux (cnfBytes.length - j + 1) mv ((l :: acc).map kissatLitToDimacsLiteral)
      (cnfBytes.drop j) = parseClause mv (cnfBytes.drop i0) := by
  rw [← hpca, parseClauseAux_eq_nextLitPure (bs := cnfBytes.drop k), hn, ← hdrop, List.map_cons]
  exact parseClauseAux_fuel_irrel (by simp [List.length_drop])
    (by simp [List.length_drop]; omega)

/-- Reflexivity of `ParseClauseHdrPres`. -/
public theorem parseClauseHdrPres_refl (h : FullHdr) : ParseClauseHdrPres h h :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Transitivity of `ParseClauseHdrPres`. -/
public theorem parseClauseHdrPres_trans {h1 h2 h3 : FullHdr}
    (h12 : ParseClauseHdrPres h1 h2) (h23 : ParseClauseHdrPres h2 h3) :
    ParseClauseHdrPres h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.cur_level.trans h12.cur_level, h23.propagated.trans h12.propagated,
   h23.fuel.trans h12.fuel, h23.oom.trans h12.oom, h23.probing.trans h12.probing,
   h23.inconsistent.trans h12.inconsistent, h23.dense_mode.trans h12.dense_mode,
   h23.tmp_len.trans h12.tmp_len, h23.min_clr_len.trans h12.min_clr_len,
   h23.delayed_len.trans h12.delayed_len, h23.search_ticks.trans h12.search_ticks,
   h23.stable.trans h12.stable⟩

/-- Updating `d.cur`/`d.val` preserves `ParseClauseHdrPres`. -/
public theorem parseClauseHdrPres_set_d {h0 h : FullHdr} (hp : ParseClauseHdrPres h0 h)
    (cur' val' : BitVec 64) :
    ParseClauseHdrPres h0 (h.set_d { h.d with cur := cur', val := val' }) :=
  ⟨hp.cfg, hp.cur_level, hp.propagated, hp.fuel, hp.oom, hp.probing, hp.inconsistent,
   hp.dense_mode, hp.tmp_len, hp.min_clr_len, hp.delayed_len, hp.search_ticks, hp.stable⟩

/-- `ParseSparseInvW` preservation across level-0 `kissat_assign_at_level`. -/
public theorem parseSparseInvW_assign_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : ParseHdrBounds h) (hl : ArrLensOk h parseClauseArrs vs)
    (hsp : ParseSparseInvW F0 F_cur h vs)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    {flags' : List (BitVec 32)} {phases' : List (BitVec 8)}
    (hfl_len : flags'.length = h.max_vars.toNat)
    (hph_len : phases'.length = h.max_vars.toNat)
    (unass' unfl' : BitVec 64) :
    let v := lit.toNat / 2
    let h' := ((h.set_trail_end (h.trail_end + 1#64)).set_unassigned unass').set_unflushed unfl'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set v 0#32
        reason := vs.reason.set v 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat)
        phases := phases' }
    ParseHdrBounds h' ∧ ArrLensOk h' parseClauseArrs vs' ∧ ParseSparseInvW F0 F_cur h' vs' := by
  intro v h' vs'
  have hl_dp : ArrLensOk h densePropArrs vs := arrLensOk_mono (by decide) hl
  obtain ⟨hd', _, hwl0'⟩ :=
    level0WitnessInv_assignLvl0 hb.dense hl_dp (hsp.witness.toLevel0 hsp.cur_level_zero)
      hlit hun hent hfl_len hph_len unass' unfl'
  have hcl0' : h'.cur_level = 0#64 := hsp.cur_level_zero
  have hft0' : (vs'.frame_trail[0]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    change (vs.frame_trail[0]?.getD 0#32).toNat ≤ (h.trail_end + 1#64).toNat
    have hte_lt := level0WitnessInv_trail_end_lt_of_unassigned
      (hsp.witness.toLevel0 hsp.cur_level_zero) hlit hun
    have hmx32 := denseHdrBounds_max_vars_lt32 hb.dense
    have hcv_le := hb.dense.cur_vars_le
    have hte_add : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hft0 := hsp.witness.frame_trail_lt 0 (Nat.zero_le _)
    rw [hte_add]; omega
  have hb' : ParseHdrBounds h' :=
    { dense := hd'
      mv_lt := hb.mv_lt
      mv_le_max := hb.mv_le_max
      nc_lt := hb.nc_lt
      delayed_cap_lt := hb.delayed_cap_lt
      extend_cap_lt := hb.extend_cap_lt
      extend_len_le := hb.extend_len_le
      tmp_len_le := hb.tmp_len_le }
  have hl' : ArrLensOk h' parseClauseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (rfl : h.CfgEq h') a]
    have ha0 := hl a ha
    have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
    have hlvl_len : vs.level.length = h.max_vars.toNat := hl .level (by decide)
    have hrsn_len : vs.reason.length = h.max_vars.toNat := hl .reason (by decide)
    have htrl_len : vs.trail.length = h.max_vars.toNat := hl .trail (by decide)
    have htp_len : vs.trail_pos.length = h.max_vars.toNat := hl .trail_pos (by decide)
    have hmx' : h'.max_vars = h.max_vars := rfl
    cases a <;>
      first
      | exact ha0
      | exact hfl_len
      | exact hph_len
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, expectedArrLen, vs'] at *
         rw [hmx']; simp_all)
  exact ⟨hb', hl',
    { witness := hwl0'.toCore hft0'
      cur_level_zero := hcl0'
      marks_clear := hsp.marks_clear
      arena_nodup := hsp.arena_nodup
      last_learned := hsp.last_learned
      extend_len_le := hsp.extend_len_le
      dense_zero := hsp.dense_zero }⟩

/-! ## 2. Clause Read Invariant (`IngestClauseState`) -/

/-- State invariant maintained across Loop 0 (`read_next_lit`, `tumble`, `mark/dedup`).
`vs.mark` holds nonzero marks during Loop 0; `lit_mark` stays zero throughout. -/
public structure IngestClauseState (accCnf : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (acc : List Nat) (cnt : BitVec 32) (taut : Bool)
    (h : FullHdr) (vs : ArrVals) : Prop where
  pres : ParseClauseHdrPres h0 h
  hd_mv : h.d.mv = h0.d.mv
  bounds : ParseHdrBounds h
  lens : ArrLensOk h parseClauseArrs vs
  hcv0 : h0.cur_vars.toNat =
    (if h0.d.mv.toNat < h0.extend_cap.toNat then h0.extend_len.toNat else h0.d.mv.toNat)
  hcv : h.cur_vars.toNat =
    (if h0.d.mv.toNat < h0.extend_cap.toNat then h.extend_len.toNat else h0.d.mv.toNat)
  hcl0 : h.cur_level = 0#64
  htm0 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
    h0.extend_len.toNat vs0.frame_dec
  htm : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
    h.extend_len.toNat vs.frame_dec
  hcov : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec
    (shiftDownCnf accCnf)
  hw : CoreWitnessInv
    (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec)
      (shiftDownCnf accCnf))
    F_cur h vs
  hlit_mrk0 : ∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8
  han : ArenaVarsNodup h.arena_len.toNat vs.arena
  hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned
  hext_le : h.extend_len.toNat ≤ h.extend_cap.toNat
  hdm0 : h.dense_mode = 0#64
  hrel_eq :
    CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec)
      (shiftDownCnf accCnf) =
    CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
      (shiftDownCnf accCnf)
  hacc_pos : ∀ l ∈ acc, l < 2 * h0.d.mv.toNat
  hacc_map : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true →
    ∀ l ∈ acc, vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
  hcnt_le_acc : cnt.toNat ≤ acc.length
  hcnt_le : cnt.toNat ≤ h0.d.mv.toNat
  htmp_wf : ∀ k < cnt.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
    (vs.tmp_lits[k]?.getD 0#32).toNat ∈
      acc.map (tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec)
  htmp_cov : taut = false → ∀ l ∈ acc, ∃ k < cnt.toNat,
    (vs.tmp_lits[k]?.getD 0#32).toNat =
      tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l
  htmp_nd : ((vs.tmp_lits.take cnt.toNat).map fun x => x.toNat / 2).Nodup
  htmp_mrk_ne0 : ∀ k < cnt.toNat,
    vs.mark[(vs.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#8 ≠ 0#8
  hmrk_only : ∀ v < h0.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
    ∃ k < cnt.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat / 2 = v
  htaut_f : taut = false → ∀ k < cnt.toNat,
    vs.mark[(vs.tmp_lits[k]?.getD 0#32).toNat / 2]?.getD 0#8 =
      BitVec.setWidth 8 (((vs.tmp_lits[k]?.getD 0#32) &&& 1#32) + 1#32)
  htaut_t : taut = true → ∀ α : Nat → Bool,
    (shiftDownClause (CNF.Clause.ofLiterals
      (acc.reverse.map kissatLitToDimacsLiteral))).Sat α
  htaut_len : taut = true → 2 ≤ acc.length
  hvals_pres : ∀ l < 2 * h0.cur_vars.toNat, vs.values[l]?.getD 0#8 = vs0.values[l]?.getD 0#8
  hfd_mono : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true → ∀ e < h0.d.mv.toNat,
    vs0.frame_dec[e]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    vs.frame_dec[e]?.getD 0xFFFFFFFF#32 = vs0.frame_dec[e]?.getD 0xFFFFFFFF#32
  hval_rel : ∀ vext, 2 * h0.d.mv.toNat ≤ vext.length →
    TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs0.frame_dec vext vs0.values →
    TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.values →
    TumbleValsRel (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      vs.frame_dec vext vs.values ∧
    TumbleUnusedZero (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h.extend_len.toNat vs.values
  hext_mono : h0.extend_len.toNat ≤ h.extend_len.toNat
  hte : h.trail_end = h0.trail_end

public theorem ingest_cs_cur_vars_le_mv {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut : Bool}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs) :
    h.cur_vars.toNat ≤ h0.d.mv.toNat := by
  rw [hcs.hcv]; split
  · exact (hcs.htm (decide_eq_true ‹_›)).1
  · exact Nat.le_refl _

public theorem ingest_cs_sparse_of_marks_clear {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut : Bool}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    {mrk' : List (BitVec 8)}
    (hmrk_len : mrk'.length = h.max_vars.toNat)
    (hmrk_zero : ∀ v < h.max_vars.toNat, mrk'[v]?.getD 0#8 = 0#8) :
    let vs' := { vs with mark := mrk' }
    ArrLensOk h parseClauseArrs vs' ∧
    ParseSparseInvW
      (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec)
        (shiftDownCnf accCnf))
      F_cur h vs' := by
  intro vs'
  refine ⟨fun a ha => ?_, ?_⟩
  · have ha0 := hcs.lens a ha
    cases a <;>
      first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, expectedArrLen, vs'] at *
         exact hmrk_len)
  · exact
      { witness := coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := vs')
          rfl rfl rfl rfl rfl rfl rfl rfl rfl hcs.hw
        cur_level_zero := hcs.hcl0
        marks_clear := ⟨hmrk_zero, hcs.hlit_mrk0⟩
        arena_nodup := hcs.han
        last_learned := hcs.hll
        extend_len_le := hcs.hext_le
        dense_zero := hcs.hdm0 }

public theorem ingest_cs_init {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals}
    (hb0 : ParseHdrBounds h0) (hl0 : ArrLensOk h0 parseClauseArrs vs0)
    (hcv0 : h0.cur_vars.toNat =
      (if h0.d.mv.toNat < h0.extend_cap.toNat then h0.extend_len.toNat else h0.d.mv.toNat))
    (hcl0 : h0.cur_level = 0#64)
    (htm0 : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h0.extend_len.toNat vs0.frame_dec)
    (hcov0 : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec
      (shiftDownCnf accCnf))
    (hsp0 : ParseSparseInvW
      (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs0.frame_dec)
        (shiftDownCnf accCnf))
      F_cur h0 vs0) :
    IngestClauseState accCnf F_cur h0 vs0 [] 0#32 false h0 vs0 :=
  { pres := parseClauseHdrPres_refl h0
    hd_mv := rfl
    bounds := hb0
    lens := hl0
    hcv0 := hcv0
    hcv := hcv0
    hcl0 := hcl0
    htm0 := htm0
    htm := htm0
    hcov := hcov0
    hw := hsp0.witness
    hlit_mrk0 := hsp0.marks_clear.2
    han := hsp0.arena_nodup
    hll := hsp0.last_learned
    hext_le := hsp0.extend_len_le
    hdm0 := hsp0.dense_zero
    hrel_eq := rfl
    hacc_pos := fun _ hm => by cases hm
    hacc_map := fun _ _ hm => by cases hm
    hcnt_le_acc := Nat.zero_le _
    hcnt_le := Nat.zero_le _
    htmp_wf := fun _ hk => by simp at hk
    htmp_cov := fun _ _ hm => by cases hm
    htmp_nd := by simp
    htmp_mrk_ne0 := fun _ hk => by simp at hk
    hmrk_only := fun v hv hne => absurd (hsp0.marks_clear.1 v hv) hne
    htaut_f := fun _ _ hk => by simp at hk
    htaut_t := fun h => by cases h
    htaut_len := fun h => by cases h
    hvals_pres := fun _ _ => rfl
    hfd_mono := fun _ _ _ _ => rfl
    hval_rel := fun _ _ hr hu => ⟨hr, hu⟩
    hext_mono := Nat.le_refl _
    hte := rfl }

public theorem ingest_cs_upd_dcur {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut : Bool}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (cur' val' : BitVec 64) :
    let h' := h.set_d { h.d with cur := cur', val := val' }
    IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h' vs :=
  { pres := parseClauseHdrPres_set_d hcs.pres cur' val'
    hd_mv := hcs.hd_mv
    bounds := parseHdrBounds_set_d_cur_val hcs.bounds cur' val'
    lens := arrLensOk_congr_hdr rfl hcs.lens
    hcv0 := hcs.hcv0
    hcv := hcs.hcv
    hcl0 := hcs.hcl0
    htm0 := hcs.htm0
    htm := hcs.htm
    hcov := hcs.hcov
    hw := coreWitnessInv_congr_hdr hcs.hw rfl rfl rfl rfl rfl rfl rfl
    hlit_mrk0 := hcs.hlit_mrk0
    han := hcs.han
    hll := hcs.hll
    hext_le := hcs.hext_le
    hdm0 := hcs.hdm0
    hrel_eq := hcs.hrel_eq
    hacc_pos := hcs.hacc_pos
    hacc_map := hcs.hacc_map
    hcnt_le_acc := hcs.hcnt_le_acc
    hcnt_le := hcs.hcnt_le
    htmp_wf := hcs.htmp_wf
    htmp_cov := hcs.htmp_cov
    htmp_nd := hcs.htmp_nd
    htmp_mrk_ne0 := hcs.htmp_mrk_ne0
    hmrk_only := hcs.hmrk_only
    htaut_f := hcs.htaut_f
    htaut_t := hcs.htaut_t
    htaut_len := hcs.htaut_len
    hvals_pres := hcs.hvals_pres
    hfd_mono := hcs.hfd_mono
    hval_rel := hcs.hval_rel
    hext_mono := hcs.hext_mono
    hte := hcs.hte }

public theorem ingest_cs_tumble_map {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut : Bool}
    {l : Nat}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (htum : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true)
    (hl_lt : l / 2 < h0.d.mv.toNat)
    (hun : vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    let nxt := h.extend_len.toNat
    let fd' := vs.frame_dec.set (l / 2) (BitVec.ofNat 32 nxt)
    let vals' := (vs.values.set (2 * nxt) 0#8).set (2 * nxt + 1) 0#8
    let wvec' := (((vs.watch_vec.set (4 * nxt) 0#32).set (4 * nxt + 1) 0#32).set
      (4 * nxt + 2) 0#32).set (4 * nxt + 3) 0#32
    let h' := (h.set_extend_len (BitVec.ofNat 64 (nxt + 1))).set_cur_vars
      (BitVec.ofNat 64 (nxt + 1))
    let vs' := { vs with frame_dec := fd', values := vals', watch_vec := wvec' }
    nxt < h0.d.mv.toNat ∧
    fd'[l / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 nxt ∧
    fd'[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
    IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h' vs' := by
  intro nxt fd' vals' wvec' h' vs'
  have htum_lt : h0.d.mv.toNat < h0.extend_cap.toNat := of_decide_eq_true htum
  have hmv_eq : h.d.mv = h0.d.mv := hcs.hd_mv
  have hec_eq : h.extend_cap = h0.extend_cap := congrArg FullHdrCfg.extend_cap hcs.pres.cfg
  have hmx_eq : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcs.pres.cfg
  have htm_h : TumbleMapInv h0.d.mv.toNat nxt vs.frame_dec := hcs.htm htum
  have hnxt_lt : nxt < h0.d.mv.toNat := tumbleMapInv_next_lt htm_h hl_lt hun
  have hmv_lt : h0.d.mv.toNat < 2 ^ 28 := hmv_eq ▸ hcs.bounds.mv_lt
  have hmx_lt : h0.max_vars.toNat < 2 * 2 ^ 28 := hmx_eq ▸ hcs.bounds.dense.max_vars_lt
  have hmv_le_mx : h0.d.mv.toNat ≤ h0.max_vars.toNat := hmv_eq ▸ hmx_eq ▸ hcs.bounds.mv_le_max
  have hfd_len : vs.frame_dec.length = h0.max_vars.toNat + 1 :=
    hmx_eq ▸ hcs.lens .frame_dec (by decide)
  have hvals_len : vs.values.length = 2 * h0.max_vars.toNat :=
    hmx_eq ▸ hcs.lens .values (by decide)
  have hcv_eq : h.cur_vars.toNat = nxt := by
    have h1 := hcs.hcv; simp only [htum_lt, ↓reduceIte] at h1; exact h1
  have hnxt1_lt64 : nxt + 1 < 2 ^ 64 := by omega
  have hnxt1_to : (BitVec.ofNat 64 (nxt + 1)).toNat = nxt + 1 :=
    Nat.mod_eq_of_lt hnxt1_lt64
  have hne_ff : BitVec.ofNat 32 nxt ≠ 0xFFFFFFFF#32 := by
    intro hff
    have h1 := congrArg BitVec.toNat hff
    simp only [BitVec.toNat_ofNat] at h1
    change nxt % 2 ^ 32 = 2 ^ 32 - 1 at h1
    omega
  have hget_self : fd'[l / 2]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 nxt := by
    dsimp only [fd']
    rw [List.getElem?_set_self (by omega)]; rfl
  have htm' : TumbleInv (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) h0.d.mv.toNat
      h'.extend_len.toNat fd' := by
    intro _
    change TumbleMapInv h0.d.mv.toNat (BitVec.ofNat 64 (nxt + 1)).toNat fd'
    rw [hnxt1_to]
    exact tumbleMapInv_set htm_h hl_lt (by omega) (by omega) hun
  have hcov' : TumbleCovers (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) fd'
      (shiftDownCnf accCnf) :=
    tumbleCovers_set hcs.hcov hun
  have hrel_step :
      CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) fd')
        (shiftDownCnf accCnf) =
      CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec)
        (shiftDownCnf accCnf) :=
    cnf_relabel_tumble_set hcs.hcov hun
  let vs_z : ArrVals := { vs with mark := List.replicate h.max_vars.toNat 0#8 }
  have hlen_z : ArrLensOk h parseClauseArrs vs_z := fun a ha => by
    have ha0 := hcs.lens a ha
    cases a <;>
      first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, expectedArrLen, vs_z] at *; simp)
  have hsp_z : ParseSparseInvW
      (CNF.relabel (tumblePi true vs.frame_dec) (shiftDownCnf accCnf)) F_cur h vs_z :=
    { witness := coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := vs_z)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (htum ▸ hcs.hw)
      cur_level_zero := hcs.hcl0
      marks_clear := ⟨fun v hv => by simp [vs_z, hv], hcs.hlit_mrk0⟩
      arena_nodup := hcs.han
      last_learned := hcs.hll
      extend_len_le := hcs.hext_le
      dense_zero := hcs.hdm0 }
  obtain ⟨hb', hlen', hsp_fresh⟩ :=
    parseSparseInvW_tumble_fresh_var hcs.bounds hlen_z (hmv_eq ▸ hec_eq ▸ htum_lt)
      hcv_eq (hmv_eq ▸ hnxt_lt) (htum ▸ hcs.hcov) hun hsp_z
  have hlen'_vs : ArrLensOk h' parseClauseArrs vs' := fun a ha => by
    have ha0 := hlen' a ha
    have hmrk_l : vs.mark.length = h.max_vars.toNat := hcs.lens .mark (by decide)
    have hmx' : h'.max_vars = h.max_vars := rfl
    cases a <;>
      first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, expectedArrLen, vs'] at *
         rw [hmx', hmrk_l])
  have hw' : CoreWitnessInv
      (CNF.relabel (tumblePi (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) fd')
        (shiftDownCnf accCnf))
      F_cur h' vs' := by
    have h1 := coreWitnessInv_congr_vals (vs₁ := { vs_z with
        frame_dec := fd', values := vals', watch_vec := wvec' }) (vs₂ := vs')
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hsp_fresh.witness
    rw [htum]; exact h1
  refine ⟨hnxt_lt, hget_self, hget_self ▸ hne_ff, ?_⟩
  refine
    { pres :=
        ⟨hcs.pres.cfg, hcs.pres.cur_level, hcs.pres.propagated, hcs.pres.fuel, hcs.pres.oom,
         hcs.pres.probing, hcs.pres.inconsistent, hcs.pres.dense_mode, hcs.pres.tmp_len,
         hcs.pres.min_clr_len, hcs.pres.delayed_len, hcs.pres.search_ticks, hcs.pres.stable⟩
      hd_mv := hcs.hd_mv
      bounds := hb'
      lens := hlen'_vs
      hcv0 := hcs.hcv0
      hcv := by
        dsimp only [h']; simp only [htum_lt, ↓reduceIte]; rfl
      hcl0 := hcs.hcl0
      htm0 := hcs.htm0
      htm := htm'
      hcov := hcov'
      hw := hw'
      hlit_mrk0 := hsp_fresh.marks_clear.2
      han := hsp_fresh.arena_nodup
      hll := hsp_fresh.last_learned
      hext_le := hsp_fresh.extend_len_le
      hdm0 := hsp_fresh.dense_zero
      hrel_eq := hrel_step.trans hcs.hrel_eq
      hacc_pos := hcs.hacc_pos
      hacc_map := fun ht u hu => by
        have hmap := hcs.hacc_map ht u hu
        have hne : l / 2 ≠ u / 2 := fun h => hmap (h ▸ hun)
        dsimp only [vs', fd']
        rw [List.getElem?_set_ne hne]; exact hmap
      hcnt_le_acc := hcs.hcnt_le_acc
      hcnt_le := hcs.hcnt_le
      htmp_wf := fun k hk => by
        obtain ⟨hlt, hmem⟩ := hcs.htmp_wf k hk
        refine ⟨?_, ?_⟩
        · dsimp only [h', vs', FullHdr.set_cur_vars, FullHdr.set_extend_len]
          rw [hnxt1_to]; rw [hcv_eq] at hlt; omega
        rw [List.mem_map] at hmem ⊢
        obtain ⟨u, hu, heq⟩ := hmem
        refine ⟨u, hu, ?_⟩
        rw [tumbleLit_set_eq hun (fun ht => hcs.hacc_map ht u hu), heq]
      htmp_cov := fun ht u hu => by
        obtain ⟨k, hk, heq⟩ := hcs.htmp_cov ht u hu
        exact ⟨k, hk, heq.trans (tumbleLit_set_eq hun (fun ht' => hcs.hacc_map ht' u hu)).symm⟩
      htmp_nd := hcs.htmp_nd
      htmp_mrk_ne0 := hcs.htmp_mrk_ne0
      hmrk_only := hcs.hmrk_only
      htaut_f := hcs.htaut_f
      htaut_t := hcs.htaut_t
      htaut_len := hcs.htaut_len
      hvals_pres := fun u hu => by
        have hlt_nxt : u < 2 * nxt := by
          have h0cv := hcs.hcv0; simp only [htum_lt, ↓reduceIte] at h0cv
          have hex_le := hcs.hext_mono
          omega
        dsimp only [vs', vals']
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact hcs.hvals_pres u hu
      hfd_mono := fun ht e he hmap => by
        have hne : l / 2 ≠ e := by
          intro heq
          have h1 := hcs.hfd_mono ht (l / 2) hl_lt (heq ▸ hmap)
          rw [hun] at h1
          exact hmap (heq ▸ h1.symm)
        dsimp only [vs', fd']; rw [List.getElem?_set_ne hne]; exact hcs.hfd_mono ht e he hmap
      hval_rel := fun vext hvl hr hu => by
        obtain ⟨hr_p, hu_p⟩ := hcs.hval_rel vext hvl hr hu
        have huz' := tumbleUnusedZero_zero_pair hu_p (by omega)
        refine ⟨tumbleValsRel_set_unmapped
          (tumbleValsRel_zero_pair hcs.htm hr_p htum)
          huz' hl_lt (by omega) hnxt_lt (by omega) hun, ?_⟩
        change TumbleUnusedZero _ _ (BitVec.ofNat 64 (nxt + 1)).toNat _
        rw [hnxt1_to]
        exact tumbleUnusedZero_mono huz' (Nat.le_succ _)
      hext_mono := by
        change h0.extend_len.toNat ≤ (BitVec.ofNat 64 (nxt + 1)).toNat
        rw [hnxt1_to]; exact Nat.le_trans hcs.hext_mono (Nat.le_succ _)
      hte := hcs.hte }

private theorem ingest_taut_of_pair {acc : List Nat} {l : Nat}
    (hl_mem : l ∈ acc) (hn_mem : l ^^^ 1 ∈ acc) :
    ∀ α : Nat → Bool, (shiftDownClause (CNF.Clause.ofLiterals
      (acc.map kissatLitToDimacsLiteral))).Sat α := by
  intro α
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  have hn_lits : ∀ u ∈ acc, (litVar u, !litSign u) ∈
      (shiftDownClause (CNF.Clause.ofLiterals (acc.map kissatLitToDimacsLiteral))).literals := by
    intro u hu
    unfold shiftDownClause
    simp only [CNF.Clause.literals_ofLiterals, List.mem_map]
    refine ⟨kissatLitToDimacsLiteral u, ⟨u, hu, rfl⟩, ?_⟩
    simp [kissatLitToDimacsLiteral]
  have h1 := hn_lits l hl_mem
  have h2 := hn_lits (l ^^^ 1) hn_mem
  rw [CNF.Clause.mem_literals_iff] at h1 h2
  have hvn : litVar (l ^^^ 1) = litVar l := by simpa [litNeg] using litVar_litNeg l
  have hsn : litSign (l ^^^ 1) = !(litSign l) := by simpa [litNeg] using litSign_litNeg l
  cases ha : α (litVar l) <;> cases hs : litSign l
  · refine ⟨(litVar (l ^^^ 1), !litSign (l ^^^ 1)), h2, ?_⟩
    rw [hvn, hsn, hs]; simp [ha]
  · exact ⟨(litVar l, !litSign l), h1, by simp [ha, hs]⟩
  · exact ⟨(litVar l, !litSign l), h1, by simp [ha, hs]⟩
  · refine ⟨(litVar (l ^^^ 1), !litSign (l ^^^ 1)), h2, ?_⟩
    rw [hvn, hsn, hs]; simp [ha]

private theorem ingest_taut_reverse {acc : List Nat}
    (h : ∀ α : Nat → Bool, (shiftDownClause (CNF.Clause.ofLiterals
      (acc.map kissatLitToDimacsLiteral))).Sat α) :
    ∀ α : Nat → Bool, (shiftDownClause (CNF.Clause.ofLiterals
      (acc.reverse.map kissatLitToDimacsLiteral))).Sat α := by
  intro α
  obtain ⟨lit, hmem, heq⟩ := (CNF.Clause.sat_iff_exists_mem_eq).mp (h α)
  rw [CNF.Clause.sat_iff_exists_mem_eq]
  refine ⟨lit, ?_, heq⟩
  rw [← CNF.Clause.mem_literals_iff] at hmem ⊢
  unfold shiftDownClause at hmem ⊢
  simp only [CNF.Clause.literals_ofLiterals, List.mem_map, List.mem_reverse] at hmem ⊢
  obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hmem
  exact ⟨kissatLitToDimacsLiteral u, ⟨u, hu, rfl⟩, hx⟩

private theorem nodup_lt_length_le : ∀ {n : Nat} {xs : List Nat},
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro xs _ hsub
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => exact absurd (hsub x List.mem_cons_self) (Nat.not_lt_zero x)
  | succ k ih =>
    intro xs hnd hsub
    by_cases hmem : k ∈ xs
    · have hnd' : (xs.erase k).Nodup := hnd.erase k
      have hsub' : ∀ x ∈ xs.erase k, x < k := by
        intro x hx
        have hne : x ≠ k := fun h => hnd.not_mem_erase (h ▸ hx)
        have hx0 := hsub x (List.mem_of_mem_erase hx)
        omega
      have hle := ih hnd' hsub'
      have hlen := List.length_erase_of_mem hmem
      omega
    · have hsub' : ∀ x ∈ xs, x < k := by
        intro x hx
        have hx0 := hsub x hx
        have hne : x ≠ k := fun h => hmem (h ▸ hx)
        omega
      exact Nat.le_trans (ih hnd hsub') (Nat.le_succ k)

private theorem list_take_succ_set_eq {α : Type} {xs : List α} {n : Nat} {v : α}
    (hn : n < xs.length) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ k => simp [List.take_succ_cons, ih (by simp at hn; omega)]

public theorem ingest_cs_mark_new {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut : Bool}
    {l : Nat} {ilit ivar : BitVec 32}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (hl_lt : l < 2 * h0.d.mv.toNat)
    (hl_map : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true →
      vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hilit : ilit.toNat =
      tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l)
    (hivar : ivar.toNat = ilit.toNat / 2)
    (hmrk0 : vs.mark[ivar.toNat]?.getD 0#8 = 0#8) :
    let sm := BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32)
    let vs' :=
      { vs with mark := vs.mark.set ivar.toNat sm, tmp_lits := vs.tmp_lits.set cnt.toNat ilit }
    cnt.toNat < h0.d.mv.toNat ∧
    IngestClauseState accCnf F_cur h0 vs0 (l :: acc) (cnt + 1#32) taut h vs' := by
  intro sm vs'
  have hmv_eq : h.d.mv = h0.d.mv := hcs.hd_mv
  have hmx_eq : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcs.pres.cfg
  have hmv_lt : h0.d.mv.toNat < 2 ^ 28 := hmv_eq ▸ hcs.bounds.mv_lt
  have hmx_lt : h0.max_vars.toNat < 2 * 2 ^ 28 := hmx_eq ▸ hcs.bounds.dense.max_vars_lt
  have hmv_le_mx : h0.d.mv.toNat ≤ h0.max_vars.toNat := hmv_eq ▸ hmx_eq ▸ hcs.bounds.mv_le_max
  have hcv_le_mv := ingest_cs_cur_vars_le_mv hcs
  have hilit_lt : ilit.toNat < 2 * h.cur_vars.toNat := by
    rw [hilit, hcs.hcv]
    simpa using tumbleLit_lt_cv hcs.htm hl_lt hl_map
  have hivar_lt_cv : ivar.toNat < h.cur_vars.toNat := by omega
  have hivar_lt_mx : ivar.toNat < h0.max_vars.toNat := by omega
  have hnotin : ∀ k < cnt.toNat, (vs.tmp_lits[k]?.getD 0#32).toNat / 2 ≠ ivar.toNat :=
    fun k hk hdiv => hcs.htmp_mrk_ne0 k hk (hdiv ▸ hmrk0)
  have hmrk_len : vs.mark.length = h0.max_vars.toNat := hmx_eq ▸ hcs.lens .mark (by decide)
  have htmp_len : vs.tmp_lits.length = h0.max_vars.toNat :=
    hmx_eq ▸ hcs.lens .tmp_lits (by decide)
  have hcnt_le : cnt.toNat ≤ h0.d.mv.toNat := hcs.hcnt_le
  have hcnt_lt : cnt.toNat < h0.d.mv.toNat := by
    have hnd : (ivar.toNat :: (vs.tmp_lits.take cnt.toNat).map fun x => x.toNat / 2).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, hcs.htmp_nd⟩
      rw [List.mem_map] at hmem
      obtain ⟨x, hx, hxd⟩ := hmem
      rw [List.mem_iff_getElem] at hx
      obtain ⟨k, hk, hget⟩ := hx
      have hk_cnt : k < cnt.toNat := by simp [List.length_take] at hk; omega
      have hktmp : k < vs.tmp_lits.length := by omega
      have hget' : vs.tmp_lits[k]?.getD 0#32 = x := by
        rw [List.getElem?_eq_getElem hktmp, Option.getD_some]
        simpa [List.getElem_take] using hget
      exact hnotin k hk_cnt (hget' ▸ hxd)
    have hsub : ∀ v ∈ (ivar.toNat :: (vs.tmp_lits.take cnt.toNat).map fun x => x.toNat / 2),
        v < h0.d.mv.toNat := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      · rw [List.mem_map] at hv'
        obtain ⟨x, hx, rfl⟩ := hv'
        rw [List.mem_iff_getElem] at hx
        obtain ⟨k, hk, hget⟩ := hx
        have hk_cnt : k < cnt.toNat := by simp [List.length_take] at hk; omega
        have hktmp : k < vs.tmp_lits.length := by omega
        have hget' : vs.tmp_lits[k]?.getD 0#32 = x := by
          rw [List.getElem?_eq_getElem hktmp, Option.getD_some]
          simpa [List.getElem_take] using hget
        have hlt1 := (hcs.htmp_wf k hk_cnt).1
        rw [hget'] at hlt1; omega
    have hle := nodup_lt_length_le hnd hsub
    simp only [List.length_cons, List.length_map, List.length_take] at hle
    rw [Nat.min_eq_left (by omega)] at hle
    omega
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 :=
    ing_bv32_ofNat_lt_of_toNat hcnt_lt (by omega)
  have hsm_ne0 : sm ≠ 0#8 := by
    intro h0
    have h1 : (((ilit &&& 1#32) + 1#32).toNat % 2 ^ 8) = 0 := by
      simpa [sm, BitVec.toNat_setWidth] using congrArg BitVec.toNat h0
    have hand : (ilit &&& 1#32).toNat ≤ 1 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
      omega
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have htmp_k : ∀ k < cnt.toNat, vs'.tmp_lits[k]?.getD 0#32 = vs.tmp_lits[k]?.getD 0#32 :=
    fun k hk => by dsimp only [vs']; rw [List.getElem?_set_ne (by omega)]
  have htmp_self : vs'.tmp_lits[cnt.toNat]?.getD 0#32 = ilit := by
    dsimp only [vs']; rw [List.getElem?_set_self (by omega)]; rfl
  have hlen' : ArrLensOk h parseClauseArrs vs' := fun a ha => by
    have ha0 := hcs.lens a ha
    have hmrk_l : vs.mark.length = h.max_vars.toNat := hcs.lens .mark (by decide)
    have htmp_l : vs.tmp_lits.length = h.max_vars.toNat := hcs.lens .tmp_lits (by decide)
    cases a <;>
      first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, expectedArrLen, vs'] at *
         simp [hmrk_l, htmp_l])
  refine ⟨hcnt_lt, ?_⟩
  refine
    { pres := hcs.pres
      hd_mv := hcs.hd_mv
      bounds := hcs.bounds
      lens := hlen'
      hcv0 := hcs.hcv0
      hcv := hcs.hcv
      hcl0 := hcs.hcl0
      htm0 := hcs.htm0
      htm := hcs.htm
      hcov := hcs.hcov
      hw := coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := vs')
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hcs.hw
      hlit_mrk0 := hcs.hlit_mrk0
      han := hcs.han
      hll := hcs.hll
      hext_le := hcs.hext_le
      hdm0 := hcs.hdm0
      hrel_eq := hcs.hrel_eq
      hacc_pos := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hl_lt
        · exact hcs.hacc_pos u hu'
      hacc_map := fun ht u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hl_map ht
        · exact hcs.hacc_map ht u hu'
      hcnt_le_acc := by rw [hcnt1, List.length_cons]; exact Nat.succ_le_succ hcs.hcnt_le_acc
      hcnt_le := by rw [hcnt1]; omega
      htmp_wf := fun k hk => by
        rw [hcnt1] at hk
        by_cases hkc : k = cnt.toNat
        · subst hkc; rw [htmp_self]
          exact ⟨hilit_lt, List.mem_map.mpr ⟨l, List.mem_cons_self, hilit.symm⟩⟩
        · have hk' : k < cnt.toNat := by omega
          rw [htmp_k k hk']
          obtain ⟨h1, h2⟩ := hcs.htmp_wf k hk'
          exact ⟨h1, by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h2⟩
      htmp_cov := fun ht u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨cnt.toNat, by rw [hcnt1]; omega, by rw [htmp_self, hilit]⟩
        · obtain ⟨k, hk, heq⟩ := hcs.htmp_cov ht u hu'
          exact ⟨k, by rw [hcnt1]; omega, by rw [htmp_k k hk, heq]⟩
      htmp_nd := by
        rw [hcnt1]
        change (((vs.tmp_lits.set cnt.toNat ilit).take (cnt.toNat + 1)).map
          fun x => x.toNat / 2).Nodup
        rw [list_take_succ_set_eq (by omega), List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨hcs.htmp_nd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb; subst hb
        rw [List.mem_map] at ha
        obtain ⟨x, hx, hxd⟩ := ha
        rw [List.mem_iff_getElem] at hx
        obtain ⟨k, hk, hget⟩ := hx
        have hk_cnt : k < cnt.toNat := by simp [List.length_take] at hk; omega
        have hget' : vs.tmp_lits[k]?.getD 0#32 = x := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          simpa [List.getElem_take] using hget
        exact hnotin k hk_cnt (by rw [hget', hxd, heq, ← hivar])
      htmp_mrk_ne0 := fun k hk => by
        rw [hcnt1] at hk
        by_cases hkc : k = cnt.toNat
        · subst hkc; rw [htmp_self]
          have hdiv : ilit.toNat / 2 = ivar.toNat := hivar.symm
          rw [hdiv]; dsimp only [vs']
          rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hsm_ne0
        · have hk' : k < cnt.toNat := by omega
          rw [htmp_k k hk']
          have hne : ivar.toNat ≠ (vs.tmp_lits[k]?.getD 0#32).toNat / 2 :=
            Ne.symm (hnotin k hk')
          dsimp only [vs']; rw [List.getElem?_set_ne hne]; exact hcs.htmp_mrk_ne0 k hk'
      hmrk_only := fun v hv hne => by
        by_cases hvi : v = ivar.toNat
        · subst hvi; exact ⟨cnt.toNat, by rw [hcnt1]; omega, by rw [htmp_self, hivar]⟩
        · dsimp only [vs'] at hne; rw [List.getElem?_set_ne (Ne.symm hvi)] at hne
          obtain ⟨k, hk, hdiv⟩ := hcs.hmrk_only v hv hne
          exact ⟨k, by rw [hcnt1]; omega, by rw [htmp_k k hk, hdiv]⟩
      htaut_f := fun htf k hk => by
        rw [hcnt1] at hk
        by_cases hkc : k = cnt.toNat
        · subst hkc; rw [htmp_self]
          have hdiv : ilit.toNat / 2 = ivar.toNat := hivar.symm
          rw [hdiv]; dsimp only [vs']
          rw [List.getElem?_set_self (by omega)]; rfl
        · have hk' : k < cnt.toNat := by omega
          rw [htmp_k k hk']
          have hne : ivar.toNat ≠ (vs.tmp_lits[k]?.getD 0#32).toNat / 2 :=
            Ne.symm (hnotin k hk')
          dsimp only [vs']; rw [List.getElem?_set_ne hne]; exact hcs.htaut_f htf k hk'
      htaut_t := fun ht => fun α => by
        obtain ⟨lit, hmem, heq⟩ := (CNF.Clause.sat_iff_exists_mem_eq).mp (hcs.htaut_t ht α)
        rw [CNF.Clause.sat_iff_exists_mem_eq]
        refine ⟨lit, ?_, heq⟩
        rw [← CNF.Clause.mem_literals_iff] at hmem ⊢
        unfold shiftDownClause at hmem ⊢
        simp only [CNF.Clause.literals_ofLiterals, List.mem_map, List.mem_reverse,
          List.mem_cons] at hmem ⊢
        obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hmem
        exact ⟨kissatLitToDimacsLiteral u, ⟨u, Or.inr hu, rfl⟩, hx⟩
      htaut_len := fun ht => by have := hcs.htaut_len ht; simp only [List.length_cons]; omega
      hvals_pres := hcs.hvals_pres
      hfd_mono := hcs.hfd_mono
      hval_rel := hcs.hval_rel
      hext_mono := hcs.hext_mono
      hte := hcs.hte }

public theorem ingest_cs_mark_dup {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {acc : List Nat} {cnt : BitVec 32} {taut taut' : Bool}
    {l : Nat} {ilit ivar : BitVec 32}
    (hcs : IngestClauseState accCnf F_cur h0 vs0 acc cnt taut h vs)
    (hl_lt : l < 2 * h0.d.mv.toNat)
    (hl_map : decide (h0.d.mv.toNat < h0.extend_cap.toNat) = true →
      vs.frame_dec[l / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (hilit : ilit.toNat =
      tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l)
    (hivar : ivar.toNat = ilit.toNat / 2)
    (hmrk_ne : vs.mark[ivar.toNat]?.getD 0#8 ≠ 0#8)
    (ht' : taut' = if vs.mark[ivar.toNat]?.getD 0#8 ≠
        BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32) then true else taut) :
    IngestClauseState accCnf F_cur h0 vs0 (l :: acc) cnt taut' h vs := by
  have hmv_eq : h.d.mv = h0.d.mv := hcs.hd_mv
  have hmx_eq : h.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hcs.pres.cfg
  have hmv_lt : h0.d.mv.toNat < 2 ^ 28 := hmv_eq ▸ hcs.bounds.mv_lt
  have hmx_lt : h0.max_vars.toNat < 2 * 2 ^ 28 := hmx_eq ▸ hcs.bounds.dense.max_vars_lt
  have hmv_le_mx : h0.d.mv.toNat ≤ h0.max_vars.toNat := hmv_eq ▸ hmx_eq ▸ hcs.bounds.mv_le_max
  have hcv_le_mv := ingest_cs_cur_vars_le_mv hcs
  have hilit_lt : ilit.toNat < 2 * h.cur_vars.toNat := by
    rw [hilit, hcs.hcv]; simpa using tumbleLit_lt_cv hcs.htm hl_lt hl_map
  have hivar_lt_mx : ivar.toNat < h0.max_vars.toNat := by omega
  obtain ⟨k0, hk0, hdiv0⟩ := hcs.hmrk_only ivar.toNat hivar_lt_mx hmrk_ne
  refine
    { pres := hcs.pres
      hd_mv := hcs.hd_mv
      bounds := hcs.bounds
      lens := hcs.lens
      hcv0 := hcs.hcv0
      hcv := hcs.hcv
      hcl0 := hcs.hcl0
      htm0 := hcs.htm0
      htm := hcs.htm
      hcov := hcs.hcov
      hw := hcs.hw
      hlit_mrk0 := hcs.hlit_mrk0
      han := hcs.han
      hll := hcs.hll
      hext_le := hcs.hext_le
      hdm0 := hcs.hdm0
      hrel_eq := hcs.hrel_eq
      hacc_pos := fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ hl_lt) (hcs.hacc_pos u)
      hacc_map := fun ht u hu =>
        (List.mem_cons.mp hu).elim (fun e => e ▸ hl_map ht) (hcs.hacc_map ht u)
      hcnt_le_acc := Nat.le_trans hcs.hcnt_le_acc (Nat.le_succ _)
      hcnt_le := hcs.hcnt_le
      htmp_wf := fun k hk =>
        let ⟨h1, h2⟩ := hcs.htmp_wf k hk
        ⟨h1, by simp only [List.map_cons]; exact List.mem_cons_of_mem _ h2⟩
      htmp_cov := fun ht'f u hu => by
        have hmk_eq : vs.mark[ivar.toNat]?.getD 0#8 =
            BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32) := by
          split at ht' <;> simp_all
        have htf : taut = false := by
          simp only [hmk_eq, ne_eq, not_true_eq_false, ↓reduceIte] at ht'
          exact ht' ▸ ht'f
        rcases List.mem_cons.mp hu with rfl | hu'
        · refine ⟨k0, hk0, ?_⟩
          have hfk0 := hcs.htaut_f htf k0 hk0
          rw [hdiv0, hmk_eq] at hfk0
          have hbit : (((vs.tmp_lits[k0]?.getD 0#32) &&& 1#32) + 1#32).toNat % 2 ^ 8 =
              ((ilit &&& 1#32) + 1#32).toNat % 2 ^ 8 := by
            simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hfk0.symm
          have ha1 : ((vs.tmp_lits[k0]?.getD 0#32) &&& 1#32).toNat ≤ 1 := by
            rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
            omega
          have ha2 : (ilit &&& 1#32).toNat ≤ 1 := by
            rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.and_one_is_mod]
            omega
          rw [BitVec.toNat_add, BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbit
          rw [BitVec.toNat_and, BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.and_one_is_mod, Nat.and_one_is_mod] at hbit
          have hk0_eq : (vs.tmp_lits[k0]?.getD 0#32).toNat = ilit.toNat := by omega
          exact hk0_eq.trans hilit
        · exact hcs.htmp_cov htf u hu'
      htmp_nd := hcs.htmp_nd
      htmp_mrk_ne0 := hcs.htmp_mrk_ne0
      hmrk_only := hcs.hmrk_only
      htaut_f := fun ht'f k hk => by
        have hmk_eq : vs.mark[ivar.toNat]?.getD 0#8 =
            BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32) := by
          split at ht' <;> simp_all
        have htf : taut = false := by
          simp only [hmk_eq, ne_eq, not_true_eq_false, ↓reduceIte] at ht'
          exact ht' ▸ ht'f
        exact hcs.htaut_f htf k hk
      htaut_t := fun ht't => by
        by_cases ht_prev : taut = true
        · intro α
          obtain ⟨lit, hmem, heq⟩ := (CNF.Clause.sat_iff_exists_mem_eq).mp (hcs.htaut_t ht_prev α)
          rw [CNF.Clause.sat_iff_exists_mem_eq]
          refine ⟨lit, ?_, heq⟩
          rw [← CNF.Clause.mem_literals_iff] at hmem ⊢
          unfold shiftDownClause at hmem ⊢
          simp only [CNF.Clause.literals_ofLiterals, List.mem_map, List.mem_reverse,
            List.mem_cons] at hmem ⊢
          obtain ⟨x, ⟨u, hu, rfl⟩, hx⟩ := hmem
          exact ⟨kissatLitToDimacsLiteral u, ⟨u, Or.inr hu, rfl⟩, hx⟩
        · have htf : taut = false := Bool.eq_false_iff.mpr ht_prev
          have hmk_ne : vs.mark[ivar.toNat]?.getD 0#8 ≠
              BitVec.setWidth 8 ((ilit &&& 1#32) + 1#32) := by
            intro h
            simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, htf] at ht'
            rw [ht'] at ht't; cases ht't
          obtain ⟨_, hmem⟩ := hcs.htmp_wf k0 hk0
          rw [List.mem_map] at hmem
          obtain ⟨l0, hl0, heq0⟩ := hmem
          have hl0_lt : l0 < 2 * h0.d.mv.toNat := hcs.hacc_pos l0 hl0
          have hdiv_t :
              tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l0 / 2 =
              tumbleLit (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l / 2 := by
            rw [heq0, hdiv0, hivar, hilit]
          rw [tumbleLit_div2, tumbleLit_div2] at hdiv_t
          have hv_eq : l0 / 2 = l / 2 := by
            cases htum : decide (h0.d.mv.toNat < h0.extend_cap.toNat) with
            | false => simpa [tumblePi, htum] using hdiv_t
            | true =>
              have htm' := hcs.htm htum
              unfold tumblePi at hdiv_t; simp only [htum, ↓reduceIte] at hdiv_t
              exact (htm'.2.2.2 (l / 2) (by omega) (l0 / 2) (by omega)
                (BitVec.eq_of_toNat_eq hdiv_t.symm) (hl_map htum)).symm
          have hfk0 := hcs.htaut_f htf k0 hk0
          rw [hdiv0] at hfk0
          have hmod_ne : (vs.tmp_lits[k0]?.getD 0#32).toNat % 2 ≠ ilit.toNat % 2 := by
            intro hmeq
            apply hmk_ne
            rw [hfk0]
            congr 1
            have ha : ((vs.tmp_lits[k0]?.getD 0#32) &&& 1#32) = (ilit &&& 1#32) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.and_one_is_mod, Nat.and_one_is_mod, hmeq]
            rw [ha]
          have hl_mod_ne : l0 % 2 ≠ l % 2 := by
            rw [← tumbleLit_mod2 (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l0,
              ← tumbleLit_mod2 (decide (h0.d.mv.toNat < h0.extend_cap.toNat)) vs.frame_dec l,
              heq0, ← hilit]
            exact hmod_ne
          have hl0_eq : l0 = l ^^^ 1 := by
            have h2 := litNeg_eq l
            unfold litNeg at h2
            rw [h2]; by_cases hm : l % 2 = 0 <;> simp_all <;> omega
          exact ingest_taut_reverse (ingest_taut_of_pair (List.mem_cons_self)
            (List.mem_cons_of_mem _ (hl0_eq ▸ hl0)))
      htaut_len := fun _ => by
        have hk0_1 : 1 ≤ cnt.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hk0
        have hcnt_a := hcs.hcnt_le_acc
        simp only [List.length_cons]; omega
      hvals_pres := hcs.hvals_pres
      hfd_mono := hcs.hfd_mono
      hval_rel := hcs.hval_rel
      hext_mono := hcs.hext_mono
      hte := hcs.hte }

end LeanQbe.T.Examples.Kissat.Proofs.Parse
