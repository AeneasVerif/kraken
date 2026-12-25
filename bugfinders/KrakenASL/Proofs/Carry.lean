module

public import KrakenASL.Proofs.AddSubImm
public import KrakenASL.Proofs.CondSel

/-! # Add/subtract with carry: the spec's step in closed form, and Kraken's agreement with it

`ADC`, `ADCS`, `SBC`, `SBCS` (and so their aliases `NGC`, `NGCS`, which are `SBC`, `SBCS` with `XZR`
as the first operand). The spec's `AddWithCarry` with the carry flag as carry-in is put in closed form
in terms of Kraken's results and flags (`AWC_adc`, `AWC_sbc`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Carry

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch

theorem fld (sf op s : BitVec 1) (rm rn rd : BitVec 5) :
    ((carryWord sf op s rm rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((carryWord sf op s rm rn rd : BitVec 32) >>> 30).setWidth 1 = op ∧
    ((carryWord sf op s rm rn rd : BitVec 32) >>> 29).setWidth 1 = s ∧
    ((carryWord sf op s rm rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((carryWord sf op s rm rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((carryWord sf op s rm rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [carryWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- Kraken's flags after `ADCS` (`Operation.interp`). -/
def adcsFlags {n : Nat} (a b : BitVec n) (c : Bool) : StatusFlags :=
  StatusFlags.from_result (a + b + BitVec.ofNat n c.toNat) {
    c := (a + b + BitVec.ofNat n c.toNat).unsigned != a.unsigned + b.unsigned + (if c then 1 else 0)
    v := (a + b + BitVec.ofNat n c.toNat).signed != a.signed + b.signed + (if c then 1 else 0) }

/-- Kraken's flags after `SBCS` (`Operation.interp`). -/
def sbcsFlags {n : Nat} (a b : BitVec n) (c : Bool) : StatusFlags :=
  StatusFlags.from_result (a - b - BitVec.ofNat n (!c).toNat) {
    c := decide (a.unsigned ≥ b.unsigned + (if c then 0 else 1))
    v := (a - b - BitVec.ofNat n (!c).toNat).signed != a.signed - b.signed - (if c then 0 else 1) }

theorem ci_toNat (c : Bool) : (((if c = true then (1 : BitVec 1) else 0).toNat : Nat) : Int) = if c then 1 else 0 := by
  cases c <;> rfl

theorem bit_eq (c : Bool) : bit c = ⟨1, if c = true then (1 : BitVec 1) else 0⟩ := by
  cases c <;> rfl

theorem AWC_adc (σ : St) (n : Nat) (hn : 0 < n) (a b : BitVec n) (c : Bool) :
    (AddWithCarry n ⟨n, a⟩ ⟨n, b⟩ (bit c)).run σ =
      .ok ((⟨n, a + b + BitVec.ofNat n c.toNat⟩, AddSubImm.nzcv (adcsFlags a b c)), σ) := by
  have hr : BitVec.ofInt n ((a.toNat : Int) + b.toNat + ((if c = true then (1 : BitVec 1) else 0).toNat : Nat)) =
      a + b + BitVec.ofNat n c.toNat := by
    rw [show ((a.toNat : Int) + b.toNat + ((if c = true then (1 : BitVec 1) else 0).toNat : Nat)) =
      ((a.toNat + b.toNat + c.toNat : Nat) : Int) by cases c <;> simp <;> omega, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_mod]
  have := AddSubImm.AWC_gen σ n hn a b (if c = true then 1 else 0)
  rw [hr, ci_toNat] at this
  rw [bit_eq, this]
  rfl

theorem sbc_res {n : Nat} (a b : BitVec n) (c : Bool) :
    a + ~~~b + BitVec.ofNat n c.toNat = a - b - BitVec.ofNat n (!c).toNat := by
  cases c
  · rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true, BitVec.sub_eq_add_neg a b, BitVec.neg_eq_not_add,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
    exact BitVec.add_zero _
  · rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false, BitVec.add_assoc, ← BitVec.neg_eq_not_add,
      ← BitVec.sub_eq_add_neg]
    exact (BitVec.sub_zero _).symm

theorem mod_two (S N : Nat) (h : S < 2 * N) : S % N = if S < N then S else S - N := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem AWC_sbc (σ : St) (n : Nat) (hn : 0 < n) (a b : BitVec n) (c : Bool) :
    (AddWithCarry n ⟨n, a⟩ ⟨n, ~~~b⟩ (bit c)).run σ =
      .ok ((⟨n, a - b - BitVec.ofNat n (!c).toNat⟩, AddSubImm.nzcv (sbcsFlags a b c)), σ) := by
  have ha := a.isLt
  have hb := b.isLt
  have hnot : (~~~b).toNat = 2 ^ n - 1 - b.toNat := BitVec.toNat_not
  have hnoti : (~~~b).toInt = -b.toInt - 1 := AddSubImm.toInt_not' hn b
  have h1n : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  have hc1 : c.toNat < 2 ^ n := by cases c <;> simp <;> omega
  have hr : BitVec.ofInt n ((a.toNat : Int) + (~~~b).toNat + ((if c = true then (1 : BitVec 1) else 0).toNat : Nat)) =
      a + ~~~b + BitVec.ofNat n c.toNat := by
    rw [show ((a.toNat : Int) + (~~~b).toNat + ((if c = true then (1 : BitVec 1) else 0).toNat : Nat)) =
      ((a.toNat + (~~~b).toNat + c.toNat : Nat) : Int) by cases c <;> simp <;> omega, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_mod]
  have hrt : (a + ~~~b + BitVec.ofNat n c.toNat).toNat =
      if a.toNat + (2 ^ n - 1 - b.toNat) + c.toNat < 2 ^ n then a.toNat + (2 ^ n - 1 - b.toNat) + c.toNat
      else a.toNat + (2 ^ n - 1 - b.toNat) + c.toNat - 2 ^ n := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc1, Nat.mod_add_mod, hnot]
    exact mod_two _ _ (by cases c <;> simp <;> omega)
  have := AddSubImm.AWC_gen σ n hn a (~~~b) (if c = true then 1 else 0)
  rw [hr, ci_toNat] at this
  rw [bit_eq, this]
  unfold sbcsFlags
  rw [← sbc_res]
  generalize a + ~~~b + BitVec.ofNat n c.toNat = r at hrt ⊢
  simp only [StatusFlags.from_result, BitVec.unsigned, BitVec.signed]
  congr 3
  rw [hrt, hnot, hnoti]
  generalize 2 ^ n = N at *
  cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, ite_true, ite_false,
    Bool.false_eq_true]
  all_goals
    congr 1
    simp only [StatusFlags.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | trivial
    | rfl
    | (rw [Bool.eq_iff_iff]; split <;> simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] <;> omega)
    | (congr 1; omega)

/-! ## The spec's step in closed form -/

/-- Which non-flag-setting class is which: its `op` bit and the result Kraken computes from the two
operands and the carry flag. -/
def IsCarry {n : Nat} (cls : Cls) (op : BitVec 1) (r : BitVec n → BitVec n → Bool → BitVec n) : Prop :=
  cls = .instr_adc ∧ op = 0 ∧ r = (fun a b c => a + b + BitVec.ofNat n c.toNat) ∨
  cls = .instr_sbc ∧ op = 1 ∧ r = (fun a b c => a - b - BitVec.ofNat n (!c).toNat)

/-- Which flag-setting class is which: its `op` bit, the result and the flags. -/
def IsCarryS {n : Nat} (cls : Cls) (op : BitVec 1) (r : BitVec n → BitVec n → Bool → BitVec n)
    (fl : BitVec n → BitVec n → Bool → StatusFlags) : Prop :=
  cls = .instr_adcs ∧ op = 0 ∧ r = (fun a b c => a + b + BitVec.ofNat n c.toNat) ∧ fl = adcsFlags ∨
  cls = .instr_sbcs ∧ op = 1 ∧ r = (fun a b c => a - b - BitVec.ofNat n (!c).toNat) ∧ fl = sbcsFlags

theorem carry_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (op : BitVec 1) (cls : Cls) (r : BitVec w.bits → BitVec w.bits → Bool → BitVec w.bits)
    (hc : IsCarry cls op r) :
    (cls.run ⟨32, carryWord (sfBit w) op 0 (zrField m) (zrField n) (zrField d)⟩).run σ =
      .ok ((), CondSel.wrPost σ (zrField d).toNat
        ((r (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (sfBit w) op 0 (zrField m) (zrField n) (zrField d)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_adc, instr_sbc, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_run, Outcome.ok_bind']
    rw [hud, hun, hum, AddSubImm.shl_sf]
    simp only [pure_run, Outcome.ok_bind', X_w_run σ s pc hrel, CondSel.slice0, getThe_run, hrel.c,
      AddSubImm.not_mk]
    try simp only [AWC_sbc _ _ hpos, Outcome.ok_bind']
    try simp only [AWC_adc _ _ hpos, Outcome.ok_bind']
    exact CondSel.Xw_zr_run σ d _

theorem carrys_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (op : BitVec 1) (cls : Cls) (r : BitVec w.bits → BitVec w.bits → Bool → BitVec w.bits)
    (fl : BitVec w.bits → BitVec w.bits → Bool → StatusFlags) (hc : IsCarryS cls op r fl) :
    (cls.run ⟨32, carryWord (sfBit w) op 1 (zrField m) (zrField n) (zrField d)⟩).run σ =
      .ok ((), AddSubImm.flagsPost (AddSubImm.xzrPost σ (zrField d).toNat
        ((r (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c).setWidth 64))
        (fl (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (sfBit w) op 1 (zrField m) (zrField n) (zrField d)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  obtain ⟨s1, s2, s3, s4⟩ := AddSubImm.nzcv_slices (fl (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c)
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_adcs, instr_sbcs, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_run, Outcome.ok_bind']
    rw [hud, hun, hum, AddSubImm.shl_sf]
    simp only [pure_run, Outcome.ok_bind', X_w_run σ s pc hrel, CondSel.slice0, getThe_run, hrel.c,
      AddSubImm.not_mk]
    try simp only [AWC_sbc _ _ hpos, Outcome.ok_bind']
    try simp only [AWC_adc _ _ hpos, Outcome.ok_bind']
    simp only [AddSubImm.xzr_run, Outcome.ok_bind', s1, s2, s3, s4, pure_run, modifyThe_run]
    rfl

theorem matches_carry (sf op s : BitVec 1) (rm rn rd : BitVec 5) (cls : Cls)
    (hc : cls = .instr_adc ∧ op = 0 ∧ s = 0 ∨ cls = .instr_adcs ∧ op = 0 ∧ s = 1 ∨
      cls = .instr_sbc ∧ op = 1 ∧ s = 0 ∨ cls = .instr_sbcs ∧ op = 1 ∧ s = 1) :
    cls.encodings.any (·.matches (carryWord sf op s rm rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl <;>
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
  all_goals first
    | (left; ext i hi; simp only [carryWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp; done)
    | (right; ext i hi; simp only [carryWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp)

/-! ## Kraken's agreement -/

/-- `ADC`, `SBC`: soundness and completeness, from Kraken's outcome (it writes `r` of the operands and
the carry flag to `d`). -/
theorem carry_matches_of [Kraken.Labels] {w : RegWidth} (d n m : RegOrZr w) (op : BitVec 1) (cls : Cls)
    (r : BitVec w.bits → BitVec w.bits → Bool → BitVec w.bits) (hc : IsCarry cls op r) (o : Operation w)
    (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr d (r (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c) },
        p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ ⟨cls, carryWord (sfBit w) op 0 (zrField m) (zrField n) (zrField d)⟩ p ∧
    CompleteForAnyPC ⟨w, o⟩ ⟨cls, carryWord (sfBit w) op 0 (zrField m) (zrField n) (zrField d)⟩ p := by
  have hm : cls.encodings.any (·.matches (carryWord (sfBit w) op 0 (zrField m) (zrField n) (zrField d))) = true :=
    matches_carry _ _ _ _ _ _ cls (by
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
  have harm : ∀ s σ, Setting s p σ →
      Arm.run ⟨cls, carryWord (sfBit w) op 0 (zrField m) (zrField n) (zrField d)⟩ σ =
        .ok ((), CondSel.csPost σ (zrField d).toNat
          ((r (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c).setWidth 64)) := by
    intro s σ hs
    rw [arm_run_of _ σ _ hm (carry_cls _ s _ (rel_kb s _ σ hs.rel) d n m op cls r hc)]
    rw [ite_eq_right_of_eq_false _ _ (by rw [CondSel.wrPost_kb]; exact eq_false Bool.false_ne_true)]
    rfl
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (CondSel.csPost_fixed ..), CondSel.csPost_fixed ..,
      CondSel.csPost_frame .., _,
      CondSel.rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (CondSel.rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

/-- `ADCS`, `SBCS`: soundness and completeness, from Kraken's outcome (it writes `r` to `d` and sets
the flags to `fl`). -/
theorem carrys_matches_of [Kraken.Labels] {w : RegWidth} (d n m : RegOrZr w) (op : BitVec 1) (cls : Cls)
    (r : BitVec w.bits → BitVec w.bits → Bool → BitVec w.bits)
    (fl : BitVec w.bits → BitVec w.bits → Bool → StatusFlags) (hc : IsCarryS cls op r fl) (o : Operation w)
    (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with
        status := fl (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c
        regs := s.regs.setRegOrZr d (r (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c) }, p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ ⟨cls, carryWord (sfBit w) op 1 (zrField m) (zrField n) (zrField d)⟩ p ∧
    CompleteForAnyPC ⟨w, o⟩ ⟨cls, carryWord (sfBit w) op 1 (zrField m) (zrField n) (zrField d)⟩ p := by
  have hm : cls.encodings.any (·.matches (carryWord (sfBit w) op 1 (zrField m) (zrField n) (zrField d))) = true :=
    matches_carry _ _ _ _ _ _ cls (by
      rcases hc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
      · exact .inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
  have harm : ∀ s σ, Setting s p σ →
      Arm.run ⟨cls, carryWord (sfBit w) op 1 (zrField m) (zrField n) (zrField d)⟩ σ =
        .ok ((), AddSubImm.flagsFinal σ (zrField d).toNat
          ((r (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c).setWidth 64)
          (fl (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) s.status.c)) := fun s σ hs =>
    AddSubImm.arm_flags _ σ _ _ _ hm (carrys_cls _ s _ (rel_kb s _ σ hs.rel) d n m op cls r fl hc)
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (AddSubImm.flagsFinal_fixed ..), AddSubImm.flagsFinal_fixed ..,
      AddSubImm.flagsFinal_frame .., _,
      AddSubImm.rel_flags s p.lower p.upper σ hs.rel d _ _ (lr_eq p hs.len).symm, hkr⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (AddSubImm.rel_flags s p.lower p.upper σ hs.rel d _ _ (lr_eq p hs.len).symm)

/-! ## The theorems -/

theorem adc_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .ADC d n m⟩ :=
  CondSel.matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact carry_matches_of d n m 0 .instr_adc _ (.inl ⟨rfl, rfl, rfl⟩) _ p (fun _ _ => Iff.rfl)

theorem sbc_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .SBC d n m⟩ :=
  CondSel.matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact carry_matches_of d n m 1 .instr_sbc _ (.inr ⟨rfl, rfl, rfl⟩) _ p (fun _ _ => Iff.rfl)

theorem adcs_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .ADCS d n m⟩ :=
  CondSel.matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact carrys_matches_of d n m 0 .instr_adcs _ _ (.inl ⟨rfl, rfl, rfl, rfl⟩) _ p (fun _ _ => Iff.rfl)

theorem sbcs_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .SBCS d n m⟩ :=
  CondSel.matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact carrys_matches_of d n m 1 .instr_sbcs _ _ (.inr ⟨rfl, rfl, rfl, rfl⟩) _ p (fun _ _ => Iff.rfl)

end KrakenASL.Proofs.Carry
