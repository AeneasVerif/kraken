module

public import KrakenASL.Proofs.Eval
public import KrakenASL.Proofs.Regs

/-! # ADD (immediate): the spec's step in closed form, and Kraken's agreement with it -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.AddImm

open KrakenASL KrakenASL.Spec KrakenASL.Asl

open KrakenASL.Proofs

theorem fld (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 30).setWidth 1 = 0 ∧
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 29).setWidth 1 = 0 ∧
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 22).setWidth 1 = sh ∧
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 10).setWidth 12 = imm12 ∧
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((addImmWord sf sh imm12 rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [addImmWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem matches_add (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5) :
    (Cls.encodings .instr_add_addsub_imm).any (·.matches (addImmWord sf sh imm12 rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true, beq_iff_eq]
  rcases hsf with rfl | rfl
  · left; ext i hi
    simp only [addImmWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · right; ext i hi
    simp only [addImmWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The spec's ADD (immediate) result, zero-extended to 64 bits. -/
def addRes (σ : St) (sf sh : BitVec 1) (imm12 : BitVec 12) (rn : BitVec 5) : BitVec 64 :=
  let op1 : BitVec 64 := if rn.toNat = 31 then σ.«_SP_EL0».v.setWidth 64 else (σ.«_R» rn.toNat).v.setWidth 64
  let imm : BitVec 64 := if sh = 0 then imm12.setWidth 64 else imm12.setWidth 64 <<< 12
  if sf = 1 then op1 + imm else ((op1 + imm).setWidth 32).setWidth 64

/-- The state after writing `v` to general-purpose register `n`. -/
def St.setX' (σ : St) (n : Nat) (v : BitVec 64) : St :=
  { σ with «_R» := fun j => if j = n then ⟨64, v⟩ else σ.«_R» j }

/-- The state after ADD (immediate) writes `v` to register `rd` (SP when 31) and the PC advances. -/
def addPost (σ : St) (rd : Nat) (v : BitVec 64) : St :=
  let σ' := if rd = 31 then { σ with «_SP_EL0» := ⟨64, v⟩ } else St.setX' σ rd v
  { σ' with «_PC» := σ.«_PC».add (Bits.lit 64 4), krakenBranched := false }

theorem add_imm_run (σ : St) (sf sh : BitVec 1) (imm12 : BitVec 12) (rn rd : BitVec 5)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hR : rn.toNat < 31 → (σ.«_R» rn.toNat).w = 64) (hsp : σ.«_SP_EL0».w = 64) :
    Arm.run ⟨.instr_add_addsub_imm, addImmWord sf sh imm12 rn rd⟩ σ =
      .ok ((), addPost σ rd.toNat (addRes σ sf sh imm12 rn)) := by
  refine arm_run_of_noEoi _ σ _ ?_
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld sf sh imm12 rn rd
  simp only [stepNoEoi, matches_add, Cls.run, instr_add_addsub_imm, bind_run, pure_run, Outcome.ok_bind', ite_run,
    modifyThe_run, getThe_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceSub, Int.reduceAdd, Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7,
    pure_run, Outcome.ok_bind', if_true]
  have hrn : ({ w := 5, v := rn } : Bits).UInt = (rn.toNat : Int) := rfl
  have hrd : ({ w := 5, v := rd } : Bits).UInt = (rd.toNat : Int) := rfl
  have hz : ((«Zeros-1» 12 : M Bits)) = pure ⟨12, 0⟩ := rfl
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  have hsh : sh = 0 ∨ sh = 1 := by rcases sh with ⟨_|_|_⟩ <;> simp_all <;> omega
  have hn := rn.isLt
  have hd := rd.isLt
  rcases hsf with rfl | rfl <;> rcases hsh with rfl | rfl <;>
  · simp only [hrn, hrd, hz, beq_iff_eq, show ({ w := 1, v := 1 } : Bits).UInt = 1 from rfl,
      show ({ w := 1, v := 0 } : Bits).UInt = 0 from rfl,
      show ({ w := 1, v := 0 } : Bits).eq (Bits.lit 1 0) = true from rfl,
      show ({ w := 1, v := 1 } : Bits).eq (Bits.lit 1 0) = false from rfl,
      show (shl 32 1 : M Int) = pure 64 by rfl, show (shl 32 0 : M Int) = pure 32 by rfl,
      pure_run, Outcome.ok_bind', if_true, if_false, Bool.false_eq_true]
    simp only [show ((rn.toNat : Int) = 31) = (rn.toNat = 31) by simp; omega,
      show ((rd.toNat : Int) = 31) = (rd.toNat = 31) by simp; omega]
    by_cases hn31 : rn.toNat = 31 <;> by_cases hd31 : rd.toNat = 31 <;>
    · have hrw : ¬rn.toNat = 31 → (σ.«_R» rn.toNat).w = 64 := fun h => hR (by omega)
      simp only [hn31, hd31, if_true, if_false]
      simp (disch := first | rfl | decide | omega | simp [hrw, hn31, hsp, hel]) only [Outcome.ok_bind', X_run, SP_run, ZE_imm, ZE_64,
        AWC_run', Xw_run, SPw_run, pure_run, show (Asl.Int.slice 0 0 32 : M Bits) = pure ⟨32, 0⟩ from rfl, show (Asl.Int.slice 0 0 64 : M Bits) = pure ⟨64, 0⟩ from rfl]
      simp only [Bool.false_eq_true, if_false, addPost, addRes, St.setX', hn31, hd31, if_true,
        Outcome.ok.injEq, Prod.mk.injEq, true_and, KrakenASL.Spec.St.mk.injEq, Bits.mk.injEq, heq_eq_eq, and_true,
        show ((0 : BitVec 1) = 1) = False by decide, show ((1 : BitVec 1) = 0) = False by decide,
        show ((0 : BitVec 1) = 0) = True by decide, show ((1 : BitVec 1) = 1) = True by decide]
      all_goals first
        | (funext j; split <;> (try rfl); simp only [Bits.mk.injEq, heq_eq_eq, true_and])
        | skip
      all_goals (apply BitVec.eq_of_toNat_eq
                 simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_shiftLeft,
                   Nat.shiftLeft_eq, hrw, hn31, hsp, Nat.mod_mod_of_dvd])

/-! ## Kraken's side -/

theorem kraken_add_run [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrSp dst (s.regs.getRegOrSp src1 +
        ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p) }, p.upper⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrSp, Kraken.Effects.All]

/-- Kraken's ADD result equals the spec's, when the states are related. -/
theorem add_value [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift)
    (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (p : Std.Rco Int64)
    (hv : 0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) :
    ((s.regs.getRegOrSp src1 + ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p).setWidth 64) =
      addRes σ (sfBit w) (ImmShift.bit sh) (BitVec.ofInt 12 (c.interp! p).toInt) (regField src1) := by
  obtain ⟨r, _⟩ := src1
  have hR : ∀ x : XReg, (σ.«_R» (regField (RegOrSp.low (.reg x) w)).toNat).v.toNat = (s.regs.getXReg x).toNat := by
    intro x
    have : (regField (RegOrSp.low (.reg x) w)).toNat = x.num := by
      have := regField_toNat (RegOrSp.low (.reg x) w); simpa [RegOrSp.base] using this
    rw [this, hrel.gpr x]; rfl
  have hS : σ.«_SP_EL0».v.toNat = s.regs.SP.toNat := by rw [hrel.sp]; rfl
  have hx : ∀ x : XReg, (regField (RegOrSp.low (.reg x) w)).toNat = x.num := fun x => by
    have := regField_toNat (RegOrSp.low (.reg x) w); simpa [RegOrSp.base] using this
  have hsp : (regField (RegOrSp.low .SP w)).toNat = 31 := rfl
  obtain ⟨hv0, hv1⟩ := hv
  obtain ⟨k, hk⟩ : ∃ k : Nat, (c.interp! p).toInt = k ∧ k < 4096 := ⟨(c.interp! p).toInt.toNat, by omega, by omega⟩
  obtain ⟨hk, hk4⟩ := hk
  cases w <;> cases sh <;> cases r with
  | reg x =>
    have := XReg.num_lt x
    have hx' := hx x
    try simp only [RegOrSp.low] at hx'
    simp [addRes, hx', show x.num ≠ 31 by omega, hR, sfBit, ImmShift.bit, ExtOrImmReg.interp,
      Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, hk, BitVec.take]
    all_goals apply BitVec.eq_of_toNat_eq
    all_goals simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, hR,
      Nat.shiftLeft_eq]
    all_goals (rw [Nat.mod_eq_of_lt hk4] <;> try (simp only [Int.shiftLeft_eq', Int.shiftLeft_eq]))
    all_goals (try (rw [show ((k : Int) * ((2 ^ 12 : Nat) : Int) % (4294967296 : Int)).toNat = k * 4096 by
      simp only [Nat.reducePow]; omega]))
    all_goals (try (rw [show ((k : Int) * ((2 ^ 12 : Nat) : Int) % (18446744073709551616 : Int)).toNat = k * 4096 by
      simp only [Nat.reducePow]; omega]))
  | SP =>
    simp [addRes, hsp, sfBit, ImmShift.bit, ExtOrImmReg.interp,
      Reg64s.getRegOrSp, Reg64s.getRegOrSp64, RegOrSp.base, hk, BitVec.take]
    all_goals apply BitVec.eq_of_toNat_eq
    all_goals simp [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, hS,
      Nat.shiftLeft_eq]
    all_goals (rw [Nat.mod_eq_of_lt hk4] <;> try (simp only [Int.shiftLeft_eq', Int.shiftLeft_eq]))
    all_goals (try (rw [show ((k : Int) * ((2 ^ 12 : Nat) : Int) % (4294967296 : Int)).toNat = k * 4096 by
      simp only [Nat.reducePow]; omega]))
    all_goals (try (rw [show ((k : Int) * ((2 ^ 12 : Nat) : Int) % (18446744073709551616 : Int)).toNat = k * 4096 by
      simp only [Nat.reducePow]; omega]))

/-- The post-states are related: Kraken writes `v` (at width `w`) to `dst` and moves to `pc'`; the spec writes the
zero-extension of `v` to the same register and advances the PC by 4. -/
theorem rel_post {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (dst : RegOrSp w)
    (v : BitVec w.bits) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with regs := s.regs.setRegOrSp dst v }, pc'⟩ (addPost σ (regField dst).toNat (v.setWidth 64)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.memLow⟩
  · intro r
    simp only [addPost, setRegOrSp_getXReg]
    by_cases h31 : (regField dst).toNat = 31
    · have hb := (regField_eq_31_iff dst).mp h31
      simp only [h31, if_true, hb, reduceCtorEq, if_false]
      exact hrel.gpr r
    · simp only [h31, if_false, St.setX']
      by_cases hd : dst.base = .reg r
      · simp [hd, regField_eq_num dst r hd, bits64]
      · have : ((r.num : Nat) : Int) ≠ ((regField dst).toNat : Int) := by
          intro h
          obtain ⟨d, w⟩ := dst
          cases d with
          | reg y =>
            have := regField_eq_num (RegOrSp.low (.reg y) w) y rfl
            apply hd; simp only [RegOrSp.base]; congr; exact XReg.num_inj.mp (by omega)
          | SP => exact h31 ((regField_eq_31_iff _).mpr rfl)
        simp [hd, this, hrel.gpr r]
  · simp only [addPost, setRegOrSp_SP]
    by_cases h31 : (regField dst).toNat = 31
    · have hb := (regField_eq_31_iff dst).mp h31
      simp [h31, hb, bits64]
    · have hb : dst.base ≠ .SP := fun h => h31 ((regField_eq_31_iff dst).mpr h)
      simp [h31, hb, St.setX', hrel.sp]
  · simp only [addPost]; split <;> exact hrel.n
  · simp only [addPost]; split <;> exact hrel.z
  · simp only [addPost]; split <;> exact hrel.c
  · simp only [addPost]; split <;> exact hrel.v
  · simp only [addPost, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  · simp only [addPost]; split <;> exact hrel.mem

theorem inv_post (σ : St) (rd : Nat) (v : BitVec 64) (h : Inv σ) : Inv (addPost σ rd v) ∧ (addPost σ rd v).fixed = σ.fixed := by
  unfold addPost
  split <;> exact ⟨h.of_fixed rfl, rfl⟩

theorem encode_add [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    (0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) ∧
    e = ⟨.instr_add_addsub_imm, addImmWord (sfBit w) (ImmShift.bit sh) (BitVec.ofInt 12 (c.interp! p).toInt)
      (regField src1) (regField dst)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

/-- The spec's outcome for an encoding of Kraken's `ADD_e … (.imm …)`, from a related state. -/
theorem arm_add [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift)
    (s : MachineData) (p : Std.Rco Int64) (σ : St) (hs : Setting s p σ)
    (hv : 0 ≤ (c.interp! p).toInt ∧ (c.interp! p).toInt < 4096) :
    Arm.run ⟨.instr_add_addsub_imm, addImmWord (sfBit w) (ImmShift.bit sh) (BitVec.ofInt 12 (c.interp! p).toInt)
      (regField src1) (regField dst)⟩ σ =
    .ok ((), addPost σ (regField dst).toNat
      ((s.regs.getRegOrSp src1 + ExtOrImmReg.interp (w := w) (.imm ⟨c, sh⟩) s.regs p).setWidth 64)) := by
  rw [add_imm_run _ _ _ _ _ _ hs.inv.el0 ?_ (by rw [hs.rel.sp]; rfl), add_value w dst src1 c sh s _ σ hs.rel p hv]
  intro h
  obtain ⟨r, _⟩ := src1
  cases r with
  | reg x => rw [regField_eq_num _ x rfl, hs.rel.gpr x]; rfl
  | SP => exact absurd ((regField_eq_31_iff (RegOrSp.low .SP w)).mpr rfl) (by omega)

theorem add_sound [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ e p := by
  obtain ⟨hv, rfl⟩ := encode_add w dst src1 c sh p e he
  intro s σ post hs hk
  rw [kraken_add_run] at hk
  rw [arm_add w dst src1 c sh s p σ hs hv]
  obtain ⟨hi, hf⟩ := inv_post σ _ _ hs.inv
  refine ⟨hi, hf, _, rel_post s p.lower p.upper σ hs.rel dst _ ?_, hk⟩
  rw [hs.len]; simp

theorem add_complete [Kraken.Labels] (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ (·.interp! p)) :
    CompleteForAnyPC ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ e p := by
  obtain ⟨hv, rfl⟩ := encode_add w dst src1 c sh p e he
  intro s σ post hs harm
  rw [arm_add w dst src1 c sh s p σ hs.toSetting hv] at harm
  rw [kraken_add_run]
  exact harm _ (rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem add_imm_matches (w : RegWidth) (dst src1 : RegOrSp w) (c : ConstExpr) (sh : ImmShift) :
    MatchesASLAnyPC ⟨w, .ADD_e dst src1 (.imm ⟨c, sh⟩)⟩ :=
  ⟨fun _ p e he => add_sound w dst src1 c sh p e he, fun _ _ p e he => add_complete w dst src1 c sh p e he⟩

end KrakenASL.Proofs.AddImm
