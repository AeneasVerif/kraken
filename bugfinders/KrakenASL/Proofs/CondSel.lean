module

public import KrakenASL.Proofs.Branch

/-! # Conditional select: the spec's step in closed form, and Kraken's agreement with it

`CSEL`, `CSINC`, `CSINV`, `CSNEG` (and so their aliases `CSET`, `CSETM`, `CINC`, `CINV`, `CNEG`,
which are these with particular operands). The four classes differ only in what they do to the
second operand when the condition fails (`f` below: nothing, add one, invert, negate), so they share
one closed form (`cs_cls`) and one agreement proof (`cs_matches_of`). The condition is decided by
`condHolds_run` (`Proofs/Branch.lean`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.CondSel

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch

theorem fld (sf op o2 : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5) :
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 30).setWidth 1 = op ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 29).setWidth 1 = 0 ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 12).setWidth 4 = cond ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 10).setWidth 1 = o2 ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((csWord sf op o2 rm cond rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [csWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- Which class is which: its `op` and `o2` bits, and what it does to the second operand when the
condition fails. -/
def IsCs {n : Nat} (cls : Cls) (op o2 : BitVec 1) (f : BitVec n → BitVec n) : Prop :=
  cls = .instr_csel ∧ op = 0 ∧ o2 = 0 ∧ f = (fun x => x) ∨
  cls = .instr_csinc ∧ op = 0 ∧ o2 = 1 ∧ f = (fun x => x + 1#n) ∨
  cls = .instr_csinv ∧ op = 1 ∧ o2 = 0 ∧ f = (fun x => ~~~x) ∨
  cls = .instr_csneg ∧ op = 1 ∧ o2 = 1 ∧ f = (fun x => -x)

theorem matches_cs {n : Nat} (sf op o2 : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn rd : BitVec 5)
    (cls : Cls) (f : BitVec n → BitVec n) (hc : IsCs cls op o2 f) :
    cls.encodings.any (·.matches (csWord sf op o2 rm cond rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl
  · rcases hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      left; ext i hi; simp only [csWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · rcases hc with ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      right; ext i hi; simp only [csWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The state after writing `v` to register field `rd`: a write to 31 (`XZR`) is dropped. -/
def wrPost (σ : St) (rd : Nat) (v : BitVec 64) : St :=
  if rd = 31 then σ else { σ with «_R» := fun j => if j = (rd : Int) then ⟨64, v⟩ else σ._R j }

theorem addInt_one {n : Nat} (x : BitVec n) : Bits.addInt ⟨n, x⟩ 1 = ⟨n, x + 1#n⟩ := by
  simp only [Bits.addInt, Bits.mk.injEq, heq_eq_eq, true_and]
  apply BitVec.eq_of_toNat_eq
  rw [show ((x.toNat : Int) + 1) = ((x.toNat + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]
  simp [BitVec.toNat_add]

theorem not_eq {n : Nat} (x : BitVec n) : Bits.not ⟨n, x⟩ = ⟨n, ~~~x⟩ := rfl

theorem slice0 (w : RegWidth) : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by
  cases w <;> rfl

theorem Xw_zr_run {w : RegWidth} (σ : St) (d : RegOrZr w) (v : BitVec w.bits) :
    («X-3» (w.bits : Int) ⟨w.bits, v⟩ ((zrField d).toNat : Int)).run σ =
      .ok ((), wrPost σ (zrField d).toNat (v.setWidth 64)) := by
  have hw : (w.bits : Int) = 32 ∨ (w.bits : Int) = 64 := by cases w <;> decide
  by_cases h : (zrField d).toNat = 31
  · have h1 : (((zrField d).toNat : Nat) : Int) = 31 := by omega
    rw [h1]
    simp only [wrPost, h, ite_true]
    rcases hw with hw | hw <;> simp [«X-3», hw, Asl.assert]
  · have := (zrField d).isLt
    rw [Xw_run σ (zrField d).toNat (by omega) _ hw ⟨w.bits, v⟩ rfl]
    simp only [wrPost, h, ite_false]

/-- The spec's conditional select, from a state related to Kraken's: the result is the first
operand when the condition holds, else `f` of the second, written to `Rd`. -/
theorem cs_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (cc : CondCode) (op o2 : BitVec 1) (cls : Cls) (f : BitVec w.bits → BitVec w.bits)
    (hc : IsCs cls op o2 f) :
    (cls.run ⟨32, csWord (sfBit w) op o2 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((if cc.interp s.status then s.regs.getRegOrZr n else f (s.regs.getRegOrZr m)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ :=
    fld (sfBit w) op o2 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_csel, instr_csinc, instr_csinv, instr_csneg, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
    rw [hud, hun, hum, hs]
    simp only [pure_run, Outcome.ok_bind', slice0]
    rw [condHolds_run σ s pc hrel cc]
    simp only [Outcome.ok_bind']
    cases cc.interp s.status
    · simp only [Bool.false_eq_true, ite_false, bind_run, X_w_run σ s pc hrel, Outcome.ok_bind', addInt_one,
        not_eq]
      first
        | exact Xw_zr_run σ d _
        | (rw [BitVec.neg_eq_not_add]; exact Xw_zr_run σ d _)
    · simp only [ite_true, bind_run, X_w_run σ s pc hrel, Outcome.ok_bind']
      exact Xw_zr_run σ d _

/-! ## The step, and the related post-state -/

/-- The state after the step: the register write, then the PC advances by 4 (`step`). -/
def csPost (σ : St) (rd : Nat) (v : BitVec 64) : St :=
  let σ1 := wrPost { σ with krakenBranched := false } rd v
  { σ1 with «_PC» := σ1._PC.add (Bits.lit 64 4) }

theorem wrPost_kb (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v).krakenBranched = σ.krakenBranched := by
  unfold wrPost; split <;> rfl

theorem wrPost_PC (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v)._PC = σ._PC := by
  unfold wrPost; split <;> rfl

theorem wrPost_SP (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v)._SP_EL0 = σ._SP_EL0 := by
  unfold wrPost; split <;> rfl

theorem wrPost_PSTATE (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v).PSTATE = σ.PSTATE := by
  unfold wrPost; split <;> rfl

theorem wrPost_mem (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v).mem = σ.mem := by
  unfold wrPost; split <;> rfl

theorem wrPost_fixed (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v).fixed = σ.fixed := by
  unfold wrPost; split <;> rfl

theorem wrPost_frame (σ : St) (rd : Nat) (v : BitVec 64) : (wrPost σ rd v).frame = σ.frame := by
  unfold wrPost; split <;> rfl

theorem csPost_fixed (σ : St) (rd : Nat) (v : BitVec 64) : (csPost σ rd v).fixed = σ.fixed :=
  wrPost_fixed _ rd v

theorem csPost_frame (σ : St) (rd : Nat) (v : BitVec 64) : (csPost σ rd v).frame = σ.frame :=
  wrPost_frame _ rd v

theorem cs_arm (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (cc : CondCode) (op o2 : BitVec 1) (cls : Cls) (f : BitVec w.bits → BitVec w.bits)
    (hc : IsCs cls op o2 f) :
    Arm.run ⟨cls, csWord (sfBit w) op o2 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩ σ =
      .ok ((), csPost σ (zrField d).toNat
        ((if cc.interp s.status then s.regs.getRegOrZr n else f (s.regs.getRegOrZr m)).setWidth 64)) := by
  rw [arm_run_of _ σ _ (matches_cs _ _ _ _ _ _ _ cls f hc)
    (cs_cls _ s pc (rel_kb s pc σ hrel) d n m cc op o2 cls f hc)]
  rw [ite_eq_right_of_eq_false _ _ (by rw [wrPost_kb]; exact eq_false Bool.false_ne_true)]
  rfl

theorem setRegOrZr_getXReg {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) (r : XReg) :
    (regs.setRegOrZr dst v).getXReg r =
      if dst.base = .reg r then UInt64.ofBitVec (v.setWidth 64) else regs.getXReg r := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegOrZr.base, getXReg_setXReg]
  all_goals first | (cases r <;> rfl) | (split <;> split <;> subst_vars <;> first | rfl | (exfalso; simp_all))

theorem setRegOrZr_SP {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) :
    (regs.setRegOrZr dst v).SP = regs.SP := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  all_goals rename_i x; cases x <;> rfl

/-- The post-states are related: Kraken writes `v` (at width `w`) to `dst` and moves to `pc'`; the
spec writes its zero-extension to the same register (nothing for `XZR`) and advances the PC by 4. -/
theorem rel_post {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (dst : RegOrZr w)
    (v : BitVec w.bits) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with regs := s.regs.setRegOrZr dst v }, pc'⟩ (csPost σ (zrField dst).toNat (v.setWidth 64)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.memLow⟩
  · intro r
    show (wrPost { σ with krakenBranched := false } (zrField dst).toNat (v.setWidth 64))._R r.num = _
    simp only [setRegOrZr_getXReg]
    obtain ⟨d, w⟩ := dst
    cases d with
    | XZR =>
      have h31 : (zrField (RegOrZr.low .XZR w)).toNat = 31 := rfl
      simp only [h31, wrPost, ite_true, RegOrZr.base, reduceCtorEq, ite_false]
      exact hrel.gpr r
    | reg x =>
      have hxl := XReg.num_lt x
      have hx : (zrField (RegOrZr.low (.reg x) w)).toNat = x.num := by simp [zrField]; omega
      simp only [hx, wrPost, show x.num ≠ 31 by omega, ite_false, RegOrZr.base, XRegOrXzr.reg.injEq]
      by_cases hxr : x = r
      · subst hxr; simp [bits64]
      · have : ((r.num : Nat) : Int) ≠ (x.num : Int) := fun h => hxr (XReg.num_inj.mp (by omega)).symm
        simp only [hxr, this, ite_false]
        exact hrel.gpr r
  · show (wrPost { σ with krakenBranched := false } _ _)._SP_EL0 = _
    rw [wrPost_SP, setRegOrZr_SP]; exact hrel.sp
  · show (wrPost { σ with krakenBranched := false } _ _).PSTATE.N = _
    rw [wrPost_PSTATE]; exact hrel.n
  · show (wrPost { σ with krakenBranched := false } _ _).PSTATE.Z = _
    rw [wrPost_PSTATE]; exact hrel.z
  · show (wrPost { σ with krakenBranched := false } _ _).PSTATE.C = _
    rw [wrPost_PSTATE]; exact hrel.c
  · show (wrPost { σ with krakenBranched := false } _ _).PSTATE.V = _
    rw [wrPost_PSTATE]; exact hrel.v
  · show (wrPost { σ with krakenBranched := false } _ _)._PC.add (Bits.lit 64 4) = _
    rw [wrPost_PC]
    show σ._PC.add (Bits.lit 64 4) = _
    rw [hrel.pc]
    simp only [Bits.add, Bits.lit, Bits.like, bits64, hpc]
    rfl
  · show (wrPost { σ with krakenBranched := false } _ _).mem = _
    rw [wrPost_mem]; exact hrel.mem

/-- Soundness and completeness of a conditional select, from Kraken's outcome: it writes the first
operand when the condition holds, else `f` of the second. -/
theorem cs_matches_of [Kraken.Labels] {w : RegWidth} (d n m : RegOrZr w) (cc : CondCode) (op o2 : BitVec 1)
    (cls : Cls) (f : BitVec w.bits → BitVec w.bits) (hc : IsCs cls op o2 f) (o : Operation w)
    (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := (s.regs.setRegOrZr d
        (if cc.interp s.status then s.regs.getRegOrZr n else f (s.regs.getRegOrZr m))) }, p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ ⟨cls, csWord (sfBit w) op o2 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩ p ∧
    CompleteForAnyPC ⟨w, o⟩ ⟨cls, csWord (sfBit w) op o2 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (zrField d)⟩ p := by
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [cs_arm s _ σ hs.rel d n m cc op o2 cls f hc]
    exact ⟨hs.inv.of_fixed (csPost_fixed ..), csPost_fixed .., csPost_frame .., _,
      rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [cs_arm s _ σ hs.rel d n m cc op o2 cls f hc] at ha
    rw [hk]
    exact ha _ (rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

theorem matches_of (i : Instr)
    (h : ∀ [Kraken.Labels] (p : Std.Rco Int64) e, e ∈ encode i (·.interp! p) → SoundForAnyPC i e p ∧ CompleteForAnyPC i e p) :
    MatchesASLAnyPC i :=
  ⟨fun _ p e he => (h p e he).1, fun _ _ p e he => (h p e he).2⟩

theorem csel_matches {w} (d n m : RegOrZr w) (cc : CondCode) : MatchesASLAnyPC ⟨w, .CSEL d n m cc⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact cs_matches_of d n m cc 0 0 .instr_csel (fun x => x) (.inl ⟨rfl, rfl, rfl, rfl⟩) _ p
      (fun _ _ => Iff.rfl)

theorem csinc_matches {w} (d n m : RegOrZr w) (cc : CondCode) : MatchesASLAnyPC ⟨w, .CSINC d n m cc⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact cs_matches_of d n m cc 0 1 .instr_csinc (fun x => x + 1#w.bits) (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩)) _ p
      (fun _ _ => Iff.rfl)

theorem csinv_matches {w} (d n m : RegOrZr w) (cc : CondCode) : MatchesASLAnyPC ⟨w, .CSINV d n m cc⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact cs_matches_of d n m cc 1 0 .instr_csinv (fun x => ~~~x) (.inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))) _ p
      (fun _ _ => Iff.rfl)

theorem csneg_matches {w} (d n m : RegOrZr w) (cc : CondCode) : MatchesASLAnyPC ⟨w, .CSNEG d n m cc⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact cs_matches_of d n m cc 1 1 .instr_csneg (fun x => -x) (.inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))) _ p
      (fun _ _ => Iff.rfl)

end KrakenASL.Proofs.CondSel
