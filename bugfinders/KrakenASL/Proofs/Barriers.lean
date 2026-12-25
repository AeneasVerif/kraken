module

public import KrakenASL.Proofs.Prfm

/-! # DMB, ISB and NOP: no-ops, for Kraken and for the spec

Kraken models the barriers as no-ops pending its memory model (Kraken issue #353): `DMB` orders a
thread's memory accesses as other observers see them, and `ISB` refetches the instructions that
follow it. The theorems are about one instruction run by a single agent: memory changes only
through the instruction being run (`GAPS.md`, GAP-14), and there is no instruction fetch (GAP-1).
So neither effect can be seen, and no-op is sound here.

The spec agrees. Its `DMB` decodes the accesses it orders from `CRm` and calls
`DataMemoryBarrier`, which does nothing (`dmb_all`). Its `ISB` calls
`InstructionSynchronizationBarrier`, which does nothing, then records a branch record if the
implementation chooses to (FEAT_BRBE); with branch records not enabled at EL0 (`Inv.noBrbe`) that
does nothing either (`isb_all`). So each instruction agrees with Kraken's from every related state
(`barrier_matches`).

`NOP`'s word is an instance of two classes, `NOP` and the generic hint `HINT` (`encodeBarrier`).
Both end by `ExecuteAsNOP`, an end of the instruction with reason `Retired`, before touching the
state (`nop_run`, `hint_nop_run`); `step` takes that as normal completion and advances the PC
(`bugfinders/KrakenASL/Step.lean`), so from every state the step falls through with nothing else changed
(`arm_nop`, `arm_hint_nop`). This is the one place a proof depends on that handler: without it
both would fault. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Barriers

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr

/-! ## The spec's side -/

theorem dmb_all (σ : St) (crm : BitVec 4) :
    ((Cls.run .instr_dmb ⟨32, barrierWord crm 0b101⟩).run σ).All (fun q => q.2 = σ)
      (fun _ => False) := by
  simp only [Cls.run]
  unfold instr_dmb
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [pure_bind, Bits.slice, DataMemoryBarrier, Int.reduceToNat]
  rw [ite_eq_left (by decide), pure_bind]
  generalize BitVec.setWidth 2 _ = x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by bv_omega
  rcases hx with rfl | rfl | rfl | rfl <;> simp [Bits.eq, Bits.lit]

theorem isb_all (σ : St) (h : Inv σ) :
    ((Cls.run .instr_isb ⟨32, barrierWord 0b1111 0b110⟩).run σ).All (fun q => q.2 = σ)
      (fun _ => False) := by
  simp only [Cls.run]
  unfold instr_isb
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [pure_bind, InstructionSynchronizationBarrier, IsFeatureImplemented, BRBEBranchOnISB,
    ImpDefBool, BRBEISB, PC64, bind_run, getThe_run, pure_run, Outcome.ok_bind']
  rcases Bool.eq_false_or_eq_true (σ.oracle_IsFeatureImplemented .FEAT_BRBE) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (σ.oracle_ImpDefBool "ISB generates Branch records") with hi | hi <;>
    simp only [hb, hi, ite_true, ite_false, Bool.false_eq_true, pure_run, brbeBranch_run σ h,
      Outcome.All, bind_run, getThe_run, Outcome.ok_bind', ite_run]

/-! ## Kraken's side -/

theorem kraken_dmb [Kraken.Labels] (op : BarrierOp) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .DMB op⟩ s p).All post ↔ post ⟨s, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  exact Iff.rfl

theorem kraken_isb [Kraken.Labels] (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .ISB⟩ s p).All post ↔ post ⟨s, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  exact Iff.rfl

/-! ## Agreement -/

/-- An instruction Kraken runs as a no-op agrees with a class whose every behaviour leaves the
state alone. -/
theorem noop_matches [Kraken.Labels] (i : Instr) (p : Std.Rco Int64) (e : Enc)
    (hkr : ∀ s (post : MachineState → Prop),
      (KrakenASL.Kraken.run i s p).All post ↔ post ⟨s, p.upper⟩)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (hcls : ∀ s σ, Inv σ → Rel ⟨s, p.lower⟩ σ →
      ((e.cls.run ⟨32, e.word⟩).run σ).All (fun q => q.2 = σ) (fun _ => False)) :
    SoundForAnyPC i e p ∧ CompleteForAnyPC i e p := by
  have hrun : ∀ s σ, Setting s p σ →
      (Arm.run e σ).All (fun q => q.2 = Branch.fallPost σ) (fun _ => False) :=
    fun s σ hs => arm_all e σ _ _ hm rfl rfl
      (hcls s _ (hs.inv.of_fixed rfl) (Branch.rel_kb s _ σ hs.rel))
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hkr] at hk
    obtain ⟨hi, hf, hfr, hr⟩ := Branch.fall_ok s p σ hs.inv hs.rel hs.len
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hrun s σ hs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    exact ⟨hi, hf, hfr, _, hr, hk⟩
  · rw [hkr]
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ hs.toSetting) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (Branch.fall_ok s p σ hs.inv hs.rel hs.len).2.2.2

theorem dmb_match (crm : BitVec 4) :
    (Cls.encodings .instr_dmb).any (·.matches (barrierWord crm 0b101)) = true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
  ext i hi
  simp only [barrierWord, BitVec.getElem_and, BitVec.getElem_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem isb_match : (Cls.encodings .instr_isb).any (·.matches (barrierWord 0b1111 0b110)) = true := by
  decide

theorem dmb_matches [Kraken.Labels] (op : BarrierOp) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .DMB op⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .DMB op⟩ e p ∧ CompleteForAnyPC ⟨.W64, .DMB op⟩ e p := by
  simp only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, List.mem_singleton] at he
  subst he
  exact noop_matches _ p _ (kraken_dmb op · p) (dmb_match _)
    (fun _ σ _ _ => dmb_all σ _)

theorem isb_matches [Kraken.Labels] (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .ISB⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .ISB⟩ e p ∧ CompleteForAnyPC ⟨.W64, .ISB⟩ e p := by
  simp only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, List.mem_singleton] at he
  subst he
  exact noop_matches _ p _ (kraken_isb · p) isb_match (fun _ σ h _ => isb_all σ h)

/-! ## NOP -/

/-- The end of an instruction with reason `Retired`. -/
def retired : Exn := .EndOfInstructionException ⟨.EndOfInstructionReason_Retired⟩

theorem nop_run (σ : St) : (Cls.run .instr_nop ⟨32, nopWord⟩).run σ = .exc (retired, σ) := by
  rfl

theorem hint_nop_run (σ : St) : (Cls.run .instr_hint ⟨32, nopWord⟩).run σ = .exc (retired, σ) := by
  rfl

/-- A class that ends the instruction with reason `Retired` from every state, before changing it,
makes the step fall through. -/
theorem arm_retired (e : Enc) (σ : St) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : ∀ σ', (e.cls.run ⟨32, e.word⟩).run σ' = .exc (retired, σ')) :
    Arm.run e σ = .ok ((), Branch.fallPost σ) := by
  simp only [Arm.run, step, hm, bind_run, ite_run, getThe_run, pure_run, Outcome.ok_bind',
    modifyThe_run, ite_true]
  show ((Asl.tryCatchExn _ completeRetired).run _).bind _ = _
  rw [tryCatchExn_run, h]
  rfl

theorem nop_match : (Cls.encodings .instr_nop).any (·.matches nopWord) = true := by decide

theorem hint_nop_match : (Cls.encodings .instr_hint).any (·.matches nopWord) = true := by decide

theorem arm_nop (σ : St) : Arm.run ⟨.instr_nop, nopWord⟩ σ = .ok ((), Branch.fallPost σ) :=
  arm_retired _ σ nop_match nop_run

theorem arm_hint_nop (σ : St) : Arm.run ⟨.instr_hint, nopWord⟩ σ = .ok ((), Branch.fallPost σ) :=
  arm_retired _ σ hint_nop_match hint_nop_run

theorem kraken_nop [Kraken.Labels] (w : RegWidth) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .NOP⟩ s p).All post ↔ post ⟨s, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  exact Iff.rfl

/-- An instruction Kraken runs as a no-op agrees with an encoding whose step falls through from
every state. -/
theorem fall_matches [Kraken.Labels] (i : Instr) (p : Std.Rco Int64) (e : Enc)
    (hkr : ∀ s (post : MachineState → Prop),
      (KrakenASL.Kraken.run i s p).All post ↔ post ⟨s, p.upper⟩)
    (harm : ∀ σ, Arm.run e σ = .ok ((), Branch.fallPost σ)) :
    SoundForAnyPC i e p ∧ CompleteForAnyPC i e p := by
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [hkr] at hk
    obtain ⟨hi, hf, hfr, hr⟩ := Branch.fall_ok s p σ hs.inv hs.rel hs.len
    rw [harm]
    exact ⟨hi, hf, hfr, _, hr, hk⟩
  · rw [hkr]
    rw [harm] at ha
    exact ha _ (Branch.fall_ok s p σ hs.inv hs.rel hs.len).2.2.2

theorem nop_matches [Kraken.Labels] (w : RegWidth) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .NOP⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .NOP⟩ e p ∧ CompleteForAnyPC ⟨w, .NOP⟩ e p := by
  simp only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fall_matches _ p _ (kraken_nop w · p) arm_nop
  · exact fall_matches _ p _ (kraken_nop w · p) arm_hint_nop

/-! ## For the headline -/

theorem dmb_matchesASL (op : BarrierOp) : MatchesASLAnyPC ⟨.W64, .DMB op⟩ :=
  ⟨fun _ p e he => (dmb_matches op p e he).1, fun _ _ p e he => (dmb_matches op p e he).2⟩

theorem isb_matchesASL : MatchesASLAnyPC ⟨.W64, .ISB⟩ :=
  ⟨fun _ p e he => (isb_matches p e he).1, fun _ _ p e he => (isb_matches p e he).2⟩

theorem nop_matchesASL (w : RegWidth) : MatchesASLAnyPC ⟨w, .NOP⟩ :=
  ⟨fun _ p e he => (nop_matches w p e he).1, fun _ _ p e he => (nop_matches w p e he).2⟩

end KrakenASL.Proofs.Barriers
