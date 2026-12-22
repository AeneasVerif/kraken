module

public import KrakenSDM.Proofs.DecodeRun

open Kraken.X64

/-!
# Form glue (layer L3)

Soundness and completeness of one instruction follow the same way for every form: the spec's step
is a single outcome per choice of an undefined bit (or a memory read followed by one), and Kraken's
run proves `post` exactly of one related state per choice (or, after a load, per loaded value and
choice). `matches_of_step` and
`matches_of_mem` derive `MatchesSDM` from those facts, so each form's proof is its step lemma and
its relation lemma.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Undefined flags

Some operations leave a flag undefined in both models (AF after a logical operation): the spec
chooses it with `UNSPECIFIED`, Kraken with `undefined`. `pick u f` and `kpick u f` are the two sides:
with `u`, any bit; without, `false` (an operation that defines every flag). `Pick.all u P` is `P`
of every bit that may be chosen. -/

/-- The spec's choice of a bit when `u` (`UNSPECIFIED : Bits(1)`), else `false`. -/
def pick {α} (u : Bool) (f : Bool → Outcome α) : Outcome α :=
  if u then .choose 1 (fun b => f (b.getLsbD 0)) else f false

/-- Kraken's choice of a bit when `u` (`undefined`), else `false`. -/
def kpick (u : Bool) (f : Bool → Effects) : Effects :=
  if u then Kraken.Effects.undefined f else f false

/-- `P` holds of every bit `pick u` or `kpick u` may choose. -/
def Pick.all (u : Bool) (P : Bool → Prop) : Prop := if u then ∀ a, P a else P false

theorem Pick.all.imp {u : Bool} {P Q : Bool → Prop} (h : Pick.all u P) (hpq : ∀ a, P a → Q a) : Pick.all u Q := by
  cases u
  · exact hpq _ h
  · exact fun a => hpq a (h a)

theorem Pick.all_congr {u : Bool} {P Q : Bool → Prop} (h : ∀ a, P a ↔ Q a) : Pick.all u P ↔ Pick.all u Q := by
  cases u
  · exact h false
  · exact forall_congr' h

theorem pick_all {α} (u : Bool) (f : Bool → Outcome α) (P : α → Prop) :
    (pick u f).All P ↔ Pick.all u (fun a => (f a).All P) := by
  cases u
  · rfl
  · refine ⟨fun h a => by simpa using h (BitVec.ofBool a), fun h b => h _⟩

theorem pick_bind {α β} (u : Bool) (f : Bool → Outcome α) (g : α → Outcome β) :
    (pick u f).bind g = pick u (fun a => (f a).bind g) := by
  cases u <;> rfl

theorem pick_congr {α} (u : Bool) {f g : Bool → Outcome α} (h : ∀ a, f a = g a) : pick u f = pick u g := by
  rw [funext h]

theorem kpick_all [Labels] (u : Bool) (f : Bool → Effects) (post : MachineState → Prop) :
    (kpick u f).All post ↔ Pick.all u (fun a => (f a).All post) := by
  cases u <;> rfl

/-- Every behaviour of `x` is `r a` for a bit `a` that `pick u` may choose, and each such `r a` is a
behaviour. -/
def _root_.KrakenSDM.Outcome.Picks {α} (u : Bool) (x : Outcome α) (r : Bool → α) : Prop :=
  ∀ P, x.All P ↔ Pick.all u (fun a => P (r a))

theorem _root_.KrakenSDM.Outcome.picks_pick {α} (u : Bool) {f : Bool → Outcome α} {r : Bool → α} (h : ∀ a, (f a).Det (r a)) :
    (pick u f).Picks u r := fun P => by
  rw [pick_all]; cases u
  · exact (h false).all P
  · exact forall_congr' fun a => (h a).all P

theorem _root_.KrakenSDM.Outcome.picks_ok {α} (u : Bool) (r : Bool → α) : (pick u fun a => .ok (r a)).Picks u r :=
  Outcome.picks_pick u fun _ => rfl

/-- `run` is the spec's step for every encoding of `i`, from any state where it is placed. -/
def RunsAs [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr) : Prop :=
  ∀ (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
    ∀ σ, Inv σ → Placed e p σ → σ.rip = p.lower.toBitVec → Sdm.run e σ = run e p.lower.toBitVec σ

/-- One step of the spec and of Kraken from related states, with one outcome for each choice of
the undefined bit: the spec ends in `σ' a`, Kraken proves exactly the properties of every `k a`, and
the two are related. -/
structure DetStepG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (run e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
    (∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a)) ∧
    ∀ post, (Kraken.run i s p).All post ↔ Pick.all u (fun a => post (k a))

/-- `DetStepG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev DetStep [Labels] := DetStepG Sdm.runAt

/-- `DetStepG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev DetStepA [Labels] := DetStepG Sdm.runAtA

theorem _root_.Kraken.Effects.All.imp {post post' : MachineState → Prop} (x : Effects) (h : x.All post)
    (hp : ∀ st, post st → post' st) : x.All post' := by
  induction x with
  | done => exact hp _ h
  | undefined cont ih => exact fun v => ih v (h v)
  | require_read_access _ cont ih => exact ih () h
  | require_write_access _ cont ih => exact ih () h
  | require_exec_access _ cont ih => exact ih () h
  | _ => exact h

/-- Soundness without features gives soundness with any: the step keeps `St.fixed`, so it keeps the
feature clauses of `Inv`. -/
theorem SoundFor.lift [Labels] {i : Instr} {e : Enc} {p : Std.Rco Int64} {F : Features} (h : SoundFor i e p) :
    SoundFor i e p F := fun s σ post hs hk =>
  (h s σ post ⟨hs.inv.base, hs.rel, hs.placed⟩ hk).imp fun _ ⟨hi, hf, hr⟩ => ⟨hs.inv.lift hi hf, hf, hr⟩

theorem CompleteFor.lift [Labels] {i : Instr} {e : Enc} {p : Std.Rco Int64} {F : Features} (h : CompleteFor i e p) :
    CompleteFor i e p F := fun s σ post hs hspec => h s σ post ⟨hs.inv.base, hs.rel, hs.placed⟩ hspec

/-- `MatchesSDM` for an instruction proved without assuming any feature. -/
theorem MatchesSDM.ofBase {i : Instr} (hs : SoundWrtSDM i) (hc : ¬ Imprecise i → CompleteWrtSDM i) : MatchesSDM i :=
  fun _ _ => ⟨fun _ p c e he => SoundFor.lift (hs _ p c e he), fun hi _ p c e he => CompleteFor.lift (hc hi _ p c e he)⟩

/-- `MatchesSDM` from a single-outcome step at every setting. -/
theorem matches_of_stepG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepG run i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun]
    exact ((hK post).mp hk).imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun] at hspec
    exact (hK post).mpr (hspec.imp fun a h => h (k a) (hr a).2.2)

/-- One step of the spec and of Kraken from related states that reads memory at `A` first, at
width `w`: the spec's read is in a null `DS` or `SS` (`NullData`), from a state `τ` still in the
environment and related to Kraken's (the start of the step, or with `Next_IP` already written),
then continues with `tail`;
Kraken proves `post` exactly when its load succeeds with some `v`, `Q` holds (a later access is
mapped, or `True`), and `post` holds of every `k v a`;
and for each such `v` the spec's continuation faults without `Q`, and with `Q` picks among the
`σ' v a`, related to `k v a`. -/
structure MemStepG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (Q : Prop) (u : Bool) (σ' : Int → Bool → St) (k : Int → Bool → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    run e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Q ∧ Pick.all u (fun a => post (k v a))) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      (¬ Q → ∀ P, ¬ ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).All P) ∧
      (Q → ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).Picks u (fun a => ((), σ' v a)) ∧
        ∀ a, Inv (σ' v a) ∧ (σ' v a).fixed = σ.fixed ∧ Rel (k v a) (σ' v a))

/-- `MemStepG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev MemStep [Labels] := MemStepG Sdm.runAt

/-- `MemStepG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev MemStepA [Labels] := MemStepG Sdm.runAtA

/-- `MemStep` where nothing after the read can fault (`Q` is `True`). -/
theorem MemStepG.ofPicks [Labels] {run : Enc → BitVec 64 → St → Outcome (Unit × St)} {i : Instr} {e : Enc} {s : MachineData} {p : Std.Rco Int64} {σ : St}
    (h : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (u : Bool) (σ' : Int → Bool → St) (k : Int → Bool → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    run e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Pick.all u (fun a => post (k v a))) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).Picks u (fun a => ((), σ' v a)) ∧
      ∀ a, Inv (σ' v a) ∧ (σ' v a).fixed = σ.fixed ∧ Rel (k v a) (σ' v a)) : MemStepG run i e s p σ := by
  obtain ⟨τ, w, seg, A, acc, tail, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := h
  exact ⟨τ, w, seg, A, acc, tail, True, u, σ', k, hτ, hτr, hseg, hacc, hrun,
    fun post => (hK post).trans (exists_congr fun _ => and_congr_right fun _ => (true_and _).symm.to_iff),
    fun v hv => ⟨fun hQ => absurd trivial hQ, fun _ => ht v hv⟩⟩

/-- `MatchesSDM` from a step that reads memory first, at every setting. -/
theorem matches_of_memG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepG run i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨τ, w, seg, A, acc, tail, Q, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at ⊢
    obtain ⟨hinv, hrel, _⟩ := hs
    obtain ⟨v, hload, hQ, hk⟩ := (hK post).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
    rw [hrun, hread.bind, htail]
    exact hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk⟩
  · obtain ⟨τ, w, seg, A, acc, tail, Q, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    obtain ⟨hinv, hrel, _⟩ := hs
    rw [hK]
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      by_cases hQ : Q
      · obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
        rw [htail] at hspec
        exact ⟨v, rfl, hQ, hspec.imp fun a h => h (k v a) (hr a).2.2⟩
      · exact absurd hspec ((ht v hload).1 hQ _)

/-- One step of the spec and of Kraken from related states, where Kraken proves `post` exactly when
`Q` holds (a memory access is mapped) and `post` holds of every `k a`; the spec faults without `Q`,
and with `Q` picks among the `σ' a`, related to `k a`. `DetStep` is the case `Q = True`. -/
structure FaultStepG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (Q : Prop) (u : Bool) (σ' : Bool → St) (k : Bool → MachineState),
    (∀ post, (Kraken.run i s p).All post ↔ Q ∧ Pick.all u (fun a => post (k a))) ∧
    (¬ Q → ∀ P, ¬ (run e p.lower.toBitVec σ).All P) ∧
    (Q → (run e p.lower.toBitVec σ).Picks u (fun a => ((), σ' a)) ∧
      ∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a))

/-- `FaultStepG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev FaultStep [Labels] := FaultStepG Sdm.runAt

/-- `FaultStepG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev FaultStepA [Labels] := FaultStepG Sdm.runAtA

/-- `MatchesSDM` from a step that may fault, at every setting. -/
theorem matches_of_faultG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → FaultStepG run i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨Q, u, σ', k, hK, _, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨hQ, hk⟩ := (hK post).mp hk
    obtain ⟨hrun, hr⟩ := ht hQ
    exact (hrun _).mpr (hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩)
  · obtain ⟨Q, u, σ', k, hK, hf, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    by_cases hQ : Q
    · obtain ⟨hrun, hr⟩ := ht hQ
      exact (hK post).mpr ⟨hQ, ((hrun _).mp hspec).imp fun a h => h (k a) (hr a).2.2⟩
    · exact absurd hspec (hf hQ _)

/-! ## Several undefined flags

`mul` and `imul` leave four flags undefined on both sides. `Outcome.PicksAll x r` says the
behaviours of `x` are exactly the `r a`, for every `a : ι`; `DetStepAll` and `MemStepAll` are
`DetStep` and `MemStepG.ofPicks` with such a choice in place of one bit. -/

/-- Every behaviour of `x` is `r a` for some `a`, and each `r a` is a behaviour. -/
def _root_.KrakenSDM.Outcome.PicksAll {α ι} (x : Outcome α) (r : ι → α) : Prop :=
  ∀ P, x.All P ↔ ∀ a, P (r a)

/-- `DetStep` with the undefined values ranging over `ι`. -/
structure DetStepAllG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) :
    Prop where
  intro ::
  run : ∃ (σ' : ι → St) (k : ι → MachineState),
    (run e p.lower.toBitVec σ).PicksAll (fun a => ((), σ' a)) ∧
    (∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a)) ∧
    ∀ post, (Kraken.run i s p).All post ↔ ∀ a, post (k a)

/-- `DetStepAllG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev DetStepAll [Labels] := DetStepAllG Sdm.runAt

/-- `DetStepAllG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev DetStepAllA [Labels] := DetStepAllG Sdm.runAtA

theorem matches_of_stepAllG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepAllG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun]
    exact fun a => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, (hK post).mp hk a⟩
  · obtain ⟨σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun] at hspec
    exact (hK post).mpr fun a => hspec a (k a) (hr a).2.2

/-- `MemStepG.ofPicks` with the undefined values ranging over `ι`. -/
structure MemStepAllG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) :
    Prop where
  intro ::
  run : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (σ' : Int → ι → St) (k : Int → ι → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    run e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ ∀ a, post (k v a)) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).PicksAll (fun a => ((), σ' v a)) ∧
      ∀ a, Inv (σ' v a) ∧ (σ' v a).fixed = σ.fixed ∧ Rel (k v a) (σ' v a)

/-- `MemStepAllG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev MemStepAll [Labels] := MemStepAllG Sdm.runAt

/-- `MemStepAllG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev MemStepAllA [Labels] := MemStepAllG Sdm.runAtA

theorem matches_of_memAllG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepAllG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨τ, w, seg, A, acc, tail, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨v, hload, hk⟩ := (hK post).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := ht v hload
    rw [hrun, hread.bind, htail]
    exact fun a => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk a⟩
  · obtain ⟨τ, w, seg, A, acc, tail, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    rw [hK]
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      obtain ⟨htail, hr⟩ := ht v hload
      rw [htail] at hspec
      exact ⟨v, rfl, fun a => hspec a (k v a) (hr a).2.2⟩

/-- The four flags `mul` and `imul` leave undefined: SF, ZF, AF and PF. -/
abbrev Flags4 := Bool × Bool × Bool × Bool

/-- The spec's four `UNSPECIFIED` flag bits, in the order MUL and IMUL choose them. -/
def choose4 {α} (f : Bool → Bool → Bool → Bool → Outcome α) : Outcome α :=
  .choose 1 fun sf => .choose 1 fun zf => .choose 1 fun af => .choose 1 fun pf =>
    f (sf.getLsbD 0) (zf.getLsbD 0) (af.getLsbD 0) (pf.getLsbD 0)

theorem choose4_bind {α β} (f : Bool → Bool → Bool → Bool → Outcome α) (g : α → Outcome β) :
    (choose4 f).bind g = choose4 fun sf zf af pf => (f sf zf af pf).bind g := rfl

theorem choose4_picks {α} (r : Flags4 → α) :
    (choose4 fun sf zf af pf => .ok (r (sf, zf, af, pf))).PicksAll r := by
  intro P
  refine ⟨fun h a => ?_, fun h sf zf af pf => h _⟩
  obtain ⟨sf, zf, af, pf⟩ := a
  have := h (BitVec.ofBool sf) (BitVec.ofBool zf) (BitVec.ofBool af) (BitVec.ofBool pf)
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  exact this

/-! ## Steps under a feature

An instruction that needs a CPU feature (`adx`) is proved from `Setting` with no features plus a
fact `P σ` that every `Inv σ F` with `i.features ≤ F` provides. -/

/-- `MatchesSDM.ofBase` with the extra fact `P σ` about the start state. -/
theorem MatchesSDM.ofBaseWith {i : Instr} (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (hs : ∀ [Labels] (p : Std.Rco Int64) (c : Nat) (e : Enc), encode i c (·.interp! p) = some e →
      ∀ s σ (post : MachineState → Prop), Setting e s p σ → P σ → (Kraken.run i s p).All (fun st => Low st.pc.toBitVec ∧ post st) →
        (Sdm.run e σ).All fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ ∃ st', Rel st' σ' ∧ post st')
    (hc : ¬ Imprecise i → ∀ [Labels] (p : Std.Rco Int64) (c : Nat) (e : Enc), encode i c (·.interp! p) = some e →
      ∀ s σ (post : MachineState → Prop), Setting e s p σ → P σ → (Sdm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') →
        (Kraken.run i s p).All post) : MatchesSDM i :=
  fun F hF => ⟨fun _ p c e he s σ post hs' hk =>
      (hs p c e he s σ post ⟨hs'.inv.base, hs'.rel, hs'.placed⟩ (hP F hF σ hs'.inv) hk).imp
        fun _ ⟨hi, hf, hr⟩ => ⟨hs'.inv.lift hi hf, hf, hr⟩,
    fun hi _ p c e he s σ post hs' hspec =>
      hc hi p c e he s σ post ⟨hs'.inv.base, hs'.rel, hs'.placed⟩ (hP F hF σ hs'.inv) hspec⟩

/-- `matches_of_step` under `P`. -/
theorem matches_of_stepWithG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepG run i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun]
    exact ((hK post).mp hk).imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩
  · obtain ⟨u, σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun] at hspec
    exact (hK post).mpr (hspec.imp fun a h => h (k a) (hr a).2.2)

/-- `matches_of_mem` under `P`. -/
theorem matches_of_memWithG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStepG run i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨τ, w, seg, A, acc, tail, Q, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at ⊢
    obtain ⟨hinv, hrel, _⟩ := hs
    obtain ⟨v, hload, hQ, hk⟩ := (hK post).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
    rw [hrun, hread.bind, htail]
    exact hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk⟩
  · obtain ⟨τ, w, seg, A, acc, tail, Q, u, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    obtain ⟨hinv, hrel, _⟩ := hs
    rw [hK]
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      by_cases hQ : Q
      · obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
        rw [htail] at hspec
        exact ⟨v, rfl, hQ, hspec.imp fun a h => h (k v a) (hr a).2.2⟩
      · exact absurd hspec ((ht v hload).1 hQ _)

/-- `matches_of_fault` with the extra fact `P σ` about the start state. -/
theorem matches_of_faultWithG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStepG run i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨Q, u, σ', k, hK, _, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨hQ, hk⟩ := (hK post).mp hk
    obtain ⟨hrun, hr⟩ := ht hQ
    exact (hrun _).mpr (hk.imp fun a hk => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk⟩)
  · obtain ⟨Q, u, σ', k, hK, hf, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    by_cases hQ : Q
    · obtain ⟨hrun, hr⟩ := ht hQ
      exact (hK post).mpr ⟨hQ, ((hrun _).mp hspec).imp fun a h => h (k a) (hr a).2.2⟩
    · exact absurd hspec (hf hQ _)

/-! ## Steps where Kraken may allow more than the spec

For an instruction on the `imprecise` list, Kraken can allow more outcomes than the spec. Only the
direction from Kraken's outcomes to the spec's (soundness) is needed then. `DetStepSome` and
`MemStepSome` are `DetStepAll` and `MemStepAll` with Kraken's side split into its two directions,
the second one only for an instruction that is not listed. -/

/-- `DetStepAll`, with Kraken's outcomes covering the `k a` and, unless `i` is imprecise, no more. -/
structure DetStepSomeG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) :
    Prop where
  intro ::
  run : ∃ (σ' : ι → St) (k : ι → MachineState),
    (run e p.lower.toBitVec σ).PicksAll (fun a => ((), σ' a)) ∧
    (∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a)) ∧
    ∀ post, ((Kraken.run i s p).All post → ∀ a, post (k a)) ∧
      (¬ Imprecise i → (∀ a, post (k a)) → (Kraken.run i s p).All post)

/-- `DetStepSomeG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev DetStepSome [Labels] := DetStepSomeG Sdm.runAt

/-- `DetStepSomeG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev DetStepSomeA [Labels] := DetStepSomeG Sdm.runAtA

theorem matches_of_stepSomeG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepSomeG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun hni _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun]
    exact fun a => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, (hK post).1 hk a⟩
  · obtain ⟨σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun] at hspec
    exact (hK post).2 hni fun a => hspec a (k a) (hr a).2.2

/-- `MemStepAll`, with Kraken's side split as in `DetStepSome`. -/
structure MemStepSomeG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) :
    Prop where
  intro ::
  run : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (σ' : Int → ι → St) (k : Int → ι → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    run e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, ((Kraken.run i s p).All post → ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ ∀ a, post (k v a)) ∧
      (¬ Imprecise i → (∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ ∀ a, post (k v a)) →
        (Kraken.run i s p).All post)) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).PicksAll (fun a => ((), σ' v a)) ∧
      ∀ a, Inv (σ' v a) ∧ (σ' v a).fixed = σ.fixed ∧ Rel (k v a) (σ' v a)

/-- `MemStepSomeG` for the spec's step on an encoding without a `67` (`Sdm.runAt`). -/
abbrev MemStepSome [Labels] := MemStepSomeG Sdm.runAt

/-- `MemStepSomeG` for the spec's step on a legacy encoding of either address size (`Sdm.runAtA`). -/
abbrev MemStepSomeA [Labels] := MemStepSomeG Sdm.runAtA

theorem matches_of_memSomeG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepSomeG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun hni _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨τ, w, seg, A, acc, tail, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨v, hload, hk⟩ := (hK post).1 hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := ht v hload
    rw [hrun, hread.bind, htail]
    exact fun a => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk a⟩
  · obtain ⟨τ, w, seg, A, acc, tail, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    refine (hK post).2 hni ?_
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      obtain ⟨htail, hr⟩ := ht v hload
      rw [htail] at hspec
      exact ⟨v, rfl, fun a => hspec a (k v a) (hr a).2.2⟩


/-! ## The glue at each address size

`matches_of_*` for an instruction with 64-bit addresses (`Sdm.runAt`, `i.addr64`) and `matches_of_*A`
for a legacy-encoded one of either address size (`Sdm.runAtA`, `i.legacy`). -/

theorem matches_of_step (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepG Sdm.runAt i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepA (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepG Sdm.runAtA i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_mem (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memG Sdm.runAt i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memA (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memG Sdm.runAtA i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_fault (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → FaultStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_faultG Sdm.runAt i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_faultA (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → FaultStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_faultG Sdm.runAtA i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepAll (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepAll ι i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepAllG Sdm.runAt ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepAllA (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepAllA ι i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepAllG Sdm.runAtA ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memAll (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepAll ι i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memAllG Sdm.runAt ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memAllA (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepAllA ι i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memAllG Sdm.runAtA ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepWith (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepWithG Sdm.runAt i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepWithA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepWithG Sdm.runAtA i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memWith (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memWithG Sdm.runAt i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memWithA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memWithG Sdm.runAtA i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_faultWith (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_faultWithG Sdm.runAt i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_faultWithA (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → FaultStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_faultWithG Sdm.runAtA i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

/-- `matches_of_stepAllG` under `P` (the undefined values range over `ι`, and the instruction
needs a feature that gives `P`). -/
theorem matches_of_stepAllWithG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepAllG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun]
    exact fun a => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, (hK post).mp hk a⟩
  · obtain ⟨σ', k, hrun, hr, hK⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc, hrun] at hspec
    exact (hK post).mpr fun a => hspec a (k a) (hr a).2.2

/-- `matches_of_memAllG` under `P`. -/
theorem matches_of_memAllWithG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStepAllG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBaseWith P hP (fun p choice e he s σ post hs hPσ hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hPσ hspec => ?_)
  · obtain ⟨τ, w, seg, A, acc, tail, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨v, hload, hk⟩ := (hK post).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := ht v hload
    rw [hrun, hread.bind, htail]
    exact fun a => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk a⟩
  · obtain ⟨τ, w, seg, A, acc, tail, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs hPσ).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    rw [hK]
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      obtain ⟨htail, hr⟩ := ht v hload
      rw [htail] at hspec
      exact ⟨v, rfl, fun a => hspec a (k v a) (hr a).2.2⟩

theorem matches_of_stepAllWith (ι : Type) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → DetStepAll ι i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepAllWithG Sdm.runAt ι i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memAllWithA (ι : Type) (i : Instr)
    (P : St → Prop) (hP : ∀ F : Features, i.features ≤ F → ∀ σ, Inv σ F → P σ)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → P σ → MemStepAllA ι i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memAllWithG Sdm.runAtA ι i P hP h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepSome (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepSome ι i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepSomeG Sdm.runAt ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_stepSomeA (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → DetStepSomeA ι i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_stepSomeG Sdm.runAtA ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memSome (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepSome ι i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memSomeG Sdm.runAt ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memSomeA (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemStepSomeA ι i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memSomeG Sdm.runAtA ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

end KrakenSDM.Spec
