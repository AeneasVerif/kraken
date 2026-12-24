module

public import KrakenSDM.Proofs.Imul
public import KrakenSDM.Proofs.BitCount
import all Kraken.Mem

open Kraken.X64

/-!
# `div` and `idiv`

Soundness and completeness of Kraken's `div` (`F6 /6`, `F7 /6`) and `idiv` (`F6 /7`, `F7 /7`) at
every width, from every register and every memory operand in scope, at either address size.

- The dividend is `AX` at 8 bits and `rDX:rAX` otherwise. Both sides raise #DE (Kraken's
  `divide_error`, the spec's `Report_Divide_Error`, an exception) on a zero divisor or a quotient
  that does not fit the operand size, and in no other case. Kraken tests whether the quotient fits;
  the spec's `DIV` tests whether the dividend's high half is below the divisor, which is the same
  condition (`okU_iff`); `IDIV` tests the quotient's range, as Kraken does (`okS_iff`).
- The quotient goes to `AL`/`rAX` and the remainder to `AH`/`rDX` (both halves zero-extended at 32
  bits); the spec's `Truncated_Divide` and `Truncated_Remainder` are `Int.tdiv` and `Int.tmod`.
- Both sides leave all six status flags undefined: Kraken picks a whole `StatusFlags`, the spec six
  `UNSPECIFIED` bits, so the undefined values range over `StatusFlags` (`FaultStepAllG`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## Glue for a step that may raise an exception, with undefined values over `ι` -/

/-- One step of the spec and of Kraken from related states, where Kraken proves `post` exactly when
`Q` holds (no divide error) and `post` holds of every `k a`; the spec faults without `Q`, and with
`Q` its behaviours are exactly the `σ' a`, related to `k a`. -/
structure FaultStepAllG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (Q : Prop) (σ' : ι → St) (k : ι → MachineState),
    (∀ post, (Kraken.run i s p).All post ↔ Q ∧ ∀ a, post (k a)) ∧
    (¬ Q → ∀ P, ¬ (run e p.lower.toBitVec σ).All P) ∧
    (Q → (run e p.lower.toBitVec σ).PicksAll (fun a => ((), σ' a)) ∧
      ∀ a, Inv (σ' a) ∧ (σ' a).fixed = σ.fixed ∧ Rel (k a) (σ' a))

theorem matches_of_faultAllG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → FaultStepAllG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨Q, σ', k, hK, _, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨hQ, hk⟩ := (hK post).mp hk
    obtain ⟨hrun, hr⟩ := ht hQ
    exact (hrun _).mpr fun a => ⟨(hr a).1, (hr a).2.1, k a, (hr a).2.2, hk a⟩
  · obtain ⟨Q, σ', k, hK, hf, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    by_cases hQ : Q
    · obtain ⟨hrun, hr⟩ := ht hQ
      exact (hK post).mpr ⟨hQ, fun a => ((hrun _).mp hspec) a (k a) (hr a).2.2⟩
    · exact absurd hspec (hf hQ _)

/-- As `MemStepAllG`, where the step after the read may fault: Kraken proves `post` exactly when
its load gives some `v` with `Q v` (no divide error) and `post` holds of every `k v a`; for each
loaded `v`, the spec's continuation faults without `Q v` and otherwise picks among the `σ' v a`. -/
structure MemFaultStepAllG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (acc : Memory_Access_Type) (tail : Bits → M Unit)
      (Q : Int → Prop) (σ' : Int → ι → St) (k : Int → ι → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true ∧
    run e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int) acc).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔
      ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Q v ∧ ∀ a, post (k v a)) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      (¬ Q v → ∀ P, ¬ ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).All P) ∧
      (Q v → ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).PicksAll (fun a => ((), σ' v a)) ∧
        ∀ a, Inv (σ' v a) ∧ (σ' v a).fixed = σ.fixed ∧ Rel (k v a) (σ' v a))

theorem matches_of_memFaultAllG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemFaultStepAllG run ι i e s p σ)
    (hrs : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk' => have hk := Kraken.Effects.All.imp _ hk' fun _ h => h.2; ?_)
    (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨τ, w, seg, A, acc, tail, Q, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨v, hload, hQ, hk⟩ := (hK post).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
    obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
    rw [hrun, hread.bind]
    exact (htail _).mpr fun a => ⟨(hr a).1, (hr a).2.1, k v a, (hr a).2.2, hk a⟩
  · obtain ⟨τ, w, seg, A, acc, tail, Q, σ', k, hτ, hτr, hseg, hacc, hrun, hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrs p choice e he σ hs.inv hs.placed hs.rel.pc] at hspec
    rw [hK]
    rw [hrun, Outcome.All_bind] at hspec
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none =>
      exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A acc hload _)
    | some v =>
      have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A acc hacc v hload
      rw [hread.all] at hspec
      by_cases hQ : Q v
      · obtain ⟨htail, hr⟩ := (ht v hload).2 hQ
        exact ⟨v, rfl, hQ, fun a => ((htail _).mp hspec) a (k v a) (hr a).2.2⟩
      · exact absurd hspec ((ht v hload).1 hQ _)

theorem matches_of_faultAll (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → FaultStepAllG Sdm.runAt ι i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_faultAllG Sdm.runAt ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_memFaultAllA (ι : Type) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemFaultStepAllG Sdm.runAtA ι i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_memFaultAllG Sdm.runAtA ι i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi

theorem run_ite' {α} (c : Prop) [Decidable c] (x y : M α) (σ : St) :
    (ite c x y).run σ = ite c (x.run σ) (y.run σ) := by split <;> rfl

theorem Bits.append_mk' {m n} (x : BitVec m) (y : BitVec n) : (⟨m, x⟩ : Bits) ++ ⟨n, y⟩ = ⟨m + n, x ++ y⟩ := rfl

def choose6 {α} (f : Bool → Bool → Bool → Bool → Bool → Bool → Outcome α) : Outcome α :=
  .choose 1 fun o => .choose 1 fun s => .choose 1 fun z => .choose 1 fun a => .choose 1 fun p => .choose 1 fun c =>
    f (o.getLsbD 0) (s.getLsbD 0) (z.getLsbD 0) (a.getLsbD 0) (p.getLsbD 0) (c.getLsbD 0)

def dvdU : Width → St → Int
  | .W8, σ => ((σ.gpr 0).setWidth 16).toNat
  | .W16, σ => ((σ.gpr 2).setWidth 16 ++ (σ.gpr 0).setWidth 16).toNat
  | .W32, σ => ((σ.gpr 2).setWidth 32 ++ (σ.gpr 0).setWidth 32).toNat
  | .W64, σ => (σ.gpr 2 ++ σ.gpr 0).toNat

def divPost (w : Width) (q r : Int) (σ : St) (f : StatusFlags) : St :=
  { σ with
    gpr := if w = .W8 then update σ.gpr 0 ((σ.gpr 0).replaceLow (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q))
      else update (update σ.gpr 2 (wr w (σ.gpr 2) (BitVec.ofInt w.bits r))) 0 (wr w (σ.gpr 0) (BitVec.ofInt w.bits q))
    rflags := setFlags σ.rflags f }

theorem hiCond (N d : Int) (n : Nat) (h0 : 0 ≤ N) (h1 : N < 2 ^ n * 2 ^ n) :
    (d ≤ max ((N >>> n) % 2 ^ n) 0) ↔ ¬ N / 2 ^ n < d := by
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have hq0 : 0 ≤ N / 2 ^ n := Int.ediv_nonneg h0 (by omega)
  have hq1 : N / 2 ^ n < 2 ^ n := Int.ediv_lt_of_lt_mul hp (by rw [Int.mul_comm]; exact h1)
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  rw [Int.emod_eq_of_lt hq0 hq1, Int.max_eq_left hq0]
  omega

theorem dvdU_bounds (w : Width) (σ : St) : 0 ≤ dvdU w σ ∧ dvdU w σ < 2 ^ w.bits * 2 ^ w.bits := by
  cases w <;> simp only [dvdU] <;> refine ⟨by omega, ?_⟩
  all_goals
    have := BitVec.isLt (BitVec.setWidth 16 (σ.gpr 0))
    first
    | (have h := BitVec.isLt ((σ.gpr 2).setWidth 16 ++ (σ.gpr 0).setWidth 16); simp only [Width.bits] at *; omega)
    | (have h := BitVec.isLt ((σ.gpr 2).setWidth 32 ++ (σ.gpr 0).setWidth 32); simp only [Width.bits] at *; omega)
    | (have h := BitVec.isLt (σ.gpr 2 ++ σ.gpr 0); simp only [Width.bits] at *; omega)
    | (simp only [Width.bits] at *; omega)

theorem replaceLow_ah_al (x : BitVec 64) (r q : BitVec 8) :
    (x &&& 18446744073709486335#64 ||| BitVec.setWidth 64 r <<< 8) &&& 18446744073709551360#64 |||
      BitVec.setWidth 64 q = x.replaceLow (r ++ q) := by
  have h1 : (18446744073709486335#64) = ~~~(BitVec.setWidth 64 (BitVec.allOnes 8) <<< 8) := by decide
  have h2 : (18446744073709551360#64) = ~~~(BitVec.setWidth 64 (BitVec.allOnes 8)) := by decide
  rw [h1, h2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h8 : i < 8
  · simp [h8, hi]
    rw [BitVec.getElem_append]
    simp only [show i < 16 by omega, dite_true]
    rw [BitVec.getElem_append]
    simp [h8]
  by_cases h16 : i < 16
  · have hq : q.getLsbD i = false := BitVec.getLsbD_of_ge q i (by omega)
    simp [h8, hi, hq, show i - 8 < 8 by omega]
    rw [BitVec.getElem_append]
    simp only [h16, dite_true]
    rw [BitVec.getElem_append]
    simp [h8, show i - 8 < 64 by omega]
  · have hq : q.getLsbD i = false := BitVec.getLsbD_of_ge q i (by omega)
    have hr : r.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge r _ (by omega)
    simp [h8, hi, hq, hr, show ¬ i - 8 < 8 by omega]
    rw [BitVec.getElem_append]
    simp [h16, show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]

theorem update_update' {α} (f : Fin 32 → α) (i : Fin 32) (a b : α) : update (update f i a) i b = update f i b := by
  funext j; simp only [update]; split <;> rfl

theorem Instr_DIV_run (w : Width) (b : BitVec w.bits) (σ : St) :
    (Instr_DIV w.bits ⟨w.bits, b⟩).run σ =
      if b.toNat = 0 ∨ ¬ dvdU w σ / 2 ^ w.bits < b.toNat then .exc DE_Exception else
      choose6 fun o s z a p c =>
        .ok ((), divPost w (dvdU w σ / b.toNat) (dvdU w σ % b.toNat) σ ⟨c, p, a, z, s, o⟩) := by
  have hc := hiCond (dvdU w σ) b.toNat w.bits (dvdU_bounds w σ).1 (dvdU_bounds w σ).2
  have hnn := (dvdU_bounds w σ).1
  cases w
  all_goals
  simp [-Isa.setSlice_mk, Instr_DIV, RAX, RDX, EAX, EDX, EAX_write, EDX_write, RAX_write, RDX_write,
    AX, DX, AX_write, DX_write, AH_write, AL_write, gprPartRead, gprPartWrite, gprRead, gprWrite,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec, Report_Divide_Error, run_ite', Isa.raise, Bits.append_mk',
    Isa.Truncated_Divide, Isa.Truncated_Remainder, dvdU] at hc hnn ⊢
  all_goals
  simp only [hc]
  all_goals
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  all_goals
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  all_goals
  by_cases h0 : b.toNat = 0
  · simp only [h0, true_or, ite_true]
  simp only [h0, ↓reduceIte]
  split
  · next h1 => simp only [h1, or_true, ite_true]
  next h1 =>
  simp only [h1, or_false, ite_false, choose6]
  simp [divPost, setFlags, setStatus, wr, Isa.setSlice_mk, replaceLow16, update,
    Int.tmod_eq_emod_of_nonneg, Int.tdiv_eq_ediv_of_nonneg, hnn, replaceLow_ah_al, update_update']


def dvdS : Width → St → Int
  | .W8, σ => ((σ.gpr 0).setWidth 16).toInt
  | .W16, σ => ((σ.gpr 2).setWidth 16 ++ (σ.gpr 0).setWidth 16).toInt
  | .W32, σ => ((σ.gpr 2).setWidth 32 ++ (σ.gpr 0).setWidth 32).toInt
  | .W64, σ => (σ.gpr 2 ++ σ.gpr 0).toInt

theorem Instr_IDIV_run (w : Width) (b : BitVec w.bits) (σ : St) :
    (Instr_IDIV w.bits ⟨w.bits, b⟩).run σ =
      if b.toInt = 0 ∨ (dvdS w σ).tdiv b.toInt < -2 ^ (w.bits - 1) ∨ 2 ^ (w.bits - 1) - 1 < (dvdS w σ).tdiv b.toInt
      then .exc DE_Exception else
      choose6 fun o s z a p c =>
        .ok ((), divPost w ((dvdS w σ).tdiv b.toInt) ((dvdS w σ).tmod b.toInt) σ ⟨c, p, a, z, s, o⟩) := by
  cases w
  all_goals
  simp [-Isa.setSlice_mk, Instr_IDIV, RAX, RDX, EAX, EDX, EAX_write, EDX_write, RAX_write, RDX_write,
    AX, DX, AX_write, DX_write, AH_write, AL_write, gprPartRead, gprPartWrite, gprRead, gprWrite,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec, Report_Divide_Error, run_ite', Isa.raise, Bits.append_mk',
    Isa.Truncated_Divide, Isa.Truncated_Remainder, dvdS, Isa.pow]
  all_goals
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl]
  all_goals
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  all_goals
  by_cases h0 : b.toInt = ((0 : Nat) : Int)
  · simp only [h0, true_or, ite_true]
  simp only [h0, ↓reduceIte]
  split
  · next h1 => simp only [h1, or_true, ite_true]
  next h1 =>
  simp only [h1, or_false, ite_false, choose6]
  simp [divPost, setFlags, setStatus, wr, Isa.setSlice_mk, replaceLow16, update,
    replaceLow_ah_al, update_update']

/-- Kraken's registers after `div` or `idiv` at width `w`, with quotient `q` and remainder `r`. -/
def divKs : (w : Width) → Int → Int → MachineData → MachineData
  | .W8, q, r, s => s.setReg (.low .rax .W16) (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q)
  | w, q, r, s => (s.setReg (.low .rax w) (BitVec.ofInt _ q)).setReg (.low .rdx w) (BitVec.ofInt _ r)

/-- Kraken's registers after `div` at width `w`, with quotient `q` and remainder `r`. -/
def divKsU : (w : Width) → Nat → Nat → MachineData → MachineData
  | .W8, q, r, s => s.setReg (.low .rax .W16) (BitVec.ofNat 8 r ++ BitVec.ofNat 8 q)
  | w, q, r, s => (s.setReg (.low .rax w) (.ofNat _ q)).setReg (.low .rdx w) (.ofNat _ r)

/-- Kraken's state after `div`, given the status flags it picks. -/
def divKU (w : Width) (q r : Nat) (s : MachineData) (pc : Int64) (f : StatusFlags) : MachineState :=
  ⟨{ divKsU w q r s with status := f }, pc⟩

/-- Kraken's state after `div` or `idiv`, given the status flags it picks. -/
def divK (w : Width) (q r : Int) (s : MachineData) (pc : Int64) (f : StatusFlags) : MachineState :=
  ⟨{ divKs w q r s with status := f }, pc⟩

/-- Kraken's unsigned dividend: `AX`, or `rDX:rAX`. -/
def kDvdU (w : Width) (s : MachineData) : Nat :=
  match w with
  | .W8 => (s.regs.get (.low .rax .W16)).toNat
  | w => (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

/-- Kraken's signed dividend. -/
def kDvdS (w : Width) (s : MachineData) : Int :=
  match w with
  | .W8 => (s.regs.get (.low .rax .W16)).toInt
  | w => (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

/-- Kraken's `div` by `b` completes (no #DE). -/
def kOkU (w : Width) (b : BitVec w.bits) (s : MachineData) : Prop :=
  b ≠ 0 ∧ (BitVec.ofNat w.bits (kDvdU w s / b.toNat)).toNat = kDvdU w s / b.toNat

/-- Kraken's `idiv` by `b` completes (no #DE). -/
def kOkS (w : Width) (b : BitVec w.bits) (s : MachineData) : Prop :=
  b ≠ 0 ∧ (BitVec.ofInt w.bits ((kDvdS w s).tdiv b.toInt)).toInt = (kDvdS w s).tdiv b.toInt

theorem interp_div_r [Labels] (w : Width) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.div (.reg r))) st p).All post ↔
      kOkU w (st.regs.get r) st ∧ ∀ f, post (divKU w (kDvdU w st / (st.regs.get r).toNat)
        (kDvdU w st % (st.regs.get r).toNat) st p.upper f) := by
  cases w <;>
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, kOkU, kDvdU,
    divKU, divKsU] <;>
  split <;> rename_i h <;> simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h <;>
  first
  | exact ⟨fun H => by simp [Kraken.Effects.All] at H, fun H => (h.elim H.1.1 (· H.1.2)).elim⟩
  | (have hok := And.intro (fun e => h (.inl e)) (Classical.byContradiction fun e => h (.inr e))
     simp only [Kraken.Effects.All]
     exact ⟨fun H => ⟨hok, H⟩, fun H => H.2⟩)

theorem interp_idiv_r [Labels] (w : Width) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.idiv (.reg r))) st p).All post ↔
      kOkS w (st.regs.get r) st ∧ ∀ f, post (divK w ((kDvdS w st).tdiv (st.regs.get r).toInt)
        ((kDvdS w st).tmod (st.regs.get r).toInt) st p.upper f) := by
  cases w <;>
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, kOkS, kDvdS,
    divK, divKs] <;>
  split <;> rename_i h <;> simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h <;>
  first
  | exact ⟨fun H => by simp [Kraken.Effects.All] at H, fun H => (h.elim H.1.1 (· H.1.2)).elim⟩
  | (have hok := And.intro (fun e => h (.inl e)) (Classical.byContradiction fun e => h (.inr e))
     simp only [Kraken.Effects.All]
     exact ⟨fun H => ⟨hok, H⟩, fun H => H.2⟩)


/-! ## Relating the two sides -/

theorem toNat_append' {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem dvdU_eq (w : Width) (σ : St) (s : MachineData) (h0 : σ.gpr 0 = s.regs.get64 .rax)
    (h2 : σ.gpr 2 = s.regs.get64 .rdx) : dvdU w σ = kDvdU w s := by
  cases w <;> simp only [dvdU, kDvdU, Reg64s.get_low, h0, h2, toNat_append', BitVec.setWidth_eq, Width.bits] <;>
    push_cast <;> rfl

theorem dvdS_eq (w : Width) (σ : St) (s : MachineData) (h0 : σ.gpr 0 = s.regs.get64 .rax)
    (h2 : σ.gpr 2 = s.regs.get64 .rdx) : dvdS w σ = kDvdS w s := by
  cases w <;> simp only [dvdS, kDvdS, Reg64s.get_low, h0, h2, BitVec.toInt_append, BitVec.setWidth_eq,
    Width.bits] <;> simp only [show (16 == 0) = false from rfl, show (32 == 0) = false from rfl,
    show (64 == 0) = false from rfl, Bool.false_eq_true, ite_false, Int.mul_comm]

/-- The spec's condition for #DE in `DIV` (a zero divisor, or a high half of the dividend not below
it) is Kraken's (a zero divisor, or a quotient that does not fit). -/
theorem okU_iff (w : Width) (b : BitVec w.bits) (σ : St) (s : MachineData) (heq : dvdU w σ = kDvdU w s) :
    (b.toNat = 0 ∨ ¬ dvdU w σ / 2 ^ w.bits < b.toNat) ↔ ¬ kOkU w b s := by
  rw [heq]
  simp only [kOkU]
  generalize kDvdU w s = N
  have hp : 0 < 2 ^ w.bits := Nat.two_pow_pos w.bits
  have hb0 : b = 0 ↔ b.toNat = 0 := by rw [← BitVec.toNat_inj]; simp
  simp only [ne_eq, hb0, BitVec.toNat_ofNat]
  by_cases hz : b.toNat = 0
  · simp [hz]
  have hd : 0 < b.toNat := Nat.pos_of_ne_zero hz
  have e1 : ((N : Int) / 2 ^ w.bits) = ((N / 2 ^ w.bits : Nat) : Int) := by push_cast; rfl
  rw [e1]
  have e2 : N / b.toNat % 2 ^ w.bits = N / b.toNat ↔ N / b.toNat < 2 ^ w.bits :=
    ⟨fun h => h ▸ Nat.mod_lt _ hp, Nat.mod_eq_of_lt⟩
  rw [e2, Nat.div_lt_iff_lt_mul hd]
  have e3 : ((N / 2 ^ w.bits : Nat) : Int) < (b.toNat : Int) ↔ N < b.toNat * 2 ^ w.bits := by
    rw [Int.ofNat_lt, Nat.div_lt_iff_lt_mul hp]
  rw [e3, Nat.mul_comm]
  simp [hz]

theorem ofInt_toInt_iff (n : Nat) (hn : 0 < n) (q : Int) :
    (BitVec.ofInt n q).toInt = q ↔ -2 ^ (n - 1) ≤ q ∧ q < 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · intro h
    have h1 := BitVec.toInt_lt (x := BitVec.ofInt (k + 1) q)
    have h2 := BitVec.le_toInt (x := BitVec.ofInt (k + 1) q)
    simp only [Nat.add_sub_cancel] at h1 h2
    rw [h] at h1 h2
    have hk : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
    omega
  · rintro ⟨h1, h2⟩
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le_mul_two
    · have : ((2 ^ (k + 1) : Nat) : Int) = 2 * 2 ^ k := by push_cast; rw [Int.pow_succ]; omega
      rw [this]; omega
    · have : ((2 ^ (k + 1) : Nat) : Int) = 2 * 2 ^ k := by push_cast; rw [Int.pow_succ]; omega
      rw [this]; omega

/-- The spec's condition for #DE in `IDIV` is Kraken's. -/
theorem okS_iff (w : Width) (b : BitVec w.bits) (σ : St) (s : MachineData) (heq : dvdS w σ = kDvdS w s) :
    (b.toInt = 0 ∨ (dvdS w σ).tdiv b.toInt < -2 ^ (w.bits - 1) ∨ 2 ^ (w.bits - 1) - 1 < (dvdS w σ).tdiv b.toInt) ↔
      ¬ kOkS w b s := by
  have hn : 0 < w.bits := by cases w <;> decide
  rw [heq]
  simp only [kOkS, ofInt_toInt_iff _ hn, ne_eq]
  have hb0 : b = 0 ↔ b.toInt = 0 := by rw [← BitVec.toInt_inj]; simp
  rw [hb0]
  generalize (kDvdS w s).tdiv b.toInt = q
  generalize (2 : Int) ^ (w.bits - 1) = P
  constructor
  · rintro (h | h | h) ⟨h1, h2, h3⟩ <;> omega
  · intro h
    by_cases hz : b.toInt = 0
    · exact .inl hz
    · right; omega


/-- The spec's state after `DIV` or `IDIV` with quotient `q` and remainder `r`, ending at `nip`. -/
def divStep (w : Width) (q r : Int) (σ : St) (nip : BitVec 64) (f : StatusFlags) : St :=
  { divPost w q r σ f with rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem divKU_eq (w : Width) (q r : Nat) (s : MachineData) (pc : Int64) (f : StatusFlags) :
    divKU w q r s pc f = divK w q r s pc f := by
  cases w <;> simp only [divKU, divK, divKsU, divKs, BitVec.ofInt_natCast]

theorem div_rel (w : Width) (q r : Int) (s : MachineData) (σ : St) (pc pc' : Int64) (f : StatusFlags)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (divStep w q r σ pc.toBitVec f) ∧ (divStep w q r σ pc.toBitVec f).fixed = σ.fixed ∧
      Rel (divK w q r s pc f) (divStep w q r σ pc.toBitVec f) := by
  refine ⟨Inv_flags σ hinv _ f.cf f.pf f.af f.zf f.sf f.of _, rfl, ?_⟩
  obtain ⟨hg, -, -, hdf, -, -, -, -⟩ := id hrel
  have hfl : flagsOf (setFlags σ.rflags f) = f := by simp only [setFlags, flagsOf_setStatus]
  have hdf' : (setFlags σ.rflags f).getLsbD 10 = σ.rflags.getLsbD 10 := by simp only [setFlags, setStatus_df]
  have h0 : (0 : Fin 32) = Reg64.rax.fin := rfl
  have h2 : (2 : Fin 32) = Reg64.rdx.fin := rfl
  cases w
  all_goals refine { hrel with gpr := fun x => ?_, flags := hfl, df := hdf'.trans hdf, pc := rfl }
  all_goals
    simp (config := {decide := true}) only [divK, divKs, divStep, divPost, h0, h2, update_fin, MachineData.setReg,
      Reg64s.set_low _ _ .W16 trivial, Reg64s.set_low _ _ .W32 trivial, Reg64s.set_low _ _ .W64 trivial,
      Reg64s.get64_set64, hg, ite_true, ite_false]
  all_goals by_cases hd : x = .rdx <;> by_cases ha : x = .rax <;> simp_all [wr]


/-! ## `div` and `idiv` together -/

/-- Unsigned (`div`) or signed (`idiv`) division. -/
inductive Dv | u | s

/-- Kraken's operation. -/
def Dv.op {w : Width} : Dv → RegOrMem w → Operation w
  | .u, x => .div x
  | .s, x => .idiv x

/-- The spec's `Instr_DIV` or `Instr_IDIV`. -/
def Dv.instr : Dv → Int → Bits → M Unit
  | .u => Instr_DIV
  | .s => Instr_IDIV

/-- When the spec raises #DE: a zero divisor, or (`DIV`) a high half of the dividend not below the
divisor, or (`IDIV`) a quotient outside the operand size's signed range. -/
def Dv.fault : Dv → (w : Width) → BitVec w.bits → St → Prop
  | .u, w, b, σ => b.toNat = 0 ∨ ¬ dvdU w σ / 2 ^ w.bits < b.toNat
  | .s, w, b, σ => b.toInt = 0 ∨ (dvdS w σ).tdiv b.toInt < -2 ^ (w.bits - 1) ∨
      2 ^ (w.bits - 1) - 1 < (dvdS w σ).tdiv b.toInt

instance (d : Dv) (w : Width) (b : BitVec w.bits) (σ : St) : Decidable (d.fault w b σ) := by
  cases d <;> unfold Dv.fault <;> infer_instance

/-- The spec's quotient. -/
def Dv.q : Dv → (w : Width) → BitVec w.bits → St → Int
  | .u, w, b, σ => dvdU w σ / b.toNat
  | .s, w, b, σ => (dvdS w σ).tdiv b.toInt

/-- The spec's remainder. -/
def Dv.r : Dv → (w : Width) → BitVec w.bits → St → Int
  | .u, w, b, σ => dvdU w σ % b.toNat
  | .s, w, b, σ => (dvdS w σ).tmod b.toInt

theorem Dv.instr_run (d : Dv) (w : Width) (b : BitVec w.bits) (σ : St) :
    (d.instr w.bits ⟨w.bits, b⟩).run σ =
      if d.fault w b σ then .exc DE_Exception else
      choose6 fun o s z a p c => .ok ((), divPost w (d.q w b σ) (d.r w b σ) σ ⟨c, p, a, z, s, o⟩) := by
  cases d
  · exact Instr_DIV_run w b σ
  · exact Instr_IDIV_run w b σ

/-- Kraken completes (no #DE). -/
def Dv.kOk : Dv → (w : Width) → BitVec w.bits → MachineData → Prop
  | .u => kOkU
  | .s => kOkS

/-- Kraken's state after the division, given the status flags it picks. -/
def Dv.kpost : Dv → (w : Width) → BitVec w.bits → MachineData → Int64 → StatusFlags → MachineState
  | .u, w, b, st, pc, f => divKU w (kDvdU w st / b.toNat) (kDvdU w st % b.toNat) st pc f
  | .s, w, b, st, pc, f => divK w ((kDvdS w st).tdiv b.toInt) ((kDvdS w st).tmod b.toInt) st pc f

theorem interp_dv_r [Labels] (d : Dv) (w : Width) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (d.op (.reg r))) st p).All post ↔
      d.kOk w (st.regs.get r) st ∧ ∀ f, post (d.kpost w (st.regs.get r) st p.upper f) := by
  cases d
  · exact interp_div_r w r st p post
  · exact interp_idiv_r w r st p post

theorem Dv.fault_iff (d : Dv) (w : Width) (b : BitVec w.bits) (σ : St) (s : MachineData)
    (h0 : σ.gpr 0 = s.regs.get64 .rax) (h2 : σ.gpr 2 = s.regs.get64 .rdx) :
    d.fault w b σ ↔ ¬ d.kOk w b s := by
  cases d
  · exact okU_iff w b σ s (dvdU_eq w σ s h0 h2)
  · exact okS_iff w b σ s (dvdS_eq w σ s h0 h2)

theorem Dv.kpost_eq (d : Dv) (w : Width) (b : BitVec w.bits) (σ : St) (s : MachineData)
    (h0 : σ.gpr 0 = s.regs.get64 .rax) (h2 : σ.gpr 2 = s.regs.get64 .rdx) (pc : Int64) (f : StatusFlags) :
    d.kpost w b s pc f = divK w (d.q w b σ) (d.r w b σ) s pc f := by
  cases d
  · simp only [Dv.kpost, Dv.q, Dv.r, divKU_eq, dvdU_eq w σ s h0 h2, Int.natCast_ediv, Int.natCast_emod]
  · simp only [Dv.kpost, Dv.q, Dv.r, dvdS_eq w σ s h0 h2]

theorem choose6_picks {α} (r : StatusFlags → α) :
    (choose6 fun o s z a p c => .ok (r ⟨c, p, a, z, s, o⟩)).PicksAll r := by
  intro P
  refine ⟨fun h f => ?_, fun h o s z a p c => h _⟩
  have := h (BitVec.ofBool f.of) (BitVec.ofBool f.sf) (BitVec.ofBool f.zf) (BitVec.ofBool f.af)
    (BitVec.ofBool f.pf) (BitVec.ofBool f.cf)
  simp only [Outcome.All, BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  exact this

theorem choose6_not_all {α} (P : α → Prop) : ¬ (Outcome.exc DE_Exception : Outcome α).All P := id


/-! ## The spec's forms -/

/-- The spec form of `div`/`idiv` at width `w` with a register (`m = false`) or memory source. -/
def Dv.form : Dv → Width → Bool → FormName
  | .u, w, m => match w == .W8, m with
    | true, false => .DIV_GPR8 | true, true => .DIV_MEMb | false, false => .DIV_GPRv | false, true => .DIV_MEMv
  | .s, w, m => match w == .W8, m with
    | true, false => .IDIV_GPR8 | true, true => .IDIV_MEMb | false, false => .IDIV_GPRv | false, true => .IDIV_MEMv

/-- The `/digit` in `ModRM.reg`: 6 for `div`, 7 for `idiv`. -/
def Dv.digit : Dv → Nat
  | .u => 6
  | .s => 7

theorem dvdU_congr (w : Width) {σ σ' : St} (h : σ'.gpr = σ.gpr) : dvdU w σ' = dvdU w σ := by
  cases w <;> simp only [dvdU, h]

theorem dvdS_congr (w : Width) {σ σ' : St} (h : σ'.gpr = σ.gpr) : dvdS w σ' = dvdS w σ := by
  cases w <;> simp only [dvdS, h]

theorem Dv.fault_congr (d : Dv) (w : Width) (b : BitVec w.bits) {σ σ' : St} (h : σ'.gpr = σ.gpr) :
    d.fault w b σ' ↔ d.fault w b σ := by
  cases d <;> simp only [Dv.fault, dvdU_congr w h, dvdS_congr w h]

theorem Dv.q_congr (d : Dv) (w : Width) (b : BitVec w.bits) {σ σ' : St} (h : σ'.gpr = σ.gpr) :
    d.q w b σ' = d.q w b σ := by
  cases d <;> simp only [Dv.q, dvdU_congr w h, dvdS_congr w h]

theorem Dv.r_congr (d : Dv) (w : Width) (b : BitVec w.bits) {σ σ' : St} (h : σ'.gpr = σ.gpr) :
    d.r w b σ' = d.r w b σ := by
  cases d <;> simp only [Dv.r, dvdU_congr w h, dvdS_congr w h]

/-- The spec's step of `div`/`idiv` once the operand is known: #DE, or one outcome per choice of the
six status flags. -/
def dvStepOut (d : Dv) (w : Width) (b : BitVec w.bits) (σ : St) (nip : BitVec 64) : Outcome (Unit × St) :=
  if d.fault w b σ then .exc DE_Exception else
    choose6 fun o s z a p c => .ok ((), divStep w (d.q w b σ) (d.r w b σ) σ nip ⟨c, p, a, z, s, o⟩)

theorem Dv.instr_step (d : Dv) (w : Width) (b : BitVec w.bits) (σ : St) (nip : BitVec 64) :
    (do Next_IP_write ⟨64, nip⟩; d.instr (w.bits : Int) ⟨w.bits, b⟩; unless (← Branch_Taken) do RIP_write (← Next_IP)
      : M Unit).run { σ with branchTaken := false, defaultErrorCode := 0 } = dvStepOut d w b σ nip := by
  simp only [run_bind, run_Next_IP_write, Outcome.bind, Dv.instr_run]
  have hg : ({ { σ with branchTaken := false, defaultErrorCode := 0 } with nextIp := nip } : St).gpr = σ.gpr := rfl
  simp only [dvStepOut, Dv.q_congr d w b hg, Dv.r_congr d w b hg]
  by_cases hf : d.fault w b σ
  · simp only [(Dv.fault_congr d w b hg).mpr hf, hf, ↓reduceIte]; rfl
  · have hf' : ¬ d.fault w b { { σ with branchTaken := false, defaultErrorCode := 0 } with nextIp := nip } :=
      fun h => hf ((Dv.fault_congr d w b hg).mp h)
    simp only [hf', hf, ↓reduceIte]; rfl

/-- The spec's `div r8`/`idiv r8` (`F6 /6`, `F6 /7`). -/
theorem DV_GPR8_run (d : Dv) (r : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.digit, (regNum r).1 % 8)) (hB : e.fields.rexB = (regNum r).1 / 8)
    (hd1 : (regNum r).2.1 → e.rex = true) (hd2 : (regNum r).2.2 → e.rex = false) :
    (step ((d.form .W8 false).run (e.decode pc σ.ds))).run σ =
      dvStepOut d .W8 (regs.get r) σ (pc + BitVec.ofNat 64 e.ipOffset) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm =
      (Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8) := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  rw [← Dv.instr_step]
  cases d
  all_goals
    simp only [Dv.form, show (Width.W8 == .W8) = true from rfl, FormName.run_DIV_GPR8, FormName.run_IDIV_GPR8]
    simp only [step, Form.DIV_GPR8, Form.IDIV_GPR8, hdr, rexflag, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
      Bool.false_eq_true, ite_false]
    rw [Read_GPR8_run { σ with branchTaken := false, defaultErrorCode := 0 } hlma hcs r _ hd1 hd2 regs hg]
    rfl

/-- The spec's `div r`/`idiv r` at 16, 32 or 64 bits (`F7 /6`, `F7 /7`). -/
theorem DV_GPRv_run_w (d : Dv) (w : Width) (hw : w ≠ .W8) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hrm : e.fields.modrm = some (3, d.digit, s.num % 8)) (hB : e.fields.rexB = s.num / 8) (ho : e.operandSize = w.bits) :
    (step ((d.form w false).run (e.decode pc σ.ds))).run σ =
      dvStepOut d w ((σ.gpr s.fin).setWidth w.bits) σ (pc + BitVec.ofNat 64 e.ipOffset) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  have hdr : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx s := by
    simp only [Enc.decode, Enc.context, hrm, hB, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = w.bits := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
  rw [← Dv.instr_step]
  cases d
  all_goals
    simp only [Dv.form, h8, FormName.run_DIV_GPRv, FormName.run_IDIV_GPRv]
    simp only [step, Form.DIV_GPRv, Form.IDIV_GPRv, hdr, hos, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
      Bool.false_eq_true, ite_false]
    rw [Read_GPR_run { σ with branchTaken := false, defaultErrorCode := 0 } hlma hcs]
    simp only [Outcome.bind, slice_low]
    rfl


/-! ## From a register -/

theorem encode_dv_r (d : Dv) (w : Width) (r : Reg w) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w (d.op (.reg r))) choice val = some e) :
    e.form = d.form w false ∧ e.operandSize = w.bits ∧ e.bytes.length = e.ipOffset ∧
      e.fields.modrm = some (3, d.digit, (regNum r).1 % 8) ∧ e.fields.rexB = (regNum r).1 / 8 ∧
      ((regNum r).2.1 → e.rex = true) ∧ ((regNum r).2.2 → e.rex = false) := by
  obtain ⟨r', hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  cases d <;>
  simp only [Dv.op, instr_eqns, divRows, idivRows, isMem, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
  subst hr <;>
  cases w <;>
  simp only [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.ofRm, Place.apply, List.foldlM, bind, Option.bind,
      Fields.finish, pure, ite_false, Bool.false_or, Width.beq_eq, decide_true, decide_false, ite_true,
      Bool.false_and, reduceCtorEq, List.nil_append, Option.getD_some, List.singleton_append, Bool.true_or,
      Option.getD_none] at hm
  all_goals
    split at hm
    · simp at hm
    · rename_i x hx
      simp only [Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, h2, h3, h4⟩ := rex_facts _ x hx
      simp only [Enc.rex]
      rw [hx]; simp only [Option.getD_some]
      refine ⟨rfl, ?_, by simp, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (intro hh; first | exact h1 (by simp [hh]) | exact h4 (by simp [hh]))
        | (simp [Dv.digit]; done)

theorem dv_runAt_r (d : Dv) (w : Width) (r : Reg w) (σ : St) (hinv : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc nip : BitVec 64) (e : Enc)
    (hf : e.form = d.form w false) (ho : e.operandSize = w.bits) (hu : pc + BitVec.ofNat 64 e.ipOffset = nip)
    (hrm : e.fields.modrm = some (3, d.digit, (regNum r).1 % 8)) (hB : e.fields.rexB = (regNum r).1 / 8)
    (hd1 : (regNum r).2.1 → e.rex = true) (hd2 : (regNum r).2.2 → e.rex = false) :
    Sdm.runAt e pc σ = dvStepOut d w (regs.get r) σ nip := by
  simp only [Sdm.runAt, hf, ← hu]
  cases w
  case W8 => exact DV_GPR8_run d r σ hinv regs hg _ e hrm hB hd1 hd2
  all_goals
    cases r with | low q _ => ?_
    simp only [regNum_low_fst] at hrm hB
    rw [Reg64s.get_low, ← hg]
    exact DV_GPRv_run_w d _ (by decide) q σ hinv _ e hrm hB ho

/-- The spec's step, as a `FaultStepAllG`, from Kraken's view of it. -/
theorem dv_faultStep [Labels] (d : Dv) (w : Width) (i : Instr) (run : Enc → BitVec 64 → St → Outcome (Unit × St))
    (e : Enc) (s₀ : MachineData) (p : Std.Rco Int64) (σ : St) (b : BitVec w.bits)
    (hinv : Inv σ) (hrel : Rel ⟨s₀, p.lower⟩ σ)
    (hrun : run e p.lower.toBitVec σ = dvStepOut d w b σ p.upper.toBitVec)
    (hK : ∀ post, (Kraken.run i s₀ p).All post ↔ d.kOk w b s₀ ∧ ∀ f, post (d.kpost w b s₀ p.upper f)) :
    FaultStepAllG run StatusFlags i e s₀ p σ := by
  have h0 : σ.gpr 0 = s₀.regs.get64 .rax := hrel.gpr .rax
  have h2 : σ.gpr 2 = s₀.regs.get64 .rdx := hrel.gpr .rdx
  refine ⟨⟨¬ d.fault w b σ, fun f => divStep w (d.q w b σ) (d.r w b σ) σ p.upper.toBitVec f,
    fun f => divK w (d.q w b σ) (d.r w b σ) s₀ p.upper f, fun post => ?_, fun hQ P => ?_, fun hQ => ⟨?_, fun f => ?_⟩⟩⟩
  · rw [hK, Dv.fault_iff d w b σ s₀ h0 h2, Classical.not_not]
    simp only [Dv.kpost_eq d w b σ s₀ h0 h2]
  · rw [hrun]; simp only [dvStepOut, Classical.not_not.mp hQ, ↓reduceIte]; exact id
  · rw [hrun]; simp only [dvStepOut, hQ, ↓reduceIte]
    exact choose6_picks fun f => ((), divStep w (d.q w b σ) (d.r w b σ) σ p.upper.toBitVec f)
  · exact div_rel w _ _ s₀ σ p.upper p.lower f hinv hrel

/-- Kraken's `div r` and `idiv r` match Intel's spec at every width, for every register an
assembler accepts. -/
theorem dv_r_matches (d : Dv) (w : Width) (r : Reg w) : MatchesSDM (.regular .W64 w (d.op (.reg r))) := by
  refine matches_of_faultAll StatusFlags _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_)
    (by cases d <;> rfl)
  obtain ⟨hf, ho, hlen, hrm, hB, hd1, hd2⟩ := encode_dv_r d w r choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  exact dv_faultStep d w _ _ e s₀ p σ (s₀.regs.get r) hinv hrel
    (dv_runAt_r d w r σ hinv s₀.regs hrel.gpr _ _ e hf ho hu hrm hB hd1 hd2) (interp_dv_r d w r s₀ p)


/-! ## From memory -/

/-- What `div m`/`idiv m` does once the operand has been read. -/
def dvMemTail (d : Dv) (w : Width) (nip : BitVec 64) (r : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  d.instr (w.bits : Int) r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem dvMemTail_run (d : Dv) (w : Width) (σ : St) (nip : BitVec 64) (v : BitVec w.bits) :
    (dvMemTail d w nip ⟨w.bits, v⟩).run (resetStep σ) = dvStepOut d w v σ nip :=
  Dv.instr_step d w v σ nip

/-- The spec's `div m8`/`idiv m8` (`F6 /6`, `F6 /7`), up to the operand read. -/
theorem DV_MEMb_step (d : Dv) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.digit, rm)) {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((d.form .W8 true).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8).bits : Int)).run (resetStep σ)).bind fun r =>
          (dvMemTail d .W8 nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  cases d
  all_goals
    simp only [Dv.form, show (Width.W8 == .W8) = true from rfl, FormName.run_DIV_MEMb, FormName.run_IDIV_MEMb]
    simp only [step, Form.DIV_MEMb, Form.IDIV_MEMb, hd_as, hd_mod, hd_rm, hd_ip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
    simp only [Outcome.bind_assoc, dvMemTail, run_bind]
    rfl

/-- The spec's `div m`/`idiv m` at 16, 32 or 64 bits (`F7 /6`, `F7 /7`), up to the operand read. -/
theorem DV_MEMv_step (d : Dv) (w : Width) (hw : w ≠ .W8) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, d.digit, rm)) (ho : e.operandSize = w.bits) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((d.form w true).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int)).run (resetStep σ)).bind fun r =>
          (dvMemTail d w nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have h8 : (w == .W8) = false := by cases w <;> first | exact absurd rfl hw | rfl
  cases d
  all_goals
    simp only [Dv.form, h8, FormName.run_DIV_MEMv, FormName.run_IDIV_MEMv]
    simp only [step, Form.DIV_MEMv, Form.IDIV_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
    simp only [Outcome.bind_assoc, dvMemTail, run_bind]
  all_goals rfl

/-- The rows of `div`/`idiv`. -/
def Dv.rowsOf (d : Dv) (w : Width) (src : RegOrMem w) : List Row :=
  match d with
  | .u => divRows w src
  | .s => idivRows w src

theorem Dv.rowsOf_eq (d : Dv) (w : Width) (src : RegOrMem w) (val : Val) :
    rows (.regular .W64 w (d.op src)) val = d.rowsOf w src := by
  cases d <;> rfl

/-- The rows without a `67` are the rows. -/
theorem Dv.rowsOf_withAsz_false (d : Dv) (w : Width) (src : RegOrMem w) :
    (d.rowsOf w src).map (·.withAsz false) = d.rowsOf w src := by
  cases d <;> cases w <;> cases src <;> rfl

/-- The rows of `div m`/`idiv m` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem dv_m_rows (d : Dv) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val) (r : Row)
    (hr : r ∈ rows (.regular aw w (d.op (.mem m))) val) : r ∈ (d.rowsOf w (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [show rows (.regular .W32 w (d.op (.mem m))) val = rows32 (some m) (d.rowsOf w (.mem m)) by cases d <;> rfl] at hr
    unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [Dv.rowsOf_eq, ← Dv.rowsOf_withAsz_false] at hr
    exact hr

theorem encode_dv_m (d : Dv) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.regular aw w (d.op (.mem m))) choice val = some e) :
    e.form = d.form w true ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.digit, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := dv_m_rows d haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  cases d
  · simp only [Dv.rowsOf, divRows, isMem, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    subst hr
    cases w <;> simp only [show (Width.W8 == .W8) = true from rfl, show (Width.W16 == .W8) = false from rfl,
      show (Width.W32 == .W8) = false from rfl, show (Width.W64 == .W8) = false from rfl] at he
    all_goals
      obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
        encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 6) trivial m [] (pre_len_le _ _)
          (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e he
      refine ⟨by rw [hf]; rfl, by simp (config := {decide := true}) [ho, Row.withAsz, row, formRow,
        FormEncoding.sizeFor, form_encoding], by simp [hfl], wide, md, rm, b, x, tail, hm,
        by simp [hfl, Place.regBits, Dv.digit], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  · simp only [Dv.rowsOf, idivRows, isMem, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    subst hr
    cases w <;> simp only [show (Width.W8 == .W8) = true from rfl, show (Width.W16 == .W8) = false from rfl,
      show (Width.W32 == .W8) = false from rfl, show (Width.W64 == .W8) = false from rfl] at he
    all_goals
      obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
        encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 7) trivial m [] (pre_len_le _ _)
          (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e he
      refine ⟨by rw [hf]; rfl, by simp (config := {decide := true}) [ho, Row.withAsz, row, formRow,
        FormEncoding.sizeFor, form_encoding], by simp [hfl], wide, md, rm, b, x, tail, hm,
        by simp [hfl, Place.regBits, Dv.digit], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩


theorem interp_div_m [Labels] (aw w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.div (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      kOkU w (BitVec.ofInt w.bits i) st ∧ ∀ f, post (divKU w (kDvdU w st / (BitVec.ofInt w.bits i).toNat)
        (kDvdU w st % (BitVec.ofInt w.bits i).toNat) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    cases w <;>
    simp only [kOkU, kDvdU, divKU, divKsU] <;>
    split <;> rename_i h <;> simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h <;>
    first
    | exact ⟨fun H => by simp [Kraken.Effects.All] at H, fun H => (h.elim H.1.1 (· H.1.2)).elim⟩
    | (have hok := And.intro (fun e => h (.inl e)) (Classical.byContradiction fun e => h (.inr e))
       simp only [Kraken.Effects.All]
       exact ⟨fun H => ⟨hok, H⟩, fun H => H.2⟩)

theorem interp_idiv_m [Labels] (aw w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.idiv (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      kOkS w (BitVec.ofInt w.bits i) st ∧ ∀ f, post (divK w ((kDvdS w st).tdiv (BitVec.ofInt w.bits i).toInt)
        ((kDvdS w st).tmod (BitVec.ofInt w.bits i).toInt) st p.upper f) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    cases w <;>
    simp only [kOkS, kDvdS, divK, divKs] <;>
    split <;> rename_i h <;> simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h <;>
    first
    | exact ⟨fun H => by simp [Kraken.Effects.All] at H, fun H => (h.elim H.1.1 (· H.1.2)).elim⟩
    | (have hok := And.intro (fun e => h (.inl e)) (Classical.byContradiction fun e => h (.inr e))
       simp only [Kraken.Effects.All]
       exact ⟨fun H => ⟨hok, H⟩, fun H => H.2⟩)

theorem interp_dv_m [Labels] (d : Dv) (aw w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (d.op (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      d.kOk w (BitVec.ofInt w.bits i) st ∧ ∀ f, post (d.kpost w (BitVec.ofInt w.bits i) st p.upper f) := by
  cases d
  · exact interp_div_m aw w m st p dp hd post
  · exact interp_idiv_m aw w m st p dp hd post

/-- Kraken's `div m` and `idiv m` match Intel's spec at every width, for every memory operand in
scope, at either address size. -/
theorem dv_m_matches (d : Dv) {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (d.op (.mem m))) := by
  refine matches_of_memFaultAllA StatusFlags _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩)
    (by cases d <;> rfl)
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_dv_m d haw w m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ : ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e p.lower.toBitVec σ =
        ((Logical_Mem_Read seg ⟨64, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp⟩ (w.bits : Int)).run
          (resetStep σ)).bind fun r => (dvMemTail d w p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]
    cases w
    case W8 => exact DV_MEMb_step d σ _ e md rm hrm haw hasz _ _ hEA
    all_goals exact DV_MEMv_step d _ (by decide) σ _ e md rm hrm ho haw hasz _ _ hEA
  have h0 : σ.gpr 0 = s₀.regs.get64 .rax := hrel.gpr .rax
  have h2 : σ.gpr 2 = s₀.regs.get64 .rdx := hrel.gpr .rdx
  refine ⟨resetStep σ, w, seg, memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp, .Memory_Read,
    dvMemTail d w p.upper.toBitVec, fun v => d.kOk w (BitVec.ofInt w.bits v) s₀,
    fun v f => divStep w (d.q w (BitVec.ofInt w.bits v) σ) (d.r w (BitVec.ofInt w.bits v) σ) σ p.upper.toBitVec f,
    fun v f => d.kpost w (BitVec.ofInt w.bits v) s₀ p.upper f,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide, hstep, interp_dv_m d aw w m s₀ p dp (hd ▸ rfl),
    fun v _ => ⟨fun hQ P => ?_, fun hQ => ⟨?_, fun f => ?_⟩⟩⟩
  · rw [dvMemTail_run]; simp only [dvStepOut, (Dv.fault_iff d w _ σ s₀ h0 h2).mpr hQ, ↓reduceIte]; exact id
  · have hf : ¬ d.fault w (BitVec.ofInt w.bits v) σ := fun h => (Dv.fault_iff d w _ σ s₀ h0 h2).mp h hQ
    rw [dvMemTail_run]; simp only [dvStepOut, hf, ↓reduceIte]
    exact choose6_picks fun f => ((), divStep w _ _ σ p.upper.toBitVec f)
  · dsimp only
    rw [Dv.kpost_eq d w _ σ s₀ h0 h2]
    exact div_rel w _ _ s₀ σ p.upper p.lower f hinv hrel

theorem dv_placeable (d : Dv) (w : Width) (src : RegOrMem w) : Placeable (.regular .W64 w (d.op src)) :=
  placeable_of_one_row _ (row w (d.form w (isMem src)) [.ofRm src]) fun _ => by
    cases d <;> cases w <;> cases src <;> rfl

/-- Every `div`/`idiv` at 64-bit address size has `MatchesSDM` and `Placeable`. -/
theorem dv_proved (d : Dv) (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W64 w (d.op src)) ∧ Placeable (.regular .W64 w (d.op src)) := by
  refine ⟨?_, dv_placeable d w src⟩
  rcases src with r | m
  · exact dv_r_matches d w r
  · exact dv_m_matches d (.inr rfl) w m

/-- Every `div`/`idiv` at a 32-bit address size has `MatchesSDM` and `Placeable`: from a memory
operand in scope there (`memInScope32`), it has the row at 64 bits with a `67`, and otherwise none. -/
theorem dv32_proved (d : Dv) (w : Width) (src : RegOrMem w) :
    MatchesSDM (.regular .W32 w (d.op src)) ∧ Placeable (.regular .W32 w (d.op src)) := by
  have hrows : ∀ val, rows (.regular .W32 w (d.op src)) val = rows32 src.mem? (d.rowsOf w src) := fun _ => by
    cases d <;> rfl
  cases h : memInScope32 src.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases src with r | m
    · cases h
    · refine ⟨dv_m_matches d (.inl rfl) w m, ?_⟩
      cases d <;> exact placeable_of_one_row _ _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl

end KrakenSDM.Spec
