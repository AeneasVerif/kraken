module
public import KrakenSDM.Proofs.Push
public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.Pop
import all Kraken.Mem

open Kraken.X64

/-!
# Near branches: `jmp`, `call` and `ret`

Soundness and completeness of Kraken's near branches. Every near branch in the spec checks its
target with `Check_New_RIP` (#GP if it is not canonical); `SoundFor`'s user-space condition on
Kraken's next program counter (GAP-1) discharges it (`branch_run`, `BranchStep`). The spec's CET
tracking is off by `Inv.noCet` (GAP-5): `Is_End_Branch_run`, `Is_Shadow_Stack_run`.

- `jmp rel` (`EB cb`, `E9 cd`): a jump to the end of the instruction plus the operand's value.
- `call rel` (`E8 cd`): the spec checks the target before the push of `Next_IP` (`callNear_run`),
  which faults exactly where Kraken's store does (`Push_Stack_det`, `Push_Stack_fault`).
- `ret` (`C3`): both read the return address at `rsp` (the spec through the null `SS`, as `pop`),
  then move `rsp` up by 8 and jump (`MemBranchStep`).
- `jmp r` (`FF /4`), `call r` (`FF /2`): a jump to the register's value (`jmpNear_ind_run`); `call r`
  reads the register before the push, so `call rsp` jumps to the old `rsp`, as in Kraken.
- `jmp m` (`FF /4`), `call m` (`FF /2`): both read the target at the address computed with the old
  `rsp` (`BRANCH_MEMv_step`, `MemBranchStep`); `call m`'s push can then fault after the read.
-/

open KrakenSDM KrakenSDM.Spec
@[expose] public section
namespace KrakenSDM.Spec

theorem cet_bit (σ : St) (h : Inv σ) : CR4_Type.CET ⟨64, σ.cr4⟩ = Isa.bv 1 0 := by
  simp only [CR4_Type.CET, show ((23 : Int)) = ((23 : Nat) : Int) from rfl]
  exact (bit_eq_zero _ _).mpr h.noCet

/-- With CET off, end-branch tracking is not enabled. -/
theorem Is_End_Branch_run (σ : St) (h : Inv σ) (cpl : Int) :
    (Is_End_Branch_Enabled_And_Not_Suppressed cpl).run σ = .ok (false, σ) := by
  have hc := cet_bit σ h
  simp [Is_End_Branch_Enabled_And_Not_Suppressed, CR4, CR0, RFLAGS, hc, Isa.bv]

/-- With CET off, shadow stacks are not enabled. -/
theorem Is_Shadow_Stack_run (σ : St) (h : Inv σ) (cpl : Int) :
    (CET.Is_Shadow_Stack_Enabled cpl).run σ = .ok (false, σ) := by
  have hc := cet_bit σ h
  simp [CET.Is_Shadow_Stack_Enabled, CR4, CR0, RFLAGS, hc, Isa.bv]

/-- `Check_New_RIP` and `Branch_Near` to `t`, then `k`: `k` after a jump to `t`, or #GP if `t` is not
canonical, which cannot happen for a low `t`. -/
theorem branch_run {α} (σ : St) (h : Inv σ) (t : BitVec 64) (k : M α) :
    ∃ b, (Low t → b = true) ∧
      (do Check_New_RIP (← CS) ⟨64, t⟩; Branch_Near ⟨64, t⟩; k).run σ =
        if b then k.run { σ with rip := t, branchTaken := true } else .exc 13 := by
  obtain ⟨b, hb, hc⟩ := Is_Canonical_run σ h t
  refine ⟨b, hb, ?_⟩
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  simp only [run_bind, CS, run_get, run_pure, Outcome.bind, Check_New_RIP, hcs, ite_true, hc]
  cases b
  · rfl
  · simp only [Outcome.bind, Logic.not, Bool.not_true, Bool.false_eq_true, ite_false, run_pure, Branch_Near,
      run_bind, run_RIP_write, run_Branch_Taken_write]
    rfl

/-- The end of `Instr_JMP_NEAR` and `Instr_CALL_NEAR`: indirect-branch tracking, off without CET. -/
theorem endBranch_run (σ : St) (h : Inv σ) (ind nt : Bool) :
    (do if Logic.and ind (← Is_End_Branch_Enabled_And_Not_Suppressed (← CPL)) then
          if (Logic.or (IsaEq.eq (← IA32_CET (← CPL)).NO_TRACK_EN (Isa.bv 1 0x0)) (Logic.not nt)) then
            cet_Set_Tracker_Status (← CPL)
          else pure ()
        else pure ()).run σ = .ok ((), σ) := by
  simp only [run_bind, CPL, run_get, run_pure, Outcome.bind, Is_End_Branch_run σ h, Logic.and, Bool.and_false,
    Bool.false_eq_true, ite_false]

/-- One step of a branch from related states: Kraken proves `post` exactly when `Q` holds (its store
is mapped, or `True`) and `post k`; the spec faults unless `Q` holds and its canonicality check `b`
passes, which it does when Kraken's next program counter is low; otherwise the spec ends in `σ'`,
related to `k`. -/
structure BranchStep [Labels] (i : Instr) (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (Q : Prop) (b : Bool) (σ' : St) (k : MachineState),
    (Low k.pc.toBitVec → b = true) ∧
    (∀ post, (Kraken.run i s p).All post ↔ Q ∧ post k) ∧
    (¬ (Q ∧ b = true) → ∀ P, ¬ (Sdm.runAt e p.lower.toBitVec σ).All P) ∧
    (Q → b = true → (Sdm.runAt e p.lower.toBitVec σ).Det ((), σ') ∧ Inv σ' ∧ σ'.fixed = σ.fixed ∧ Rel k σ')

/-- `MatchesSDM` from a branch step at every setting. Soundness uses `SoundFor`'s user-space
condition for the spec's canonicality check (GAP-1). -/
theorem matches_of_branch (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → BranchStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk => ?_) (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨Q, b, σ', k, hb, hK, _, ht⟩ := (h p choice e he s σ hs).run
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨hQ, hlow, hk⟩ := (hK _).mp hk
    obtain ⟨hd, hi, hf, hr⟩ := ht hQ (hb hlow)
    exact (hd.all _).mpr ⟨hi, hf, k, hr, hk⟩
  · obtain ⟨Q, b, σ', k, _, hK, hf, ht⟩ := (h p choice e he s σ hs).run
    rw [Sdm.run_eq _ _ _ e he p σ hs.inv hs.placed hs.rel.pc] at hspec
    by_cases hQb : Q ∧ b = true
    · obtain ⟨hd, -, -, hr⟩ := ht hQb.1 hQb.2
      exact (hK post).mpr ⟨hQb.1, (hd.all _).mp hspec k hr⟩
    · exact absurd hspec (hf hQb _)

/-- A branch step that reads memory at `A` first (the return address, or an indirect target), as
`MemStep`, for the spec's step `run` (`Sdm.runAt`, or `Sdm.runAtA` at either address size): for each
value `v` Kraken loads, the step continues as a `BranchStep` with `Q v`, `b v`, `σ' v` and `k v`. -/
structure MemBranchStepG [Labels] (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr) (e : Enc)
    (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  intro ::
  run : ∃ (τ : St) (w : Width) (seg : Segment) (A : BitVec 64) (tail : Bits → M Unit)
      (Q : Int → Prop) (b : Int → Bool) (σ' : Int → St) (k : Int → MachineState),
    Inv τ ∧ Rel ⟨s, p.lower⟩ τ ∧ NullData seg ∧
    run e p.lower.toBitVec σ = ((Logical_Mem_Read seg ⟨64, A⟩ (w.bits : Int)).run τ).bind
      (fun r => (tail r.1).run r.2) ∧
    (∀ post, (Kraken.run i s p).All post ↔ ∃ v, Mem.loadInt s.dmem A w.bytes = some v ∧ Q v ∧ post (k v)) ∧
    ∀ v, Mem.loadInt s.dmem A w.bytes = some v →
      (Low (k v).pc.toBitVec → b v = true) ∧
      (¬ (Q v ∧ b v = true) → ∀ P, ¬ ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).All P) ∧
      (Q v → b v = true → ((tail ⟨w.bits, BitVec.ofInt w.bits v⟩).run τ).Det ((), σ' v) ∧
        Inv (σ' v) ∧ (σ' v).fixed = σ.fixed ∧ Rel (k v) (σ' v))

/-- `MemBranchStepG` on the spec's step for a 64-bit address size. -/
abbrev MemBranchStep [Labels] := MemBranchStepG Sdm.runAt

/-- `MemBranchStepG` on the spec's step for either address size (`Sdm.runAtA`). -/
abbrev MemBranchStepA [Labels] := MemBranchStepG Sdm.runAtA

theorem matches_of_mem_branchG (run : Enc → BitVec 64 → St → Outcome (Unit × St)) (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemBranchStepG run i e s p σ)
    (hrun : ∀ [Labels], RunsAs run i) : MatchesSDM i := by
  refine MatchesSDM.ofBase (fun _ p choice e he s σ post hs hk => ?_) (fun _ _ p choice e he s σ post hs hspec => ?_)
  · obtain ⟨τ, w, seg, A, tail, Q, b, σ', k, hτ, hτr, hseg, hrun', hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrun p choice e he σ hs.inv hs.placed hs.rel.pc]
    obtain ⟨v, hload, hQ, hlow, hk⟩ := (hK _).mp hk
    have hread := Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A .Memory_Read rfl v hload
    obtain ⟨hb, -, ht⟩ := ht v hload
    obtain ⟨hd, hi, hf, hr⟩ := ht hQ (hb hlow)
    rw [hrun', hread.bind]
    exact (hd.all _).mpr ⟨hi, hf, k v, hr, hk⟩
  · obtain ⟨τ, w, seg, A, tail, Q, b, σ', k, hτ, hτr, hseg, hrun', hK, ht⟩ := (h p choice e he s σ hs).run
    rw [hrun p choice e he σ hs.inv hs.placed hs.rel.pc, hrun', Outcome.All_bind] at hspec
    rw [hK]
    cases hload : Mem.loadInt s.dmem A w.bytes with
    | none => exact absurd hspec (Logical_Mem_Read_fault_w w _ τ hτ hτr seg hseg A .Memory_Read hload _)
    | some v =>
      rw [(Logical_Mem_Read_det_w w _ τ hτ hτr seg hseg A .Memory_Read rfl v hload).all] at hspec
      obtain ⟨-, hf, ht⟩ := ht v hload
      by_cases hQb : Q v ∧ b v = true
      · obtain ⟨hd, -, -, hr⟩ := ht hQb.1 hQb.2
        exact ⟨v, rfl, hQb.1, (hd.all _).mp hspec _ hr⟩
      · exact absurd hspec (hf hQb _)

theorem matches_of_mem_branch (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemBranchStep i e s p σ)
    (hi : i.addr64 = true := by addr64_tac) : MatchesSDM i :=
  matches_of_mem_branchG Sdm.runAt i h fun p choice e he σ hσ hp hrip => Sdm.run_eq i choice _ e he p σ hσ hp hrip hi

theorem matches_of_mem_branchA (i : Instr)
    (h : ∀ [Labels] (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.interp! p) = some e →
      ∀ s σ, Setting e s p σ → MemBranchStepA i e s p σ)
    (hi : i.legacy = true := by addr64_tac) : MatchesSDM i :=
  matches_of_mem_branchG Sdm.runAtA i h fun p choice e he σ hσ hp hrip => Sdm.run_eqA i choice _ e he p σ hσ hp hrip hi


-- `jmp` and `call` to a relative target

/-- The body of `JMP_RELBRb_1` and `JMP_RELBRd`: fetch a `size`-bit displacement, move `Next_IP` past
its `n` bytes, and jump. -/
def jmpRelForm (size n : Int) (d : Decode) : M Unit := do
  let operand_size := (64 : Int)
  let src := (Isa.Sign_Extend (← Mem_Fetch d.ip size) operand_size)
  if (Logic.not (Logic.not d.context.rex2_prefix_present)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write (d.ip + n)
  Instr_JMP_NEAR operand_size d.context src false false

theorem jmp_form_b : FormName.JMP_RELBRb_1.run = jmpRelForm 8 1 := rfl
theorem jmp_form_d : FormName.JMP_RELBRd.run = jmpRelForm 32 4 := rfl

/-- `jmpRelForm` with the displacement `x` fetched: a jump to `Next_IP + x`, or #GP if that is not
canonical. -/
theorem jmpRelForm_run (σ : St) (h : Inv σ) (d : Decode) (size n : Int) (ip : BitVec 64) (w : Nat)
    (x : BitVec w) (hip : d.ip = ⟨64, ip⟩) (hfetch : (Mem_Fetch d.ip size).run σ = .ok (⟨w, x⟩, σ))
    (hrex2 : d.context.rex2_prefix_present = false) (hlock : d.context.lock_prefix_present = false) :
    let nip := ip + BitVec.ofInt 64 n
    let t := nip + x.signExtend 64
    ∃ b, (Low t → b = true) ∧
      (jmpRelForm size n d).run σ =
        if b then .ok ((), { σ with nextIp := nip, rip := t, branchTaken := true }) else .exc 13 := by
  intro nip t
  have h' : Inv { σ with nextIp := nip } := h.congr rfl rfl
  obtain ⟨b, hb, hc⟩ := branch_run { σ with nextIp := nip } h' (nip + x.signExtend 64)
    (do if Logic.and false (← Is_End_Branch_Enabled_And_Not_Suppressed (← CPL)) then
          if (Logic.or (IsaEq.eq (← IA32_CET (← CPL)).NO_TRACK_EN (Isa.bv 1 0x0)) (Logic.not false)) then
            cet_Set_Tracker_Status (← CPL)
          else pure ()
        else pure ())
  refine ⟨b, hb, ?_⟩
  rw [hip] at hfetch
  simp only [jmpRelForm, run_bind, hip, hfetch, Outcome.bind, hrex2, hlock, Logic.not, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ite_false, cond_LockPrefix_run]
  have hn : ({ w := 64, v := ip } : Bits) + n = ⟨64, nip⟩ := rfl
  have hx : Isa.Sign_Extend (Isa.Sign_Extend ⟨w, x⟩ 64) 64 = ⟨64, x.signExtend 64⟩ := by
    simp [Isa.Sign_Extend]
  have hin : In_64Bit_Mode.run { σ with nextIp := nip } = .ok (true, { σ with nextIp := nip }) :=
    In64 { σ with nextIp := nip } h.longMode.2 h.cs64
  rw [hn, run_Next_IP_write]
  simp only [Instr_JMP_NEAR, Outcome.bind, run_bind, run_Next_IP, hx, Relative_Branch_Wrap, hin, run_pure,
    Bits.add_mk, Logic.or, Bool.true_or, ite_true, Bool.false_eq_true, ite_false]
  refine Eq.trans ?_ (hc.trans ?_)
  · simp only [run_bind]; rfl
  cases b
  · rfl
  · exact endBranch_run { σ with nextIp := nip, rip := t, branchTaken := true } (h.congr rfl rfl) false false


/-- What `encode` gives for `jmp rel` (`call rel` with `call`): `EB cb` if it fits (not for `call`)
and `E9 cd` (`E8 cd`), with `rel` the value of the operand. -/
theorem encode_branch_rel (call : Bool) (i : Instr) (c : ConstExpr) (choice : Nat) (val : Val) (e : Enc)
    (hi : rows i val = branchRows val call (.rel c)) (he : encode i choice val = some e) :
    ∃ rel, val c = rel ∧
      ((call = false ∧ fitsSigned 8 rel.toInt ∧ e.form = .JMP_RELBRb_1 ∧ e.ipOffset = 1 ∧
          e.bytes = 0xEB :: leBytes 1 (rel.toInt % 256).toNat) ∨
       (fitsSigned 32 rel.toInt ∧ e.form = (if call then .CALL_NEAR_RELBRd else .JMP_RELBRd) ∧ e.ipOffset = 1 ∧
          e.bytes = (if call then 0xE8 else 0xE9) :: leBytes 4 (rel.toInt % 2 ^ 32).toNat)) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hi] at hr
  simp only [branchRows] at hr
  generalize hv : val c = rel
  simp only [hv] at hr
  refine ⟨rel, rfl, ?_⟩
  simp only [List.mem_append] at hr
  rcases hr with hr | hr
  · split at hr
    · rename_i hc
      simp only [List.mem_singleton] at hr
      subst hr
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm
      subst hm
      exact Or.inl ⟨hc.1, hc.2, rfl, rfl, rfl⟩
    · simp at hr
  · split at hr
    · rename_i hc
      simp only [List.mem_singleton] at hr
      subst hr
      cases call <;>
      simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
        form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
      subst hm <;> exact Or.inr ⟨hc, rfl, rfl, rfl⟩
    · simp at hr


/-- The spec's step for a `jmp rel` encoding whose displacement `x`, fetched at offset `k`,
sign-extends to the offset `a - p.upper`: a jump to `a`, or #GP. -/
theorem jmp_run_of (e : Enc) (p : Std.Rco Int64) (σ : St) (a : Int64) (hinv : Inv σ) (size n : Int) (k w : Nat)
    (x : BitVec w) (hform : e.form.run = jmpRelForm size n) (hk : e.ipOffset = k)
    (hfetch : (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ size).run (resetStep σ) =
      .ok (⟨w, x⟩, resetStep σ))
    (hx : x.signExtend 64 = (a - p.upper).toBitVec)
    (hnip : p.lower.toBitVec + BitVec.ofNat 64 k + BitVec.ofInt 64 n = p.upper.toBitVec) :
    ∃ b, (Low a.toBitVec → b = true) ∧
      Sdm.runAt e p.lower.toBitVec σ = if b then .ok ((), jccTaken σ p a) else .exc 13 := by
  obtain ⟨b, hb, hj⟩ := jmpRelForm_run (resetStep σ) (Inv_resetStep σ hinv) (e.decode p.lower.toBitVec σ.ds) size n
    (p.lower.toBitVec + BitVec.ofNat 64 k) w x (by simp [Enc.decode, hk])
    (by rw [show (e.decode p.lower.toBitVec σ.ds).ip = ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ by
      simp [Enc.decode, hk]]; exact hfetch) rfl rfl
  have ht : p.upper.toBitVec + x.signExtend 64 = a.toBitVec := by
    rw [hx, Int64.toBitVec_sub]; bv_omega
  rw [hnip, ht] at hb hj
  refine ⟨b, hb, ?_⟩
  simp only [Sdm.runAt, step, hform, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hj]
  cases b
  · rfl
  · simp only [ite_true, Outcome.bind, run_Branch_Taken, ite_true]; rfl

/-- Kraken's `jmp` to a relative target: the constant's value from the end of the instruction. -/
theorem interp_jmp_rel [Labels] (w : Width) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.jmp (.rel c))) st p).All post ↔
      post ⟨st, p.upper + v⟩ := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All]
  simp [Kraken.Effects.All]

/-- `jmp rel`'s step in the spec, for any encoding: a jump to `p.upper + v`, `v` the operand's
value, or #GP if that is not canonical. -/
theorem jmp_rel_step [Labels] (w : Width) (c : ConstExpr) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (.jmp (.rel c))) choice (·.interp! p) = some e) (s : MachineData) (σ : St)
    (hs : Setting e s p σ) :
    ∃ v b, c.interp! p = v ∧ (Low (p.upper + v).toBitVec → b = true) ∧
      Sdm.runAt e p.lower.toBitVec σ = if b then .ok ((), jccTaken σ p (p.upper + v)) else .exc 13 := by
  obtain ⟨hinv, hrel, hplaced⟩ := id hs
  obtain ⟨rel, hv, hcase⟩ := encode_branch_rel false _ c choice _ e rfl he
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hlen := hplaced.len
  have hsub : p.upper + rel - p.upper = rel := by
    apply Int64.toBitVec_inj.mp; simp only [Int64.toBitVec_sub, Int64.toBitVec_add]; bv_omega
  rcases hcase with ⟨-, hfit, hform, hip, hbytes⟩ | ⟨hfit, hform, hip, hbytes⟩
  · have hf := fetch_placed e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrip 1 8
      (by rw [hbytes]; simp [leBytes]) (by decide)
    have htake : (e.bytes.drop 1).take ((8 : Int) / 8).toNat = leBytes 1 (rel.toInt % 256).toNat := by
      rw [hbytes]; simp [leBytes]
    rw [htake, foldr_leBytes1] at hf
    have hs8 := sext 8 (by decide) (by decide) rel hfit
    simp only [show ((2 : Int) ^ 8) = 256 from rfl, show (2 : Nat) ^ 8 = 256 from rfl] at hs8
    obtain ⟨b, hb, hrun⟩ := jmp_run_of e p σ (p.upper + rel) hinv 8 1 1 8 _ (by rw [hform]; exact jmp_form_b)
      hip hf (by rw [hsub]; exact hs8)
      (by rw [hlen, hbytes]; simp [leBytes]; bv_omega)
    exact ⟨rel, b, hv, hb, hrun⟩
  · have hf := fetch_placed e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrip 1 32
      (by rw [hbytes]; simp [leBytes]) (by decide)
    have htake : (e.bytes.drop 1).take ((32 : Int) / 8).toNat = leBytes 4 (rel.toInt % 2 ^ 32).toNat := by
      rw [hbytes]
      exact List.take_of_length_le (by simp [leBytes])
    rw [htake, foldr_leBytes4] at hf
    have hs32 := sext 32 (by decide) (by decide) rel hfit
    obtain ⟨b, hb, hrun⟩ := jmp_run_of e p σ (p.upper + rel) hinv 32 4 1 32 _ (by rw [hform]; exact jmp_form_d)
      hip hf (by rw [hsub]; exact hs32)
      (by rw [hlen, hbytes]; simp [leBytes]; bv_omega)
    exact ⟨rel, b, hv, hb, hrun⟩

theorem jmp_rel_matches (w : Width) (c : ConstExpr) : MatchesSDM (.regular .W64 w (.jmp (.rel c))) :=
  matches_of_branch _ fun p choice e he s σ hs => by
    obtain ⟨v, b, hv, hb, hrun⟩ := jmp_rel_step w c p choice e he s σ hs
    have hok := jccTaken_ok σ s p (p.upper + v) hs.inv hs.rel
    refine ⟨True, b, jccTaken σ p (p.upper + v), ⟨s, p.upper + v⟩, hb, fun post => ?_, fun hn P => ?_,
      fun _ hb' => ?_⟩
    · rw [interp_jmp_rel (hv := hv)]; simp
    · have hb' : b = false := by cases b <;> simp_all
      rw [hrun, hb']; simp [Outcome.All]
    · rw [hrun, hb']; exact ⟨rfl, hok.1, rfl, hok.2⟩

/-- `jmp rel` and `call rel` are placeable with their `rel32` form, 5 bytes. -/
theorem branch_rel_placeable (call : Bool) (i : Instr) (c : ConstExpr)
    (hrows : ∀ val, rows i val = branchRows val call (.rel c))
    (hok : ∀ val, (i.inScope && i.isEncodable val) = true → (RelRegOrMem.rel c).ok val = true) : Placeable i := by
  refine ⟨5, ?_⟩
  intro _ lower hp
  generalize hv : (fun c : ConstExpr => c.interp! ⟨lower, lower + Int64.ofNat 5⟩) = val at hp ⊢
  have hp := hok val hp
  simp only [RelRegOrMem.ok] at hp
  generalize hr : val c = rel
  simp only [hr] at hp
  let r : Row := row0 (if call then .CALL_NEAR_RELBRd else .JMP_RELBRd) [.imm (leBytes 4 (rel.toInt % 2 ^ 32).toNat)]
  have hrow : r ∈ rows i val := by
    simp [hrows, branchRows, hr, hp, r]
  obtain ⟨e, he, he', hlen⟩ :
      ∃ e, r.encode val false = some e ∧ r.encode val true = some e ∧ e.bytes.length = 5 := by
    cases call <;>
      exact ⟨_, rfl, rfl, by simp [r, leBytes, row0, formRow, FormName.opcodeBytes, FormName.digits,
        FormEncoding.sizeFor, form_encoding, escOf]⟩
  have hmem : e ∈ encodings i val := by
    simp only [encodings, List.mem_flatMap]
    exact ⟨r, hrow, by simp [Row.encodings, he, he']⟩
  obtain ⟨c, hc⟩ := encode_of_mem hmem
  exact ⟨c, e, hc, hlen⟩

theorem jmp_rel_placeable (w : Width) (c : ConstExpr) : Placeable (.regular .W64 w (.jmp (.rel c))) :=
  branch_rel_placeable false _ c (fun _ => rfl) fun val h => by
    rw [show (Instr.regular .W64 w (.jmp (.rel c))).inScope = (RelRegOrMem.rel c).inScope from rfl,
      show (Instr.regular .W64 w (.jmp (.rel c))).isEncodable val = (RelRegOrMem.rel c).ok val from rfl,
      Bool.and_eq_true] at h
    exact h.2

theorem call_rel_placeable (w : Width) (c : ConstExpr) : Placeable (.regular .W64 w (.call (.rel c))) :=
  branch_rel_placeable true _ c (fun _ => rfl) fun val h => by
    rw [show (Instr.regular .W64 w (.call (.rel c))).inScope = (RelRegOrMem.rel c).inScope from rfl,
      show (Instr.regular .W64 w (.call (.rel c))).isEncodable val = (RelRegOrMem.rel c).ok val from rfl,
      Bool.and_eq_true] at h
    exact h.2

-- `call` to a relative target

/-- The state after a `call` from `τ` to `t`: `Next_IP` pushed, `rsp` moved down, and the jump. -/
def callPost (τ : St) (t : BitVec 64) : St :=
  { τ with mem := τ.mem.storeBytes (τ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) (wbytes 8 τ.nextIp),
           gpr := update τ.gpr Reg64.rsp.fin (τ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8),
           rip := t, branchTaken := true }

/-- `Instr_CALL_NEAR` at 64 bits to `t`, without CET: #GP if `t` is not canonical (checked before
the push), else the push of `Next_IP`, which faults unless its 8 bytes are mapped, and the jump. -/
theorem callNear_run (τ : St) (h : Inv τ) (hlow : ∀ a, a ∈ τ.mem → Low a) (ctx : Instruction_Context)
    (src : Bits) (rel ind nt : Bool) (t : BitVec 64)
    (hr : rel = true → (⟨64, τ.nextIp⟩ : Bits) + Isa.Sign_Extend src 64 = ⟨64, t⟩)
    (hz : rel = false → Isa.Zero_Extend src 64 = ⟨64, t⟩) :
    ∃ b, (Low t → b = true) ∧
      (b = true → ∀ i, Mem.loadInt τ.mem (τ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i →
        ((Instr_CALL_NEAR 64 ctx src rel ind nt).run τ).Det ((), callPost τ t)) ∧
      (¬ (b = true ∧ ∃ i, Mem.loadInt τ.mem (τ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i) →
        ∀ P, ¬ ((Instr_CALL_NEAR 64 ctx src rel ind nt).run τ).All P) := by
  obtain ⟨b, hb, hc⟩ := Is_Canonical_run τ h t
  refine ⟨b, hb, ?_⟩
  have hcs : (Is_64Bit_Code_Segment τ.cs).run τ = .ok (true, τ) := In64 τ h.longMode.2 h.cs64
  have hin : In_64Bit_Mode.run τ = .ok (true, τ) := In64 τ h.longMode.2 h.cs64
  have hss := Is_Shadow_Stack_run τ h
  have hgp : (Report_General_Protection_Exception (Isa.Zero 32) : M Unit).run τ = .exc 13 := rfl
  have hpush := fun i hl => Push_Stack_det_w .W64 trivial τ h hlow (τ.gpr Reg64.rsp.fin) i hl τ.nextIp
  have hpf := fun hl => Push_Stack_fault_w .W64 trivial τ h (τ.gpr Reg64.rsp.fin) hl τ.nextIp
  cases rel
  case' false =>
    simp only [Instr_CALL_NEAR, run_bind, run_pure, Outcome.bind, hz rfl, CPL, run_get, hss, Logic.and, Bool.false_and,
      Logic.not, Bool.not_false, ite_true, CS, Check_New_RIP, hcs, hc, Bool.false_eq_true, ite_false]
  case' true =>
    simp only [Instr_CALL_NEAR, run_bind, run_pure, Outcome.bind, Relative_Branch_Wrap, run_Next_IP, hin, Logic.or,
      Bool.true_or, ite_true, hr rfl, CPL, run_get, hss, Logic.and, Bool.false_and,
      Logic.not, Bool.not_false, CS, Check_New_RIP, hcs, hc, Bool.false_eq_true, ite_false]
  all_goals
    cases b
    · refine ⟨fun h => absurd h Bool.false_ne_true, fun _ P => ?_⟩
      simp only [Bool.not_false, ite_true, hgp, Outcome.bind]; simp [Outcome.All]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, run_pure, Outcome.bind, SS, RSP, gprRead,
        run_Next_IP, slice_full64]
      refine ⟨fun _ i hl => ?_, fun hn P => ?_⟩
      · refine (hpush i hl).bind_det ?_
        simp only [RSP_write_run, Outcome.bind, Branch_Near, run_bind, run_RIP_write, run_Branch_Taken_write]
        refine Outcome.det_of_eq ?_
        erw [Is_End_Branch_run (callPost τ t) (h.congr rfl rfl)]
        simp only [Outcome.bind, Bool.and_false, Bool.false_eq_true, ite_false, run_pure]
      · cases hl : Mem.loadInt τ.mem (τ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 with
        | some i => exact absurd ⟨trivial, i, hl⟩ hn
        | none =>
          simp only [run_bind, run_get, run_pure, Outcome.bind, Outcome.All_bind]
          exact hpf hl _


/-- The body of `CALL_NEAR_RELBRd`: fetch a 32-bit displacement, move `Next_IP` past it, and call. -/
def callRelForm (d : Decode) : M Unit := do
  let operand_size := (64 : Int)
  let src := (Isa.Sign_Extend (← Mem_Fetch d.ip 32) operand_size)
  if (Logic.not (Logic.not d.context.rex2_prefix_present)) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  Next_IP_write (d.ip + (4 : Int))
  Instr_CALL_NEAR operand_size d.context src true false false

theorem call_form : FormName.CALL_NEAR_RELBRd.run = callRelForm := rfl

/-- The spec's step for `call rel`, whose displacement `x` sign-extends to `a - p.upper`: #GP if `a`
is not canonical, else a fault unless the 8 bytes below `rsp` are mapped, else the call. -/
theorem call_run_of (e : Enc) (p : Std.Rco Int64) (σ : St) (a : Int64) (hinv : Inv σ)
    (hlow : ∀ x, x ∈ σ.mem → Low x) (k w : Nat) (x : BitVec w) (hform : e.form.run = callRelForm)
    (hk : e.ipOffset = k)
    (hfetch : (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ 32).run (resetStep σ) =
      .ok (⟨w, x⟩, resetStep σ))
    (hx : x.signExtend 64 = (a - p.upper).toBitVec)
    (hnip : p.lower.toBitVec + BitVec.ofNat 64 k + BitVec.ofInt 64 4 = p.upper.toBitVec) :
    ∃ b, (Low a.toBitVec → b = true) ∧
      (b = true → ∀ i, Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i →
        (Sdm.runAt e p.lower.toBitVec σ).Det ((), callPost (popStart σ p.upper.toBitVec) a.toBitVec)) ∧
      (¬ (b = true ∧ ∃ i, Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i) →
        ∀ P, ¬ (Sdm.runAt e p.lower.toBitVec σ).All P) := by
  have hd : (e.decode p.lower.toBitVec σ.ds).ip = ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ := by
    simp [Enc.decode, hk]
  have hsx : Isa.Sign_Extend (Isa.Sign_Extend ⟨w, x⟩ 64) 64 = ⟨64, x.signExtend 64⟩ := by
    simp [Isa.Sign_Extend]
  have ht : p.upper.toBitVec + x.signExtend 64 = a.toBitVec := by
    rw [hx, Int64.toBitVec_sub]; bv_omega
  obtain ⟨b, hb, hdet, hf⟩ := callNear_run (popStart σ p.upper.toBitVec) (popStart_inv σ _ hinv) hlow
    (e.decode p.lower.toBitVec σ.ds).context (Isa.Sign_Extend ⟨w, x⟩ 64) true false false a.toBitVec
    (fun _ => by rw [hsx, Bits.add_mk, ← ht]; rfl) (fun h => absurd h (by decide))
  refine ⟨b, hb, ?_⟩
  have hrun : Sdm.runAt e p.lower.toBitVec σ =
      ((Instr_CALL_NEAR 64 (e.decode p.lower.toBitVec σ.ds).context (Isa.Sign_Extend ⟨w, x⟩ 64) true false
        false).run (popStart σ p.upper.toBitVec)).bind fun r =>
          (do unless (← Branch_Taken) do RIP_write (← Next_IP)).run r.2 := by
    simp only [Sdm.runAt, step, hform, callRelForm, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hd, hfetch]
    have hrex2 : (e.decode p.lower.toBitVec σ.ds).context.rex2_prefix_present = false := rfl
    have hlock : (e.decode p.lower.toBitVec σ.ds).context.lock_prefix_present = false := rfl
    have hn : ({ w := 64, v := p.lower.toBitVec + BitVec.ofNat 64 k } : Bits) + (4 : Int) =
        ⟨64, p.upper.toBitVec⟩ := by rw [← hnip]; rfl
    simp only [Outcome.bind, hrex2, Logic.not, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
      run_bind, cond_LockPrefix_run, hlock, hn, run_Next_IP_write]
    rfl
  refine ⟨fun hb' i hl => ?_, fun hn P => ?_⟩
  · rw [hrun]
    exact (hdet hb' i hl).bind_det (Outcome.det_of_eq rfl)
  · rw [hrun, Outcome.All_bind]
    exact hf hn _

/-- Kraken's `call` to a relative target: the store of the return address below `rsp` must succeed. -/
theorem interp_call_rel [Labels] (w : Width) (c : ConstExpr) (st : MachineData) (p : Std.Rco Int64)
    {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.call (.rel c))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = some j) ∧
        post (pushK .W64 p.upper.toBitVec st (p.upper + v)) := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All]
  simp only [Int64.ofBitVec_toBitVec]
  exact push_store_all .W64 p.upper.toBitVec st (p.upper + c.interp! p) post

theorem call_rel_matches (w : Width) (c : ConstExpr) : MatchesSDM (.regular .W64 w (.call (.rel c))) :=
  matches_of_branch _ fun p choice e he s σ hs => by
    obtain ⟨hinv, hrel, hplaced⟩ := id hs
    obtain ⟨rel, hv, hcase⟩ := encode_branch_rel true _ c choice _ e rfl he
    rcases hcase with ⟨h, -⟩ | ⟨hfit, hform, hip, hbytes⟩
    · exact absurd h (by decide)
    simp only [ite_true] at hform hbytes
    have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
    have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
    have hlen := hplaced.len
    have hsub : p.upper + rel - p.upper = rel := by
      apply Int64.toBitVec_inj.mp; simp only [Int64.toBitVec_sub, Int64.toBitVec_add]; bv_omega
    have hf := fetch_placed e p (resetStep σ) (Inv_resetStep σ hinv) hp' hrip 1 32
      (by rw [hbytes]; simp [leBytes]) (by decide)
    have htake : (e.bytes.drop 1).take ((32 : Int) / 8).toNat = leBytes 4 (rel.toInt % 2 ^ 32).toNat := by
      rw [hbytes]
      exact List.take_of_length_le (by simp [leBytes])
    rw [htake, foldr_leBytes4] at hf
    have hs32 := sext 32 (by decide) (by decide) rel hfit
    have hlow : ∀ x, x ∈ σ.mem → Low x := hrel.mem ▸ hrel.memLow
    have hrsp : σ.gpr Reg64.rsp.fin = s.regs.get64 .rsp := hrel.gpr .rsp
    obtain ⟨b, hb, hdet, hflt⟩ := call_run_of e p σ (p.upper + rel) hinv hlow 1 32 _
      (by rw [hform]; exact call_form) hip hf (by rw [hsub]; exact hs32)
      (by rw [hlen, hbytes]; simp [leBytes]; bv_omega)
    rw [hrsp, hrel.mem] at hdet hflt
    refine ⟨∃ j, Mem.loadInt s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = some j, b,
      callPost (popStart σ p.upper.toBitVec) (p.upper + rel).toBitVec,
      pushK .W64 p.upper.toBitVec s (p.upper + rel), hb, fun post => ?_, fun hn P => hflt (fun h => hn ⟨h.2, h.1⟩) P,
      fun ⟨j, hj⟩ hb' => ?_⟩
    · rw [interp_call_rel (hv := hv)] <;> exact Iff.rfl
    · have hr := push_rel .W64 p.upper.toBitVec s σ (p.upper + rel) p.lower hinv hrel j hj
      exact ⟨hdet hb' j hj, hinv.congr rfl rfl, rfl, { hr.2 with pc := rfl }⟩

-- `ret`

/-- `Pop_Stack` at 64 bits from `RSP`: a read through the null `SS` at `rsp`, and `rsp + 8`. -/
theorem Pop_Stack64_run (τ : St) (h : Inv τ) :
    (Pop_Stack τ.ss ⟨64, τ.gpr Reg64.rsp.fin⟩ 64 64).run τ =
      ((Logical_Mem_Read (Null_Segment τ.ss) ⟨64, τ.gpr Reg64.rsp.fin⟩ 64).run τ).bind fun r =>
        .ok ((r.1, ⟨64, τ.gpr Reg64.rsp.fin + 8⟩), r.2) := by
  have h64 := In64 τ h.longMode.2 h.cs64
  have hstk : τ.ss.is_stack = true := h.dataSegs.2.2
  simp only [Pop_Stack, Stack_Address_Size, run_bind, run_pure, hstk, Isa.assert, ite_true]
  have hp : ((liftM (pure ()) : M Unit).run τ) = .ok ((), τ) := run_lift_ok τ ()
  have hz : ∀ x : Bits, x.w = 64 → Isa.Zero_Extend (Sliceable.slice x (0 : Int) (64 : Int)) (64 : Int) = x := by
    rintro ⟨_, x⟩ rfl; simp [Isa.Zero_Extend, Sliceable.slice_mk]
  simp (config := {decide := true}) only [IsaEq.eq_decide, ite_true, hp, Outcome.bind, h64, Isa.div,
    run_lift_ok, ite_false]
  rw [hz _ rfl, hz _ rfl]
  rfl

/-- Kraken's `ret`: the load at `rsp` must succeed; then `rsp` moves up and control goes to the
loaded address. -/
theorem interp_ret [Labels] (w : Width) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w .ret) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (st.regs.get64 .rsp) 8 = some i ∧
      post ⟨{ st with regs := st.regs.set64 .rsp (st.regs.get64 .rsp + 8) }, .ofBitVec (BitVec.ofInt 64 i)⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.load_eq, Kraken.Effects.All]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (st.regs.get64 .rsp) 8 with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Kraken.Effects.All, Option.some.injEq, exists_eq_left']

/-- `Instr_RET_NEAR` at 64 bits once the return address `r` is read, `rsp` the old `RSP`. -/
def retBody (rsp : BitVec 64) (r : Bits) : M Unit := do
  if (← CET.Is_Shadow_Stack_Enabled (← CPL)) then
    SSP_write (← cet_Check_Return_RIP 64 (Isa.setSlice (Isa.Zero 64) 0 64 r))
  else
    pure ()
  Check_New_RIP (← CS) (Isa.setSlice (Isa.Zero 64) 0 64 r)
  Branch_Near (Isa.setSlice (Isa.Zero 64) 0 64 r)
  RSP_write (Isa.setSlice (← RSP) 0 64 ((Sliceable.slice (⟨64, rsp + 8⟩ : Bits) 0 64) + Isa.Zero_Extend (Isa.Zero 16) 64))

/-- What `ret` does once the return address is read. -/
def retTail (rsp : BitVec 64) (r : Bits) : M Unit := do
  retBody rsp r
  unless (← Branch_Taken) do RIP_write (← Next_IP)

theorem ret_step (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hform : e.form = .RET_NEAR)
    (ho : e.operandSize = 64) :
    Sdm.runAt e pc σ =
      ((Logical_Mem_Read (Null_Segment σ.ss) ⟨64, σ.gpr Reg64.rsp.fin⟩ 64).run
        (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))).bind fun r =>
          (retTail (σ.gpr Reg64.rsp.fin) r.1).run r.2 := by
  have hos : (e.decode pc σ.ds).operand_size = 64 := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hsas : (e.decode pc σ.ds).stack_address_size = 64 := rfl
  simp only [Sdm.runAt, hform, FormName.run_RET_NEAR, step, Form.RET_NEAR, hos, hip, hsas]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run, hlock,
    Bool.false_eq_true, ite_false, run_Next_IP_write]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0, nextIp := pc + BitVec.ofNat 64 e.ipOffset } : St) =
    popStart σ (pc + BitVec.ofNat 64 e.ipOffset) from rfl]
  simp only [Instr_RET_NEAR, run_bind, SS, RSP, gprRead, run_get, run_pure, Outcome.bind]
  erw [Pop_Stack64_run _ (popStart_inv σ _ h)]
  simp only [Outcome.bind_assoc, Outcome.bind_ok]
  congr 1
  funext r
  simp only [retTail, retBody, run_bind, Outcome.bind_assoc, RSP, gprRead]
  rfl

/-- The state after `ret` from `τ` to `t`: `rsp` up by 8, and the jump. -/
def retPost (τ : St) (t : BitVec 64) : St :=
  { τ with gpr := update τ.gpr Reg64.rsp.fin (τ.gpr Reg64.rsp.fin + 8), rip := t, branchTaken := true }

theorem retTail_run (τ : St) (h : Inv τ) (x : BitVec 64) :
    ∃ b, (Low x → b = true) ∧
      (retTail (τ.gpr Reg64.rsp.fin) ⟨64, x⟩).run τ = if b then .ok ((), retPost τ x) else .exc 13 := by
  have hzs : Isa.setSlice (Isa.Zero 64) 0 64 ⟨64, x⟩ = ⟨64, x⟩ := setSlice_full 0 x
  have hadd : ∀ a : BitVec 64, (⟨64, a⟩ : Bits) + Isa.Zero_Extend (Isa.Zero 16) 64 = ⟨64, a⟩ := by
    intro a; simp [Isa.Zero_Extend, Isa.Zero]
  obtain ⟨b, hb, hc⟩ := branch_run τ h x
    (do RSP_write (Isa.setSlice (← RSP) 0 64 ((Sliceable.slice (⟨64, τ.gpr Reg64.rsp.fin + 8⟩ : Bits) 0 64) +
          Isa.Zero_Extend (Isa.Zero 16) 64))
        unless (← Branch_Taken) do RIP_write (← Next_IP))
  refine ⟨b, hb, ?_⟩
  simp only [retTail, retBody, run_bind, CPL, run_get, run_pure, Outcome.bind, Is_Shadow_Stack_run τ h,
    Bool.false_eq_true, ite_false, hzs]
  refine Eq.trans ?_ (hc.trans ?_)
  · simp only [run_bind, Outcome.bind_assoc]
  cases b
  · rfl
  · simp only [ite_true, run_bind, RSP, gprRead, run_get, run_pure, Outcome.bind, slice_full64, hadd, setSlice_full,
      RSP_write_run, run_Branch_Taken]
    rfl

/-- What `encode` gives for `ret`: `C3`. -/
theorem encode_ret (w : Width) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w .ret) choice val = some e) :
    e.form = .RET_NEAR ∧ e.operandSize = 64 ∧ e.bytes.length = e.ipOffset := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, List.mem_singleton] at hr
  subst hr
  simp [Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    form_encoding, escOf, Fields.finish, Fields.rex?] at hm
  subst hm
  simp (config := {decide := true})

/-- Kraken's `ret` matches Intel's spec (`C3`): both read the return address at `rsp`, move `rsp`
up by 8 and jump; the spec's #GP on a non-canonical return address is ruled out by `SoundFor`'s
user-space condition (GAP-1). -/
theorem ret_matches (w : Width) : MatchesSDM (.regular .W64 w .ret) :=
  matches_of_mem_branch _ fun p choice e he s σ hs => by
    obtain ⟨hinv, hrel, hplaced⟩ := id hs
    obtain ⟨hform, ho, hlen⟩ := encode_ret w choice _ e he
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hrsp : σ.gpr Reg64.rsp.fin = s.regs.get64 .rsp := hrel.gpr .rsp
    have hτ : Inv (popStart σ p.upper.toBitVec) := popStart_inv σ _ hinv
    obtain ⟨b, hb⟩ := Classical.axiomOfChoice
      (fun v : Int => retTail_run (popStart σ p.upper.toBitVec) hτ (BitVec.ofInt 64 v))
    refine ⟨popStart σ p.upper.toBitVec, .W64, Null_Segment σ.ss, s.regs.get64 .rsp, retTail (σ.gpr Reg64.rsp.fin),
      fun _ => True, b, fun v => retPost (popStart σ p.upper.toBitVec) (BitVec.ofInt 64 v),
      fun v => ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, .ofBitVec (BitVec.ofInt 64 v)⟩,
      hτ, popStart_rel _ σ _ hrel, ⟨rfl, hinv.dataSegs.2.1⟩, ?_, fun post => ?_, fun v _ => ?_⟩
    · rw [ret_step σ hinv p.lower.toBitVec e hform ho, hu, ← hrsp]; rfl
    · rw [interp_ret]; simp
    · obtain ⟨hlow, hrun⟩ := hb v
      refine ⟨fun h => hlow (by simpa using h), fun hn P => ?_, fun _ hb' => ?_⟩
      · have hbf : b v = false := by cases hbv : b v <;> simp_all
        show ¬ ((retTail ((popStart σ p.upper.toBitVec).gpr Reg64.rsp.fin) ⟨64, BitVec.ofInt 64 v⟩).run
          (popStart σ p.upper.toBitVec)).All P
        rw [hrun, hbf]; simp [Outcome.All]
      · show ((retTail ((popStart σ p.upper.toBitVec).gpr Reg64.rsp.fin) ⟨64, BitVec.ofInt 64 v⟩).run
          (popStart σ p.upper.toBitVec)).Det _ ∧ _
        rw [hrun, hb']
        refine ⟨Outcome.det_of_eq rfl, hinv.congr rfl rfl, rfl, ?_⟩
        refine { hrel with gpr := fun r => ?_, pc := by simp [retPost] }
        simp only [retPost, popStart, resetStep, update_fin, Reg64s.get64_set64, hrel.gpr]

theorem ret_placeable (w : Width) : Placeable (.regular .W64 w .ret) :=
  placeable_of_noMem _ [row64 .W64 .RET_NEAR []] (fun _ => rfl) (by rows_noMem)

-- `jmp` and `call` through a register

/-- The end of a step after a taken branch: `Branch_Taken` is set, so nothing happens. -/
theorem stepTail_taken (σ : St) (h : σ.branchTaken = true) :
    (do unless (← Branch_Taken) do RIP_write (← Next_IP) : M Unit).run σ = .ok ((), σ) := by
  simp [run_Branch_Taken, h]

/-- `Instr_JMP_NEAR` at 64 bits, indirect, to `t`: #GP if `t` is not canonical, else the jump. -/
theorem jmpNear_ind_run (τ : St) (h : Inv τ) (ctx : Instruction_Context) (src : Bits) (nt : Bool) (t : BitVec 64)
    (hz : Isa.Zero_Extend src 64 = ⟨64, t⟩) :
    ∃ b, (Low t → b = true) ∧
      (Instr_JMP_NEAR 64 ctx src true nt).run τ =
        if b then .ok ((), { τ with rip := t, branchTaken := true }) else .exc 13 := by
  obtain ⟨b, hb, hc⟩ := branch_run τ h t
    (do if Logic.and true (← Is_End_Branch_Enabled_And_Not_Suppressed (← CPL)) then
          if (Logic.or (IsaEq.eq (← IA32_CET (← CPL)).NO_TRACK_EN (Isa.bv 1 0x0)) (Logic.not nt)) then
            cet_Set_Tracker_Status (← CPL)
          else pure ()
        else pure ())
  refine ⟨b, hb, ?_⟩
  simp only [Instr_JMP_NEAR, ite_true, run_bind, run_pure, Outcome.bind, hz]
  refine Eq.trans ?_ (hc.trans ?_)
  · simp only [run_bind]
  cases b
  · rfl
  · exact endBranch_run { τ with rip := t, branchTaken := true } (h.congr rfl rfl) true nt

/-- What `encode` gives for `jmp r` (`call r` with `call`): `FF /4` (`FF /2`). -/
theorem encode_branch_reg (call : Bool) (i : Instr) (d : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (hi : rows i val = branchRows val call (.reg (.low d .W64))) (he : encode i choice val = some e) :
    e.form = (if call then .CALL_NEAR_GPRv else .JMP_GPRv) ∧ e.operandSize = 64 ∧ e.bytes.length = e.ipOffset ∧
      e.fields.rexB = d.num / 8 ∧ e.fields.modrm = some (3, if call then 2 else 4, d.num % 8) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [hi] at hr
  simp only [branchRows, List.mem_singleton] at hr
  subst hr
  cases call <;>
  simp [Row.encode, row64, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    form_encoding, escOf, Place.ofRm, Place.apply, regNum, Fields.finish, Fields.rex?, List.foldlM] at hm <;>
  subst hm <;> simp (config := {decide := true}) <;> omega

theorem zext_full (x : BitVec 64) : Isa.Zero_Extend (⟨64, x⟩ : Bits) 64 = ⟨64, x⟩ := by
  simp [Isa.Zero_Extend]

/-- The spec's `jmp r` (`FF /4`): a jump to `r`'s value, or #GP. -/
theorem jmp_reg_step (d : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc) (hform : e.form = .JMP_GPRv)
    (hrm : e.fields.modrm = some (3, 4, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = 64) :
    ∃ b, (Low (σ.gpr d.fin) → b = true) ∧
      Sdm.runAt e pc σ = if b then .ok ((), { popStart σ (pc + BitVec.ofNat 64 e.ipOffset) with
        rip := σ.gpr d.fin, branchTaken := true }) else .exc 13 := by
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = 64 := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  obtain ⟨b, hb', hj⟩ := jmpNear_ind_run (popStart σ (pc + BitVec.ofNat 64 e.ipOffset)) (popStart_inv σ _ h)
    (e.decode pc σ.ds).context ⟨64, σ.gpr d.fin⟩ (e.decode pc σ.ds).context.no_track_prefix (σ.gpr d.fin)
    (zext_full _)
  refine ⟨b, hb', ?_⟩
  simp only [Sdm.runAt, hform, FormName.run_JMP_GPRv, step, Form.JMP_GPRv, hd, hos, hip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
    Read_GPR_run (resetStep σ) h.longMode.2 h.cs64]
  simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, slice_full64]
  simp only [run_bind, run_Next_IP_write, Outcome.bind]
  erw [hj]
  cases b
  · rfl
  · simp only [ite_true, Outcome.bind]
    exact stepTail_taken { popStart σ (pc + BitVec.ofNat 64 e.ipOffset) with
      rip := σ.gpr d.fin, branchTaken := true } rfl

theorem interp_branch_reg [Labels] (w : Width) (d : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.jmp (.reg (.low d .W64)))) st p).All post ↔
      post ⟨st, .ofBitVec (st.regs.get64 d)⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All, Reg64s.get_low,
    BitVec.setWidth_eq]

theorem jmp_reg_matches (w : Width) (d : Reg64) : MatchesSDM (.regular .W64 w (.jmp (.reg (.low d .W64)))) :=
  matches_of_branch _ fun p choice e he s σ hs => by
    obtain ⟨hinv, hrel, hplaced⟩ := id hs
    obtain ⟨hform, ho, hlen, hb, hrm⟩ := encode_branch_reg false _ d choice _ e rfl he
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    obtain ⟨b, hb', hrun⟩ := jmp_reg_step d σ hinv p.lower.toBitVec e hform hrm hb ho
    rw [hu] at hrun
    have hg : σ.gpr d.fin = s.regs.get64 d := hrel.gpr d
    refine ⟨True, b, { popStart σ p.upper.toBitVec with rip := σ.gpr d.fin, branchTaken := true },
      ⟨s, .ofBitVec (s.regs.get64 d)⟩, fun hl => hb' (by simpa [hg] using hl), fun post => ?_,
      fun hn P => ?_, fun _ hbt => ?_⟩
    · rw [interp_branch_reg w]; simp
    · have hbf : b = false := by cases b <;> simp_all
      rw [hrun, hbf]; simp [Outcome.All]
    · rw [hrun, hbt]
      exact ⟨Outcome.det_of_eq rfl, hinv.congr rfl rfl, rfl, { hrel with pc := by simp [hg] }⟩

/-- The spec's `call r` (`FF /2`): #GP unless `r`'s value is canonical, a fault unless the 8 bytes
below `rsp` are mapped, else the call. -/
theorem call_reg_step (d : Reg64) (σ : St) (h : Inv σ) (hlow : ∀ x, x ∈ σ.mem → Low x) (pc : BitVec 64)
    (e : Enc) (hform : e.form = .CALL_NEAR_GPRv)
    (hrm : e.fields.modrm = some (3, 2, d.num % 8)) (hb : e.fields.rexB = d.num / 8) (ho : e.operandSize = 64) :
    ∃ b, (Low (σ.gpr d.fin) → b = true) ∧
      (b = true → ∀ i, Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i →
        (Sdm.runAt e pc σ).Det ((), callPost (popStart σ (pc + BitVec.ofNat 64 e.ipOffset)) (σ.gpr d.fin))) ∧
      (¬ (b = true ∧ ∃ i, Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i) →
        ∀ P, ¬ (Sdm.runAt e pc σ).All P) := by
  have hd : (e.decode pc σ.ds).context.rex_b4 ++ (e.decode pc σ.ds).context.rex_b3 ++ (e.decode pc σ.ds).rm = idx d := by
    simp only [Enc.decode, Enc.context, hrm, hb, Option.getD_some, idx_bits]
  have hos : (e.decode pc σ.ds).operand_size = 64 := by simp [Enc.decode, ho]
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  obtain ⟨b, hb', hdet, hf⟩ := callNear_run (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))
    (popStart_inv σ _ h) hlow (e.decode pc σ.ds).context ⟨64, σ.gpr d.fin⟩ false true
    (e.decode pc σ.ds).context.no_track_prefix (σ.gpr d.fin) (fun h => absurd h (by decide)) (fun _ => zext_full _)
  refine ⟨b, hb', ?_⟩
  have hrun : Sdm.runAt e pc σ =
      ((Instr_CALL_NEAR 64 (e.decode pc σ.ds).context ⟨64, σ.gpr d.fin⟩ false true
        (e.decode pc σ.ds).context.no_track_prefix).run (popStart σ (pc + BitVec.ofNat 64 e.ipOffset))).bind
          fun r => (do unless (← Branch_Taken) do RIP_write (← Next_IP)).run r.2 := by
    simp only [Sdm.runAt, hform, FormName.run_CALL_NEAR_GPRv, step, Form.CALL_NEAR_GPRv, hd, hos, hip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl,
      Read_GPR_run (resetStep σ) h.longMode.2 h.cs64]
    simp only [Outcome.bind, cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, slice_full64]
    simp only [run_bind, run_Next_IP_write, Outcome.bind]
    rfl
  refine ⟨fun hb' i hl => ?_, fun hn P => ?_⟩
  · rw [hrun]
    exact (hdet hb' i hl).bind_det (Outcome.det_of_eq (stepTail_taken _ rfl))
  · rw [hrun, Outcome.All_bind]
    exact hf hn _

/-- Kraken's `call r`: the store of the return address below `rsp` must succeed. -/
theorem interp_call_reg [Labels] (w : Width) (d : Reg64) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w (.call (.reg (.low d .W64)))) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = some j) ∧
        post (pushK .W64 p.upper.toBitVec st (.ofBitVec (st.regs.get64 d))) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RelRegOrMem.interp, Kraken.Effects.All, Reg64s.get_low,
    BitVec.setWidth_eq]
  exact push_store_all .W64 p.upper.toBitVec st (.ofBitVec (st.regs.get64 d)) post

theorem call_reg_matches (w : Width) (d : Reg64) : MatchesSDM (.regular .W64 w (.call (.reg (.low d .W64)))) :=
  matches_of_branch _ fun p choice e he s σ hs => by
    obtain ⟨hinv, hrel, hplaced⟩ := id hs
    obtain ⟨hform, ho, hlen, hb, hrm⟩ := encode_branch_reg true _ d choice _ e rfl he
    have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
    have hlow : ∀ x, x ∈ σ.mem → Low x := hrel.mem ▸ hrel.memLow
    obtain ⟨b, hb', hdet, hflt⟩ := call_reg_step d σ hinv hlow p.lower.toBitVec e hform hrm hb ho
    rw [hu] at hdet
    have hg : σ.gpr d.fin = s.regs.get64 d := hrel.gpr d
    have hrsp : σ.gpr Reg64.rsp.fin = s.regs.get64 .rsp := hrel.gpr .rsp
    rw [hrsp, hrel.mem] at hdet hflt
    refine ⟨∃ j, Mem.loadInt s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = some j, b,
      callPost (popStart σ p.upper.toBitVec) (σ.gpr d.fin),
      pushK .W64 p.upper.toBitVec s (.ofBitVec (s.regs.get64 d)), fun hl => hb' (by simpa [hg, pushK] using hl),
      fun post => interp_call_reg w d s p post, fun hn P => hflt (fun h => hn ⟨h.2, h.1⟩) P,
      fun ⟨j, hj⟩ hbt => ?_⟩
    have hr := push_rel .W64 p.upper.toBitVec s σ (.ofBitVec (s.regs.get64 d)) p.lower hinv hrel j hj
    exact ⟨hdet hbt j hj, hinv.congr rfl rfl, rfl, { hr.2 with pc := by simp [hg, pushK, callPost] }⟩

theorem jmp_reg_placeable (w : Width) (d : Reg64) : Placeable (.regular .W64 w (.jmp (.reg (.low d .W64)))) :=
  placeable_of_noMem _ (branchRows literals false (.reg (.low d .W64))) (fun _ => rfl) (by rows_noMem [branchRows])

theorem call_reg_placeable (w : Width) (d : Reg64) : Placeable (.regular .W64 w (.call (.reg (.low d .W64)))) :=
  placeable_of_noMem _ (branchRows literals true (.reg (.low d .W64))) (fun _ => rfl) (by rows_noMem [branchRows])

-- `jmp` and `call` through memory

/-- The rows of `jmp m` (`call m` with `call`) at address size `aw`: those at 64 bits, with a `67`
at 32. -/
theorem branch_m_rows {aw : Width} (haw : AddrW aw) (call : Bool) (w : Width) (mk : RelRegOrMem → Operation w)
    (m : AddrExpr) (val : Val)
    (h64 : rows (.regular .W64 w (mk (.mem m))) val = branchRows val call (.mem m))
    (h32 : rows (.regular .W32 w (mk (.mem m))) val = rows32 (some m) (branchRows val call (.mem m)))
    (r : Row)
    (hr : r ∈ rows (.regular aw w (mk (.mem m))) val) :
    r ∈ (branchRows val call (.mem m)).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [h32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [h64] at hr
    rw [show (branchRows val call (.mem m)).map (·.withAsz (Width.W64 == .W32)) = branchRows val call (.mem m) by
      cases call <;> rfl]
    exact hr

/-- What `encode` gives for `jmp m` (`call m` with `call`) at address size `aw`: `FF /4` (`FF /2`)
with `m` in `ModRM.r/m`, and a `67` exactly at 32. -/
theorem encode_branch_mem (call : Bool) (i : Instr) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc) (a : Bool)
    (hi : ∀ r ∈ rows i val, r ∈ (branchRows val call (.mem m)).map (·.withAsz a))
    (he : encode i choice val = some e) :
    e.form = (if call then .CALL_NEAR_MEMv else .JMP_MEMv) ∧ e.operandSize = 64 ∧ e.fields.asz = a ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, if call then 2 else 4, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, he⟩ := mem_encodings (mem_of_encode he)
  have hr := hi r hr
  simp only [branchRows, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, ho, -, md, rm, b, x, tail, hm, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit (if call then 2 else 4)) trivial m
      [] (pre_len_le _ _)
      (Or.inl ⟨by cases call <;> simp [Row.withAsz, row64, formRow, FormName.digits, form_encoding], rfl⟩) e he
  refine ⟨by simp [hf, Row.withAsz, row64, formRow], by cases call <;> simp (config := {decide := true}) [ho,
      Row.withAsz, row64, formRow, FormEncoding.sizeFor, form_encoding], by simp [hfl],
    wide, md, rm, b, x, tail, hm, by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- What `jmp m` (`call m` with `call`) does once the target has been read: `Next_IP`, the branch,
and the end of the step. -/
def branchMemTail (call : Bool) (ctx : Instruction_Context) (nip : BitVec 64) (r : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  if call then Instr_CALL_NEAR 64 ctx r false true ctx.no_track_prefix
  else Instr_JMP_NEAR 64 ctx r true ctx.no_track_prefix
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `jmp m` and `call m`, up to the read of the target, which uses the old `rsp`, at
address size `aw` (with a `67` exactly at 32). -/
theorem BRANCH_MEMv_step (call : Bool) (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hform : e.form = (if call then .CALL_NEAR_MEMv else .JMP_MEMv))
    (hmodrm : e.fields.modrm = some (md, if call then 2 else 4, rm)) (ho : e.operandSize = 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      Sdm.runAtA e pc σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (64 : Int)).run (resetStep σ)).bind fun r =>
          (branchMemTail call (e.decodeA pc σ.ds).context nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm .W64 ho haw hasz
  replace hd_os : (e.decodeA pc σ.ds).operand_size = 64 := hd_os
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  cases call
  all_goals
    simp only [Sdm.runAtA, hform, ite_true, Bool.false_eq_true, ite_false, FormName.run_JMP_MEMv,
      FormName.run_CALL_NEAR_MEMv, step, Form.JMP_MEMv,
      Form.CALL_NEAR_MEMv, hd_as, hd_os, hd_mod, hd_rm, hd_ip]
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
    simp only [Outcome.bind, cond_LockPrefix_run, hd_lock, Bool.false_eq_true, ite_false, hH, run_bind]
    simp only [Outcome.bind_assoc, branchMemTail, run_bind, ite_true, Bool.false_eq_true, ite_false]

theorem jmpMemTail_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (nip x : BitVec 64) :
    ∃ b, (Low x → b = true) ∧
      (branchMemTail false ctx nip ⟨64, x⟩).run (resetStep σ) =
        if b then .ok ((), { popStart σ nip with rip := x, branchTaken := true }) else .exc 13 := by
  obtain ⟨b, hb, hj⟩ := jmpNear_ind_run (popStart σ nip) (popStart_inv σ _ h) ctx ⟨64, x⟩ ctx.no_track_prefix x
    (zext_full _)
  refine ⟨b, hb, ?_⟩
  simp only [branchMemTail, Bool.false_eq_true, ite_false, run_bind, run_Next_IP_write, Outcome.bind]
  erw [hj]
  cases b
  · rfl
  · simp only [ite_true, Outcome.bind]
    exact stepTail_taken { popStart σ nip with rip := x, branchTaken := true } rfl

theorem callMemTail_run (σ : St) (h : Inv σ) (hlow : ∀ a, a ∈ σ.mem → Low a) (ctx : Instruction_Context)
    (nip x : BitVec 64) :
    ∃ b, (Low x → b = true) ∧
      (b = true → ∀ i, Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i →
        ((branchMemTail true ctx nip ⟨64, x⟩).run (resetStep σ)).Det ((), callPost (popStart σ nip) x)) ∧
      (¬ (b = true ∧ ∃ i, Mem.loadInt σ.mem (σ.gpr Reg64.rsp.fin - BitVec.ofNat 64 8) 8 = some i) →
        ∀ P, ¬ ((branchMemTail true ctx nip ⟨64, x⟩).run (resetStep σ)).All P) := by
  obtain ⟨b, hb, hdet, hf⟩ := callNear_run (popStart σ nip) (popStart_inv σ _ h) hlow ctx ⟨64, x⟩ false true
    ctx.no_track_prefix x (fun h => absurd h (by decide)) (fun _ => zext_full _)
  have hrun : (branchMemTail true ctx nip ⟨64, x⟩).run (resetStep σ) =
      ((Instr_CALL_NEAR 64 ctx ⟨64, x⟩ false true ctx.no_track_prefix).run (popStart σ nip)).bind
        fun r => (do unless (← Branch_Taken) do RIP_write (← Next_IP)).run r.2 := by
    simp only [branchMemTail, ite_true, run_bind, run_Next_IP_write, Outcome.bind]
    rfl
  refine ⟨b, hb, fun hb' i hl => ?_, fun hn P => ?_⟩
  · rw [hrun]
    exact (hdet hb' i hl).bind_det (Outcome.det_of_eq (stepTail_taken _ rfl))
  · rw [hrun, Outcome.All_bind]
    exact hf hn _

/-- Kraken's `jmp m` at address size `aw`: the load of the target must succeed. -/
theorem interp_jmp_m [Labels] (aw : Width) (w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.jmp (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 8 = some i ∧
      post ⟨st, .ofBitVec (BitVec.ofInt 64 i)⟩ := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RelRegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 8 with
  | none => simp [Kraken.Effects.All]
  | some i => simp [Kraken.Effects.All]

/-- Kraken's `call m` at address size `aw`: the load of the target must succeed, then the store
below `rsp`. -/
theorem interp_call_m [Labels] (aw : Width) (w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (d : Int64) (hd : m.disp.interp! p = d) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.call (.mem m))) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 8 = some i ∧
      (∃ j, Mem.loadInt st.dmem (st.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = some j) ∧
      post (pushK .W64 p.upper.toBitVec st (.ofBitVec (BitVec.ofInt 64 i))) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RelRegOrMem.interp, MachineData.load_eq, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m d) 8 with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left']
    exact push_store_all .W64 p.upper.toBitVec st _ post

/-- Kraken's `jmp m` matches Intel's spec (`FF /4`), at either address size: both read the target at
the address computed before the jump; the #GP on a non-canonical target is ruled out by GAP-1. -/
theorem jmp_m_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.jmp (.mem m))) :=
  matches_of_mem_branchA _ fun p choice e he s σ hs => by
    obtain ⟨hinv, hrel, hplaced⟩ := id hs
    obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
      encode_branch_mem false _ m choice _ e _ (branch_m_rows haw false w .jmp m _ rfl rfl) he
    obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
      (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
    have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
      rw [hplaced.len, hbytes]; simp
    rw [hup, hpre] at hEA
    obtain ⟨seg, hseg, hstep⟩ := BRANCH_MEMv_step false σ p.lower.toBitVec e md rm hform hrm ho haw hasz _ _ hEA
    obtain ⟨bb, hbb⟩ := Classical.axiomOfChoice
      (fun v : Int => jmpMemTail_run σ hinv (e.decodeA p.lower.toBitVec σ.ds).context p.upper.toBitVec
        (BitVec.ofInt 64 v))
    refine ⟨resetStep σ, .W64, seg, memAddrA aw s.regs.get64 p.upper.toBitVec m d,
      branchMemTail false (e.decodeA p.lower.toBitVec σ.ds).context p.upper.toBitVec, fun _ => True, bb,
      fun v => { popStart σ p.upper.toBitVec with rip := BitVec.ofInt 64 v, branchTaken := true },
      fun v => ⟨s, .ofBitVec (BitVec.ofInt 64 v)⟩,
      Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, hstep, fun post => ?_, fun v _ => ?_⟩
    · rw [interp_jmp_m aw w m s p d (hd ▸ rfl)]; simp
    · obtain ⟨hlow, hrun⟩ := hbb v
      refine ⟨fun h => hlow (by simpa using h), fun hn P => ?_, fun _ hb' => ?_⟩
      · have hbf : bb v = false := by cases hbv : bb v <;> simp_all
        show ¬ ((branchMemTail false _ _ ⟨64, BitVec.ofInt 64 v⟩).run (resetStep σ)).All P
        rw [hrun, hbf]; simp [Outcome.All]
      · show ((branchMemTail false _ _ ⟨64, BitVec.ofInt 64 v⟩).run (resetStep σ)).Det _ ∧ _
        rw [hrun, hb']
        exact ⟨Outcome.det_of_eq rfl, hinv.congr rfl rfl, rfl, { hrel with pc := by simp }⟩

/-- Kraken's `call m` matches Intel's spec (`FF /2`), at either address size: both read the target at
the address computed with the old `rsp`, then push the return address (on the 64-bit stack at
either address size), which can fault after the read succeeds. -/
theorem call_m_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.call (.mem m))) :=
  matches_of_mem_branchA _ fun p choice e he s σ hs => by
    obtain ⟨hinv, hrel, hplaced⟩ := id hs
    obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
      encode_branch_mem true _ m choice _ e _ (branch_m_rows haw true w .call m _ rfl rfl) he
    obtain ⟨d, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
      (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
    have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
      rw [hplaced.len, hbytes]; simp
    rw [hup, hpre] at hEA
    obtain ⟨seg, hseg, hstep⟩ := BRANCH_MEMv_step true σ p.lower.toBitVec e md rm hform hrm ho haw hasz _ _ hEA
    have hlow : ∀ x, x ∈ σ.mem → Low x := hrel.mem ▸ hrel.memLow
    have hrsp : σ.gpr Reg64.rsp.fin = s.regs.get64 .rsp := hrel.gpr .rsp
    obtain ⟨bb, hbb⟩ := Classical.axiomOfChoice
      (fun v : Int => callMemTail_run σ hinv hlow (e.decodeA p.lower.toBitVec σ.ds).context p.upper.toBitVec
        (BitVec.ofInt 64 v))
    refine ⟨resetStep σ, .W64, seg, memAddrA aw s.regs.get64 p.upper.toBitVec m d,
      branchMemTail true (e.decodeA p.lower.toBitVec σ.ds).context p.upper.toBitVec,
      fun _ => ∃ j, Mem.loadInt s.dmem (s.regs.get64 .rsp - BitVec.ofNat 64 8) 8 = some j, bb,
      fun v => callPost (popStart σ p.upper.toBitVec) (BitVec.ofInt 64 v),
      fun v => pushK .W64 p.upper.toBitVec s (.ofBitVec (BitVec.ofInt 64 v)),
      Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, hstep,
      fun post => interp_call_m aw w m s p d (hd ▸ rfl) post, fun v _ => ?_⟩
    obtain ⟨hl, hdet, hflt⟩ := hbb v
    rw [hrsp, hrel.mem] at hdet hflt
    refine ⟨fun h => hl (by simpa [pushK] using h), fun hn P => hflt (fun h => hn ⟨h.2, h.1⟩) P,
      fun ⟨j, hj⟩ hb' => ?_⟩
    have hr := push_rel .W64 p.upper.toBitVec s σ (.ofBitVec (BitVec.ofInt 64 v)) p.lower hinv hrel j hj
    exact ⟨hdet hb' j hj, hinv.congr rfl rfl, rfl, { hr.2 with pc := by simp [pushK, callPost] }⟩

theorem jmp_m_placeable (w : Width) (m : AddrExpr) : Placeable (.regular .W64 w (.jmp (.mem m))) :=
  placeable_of_one_row _ (row64 .W64 .JMP_MEMv [.rmMem m]) fun _ => rfl

theorem call_m_placeable (w : Width) (m : AddrExpr) : Placeable (.regular .W64 w (.call (.mem m))) :=
  placeable_of_one_row _ (row64 .W64 .CALL_NEAR_MEMv [.rmMem m]) fun _ => rfl

/-- Every `jmp` (`call` with `call`) at a 32-bit address size has `MatchesSDM` and `Placeable`:
through a memory operand in scope there (`memInScope32`), it has the row at 64 bits with a `67`,
and otherwise none. -/
theorem branch32_proved (call : Bool) (w : Width) (mk : RelRegOrMem → Operation w) (t : RelRegOrMem)
    (hrows : ∀ val, rows (.regular .W32 w (mk t)) val = rows32 t.mem? (branchRows val call t))
    (hm : ∀ m, t = .mem m → MatchesSDM (.regular .W32 w (mk t))) :
    MatchesSDM (.regular .W32 w (mk t)) ∧ Placeable (.regular .W32 w (mk t)) := by
  cases h : memInScope32 t.mem?
  · exact matches_of_no_rows _ fun val => by rw [hrows]; unfold rows32; rw [h]; rfl
  · rcases t with c | r | m
    · cases h
    · cases h
    · exact ⟨hm m rfl, placeable_of_one_row _
        ((row64 .W64 (if call then .CALL_NEAR_MEMv else .JMP_MEMv) [.rmMem m]).withAsz true)
        fun val => by rw [hrows]; unfold rows32; rw [h]; rfl⟩

theorem jmp32_proved (w : Width) (t : RelRegOrMem) :
    MatchesSDM (.regular .W32 w (.jmp t)) ∧ Placeable (.regular .W32 w (.jmp t)) :=
  branch32_proved false w .jmp t (fun _ => rfl) fun m h => h ▸ jmp_m_matches (.inl rfl) w m

theorem call32_proved (w : Width) (t : RelRegOrMem) :
    MatchesSDM (.regular .W32 w (.call t)) ∧ Placeable (.regular .W32 w (.call t)) :=
  branch32_proved true w .call t (fun _ => rfl) fun m h => h ▸ call_m_matches (.inl rfl) w m

end KrakenSDM.Spec
