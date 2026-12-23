module

public import KrakenSDM.Proofs.Pop

open Kraken.X64

/-!
# `cld` and `std`

Soundness and completeness of Kraken's `cld` and `std` (`FC`, `FD`): both sides write the direction
flag, RFLAGS bit 10, and nothing else (`setFlag 10`), so the status flags `Rel` relates and the
alignment-check bit `Inv` constrains are unchanged.
-/

@[expose] public section

namespace KrakenSDM.Spec


theorem setFlag_getLsbD (i j : Nat) (c : Bool) (r : BitVec 64) (hi : i < 64) :
    (setFlag i c r).getLsbD j = if j = i then c else r.getLsbD j := by
  by_cases hj : j < 64
  · simp only [setFlag, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
    by_cases h : j = i
    · subst h; simp
    · simp only [h, ite_false]
      by_cases hl : j < i
      · simp [hl]
      · have : j - i ≠ 0 := by omega
        simp [hl, BitVec.getLsbD_ofBool, this]
  · have h1 : j ≠ i := by omega
    simp only [h1, ite_false]
    rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

theorem flagsOf_setFlag10 (c : Bool) (r : BitVec 64) : flagsOf (setFlag 10 c r) = flagsOf r := by
  simp only [flagsOf, setFlag_getLsbD _ _ _ _ (by decide : 10 < 64)]; rfl

/-- The state after Intel's `cld` (`c` false) or `std` (`c` true), ending at `nip`. -/
def dfPost (c : Bool) (σ : St) (nip : BitVec 64) : St :=
  { σ with rflags := setFlag 10 c σ.rflags, rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem df_rel (c : Bool) (s : MachineData) (σ : St) (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (dfPost c σ pc.toBitVec) ∧ Rel ⟨{ s with df := c }, pc⟩ (dfPost c σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl (by simp only [dfPost, setFlag_getLsbD _ _ _ _ (by decide : 10 < 64)]; rfl), ?_⟩
  exact { hrel with
    flags := by simp only [dfPost, flagsOf_setFlag10]; exact hrel.flags
    df := by simp only [dfPost, setFlag_getLsbD _ _ _ _ (by decide : 10 < 64)]; rfl
    pc := rfl }

theorem CLD_run (σ : St) (pc : BitVec 64) (e : Enc) :
    (step (Form.CLD (e.decode pc σ.ds))).run σ = .ok ((), dfPost false σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.CLD, Instr_CLD, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write, run_RFLAGS, RFLAGS_Type.set_DF,
    Isa.bv, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, setSlice_bit, run_RFLAGS_write, run_Branch_Taken,
    run_Next_IP, run_RIP_write]
  rfl

theorem STD_run (σ : St) (pc : BitVec 64) (e : Enc) :
    (step (Form.STD (e.decode pc σ.ds))).run σ = .ok ((), dfPost true σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hlock : (e.decode pc σ.ds).context.lock_prefix_present = false := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  simp only [step, Form.STD, Instr_STD, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind,
    cond_LockPrefix_run, hlock, Bool.false_eq_true, ite_false, run_Next_IP_write, run_RFLAGS, RFLAGS_Type.set_DF,
    Isa.bv, show ((10 : Int)) = ((10 : Nat) : Int) from rfl, setSlice_bit, run_RFLAGS_write, run_Branch_Taken,
    run_Next_IP, run_RIP_write]
  rfl

theorem encode_df (w : Width) (op : Operation w) (hop : op = .cld ∨ op = .std) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 w op) choice val = some e) :
    e.bytes.length = e.ipOffset ∧ (op = .cld → e.form = .CLD) ∧ (op = .std → e.form = .STD) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rcases hop with rfl | rfl <;> simp only [instr_eqns, List.mem_singleton] at hr <;> subst hr <;>
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Fields.finish, Fields.rex?] at hm <;>
    subst hm <;> simp

/-- Kraken's `cld` and `std`: set `df` to `c` and fall through. -/
theorem interp_df [Labels] (w : Width) (op : Operation w) (c : Bool) (hop : op = .cld ∧ c = false ∨ op = .std ∧ c = true)
    (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 w op) st p).All post ↔ post ⟨{ st with df := c }, p.upper⟩ := by
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem df_matches (w : Width) (op : Operation w) (c : Bool) (hop : op = .cld ∧ c = false ∨ op = .std ∧ c = true) :
    MatchesSDM (.regular .W64 w op) := by
  refine matches_of_step _ (fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩)
    (by rcases hop with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl)
  obtain ⟨hlen, hcld, hstd⟩ := encode_df w op (hop.imp And.left And.left) choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := df_rel c s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAt e p.lower.toBitVec σ = .ok ((), dfPost c σ p.upper.toBitVec) := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Sdm.runAt, hcld rfl, ← hu]; exact CLD_run σ _ e
    · simp only [Sdm.runAt, hstd rfl, ← hu]; exact STD_run σ _ e
  refine ⟨false, fun _ => dfPost c σ p.upper.toBitVec, fun _ => ⟨{ s₀ with df := c }, p.upper⟩, ?_,
    fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_df w op c hop s₀ p post⟩
  rw [hrun]; exact Outcome.picks_ok false fun _ => ((), dfPost c σ p.upper.toBitVec)

theorem cld_matches (w : Width) : MatchesSDM (.regular .W64 w .cld) := df_matches w _ false (.inl ⟨rfl, rfl⟩)
theorem std_matches (w : Width) : MatchesSDM (.regular .W64 w .std) := df_matches w _ true (.inr ⟨rfl, rfl⟩)

theorem cld_placeable (w : Width) : Placeable (.regular .W64 w .cld) :=
  placeable_of_noMem _ [row0 .CLD []] (fun _ => rfl) (by rows_noMem)
theorem std_placeable (w : Width) : Placeable (.regular .W64 w .std) :=
  placeable_of_noMem _ [row0 .STD []] (fun _ => rfl) (by rows_noMem)

end KrakenSDM.Spec
