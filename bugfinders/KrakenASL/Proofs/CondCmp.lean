module

public import KrakenASL.Proofs.AddSubImm
public import KrakenASL.Proofs.CondSel

/-! # Conditional compare: the spec's step in closed form, and Kraken's agreement with it

`CCMN` and `CCMP`, register and immediate. When the condition holds the flags are those of `ADDS`
(`CCMN`) or `SUBS` (`CCMP`) on the operands (`AWC_add`, `AWC_sub`); otherwise they are the `nzcv`
field. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.CondCmp

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch

theorem fld (sf op i : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4) :
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 30).setWidth 1 = op ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 29).setWidth 1 = 1 ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 12).setWidth 4 = cond ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 10).setWidth 1 = 0 ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 4).setWidth 1 = 0 ∧
    ((ccWord sf op i rm cond rn nzcv : BitVec 32) >>> 0).setWidth 4 = nzcv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ccWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The `nzcv` field, as the spec reads it, is Kraken's `StatusFlags.ofNat` of it. -/
theorem nzcv_ofNat (k : Nat) (hk : k < 16) :
    (⟨4, BitVec.ofNat 4 k⟩ : Bits) = AddSubImm.nzcv (StatusFlags.ofNat k) := by
  rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|k
  all_goals first | omega | rfl

/-- Which class is which: its `op` bit, and the flags it sets when the condition holds. -/
def IsCc {n : Nat} (reg imm : Cls) (op : BitVec 1) (f : BitVec n → BitVec n → StatusFlags) : Prop :=
  reg = .instr_ccmn_reg ∧ imm = .instr_ccmn_imm ∧ op = 0 ∧ f = (fun a b => StatusFlags.adds (a + b) a b) ∨
  reg = .instr_ccmp_reg ∧ imm = .instr_ccmp_imm ∧ op = 1 ∧ f = (fun a b => StatusFlags.subs (a - b) a b)

/-- The flags after a conditional compare of `a` and `b`. -/
def ccFlags {n : Nat} (f : BitVec n → BitVec n → StatusFlags) (holds : Bool) (a b : BitVec n) (k : Nat) :
    StatusFlags :=
  if holds then f a b else StatusFlags.ofNat k

theorem ze5 (σ : St) (w : RegWidth) (k : Nat) (hk : k < 32) :
    («ZeroExtend-1» (w.bits : Int) 5 ⟨5, BitVec.ofNat 5 k⟩).run σ = .ok (⟨w.bits, BitVec.ofNat w.bits k⟩, σ) := by
  rw [ZE_run' σ _ 5 _ rfl (by decide) (by cases w <;> decide)]
  simp [Nat.mod_eq_of_lt hk]

theorem cc_reg_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (n m : RegOrZr w) (k : Nat) (hk : k < 16) (cc : CondCode) (op : BitVec 1) (reg imm : Cls)
    (f : BitVec w.bits → BitVec w.bits → StatusFlags) (hc : IsCc reg imm op f) :
    (reg.run ⟨32, ccWord (sfBit w) op 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)⟩).run σ =
      .ok ((), AddSubImm.flagsPost σ
        (ccFlags f (cc.interp s.status) (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) k)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ :=
    fld (sfBit w) op 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  obtain ⟨s1, s2, s3, s4⟩ := AddSubImm.nzcv_slices
    (ccFlags f (cc.interp s.status) (s.regs.getRegOrZr n) (s.regs.getRegOrZr m) k)
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_ccmn_reg, instr_ccmp_reg, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, f9, pure_run, Outcome.ok_bind']
    rw [hun, hum, AddSubImm.shl_sf, nzcv_ofNat k hk]
    simp only [pure_run, Outcome.ok_bind']
    rw [condHolds_run σ s pc hrel cc]
    simp only [Outcome.ok_bind']
    unfold ccFlags at s1 s2 s3 s4 ⊢
    cases hh : cc.interp s.status <;> simp only [hh, Bool.false_eq_true, ite_true, ite_false] at s1 s2 s3 s4 ⊢ <;>
      simp only [bind_run, pure_run, Outcome.ok_bind', X_w_run σ s pc hrel,
        AddSubImm.not_mk, AddSubImm.AWC_add _ _ hpos, AddSubImm.AWC_sub _ _ hpos, getThe_run, s1, s2, s3, s4,
        modifyThe_run] <;> rfl

theorem cc_imm_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (n : RegOrZr w) (imm : Nat) (him : imm < 32) (k : Nat) (hk : k < 16) (cc : CondCode) (op : BitVec 1)
    (reg imm' : Cls) (f : BitVec w.bits → BitVec w.bits → StatusFlags) (hc : IsCc reg imm' op f) :
    (imm'.run ⟨32, ccWord (sfBit w) op 1 (BitVec.ofNat 5 imm) (BitVec.ofNat 4 cc.num) (zrField n)
      (BitVec.ofNat 4 k)⟩).run σ =
      .ok ((), AddSubImm.flagsPost σ
        (ccFlags f (cc.interp s.status) (s.regs.getRegOrZr n) (BitVec.ofNat w.bits imm) k)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ :=
    fld (sfBit w) op 1 (BitVec.ofNat 5 imm) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)
  have hpos : 0 < w.bits := by cases w <;> decide
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  obtain ⟨s1, s2, s3, s4⟩ := AddSubImm.nzcv_slices
    (ccFlags f (cc.interp s.status) (s.regs.getRegOrZr n) (BitVec.ofNat w.bits imm) k)
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_ccmn_imm, instr_ccmp_imm, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, f9, pure_run, Outcome.ok_bind']
    rw [hun, AddSubImm.shl_sf, nzcv_ofNat k hk]
    simp only [pure_run, Outcome.ok_bind', ze5 σ w imm him]
    rw [condHolds_run σ s pc hrel cc]
    simp only [Outcome.ok_bind']
    unfold ccFlags at s1 s2 s3 s4 ⊢
    cases hh : cc.interp s.status <;> simp only [hh, Bool.false_eq_true, ite_true, ite_false] at s1 s2 s3 s4 ⊢ <;>
      simp only [bind_run, pure_run, Outcome.ok_bind', X_w_run σ s pc hrel,
        AddSubImm.not_mk, AddSubImm.AWC_add _ _ hpos, AddSubImm.AWC_sub _ _ hpos, getThe_run, s1, s2, s3, s4,
        modifyThe_run] <;> rfl

theorem matches_cc (sf op i : BitVec 1) (rm : BitVec 5) (cond : BitVec 4) (rn : BitVec 5) (nzcv : BitVec 4)
    (cls : Cls)
    (hc : cls = .instr_ccmn_reg ∧ op = 0 ∧ i = 0 ∨ cls = .instr_ccmn_imm ∧ op = 0 ∧ i = 1 ∨
      cls = .instr_ccmp_reg ∧ op = 1 ∧ i = 0 ∨ cls = .instr_ccmp_imm ∧ op = 1 ∧ i = 1) :
    cls.encodings.any (·.matches (ccWord sf op i rm cond rn nzcv)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl <;>
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
  all_goals first
    | (left; ext i hi; simp only [ccWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp; done)
    | (right; ext i hi; simp only [ccWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp)

/-! ## Kraken's agreement -/

/-- The post-states are related: Kraken sets the flags to `f` and moves to `pc'`; the spec sets the
same flags and advances the PC by 4. -/
theorem rel_cc (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (f : StatusFlags)
    (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with status := f }, pc'⟩ (AddSubImm.flagsFinal σ 31 0 f) :=
  AddSubImm.rel_flags s pc pc' σ hrel (RegOrZr.low .XZR .W64) 0 f hpc

/-- A conditional compare is sound and complete, given its closed form in the spec and Kraken's
outcome (it sets the flags to `F s`). -/
theorem cc_matches_of [Kraken.Labels] {w : RegWidth} (o : Operation w) (e : Enc) (p : Std.Rco Int64)
    (F : MachineData → StatusFlags)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with status := F s }, p.upper⟩)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (hcls : ∀ s σ, Rel ⟨s, p.lower⟩ σ → (e.cls.run ⟨32, e.word⟩).run σ = .ok ((), AddSubImm.flagsPost σ (F s))) :
    SoundForAnyPC ⟨w, o⟩ e p ∧ CompleteForAnyPC ⟨w, o⟩ e p := by
  have harm : ∀ s σ, Setting s p σ → Arm.run e σ = .ok ((), AddSubImm.flagsFinal σ 31 0 (F s)) := fun s σ hs =>
    AddSubImm.arm_flags e σ 31 0 (F s) hm (hcls s _ (rel_kb s _ σ hs.rel))
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [harm s σ hs]
    exact ⟨hs.inv.of_fixed (AddSubImm.flagsFinal_fixed ..), AddSubImm.flagsFinal_fixed ..,
      AddSubImm.flagsFinal_frame .., _,
      rel_cc s _ _ σ hs.rel _ (lr_eq p hs.len).symm, hkr⟩
  · rw [harm s σ hs.toSetting] at ha
    rw [hk]
    exact ha _ (rel_cc s _ _ σ hs.rel _ (lr_eq p hs.len).symm)

theorem encode_cc_reg {w : RegWidth} (cls : Cls) (op : BitVec 1) (n m : RegOrZr w) (k : Nat) (cc : CondCode)
    (e : Enc) (he : e ∈ (if k < 16 then
      [⟨cls, ccWord (sfBit w) op 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)⟩] else [])) :
    k < 16 ∧ e = ⟨cls, ccWord (sfBit w) op 0 (zrField m) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)⟩ := by
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem encode_cc_imm {w : RegWidth} (cls : Cls) (op : BitVec 1) (n : RegOrZr w) (imm k : Nat) (cc : CondCode)
    (e : Enc) (he : e ∈ (if imm < 32 ∧ k < 16 then
      [⟨cls, ccWord (sfBit w) op 1 (BitVec.ofNat 5 imm) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)⟩]
      else [])) :
    (imm < 32 ∧ k < 16) ∧
      e = ⟨cls, ccWord (sfBit w) op 1 (BitVec.ofNat 5 imm) (BitVec.ofNat 4 cc.num) (zrField n) (BitVec.ofNat 4 k)⟩ := by
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

/-! ## The theorems -/

theorem ccmn_reg_matches {w} (n m : RegOrZr w) (k : Nat) (cc : CondCode) :
    MatchesASLAnyPC ⟨w, .CCMN_reg n m k cc⟩ :=
  CondSel.matches_of _ fun p e he => by
    obtain ⟨hk, rfl⟩ := encode_cc_reg _ _ n m k cc e (by simpa only [encode] using he)
    exact cc_matches_of _ _ p _ (fun _ _ => Iff.rfl) (matches_cc _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩))
      (fun s σ hrel => cc_reg_cls σ s _ hrel n m k hk cc 0 _ .instr_ccmn_imm _ (.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem ccmp_reg_matches {w} (n m : RegOrZr w) (k : Nat) (cc : CondCode) :
    MatchesASLAnyPC ⟨w, .CCMP_reg n m k cc⟩ :=
  CondSel.matches_of _ fun p e he => by
    obtain ⟨hk, rfl⟩ := encode_cc_reg _ _ n m k cc e (by simpa only [encode] using he)
    exact cc_matches_of _ _ p _ (fun _ _ => Iff.rfl) (matches_cc _ _ _ _ _ _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      (fun s σ hrel => cc_reg_cls σ s _ hrel n m k hk cc 1 _ .instr_ccmp_imm _ (.inr ⟨rfl, rfl, rfl, rfl⟩))

theorem ccmn_imm_matches {w} (n : RegOrZr w) (imm k : Nat) (cc : CondCode) :
    MatchesASLAnyPC ⟨w, .CCMN_imm n imm k cc⟩ :=
  CondSel.matches_of _ fun p e he => by
    obtain ⟨⟨him, hk⟩, rfl⟩ := encode_cc_imm _ _ n imm k cc e (by simpa only [encode] using he)
    exact cc_matches_of _ _ p _ (fun _ _ => Iff.rfl) (matches_cc _ _ _ _ _ _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      (fun s σ hrel => cc_imm_cls σ s _ hrel n imm him k hk cc 0 .instr_ccmn_reg _ _ (.inl ⟨rfl, rfl, rfl, rfl⟩))

theorem ccmp_imm_matches {w} (n : RegOrZr w) (imm k : Nat) (cc : CondCode) :
    MatchesASLAnyPC ⟨w, .CCMP_imm n imm k cc⟩ :=
  CondSel.matches_of _ fun p e he => by
    obtain ⟨⟨him, hk⟩, rfl⟩ := encode_cc_imm _ _ n imm k cc e (by simpa only [encode] using he)
    exact cc_matches_of _ _ p _ (fun _ _ => Iff.rfl) (matches_cc _ _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))
      (fun s σ hrel => cc_imm_cls σ s _ hrel n imm him k hk cc 1 .instr_ccmp_reg _ _ (.inr ⟨rfl, rfl, rfl, rfl⟩))

end KrakenASL.Proofs.CondCmp
