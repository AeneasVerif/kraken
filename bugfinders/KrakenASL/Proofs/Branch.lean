module

public import KrakenASL.Proofs.BranchEval
public import KrakenASL.Proofs.Regs

/-! # Branches: the spec's step in closed form, and Kraken's agreement with it

`B`, `BL`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BR`, `BLR`, `RET`. Each class's function is put
in closed form from a state satisfying `Inv` (taken, to a `Low` target: the PC is the target; not
taken: the state is unchanged), and the conditional branches share `cond_matches`, which ties a condition on Kraken's
state to both sides' outcomes.

What the spec writes that `Rel` does not relate (`BTypeNext`, `Branchtypetaken`) is about branch
target identification, which neither model checks (`GAPS.md`, GAP-7). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Branch

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

/-- A `Low` sum of a 64-bit PC and an offset, as the spec's `Bits.add` computes it. -/
theorem low_add (pc : Bits) (h : pc.w = 64) (x : BitVec 64) (hl : Low (pc.v.setWidth 64 + x)) :
    Low ((pc.add ⟨64, x⟩).v.setWidth 64) := by
  obtain ⟨pw, pv⟩ := pc
  simp only at h; subst h
  simpa [Bits.add, Bits.like] using hl

/-- The spec's target for an encoded offset is Kraken's. -/
theorem branch_target [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (s : MachineData) (σ : St)
    (hs : Setting s p σ) (k : Nat) (hk : 2 ≤ k) (hk2 : k + 2 ≤ 64)
    (hf : offsetFits k (branchOffset (·.interp! p) t) = true) :
    σ._PC.v.setWidth 64 + (offsetField k (branchOffset (·.interp! p) t) ++ 0#2).signExtend 64 =
      (t.evalBranchTarget p).toBitVec := by
  rw [(pc_v s _ σ hs.rel).1, off_field k hk hk2 _ hf, ← Int64.toBitVec_add, ← target_eq t p hs.len]

theorem matches_b (imm26 : BitVec 26) :
    (Cls.encodings .instr_b_uncond).any (·.matches (bImmWord 0 imm26)) = true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
  ext i hi
  simp only [bImmWord, BitVec.getElem_and, BitVec.getElem_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem b_cls (σ : St) (h : Inv σ) (hpc : σ._PC.w = 64) (imm26 : BitVec 26)
    (hl : Low (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) :
    (instr_b_uncond ⟨32, bImmWord 0 imm26⟩).run σ =
      .ok ((), takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) := by
  obtain ⟨f1, f2⟩ := fld_b 0 imm26
  simp only [instr_b_uncond, bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, pure_run, Outcome.ok_bind', pc64_run]
  rw [show ({ w := 26, v := imm26 } : Bits).concat (Bits.lit 2 0) = ⟨28, imm26 ++ 0#2⟩ from rfl,
    SE28]
  simp only [Outcome.ok_bind']
  rw [branchTo_run σ h _ (by simp [Bits.add, hpc]) (low_add _ hpc _ hl)]
  simp only [takenPost, Bits.add, Bits.like]
  congr 3
  generalize σ._PC = pc at hpc ⊢
  obtain ⟨pw, pv⟩ := pc
  simp only at hpc; subst hpc
  simp

theorem b_arm (σ : St) (h : Inv σ) (hpc : σ._PC.w = 64) (imm26 : BitVec 26)
    (hl : Low (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) :
    Arm.run ⟨.instr_b_uncond, bImmWord 0 imm26⟩ σ =
      .ok ((), takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) := by
  have h0 : Inv { σ with krakenBranched := false } := h.of_fixed rfl
  rw [arm_run_of ⟨.instr_b_uncond, bImmWord 0 imm26⟩ σ _ (matches_b imm26)
    (by simp only [Cls.run]; exact b_cls _ h0 hpc imm26 hl)]
  simp [takenPost]

theorem kraken_b [Kraken.Labels] (t : ConstExpr) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .B t⟩ s p).All post ↔ post ⟨s, t.evalBranchTarget p⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All]

theorem encode_b [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .B t⟩ (·.interp! p)) :
    offsetFits 26 (branchOffset (·.interp! p) t) ∧
    e = ⟨.instr_b_uncond, bImmWord 0 (offsetField 26 (branchOffset (·.interp! p) t))⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem b_sound [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .B t⟩ (·.interp! p)) : SoundFor ⟨.W64, .B t⟩ e p := by
  obtain ⟨hf, rfl⟩ := encode_b t p e he
  intro s σ post hs hk
  rw [kraken_b] at hk
  obtain ⟨-, hpcw⟩ := pc_v s _ σ hs.rel
  have ht := branch_target t p s σ hs 26 (by decide) (by decide) hf
  rw [b_arm σ hs.inv hpcw _ (by rw [ht]; exact hk.1), ht]
  obtain ⟨hi, hfx, hr⟩ := taken_ok s _ σ hs.inv hs.rel .BranchType_DIR (t.evalBranchTarget p)
  exact ⟨hi, hfx, _, hr, hk.2⟩

theorem b_complete [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .B t⟩ (·.interp! p)) : CompleteFor ⟨.W64, .B t⟩ e p := by
  obtain ⟨hf, rfl⟩ := encode_b t p e he
  intro s σ post hs harm
  rw [kraken_b]
  intro hl
  obtain ⟨-, hpcw⟩ := pc_v s _ σ hs.rel
  have ht := branch_target t p s σ hs.toSetting 26 (by decide) (by decide) hf
  rw [b_arm σ hs.inv hpcw _ (by rw [ht]; exact hl), ht] at harm
  exact harm _ (taken_ok s _ σ hs.inv hs.rel .BranchType_DIR _).2.2


theorem matches_bl (imm26 : BitVec 26) :
    (Cls.encodings .instr_bl).any (·.matches (bImmWord 1 imm26)) = true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
  ext i hi
  simp only [bImmWord, BitVec.getElem_and, BitVec.getElem_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The state after `BL`/`BLR`: X30 is the return address, then the branch is taken. -/
def linkPost (σ : St) (bt : BranchType) (lr t : BitVec 64) : St :=
  takenPost { σ with «_R» := fun j => if j = 30 then ⟨64, lr⟩ else σ._R j } bt t

theorem addInt4_v (pc : Bits) (h : pc.w = 64) :
    (pc.addInt 4).v.setWidth 64 = pc.v.setWidth 64 + 4 := by
  obtain ⟨pw, pv⟩ := pc
  simp only at h; subst h
  apply BitVec.eq_of_toNat_eq
  simp [Bits.addInt, BitVec.toNat_add]
  omega

theorem xw30_run (s : St) (v : Bits) (hv : v.w = 64) :
    («X-3» 64 v 30).run s = .ok ((), { s with «_R» := fun j => if j = 30 then ⟨64, v.v.setWidth 64⟩ else s._R j }) := by
  have := Xw_run s 30 (by decide) 64 (by decide) v (by rw [hv]; rfl)
  simpa using this

theorem bl_cls (σ : St) (h : Inv σ) (hpc : σ._PC.w = 64) (imm26 : BitVec 26)
    (hl : Low (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) :
    (instr_bl ⟨32, bImmWord 1 imm26⟩).run σ =
      .ok ((), linkPost σ .BranchType_DIRCALL (σ._PC.v.setWidth 64 + 4)
        (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) := by
  obtain ⟨f1, f2⟩ := fld_b 1 imm26
  unfold instr_bl
  simp only [bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, pure_run, Outcome.ok_bind']
  rw [show ({ w := 26, v := imm26 } : Bits).concat (Bits.lit 2 0) = ⟨28, imm26 ++ 0#2⟩ from rfl, SE28]
  simp only [Outcome.ok_bind']
  have hg : (GCSPCREnabled ⟨2, 0#2⟩).run σ = .ok (false, σ) := h.noGcs σ rfl
  have hel := h.el0
  have hpost : (do
      let __do_lift ← PC64
      «X-3» 64 (__do_lift.addInt 4) 30
      let __do_lift ← PC64
      BranchTo 64 (__do_lift.add { w := 64, v := BitVec.signExtend 64 (imm26 ++ 0#2) })
          BranchType.BranchType_DIRCALL false : M Unit).run σ = .ok ((), linkPost σ .BranchType_DIRCALL (σ._PC.v.setWidth 64 + 4)
        (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) := by
    simp only [bind_run, pc64_run, Outcome.ok_bind']
    rw [xw30_run _ _ (by simp [Bits.addInt, hpc])]
    simp only [Outcome.ok_bind', pc64_run]
    have h' : Inv { σ with «_R» := fun j => if j = 30 then ⟨64, (σ._PC.addInt 4).v.setWidth 64⟩ else σ._R j } :=
      h.of_fixed rfl
    rw [branchTo_run _ h' _ (by simp [Bits.add, hpc]) (low_add _ hpc _ hl)]
    have ht : (σ._PC.add ⟨64, BitVec.signExtend 64 (imm26 ++ 0#2)⟩) =
        ⟨64, σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64⟩ := by
      generalize σ._PC = pc at hpc ⊢
      obtain ⟨pw, pv⟩ := pc
      simp only at hpc; subst hpc
      simp [Bits.add, Bits.like]
    rw [ht, addInt4_v _ hpc]
    rfl
  simp only [IsFeatureImplemented, bind_run, getThe_run, pure_run, Outcome.ok_bind']
  cases hf : σ.oracle_IsFeatureImplemented .FEAT_GCS
  · simp only [Bool.false_eq_true, ite_false, pure_run, Outcome.ok_bind']
    exact hpost
  · simp only [ite_true, bind_run, getThe_run, Outcome.ok_bind', hel]
    erw [hg]
    simp only [Outcome.ok_bind', pure_run, Bool.false_eq_true, ite_false]
    exact hpost

theorem bl_arm (σ : St) (h : Inv σ) (hpc : σ._PC.w = 64) (imm26 : BitVec 26)
    (hl : Low (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) :
    Arm.run ⟨.instr_bl, bImmWord 1 imm26⟩ σ =
      .ok ((), linkPost σ .BranchType_DIRCALL (σ._PC.v.setWidth 64 + 4)
        (σ._PC.v.setWidth 64 + (imm26 ++ 0#2).signExtend 64)) := by
  rw [arm_run_of ⟨.instr_bl, bImmWord 1 imm26⟩ σ _ (matches_bl imm26)
    (by simp only [Cls.run]; exact bl_cls { σ with krakenBranched := false } (h.of_fixed rfl) hpc imm26 hl)]
  simp [linkPost, takenPost]

theorem link_ok (s : MachineData) (pc : Int64) (σ : St) (h : Inv σ) (hrel : Rel ⟨s, pc⟩ σ) (bt : BranchType)
    (lr t : Int64) :
    Inv (linkPost σ bt lr.toBitVec t.toBitVec) ∧ (linkPost σ bt lr.toBitVec t.toBitVec).fixed = σ.fixed ∧
      Rel ⟨{ s with regs := s.regs.setXReg .X30 lr.toBitVec }, t⟩ (linkPost σ bt lr.toBitVec t.toBitVec) := by
  refine ⟨h.of_fixed rfl, rfl, ⟨?_, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, rfl, hrel.mem, hrel.memLow⟩⟩
  intro r
  simp only [linkPost, takenPost, getXReg_setXReg]
  by_cases hr : r = .X30
  · subst hr; simp [bits64, XReg.num]
  · have : ((r.num : Nat) : Int) ≠ 30 := by
      have := XReg.num_lt r
      intro h'; apply hr; cases r <;> simp_all [XReg.num]
    simp [hr, this, hrel.gpr r]

theorem kraken_bl [Kraken.Labels] (t : ConstExpr) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .BL t⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setXReg .X30 p.upper.toBitVec }, t.evalBranchTarget p⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All, MachineData.setRegOrZr,
    Reg64s.setRegOrZr, Reg64s.setRegOrZr64]

theorem encode_bl [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BL t⟩ (·.interp! p)) :
    offsetFits 26 (branchOffset (·.interp! p) t) ∧
    e = ⟨.instr_bl, bImmWord 1 (offsetField 26 (branchOffset (·.interp! p) t))⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem lr_eq (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4) :
    p.lower.toBitVec + 4 = p.upper.toBitVec := by rw [hlen]; rfl

theorem bl_sound [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BL t⟩ (·.interp! p)) : SoundFor ⟨.W64, .BL t⟩ e p := by
  obtain ⟨hf, rfl⟩ := encode_bl t p e he
  intro s σ post hs hk
  rw [kraken_bl] at hk
  obtain ⟨hpcv, hpcw⟩ := pc_v s _ σ hs.rel
  have ht := branch_target t p s σ hs 26 (by decide) (by decide) hf
  rw [bl_arm σ hs.inv hpcw _ (by rw [ht]; exact hk.1), ht, hpcv, lr_eq p hs.len]
  obtain ⟨hi, hfx, hr⟩ := link_ok s _ σ hs.inv hs.rel .BranchType_DIRCALL p.upper (t.evalBranchTarget p)
  exact ⟨hi, hfx, _, hr, hk.2⟩

theorem bl_complete [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BL t⟩ (·.interp! p)) : CompleteFor ⟨.W64, .BL t⟩ e p := by
  obtain ⟨hf, rfl⟩ := encode_bl t p e he
  intro s σ post hs harm
  rw [kraken_bl]
  intro hl
  obtain ⟨hpcv, hpcw⟩ := pc_v s _ σ hs.rel
  have ht := branch_target t p s σ hs.toSetting 26 (by decide) (by decide) hf
  rw [bl_arm σ hs.inv hpcw _ (by rw [ht]; exact hl), ht, hpcv, lr_eq p hs.len] at harm
  exact harm _ (link_ok s _ σ hs.inv hs.rel .BranchType_DIRCALL _ _).2.2

theorem matches_br (opc : BitVec 2) (rn : BitVec 5) (cls : Cls) (hc : cls = .instr_br ∧ opc = 0 ∨
    cls = .instr_blr ∧ opc = 1 ∨ cls = .instr_ret ∧ opc = 2) :
    cls.encodings.any (·.matches (brRegWord opc rn)) = true := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
    ext i hi
    simp only [brRegWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The spec's register reads agree with Kraken's, for a register-or-zero operand. -/
theorem xval_zr {w} (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr w) :
    xval σ (zrField r).toNat 64 = (s.regs.getRegOrZr64 r.base) := by
  obtain ⟨r, _⟩ := r
  cases r with
  | XZR => simp [xval, zrField, Reg64s.getRegOrZr64, RegOrZr.base]
  | reg x =>
    have hx := XReg.num_lt x
    have : (zrField (RegOrZr.low (.reg x) w)).toNat = x.num := by
      simp [zrField]; omega
    rw [this]
    simp [xval, show x.num ≠ 31 by omega, Reg64s.getRegOrZr64, RegOrZr.base]
    rw [hrel.gpr x]; simp [bits64]

theorem zr_R (σ : St) (h : ∀ r : XReg, (σ._R r.num).w = 64) {w} (r : RegOrZr w) :
    (zrField r).toNat < 31 → (σ._R (zrField r).toNat).w = 64 := by
  obtain ⟨r, _⟩ := r
  cases r with
  | XZR => simp [zrField]
  | reg x =>
    intro _
    have hx := XReg.num_lt x
    have : (zrField (RegOrZr.low (.reg x) w)).toNat = x.num := by simp [zrField]; omega
    rw [this]; exact h x

theorem rel_R (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) :
    ∀ r : XReg, (σ._R r.num).w = 64 := fun r => by rw [hrel.gpr r]; rfl

theorem branchTo_taken (σ : St) (h : Inv σ) (t : BitVec 64) (hl : Low t) (bt : BranchType) (c : Bool) :
    (BranchTo 64 ⟨64, t⟩ bt c).run σ = .ok ((), takenPost σ bt t) :=
  branchTo_run σ h ⟨64, t⟩ rfl (by simpa using hl) bt c

theorem btype_branch_run (σ : St) (h : Inv σ) (v : Bits) (t : BitVec 64) (hl : Low t) (bt : BranchType) :
    (do modifyThe St (fun s => { s with BTypeNext := v }); BranchTo 64 ⟨64, t⟩ bt false : M Unit).run σ =
      .ok ((), takenPost { σ with BTypeNext := v } bt t) := by
  simp only [bind_run, modifyThe_run, Outcome.ok_bind']
  exact branchTo_taken { σ with BTypeNext := v } (h.of_fixed rfl) t hl bt false

/-- The `BTYPE` `BR` sets (`GAPS.md`, GAP-7). -/
def brBType (σ : St) (rn : BitVec 5) : Bits :=
  if σ.InGuardedPage = true ∧ ¬ (rn.toNat = 16 ∨ rn.toNat = 17) then Bits.lit 2 3 else Bits.lit 2 1

theorem br_cls (σ : St) (h : Inv σ) (rn : BitVec 5) (hr : rn.toNat < 31 → (σ._R rn.toNat).w = 64)
    (hl : Low (xval σ rn.toNat 64)) :
    (instr_br ⟨32, brRegWord 0 rn⟩).run σ =
      .ok ((), takenPost { σ with BTypeNext := brBType σ rn } .BranchType_INDIR (xval σ rn.toNat 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld_br 0 rn
  unfold instr_br
  simp only [bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  have hu : ({ w := 5, v := rn } : Bits).UInt = (rn.toNat : Int) := rfl
  rw [hu, X_zr_run σ rn 64 (by decide) hr]
  simp only [Outcome.ok_bind', getThe_run, ite_run, Int.reduceToNat]
  have h16 : ((rn.toNat : Int) == 16 || (rn.toNat : Int) == 17) = decide (rn.toNat = 16 ∨ rn.toNat = 17) := by
    by_cases a : rn.toNat = 16 <;> by_cases b : rn.toNat = 17 <;> simp [a, b] <;> omega
  rw [h16]
  generalize hpost : takenPost { σ with BTypeNext := brBType σ rn } .BranchType_INDIR (xval σ rn.toNat 64) = post
  have key : ∀ v, brBType σ rn = v →
      (do modifyThe St (fun s => { s with BTypeNext := v }); BranchTo 64 ⟨64, xval σ rn.toNat 64⟩ .BranchType_INDIR false : M Unit).run σ =
      .ok ((), post) := by
    rintro v hv; rw [← hpost, hv]; exact btype_branch_run σ h _ _ hl _
  unfold brBType at key
  by_cases hg : σ.InGuardedPage = true <;> by_cases hn : rn.toNat = 16 ∨ rn.toNat = 17 <;>
    simp only [hg, hn, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, true_and, not_true,
      not_false_eq_true, false_and] at key ⊢ <;>
    exact key _ rfl

theorem blr_cls (σ : St) (h : Inv σ) (hpc : σ._PC.w = 64) (rn : BitVec 5)
    (hr : rn.toNat < 31 → (σ._R rn.toNat).w = 64) (hl : Low (xval σ rn.toNat 64)) :
    (instr_blr ⟨32, brRegWord 1 rn⟩).run σ =
      .ok ((), linkPost { σ with BTypeNext := Bits.lit 2 2 } .BranchType_INDCALL (σ._PC.v.setWidth 64 + 4)
        (xval σ rn.toNat 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld_br 1 rn
  unfold instr_blr
  simp only [bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  have hu : ({ w := 5, v := rn } : Bits).UInt = (rn.toNat : Int) := rfl
  rw [hu, X_zr_run σ rn 64 (by decide) hr]
  simp only [Outcome.ok_bind', Int.reduceToNat]
  have hg : (GCSPCREnabled ⟨2, 0#2⟩).run σ = .ok (false, σ) := h.noGcs σ rfl
  have hel := h.el0
  have hpost : (do
      modifyThe St fun s => { s with BTypeNext := Bits.lit 2 2 }
      let __do_lift ← PC64
      «X-3» 64 (__do_lift.addInt 4) 30
      BranchTo 64 ⟨64, xval σ rn.toNat 64⟩ BranchType.BranchType_INDCALL false : M Unit).run σ =
      .ok ((), linkPost { σ with BTypeNext := Bits.lit 2 2 } .BranchType_INDCALL (σ._PC.v.setWidth 64 + 4)
        (xval σ rn.toNat 64)) := by
    simp only [bind_run, modifyThe_run, pc64_run, Outcome.ok_bind']
    rw [xw30_run _ _ (by simp [Bits.addInt, hpc])]
    simp only [Outcome.ok_bind']
    rw [addInt4_v _ hpc]
    rw [branchTo_taken]
    · rfl
    · exact h.of_fixed rfl
    · exact hl
  simp only [IsFeatureImplemented, bind_run, getThe_run, pure_run, Outcome.ok_bind']
  cases hf : σ.oracle_IsFeatureImplemented .FEAT_GCS
  · simp only [Bool.false_eq_true, ite_false, pure_run, Outcome.ok_bind']
    exact hpost
  · simp only [ite_true, bind_run, getThe_run, Outcome.ok_bind', hel]
    erw [hg]
    simp only [Outcome.ok_bind', pure_run, Bool.false_eq_true, ite_false]
    exact hpost

theorem ret_cls (σ : St) (h : Inv σ) (rn : BitVec 5)
    (hr : rn.toNat < 31 → (σ._R rn.toNat).w = 64) (hl : Low (xval σ rn.toNat 64)) :
    (instr_ret ⟨32, brRegWord 2 rn⟩).run σ =
      .ok ((), takenPost { σ with BTypeNext := Bits.lit 2 0 } .BranchType_RET (xval σ rn.toNat 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld_br 2 rn
  unfold instr_ret
  simp only [bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  have hu : ({ w := 5, v := rn } : Bits).UInt = (rn.toNat : Int) := rfl
  rw [hu, X_zr_run σ rn 64 (by decide) hr]
  simp only [Outcome.ok_bind', Int.reduceToNat]
  have hg : (GCSPCREnabled ⟨2, 0#2⟩).run σ = .ok (false, σ) := h.noGcs σ rfl
  have hel := h.el0
  have hpost := btype_branch_run σ h (Bits.lit 2 0) (xval σ rn.toNat 64) hl .BranchType_RET
  simp only [IsFeatureImplemented, bind_run, getThe_run, pure_run, Outcome.ok_bind']
  cases hf : σ.oracle_IsFeatureImplemented .FEAT_GCS
  · simp only [Bool.false_eq_true, ite_false, pure_run, Outcome.ok_bind']
    rw [bind_run, pure_run, Outcome.ok_bind']
    simpa only [Bool.false_eq_true, ite_false] using hpost
  · simp only [ite_true, bind_run, getThe_run, Outcome.ok_bind', hel]
    erw [hg]
    simp only [Outcome.ok_bind', pure_run, Bool.false_eq_true, ite_false]
    simpa only [bind_run] using hpost

theorem ofInt_signed (x : BitVec 64) : (Int64.ofInt x.signed).toBitVec = x := by
  simp [BitVec.signed, Int64.toBitVec_ofInt]

theorem getRegOrZr64_eq (regs : Reg64s) (r : RegOrZr .W64) : regs.getRegOrZr r = regs.getRegOrZr64 r.base := by
  obtain ⟨r, _⟩ := r
  simp [Reg64s.getRegOrZr, BitVec.take]

/-- The register-branch post-states are related: Kraken jumps to the register's value. -/
theorem kraken_br [Kraken.Labels] (r : RegOrZr .W64) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .BR r⟩ s p).All post ↔
      post ⟨s, Int64.ofInt (s.regs.getRegOrZr r).signed⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All]

theorem kraken_ret [Kraken.Labels] (r : RegOrZr .W64) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .RET r⟩ s p).All post ↔
      post ⟨s, Int64.ofInt (s.regs.getRegOrZr r).signed⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All]

theorem kraken_blr [Kraken.Labels] (r : RegOrZr .W64) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .BLR r⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setXReg .X30 p.upper.toBitVec }, Int64.ofInt (s.regs.getRegOrZr r).signed⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All, MachineData.setRegOrZr,
    Reg64s.setRegOrZr, Reg64s.setRegOrZr64]

/-- The spec's target for a register branch is Kraken's. -/
theorem reg_target (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr .W64) :
    xval σ (zrField r).toNat 64 = (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec := by
  rw [ofInt_signed, getRegOrZr64_eq, xval_zr s pc σ hrel r]

theorem arm_br (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr .W64)
    (hl : Low (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec) :
    Arm.run ⟨.instr_br, brRegWord 0 (zrField r)⟩ σ =
      .ok ((), takenPost { σ with BTypeNext := brBType σ (zrField r) } .BranchType_INDIR
        (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec) := by
  rw [arm_run_of ⟨.instr_br, brRegWord 0 (zrField r)⟩ σ _ (matches_br 0 _ _ (.inl ⟨rfl, rfl⟩))
    (by
      have hz := zr_R _ (rel_R s pc σ hrel) r
      simp only [Cls.run]
      exact br_cls { σ with krakenBranched := false } (h.of_fixed rfl) (zrField r) hz
        (by show Low (xval σ (zrField r).toNat 64); rw [reg_target s pc σ hrel r]; exact hl))]
  simp only [takenPost, ite_true]
  rw [← reg_target s pc σ hrel r]
  rfl

theorem arm_ret (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr .W64)
    (hl : Low (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec) :
    Arm.run ⟨.instr_ret, brRegWord 2 (zrField r)⟩ σ =
      .ok ((), takenPost { σ with BTypeNext := Bits.lit 2 0 } .BranchType_RET
        (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec) := by
  rw [arm_run_of ⟨.instr_ret, brRegWord 2 (zrField r)⟩ σ _ (matches_br 2 _ _ (.inr (.inr ⟨rfl, rfl⟩)))
    (by
      have hz := zr_R _ (rel_R s pc σ hrel) r
      simp only [Cls.run]
      exact ret_cls { σ with krakenBranched := false } (h.of_fixed rfl) (zrField r) hz
        (by show Low (xval σ (zrField r).toNat 64); rw [reg_target s pc σ hrel r]; exact hl))]
  simp only [takenPost, ite_true]
  rw [← reg_target s pc σ hrel r]
  rfl

theorem arm_blr (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr .W64)
    (hl : Low (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec) :
    Arm.run ⟨.instr_blr, brRegWord 1 (zrField r)⟩ σ =
      .ok ((), linkPost { σ with BTypeNext := Bits.lit 2 2 } .BranchType_INDCALL (pc.toBitVec + 4)
        (Int64.ofInt (s.regs.getRegOrZr r).signed).toBitVec) := by
  obtain ⟨hpcv, hpcw⟩ := pc_v s pc σ hrel
  rw [arm_run_of ⟨.instr_blr, brRegWord 1 (zrField r)⟩ σ _ (matches_br 1 _ _ (.inr (.inl ⟨rfl, rfl⟩)))
    (by
      have hz := zr_R _ (rel_R s pc σ hrel) r
      simp only [Cls.run]
      exact blr_cls { σ with krakenBranched := false } (h.of_fixed rfl) hpcw (zrField r) hz
        (by show Low (xval σ (zrField r).toNat 64); rw [reg_target s pc σ hrel r]; exact hl))]
  simp only [linkPost, takenPost, ite_true]
  rw [← reg_target s pc σ hrel r, ← hpcv]
  rfl

theorem taken_ok' (s : MachineData) (pc : Int64) (σ : St) (h : Inv σ) (hrel : Rel ⟨s, pc⟩ σ) (bt : BranchType)
    (v : Bits) (t : Int64) :
    Inv (takenPost { σ with BTypeNext := v } bt t.toBitVec) ∧
      (takenPost { σ with BTypeNext := v } bt t.toBitVec).fixed = σ.fixed ∧
      Rel ⟨s, t⟩ (takenPost { σ with BTypeNext := v } bt t.toBitVec) :=
  ⟨h.of_fixed rfl, rfl, ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, rfl, hrel.mem, hrel.memLow⟩⟩

theorem link_ok' (s : MachineData) (pc : Int64) (σ : St) (h : Inv σ) (hrel : Rel ⟨s, pc⟩ σ) (bt : BranchType)
    (v : Bits) (lr t : Int64) :
    Inv (linkPost { σ with BTypeNext := v } bt lr.toBitVec t.toBitVec) ∧
      (linkPost { σ with BTypeNext := v } bt lr.toBitVec t.toBitVec).fixed = σ.fixed ∧
      Rel ⟨{ s with regs := s.regs.setXReg .X30 lr.toBitVec }, t⟩
        (linkPost { σ with BTypeNext := v } bt lr.toBitVec t.toBitVec) := by
  have hrel' : Rel ⟨s, pc⟩ { σ with BTypeNext := v } :=
    ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, hrel.pc, hrel.mem, hrel.memLow⟩
  exact link_ok s pc { σ with BTypeNext := v } (h.of_fixed rfl) hrel' bt lr t

theorem br_sound [Kraken.Labels] (r : RegOrZr .W64) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BR r⟩ (·.interp! p)) : SoundFor ⟨.W64, .BR r⟩ e p := by
  simp only [encode, List.mem_singleton] at he; subst he
  intro s σ post hs hk
  rw [kraken_br] at hk
  rw [arm_br σ hs.inv s _ hs.rel r hk.1]
  obtain ⟨hi, hfx, hr⟩ := taken_ok' s _ σ hs.inv hs.rel .BranchType_INDIR (brBType σ (zrField r)) _
  exact ⟨hi, hfx, _, hr, hk.2⟩

theorem br_complete [Kraken.Labels] (r : RegOrZr .W64) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BR r⟩ (·.interp! p)) : CompleteFor ⟨.W64, .BR r⟩ e p := by
  simp only [encode, List.mem_singleton] at he; subst he
  intro s σ post hs harm
  rw [kraken_br]
  intro hl
  rw [arm_br σ hs.inv s _ hs.rel r hl] at harm
  exact harm _ (taken_ok' s _ σ hs.inv hs.rel _ _ _).2.2

theorem ret_sound [Kraken.Labels] (r : RegOrZr .W64) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .RET r⟩ (·.interp! p)) : SoundFor ⟨.W64, .RET r⟩ e p := by
  simp only [encode, List.mem_singleton] at he; subst he
  intro s σ post hs hk
  rw [kraken_ret] at hk
  rw [arm_ret σ hs.inv s _ hs.rel r hk.1]
  obtain ⟨hi, hfx, hr⟩ := taken_ok' s _ σ hs.inv hs.rel .BranchType_RET (Bits.lit 2 0) _
  exact ⟨hi, hfx, _, hr, hk.2⟩

theorem ret_complete [Kraken.Labels] (r : RegOrZr .W64) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .RET r⟩ (·.interp! p)) : CompleteFor ⟨.W64, .RET r⟩ e p := by
  simp only [encode, List.mem_singleton] at he; subst he
  intro s σ post hs harm
  rw [kraken_ret]
  intro hl
  rw [arm_ret σ hs.inv s _ hs.rel r hl] at harm
  exact harm _ (taken_ok' s _ σ hs.inv hs.rel _ _ _).2.2

theorem blr_sound [Kraken.Labels] (r : RegOrZr .W64) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BLR r⟩ (·.interp! p)) : SoundFor ⟨.W64, .BLR r⟩ e p := by
  simp only [encode, List.mem_singleton] at he; subst he
  intro s σ post hs hk
  rw [kraken_blr] at hk
  rw [arm_blr σ hs.inv s _ hs.rel r hk.1, lr_eq p hs.len]
  obtain ⟨hi, hfx, hr⟩ := link_ok' s _ σ hs.inv hs.rel .BranchType_INDCALL (Bits.lit 2 2) p.upper _
  exact ⟨hi, hfx, _, hr, hk.2⟩

theorem blr_complete [Kraken.Labels] (r : RegOrZr .W64) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .BLR r⟩ (·.interp! p)) : CompleteFor ⟨.W64, .BLR r⟩ e p := by
  simp only [encode, List.mem_singleton] at he; subst he
  intro s σ post hs harm
  rw [kraken_blr]
  intro hl
  rw [arm_blr σ hs.inv s _ hs.rel r hl, lr_eq p hs.len] at harm
  exact harm _ (link_ok' s _ σ hs.inv hs.rel _ _ _ _).2.2

/-- The state after a branch not taken: the PC advances by 4. -/
def fallPost (σ : St) : St := { σ with «_PC» := σ._PC.add (Bits.lit 64 4), krakenBranched := false }

theorem fall_ok (s : MachineData) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hrel : Rel ⟨s, p.lower⟩ σ)
    (hlen : p.upper = p.lower + 4) :
    Inv (fallPost σ) ∧ (fallPost σ).fixed = σ.fixed ∧ Rel ⟨s, p.upper⟩ (fallPost σ) := by
  refine ⟨h.of_fixed rfl, rfl, ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, ?_, hrel.mem, hrel.memLow⟩⟩
  simp only [fallPost]
  rw [hrel.pc]
  simp only [Bits.add, Bits.lit, Bits.like, bits64, hlen, Int64.toBitVec_add]
  rfl

theorem matches_bc (imm19 : BitVec 19) (cond : BitVec 4) :
    (Cls.encodings .instr_b_cond).any (·.matches (bCondWord imm19 cond)) = true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
  ext i hi
  simp only [bCondWord, BitVec.getElem_and, BitVec.getElem_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- `ConditionHolds` on the 16 encodings, for flags given as booleans: checked by evaluation. -/
theorem condHolds_bits (cc : CondCode) (n z c v : Bool) (σ : St) (hn : σ.PSTATE.N = bit n) (hz : σ.PSTATE.Z = bit z)
    (hc : σ.PSTATE.C = bit c) (hv : σ.PSTATE.V = bit v) :
    (ConditionHolds ⟨4, BitVec.ofNat 4 cc.num⟩).run σ = .ok (cc.interp ⟨n, z, c, v⟩, σ) := by
  obtain ⟨B1, B2, B3, B4, B5, B5', P, B6⟩ := σ
  obtain ⟨N, Z, C, V⟩ := P
  simp only at hn hz hc hv
  subst hn hz hc hv
  cases cc <;> cases n <;> cases z <;> cases c <;> cases v <;> rfl

theorem condHolds_run (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (cc : CondCode) :
    (ConditionHolds ⟨4, BitVec.ofNat 4 cc.num⟩).run σ = .ok (cc.interp s.status, σ) := by
  exact condHolds_bits cc _ _ _ _ σ hrel.n hrel.z hrel.c hrel.v

/-- `PC64` read and passed on. -/
theorem pc64_bind_run (σ : St) (F : Bits → M Unit) :
    (do let x ← PC64; F x : M Unit).run σ = (F σ._PC).run σ := rfl

/-- The shared tail of a conditional branch, not taken. Proved by rewriting rather than `simp`: the
kernel would otherwise unfold `BranchNotTaken` and `BranchTo` to check the result. -/
theorem condTail_false (σ : St) (h : Inv σ) (off : BitVec 64) :
    (if false = true then do
        let __do_lift ← PC64
        BranchTo 64 (__do_lift.add ⟨64, off⟩) BranchType.BranchType_DIR true
      else BranchNotTaken BranchType.BranchType_DIR true : M Unit).run σ =
      arbIf (!false && σ.oracle_IsFeatureImplemented .FEAT_SPE)
        (.ok ((), if false then takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + off) else σ)) := by
  have e := branchNotTaken_run σ h BranchType.BranchType_DIR true
  rw [ite_cond_eq_false _ _ (by decide), Bool.not_false, Bool.true_and]
  rw [ite_cond_eq_false (α := St) _ _ (by decide)]
  exact e

/-- The shared tail of a conditional branch, taken (by rewriting, as for `condTail_false`). -/
theorem condTail_true (σ : St) (h : Inv σ) (hpcw : σ._PC.w = 64) (off : BitVec 64)
    (hl : Low (σ._PC.v.setWidth 64 + off)) :
    (if true = true then do
        let __do_lift ← PC64
        BranchTo 64 (__do_lift.add ⟨64, off⟩) BranchType.BranchType_DIR true
      else BranchNotTaken BranchType.BranchType_DIR true : M Unit).run σ =
      arbIf (!true && σ.oracle_IsFeatureImplemented .FEAT_SPE)
        (.ok ((), if true then takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + off) else σ)) := by
  have ht : (σ._PC.add ⟨64, off⟩) = ⟨64, σ._PC.v.setWidth 64 + off⟩ := by
    generalize σ._PC = pc at hpcw ⊢
    obtain ⟨pw, pv⟩ := pc
    simp only at hpcw; subst hpcw
    simp [Bits.add, Bits.like]
  rw [if_pos rfl, if_pos (α := St) rfl, Bool.not_true, Bool.false_and, arbIf_false,
    pc64_bind_run (F := fun x => BranchTo 64 (x.add ⟨64, off⟩) BranchType.BranchType_DIR true)]
  rw [ht]
  exact branchTo_run σ h _ rfl (by simpa using hl) _ _

/-- The shared tail of a conditional branch: branch when `b` (to a `Low` target), else fall
through. -/
theorem condTail_run (σ : St) (h : Inv σ) (hpcw : σ._PC.w = 64) (b : Bool) (off : BitVec 64)
    (hl : b = true → Low (σ._PC.v.setWidth 64 + off)) :
    (if b = true then do
        let __do_lift ← PC64
        BranchTo 64 (__do_lift.add ⟨64, off⟩) BranchType.BranchType_DIR true
      else BranchNotTaken BranchType.BranchType_DIR true : M Unit).run σ =
      arbIf (!b && σ.oracle_IsFeatureImplemented .FEAT_SPE)
        (.ok ((), if b then takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + off) else σ)) := by
  cases b
  · exact condTail_false σ h off
  · exact condTail_true σ h hpcw off (hl rfl)

theorem bc_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    (imm19 : BitVec 19) (cc : CondCode)
    (hl : cc.interp s.status = true → Low (σ._PC.v.setWidth 64 + (imm19 ++ 0#2).signExtend 64)) :
    (instr_b_cond ⟨32, bCondWord imm19 (BitVec.ofNat 4 cc.num)⟩).run σ =
      arbIf (!cc.interp s.status && σ.oracle_IsFeatureImplemented .FEAT_SPE) (.ok ((), if cc.interp s.status then
        takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + (imm19 ++ 0#2).signExtend 64) else σ)) := by
  obtain ⟨f1, f2, f3⟩ := fld_bc imm19 (BitVec.ofNat 4 cc.num)
  obtain ⟨hpcv, hpcw⟩ := pc_v s pc σ hrel
  unfold instr_b_cond
  simp only [bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, pure_run, Outcome.ok_bind']
  rw [show ({ w := 19, v := imm19 } : Bits).concat (Bits.lit 2 0) = ⟨21, imm19 ++ 0#2⟩ from rfl, SE21]
  simp only [Outcome.ok_bind']
  rw [condHolds_run σ s pc hrel cc]
  simp only [Outcome.ok_bind']
  exact condTail_run σ h hpcw _ _ hl

/-- Soundness and completeness of a conditional branch, from the spec's and Kraken's outcomes:
both take the branch, to the same target, exactly when `b` holds of Kraken's state. -/
theorem cond_matches [Kraken.Labels] {w} (op : Operation w) (b : MachineData → Bool) (t : ConstExpr)
    (p : Std.Rco Int64) (e : Enc) (bt : BranchType) (k : Nat) (hk : 2 ≤ k) (hk2 : k + 2 ≤ 64)
    (hf : offsetFits k (branchOffset (·.interp! p) t) = true)
    (harm : ∀ s σ, Setting s p σ → (b s = true → Low (σ._PC.v.setWidth 64 +
        (offsetField k (branchOffset (·.interp! p) t) ++ 0#2).signExtend 64)) →
      ∃ c, Arm.run e σ = arbIf c (.ok ((), if b s then takenPost σ bt
        (σ._PC.v.setWidth 64 + (offsetField k (branchOffset (·.interp! p) t) ++ 0#2).signExtend 64)
        else fallPost σ)))
    (hkr : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, op⟩ s p).All post ↔
        post ⟨s, if b s then t.evalBranchTarget p else p.upper⟩) :
    SoundFor ⟨w, op⟩ e p ∧ CompleteFor ⟨w, op⟩ e p := by
  have key : ∀ s σ, Setting s p σ → (b s = true → Low (t.evalBranchTarget p).toBitVec) → ∃ c,
      Arm.run e σ = arbIf c (.ok ((), if b s then takenPost σ bt (t.evalBranchTarget p).toBitVec
        else fallPost σ)) := by
    intro s σ hs hl
    have ht := branch_target t p s σ hs k hk hk2 hf
    obtain ⟨c, hc⟩ := harm s σ hs (fun hb => by rw [ht]; exact hl hb)
    refine ⟨c, ?_⟩
    rw [hc, ht]
  have post_ok : ∀ s σ, Setting s p σ →
      Inv (if b s then takenPost σ bt (t.evalBranchTarget p).toBitVec else fallPost σ) ∧
      (if b s then takenPost σ bt (t.evalBranchTarget p).toBitVec else fallPost σ).fixed = σ.fixed ∧
      Rel ⟨s, if b s then t.evalBranchTarget p else p.upper⟩
        (if b s then takenPost σ bt (t.evalBranchTarget p).toBitVec else fallPost σ) := by
    intro s σ hs
    cases b s
    · exact fall_ok s p σ hs.inv hs.rel hs.len
    · exact taken_ok s _ σ hs.inv hs.rel bt _
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs ha => ?_⟩
  · rw [hkr] at hk
    obtain ⟨c, hc⟩ := key s σ hs (fun hb => by simpa [hb] using hk.1)
    rw [hc, arbIf_All]
    obtain ⟨hi, hfx, hr⟩ := post_ok s σ hs
    exact ⟨hi, hfx, _, hr, hk.2⟩
  · rw [hkr]
    intro hl
    obtain ⟨c, hc⟩ := key s σ hs.toSetting (fun hb => by simpa [hb] using hl)
    rw [hc, arbIf_All] at ha
    exact ha _ (post_ok s σ hs.toSetting).2.2

theorem arm_run_cond (e : Enc) (σ : St) (c b : Bool) (bt : BranchType) (t : BitVec 64)
    (hm : e.cls.encodings.any (·.matches e.word) = true)
    (h : (e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false } = arbIf c
      (.ok ((), if b then takenPost { σ with krakenBranched := false } bt t else { σ with krakenBranched := false }))) :
    ∃ c, Arm.run e σ = arbIf c (.ok ((), if b then takenPost σ bt t else fallPost σ)) := by
  refine ⟨c, ?_⟩
  rw [arm_run_of' e σ _ c hm h]
  cases b <;> rfl

theorem rel_kb (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) :
    Rel ⟨s, pc⟩ { σ with krakenBranched := false } :=
  ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, hrel.pc, hrel.mem, hrel.memLow⟩

theorem encode_bc [Kraken.Labels] (cc : CondCode) (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .B_cond cc t⟩ (·.interp! p)) :
    offsetFits 19 (branchOffset (·.interp! p) t) ∧
    e = ⟨.instr_b_cond, bCondWord (offsetField 19 (branchOffset (·.interp! p) t)) (BitVec.ofNat 4 cc.num)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem bc_matches [Kraken.Labels] (cc : CondCode) (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .B_cond cc t⟩ (·.interp! p)) :
    SoundFor ⟨.W64, .B_cond cc t⟩ e p ∧ CompleteFor ⟨.W64, .B_cond cc t⟩ e p := by
  obtain ⟨hf, rfl⟩ := encode_bc cc t p e he
  refine cond_matches _ (fun s => cc.interp s.status) t p _ .BranchType_DIR 19 (by decide) (by decide) hf ?_ ?_
  · intro s σ hs hl
    exact arm_run_cond _ σ _ _ _ _ (matches_bc _ _)
      (by
        have hr := rel_kb s _ σ hs.rel
        simp only [Cls.run]
        exact bc_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ hr _ cc hl)
  · intro s post
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp]
    cases cc.interp s.status <;> simp [Kraken.Effects.All]

/-- The register value Kraken reads, zero-extended, is the spec's at the operand width. -/
theorem xval_w {w} (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr w) :
    xval σ (zrField r).toNat w.bits = s.regs.getRegOrZr r := by
  have h64 := xval_zr s pc σ hrel r
  simp only [Reg64s.getRegOrZr, BitVec.take]
  rw [← h64]
  simp only [xval]
  split
  · simp
  · ext i hi
    cases w
    · simp only [RegWidth.bits, MemWidth.bits] at hi ⊢; simp [BitVec.getElem_setWidth]; intro; omega
    · simp only [RegWidth.bits] at hi ⊢; simp [BitVec.getElem_extractLsb', BitVec.getElem_setWidth]

theorem isZero_run (σ : St) (n : Nat) (x : BitVec n) :
    (IsZero n ⟨n, x⟩).run σ = .ok (x == 0, σ) := by
  simp [IsZero, «Zeros-1», Asl.Int.slice, Bits.eq]
  cases h : x == 0#n
  · have h' : x ≠ 0#n := by simpa using h
    have : x.toNat ≠ 0 := fun e => h' (BitVec.eq_of_toNat_eq (by simpa using e))
    simpa using this
  · have h' : x = 0#n := by simpa using h
    subst h'; simp

theorem matches_cb (sf op : BitVec 1) (imm19 : BitVec 19) (rt : BitVec 5) (cls : Cls)
    (hc : cls = .instr_cbz ∧ op = 0 ∨ cls = .instr_cbnz ∧ op = 1) :
    cls.encodings.any (·.matches (cbWord sf op imm19 rt)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hsf with rfl | rfl <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq]
  · left; ext i hi; simp only [cbWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · right; ext i hi; simp only [cbWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · left; ext i hi; simp only [cbWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · right; ext i hi; simp only [cbWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem X_w_run {w : RegWidth} (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr w) :
    (X (w.bits : Int) ((zrField r).toNat : Int)).run σ = .ok (⟨w.bits, s.regs.getRegOrZr r⟩, σ) := by
  have hz := zr_R _ (rel_R s pc σ hrel) r
  rw [X_zr_run σ (zrField r) w.bits (by cases w <;> decide) hz]
  simp only [Int.toNat_natCast, xval_w s pc σ hrel r]

theorem cb_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (imm19 : BitVec 19) (r : RegOrZr w) (op : BitVec 1) (cls : Cls)
    (hc : cls = .instr_cbz ∧ op = 0 ∨ cls = .instr_cbnz ∧ op = 1)
    (hl : ((op == 1) != (s.regs.getRegOrZr r == 0)) = true →
      Low (σ._PC.v.setWidth 64 + (imm19 ++ 0#2).signExtend 64)) :
    (cls.run ⟨32, cbWord (sfBit w) op imm19 (zrField r)⟩).run σ =
      arbIf (!((op == 1) != (s.regs.getRegOrZr r == 0)) && σ.oracle_IsFeatureImplemented .FEAT_SPE)
        (.ok ((), if (op == 1) != (s.regs.getRegOrZr r == 0) then
        takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + (imm19 ++ 0#2).signExtend 64) else σ)) := by
  obtain ⟨f1, f2, f3, f4⟩ := fld_cb (sfBit w) op imm19 (zrField r)
  obtain ⟨hpcv, hpcw⟩ := pc_v s pc σ hrel
  have hz := zr_R _ (rel_R s pc σ hrel) r
  have hx := xval_w s pc σ hrel r
  have ht : (σ._PC.add ⟨64, BitVec.signExtend 64 (imm19 ++ 0#2)⟩) =
      ⟨64, σ._PC.v.setWidth 64 + (imm19 ++ 0#2).signExtend 64⟩ := by
    generalize σ._PC = pc at hpcw ⊢
    obtain ⟨pw, pv⟩ := pc
    simp only at hpcw; subst hpcw
    simp [Bits.add, Bits.like]
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) ∧ (w.bits = 32 ∨ w.bits = 64) := by
    cases w <;> decide
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Cls.run]; unfold instr_cbz
    simp only [bind_run, pure_run, Outcome.ok_bind']
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, pure_run, Outcome.ok_bind']
    rw [show ({ w := 19, v := imm19 } : Bits).concat (Bits.lit 2 0) = ⟨21, imm19 ++ 0#2⟩ from rfl]
    have hu : ({ w := 5, v := zrField r } : Bits).UInt = ((zrField r).toNat : Int) := rfl
    have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
      simp [shl, Bits.UInt, hds.1]
    rw [hu, hs]
    simp only [pure_run, Outcome.ok_bind', SE21, bind_run]
    rw [X_w_run σ s pc hrel r]
    simp only [Outcome.ok_bind', isZero_run]
    rw [condTail_run σ h hpcw]
    · simp
    · intro hb; apply hl; simpa using hb
  · simp only [Cls.run]; unfold instr_cbnz
    simp only [bind_run, pure_run, Outcome.ok_bind']
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, pure_run, Outcome.ok_bind']
    rw [show ({ w := 19, v := imm19 } : Bits).concat (Bits.lit 2 0) = ⟨21, imm19 ++ 0#2⟩ from rfl]
    have hu : ({ w := 5, v := zrField r } : Bits).UInt = ((zrField r).toNat : Int) := rfl
    have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
      simp [shl, Bits.UInt, hds.1]
    rw [hu, hs]
    simp only [pure_run, Outcome.ok_bind', SE21, bind_run]
    rw [X_w_run σ s pc hrel r]
    simp only [Outcome.ok_bind', isZero_run]
    have e := condTail_run σ h hpcw (!(s.regs.getRegOrZr r == 0)) (BitVec.signExtend 64 (imm19 ++ 0#2))
      (fun hb => hl (by simpa using hb))
    rw [e]
    simp

theorem cb_matches_of [Kraken.Labels] {w : RegWidth} (r : RegOrZr w) (t : ConstExpr) (p : Std.Rco Int64)
    (op : BitVec 1) (cls : Cls) (hc : cls = .instr_cbz ∧ op = 0 ∨ cls = .instr_cbnz ∧ op = 1)
    (o : Operation w)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
        post ⟨s, if (op == 1) != (s.regs.getRegOrZr r == 0) then t.evalBranchTarget p else p.upper⟩)
    (hf : offsetFits 19 (branchOffset (·.interp! p) t) = true) :
    SoundFor ⟨w, o⟩ ⟨cls, cbWord (sfBit w) op (offsetField 19 (branchOffset (·.interp! p) t)) (zrField r)⟩ p ∧
    CompleteFor ⟨w, o⟩ ⟨cls, cbWord (sfBit w) op (offsetField 19 (branchOffset (·.interp! p) t)) (zrField r)⟩ p := by
  refine cond_matches _ (fun s => (op == 1) != (s.regs.getRegOrZr r == 0)) t p _ .BranchType_DIR 19
    (by decide) (by decide) hf ?_ hk
  intro s σ hs hl
  exact arm_run_cond _ σ _ _ _ _ (matches_cb _ _ _ _ _ hc)
    (by
      have hr := rel_kb s _ σ hs.rel
      exact cb_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ hr _ r op cls hc hl)

theorem cbz_matches [Kraken.Labels] {w : RegWidth} (r : RegOrZr w) (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .CBZ r t⟩ (·.interp! p)) :
    SoundFor ⟨w, .CBZ r t⟩ e p ∧ CompleteFor ⟨w, .CBZ r t⟩ e p := by
  simp only [encode] at he
  split at he
  · rename_i hf
    obtain rfl := List.mem_singleton.mp he
    refine cb_matches_of r t p 0 _ (.inl ⟨rfl, rfl⟩) _ ?_ hf
    intro s post
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp]
    cases h : s.regs.getRegOrZr r == 0 <;> simp_all [Kraken.Effects.All]
  · simp at he

theorem cbnz_matches [Kraken.Labels] {w : RegWidth} (r : RegOrZr w) (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨w, .CBNZ r t⟩ (·.interp! p)) :
    SoundFor ⟨w, .CBNZ r t⟩ e p ∧ CompleteFor ⟨w, .CBNZ r t⟩ e p := by
  simp only [encode] at he
  split at he
  · rename_i hf
    obtain rfl := List.mem_singleton.mp he
    refine cb_matches_of r t p 1 _ (.inr ⟨rfl, rfl⟩) _ ?_ hf
    intro s post
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp]
    cases h : s.regs.getRegOrZr r == 0 <;> simp_all [Kraken.Effects.All]
  · simp at he

theorem xval_bit {w : RegWidth} (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (r : RegOrZr w)
    (d bit : Nat) (hd : bit < d) (hw : bit < w.bits) :
    (xval σ (zrField r).toNat d).getLsbD bit = (s.regs.getRegOrZr r).getLsbD bit := by
  have h64 := xval_zr s pc σ hrel r
  simp only [Reg64s.getRegOrZr, BitVec.take, ← h64, xval]
  split
  · simp
  · have hw64 : bit < 64 := by cases w <;> simp_all [RegWidth.bits, MemWidth.bits] <;> omega
    simp [BitVec.getLsbD_setWidth, hd, hw, hw64]

theorem tb_fields (bit : Nat) (hb : bit < 64) :
    (BitVec.ofNat 1 (bit / 32)).toNat = bit / 32 ∧
    (BitVec.ofNat 1 (bit / 32) ++ BitVec.ofNat 5 bit).toNat = bit := by
  revert bit
  decide +kernel

theorem matches_tb (b5 op : BitVec 1) (b40 : BitVec 5) (imm14 : BitVec 14) (rt : BitVec 5) (cls : Cls)
    (hc : cls = .instr_tbz ∧ op = 0 ∨ cls = .instr_tbnz ∧ op = 1) :
    cls.encodings.any (·.matches (tbWord b5 op b40 imm14 rt)) = true := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
    ext i hi
    simp only [tbWord, BitVec.getElem_and, BitVec.getElem_append]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem tb_cls (σ : St) (h : Inv σ) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (imm14 : BitVec 14) (r : RegOrZr w) (bit : Nat) (hb : bit < w.bits) (op : BitVec 1) (cls : Cls)
    (hc : cls = .instr_tbz ∧ op = 0 ∨ cls = .instr_tbnz ∧ op = 1)
    (hl : ((op == 1) == (s.regs.getRegOrZr r).getLsbD bit) = true →
      Low (σ._PC.v.setWidth 64 + (imm14 ++ 0#2).signExtend 64)) :
    (cls.run ⟨32, tbWord (BitVec.ofNat 1 (bit / 32)) op (BitVec.ofNat 5 bit) imm14 (zrField r)⟩).run σ =
      arbIf (!((op == 1) == (s.regs.getRegOrZr r).getLsbD bit) && σ.oracle_IsFeatureImplemented .FEAT_SPE)
        (.ok ((), if (op == 1) == (s.regs.getRegOrZr r).getLsbD bit then
        takenPost σ .BranchType_DIR (σ._PC.v.setWidth 64 + (imm14 ++ 0#2).signExtend 64) else σ)) := by
  have hb64 : bit < 64 := by cases w <;> simp_all [RegWidth.bits, MemWidth.bits] <;> omega
  obtain ⟨hb5, hbp⟩ := tb_fields bit hb64
  obtain ⟨f1, f2, f3, f4, f5⟩ := fld_tb (BitVec.ofNat 1 (bit / 32)) op (BitVec.ofNat 5 bit) imm14 (zrField r)
  obtain ⟨hpcv, hpcw⟩ := pc_v s pc σ hrel
  have hz := zr_R _ (rel_R s pc σ hrel) r
  -- The operand width the spec reads: 32 for bits below 32, else 64.
  have hd : (32 : Int) * 2 ^ (bit / 32) = ((32 * 2 ^ (bit / 32) : Nat) : Int) ∧
      (32 * 2 ^ (bit / 32) = 32 ∨ 32 * 2 ^ (bit / 32) = 64) ∧ bit < 32 * 2 ^ (bit / 32) := by
    have : bit / 32 = 0 ∨ bit / 32 = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] <;> refine ⟨by norm_cast, by decide, by omega⟩
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Cls.run]
    first | unfold instr_tbz | unfold instr_tbnz
    simp only [bind_run, pure_run, Outcome.ok_bind']
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_run, Outcome.ok_bind']
    rw [show ({ w := 14, v := imm14 } : Bits).concat (Bits.lit 2 0) = ⟨16, imm14 ++ 0#2⟩ from rfl]
    have hu : ({ w := 5, v := zrField r } : Bits).UInt = ((zrField r).toNat : Int) := rfl
    have hs : (shl 32 ({ w := 1, v := BitVec.ofNat 1 (bit / 32) } : Bits).UInt : M Int) =
        pure ((32 * 2 ^ (bit / 32) : Nat) : Int) := by
      simp only [shl, Bits.UInt, hb5]; rw [if_pos (by omega)]; congr 1
    have hbp' : ({ w := 1, v := BitVec.ofNat 1 (bit / 32) } : Bits).concat ⟨5, BitVec.ofNat 5 bit⟩ =
        ⟨6, BitVec.ofNat 1 (bit / 32) ++ BitVec.ofNat 5 bit⟩ := rfl
    rw [hu, hs, hbp']
    simp only [pure_run, Outcome.ok_bind', SE16, bind_run]
    rw [X_zr_run σ (zrField r) _ (by rcases hd.2.1 with e | e <;> rw [e] <;> decide) hz]
    simp only [Outcome.ok_bind', Int.toNat_natCast, Bits.UInt, hbp]
    have hsl : (({ w := 32 * 2 ^ (bit / 32), v := xval σ (zrField r).toNat (32 * 2 ^ (bit / 32)) } : Bits).slice
        (bit : Int) 1 : M Bits) = pure ⟨1, BitVec.ofBool ((s.regs.getRegOrZr r).getLsbD bit)⟩ := by
      simp only [Bits.slice_eq]
      rw [if_pos (by omega)]
      congr 2
      ext i hi
      have : i = 0 := by omega
      subst this
      simp [xval_bit s pc σ hrel r _ bit hd.2.2 hb]
    rw [hsl]
    simp only [pure_run, Outcome.ok_bind']
    have q0 : ({ w := 1, v := 0#1 } : Bits).eq (Bits.lit 1 0) = true := rfl
    have q1 : ({ w := 1, v := 1#1 } : Bits).eq (Bits.lit 1 0) = false := rfl
    have e1 := fun hl' : Low (σ._PC.v.setWidth 64 + BitVec.signExtend 64 (imm14 ++ 0#2)) =>
      condTail_run σ h hpcw true (BitVec.signExtend 64 (imm14 ++ 0#2)) (fun _ => hl')
    have e0 := condTail_run σ h hpcw false (BitVec.signExtend 64 (imm14 ++ 0#2)) (fun h => absurd h (by decide))
    simp only [ite_true, Bool.false_eq_true, ite_false, bind_run] at e1 e0
    cases hbit : (s.regs.getRegOrZr r).getLsbD bit <;>
      simp only [BitVec.ofBool_true, BitVec.ofBool_false, q0, q1, ite_true, ite_false, Bool.false_eq_true,
        Bool.true_eq_false, beq_self_eq_true, beq_iff_eq, show ((0 : BitVec 1) == 1) = false from rfl,
        show ((1 : BitVec 1) == 1) = true from rfl] <;>
      first | exact e1 (hl (by rw [hbit]; decide)) | exact e0

theorem tb_matches_of [Kraken.Labels] {w : RegWidth} (r : RegOrZr w) (bit : Nat) (hb : bit < w.bits)
    (t : ConstExpr) (p : Std.Rco Int64)
    (op : BitVec 1) (cls : Cls) (hc : cls = .instr_tbz ∧ op = 0 ∨ cls = .instr_tbnz ∧ op = 1)
    (o : Operation w)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
        post ⟨s, if (op == 1) == (s.regs.getRegOrZr r).getLsbD bit then t.evalBranchTarget p else p.upper⟩)
    (hf : offsetFits 14 (branchOffset (·.interp! p) t) = true) :
    SoundFor ⟨w, o⟩ ⟨cls, tbWord (BitVec.ofNat 1 (bit / 32)) op (BitVec.ofNat 5 bit)
        (offsetField 14 (branchOffset (·.interp! p) t)) (zrField r)⟩ p ∧
    CompleteFor ⟨w, o⟩ ⟨cls, tbWord (BitVec.ofNat 1 (bit / 32)) op (BitVec.ofNat 5 bit)
        (offsetField 14 (branchOffset (·.interp! p) t)) (zrField r)⟩ p := by
  refine cond_matches _ (fun s => (op == 1) == (s.regs.getRegOrZr r).getLsbD bit) t p _ .BranchType_DIR 14
    (by decide) (by decide) hf ?_ hk
  intro s σ hs hl
  exact arm_run_cond _ σ _ _ _ _ (matches_tb _ _ _ _ _ _ hc)
    (by
      have hr := rel_kb s _ σ hs.rel
      exact tb_cls { σ with krakenBranched := false } (hs.inv.of_fixed rfl) s _ hr _ r bit hb op cls hc hl)

theorem tbz_matches [Kraken.Labels] {w : RegWidth} (r : RegOrZr w) (bit : Nat) (t : ConstExpr) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode ⟨w, .TBZ r bit t⟩ (·.interp! p)) :
    SoundFor ⟨w, .TBZ r bit t⟩ e p ∧ CompleteFor ⟨w, .TBZ r bit t⟩ e p := by
  simp only [encode] at he
  split at he
  · rename_i hf
    obtain rfl := List.mem_singleton.mp he
    refine tb_matches_of r bit hf.1 t p 0 _ (.inl ⟨rfl, rfl⟩) _ ?_ hf.2
    intro s post
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp]
    cases h : (s.regs.getRegOrZr r).getLsbD bit <;> simp_all [Kraken.Effects.All]
  · simp at he

theorem tbnz_matches [Kraken.Labels] {w : RegWidth} (r : RegOrZr w) (bit : Nat) (t : ConstExpr) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode ⟨w, .TBNZ r bit t⟩ (·.interp! p)) :
    SoundFor ⟨w, .TBNZ r bit t⟩ e p ∧ CompleteFor ⟨w, .TBNZ r bit t⟩ e p := by
  simp only [encode] at he
  split at he
  · rename_i hf
    obtain rfl := List.mem_singleton.mp he
    refine tb_matches_of r bit hf.1 t p 1 _ (.inr ⟨rfl, rfl⟩) _ ?_ hf.2
    intro s post
    simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp]
    cases h : (s.regs.getRegOrZr r).getLsbD bit <;> simp_all [Kraken.Effects.All]
  · simp at he

/-! ## The per-instruction theorems -/

theorem b_matches (t : ConstExpr) : MatchesASL ⟨.W64, .B t⟩ :=
  ⟨fun _ p e he => b_sound t p e he, fun _ _ p e he => b_complete t p e he⟩

theorem bl_matches' (t : ConstExpr) : MatchesASL ⟨.W64, .BL t⟩ :=
  ⟨fun _ p e he => bl_sound t p e he, fun _ _ p e he => bl_complete t p e he⟩

theorem br_matches (r : RegOrZr .W64) : MatchesASL ⟨.W64, .BR r⟩ :=
  ⟨fun _ p e he => br_sound r p e he, fun _ _ p e he => br_complete r p e he⟩

theorem blr_matches (r : RegOrZr .W64) : MatchesASL ⟨.W64, .BLR r⟩ :=
  ⟨fun _ p e he => blr_sound r p e he, fun _ _ p e he => blr_complete r p e he⟩

theorem ret_matches (r : RegOrZr .W64) : MatchesASL ⟨.W64, .RET r⟩ :=
  ⟨fun _ p e he => ret_sound r p e he, fun _ _ p e he => ret_complete r p e he⟩

theorem b_cond_matches (cc : CondCode) (t : ConstExpr) : MatchesASL ⟨.W64, .B_cond cc t⟩ :=
  ⟨fun _ p e he => (bc_matches cc t p e he).1, fun _ _ p e he => (bc_matches cc t p e he).2⟩

theorem cbz_matches' {w} (r : RegOrZr w) (t : ConstExpr) : MatchesASL ⟨w, .CBZ r t⟩ :=
  ⟨fun _ p e he => (cbz_matches r t p e he).1, fun _ _ p e he => (cbz_matches r t p e he).2⟩

theorem cbnz_matches' {w} (r : RegOrZr w) (t : ConstExpr) : MatchesASL ⟨w, .CBNZ r t⟩ :=
  ⟨fun _ p e he => (cbnz_matches r t p e he).1, fun _ _ p e he => (cbnz_matches r t p e he).2⟩

theorem tbz_matches' {w} (r : RegOrZr w) (bit : Nat) (t : ConstExpr) : MatchesASL ⟨w, .TBZ r bit t⟩ :=
  ⟨fun _ p e he => (tbz_matches r bit t p e he).1, fun _ _ p e he => (tbz_matches r bit t p e he).2⟩

theorem tbnz_matches' {w} (r : RegOrZr w) (bit : Nat) (t : ConstExpr) : MatchesASL ⟨w, .TBNZ r bit t⟩ :=
  ⟨fun _ p e he => (tbnz_matches r bit t p e he).1, fun _ _ p e he => (tbnz_matches r bit t p e he).2⟩

end KrakenASL.Proofs.Branch
