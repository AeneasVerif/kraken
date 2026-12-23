module

public import KrakenASL.Proofs.BranchEval
public import KrakenASL.Proofs.Regs

/-! # ADR, ADRP: the spec's step in closed form, and Kraken's agreement with it

Both write a PC-relative address to a register-or-`XZR` (`wr`; field 31 discards the write, as
Kraken's `setRegOrZr64` does for `XZR`). `ADR` adds the sign-extended 21-bit offset to the PC, and
Kraken's result is `evalBranchTarget`, so the branch lemmas (`target_eq`) relate the two. `ADRP` adds
the sign-extended, 4 KiB-scaled offset to the PC's page; Kraken's result is the page of
`evalBranchTarget`, which `adrp_val` relates to the encoder's `adrpOffset`. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Adr

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

theorem fld_adr (op : BitVec 1) (imm21 : BitVec 21) (rd : BitVec 5) :
    ((adrWord op imm21 rd : BitVec 32) >>> 31).setWidth 1 = op ∧
    ((adrWord op imm21 rd : BitVec 32) >>> 29).setWidth 2 = imm21.extractLsb' 0 2 ∧
    ((adrWord op imm21 rd : BitVec 32) >>> 5).setWidth 19 = imm21.extractLsb' 2 19 ∧
    ((adrWord op imm21 rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [adrWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb'] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem imm21_split (imm21 : BitVec 21) : imm21.extractLsb' 2 19 ++ imm21.extractLsb' 0 2 = imm21 := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem matches_adr (op : BitVec 1) (imm21 : BitVec 21) (rd : BitVec 5) (cls : Cls)
    (hc : cls = .instr_adr ∧ op = 0 ∨ cls = .instr_adrp ∧ op = 1) :
    cls.encodings.any (·.matches (adrWord op imm21 rd)) = true := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, beq_iff_eq]
    ext i hi
    simp only [adrWord, BitVec.getElem_and, BitVec.getElem_append, BitVec.getElem_extractLsb']
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The state after writing `v` to register field `n`: 31 (`XZR`) discards it. -/
def wr (σ : St) (n : Nat) (v : BitVec 64) : St :=
  if n = 31 then σ else { σ with «_R» := fun j => if j = (n : Int) then ⟨64, v⟩ else σ._R j }

theorem xw_zr_run (s : St) (n : BitVec 5) (v : Bits) (hv : v.w = 64) :
    («X-3» 64 v (n.toNat : Int)).run s = .ok ((), wr s n.toNat (v.v.setWidth 64)) := by
  by_cases h : n.toNat = 31
  · have h1 : ((n.toNat : Nat) : Int) = 31 := by omega
    rw [h1]; simp [«X-3», wr, h, Asl.assert]
  · have := n.isLt
    rw [Xw_run s n.toNat (by omega) 64 (by decide) v (by rw [hv]; rfl)]
    simp [wr, h]

theorem add_v (pc : Bits) (h : pc.w = 64) (x : BitVec 64) :
    pc.add ⟨64, x⟩ = ⟨64, pc.v.setWidth 64 + x⟩ := by
  obtain ⟨pw, pv⟩ := pc
  simp only at h; subst h
  simp [Bits.add, Bits.like]

theorem adr_cls (σ : St) (hpc : σ._PC.w = 64) (imm21 : BitVec 21) (rd : BitVec 5) :
    (instr_adr ⟨32, adrWord 0 imm21 rd⟩).run σ =
      .ok ((), wr σ rd.toNat (σ._PC.v.setWidth 64 + imm21.signExtend 64)) := by
  obtain ⟨f1, f2, f3, f4⟩ := fld_adr 0 imm21 rd
  simp only [instr_adr, bind_run, pure_run, Outcome.ok_bind']
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, pure_run, Outcome.ok_bind', pc64_run]
  rw [show ({ w := 19, v := imm21.extractLsb' 2 19 } : Bits).concat ⟨2, imm21.extractLsb' 0 2⟩ =
    ⟨21, imm21.extractLsb' 2 19 ++ imm21.extractLsb' 0 2⟩ from rfl, imm21_split, SE21]
  simp only [Outcome.ok_bind']
  rw [add_v _ hpc, show ({ w := 5, v := rd } : Bits).UInt = (rd.toNat : Int) from rfl,
    xw_zr_run _ _ _ rfl]
  simp

theorem SE33 (s : St) (x : BitVec 33) :
    («SignExtend-1» 64 33 ⟨33, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) := by
  simp [«SignExtend-1», «Replicate-1», «Ones-1», «Zeros-1», Asl.assert, Asl.Int.slice,
    Bits.concat, Bits.eq, Bits.lit, Bits.not, msb_bit x (by omega)]
  cases hm : x.msb <;> simp [Functor.map]
  all_goals
    simp only [msb_shift x (by omega), hm, ite_true, ite_false, Bool.false_eq_true, Outcome.bind, Function.comp,
      Outcome.ok.injEq, Prod.mk.injEq, and_true, Bits.mk.injEq, true_and]
    apply heq_of_eq
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_signExtend]
    split <;> try simp_all [BitVec.msb_eq_getLsbD_last]
    all_goals simp only [show (2147483647#31) = BitVec.allOnes 31 by decide, BitVec.getElem_allOnes]

/-- The page of a 64-bit PC, as the spec computes it: its bits 12 and up, then 12 zeros. -/
def specPage (pc : BitVec 64) : BitVec 64 := (pc >>> 12).setWidth 52 ++ 0#12

theorem adrp_cls (σ : St) (hpc : σ._PC.w = 64) (imm21 : BitVec 21) (rd : BitVec 5) :
    (instr_adrp ⟨32, adrWord 1 imm21 rd⟩).run σ =
      .ok ((), wr σ rd.toNat (specPage (σ._PC.v.setWidth 64) + (imm21 ++ 0#12).signExtend 64)) := by
  obtain ⟨f1, f2, f3, f4⟩ := fld_adr 1 imm21 rd
  simp only [instr_adrp, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, pure_run, Outcome.ok_bind', pc64_run]
  rw [show ({ w := 19, v := imm21.extractLsb' 2 19 } : Bits).concat ⟨2, imm21.extractLsb' 0 2⟩ =
    ⟨21, imm21.extractLsb' 2 19 ++ imm21.extractLsb' 0 2⟩ from rfl, imm21_split,
    show ((«Zeros-1» 12 : M Bits)) = pure ⟨12, 0⟩ from rfl]
  simp only [pure_run, Outcome.ok_bind', bind_run]
  rw [show ({ w := 21, v := imm21 } : Bits).concat ⟨12, 0⟩ = ⟨33, imm21 ++ 0#12⟩ from rfl, SE33]
  simp only [Outcome.ok_bind']
  generalize σ._PC = pc at hpc ⊢
  obtain ⟨pw, pv⟩ := pc
  simp only at hpc; subst hpc
  simp only [Bits.slice_eq, show (0 ≤ (12 : Int) ∧ 0 ≤ (52 : Int) ∧ (12 : Int) + 52 ≤ ((64 : Nat) : Int)) from by decide,
    Int.reduceToNat]
  simp only [and_self, ite_true, pure_run, Outcome.ok_bind']
  rw [show ({ w := 52, v := (pv >>> 12).setWidth 52 } : Bits).concat ⟨12, 0⟩ = ⟨64, specPage pv⟩ from rfl]
  rw [add_v _ rfl, show ({ w := 5, v := rd } : Bits).UInt = (rd.toNat : Int) from rfl,
    xw_zr_run _ _ _ rfl]
  simp

/-- The state after `ADR`/`ADRP` writes `v` to register field `n` and the PC advances. -/
def adrPost (σ : St) (n : Nat) (v : BitVec 64) : St :=
  { wr σ n v with «_PC» := σ._PC.add (Bits.lit 64 4), krakenBranched := false }

theorem adr_arm (σ : St) (hpc : σ._PC.w = 64) (imm21 : BitVec 21) (rd : BitVec 5) :
    Arm.run ⟨.instr_adr, adrWord 0 imm21 rd⟩ σ =
      .ok ((), adrPost σ rd.toNat (σ._PC.v.setWidth 64 + imm21.signExtend 64)) := by
  rw [arm_run_of ⟨.instr_adr, adrWord 0 imm21 rd⟩ σ _ (matches_adr 0 imm21 rd _ (.inl ⟨rfl, rfl⟩))
    (by simp only [Cls.run]; exact adr_cls { σ with krakenBranched := false } hpc imm21 rd)]
  unfold adrPost wr; split <;> rfl

theorem adrp_arm (σ : St) (hpc : σ._PC.w = 64) (imm21 : BitVec 21) (rd : BitVec 5) :
    Arm.run ⟨.instr_adrp, adrWord 1 imm21 rd⟩ σ =
      .ok ((), adrPost σ rd.toNat (specPage (σ._PC.v.setWidth 64) + (imm21 ++ 0#12).signExtend 64)) := by
  rw [arm_run_of ⟨.instr_adrp, adrWord 1 imm21 rd⟩ σ _ (matches_adr 1 imm21 rd _ (.inr ⟨rfl, rfl⟩))
    (by simp only [Cls.run]; exact adrp_cls { σ with krakenBranched := false } hpc imm21 rd)]
  unfold adrPost wr; split <;> rfl

/-! ## Values -/

theorem ofInt_toInt64 (v : Int64) : BitVec.ofInt 64 v.toInt = v.toBitVec := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

theorem adr_field (off : Int64) (hf : adrFits off = true) :
    (BitVec.ofInt 21 off.toInt).signExtend 64 = off.toBitVec := by
  simp only [adrFits, decide_eq_true_eq] at hf
  apply BitVec.eq_of_toInt_eq
  simp only [Int.reducePow, Int.reduceNeg] at hf
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, Int64.toInt_toBitVec,
    show (2 : Nat) ^ 21 = 2097152 from rfl]
  apply Int.bmod_eq_of_le <;> omega

theorem adrp_field (off : Int64) (hf : adrpFits off = true) :
    (BitVec.ofInt 21 (off.toInt / 4096) ++ 0#12).signExtend 64 = off.toBitVec := by
  simp only [adrpFits, decide_eq_true_eq] at hf
  simp only [Int.reducePow, Int.reduceNeg] at hf
  obtain ⟨h0, h1, h2⟩ := hf
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_append_zero, BitVec.toInt_ofInt,
    Int64.toInt_toBitVec, show (2 : Nat) ^ 21 = 2097152 from rfl,
    Int.bmod_eq_of_le (by omega) (by omega)]
  (try simp only [Int.reducePow]); omega

theorem mask_eq (x : BitVec 64) : x &&& ~~~0xFFF#64 = (x >>> 12) <<< 12 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem specPage_eq (pc : BitVec 64) : specPage pc = pc &&& ~~~0xFFF#64 := by
  unfold specPage
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_and, BitVec.getElem_setWidth,
    BitVec.getLsbD_ushiftRight]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

theorem page_add (x y : BitVec 64) (hy : y.toNat % 4096 = 0) :
    (x + y) &&& ~~~0xFFF#64 = (x &&& ~~~0xFFF#64) + y := by
  rw [mask_eq, mask_eq]; bv_omega

theorem toNat_mod (a : Int64) (h : a.toInt % 4096 = 0) : a.toBitVec.toNat % 4096 = 0 := by
  rw [← Int64.toInt_toBitVec, BitVec.toInt_eq_toNat_cond] at h
  split at h <;> omega

theorem ofInt_add64 (a b : Int64) : BitVec.ofInt 64 (a.toInt + b.toInt) = (a + b).toBitVec := by
  rw [Int64.toBitVec_add, ← ofInt_toInt64 a, ← ofInt_toInt64 b, BitVec.ofInt_add]

theorem page_sub (v pl pu : Int64) (h : pu = pl + 4) :
    v.toBitVec &&& ~~~0xFFF#64 = specPage pl.toBitVec + (pageOf v - pageOf (pu - 4)).toBitVec := by
  subst h
  rw [specPage_eq, Int64.toBitVec_sub]
  simp only [pageOf, Int64.toBitVec_ofBitVec, Int64.toBitVec_sub, Int64.toBitVec_add, BitVec.add_sub_cancel]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

/-- Kraken's `ADRP` result is the page of the instruction's plus the encoded offset. -/
theorem adrp_val [Kraken.Labels] (t : ConstExpr) (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4)
    (hf : adrpFits (adrpOffset (·.interp! p) t) = true) :
    (t.evalBranchTarget p).toBitVec &&& ~~~0xFFF#64 =
      specPage p.lower.toBitVec + (adrpOffset (·.interp! p) t).toBitVec := by
  cases t
  case int64 imm =>
    simp only [adrpFits, adrpOffset] at hf
    have hf := of_decide_eq_true hf
    simp only [ConstExpr.evalBranchTarget, adrpOffset, Int64.toBitVec_add, specPage_eq]
    exact page_add _ _ (toNat_mod _ hf.1)
  all_goals exact page_sub _ _ _ hlen

/-! ## Kraken's side -/

theorem kraken_adr [Kraken.Labels] (dst : RegOrZr .W64) (t : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .ADR dst t⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr64 dst.base (t.evalBranchTarget p).toBitVec }, p.upper⟩ := by
  obtain ⟨r, _⟩ := dst
  cases t <;> simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, ConstExpr.evalBranchTarget, ofInt_toInt64, ofInt_add64,
    RegOrZr.base]

theorem kraken_adrp [Kraken.Labels] (dst : RegOrZr .W64) (t : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .ADRP dst t⟩ s p).All post ↔
      post ⟨{ s with
        regs := s.regs.setRegOrZr64 dst.base ((t.evalBranchTarget p).toBitVec &&& ~~~0xFFF#64) },
        p.upper⟩ := by
  obtain ⟨r, _⟩ := dst
  cases t <;> simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All,
    MachineData.setRegOrZr, Reg64s.setRegOrZr, ConstExpr.evalBranchTarget, ofInt_toInt64, ofInt_add64,
    RegOrZr.base]

/-! ## Post-states -/

theorem adrPost_fixed (σ : St) (h : Inv σ) (n : Nat) (v : BitVec 64) :
    Inv (adrPost σ n v) ∧ (adrPost σ n v).fixed = σ.fixed := by
  unfold adrPost wr
  split <;> exact ⟨h.of_fixed rfl, rfl⟩

/-- The post-states are related: Kraken writes `v` to `dst` (dropped for `XZR`) and moves to `pc'`;
the spec writes it to register field `zrField dst` and advances the PC by 4. -/
theorem rel_adr (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (dst : RegOrZr .W64)
    (v : BitVec 64) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with regs := s.regs.setRegOrZr64 dst.base v }, pc'⟩ (adrPost σ (zrField dst).toNat v) := by
  have hPC : (adrPost σ (zrField dst).toNat v)._PC = bits64 pc'.toBitVec := by
    simp only [adrPost, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  obtain ⟨r, _⟩ := dst
  cases r with
  | XZR =>
    have h31 : (zrField (RegOrZr.low .XZR .W64)).toNat = 31 := rfl
    rw [h31] at hPC ⊢
    exact ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, hPC, hrel.mem, hrel.memLow⟩
  | reg x =>
    have hx := XReg.num_lt x
    have hxn : (zrField (RegOrZr.low (.reg x) .W64)).toNat = x.num := by simp [zrField]; omega
    rw [hxn] at hPC ⊢
    have hsp : ∀ regs : Reg64s, (regs.setXReg x v).SP = regs.SP := fun regs => by cases x <;> rfl
    have hw : wr σ x.num v = { σ with «_R» := fun j => if j = (x.num : Int) then ⟨64, v⟩ else σ._R j } :=
      if_neg (by omega)
    unfold adrPost at hPC ⊢
    rw [hw] at hPC ⊢
    refine ⟨?_, ?_, hrel.n, hrel.z, hrel.c, hrel.v, hPC, hrel.mem, hrel.memLow⟩
    rotate_left
    · show σ._SP_EL0 = bits64 (s.regs.setXReg x v).SP.toBitVec
      rw [hsp]; exact hrel.sp
    intro r
    simp only [RegOrZr.base, Reg64s.setRegOrZr64, getXReg_setXReg]
    by_cases hr : r = x
    · subst hr; simp [bits64]
    · have : ((r.num : Nat) : Int) ≠ (x.num : Int) := by
        intro h'; apply hr; exact XReg.num_inj.mp (by omega)
      simp [hr, this, hrel.gpr r]

theorem encode_adr [Kraken.Labels] (dst : RegOrZr .W64) (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .ADR dst t⟩ (·.interp! p)) :
    adrFits (branchOffset (·.interp! p) t) ∧
    e = ⟨.instr_adr, adrWord 0 (BitVec.ofInt 21 (branchOffset (·.interp! p) t).toInt) (zrField dst)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem encode_adrp [Kraken.Labels] (dst : RegOrZr .W64) (t : ConstExpr) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .ADRP dst t⟩ (·.interp! p)) :
    adrpFits (adrpOffset (·.interp! p) t) ∧
    e = ⟨.instr_adrp,
      adrWord 1 (BitVec.ofInt 21 ((adrpOffset (·.interp! p) t).toInt / 4096)) (zrField dst)⟩ := by
  simp only [encode] at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

/-- The spec's outcome for an encoding of Kraken's `ADR`, from a related state. -/
theorem arm_adr [Kraken.Labels] (dst : RegOrZr .W64) (t : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    (σ : St) (hs : Setting s p σ) (hf : adrFits (branchOffset (·.interp! p) t) = true) :
    Arm.run ⟨.instr_adr, adrWord 0 (BitVec.ofInt 21 (branchOffset (·.interp! p) t).toInt) (zrField dst)⟩ σ =
      .ok ((), adrPost σ (zrField dst).toNat (t.evalBranchTarget p).toBitVec) := by
  obtain ⟨hpcv, hpcw⟩ := pc_v s _ σ hs.rel
  rw [adr_arm σ hpcw, hpcv, adr_field _ hf, ← Int64.toBitVec_add, ← target_eq t p hs.len]

/-- The spec's outcome for an encoding of Kraken's `ADRP`, from a related state. -/
theorem arm_adrp [Kraken.Labels] (dst : RegOrZr .W64) (t : ConstExpr) (s : MachineData) (p : Std.Rco Int64)
    (σ : St) (hs : Setting s p σ) (hf : adrpFits (adrpOffset (·.interp! p) t) = true) :
    Arm.run ⟨.instr_adrp,
      adrWord 1 (BitVec.ofInt 21 ((adrpOffset (·.interp! p) t).toInt / 4096)) (zrField dst)⟩ σ =
      .ok ((), adrPost σ (zrField dst).toNat ((t.evalBranchTarget p).toBitVec &&& ~~~0xFFF#64)) := by
  obtain ⟨hpcv, hpcw⟩ := pc_v s _ σ hs.rel
  rw [adrp_arm σ hpcw, hpcv, adrp_field _ hf, adrp_val t p hs.len hf]

theorem pc_succ (p : Std.Rco Int64) (hlen : p.upper = p.lower + 4) :
    p.upper.toBitVec = p.lower.toBitVec + 4 := by rw [hlen]; rfl

theorem adr_matches (dst : RegOrZr .W64) (t : ConstExpr) : MatchesASLAnyPC ⟨.W64, .ADR dst t⟩ := by
  refine ⟨fun _ p e he => ?_, fun _ _ p e he => ?_⟩
  · obtain ⟨hf, rfl⟩ := encode_adr dst t p e he
    intro s σ post hs hk
    rw [kraken_adr] at hk
    rw [arm_adr dst t s p σ hs hf]
    obtain ⟨hi, hfx⟩ := adrPost_fixed σ hs.inv _ _
    exact ⟨hi, hfx, _, rel_adr s _ _ σ hs.rel dst _ (pc_succ p hs.len), hk⟩
  · obtain ⟨hf, rfl⟩ := encode_adr dst t p e he
    intro s σ post hs harm
    rw [arm_adr dst t s p σ hs.toSetting hf] at harm
    rw [kraken_adr]
    exact harm _ (rel_adr s _ _ σ hs.rel dst _ (pc_succ p hs.len))

theorem adrp_matches (dst : RegOrZr .W64) (t : ConstExpr) : MatchesASLAnyPC ⟨.W64, .ADRP dst t⟩ := by
  refine ⟨fun _ p e he => ?_, fun _ _ p e he => ?_⟩
  · obtain ⟨hf, rfl⟩ := encode_adrp dst t p e he
    intro s σ post hs hk
    rw [kraken_adrp] at hk
    rw [arm_adrp dst t s p σ hs hf]
    obtain ⟨hi, hfx⟩ := adrPost_fixed σ hs.inv _ _
    exact ⟨hi, hfx, _, rel_adr s _ _ σ hs.rel dst _ (pc_succ p hs.len), hk⟩
  · obtain ⟨hf, rfl⟩ := encode_adrp dst t p e he
    intro s σ post hs harm
    rw [arm_adrp dst t s p σ hs.toSetting hf] at harm
    rw [kraken_adrp]
    exact harm _ (rel_adr s _ _ σ hs.rel dst _ (pc_succ p hs.len))

end KrakenASL.Proofs.Adr
